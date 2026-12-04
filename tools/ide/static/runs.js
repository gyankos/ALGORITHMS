// The runs of the intents: the LTS as a hierarchical graph (each microservice a nested graph of its
// functions, each function a nested graph of its steps), the conditions on it, and a replay.
"use strict";

const runsView = {
  c: null, L: null, cy: null,
  expanded: new Set(),        // "svc:S", "fn:S.f"
  home: [],                   // per state: { svc, fn, user }
  out: [],                    // per state: its edges (indices)
  edgeGroup: [],              // per edge: { svc, fn, user }
  probeCost: new Map(),       // "A.f->B.g" -> the alignment cost of the probe that chose it
  replay: null,

  // ------------------------------------------------------------ the hierarchy
  /// a call's [caller, callee]: given (the compact runs: e[10]), or read from the fine LTS's label
  linkOf(e) {
    if (e[10]) return [null, e[10], e[5]];
    return /@link:([^\s⌋]+)->([^\s⌋{]+)/.exec(e[2]);
  },
  groupOf(owner, kind) {
    const L = this.L;
    if (kind === "user") return { user: owner };
    let f = owner;
    if (kind === "link" || owner.includes("->")) f = owner.split("->")[1] || owner;
    const dot = f.indexOf(".");
    const svc = dot > 0 ? f.slice(0, dot) : null;
    if (svc && L.services.some(s => s.name === svc)) return { svc, fn: f };
    if (L.users.some(u => u.name === f)) return { user: f };
    return { svc: "(system)", fn: "(system)" };
  },
  prepare(c) {
    const L = this.L = c.lts;
    this.c = c;
    const n = L.stores.length;
    this.out = Array.from({ length: n }, () => []);
    L.edges.forEach((e, i) => this.out[e[0]].push(i));
    this.edgeGroup = L.edges.map(e => this.groupOf(e[5], e[4]));
    // each state's home: the group of the step that first reaches it (breadth first)
    this.home = new Array(n).fill(null);
    this.home[L.initial] = { start: true };
    const q = [L.initial];
    while (q.length) {
      const s = q.shift();
      for (const i of this.out[s]) {
        const d = L.edges[i][1];
        if (this.home[d]) continue;
        this.home[d] = this.edgeGroup[i];
        q.push(d);
      }
    }
    for (let s = 0; s < n; s++) if (!this.home[s]) this.home[s] = { svc: "(system)", fn: "(system)" };
    this.probeCost = new Map();
    for (const p of (c.alignments && c.alignments.probes) || []) if (p.chosen && !p.exact) this.probeCost.set(p.where + "->" + p.chosen, p.cost);
    this.expanded = new Set();
  },
  /// the node a state is drawn in, given what is expanded
  rep(s) {
    const h = this.home[s];
    if (h.start) return "start";
    if (h.user) return "user:" + h.user;
    if (!this.expanded.has("svc:" + h.svc)) return "svc:" + h.svc;
    return "fn:" + h.fn;  // an expanded function draws its steps, not the (global) states
  },
  /// A function's own computation: its steps (one node per distinct step), and which of them
  /// follows which -- in between, only the steps of the others (the interleaving) -- from the LTS.
  flow(f) {
    this.flows = this.flows || new Map();
    if (this.flows.has(f)) return this.flows.get(f);
    const L = this.L;
    const mine = i => this.edgeGroup[i].fn === f && L.edges[i][4] !== "polyadic" && L.edges[i][4] !== "link";
    const key = i => L.edges[i][2].replace(/^[^:]*: /, "");
    const ids = new Map(), steps = [], of = new Map();
    L.edges.forEach((e, i) => {
      if (!mine(i)) return;
      const k = key(i);
      if (!ids.has(k)) { ids.set(k, steps.length); steps.push({ text: this.pretty(e), label: k, kind: e[4], edges: [] }); }
      steps[ids.get(k)].edges.push(i);
      of.set(i, ids.get(k));
    });
    // first(s): the steps of f reachable from s through the others' steps only (the LTS is acyclic)
    const memo = new Map();
    const first = s => {
      if (memo.has(s)) return memo.get(s);
      memo.set(s, new Set());
      const out = new Set();
      for (const i of this.out[s]) {
        if (of.has(i)) out.add(of.get(i));
        else if (L.edges[i][4] !== "polyadic") for (const x of first(L.edges[i][1])) out.add(x);
      }
      memo.set(s, out);
      return out;
    };
    const next = new Set();
    for (const [i, a] of of) for (const b of first(L.edges[i][1])) next.add(a + ">" + b);
    const r = { steps, next: [...next].map(x => x.split(">").map(Number)), of };
    this.flows.set(f, r);
    return r;
  },
  pretty(e) {
    const [, , label, , kind, owner] = e;
    let t = label.replace(/^[^:]*: /, "").replace(/^τ\s*/, "");
    const link = this.linkOf(e);
    if (kind === "call") t = "call " + owner + (link ? "  ← " + link[1] : "") + t.replace(/^⟨[^⟩]*⟩\s*(@link:\S+)?/, "");
    if (kind === "ret") t = "return " + owner + t.replace(/^⟨[^⟩]*⟩/, "");
    t = t.replace(/⟨(un)?lock:([^⟩]*)⟩/, (m, un, v) => (un ? "unlock " : "lock ") + v.replace(/(un)?lock:/g, ""));
    return t.length > 70 ? t.slice(0, 67) + "…" : t;
  },
  /// the services a state belongs to: those of the steps in and out of it
  servicesOf(s) {
    const out = new Set();
    const L = this.L;
    for (const i of this.out[s]) { const g = this.edgeGroup[i]; if (g.svc) out.add(g.svc); }
    if (this.into) for (const i of this.into[s] || []) { const g = this.edgeGroup[i]; if (g.svc) out.add(g.svc); }
    out.delete("(system)");
    return [...out];
  },

  // ------------------------------------------------------------ drawing
  ensureCy() {
    if (this.cy) return this.cy;
    const stick = "data:image/svg+xml;utf8," + encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" width="40" height="60" viewBox="0 0 40 60"><circle cx="20" cy="9" r="7" fill="none" stroke="#1e1e1e" stroke-width="2.5"/><path d="M20 16 V38 M6 24 H34 M20 38 L8 56 M20 38 L32 56" stroke="#1e1e1e" stroke-width="2.5" fill="none"/></svg>');
    this.cy = cytoscape({
      container: document.getElementById("runs-graph"),
      minZoom: 0.05,
      style: [
        { selector: "node", style: { label: "data(label)", "font-size": 11, "text-wrap": "wrap", "text-max-width": 160 } },
        { selector: "node.state", style: { width: 14, height: 14, "background-color": "#7f95bd", label: "", "border-width": 0 } },
        { selector: "node.state.final", style: { "background-color": "#2e9e4f", shape: "round-rectangle" } },
        { selector: "node.state.aborted", style: { "background-color": "#d23c3c", shape: "round-rectangle" } },
        { selector: "node.start", style: { shape: "ellipse", width: 26, height: 26, "background-color": "#1e1e1e", color: "#1e1e1e", "text-valign": "top", label: "start" } },
        { selector: "node.user", style: { shape: "rectangle", width: 40, height: 60, "background-image": stick, "background-fit": "contain", "background-opacity": 0, "border-width": 0, "text-valign": "bottom", "text-margin-y": 4, "font-weight": 700 } },
        { selector: "node.svc", style: { shape: "round-rectangle", "background-color": "#e9effc", "border-color": "#2f6fdb", "border-width": 2, "text-valign": "center", "font-weight": 700, width: "label", height: 40, padding: 14 } },
        { selector: "node.fn", style: { shape: "round-rectangle", "background-color": "#f6f9ff", "border-color": "#7f95bd", "border-width": 1.5, "border-style": "dashed", width: "label", height: 28, padding: 10 } },
        { selector: "node.svc:parent, node.fn:parent", style: { "text-valign": "top", "text-halign": "center", "text-margin-y": -4, padding: 18, "background-opacity": 0.55 } },
        { selector: "node.step", style: { shape: "round-rectangle", width: "label", height: 18, padding: 5, "font-size": 10, "font-family": "monospace", "background-color": "#ffffff", "border-width": 1, "border-color": "#9aa9c7", "text-valign": "center" } },
        { selector: "node.step.call", style: { "background-color": "#dff3e5", "border-color": "#2e9e4f" } },
        { selector: "node.step.ret", style: { "background-color": "#fdf0d5", "border-color": "#c98a00" } },
        { selector: "edge.then", style: { width: 1, "line-color": "#c4ccdb", "target-arrow-color": "#c4ccdb", label: "" } },
        { selector: "edge", style: { width: 1.2, "line-color": "#a9b4c8", "target-arrow-shape": "triangle", "target-arrow-color": "#a9b4c8", "arrow-scale": 0.8, "curve-style": "bezier", label: "data(label)", "font-size": 9, "text-rotation": "autorotate", "text-background-color": "#fff", "text-background-opacity": 0.85, "text-background-padding": 1 } },
        { selector: "edge.meta", style: { width: "data(w)" } },
        { selector: "edge.linked", style: { "line-color": "data(colour)", "target-arrow-color": "data(colour)", width: 3 } },
        { selector: "edge.call", style: { "line-style": "solid" } },
        { selector: "edge.ret", style: { "line-style": "dotted" } },
        { selector: ".hl", style: { "background-color": "#ffbf00", "line-color": "#ff9900", "target-arrow-color": "#ff9900", width: 4, "z-index": 99, "border-color": "#ff9900", "border-width": 3 } },
        { selector: ".forbidden", style: { "line-color": "#d23c3c", "target-arrow-color": "#d23c3c", width: 7, "line-style": "dashed", label: "forbidden", color: "#d23c3c", "font-size": 12, "font-weight": 700 } },
        { selector: ".forbidden.blink", style: { opacity: 0.15 } },
        { selector: ".current", style: { "border-color": "#e00080", "border-width": 4, "background-color": "#ff66b3" } },
        { selector: "edge.last", style: { "line-color": "#e00080", "target-arrow-color": "#e00080", width: 5, "z-index": 100 } },
        { selector: ".active-frame", style: { "border-color": "#e00080", "border-width": 3 } },
      ],
    });
    const cy = this.cy;
    cy.on("dbltap", "node.svc, node.fn", e => this.toggle(e.target.id()));
    cy.on("tap", "node, edge", e => {
      if (!ui.ctrl(e.originalEvent)) return;
      const id = e.target.id();
      if (id.startsWith("svc:")) specView.goto("service", id.slice(4));
      else if (id.startsWith("fn:")) specView.goto("function", id.slice(3));
      else if (id.startsWith("user:")) specView.goto("intent", id.slice(5));
    });
    cy.on("mouseover", "node", e => this.nodeTip(e));
    cy.on("mouseover", "edge", e => this.edgeTip(e));
    cy.on("mouseout", "node, edge", () => ui.hideTip());
    return cy;
  },
  toggle(id) {
    if (this.expanded.has(id)) {
      this.expanded.delete(id);
      if (id.startsWith("svc:")) for (const x of [...this.expanded]) if (x.startsWith("fn:" + id.slice(4) + ".")) this.expanded.delete(x);
    } else {
      this.expanded.add(id);
      if (id.startsWith("fn:")) this.expanded.add("svc:" + id.slice(3).split(".")[0]);
    }
    this.draw();
  },
  draw(keepView) {
    if (!this.L || !document.getElementById("view-runs").classList.contains("active")) { this.stale = true; return; }
    this.stale = false;
    const cy = this.ensureCy(), L = this.L;
    const els = [], have = new Set();
    const add = el => { if (!have.has(el.data.id)) { have.add(el.data.id); els.push(el); } };
    const costs = L.costs || {};
    const fnLabel = f => {
      const c = costs[f];
      return f.split(".").pop() + (c ? `\n≤ ${c.worst} steps` : "");
    };
    const ensureGroup = id => {
      if (have.has(id)) return;
      if (id === "start") return add({ data: { id, label: "start" }, classes: "start" });
      if (id.startsWith("user:")) return add({ data: { id, label: id.slice(5) }, classes: "user" });
      if (id.startsWith("svc:")) {
        const s = id.slice(4), open = this.expanded.has(id);
        return add({ data: { id, label: (open ? "⊟ " : "⊞ ") + s }, classes: "svc" });
      }
      if (id.startsWith("fn:")) {
        const f = id.slice(3), svc = "svc:" + f.split(".")[0], open = this.expanded.has(id);
        ensureGroup(svc);
        return add({ data: { id, parent: svc, label: (open ? "⊟ " : "⊞ ") + fnLabel(f) }, classes: "fn" });
      }
    };
    // every service and user is shown, even with no step yet
    for (const s of L.services) ensureGroup("svc:" + s.name);
    for (const u of L.users) ensureGroup("user:" + u.name);
    ensureGroup("start");
    for (const x of this.expanded) if (x.startsWith("fn:")) ensureGroup(x);
    for (let s = 0; s < L.stores.length; s++) ensureGroup(this.rep(s));
    // the functions expanded: their computation, step by step
    this.stepNode = new Map();  // edge index -> the node of its step
    for (const x of this.expanded) {
      if (!x.startsWith("fn:")) continue;
      const f = x.slice(3), fl = this.flow(f);
      fl.steps.forEach((st, k) => {
        const id = `st:${f}:${k}`;
        add({ data: { id, parent: x, label: st.text, edges: st.edges, step: true }, classes: "step " + st.kind });
        for (const i of st.edges) this.stepNode.set(i, id);
      });
      for (const [a, b] of fl.next) add({ data: { id: `nx:${f}:${a}>${b}`, source: `st:${f}:${a}`, target: `st:${f}:${b}`, label: "" }, classes: "then" });
    }
    // the steps.  Between states drawn: each step.  Between collapsed groups: the communication only
    // (a call from the caller's group to the callee's, its return back, a user's request), one edge per
    // activity -- the other steps stay inside their group (they interleave with everything else)
    const meta = new Map();
    const node = f => {
      if (!f) return null;
      if (L.users.some(u => u.name === f)) return "user:" + f;
      const svc = f.split(".")[0];
      if (!L.services.some(x => x.name === svc)) return null;
      if (!this.expanded.has("svc:" + svc)) return "svc:" + svc;
      return "fn:" + f;
    };
    const callers = new Map();  // callee -> its callers (for the returns)
    for (const e of L.edges) if (e[4] === "call") {
      const m = this.linkOf(e);
      if (m) { if (!callers.has(m[2])) callers.set(m[2], new Set()); callers.get(m[2]).add(m[1]); }
    }
    const addMeta = (i, from, to, act) => {
      const key = from + ">" + to + ">" + act;
      if (!meta.has(key)) meta.set(key, { id: "m" + meta.size, source: from, target: to, act, edges: [] });
      meta.get(key).edges.push(i);
      this.edgeRep[i] = meta.get(key).id;
    };
    this.edgeRep = new Array(L.edges.length).fill(null);
    L.edges.forEach((e, i) => {
      const act = this.activity(e);
      if (this.stepNode.has(i)) this.edgeRep[i] = this.stepNode.get(i);
      if (e[4] === "call") {
        const m = this.linkOf(e);
        const from = m && node(m[1]), to = this.stepNode.get(i) || node(e[5]);
        if (from && to && from !== to) addMeta(i, from, to, act);
        if (this.stepNode.has(i)) this.edgeRep[i] = this.stepNode.get(i);
        return;
      }
      if (e[4] === "ret") {
        const cs = callers.get(e[5]);
        const back = cs && cs.size === 1 ? node([...cs][0]) : null;
        const from = this.stepNode.get(i) || node(e[5]);
        if (back && from && from !== back) addMeta(i, from, back, act);
        if (this.stepNode.has(i)) this.edgeRep[i] = this.stepNode.get(i);
      }
    });
    for (const u of L.users) add({ data: { id: "start>" + u.name, source: "start", target: "user:" + u.name, label: "" }, classes: "user" });
    for (const m of meta.values()) {
      const e0 = L.edges[m.edges[0]];
      const lc = this.linkClass(e0);
      add({ data: { id: m.id, source: m.source, target: m.target, label: m.act + (m.edges.length > 1 ? ` ×${m.edges.length}` : ""), edges: m.edges,
        w: Math.min(6, 1 + Math.log2(m.edges.length)), colour: this.linkColour(e0) }, classes: "meta " + e0[4] + lc });
    }
    cy.startBatch();
    cy.elements().remove();
    cy.add(els);
    cy.endBatch();
    const layout = cy.layout({ name: "fcose", animate: false, quality: "default", randomize: true, nodeRepulsion: 12000, idealEdgeLength: 90, nestingFactor: 0.4, padding: 30, numIter: 1500 });
    layout.run();
    this.renderHierarchy();
    this.decorateReplay();
  },
  /// the activity of a step: the function called (its use case) or what the step does
  activity(e) {
    const [, , label, , kind, owner] = e;
    if (kind === "call") return "call " + owner.split(".").pop();
    if (kind === "ret") return "return " + owner.split(".").pop();
    if (kind === "link") return owner.includes("->") ? owner.split("->")[1].split(".").pop() : owner;
    if (kind === "user") return owner;
    if (kind === "polyadic") return "‖";
    return "";
  },
  linkKey(e) {
    const m = this.linkOf(e);
    return m ? m[1] + "->" + m[2] : e[5];
  },
  linkClass(e) { return this.probeCost.has(this.linkKey(e)) ? " linked" : ""; },
  linkColour(e) { const c = this.probeCost.get(this.linkKey(e)); return c == null ? "#a9b4c8" : ui.costColour(c, 2); },

  // ------------------------------------------------------------ tooltips
  varLink(name) {
    const parts = name.split(".");
    const L = this.L;
    if (L.services.some(s => s.name === parts[0])) return `<span class="var" data-goto="local|${ui.esc(name)}">${ui.esc(name)}</span>`;
    return `<span class="var" data-goto="variable|${ui.esc(name)}">${ui.esc(name)}</span>`;
  },
  registersOf(names, s) {
    const L = this.L;
    const st = L.stores[s] || [];
    let rows = "";
    for (const n of names) {
      const r = L.registers.indexOf(n);
      if (r < 0) continue;
      rows += `<tr><td>${this.varLink(n)}</td><td>${st[r] === "" ? "⊥" : ui.esc(st[r])}</td></tr>`;
    }
    return rows ? `<table>${rows}</table>` : "";
  },
  current() { return this.replay ? this.replay.state : this.L.initial; },
  nodeTip(e) {
    const id = e.target.id(), L = this.L;
    const x = e.originalEvent.clientX, y = e.originalEvent.clientY;
    if (id.startsWith("st:")) {
      const d = e.target.data();
      const e0 = L.edges[d.edges[0]];
      const regs = [...new Set(d.edges.flatMap(i => [...L.edges[i][6], ...L.edges[i][7]]))];
      ui.stickyTip(`<h5>${ui.esc(d.label)}</h5><code>${ui.esc(e0[2])}</code><br>${d.edges.length} time${d.edges.length > 1 ? "s" : ""} in the runs (in as many interleavings)` +
        (regs.length ? "<br><b>registers</b> (at the current state)" + this.registersOf(regs, this.current()) : ""), x, y);
      return;
    }
    if (id.startsWith("q")) {
      const s = +id.slice(1);
      const svcs = this.servicesOf(s);
      const names = [];
      for (const sv of L.services) if (svcs.includes(sv.name)) names.push(...sv.locals, ...sv.variables);
      ui.stickyTip(`<h5>state ${s}${L.flags[s] & 2 ? " (aborted)" : L.flags[s] & 1 ? " (final)" : ""}</h5>` +
        `in the world of ${svcs.map(v => `<span class="var" data-goto="service|${ui.esc(v)}">${ui.esc(v)}</span>`).join(", ") || "–"}` +
        this.registersOf([...new Set(names)], s), x, y);
      return;
    }
    if (id.startsWith("svc:") || id.startsWith("fn:")) {
      const svc = (id.startsWith("svc:") ? id.slice(4) : id.slice(3).split(".")[0]);
      const sv = L.services.find(v => v.name === svc);
      const inside = [];
      for (let s = 0; s < this.home.length; s++) if (this.rep(s) === id) inside.push(s);
      const others = new Set();
      for (const s of inside.slice(0, 400)) for (const v of this.servicesOf(s)) if (v !== svc) others.add(v);
      const fn = id.startsWith("fn:") ? id.slice(3) : null;
      const c = fn && (L.costs || {})[fn];
      ui.stickyTip(`<h5>${fn ? "function " + ui.esc(fn) : "service " + ui.esc(svc)}${sv ? " at " + ui.esc(sv.location) : ""}</h5>` +
        `${inside.length} states${others.size ? `, shared with ${[...others].map(v => `<span class="var" data-goto="service|${ui.esc(v)}">${ui.esc(v)}</span>`).join(", ")}` : ""}` +
        (c ? `<br>CerCo: ${ui.esc(c.formula)} (worst ${c.worst} steps, ${ui.esc(c.big_o)})` : "") +
        (sv ? "<br><b>registers</b> (at the current state)" + this.registersOf([...sv.locals, ...sv.variables], this.current()) : "") +
        `<br><small>double-click: ${this.expanded.has(id) ? "⊟ collapse" : "⊞ expand"} · Ctrl+click: its declaration</small>`, x, y);
      return;
    }
    if (id.startsWith("user:")) {
      const u = L.users.find(v => v.name === id.slice(5));
      ui.stickyTip(`<h5>user ${ui.esc(u.name)}</h5>calls <span class="var" data-goto="function|${ui.esc(u.entry)}">${ui.esc(u.entry)}</span>`, x, y);
    }
  },
  edgeTip(e) {
    const L = this.L, d = e.target.data();
    if (!d.edges) return;
    const shown = d.edges.slice(0, 6).map(i => {
      const x = L.edges[i];
      const regs = [...x[6], ...x[7]];
      return `<div><code>${ui.esc(x[2])}</code><br><small>${ui.esc(x[4])} by ${ui.esc(x[5] || "?")}${regs.length ? " · registers " + regs.map(r => this.varLink(r)).join(", ") : ""}</small></div>`;
    }).join("");
    const e0 = L.edges[d.edges[0]];
    const fn = this.groupOf(e0[5], e0[4]).fn;
    const c = fn && (L.costs || {})[fn];
    const pc = this.probeCost.get(this.linkKey(e0));
    ui.stickyTip(`<h5>${ui.esc(d.label || e0[4])} (${d.edges.length} step${d.edges.length > 1 ? "s" : ""})</h5>` +
      (pc != null ? `ontology alignment (probe): ${ui.scoreChip(pc, 2)}<br>` : "") +
      (c ? `CerCo cost of ${ui.esc(fn)}: ${ui.esc(c.formula)}, worst ${c.worst} steps<br>` : "") + shown +
      (d.edges.length > 6 ? `<small>… and ${d.edges.length - 6} more</small>` : ""), e.originalEvent.clientX, e.originalEvent.clientY);
  },

  // ------------------------------------------------------------ the conditions
  renderConditions() {
    const box = document.getElementById("runs-conditions");
    const rep = this.c.report, L = this.L;
    let h = "";
    for (const p of rep.pathways || []) {
      const kind = p.text.split(" ")[0];
      h += `<div class="cond ${p.holds ? "ok" : "ko"}" data-pathway="${ui.esc(p.text)}"><span class="mark">${p.holds ? "✓" : "✗"}</span><span class="kind">${ui.esc(kind)}</span>${ui.esc(p.text.slice(kind.length + 1))}<br><code>${ui.esc(p.formula)}</code></div>`;
    }
    for (const p of rep.properties || []) {
      h += `<div class="cond ${p.holds ? "ok" : "ko"}" data-property="${ui.esc(p.name)}"><span class="mark">${p.holds ? "✓" : "✗"}</span><span class="kind">property</span><b>${ui.esc(p.name)}</b><br><code>${ui.esc(p.text)}</code></div>`;
    }
    box.innerHTML = h;
    for (const d of box.querySelectorAll(".cond")) {
      d.onmouseenter = () => this.highlightCondition(d.dataset.pathway, d.dataset.property);
      d.onmouseleave = () => this.clearHighlight();
    }
  },
  highlightCondition(pathway, property) {
    const cy = this.cy, L = this.L;
    if (!cy) return;
    this.clearHighlight();
    const mark = (states, edges) => {
      const nodes = new Set();
      for (const s of states || []) nodes.add(this.rep(s));
      for (const n of nodes) cy.getElementById(n).addClass("hl");
      for (const i of edges || []) if (this.edgeRep[i]) cy.getElementById(this.edgeRep[i]).addClass("hl");
    };
    if (pathway) {
      const kind = pathway.split(" ")[0];
      if (kind === "forbid") {
        // the avoided connection: a thick blinking red edge between the two services
        const [a, b] = pathway.slice(7).split("->").map(x => x.trim().split(".")[0]);
        if (cy.getElementById("svc:" + a).length && cy.getElementById("svc:" + b).length) {
          cy.add({ data: { id: "forbidden", source: "svc:" + a, target: "svc:" + b, label: "forbidden" }, classes: "forbidden" });
          this.blink = setInterval(() => cy.getElementById("forbidden").toggleClass("blink"), 350);
        }
        return;
      }
      mark(kind === "require" || kind === "leadsto" ? [] : L.pathway_states[pathway], L.pathway_edges[pathway]);
      if (kind === "require") for (const i of L.pathway_edges[pathway] || []) for (const s of [L.edges[i][0], L.edges[i][1]]) cy.getElementById(this.rep(s)).addClass("hl");
    }
    if (property) mark(L.property_states[property], L.property_edges[property]);
  },
  clearHighlight() {
    if (!this.cy) return;
    clearInterval(this.blink);
    this.cy.getElementById("forbidden").remove();
    this.cy.elements(".hl").removeClass("hl");
  },
  renderHierarchy() {
    const box = document.getElementById("runs-hierarchy");
    const L = this.L;
    let h = "";
    for (const s of L.services) {
      const open = this.expanded.has("svc:" + s.name);
      h += `<div class="row"><button data-toggle="svc:${ui.esc(s.name)}">${open ? "⊟" : "⊞"}</button><b>${ui.esc(s.name)}</b> <small>at ${ui.esc(s.location)}</small></div>`;
      if (open) for (const f of s.functions) {
        const id = "fn:" + s.name + "." + f;
        h += `<div class="row" style="padding-left:18px"><button data-toggle="${ui.esc(id)}">${this.expanded.has(id) ? "⊟" : "⊞"}</button>${ui.esc(f)}</div>`;
      }
    }
    box.innerHTML = h;
    for (const b of box.querySelectorAll("button")) b.onclick = () => this.toggle(b.dataset.toggle);
  },

  // ------------------------------------------------------------ the replay
  initReplay() {
    const L = this.L;
    const users = L.users.map((u, i) => ({ name: u.name, active: true, order: i + 1 }));
    this.replay = { users, state: L.initial, history: [], frames: {}, steps: {}, started: {}, chosen: null, playing: null };
    for (const u of users) { this.replay.frames[u.name] = []; this.replay.steps[u.name] = 0; }
    const box = document.getElementById("replay-users");
    box.innerHTML = users.map((u, i) => `<div class="user"><label><input type="checkbox" data-user="${ui.esc(u.name)}" checked> ${ui.esc(u.name)}</label>
      <select data-order="${ui.esc(u.name)}">${users.map((_, k) => `<option ${k === i ? "selected" : ""}>${k + 1}</option>`).join("")}</select> <small>activation order</small></div>`).join("");
    for (const cb of box.querySelectorAll("input[data-user]")) cb.onchange = () => { users.find(u => u.name === cb.dataset.user).active = cb.checked; this.resetReplay(); };
    for (const s of box.querySelectorAll("select[data-order]")) s.onchange = () => { users.find(u => u.name === s.dataset.order).order = +s.value; this.resetReplay(); };
    this.renderReplay();
  },
  resetReplay() {
    const r = this.replay;
    this.pause();
    r.state = this.L.initial;
    r.history = [];
    for (const u of r.users) { r.frames[u.name] = []; r.steps[u.name] = 0; r.started[u.name] = false; }
    r.chosen = null;
    if (document.getElementById("runs-auto").checked) { this.expanded = new Set(); this.draw(); }
    this.renderReplay();
  },
  /// the user a step belongs to, by the calls each user has open
  userOf(e, frames) {
    if (e[8]) return e[8];  // (the compact runs: each step names its client)
    const [, , label, , kind, owner] = e;
    const r = this.replay;
    if (kind === "user") return owner;
    const byOrder = [...r.users].sort((a, b) => a.order - b.order).map(u => u.name);
    const link = this.linkOf(e);
    let caller = link ? link[1] : null;
    if (kind === "link" && owner.includes("->")) caller = owner.split("->")[0];
    if (caller && r.users.some(u => u.name === caller)) return caller;
    const fn = caller || (owner.includes("->") ? owner.split("->")[1] : owner);
    // the user with the function open, most recently
    let best = null, depth = -1;
    for (const u of byOrder) {
      const st = frames[u];
      const k = st.lastIndexOf(fn);
      if (k > depth) { best = u; depth = k; }
    }
    if (best) return best;
    // a return: the user waiting for it
    for (const u of byOrder) if (frames[u].includes(owner)) return u;
    return null;
  },
  enabled() {
    const r = this.replay, L = this.L;
    const order = [...r.users].filter(u => u.active).sort((a, b) => a.order - b.order);
    const out = [];
    for (const i of this.out[r.state]) {
      const e = L.edges[i];
      const u = this.userOf(e, r.frames);
      let allowed = true;
      // the messengers' moves (rq#k, rt#k) are confluent: the only step when enabled, never held back
      if (u && e[4] !== "link") {
        const uu = r.users.find(x => x.name === u);
        if (uu && !uu.active) allowed = false;
        // activation order: a user starts only after the users before it have started
        if (uu && !r.started[u]) for (const v of order) { if (v.name === u) break; if (!r.started[v.name]) allowed = false; }
      }
      out.push({ i, e, user: u, allowed });
    }
    const rank = x => { const u = r.users.find(v => v.name === x.user); return u ? u.order : 99; };
    out.sort((a, b) => (b.allowed - a.allowed) || (rank(a) - rank(b)) || (a.i - b.i));
    return out;
  },
  step() {
    const r = this.replay, L = this.L;
    const next = this.enabled().filter(x => x.allowed);
    if (!next.length) { this.pause(); this.renderReplay(); return false; }
    const pick = next.find(x => x.i === r.chosen) || next[0];
    r.history.push({ state: r.state, frames: JSON.parse(JSON.stringify(r.frames)), steps: { ...r.steps }, started: { ...r.started }, edge: pick.i });
    const e = pick.e;
    if (pick.user) {
      r.steps[pick.user] = (r.steps[pick.user] || 0) + (e[9] != null ? e[9] : 1);  // (a transaction: its steps)
      if (e[4] !== "link") r.started[pick.user] = true;
      const st = r.frames[pick.user];
      if (e[4] === "call") st.push(e[5]);
      if (e[4] === "ret") { const k = st.lastIndexOf(e[5]); if (k >= 0) st.splice(k, 1); }
    }
    r.state = e[1];
    r.chosen = null;
    this.autoExpand(e);
    this.renderReplay();
    return true;
  },
  back() {
    const r = this.replay;
    const h = r.history.pop();
    if (!h) return;
    Object.assign(r, { state: h.state, frames: h.frames, steps: h.steps, started: h.started, chosen: null });
    this.autoExpand(null);
    this.renderReplay();
  },
  /// on a call, its service and function expand; when no call of a service is open any more, it collapses
  autoExpand(e) {
    if (!document.getElementById("runs-auto").checked) { this.decorateReplay(); return; }
    const r = this.replay;
    const open = new Set();
    for (const u of r.users) for (const f of r.frames[u.name]) open.add(f);
    const want = new Set();
    for (const f of open) { want.add("fn:" + f); want.add("svc:" + f.split(".")[0]); }
    const same = want.size === this.expanded.size && [...want].every(x => this.expanded.has(x));
    if (!same) { this.expanded = want; this.draw(); } else this.decorateReplay();
  },
  decorateReplay() {
    const cy = this.cy, r = this.replay;
    if (!cy || !r) return;
    cy.elements(".current, .last, .active-frame").removeClass("current last active-frame");
    const last = r.history[r.history.length - 1];
    // where the run is: the last step taken, when its function is expanded; else the group it is in
    const at = last && this.stepNode && this.stepNode.get(last.edge);
    if (at) cy.getElementById(at).addClass("current");
    else {
      const g = this.rep(r.state);
      if (!this.expanded.has(g)) cy.getElementById(g).addClass("current");
    }
    if (last && this.edgeRep && this.edgeRep[last.edge] && !at) cy.getElementById(this.edgeRep[last.edge]).addClass("last");
    for (const u of r.users) for (const f of r.frames[u.name]) { cy.getElementById("fn:" + f).addClass("active-frame"); cy.getElementById("svc:" + f.split(".")[0]).addClass("active-frame"); }
  },
  renderReplay() {
    const r = this.replay, L = this.L;
    if (!r) return;
    const st = L.stores[r.state];
    const flags = L.flags[r.state];
    document.getElementById("replay-state").innerHTML = `state <b>${r.state}</b>${flags & 2 ? " (aborted)" : flags & 1 ? " (final)" : ""} · step ${r.history.length}` +
      Object.entries(r.frames).map(([u, f]) => `<br><b>${ui.esc(u)}</b>: ${f.length ? f.map(ui.esc).join(" → ") : "–"}`).join("");
    // the next steps: choose one (the default is the scheduler's: allowed, the earliest user first)
    const next = this.enabled();
    const firstAllowed = next.find(x => x.allowed);
    document.getElementById("replay-next").innerHTML = next.length ? next.map(x =>
      `<label title="${ui.esc(x.e[2])}"><input type="radio" name="rp-next" value="${x.i}" ${x.allowed ? "" : "disabled"} ${(r.chosen === x.i || (r.chosen == null && x === firstAllowed)) ? "checked" : ""}> ${ui.esc(x.user || "?")}: ${ui.esc(x.e[2].slice(0, 90))}</label>`).join("")
      : "<i>no step: the run is over</i>";
    for (const i of document.querySelectorAll("#replay-next input")) i.onchange = () => { r.chosen = +i.value; };
    // the cost so far: steps per user, the fee, and the certified bound (CerCo)
    const tariff = L.tariff || 0;
    let rows = "";
    for (const u of r.users) {
      const cert = (this.c.report.intents || []).find(i => i.intent === u.name);
      rows += `<tr><td>${ui.esc(u.name)}</td><td>${r.steps[u.name]} steps</td><td>${tariff ? (r.steps[u.name] * tariff).toFixed(4) : ""}</td><td>${cert && cert.worst ? "≤ " + cert.worst + " (CerCo)" : ""}</td></tr>`;
    }
    document.getElementById("replay-cost").innerHTML = `<table><tr><td></td><td>so far</td><td>fee</td><td>certified</td></tr>${rows}</table>`;
    // the registers: the locations' variables, the services' locals, the users' answers; the changed ones marked
    const prev = r.history.length ? L.stores[r.history[r.history.length - 1].state] : null;
    const groups = new Map();
    L.registers.forEach((n, k) => {
      if (/^(rq|rt)#/.test(n) || n.includes("#")) return;
      const g = n.includes(".") ? n.split(".")[0] : "";
      if (!groups.has(g)) groups.set(g, []);
      groups.get(g).push(k);
    });
    let h = "<table>";
    for (const [g, ks] of groups) {
      h += `<tr class="group"><td colspan="2">${ui.esc(g)}</td></tr>`;
      for (const k of ks) {
        const changed = prev && prev[k] !== st[k];
        h += `<tr class="${changed ? "changed" : ""}"><td>${this.varLink(L.registers[k])}</td><td>${st[k] === "" ? "⊥" : ui.esc(st[k])}</td></tr>`;
      }
    }
    document.getElementById("replay-registers").innerHTML = h + "</table>";
    this.decorateReplay();
  },
  play() {
    const r = this.replay;
    if (r.playing) { this.pause(); return; }
    const tick = () => {
      if (!this.step()) return;
      r.playing = setTimeout(tick, +document.getElementById("rp-speed").value);
    };
    r.playing = setTimeout(tick, 0);
  },
  pause() { if (this.replay && this.replay.playing) { clearTimeout(this.replay.playing); this.replay.playing = null; } },

  /// compact: the runs on the parametric automata, one transaction a step (by default); fine: every step
  mode: "compact",
  render(c0) {
    this.full = c0;
    const c = this.mode === "fine" && c0.lts_fine ? Object.assign({}, c0, { lts: c0.lts_fine }) : c0;
    const b = document.getElementById("runs-mode");
    if (b) b.textContent = this.mode === "fine" ? "every step" : "compact";
    if (!c.lts) {
      document.getElementById("runs-conditions").innerHTML = '<div class="placeholder">No runs: the composition was refused (see the report).</div>';
      return;
    }
    this.prepare(c);
    this.into = Array.from({ length: c.lts.stores.length }, () => []);
    c.lts.edges.forEach((e, i) => this.into[e[1]].push(i));
    this.renderConditions();
    this.initReplay();
    this.draw();
  },
};

ide.onCompiled(c => { if (c.compiled) runsView.render(c); });
window.addEventListener("tab-shown", e => {
  if (e.detail !== "runs" || !runsView.L) return;
  if (runsView.stale || !runsView.cy) runsView.draw();
  else { runsView.cy.resize(); runsView.cy.fit(undefined, 30); }
});
document.getElementById("runs-expand").onclick = () => {
  const L = runsView.L;
  if (!L) return;
  for (const s of L.services) runsView.expanded.add("svc:" + s.name);
  runsView.draw();
};
document.getElementById("runs-collapse").onclick = () => { runsView.expanded = new Set(); runsView.draw(); };
document.getElementById("runs-mode").onclick = () => {
  if (!runsView.full) return;
  runsView.mode = runsView.mode === "fine" ? "compact" : "fine";
  runsView.stale = true;
  runsView.render(runsView.full);
};
document.getElementById("runs-fit").onclick = () => runsView.cy && runsView.cy.fit(undefined, 30);
document.getElementById("rp-step").onclick = () => runsView.replay && runsView.step();
document.getElementById("rp-back").onclick = () => runsView.replay && runsView.back();
document.getElementById("rp-play").onclick = () => runsView.replay && runsView.play();
document.getElementById("rp-reset").onclick = () => runsView.replay && runsView.resetReplay();

// ------------------------------------------------------------ the clients' use cases: a function, its arguments
const clientsForm = {
  /// the functions of the deployed services (a client is offered those of the service it is connected to), with their parameters' ranges
  functions(c) {
    const out = [];
    for (const sv of (c.deployed && c.deployed.services) || [])
      for (const f of sv.functions) {
        if (f.params.some(p => /concept/.test(p.type))) continue;  // (a record: not from a form)
        out.push({ name: sv.name + "." + f.name, params: f.params.map(p => ({
          name: p.name,
          integer: p.type === "INTEGER",
          lo: p.lo === undefined ? null : p.lo, hi: p.hi === undefined ? null : p.hi,
          lo_open: !!p.lo_open, hi_open: !!p.hi_open,
          range: p.range || "(-∞, +∞)  no requires",
        })) });
      }
    return out;
  },
  /// whether v lies in the parameter's interval (an integer parameter: an integer)
  admits(p, v) {
    if (!Number.isFinite(v)) return false;
    if (p.integer && !Number.isInteger(v)) return false;
    if (p.lo !== null && (p.lo_open ? v <= p.lo : v < p.lo)) return false;
    if (p.hi !== null && (p.hi_open ? v >= p.hi : v > p.hi)) return false;
    return true;
  },
  render(c) {
    const box = document.getElementById("runs-clients");
    const fs = this.functions(c);
    const intents = (c.deployed && c.deployed.intents) || [];
    if (!intents.length) { box.innerHTML = '<div class="placeholder">No client.</div>'; return; }
    box.innerHTML = "";
    for (const i of intents) {
      const div = document.createElement("div");
      div.className = "client-form";
      div.dataset.client = i.name;
      const current = (i.service ? i.service + "." : "") + i.function;
      // only what the client is connected to: the functions of the service its intent calls (its
      // edges in the architecture), less those a pathway forbids it or disables
      const pathways = (c.deployed && c.deployed.pathways) || [];
      const service = n => n.split(".")[0];
      const barred = f => pathways.some(w =>
        (w.kind === "disable" && (w.to === service(f) || w.from === service(f) || w.text === "disable " + service(f))) ||
        (w.kind === "forbid" && w.from === i.name && (w.to === f || w.to === service(f))));
      const own = fs.filter(f => f.name === current || (i.service && service(f.name) === i.service && !barred(f.name)));
      div.innerHTML = `<div class="client-head"><b>${ui.esc(i.name)}</b> calls <select class="client-fn">` +
        own.map(f => `<option ${f.name === current ? "selected" : ""}>${ui.esc(f.name)}</option>`).join("") + `</select></div><div class="client-args"></div>`;
      box.appendChild(div);
      const sel = div.querySelector(".client-fn");
      const args = div.querySelector(".client-args");
      const draw = (values) => {
        const f = fs.find(x => x.name === sel.value);
        args.innerHTML = "";
        (f ? f.params : []).forEach((p, k) => {
          const step = p.integer ? 1 : p.lo !== null && p.hi !== null ? (p.hi - p.lo) / 100 : 0.01;
          // a slider only between two finite bounds (an open one moves in by a step); otherwise a field
          const lo = p.lo === null ? null : p.lo + (p.lo_open ? step : 0);
          const hi = p.hi === null ? null : p.hi - (p.hi_open ? step : 0);
          const given = values && values[k] !== undefined ? Number(values[k]) : NaN;
          let v = Number.isFinite(given) ? given : 0;
          if (!Number.isFinite(given)) { if (lo !== null && v < lo) v = lo; if (hi !== null && v > hi) v = hi; }
          const row = document.createElement("label");
          row.className = "client-arg";
          const bounded = lo !== null && hi !== null && lo <= hi;
          row.innerHTML = `<span>${ui.esc(p.name)}</span>` +
            (bounded ? `<input type="range" min="${lo}" max="${hi}" step="${step}" value="${v}"><output>${v}</output>`
                     : `<input type="number" step="${step}" ${lo !== null ? `min="${lo}"` : ""} ${hi !== null ? `max="${hi}"` : ""} value="${v}"><output></output>`) +
            `<small>${ui.esc(p.range)}</small>`;
          const r = row.querySelector("input"), o = row.querySelector("output");
          const check = () => {
            if (bounded) o.textContent = r.value;
            row.classList.toggle("invalid", !this.admits(p, Number(r.value)));
          };
          r.oninput = check;
          r.dataset.param = JSON.stringify(p);
          check();
          args.appendChild(row);
        });
      };
      draw(sel.value === current ? i.data : null);
      sel.onchange = () => draw(sel.value === current ? i.data : null);
    }
  },
  /// the use cases as intent declarations
  /// the values outside their parameters' intervals ("" if none)
  invalid() {
    const bad = [];
    for (const d of document.querySelectorAll("#runs-clients .client-form"))
      for (const r of d.querySelectorAll(".client-arg input")) {
        const p = JSON.parse(r.dataset.param);
        if (!this.admits(p, Number(r.value))) bad.push(`${d.dataset.client}: ${p.name} = ${r.value} is not in ${p.range}`);
      }
    return bad.join("; ");
  },
  text() {
    return [...document.querySelectorAll("#runs-clients .client-form")].map(d => {
      const vals = [...d.querySelectorAll(".client-arg input")].map(r => r.value);
      return `intent ${d.dataset.client} : ${d.querySelector(".client-fn").value}(${vals.join(", ")});`;
    }).join("\n");
  },
};
ide.onCompiled(c => clientsForm.render(c));
document.getElementById("runs-run").onclick = () => {
  // a value outside its contract would only abort the run: refused here, with the reason
  const bad = clientsForm.invalid();
  if (bad) { ide.status("not run -- " + bad); return; }
  ide.compileNow(clientsForm.text());
};
