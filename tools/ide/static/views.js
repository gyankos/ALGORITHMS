// The dashboard's views: the specification expanded, the ontology alignments, the ontologies
// (entity-relationship diagrams), the component diagram (PlantUML), the report.
"use strict";

// ------------------------------------------------------------ shared
const ui = {
  esc(s) { return String(s == null ? "" : s).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c])); },
  /// a cost in [0, max] as a colour, green (low) to red (high)
  costColour(cost, max) {
    if (cost == null || !isFinite(cost)) return "#999999";
    const t = Math.max(0, Math.min(1, cost / Math.max(max || 1, 1e-9)));
    return `hsl(${Math.round(120 * (1 - t))}, 70%, 40%)`;
  },
  scoreChip(cost, max) {
    return `<span class="score" style="background:${this.costColour(cost, max)}">${cost == null || !isFinite(cost) ? "–" : (+cost).toFixed(3)}</span>`;
  },
  tip: null,
  tipPinned: false,
  showTip(html, x, y) {
    const t = document.getElementById("tooltip");
    t.innerHTML = html;
    t.classList.remove("hidden");
    const w = t.offsetWidth, h = t.offsetHeight;
    t.style.left = Math.min(x + 14, window.innerWidth - w - 8) + "px";
    t.style.top = Math.min(y + 14, window.innerHeight - h - 8) + "px";
  },
  hideTip() { if (!this.tipPinned) document.getElementById("tooltip").classList.add("hidden"); },
  /// tooltips that stay while the pointer is on them (their names are links)
  stickyTip(html, x, y) {
    this.showTip(html, x, y);
    const t = document.getElementById("tooltip");
    this.tipPinned = true;
    clearTimeout(this.tipTimer);
    t.onmouseenter = () => clearTimeout(this.tipTimer);
    t.onmouseleave = () => { this.tipPinned = false; this.hideTip(); };
    this.tipTimer = setTimeout(() => { this.tipPinned = false; this.hideTip(); }, 2500);
  },
  ctrl(e) { return e && (e.ctrlKey || e.metaKey); },
};
document.addEventListener("click", e => {
  const f = e.target.closest("[data-file]");
  if (f) { e.preventDefault(); ide.openFile(f.dataset.file, +f.dataset.line); return; }
  const a = e.target.closest("[data-goto]");
  if (!a) return;
  e.preventDefault();
  const [kind, name, sub] = a.dataset.goto.split("|");
  if (a.dataset.where === "source") ide.gotoSource(name, kind) || specView.goto(kind, name, sub);
  else specView.goto(kind, name, sub);
});

// ------------------------------------------------------------ 1. the specification, expanded
const specView = {
  async render(c) {
    const box = document.getElementById("view-spec");
    box.innerHTML = "";
    if (!c.compiled) {
      box.innerHTML = '<div class="placeholder">The specification has syntax errors: see the problems below.</div>';
      return;
    }
    const holds = new Map((c.report.properties || []).map(p => [p.name, p.holds]));
    const generated = c.blocks.some(b => b.generated);
    const intro = document.createElement("div");
    intro.className = "placeholder";
    intro.style.padding = "8px 14px";
    intro.innerHTML = `The specification <b>${ui.esc(c.report.architecture)}</b> as it is deployed, every injection expanded` +
      (generated ? " — <b>generated</b> from the declarative one: what was derived (locations, services, the functions' While code, the rules over the functions placed) is dashed" : "") +
      `. Ctrl+click a block (or click its header): where it comes from, in the editor. ` +
      `<button id="spec-save">Save it as a file…</button>`;
    box.appendChild(intro);
    intro.querySelector("#spec-save").onclick = async () => {
      const base = ide.relative(ide.rootFile).replace(/\.orch$/, "");
      const path = prompt("Save the specification as deployed (relative to the root folder):", base + ".deployed.orch");
      if (!path) return;
      const text = c.blocks.map(b => b.text.replace(/\n*$/, "")).join("\n\n") + "\n";
      await ide.api("PUT", "/api/file", { path, content: text });
      await ide.loadFiles();
      ide.status("saved " + path);
    };
    for (const b of c.blocks) {
      const div = document.createElement("div");
      div.className = `block k-${b.kind}${b.generated ? " generated" : ""}`;
      div.dataset.kind = b.kind;
      div.dataset.name = b.name;
      const origins = b.origins || [];
      const chip = o => `<a class="var" data-file="${ui.esc(o.file)}" data-line="${o.line}" title="${ui.esc(ide.relative(o.file))}:${o.line}">${ui.esc(o.kind === "property" || o.kind === "equation" ? o.name : ide.relative(o.file) + ":" + o.line)}</a>`;
      let where = "";
      if (b.generated && origins.length) where = "generated from " + origins.slice(0, 8).map(chip).join(", ") + (origins.length > 8 ? ` … (${origins.length})` : "");
      else if (b.generated) where = "derived";
      else if (origins.length) where = origins.map(chip).join(", ");
      let badge = "";
      if (b.kind === "property" && holds.has(b.name)) badge = holds.get(b.name) ? '<span class="badge ok">holds</span>' : '<span class="badge ko">fails</span>';
      if (b.generated) badge += '<span class="badge gen">generated</span>';
      div.innerHTML = `<header><span><span class="kind">${b.kind}</span><b>${ui.esc(b.name)}</b>${badge}</span><span class="where">${where}</span></header><pre></pre>`;
      const pre = div.querySelector("pre");
      pre.textContent = b.text;
      ide.monaco.editor.colorize(b.text, "orchestration", { tabSize: 2 }).then(html => { pre.innerHTML = html; this.reapply(div); });
      const go = e => {
        if (!origins.length) return;
        if (origins.length === 1) { ide.openFile(origins[0].file, origins[0].line); return; }
        // several: choose
        ui.stickyTip(`<h5>${ui.esc(b.name)} comes from</h5>` + origins.map(o => `<div>${chip(o)} <small>${ui.esc(o.kind)}</small></div>`).join(""), e.clientX, e.clientY);
      };
      div.querySelector("header").addEventListener("click", e => { if (!e.target.closest("a")) go(e); });
      div.addEventListener("click", e => { if (ui.ctrl(e) && !e.target.closest("a")) go(e); });
      box.appendChild(div);
    }
  },
  reapply(div) {
    if (div.dataset.highlight) this.highlightIn(div, div.dataset.highlight);
  },
  highlightIn(div, text) {
    const pre = div.querySelector("pre");
    for (const line of pre.querySelectorAll("div, span.hl-line")) line.classList.remove("hl-line");
    if (!text) return;
    // colorize renders lines as <div>s or <br>-separated spans: find the line containing the text
    const lines = pre.querySelectorAll(":scope > div");
    for (const l of lines) if (l.textContent.includes(text)) { l.classList.add("hl-line"); l.scrollIntoView({ block: "center" }); return; }
  },
  goto(kind, name, sub) {
    ide.showTab("spec");
    const box = document.getElementById("view-spec");
    // a concept or a field is in its ontology's block; a variable in its location's; a function in its service's
    let k = kind, n = name, text = sub;
    if (kind === "concept" || kind === "field") { k = "ontology"; n = name.split("/")[0]; text = '"' + name.split("/")[1].split(".").pop() + '"'; }
    if (kind === "variable" || kind === "local") { k = kind === "variable" ? "location" : "service"; n = name.split(".")[0]; text = name.split(".")[1]; }
    if (kind === "function") { k = "service"; n = name.split(".")[0]; text = "function " + name.split(".")[1]; }
    const all = [...box.querySelectorAll(".block")].filter(b => b.dataset.kind === k && b.dataset.name === n);
    const div = all.find(b => b.classList.contains("generated")) || all[0];
    if (!div) return false;
    for (const b of box.querySelectorAll(".flash")) b.classList.remove("flash");
    div.classList.add("flash");
    div.dataset.highlight = text || "";
    div.scrollIntoView({ block: "start" });
    if (text) this.highlightIn(div, text);
    setTimeout(() => div.classList.remove("flash"), 2500);
    return true;
  },
};

// ------------------------------------------------------------ 2. the ontology alignments
const alignView = {
  cy: null, a: null, b: null, c: null,
  render(c) {
    this.c = c;
    const names = (c.deployed ? c.deployed.ontologies : []).map(o => o.name);
    for (const id of ["align-a", "align-b"]) {
      const sel = document.getElementById(id);
      sel.innerHTML = "<option value=''>—</option>" + names.map(n => `<option>${ui.esc(n)}</option>`).join("");
      sel.onchange = () => { this[id === "align-a" ? "a" : "b"] = sel.value || null; this.draw(); };
    }
    if (this.a && !names.includes(this.a)) this.a = null;
    if (this.b && !names.includes(this.b)) this.b = null;
    this.draw();
  },
  pair(a, b) { return (this.c.alignments.pairs || []).find(p => p.a === a && p.b === b); },
  maxCost() {
    let m = 0;
    for (const p of this.c.alignments.pairs || []) for (const x of p.concepts || []) if (x.score != null && isFinite(x.score)) m = Math.max(m, x.score);
    return m || 1;
  },
  ensureCy() {
    if (this.cy) return this.cy;
    this.cy = cytoscape({
      container: document.getElementById("align-graph"),
      
      style: [
        { selector: "node", style: { label: "data(label)", "font-size": 12, "text-valign": "center", "text-halign": "center" } },
        { selector: "node.onto", style: { shape: "round-rectangle", width: 150, height: 44, "background-color": "#e9effc", "border-width": 2, "border-color": "#2f6fdb" } },
        { selector: "node.concept", style: { shape: "ellipse", width: 64, height: 64, "background-color": "#9fbdf0", "text-wrap": "wrap", "text-max-width": 90, "font-weight": 600 } },
        { selector: "node.concept.b", style: { "background-color": "#d6d6d6", "border-style": "dashed", "border-width": 1.5, "border-color": "#777" } },
        { selector: "node.literal", style: { shape: "round-rectangle", width: "label", height: 18, padding: 4, "background-color": "#fff", "border-width": 0, color: "#333", "font-size": 11 } },
        { selector: "node.side", style: { "background-opacity": 0, "border-width": 0, label: "data(label)", "font-size": 18, "font-weight": 700, "text-valign": "top" } },
        { selector: "node.selected-a, node.selected-b", style: { "border-width": 4, "border-color": "#ffbf00" } },
        { selector: "edge", style: { width: 1.2, "line-color": "#9aa9c7", "curve-style": "bezier", label: "data(label)", "font-size": 10, "text-rotation": "autorotate", "text-background-color": "#fff", "text-background-opacity": 0.8 } },
        { selector: "edge.align", style: { "line-style": "dashed", width: 3, "line-color": "data(colour)", "curve-style": "unbundled-bezier", "control-point-distances": [-60], "control-point-weights": [0.5], label: "data(label)", "font-size": 10, color: "data(colour)" } },
        { selector: "edge.pair", style: { width: 4, "line-color": "data(colour)", "target-arrow-shape": "triangle", "target-arrow-color": "data(colour)", "curve-style": "bezier", label: "data(label)" } },
        { selector: "edge.hover, edge.align.hover", style: { width: 6 } },
        { selector: ".divider", style: { "line-color": "#000", width: 2 } },
      ],
    });
    this.cy.on("mouseover", "edge.align, edge.pair", e => {
      e.target.addClass("hover");
      const d = e.target.data();
      ui.showTip(d.tip, e.originalEvent.clientX, e.originalEvent.clientY);
    });
    this.cy.on("mouseout", "edge", e => { e.target.removeClass("hover"); ui.hideTip(); });
    this.cy.on("tap", "node", e => {
      const d = e.target.data();
      if (ui.ctrl(e.originalEvent)) {
        if (d.kind === "ontology") specView.goto("ontology", d.name);
        if (d.kind === "concept") specView.goto("concept", d.name);
        if (d.kind === "field") specView.goto("field", d.name);
        return;
      }
      if (d.kind === "ontology") {
        // the first click chooses A, the second B
        if (!this.a || (this.a && this.b)) { this.a = d.name; this.b = null; }
        else if (d.name !== this.a) this.b = d.name;
        document.getElementById("align-a").value = this.a || "";
        document.getElementById("align-b").value = this.b || "";
        this.draw();
      }
    });
    return this.cy;
  },
  draw() {
    if (!this.c || !document.getElementById("view-align").classList.contains("active")) return;
    const cy = this.ensureCy();
    cy.elements().remove();
    const os = this.c.deployed ? this.c.deployed.ontologies : [];
    const max = this.maxCost();
    const side = document.getElementById("align-side");
    if (!this.a || !this.b) {
      // the overview: the ontologies, and the cost of aligning each pair
      os.forEach((o, i) => cy.add({ data: { id: "o:" + o.name, label: o.name, kind: "ontology", name: o.name }, classes: "onto" + (o.name === this.a ? " selected-a" : "") }));
      for (const p of this.c.alignments.pairs || []) {
        if (p.a > p.b) continue;  // one edge per pair (the cost of a→b)
        cy.add({ data: { id: `p:${p.a}>${p.b}`, source: "o:" + p.a, target: "o:" + p.b, label: p.cost == null ? "" : (+p.cost).toFixed(2), colour: ui.costColour(p.cost, max),
          tip: `<h5>${ui.esc(p.a)} → ${ui.esc(p.b)}</h5>mean concept cost ${p.cost == null ? "–" : (+p.cost).toFixed(3)}<br>${(p.concepts || []).length} concept correspondences` }, classes: "pair" });
      }
      cy.layout({ name: "circle", padding: 60 }).run();
      side.innerHTML = this.usedHtml() || '<div class="placeholder">Click an ontology (A), then another (B).</div>';
      return;
    }
    const oa = os.find(o => o.name === this.a), ob = os.find(o => o.name === this.b);
    const p = this.pair(this.a, this.b);
    const later = [];  // the edges to concepts: after every concept is placed
    const place = (o, which, x0, dir) => {
      cy.add({ data: { id: which, label: (which === "A" ? "KG₁ " : "KG₂ ") + o.name }, classes: "side", position: { x: x0, y: -40 } });
      o.concepts.forEach((c, i) => {
        const y = 40 + i * 150;
        const id = `${which}:${c.name}`;
        cy.add({ data: { id, label: c.name, kind: "concept", name: `${o.name}/${c.name}` }, classes: "concept " + which.toLowerCase(), position: { x: x0, y } });
        c.fields.forEach((f, j) => {
          const n = c.fields.length;
          if (f.concept) {
            const target = `${which}:${f.concept}`;
            later.push({ data: { id: `${id}.${f.name}`, source: id, target, label: f.name + (f.list ? " *" : "") } });
            return;
          }
          const fy = y + (j - (n - 1) / 2) * 26, fx = x0 + dir * 190;
          cy.add({ data: { id: `${id}.${f.name}:lit`, label: `${f.name}: ${f.type}${f.list ? "*" : ""}`, kind: "field", name: `${o.name}/${c.name}.${f.name}` }, classes: "literal", position: { x: fx, y: fy } });
          cy.add({ data: { id: `${id}.${f.name}`, source: id, target: `${id}.${f.name}:lit`, label: "" } });
        });
      });
    };
    place(oa, "A", 0, -1);
    place(ob, "B", 560, 1);
    for (const e of later) if (cy.getElementById(e.data.target).length) cy.add(e);
    const concepts = (p && p.concepts) || [];
    for (const c of concepts) {
      const [sa, sb] = [c.src, c.dst].map(s => s.slice(s.indexOf(".") + 1));
      if (!cy.getElementById("A:" + sa).length || !cy.getElementById("B:" + sb).length) continue;
      const fields = (c.fields || []).map(f => `<tr><td>${ui.esc(f.src.split(".").pop())}</td><td>→</td><td>${ui.esc(f.dst.split(".").pop())}</td><td>${ui.scoreChip(f.score, max)}</td></tr>`).join("");
      cy.add({ data: { id: `x:${sa}>${sb}`, source: "A:" + sa, target: "B:" + sb, label: c.score == null ? "" : (+c.score).toFixed(2), colour: ui.costColour(c.score, max),
        tip: `<h5>${ui.esc(c.src)} ↦ ${ui.esc(c.dst)}</h5>cost ${ui.scoreChip(c.score, max)} (selected)<table>${fields}</table>` }, classes: "align" });
    }
    cy.layout({ name: "preset", fit: true, padding: 40 }).run();
    side.innerHTML = this.detailHtml(p, max) + this.usedHtml();
  },
  detailHtml(p, max) {
    if (!p) return "";
    if (p.error) return `<div class="placeholder">${ui.esc(p.error)}</div>`;
    let rows = "";
    for (const c of p.concepts || []) {
      rows += `<tr class="concept"><td>${ui.esc(c.src)}</td><td>${ui.esc(c.dst)}</td><td>${ui.scoreChip(c.score, max)}</td></tr>`;
      for (const f of c.fields || []) rows += `<tr><td>&nbsp;&nbsp;${ui.esc(f.src.split(".").pop())}</td><td>${ui.esc(f.dst.split(".").pop())}</td><td>${ui.scoreChip(f.score, max)}</td></tr>`;
    }
    return `<h4>${ui.esc(p.a)} → ${ui.esc(p.b)}</h4><p>Mean concept cost (lower is better): ${ui.scoreChip(p.cost, max)}</p>
      <table class="corr"><tr><th>A</th><th>B</th><th>cost</th></tr>${rows || "<tr><td colspan=3>no correspondence</td></tr>"}</table>`;
  },
  usedHtml() {
    const al = this.c.alignments;
    let h = "";
    if ((al.probes || []).length) {
      h += "<h4>Probes resolved by alignment</h4>";
      for (const p of al.probes) h += `<div class="cond ${p.chosen ? "ok" : "ko"}"><b>${ui.esc(p.where)}</b>: probe "${ui.esc(p.probe)}" → <b>${ui.esc(p.chosen || "none")}</b> ${p.exact ? "(exact)" : ui.scoreChip(p.cost, 2)}<br><small>${p.mapping.map(m => ui.esc(m[0] + " ↦ " + m[1])).join(", ")}</small></div>`;
    }
    if ((al.links || []).length) {
      h += "<h4>Connections and the alignments they rest on</h4>";
      for (const l of al.links) h += `<div class="cond"><b>${ui.esc(l.caller)} → ${ui.esc(l.callee)}</b>: ${l.calls.map(ui.esc).join(", ")}<br><small>${l.alignment.length} concept correspondences</small></div>`;
    }
    return h;
  },
};

// ------------------------------------------------------------ 3. the ontologies (accordion of ER diagrams)
const ontoView = {
  render(c) {
    const box = document.getElementById("view-onto");
    box.innerHTML = "";
    const os = c.deployed ? c.deployed.ontologies : [];
    if (!os.length) { box.innerHTML = '<div class="placeholder">No ontology is declared.</div>'; return; }
    os.forEach((o, i) => {
      const d = document.createElement("details");
      d.className = "onto-section";
      d.innerHTML = `<summary>${ui.esc(o.name)} <small>(${o.concepts.length} concepts${o.from === "christine" ? "; the records of the Christine module " + ui.esc(o.name) : o.from === "inferred" ? "; inferred from the fields its service reads and writes: none is declared" : o.derived ? "; derived from the TBox: none is declared" : ""})</small></summary><div class="er"></div>`;
      d.addEventListener("toggle", () => { if (d.open && !d.cy) d.cy = this.er(o, d.querySelector(".er")); });
      box.appendChild(d);
      if (i === 0) d.open = true;
    });
  },
  er(o, el) {
    const els = [];
    for (const c of o.concepts) {
      els.push({ data: { id: "c:" + c.name, label: c.name, kind: "concept", name: `${o.name}/${c.name}` }, classes: "entity" });
      for (const f of c.fields) {
        if (f.concept && f.name === "isa") {
          // C ⊑ D (from the TBox): a generalisation, drawn as an arrow
          els.push({ data: { id: `isa:${c.name}`, source: "c:" + c.name, target: "c:" + f.concept, label: "is a" }, classes: "isa" });
        } else if (f.concept) {
          // containment of another concept (a list of them: 1:N): a relationship
          const r = `r:${c.name}.${f.name}`;
          els.push({ data: { id: r, label: f.name, kind: "field", name: `${o.name}/${c.name}.${f.name}` }, classes: "relationship" });
          els.push({ data: { id: r + ":1", source: "c:" + c.name, target: r, label: "1" } });
          els.push({ data: { id: r + ":2", source: r, target: "c:" + f.concept, label: f.list ? "N" : "1" } });
        } else {
          const a = `a:${c.name}.${f.name}`;
          els.push({ data: { id: a, label: `${f.name}\n${f.type}${f.list ? " (list)" : ""}`, kind: "field", name: `${o.name}/${c.name}.${f.name}` }, classes: "attribute" + (f.list ? " multi" : "") });
          els.push({ data: { id: a + ":e", source: "c:" + c.name, target: a, label: "" } });
        }
      }
    }
    const cy = cytoscape({
      container: el, elements: els, 
      style: [
        { selector: "node", style: { label: "data(label)", "text-valign": "center", "text-halign": "center", "font-size": 11, "text-wrap": "wrap" } },
        { selector: ".entity", style: { shape: "rectangle", width: "label", height: 34, padding: 10, "background-color": "#dbe6fb", "border-width": 2, "border-color": "#2f6fdb", "font-weight": 700, "font-size": 13 } },
        { selector: ".attribute", style: { shape: "ellipse", width: "label", height: 36, padding: 8, "background-color": "#fff", "border-width": 1, "border-color": "#777" } },
        { selector: ".attribute.multi", style: { "border-width": 3, "border-style": "double" } },
        { selector: ".relationship", style: { shape: "diamond", width: 90, height: 50, "background-color": "#fdf0d5", "border-width": 2, "border-color": "#c98a00" } },
        { selector: "edge", style: { width: 1.3, "line-color": "#888", label: "data(label)", "font-size": 10, "curve-style": "bezier" } },
        { selector: "edge.isa", style: { "target-arrow-shape": "triangle", "target-arrow-fill": "hollow", "target-arrow-color": "#2f6fdb", "line-color": "#2f6fdb", width: 2 } },
        { selector: "node:active, node.hover", style: { "overlay-opacity": 0.1 } },
      ],
      layout: { name: o.concepts.length > 1 ? "fcose" : "cose", animate: false, nodeRepulsion: 9000, idealEdgeLength: 70, padding: 20 },
    });
    cy.on("tap", "node", e => {
      const d = e.target.data();
      // the declaration: in the editor (the file it is written in)
      if (!ide.gotoSource(d.name, d.kind)) specView.goto(d.kind, d.name);
    });
    cy.on("mouseover", "node", e => ui.showTip(`<b>${ui.esc(e.target.data("name"))}</b><br><small>click: its declaration</small>`, e.originalEvent.clientX, e.originalEvent.clientY));
    cy.on("mouseout", "node", () => ui.hideTip());
    return cy;
  },
};

// ------------------------------------------------------------ 4. the components (PlantUML)
const compView = {
  /// the object of a service, location or intent in the diagram: shown, flashed
  select(kind, name) {
    ide.showTab("comp");
    const box = document.getElementById("comp-svg");
    const a = [...box.querySelectorAll("a")].find(x => (x.getAttribute("href") || x.getAttribute("xlink:href") || "") === `#${kind}:${name}`);
    if (!a) return false;
    const g = a.querySelector("g") || a;
    for (const f of box.querySelectorAll(".flash")) f.classList.remove("flash");
    g.classList.add("flash");
    a.scrollIntoView({ block: "center", inline: "center" });
    setTimeout(() => g.classList.remove("flash"), 2500);
    return true;
  },
  async render(c) {
    const box = document.getElementById("comp-svg");
    document.getElementById("comp-source").textContent = c.plantuml || "";
    if (!c.plantuml) { box.innerHTML = '<div class="placeholder">Nothing to draw.</div>'; return; }
    if (!ide.plantuml) {
      box.innerHTML = '<div class="placeholder">PlantUML is not available (no Java or no jar: run npm install in tools/ide, or set PLANTUML_JAR). The diagram\'s text is on the right.</div>';
      document.getElementById("comp-side").classList.remove("hidden");
      return;
    }
    box.innerHTML = '<div class="placeholder">Rendering…</div>';
    try {
      const svg = await ide.api("POST", "/api/plantuml", { text: c.plantuml });
      box.innerHTML = svg.replace(/^<\?xml[^>]*>/, "");
    } catch (e) {
      box.innerHTML = `<div class="placeholder">PlantUML: ${ui.esc(e.message)}</div>`;
      return;
    }
    // the links of the elements: their declarations, in the first view
    for (const a of box.querySelectorAll("a")) {
      const href = a.getAttribute("href") || a.getAttribute("xlink:href") || "";
      const m = /^#(\w+):(.*)$/.exec(href);
      if (!m) continue;
      a.removeAttribute("target");
      a.addEventListener("click", e => {
        e.preventDefault();
        const kind = m[1] === "intent" ? "intent" : m[1];
        if (ui.ctrl(e)) ide.gotoSource(m[2], kind) || specView.goto(kind, m[2]);
        else specView.goto(kind, m[2]);
      });
    }
  },
};
document.getElementById("comp-text").onclick = () => document.getElementById("comp-side").classList.toggle("hidden");

// ------------------------------------------------------------ the report
const reportView = {
  render(c) {
    document.getElementById("report-text").textContent = c.report ? c.report.text : "The specification has syntax errors.";
    document.getElementById("report-text").classList.remove("placeholder");
  },
};

// ------------------------------------------------------------ Christine: the private functions of each service
const christineView = {
  render(c) {
    const box = document.getElementById("chr-compiled");
    box.innerHTML = "";
    const fs = c.report && c.report.christine ? c.report.christine : [];
    // (the tab exists only with Christine modules: prover.js)
    if (window.prover) prover.refreshModules();
    if (!fs.length) { box.innerHTML = '<div class="placeholder">No Christine function is called from the services\' functions.</div>'; return; }
    const by = {};
    for (const f of fs) (by[f.service] = by[f.service] || []).push(f);
    for (const [svc, list] of Object.entries(by)) {
      const d = document.createElement("details");
      d.className = "onto-section";
      d.open = true;
      d.innerHTML = `<summary>service ${ui.esc(svc)} <small>(${list.length} private function${list.length > 1 ? "s" : ""}: compiled in, not in its API, not aligned, not callable by clients)</small></summary>`;
      for (const f of list) {
        const sec = document.createElement("div");
        sec.className = "chr-function";
        sec.innerHTML =
          `<h4>${ui.esc(f.name)} <span class="chr-type">: ${ui.esc(f.type)}</span>${f.theorem ? ' <span class="badge ok">theorem: returns 1</span>' : ""}</h4>` +
          `<div class="chr-meta">called from ${f.called_from.map(ui.esc).join(", ")} · certified: at most <b>${ui.esc(f.cost)}</b> blocks · ${ui.esc(f.big_o)}` +
          `${f.notes.length ? "<ul>" + f.notes.map(n => `<li>${ui.esc(n)}</li>`).join("") + "</ul>" : ""}</div>` +
          `<details><summary>the extracted program (first-order, types and proofs erased)</summary><pre class="chr-ir">${ui.esc(f.ir)}</pre></details>` +
          `<pre class="chr-code"></pre>` +
          `<details><summary>the same as the machine the certificate counts (one block per iteration)</summary><pre class="chr-code chr-machine"></pre></details>`;
        const pre = sec.querySelector(".chr-code"), machine = sec.querySelector(".chr-machine");
        const shown = f.structured || f.code;
        if (window.monaco) {
          monaco.editor.colorize(shown, "orchestration", {}).then(html => { pre.innerHTML = html; });
          monaco.editor.colorize(f.code, "orchestration", {}).then(html => { machine.innerHTML = html; });
        } else { pre.textContent = shown; machine.textContent = f.code; }
        d.appendChild(sec);
      }
      box.appendChild(d);
    }
  },
};

// ------------------------------------------------------------ LaTeX: the compiled system (Multi-CCS, registers, ambients)
const latexView = {
  /// the LaTeX without the IDE's wrappers (\htmlData{…}{X} → X): for a paper
  plain(t) {
    let out = "", i = 0;
    while (i < t.length) {
      if (t.startsWith("\\htmlData{", i)) {
        i = t.indexOf("}", i) + 1;  // the data: no brace inside
        // the body: balanced braces, kept without its own
        let depth = 0, j = i;
        for (; j < t.length; j++) {
          if (t[j] === "\\") { j++; continue; }
          if (t[j] === "{") depth++;
          else if (t[j] === "}" && --depth === 0) break;
        }
        out += this.plain(t.slice(i + 1, j));
        i = j + 1;
      } else out += t[i++];
    }
    return out;
  },
  tex(el, t) {
    try {
      katex.render(t, el, { displayMode: true, throwOnError: false, strict: false, trust: ctx => ctx.command === "\\htmlData", maxExpand: 100000 });
    } catch (e) {
      el.textContent = t;
    }
  },
  render(c) {
    const box = document.getElementById("view-latex");
    box.innerHTML = "";
    const L = c.latex;
    if (!L || !window.katex) { box.innerHTML = '<div class="placeholder">Compile (▶): the compiled system appears here.</div>'; return; }
    this.L = L;
    const head = document.createElement("div");
    head.className = "tex-head";
    head.innerHTML = `The system as compiled: Multi-CCS with registers (FRA) in finite-control ambients (a location, a client, a messenger each an ambient). ` +
      `<small>Hover an action: its statement; click it: the statement in the editor. Click a definition's name: its component. Click a reference: its definition.</small> ` +
      `<button id="tex-copy" title="The LaTeX of all of it (amsmath), without the IDE's links">Copy LaTeX</button>`;
    box.appendChild(head);
    const section = (title, open) => {
      const d = document.createElement("details");
      d.className = "onto-section";
      d.open = open;
      d.innerHTML = `<summary>${title}</summary>`;
      box.appendChild(d);
      return d;
    };
    const sys = section("The global system", true);
    const se = document.createElement("div");
    se.className = "tex-eq";
    sys.appendChild(se);
    this.tex(se, "\\mathit{System} \\triangleq " + L.system);
    // the definitions, by component (servers, their functions and continuations), clients, locks, openers
    const groups = new Map();
    for (const d of L.defs) {
      const g = d.kind === "client" ? "client " + d.component : d.kind === "lock" ? "locks of " + d.component : d.kind === "opener" ? "openers" : "component " + d.component;
      if (!groups.has(g)) groups.set(g, []);
      groups.get(g).push(d);
    }
    for (const [g, ds] of [...groups.entries()].sort()) {
      const s = section(ui.esc(g) + ` <small>${ds.length} definition${ds.length > 1 ? "s" : ""}</small>`, g.startsWith("component"));
      for (const d of ds) {
        const e = document.createElement("div");
        e.className = "tex-eq";
        e.dataset.defname = d.name;
        s.appendChild(e);
        this.tex(e, d.tex);
      }
    }
    const regs = section(`Registers <small>${L.registers.length}</small>`, false);
    regs.insertAdjacentHTML("beforeend", '<table class="tex-regs"><tr><th>register</th><th>owner (ambient)</th><th>private to</th><th>initial</th><th></th></tr>' +
      L.registers.map(r => `<tr><td><code>${ui.esc(r.name)}</code></td><td>${ui.esc(r.owner)}</td><td>${ui.esc(r.private_to || "— (shared in its location)")}</td><td>${ui.esc(r.init)}</td><td>${r.travels ? "a messenger's payload" : ""}</td></tr>`).join("") + "</table>");
    // hover and click
    box.onmouseover = ev => {
      const a = ev.target.closest("[data-line]");
      if (!a) { ui.hideTip(); return; }
      const at = L.lines[a.dataset.line];
      ui.showTip(`<b>${ui.esc(a.dataset.fn || "")}</b> ${at ? ui.esc(at[0].split("/").pop()) + ":" + at[1] : "line " + a.dataset.line}`, ev.clientX, ev.clientY);
    };
    box.onmouseleave = () => ui.hideTip();
    box.onclick = ev => {
      const line = ev.target.closest("[data-line]");
      if (line) {
        const at = L.lines[line.dataset.line];
        if (at) ide.openFile(at[0], at[1]);
        return;
      }
      const ref = ev.target.closest("[data-ref]");
      if (ref) {
        const target = box.querySelector(`.tex-eq[data-defname="${CSS.escape(ref.dataset.ref.replace(/_/g, "_"))}"]`) ||
          [...box.querySelectorAll(".tex-eq")].find(e => e.dataset.defname.replace(/[ ,={}]/g, "_") === ref.dataset.ref);
        if (target) {
          target.closest("details").open = true;
          target.scrollIntoView({ block: "center" });
          target.classList.add("flash");
          setTimeout(() => target.classList.remove("flash"), 1500);
        }
        return;
      }
      const def = ev.target.closest("[data-def]");
      if (def) {
        const d = L.defs.find(x => x.name.replace(/[ ,={}]/g, "_") === def.dataset.def);
        if (!d) return;
        // the component's object in the Components diagram (a client: its actor; a lock or opener: its location)
        const kind = d.kind === "client" ? "intent" : d.kind === "lock" || d.kind === "opener" ? "location" : "service";
        const name = d.kind === "opener" && d.component.startsWith("client_") ? d.component.slice(7) : d.component;
        compView.select(d.kind === "opener" && d.component.startsWith("client_") ? "intent" : kind, name);
      }
    };
    document.getElementById("tex-copy").onclick = () => {
      const all = "\\begin{align*}\n\\mathit{System} &\\triangleq " + this.plain(L.system) + "\\\\\n" +
        L.defs.map(d => this.plain(d.tex).replace(" \\triangleq ", " &\\triangleq ")).join("\\\\\n") + "\n\\end{align*}\n";
      navigator.clipboard.writeText(all).then(() => ide.status("LaTeX copied"), () => ide.status("could not copy"));
    };
  },
};

// ------------------------------------------------------------ Parametric: functions and clients as automata (FRA)
const parametricView = {
  render(c) {
    const box = document.getElementById("view-parametric");
    box.innerHTML = "";
    const ls = c.report && c.report.parametric ? c.report.parametric : [];
    if (!ls.length) { box.innerHTML = '<div class="placeholder">Compile (▶): the deployed functions and clients appear here.</div>'; return; }
    const total = ls.reduce((n, l) => n + l.nodes, 0), edges = ls.reduce((n, l) => n + l.edges.length, 0);
    const head = document.createElement("div");
    head.className = "par-head";
    head.innerHTML = `<b>${ls.length}</b> automata, <b>${total}</b> states, <b>${edges}</b> transitions in all ` +
      `<small>(registers with no value, as in fresh-register automata; a transition is a transaction: [guard] {updates} and at most one call; ` +
      `a loop is a cycle; they compose by their calls -- the runs of the data, ${c.report.states} states, are one instantiation)</small>`;
    box.appendChild(head);
    for (const l of ls) {
      const d = document.createElement("details");
      d.className = "onto-section par-auto";
      d.open = ls.length <= 8;
      const params = l.registers.slice(0, l.parameters).join(", ");
      d.innerHTML = `<summary>${ui.esc(l.name)}(${ui.esc(params)})${l.location ? " <small>at " + ui.esc(l.location) + "</small>" : ""} ` +
        `<small>${l.nodes} states, ${l.edges.length} transitions; registers ${l.registers.map(ui.esc).join(", ")}</small></summary>`;
      const graph = document.createElement("div");
      graph.className = "par-graph";
      graph.style.height = Math.min(320, 110 + 30 * l.nodes) + "px";
      d.appendChild(graph);
      const list = document.createElement("pre");
      list.className = "par-list";
      list.textContent = l.edges.map((e, i) => `t${i}  q${e.src}${e.src === l.initial ? "(start)" : ""} -> q${e.dst}${e.dst === l.final ? "(end)" : ""}: ${e.label}`).join("\n");
      d.appendChild(list);
      box.appendChild(d);
      const draw = () => {
        if (graph.dataset.drawn || !window.cytoscape) return;
        graph.dataset.drawn = "1";
        const els = [];
        for (let q = 0; q < l.nodes; q++) els.push({ data: { id: "q" + q, label: "q" + q, kind: q === l.initial ? "start" : q === l.final ? "end" : "" } });
        // (the transitions by name on the graph, in full in the list)
        l.edges.forEach((e, i) => els.push({ data: { id: "e" + i, source: "q" + e.src, target: "q" + e.dst, label: "t" + i, full: e.label, call: e.action ? "1" : "" } }));
        const cy = cytoscape({
          container: graph, elements: els, userZoomingEnabled: false,
          layout: { name: "dagre", rankDir: "LR", nodeSep: 40, rankSep: 70 },
          style: [
            { selector: "node", style: { label: "data(label)", "text-valign": "center", "background-color": "#e8eef7", "border-width": 1, "border-color": "#7a8ca8", width: 34, height: 34, "font-size": 11 } },
            { selector: "node[kind = 'start']", style: { "border-width": 3 } },
            { selector: "node[kind = 'end']", style: { "background-color": "#dff0df", "border-style": "double", "border-width": 4 } },
            { selector: "edge", style: { label: "data(label)", "curve-style": "bezier", "target-arrow-shape": "triangle", "font-size": 11, "text-wrap": "wrap", "text-max-width": 260, "text-background-color": "#fff", "text-background-opacity": 0.85, width: 1.2, "line-color": "#999", "target-arrow-color": "#999" } },
            { selector: "edge[call = '1']", style: { "line-color": "#2a6fdb", "target-arrow-color": "#2a6fdb", width: 2 } },
          ],
        });
        // hovering a transition: its transaction
        cy.on("mouseover", "edge", ev => ui.showTip(`<b>${ev.target.data("label")}</b> ${ui.esc(ev.target.data("full"))}`, ev.originalEvent.clientX, ev.originalEvent.clientY));
        cy.on("mouseout", "edge", () => ui.hideTip());
      };
      // (drawn when visible: the tab shown and the automaton open)
      const visible = () => box.classList.contains("active") && d.open;
      if (visible()) requestAnimationFrame(draw);
      d.addEventListener("toggle", () => { if (visible()) draw(); });
      window.addEventListener("tab-shown", ev => { if (ev.detail === "parametric" && d.open) requestAnimationFrame(draw); });
    }
  },
};

ide.onCompiled(c => {
  specView.render(c);
  christineView.render(c);
  latexView.render(c);
  parametricView.render(c);
  if (!c.compiled) return;
  alignView.render(c);
  ontoView.render(c);
  compView.render(c);
  reportView.render(c);
});
window.addEventListener("tab-shown", e => {
  if (e.detail === "align" && alignView.c) { alignView.draw(); if (alignView.cy) alignView.cy.resize(); }
  if (e.detail === "onto") for (const d of document.querySelectorAll(".onto-section")) if (d.cy) { d.cy.resize(); d.cy.fit(); }
});
