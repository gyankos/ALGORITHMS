// The IDE: files, the editor, the outline (injections, diagnostics, symbols), compilation, the tabs.
"use strict";

const ide = {
  monaco: null, editor: null,
  root: "",                 // the root folder (absolute)
  files: [],                // its specification files (relative)
  keywords: [],
  plantuml: false,
  rootFile: null,           // the file compiled (absolute): the one opened, whose injections are crawled
  currentFile: null,        // the file in the editor
  models: new Map(),        // absolute path -> { model, saved }
  outline: null,            // the last outline of rootFile
  symbols: null,            // the last symbols that parsed (kept while the text being typed does not)
  declarations: [],         // the same, for the declarations
  compiled: null,           // the last compilation
  listeners: { compiled: [] },

  // ------------------------------------------------------------ paths
  dirname(p) { return p.replace(/\/[^/]*$/, "") || "/"; },
  normalize(p) {
    const out = [];
    for (const part of p.split("/")) {
      if (part === "" || part === ".") continue;
      if (part === "..") out.pop(); else out.push(part);
    }
    return "/" + out.join("/");
  },
  resolve(from, written) { return written.startsWith("/") ? this.normalize(written) : this.normalize(this.dirname(from) + "/" + written); },
  absolute(rel) { return this.normalize(this.root + "/" + rel); },
  relative(abs) { return abs.startsWith(this.root + "/") ? abs.slice(this.root.length + 1) : abs; },
  relativeTo(from, rel) {
    // the path of root-relative `rel` as written in a file at `from`
    const a = this.dirname(from).split("/").filter(Boolean), b = this.absolute(rel).split("/").filter(Boolean);
    let i = 0;
    while (i < a.length && i < b.length && a[i] === b[i]) i++;
    return [...a.slice(i).map(() => ".."), ...b.slice(i)].join("/");
  },

  // ------------------------------------------------------------ server
  async api(method, url, body) {
    const r = await fetch(url, { method, headers: body ? { "Content-Type": "application/json" } : {}, body: body ? JSON.stringify(body) : undefined });
    if (!r.ok) {
      let m = r.statusText;
      try { m = (await r.json()).detail || m; } catch (e) { /* not JSON */ }
      throw new Error(m);
    }
    return (r.headers.get("content-type") || "").includes("json") ? r.json() : r.text();
  },
  status(text, busy) {
    const s = document.getElementById("status");
    s.textContent = text || "";
    s.classList.toggle("busy", !!busy);
  },
  buffers() {
    const out = {};
    for (const [p, m] of this.models) if (m.model.getValue() !== m.saved) out[p] = m.model.getValue();
    return out;
  },

  // ------------------------------------------------------------ files and models
  /// a Christine module (injected with @inject "file.christine") is edited as Christine
  languageOf(path) { return /\.christine$/.test(path) ? "christine" : "orchestration"; },
  async ensureModel(path) {
    if (this.models.has(path)) return this.models.get(path).model;
    let content = "";
    try { content = (await this.api("GET", "/api/file?path=" + encodeURIComponent(path))).content; } catch (e) { content = ""; }
    const model = this.monaco.editor.createModel(content, this.languageOf(path), this.monaco.Uri.file(path));
    const entry = { model, saved: content };
    this.models.set(path, entry);
    model.onDidChangeContent(() => { this.refreshDirty(); this.scheduleOutline(); });
    return model;
  },
  async openFile(path, line, asRoot) {
    const model = await this.ensureModel(path);
    if (asRoot || !this.rootFile) this.rootFile = path;
    this.currentFile = path;
    this.editor.setModel(model);
    this.showTab("editor");
    if (line) {
      this.editor.revealLineInCenter(line);
      this.editor.setPosition({ lineNumber: line, column: 1 });
      this.editor.deltaDecorations([], [{ range: new this.monaco.Range(line, 1, line, 1), options: { isWholeLine: true, className: "flash-line" } }]);
    }
    this.editor.focus();
    this.refreshDirty();
    this.renderInjections();
    if (asRoot || path === this.rootFile) this.runOutline();
  },
  refreshDirty() {
    const el = document.getElementById("file-name");
    const m = this.currentFile && this.models.get(this.currentFile);
    el.textContent = this.currentFile ? this.relative(this.currentFile) + (this.rootFile && this.rootFile !== this.currentFile ? "  (injected into " + this.relative(this.rootFile) + ")" : "") : "";
    el.classList.toggle("dirty", !!(m && m.model.getValue() !== m.saved));
  },
  async save(path) {
    path = path || this.currentFile;
    const m = this.models.get(this.currentFile);
    if (!m) return;
    await this.api("PUT", "/api/file", { path, content: m.model.getValue() });
    if (path !== this.currentFile) {
      // saved as another file: that is the one open now
      this.models.delete(this.currentFile);
      const model = this.monaco.editor.createModel(m.model.getValue(), this.languageOf(path), this.monaco.Uri.file(path));
      m.model.dispose();
      this.models.set(path, { model, saved: model.getValue() });
      model.onDidChangeContent(() => { this.refreshDirty(); this.scheduleOutline(); });
      if (this.rootFile === this.currentFile) this.rootFile = path;
      this.currentFile = path;
      this.editor.setModel(model);
    } else {
      m.saved = m.model.getValue();
    }
    this.refreshDirty();
    await this.loadFiles();
    this.status("saved " + this.relative(path));
  },
  async loadFiles() {
    const r = await this.api("GET", "/api/files");
    this.files = r.files;
    const ul = document.createElement("ul");
    for (const f of r.files) {
      const li = document.createElement("li");
      const n = document.createElement("span");
      n.className = "node" + (this.absolute(f) === this.rootFile ? " current" : "");
      n.textContent = f;
      n.title = "Open " + f + " (and crawl its injections)";
      n.onclick = () => this.openFile(this.absolute(f), null, true);
      li.appendChild(n);
      ul.appendChild(li);
    }
    const box = document.getElementById("file-list");
    box.innerHTML = "";
    box.appendChild(ul);
  },

  // ------------------------------------------------------------ the outline: injections, diagnostics, symbols
  outlineTimer: null,
  scheduleOutline() {
    clearTimeout(this.outlineTimer);
    this.outlineTimer = setTimeout(() => this.runOutline(), 400);
  },
  async runOutline() {
    if (!this.rootFile) return;
    try {
      this.outline = await this.api("POST", "/api/outline", { path: this.rootFile, buffers: this.buffers() });
    } catch (e) {
      this.status("outline: " + e.message);
      return;
    }
    this.keepGood(this.outline);
    // the files injected: models for them (for the hints, Ctrl+click and the markers)
    for (const f of this.outline.files || []) if (f) await this.ensureModel(f);
    this.renderInjections();
    this.renderDiagnostics(this.outline.diagnostics || [], []);
  },
  keepGood(o) {
    if (o && o.symbols) this.symbols = o.symbols;
    if (o && o.declarations && o.declarations.length) this.declarations = o.declarations;
  },
  findInjection(path, node) {
    node = node || (this.outline && this.outline.injections);
    if (!node) return null;
    if (node.file === path) return node;
    for (const c of node.children || []) {
      const r = this.findInjection(path, c);
      if (r) return r;
    }
    return null;
  },
  renderInjections() {
    const box = document.getElementById("inject-tree");
    box.innerHTML = "";
    const root = this.outline && this.outline.injections;
    if (!root) {
      box.textContent = this.rootFile ? this.relative(this.rootFile) : "(no file open)";
      return;
    }
    const make = (node, depth) => {
      const li = document.createElement("li");
      const t = document.createElement("span");
      t.className = "toggle";
      const kids = node.children || [];
      t.textContent = kids.length ? "▾" : "";
      const n = document.createElement("span");
      n.className = "node" + (node.file === this.currentFile ? " current" : "") + (node.error ? " error" : "");
      n.textContent = depth === 0 ? this.relative(node.file) : node.written;
      n.title = node.error ? node.error : node.file + (node.from ? `\ninjected at ${this.relative(node.from)}:${node.line}` : "");
      n.onclick = () => {
        if (node.error && node.from) this.openFile(node.from, node.line);
        else this.openFile(node.file);
      };
      li.appendChild(t);
      li.appendChild(n);
      if (node.from) {
        const w = document.createElement("span");
        w.className = "where";
        w.textContent = "  :" + node.line;
        li.appendChild(w);
      }
      if (kids.length) {
        const ul = document.createElement("ul");
        for (const c of kids) ul.appendChild(make(c, depth + 1));
        li.appendChild(ul);
        t.onclick = () => { ul.classList.toggle("hidden"); t.textContent = ul.classList.contains("hidden") ? "▸" : "▾"; };
      }
      return li;
    };
    const ul = document.createElement("ul");
    ul.appendChild(make(root, 0));
    box.appendChild(ul);
  },
  renderDiagnostics(diags, reportErrors) {
    const byFile = new Map();
    for (const d of diags) {
      if (!byFile.has(d.file)) byFile.set(d.file, []);
      const model = this.models.get(d.file) && this.models.get(d.file).model;
      let end = d.endColumn || d.column + 1;
      if (model && !d.endColumn) {
        // the word at the error
        const w = model.getWordAtPosition({ lineNumber: d.line, column: d.column });
        end = w ? w.endColumn : Math.min(model.getLineMaxColumn(d.line), d.column + 1);
        if (end <= d.column) end = model.getLineMaxColumn(d.line);
      }
      byFile.get(d.file).push({ severity: this.monaco.MarkerSeverity.Error, message: d.message, startLineNumber: d.line, startColumn: d.column, endLineNumber: d.line, endColumn: end });
    }
    for (const [p, m] of this.models) {
      this.monaco.editor.setModelMarkers(m.model, "orchestration", byFile.get(p) || []);
      this.monaco.editor.setModelMarkers(m.model, "christine", []);
    }
    const list = document.getElementById("problems-list");
    list.innerHTML = "";
    for (const d of diags) {
      const div = document.createElement("div");
      div.className = "error";
      div.textContent = `${this.relative(d.file)}:${d.line}:${d.column}: ${d.message}`;
      div.onclick = () => this.openFile(d.file, d.line);
      list.appendChild(div);
    }
    for (const e of reportErrors) {
      const div = document.createElement("div");
      div.className = "warning";
      div.textContent = e;
      // "file.orch:N" (or a Christine module's "file.christine:N"): that line, in the editor
      const m = /([\w.\-\/]+\.(?:orch|christine)):(\d+)(?::(\d+))?/.exec(e);
      const file = m && [...this.models.keys()].find(p => p === m[1] || p.endsWith("/" + m[1].split("/").pop()));
      div.onclick = () => file ? this.openFile(file, +m[2]) : this.showTab("report");
      if (file && /\.christine$/.test(file)) {
        // the checker refused the module: marked in it
        const model = this.models.get(file).model;
        const line = +m[2];
        this.monaco.editor.setModelMarkers(model, "christine", [{ severity: this.monaco.MarkerSeverity.Error, message: e,
          startLineNumber: line, startColumn: 1, endLineNumber: line, endColumn: model.getLineMaxColumn(line) }]);
      }
      list.appendChild(div);
    }
    if (!diags.length && !reportErrors.length && this.compiled && this.compiled.report && this.compiled.report.certified) {
      const div = document.createElement("div");
      div.className = "info";
      div.textContent = "certified: composed, verified, deadlock-free; every property and pathway holds";
      list.appendChild(div);
    }
  },

  // ------------------------------------------------------------ compilation
  /// intents: the clients' use cases instantiated (the Runs' form), replacing the specification's for this run
  async compileNow(intents) {
    if (!this.rootFile) return;
    this.status("compiling " + this.relative(this.rootFile) + "…", true);
    const t0 = performance.now();
    try {
      this.compiled = await this.api("POST", "/api/compile", { path: this.rootFile, buffers: this.buffers(), intents: typeof intents === "string" ? intents : "" });
    } catch (e) {
      this.status("compilation failed: " + e.message);
      return;
    }
    this.outline = this.compiled;
    this.keepGood(this.compiled);
    this.renderInjections();
    const rep = this.compiled.report;
    this.renderDiagnostics(this.compiled.diagnostics || [], rep ? rep.errors : []);
    const secs = ((performance.now() - t0) / 1000).toFixed(1);
    if (!this.compiled.compiled) this.status(`syntax errors (${secs} s)`);
    else this.status(`${rep.certified ? "certified" : "not certified"} · ${rep.states} states, ${rep.transitions} transitions (${secs} s)`);
    for (const f of this.listeners.compiled) {
      try { f(this.compiled); } catch (e) { console.error(e); }
    }
  },
  onCompiled(f) { this.listeners.compiled.push(f); },

  // ------------------------------------------------------------ navigation
  showTab(name) {
    for (const b of document.querySelectorAll("#tabs button")) b.classList.toggle("active", b.dataset.tab === name);
    for (const v of document.querySelectorAll(".view")) v.classList.toggle("active", v.id === "view-" + name);
    if (name === "editor" && this.editor) this.editor.layout();
    window.dispatchEvent(new CustomEvent("tab-shown", { detail: name }));
  },
  /// the declaration of a name (kind optional), in the last outline
  declaration(name, kind) {
    return this.declarations.find(d => d.name === name && (!kind || d.kind === kind)) || null;
  },
  gotoSource(name, kind) {
    const d = this.declaration(name, kind);
    if (d) this.openFile(d.file, d.line);
    return !!d;
  },
};

// ------------------------------------------------------------ start
window.addEventListener("load", async () => {
  const cfg = await ide.api("GET", "/api/config");
  ide.root = cfg.root;
  ide.keywords = cfg.keywords;
  ide.plantuml = cfg.plantuml;
  document.getElementById("root-name").textContent = cfg.root;
  require.config({ paths: { vs: "/vendor/monaco-editor/min/vs" } });
  require(["vs/editor/editor.main"], async () => {
    ide.monaco = window.monaco;
    registerOrchestration(ide.monaco, ide);
    ide.editor = ide.monaco.editor.create(document.getElementById("editor"), {
      language: "orchestration", theme: "orchestration", automaticLayout: true, fontSize: 13,
      minimap: { enabled: true }, renderWhitespace: "none", glyphMargin: false,
    });
    ide.editor.addCommand(ide.monaco.KeyMod.CtrlCmd | ide.monaco.KeyCode.KeyS, () => ide.save());
    ide.editor.addCommand(ide.monaco.KeyCode.F5, () => ide.compileNow());
    await ide.loadFiles();
    const start = new URLSearchParams(location.search).get("file") || ide.files.find(f => /ecs_shooter/.test(f)) || ide.files[0];
    if (start) await ide.openFile(ide.absolute(start), null, true);
    if (new URLSearchParams(location.search).get("compile")) ide.compileNow();
    window.dispatchEvent(new Event("ide-ready"));
  });

  for (const b of document.querySelectorAll("#tabs button")) b.onclick = () => ide.showTab(b.dataset.tab);
  document.getElementById("btn-compile").onclick = () => ide.compileNow();
  document.getElementById("btn-save").onclick = () => ide.save();
  document.getElementById("btn-new").onclick = async () => {
    let n = 1;
    while (ide.files.includes(`untitled${n}.orch`)) n++;
    const path = ide.absolute(`untitled${n}.orch`);
    const model = ide.monaco.editor.createModel(`architecture Untitled${n};\n\n`, "orchestration", ide.monaco.Uri.file(path));
    ide.models.set(path, { model, saved: null });
    model.onDidChangeContent(() => { ide.refreshDirty(); ide.scheduleOutline(); });
    ide.rootFile = path;
    ide.currentFile = path;
    ide.editor.setModel(model);
    ide.outline = null;
    ide.refreshDirty();
    ide.renderInjections();
    ide.showTab("editor");
  };
  const openDlg = document.getElementById("open-dialog");
  document.getElementById("btn-open").onclick = () => {
    const sel = document.getElementById("open-list");
    sel.innerHTML = "";
    for (const f of ide.files) sel.add(new Option(f, f));
    openDlg.showModal();
  };
  openDlg.addEventListener("close", () => {
    const v = document.getElementById("open-list").value;
    if (openDlg.returnValue === "ok" && v) ide.openFile(ide.absolute(v), null, true);
  });
  document.getElementById("open-list").ondblclick = () => openDlg.close("ok");
  const saveDlg = document.getElementById("saveas-dialog");
  document.getElementById("btn-saveas").onclick = () => {
    document.getElementById("saveas-path").value = ide.currentFile ? ide.relative(ide.currentFile) : "new.orch";
    saveDlg.showModal();
  };
  saveDlg.addEventListener("close", () => {
    const v = document.getElementById("saveas-path").value.trim();
    if (saveDlg.returnValue === "ok" && v) ide.save(ide.absolute(v)).catch(e => ide.status("save failed: " + e.message));
  });
  // Generate CAF (C++): a folder of this machine, the project written there by the server
  const cafDlg = document.getElementById("caf-dialog");
  const cafDir = document.getElementById("caf-dir"), cafList = document.getElementById("caf-list"), cafResult = document.getElementById("caf-result");
  let cafParent = null, cafHome = null;
  const cafBrowse = async path => {
    try {
      const d = await ide.api("GET", "/api/dirs?path=" + encodeURIComponent(path || ""));
      cafDir.value = d.path;
      cafParent = d.parent;
      cafHome = d.home;
      cafList.innerHTML = "";
      for (const n of d.dirs) cafList.add(new Option(n + "/", n));
    } catch (e) {
      cafResult.className = "error";
      cafResult.textContent = e.message;
    }
  };
  document.getElementById("btn-caf").onclick = () => {
    if (!ide.rootFile) { ide.status("no specification open"); return; }
    cafResult.textContent = "";
    cafResult.className = "";
    document.getElementById("caf-new").value = (ide.rootFile.split("/").pop() || "arch").replace(/\.orch$/, "") + "_caf";
    cafBrowse(cafDir.value || "");
    cafDlg.showModal();
  };
  cafList.ondblclick = () => { if (cafList.value) cafBrowse(cafDir.value.replace(/\/$/, "") + "/" + cafList.value); };
  cafDir.onkeydown = e => { if (e.key === "Enter") { e.preventDefault(); cafBrowse(cafDir.value); } };
  document.getElementById("caf-up").onclick = () => { if (cafParent) cafBrowse(cafParent); };
  document.getElementById("caf-home").onclick = () => cafBrowse(cafHome || "~");
  document.getElementById("caf-ok").onclick = async () => {
    const sub = document.getElementById("caf-new").value.trim();
    const base = cafDir.value.replace(/\/$/, "") + (cafList.value && !sub ? "/" + cafList.value : "");
    const dir = sub ? base + "/" + sub : base;
    cafResult.className = "";
    cafResult.textContent = "deploying and generating…";
    ide.status("generating the CAF project…", true);
    try {
      const r = await ide.api("POST", "/api/caf", { path: ide.rootFile, dir, buffers: ide.buffers() });
      if (r.errors.length) {
        cafResult.className = "error";
        cafResult.textContent = r.errors.join("\n");
        ide.status("CAF project not generated");
      } else {
        cafResult.textContent = `${r.files.length} files written to ${r.dir}` + (r.certified ? "" : "\n(the architecture is not certified: the project runs it as deployed)") +
          `\n\ncd ${r.dir} && make && make run`;
        ide.status("CAF project written to " + r.dir);
      }
    } catch (e) {
      cafResult.className = "error";
      cafResult.textContent = e.message;
      ide.status("");
    }
  };
  window.addEventListener("keydown", e => {
    if (e.key === "F5") { e.preventDefault(); ide.compileNow(); }
    if ((e.ctrlKey || e.metaKey) && e.key === "s") { e.preventDefault(); ide.save(); }
    if ((e.ctrlKey || e.metaKey) && e.key === "o") { e.preventDefault(); document.getElementById("btn-open").click(); }
  });
});
