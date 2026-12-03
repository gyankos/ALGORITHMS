// The Christine tab: an interactive prover à la Matita.
//   * the script (a christine { … } block of a file, or a whole .christine file) in an editor of its
//     own, synchronised with the file's: editing either edits the other;
//   * the locked region (green): the sentences executed; ▶ executes the next one, ◀ undoes the
//     last, ↧ goes to the cursor (forward or back), ⏮ / ⏭ the start / the whole script; editing
//     inside the locked region undoes down to the edit, as Matita does;
//   * the goals of the proof open, with their hypotheses; a tactic can be tried on them before it
//     is written (and inserted); the sentence being written after the locked region is checked as
//     it is typed (dotted: green if it would execute, red if not), before Qed;
//   * the proof so far as a program (Curry–Howard), in While syntax, its open goals …;
//   * the browser (nCic's): the inductives with their constructors and eliminators, the definitions,
//     the theorems closed or open, the imported ones -- each with its type, text and program.
"use strict";

const prover = {
  editor: null,         // the script's editor (Monaco)
  modules: [],          // the outline's Christine modules: { file, whole, line, column, endLine, endColumn, module }
  current: -1,          // the module shown
  script: null,         // its model: the file's own (a whole .christine file) or a copy of the block
  fileModel: null,      // the file's model (where the block is)
  region: [],           // a block: the decoration that tracks it in the file's model
  syncing: false,
  locked: 0,            // the sentences executed
  last: null,           // the last answer of the prover
  decorations: [],
  nextDecoration: [],
  selected: null,       // the browser's entry shown
  tried: null,          // the tactic tried, and its result

  // ------------------------------------------------------------ modules and models
  /// the modules, from the last outline; the tab is shown only when there is one
  async refreshModules() {
    const o = ide.outline || {};
    const mods = (o.christine || []).filter(m => m.file);
    const compiled = ide.compiled && ide.compiled.report && ide.compiled.report.christine ? ide.compiled.report.christine : [];
    const tab = document.querySelector('#tabs button[data-tab="christine"]');
    if (tab) tab.style.display = mods.length || compiled.length ? "" : "none";
    if (!mods.length && !compiled.length && tab && tab.classList.contains("active")) ide.showTab("spec");
    const key = m => m.file + ":" + (m.line || 0);
    const same = mods.length === this.modules.length && mods.every((m, i) => key(m) === key(this.modules[i]));
    this.modules = mods;
    const sel = document.getElementById("chr-module");
    sel.innerHTML = mods.map((m, i) => `<option value="${i}">${ui.esc(m.module || "module")} — ${ui.esc(ide.relative(m.file))}${m.whole ? "" : ":" + m.line}</option>`).join("");
    if (!mods.length) { this.current = -1; return; }
    if (!same || this.current < 0 || this.current >= mods.length) await this.open(0);
    else sel.value = String(this.current);
  },

  async open(i) {
    this.current = i;
    document.getElementById("chr-module").value = String(i);
    const m = this.modules[i];
    this.fileModel = await ide.ensureModel(m.file);
    if (this.region.length) { try { this.regionModel.deltaDecorations(this.region, []); } catch (e) { /* disposed */ } }
    this.region = [];
    if (m.whole) {
      this.script = this.fileModel;
    } else {
      const range = new ide.monaco.Range(m.line, m.column, m.endLine, m.endColumn);
      this.regionModel = this.fileModel;
      this.region = this.fileModel.deltaDecorations([], [{ range, options: { stickiness: ide.monaco.editor.TrackedRangeStickiness.AlwaysGrowsWhenTypingAtEdges } }]);
      if (!this.copy) {
        this.copy = ide.monaco.editor.createModel("", "christine");
        this.copy.onDidChangeContent(e => this.copyEdited(e));
      }
      this.syncing = true;
      this.copy.setValue(this.fileModel.getValueInRange(range));
      this.syncing = false;
      this.script = this.copy;
    }
    if (!this.watched || !this.watched.has(this.fileModel)) {
      this.watched = this.watched || new Set();
      this.watched.add(this.fileModel);
      const fm = this.fileModel;
      fm.onDidChangeContent(e => this.fileEdited(fm, e));
    }
    this.ensureEditor();
    this.editor.setModel(this.script);
    this.locked = 0;
    this.last = null;
    await this.run(0);
  },

  /// the block's copy was edited: the same edit in the file
  copyEdited(e) {
    if (this.syncing) return;
    this.retract(e);
    const range = this.regionModel.getDecorationRange(this.region[0]);
    if (!range) return;
    this.syncing = true;
    this.regionModel.pushEditOperations([], [{ range, text: this.copy.getValue() }], () => null);
    this.syncing = false;
  },
  /// the file was edited: a whole file is the script (retract); a block is copied again
  fileEdited(fm, e) {
    if (this.syncing || fm !== this.fileModel) return;
    if (this.script === fm) { this.retract(e); return; }
    const range = this.regionModel.getDecorationRange(this.region[0]);
    if (!range) return;
    const text = this.regionModel.getValueInRange(range);
    if (text === this.copy.getValue()) return;
    // the edit, in the block's offsets: undo down to it
    const start = this.regionModel.getOffsetAt(range.getStartPosition());
    this.syncing = true;
    this.copy.setValue(text);
    this.syncing = false;
    this.retract({ changes: e.changes.map(c => ({ rangeOffset: Math.max(0, c.rangeOffset - start) })) }, true);
  },
  /// an edit inside the locked region undoes down to it (Matita)
  retract(e, rerun) {
    if (!this.last) return;
    let at = Infinity;
    for (const c of e.changes) at = Math.min(at, c.rangeOffset);
    const ss = this.last.sentences;
    const lockedEnd = this.locked > 0 ? ss[this.locked - 1].end : 0;
    if (at < lockedEnd) {
      let k = 0;
      while (k < this.locked && ss[k].end <= at) k++;
      this.run(k);
    } else if (rerun) {
      this.run(this.locked);  // (the text was replaced: the decorations with it)
    } else {
      this.renderDecorations();
      this.scheduleCheck();
    }
  },

  ensureEditor() {
    if (this.editor) return;
    this.editor = ide.monaco.editor.create(document.getElementById("chr-editor"), {
      model: null, automaticLayout: true, minimap: { enabled: false }, fontSize: 13, wordWrap: "on", glyphMargin: false,
      scrollBeyondLastLine: false,
    });
    const K = ide.monaco.KeyMod, C = ide.monaco.KeyCode;
    this.editor.addCommand(K.CtrlCmd | K.Alt | C.DownArrow, () => this.forward());
    this.editor.addCommand(K.CtrlCmd | K.Alt | C.UpArrow, () => this.back());
    this.editor.addCommand(K.CtrlCmd | K.Alt | C.Enter, () => this.toCursor());
    this.editor.addCommand(K.CtrlCmd | K.Alt | C.Home, () => this.run(0));
    this.editor.addCommand(K.CtrlCmd | K.Alt | C.End, () => this.run(1e9));
  },

  // ------------------------------------------------------------ executing
  async ask(text, upto) { return ide.api("POST", "/api/christine", { text, upto }); },

  async run(upto) {
    if (!this.script) return;
    const text = this.script.getValue();
    document.getElementById("chr-status").textContent = "…";
    let r;
    try { r = await this.ask(text, Math.max(0, Math.round(upto))); } catch (e) {
      document.getElementById("chr-status").textContent = "error: " + e.message;
      return;
    }
    if (this.script.getValue() !== text) return;  // (edited meanwhile: a newer run follows)
    this.last = r;
    this.locked = r.executed;
    this.render();
    this.scheduleCheck();
  },
  forward() { return this.run(this.locked + 1); },
  back() { return this.run(Math.max(0, this.locked - 1)); },
  toCursor() {
    if (!this.last) return this.run(0);
    const at = this.script.getOffsetAt(this.editor.getPosition());
    let k = 0;
    while (k < this.last.sentences.length && this.last.sentences[k].end <= at) k++;
    return this.run(k);
  },

  /// the sentence after the locked region, checked as it is written (not executed)
  scheduleCheck() {
    clearTimeout(this.checkTimer);
    this.checkTimer = setTimeout(() => this.checkNext(), 500);
  },
  async checkNext() {
    if (!this.script || !this.last) return;
    const text = this.script.getValue();
    let r;
    try { r = await this.ask(text, this.locked + 1); } catch (e) { return; }
    if (this.script.getValue() !== text) return;
    const s = r.sentences[this.locked];
    if (!s) { this.nextDecoration = this.script.deltaDecorations(this.nextDecoration, []); return; }
    const ok = r.executed > this.locked;
    const range = this.rangeOf(s.begin, s.end);
    const hover = ok ? (r.proving ? `would leave ${r.goals.length} goal${r.goals.length === 1 ? "" : "s"}` : "would execute") : r.error;
    this.nextDecoration = this.script.deltaDecorations(this.nextDecoration, [{ range, options: {
      inlineClassName: ok ? "chr-ok-next" : "chr-bad-next", hoverMessage: { value: (ok ? "✓ " : "✗ ") + hover } } }]);
  },

  async tryTactic() {
    const t = document.getElementById("chr-tactic").value.trim().replace(/\.$/, "");
    const out = document.getElementById("chr-try-result");
    const ins = document.getElementById("chr-insert");
    if (!t || !this.last) return;
    const text = this.script.getValue(), ss = this.last.sentences;
    const end = this.locked > 0 ? ss[this.locked - 1].end : 0;
    const candidate = text.slice(0, end) + "\n" + t + "." + text.slice(end);
    const r = await this.ask(candidate, this.locked + 1);
    const ok = r.executed > this.locked;
    out.className = ok ? "" : "bad";
    out.textContent = ok ? (r.goals.length ? `✓ ${r.goals.length} goal${r.goals.length > 1 ? "s" : ""} left; the next: ${r.goals[0].conclusion}` : "✓ no goal left: Qed.") : "✗ " + r.error;
    ins.disabled = !ok;
    this.tried = ok ? { text: t, at: end } : null;
  },
  insertTried() {
    if (!this.tried) return;
    const pos = this.script.getPositionAt(this.tried.at);
    this.script.pushEditOperations([], [{ range: new ide.monaco.Range(pos.lineNumber, pos.column, pos.lineNumber, pos.column), text: "\n" + this.tried.text + "." }], () => null);
    this.tried = null;
    document.getElementById("chr-insert").disabled = true;
    document.getElementById("chr-tactic").value = "";
    document.getElementById("chr-try-result").textContent = "";
    this.forward();
  },

  // ------------------------------------------------------------ rendering
  rangeOf(b, e) {
    const p = this.script.getPositionAt(b), q = this.script.getPositionAt(e);
    return new ide.monaco.Range(p.lineNumber, p.column, q.lineNumber, q.column);
  },
  renderDecorations() {
    const r = this.last;
    if (!r || !this.script) return;
    const ds = [];
    if (this.locked > 0) ds.push({ range: this.rangeOf(0, r.sentences[this.locked - 1].end), options: { inlineClassName: "chr-locked", isWholeLine: false } });
    if (r.error_at !== null && r.sentences[r.error_at]) {
      const s = r.sentences[r.error_at];
      ds.push({ range: this.rangeOf(s.begin, s.end), options: { inlineClassName: "chr-error", hoverMessage: { value: r.error } } });
    }
    this.decorations = this.script.deltaDecorations(this.decorations, ds);
  },
  render() {
    const r = this.last;
    this.renderDecorations();
    const n = r.sentences.length;
    document.getElementById("chr-status").textContent = `${this.locked}/${n} sentences` + (r.proving ? ` · proving ${r.proving}` : "");
    const msg = document.getElementById("chr-message");
    const said = this.locked > 0 ? r.output[this.locked - 1] : "";
    msg.className = r.error_at !== null ? "error" : "";
    msg.textContent = r.error_at !== null ? `✗ ${r.sentences[r.error_at].text.split("\n")[0]}\n${r.error}` : said || "";
    this.renderGoals();
    this.renderProgram();
    this.renderBrowser();
  },
  renderGoals() {
    const r = this.last, box = document.getElementById("chr-goals");
    if (!r.proving) { box.innerHTML = '<div class="placeholder">No proof open: execute a theorem\'s statement (▶).</div>'; return; }
    if (!r.goals.length) { box.innerHTML = `<div class="chr-goal current">No goal left: <b>Qed.</b> closes ${ui.esc(r.proving)}.</div>`; return; }
    box.innerHTML = r.goals.map((g, i) => `<div class="chr-goal${i === 0 ? " current" : ""}"><span class="num">${i + 1}/${r.goals.length}</span>` +
      (i === 0 ? g.hyps.map(([h, t]) => `<div class="hyp"><b>${ui.esc(h)}</b> : ${ui.esc(t)}</div>`).join("") : "") +
      `<div class="rule"></div><div>${ui.esc(g.conclusion)}</div></div>`).join("");
  },
  colorize(el, code) {
    const holes = html => html.replace(/…/g, '<span class="chr-hole" title="an open goal">…</span>');
    if (window.monaco) monaco.editor.colorize(code, "orchestration", {}).then(h => { el.innerHTML = holes(h); });
    else el.textContent = code;
  },
  renderProgram() {
    const r = this.last, el = document.getElementById("chr-program");
    if (r.program) return this.colorize(el, r.program);
    const done = [...r.browser].reverse().find(e => e.kind === "theorem" && e.program);
    if (done) return this.colorize(el, done.program);
    el.textContent = "(no proof yet: a theorem's proof is a program -- its ∀ the parameters, an induction a loop)";
  },
  renderBrowser() {
    const r = this.last, box = document.getElementById("chr-browser");
    const f = document.getElementById("chr-search").value.trim().toLowerCase();
    const keep = e => !f || e.name.toLowerCase().includes(f) || e.type.toLowerCase().includes(f);
    const mark = e => e.kind === "theorem" ? ({ proved: "✓", open: "○", admitted: "!" })[e.status] || "" : ({ inductive: "▣", constructor: "·", eliminator: "↯", fixpoint: "ƒ", definition: "≔", axiom: "!" })[e.kind] || "";
    const row = (e, i, where) => `<div class="chr-entry${this.selected === where + i ? " sel" : ""}" data-where="${where}" data-i="${i}" title="${ui.esc(e.kind)}: ${ui.esc(e.type)}">` +
      `<span class="st ${e.kind === "theorem" ? e.status : ""}">${mark(e)}</span>${ui.esc(e.name)} <span class="ty">: ${ui.esc(e.type)}</span></div>`;
    const groups = [["Inductive types", e => ["inductive", "constructor", "eliminator"].includes(e.kind)],
                    ["Definitions", e => ["definition", "fixpoint", "axiom"].includes(e.kind)],
                    ["Theorems (✓ closed, ○ open, ! admitted)", e => e.kind === "theorem"]];
    let html = "";
    for (const [title, sel] of groups) {
      const rows = r.browser.map((e, i) => [e, i]).filter(([e]) => sel(e) && keep(e));
      if (rows.length) html += `<div class="chr-group">${title}</div>` + rows.map(([e, i]) => row(e, i, "s")).join("");
    }
    const imp = r.imported.map((e, i) => [e, i]).filter(([e]) => keep(e));
    html += `<details${f ? " open" : ""}><summary class="chr-group">Imported (${imp.length})</summary>` + imp.slice(0, 400).map(([e, i]) => row(e, i, "i")).join("") + "</details>";
    box.innerHTML = html;
    for (const d of box.querySelectorAll(".chr-entry")) d.onclick = () => this.show(d.dataset.where, +d.dataset.i);
    if (this.selected) this.show(this.selected[0], +this.selected.slice(1), true);
  },
  show(where, i, quiet) {
    const e = (where === "s" ? this.last.browser : this.last.imported)[i];
    if (!e) return;
    this.selected = where + i;
    for (const d of document.querySelectorAll("#chr-browser .chr-entry")) d.classList.toggle("sel", d.dataset.where + d.dataset.i === this.selected);
    const box = document.getElementById("chr-entry");
    box.innerHTML = `<div><b>${ui.esc(e.name)}</b> <small>(${ui.esc(e.kind)}${e.module ? ", from " + ui.esc(e.module) : ""}${e.kind === "theorem" ? ", " + ui.esc(e.status) : ""})</small></div>` +
      `<pre>${ui.esc(e.type)}</pre>` + (e.body && e.kind !== "theorem" ? `<pre>${ui.esc(e.body)}</pre>` : "") +
      (e.program ? '<div class="chr-group">its proof, as a program</div><pre class="chr-code"></pre>' : "");
    if (e.program) this.colorize(box.querySelector(".chr-code"), e.program);
    if (where === "s" && !quiet && this.last.sentences[e.sentence]) {
      const range = this.rangeOf(this.last.sentences[e.sentence].begin, this.last.sentences[e.sentence].end);
      this.editor.revealRangeInCenter(range);
      this.editor.setSelection(range);
    }
  },
};

window.prover = prover;
document.getElementById("chr-module").onchange = e => prover.open(+e.target.value);
document.getElementById("chr-start").onclick = () => prover.run(0);
document.getElementById("chr-back").onclick = () => prover.back();
document.getElementById("chr-next").onclick = () => prover.forward();
document.getElementById("chr-cursor").onclick = () => prover.toCursor();
document.getElementById("chr-end").onclick = () => prover.run(1e9);
document.getElementById("chr-search").oninput = () => prover.last && prover.renderBrowser();
document.getElementById("chr-tactic").onkeydown = e => { if (e.key === "Enter") { e.preventDefault(); prover.tryTactic(); } };
document.getElementById("chr-insert").onclick = () => prover.insertTried();
// the modules: after each outline (the script may have been written, or moved)
{
  const outline = ide.runOutline.bind(ide);
  ide.runOutline = async function () {
    await outline();
    try { await prover.refreshModules(); } catch (e) { console.error(e); }
  };
}
window.addEventListener("tab-shown", e => { if (e.detail === "christine" && prover.editor) prover.editor.layout(); });
