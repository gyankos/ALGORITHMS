// The Chat tab: the system described in words; a model writes the specification (tools/nl2orch),
// the grammar and the compiler's parser check it (the model corrects what they reject), and the
// IDE opens it and compiles it -- its views are then in the other tabs.  A follow-up message
// changes the file open (when "change the file open" is ticked).
"use strict";

const chat = {
  messages: [],   // the conversation: { role, content }
  path: "",       // the file the conversation writes (relative to the root)

  el(tag, cls, text) {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  },
  show(role, body) {
    const log = document.getElementById("chat-log");
    const ph = log.querySelector(".placeholder");
    if (ph) ph.remove();
    const m = this.el("div", "chat-msg " + role);
    if (typeof body === "string") m.appendChild(this.el("div", "", body)); else m.appendChild(body);
    log.appendChild(m);
    log.scrollTop = log.scrollHeight;
    return m;
  },
  async send(text) {
    this.messages.push({ role: "user", content: text });
    this.show("user", text);
    const useCurrent = document.getElementById("chat-current").checked && ide.currentFile && ide.models.has(ide.currentFile);
    const current = useCurrent ? ide.models.get(ide.currentFile).model.getValue() : "";
    // the file open is changed in its editor (undoable, unsaved); a new conversation writes chat/….orch
    const path = useCurrent ? ide.relative(ide.currentFile) : this.path;
    const pending = this.show("assistant", "writing the specification…");
    ide.status("the model is writing…", true);
    let r;
    try {
      r = await ide.api("POST", "/api/chat", { messages: this.messages, current, path, write: !useCurrent });
    } catch (e) {
      pending.textContent = "failed: " + e.message;
      ide.status("chat failed: " + e.message);
      return;
    }
    this.path = r.relative;
    this.messages.push({ role: "assistant", content: r.spec });
    const body = this.el("div");
    const tries = r.attempts.length;
    body.appendChild(this.el("div", "meta", `${r.ok ? "✓ well formed" : "✗ still not well formed"} · ${tries} attempt${tries > 1 ? "s" : ""} · ${r.backend} · ${r.relative}`));
    for (const a of r.attempts) if (a.error) body.appendChild(this.el("div", "rejected", "rejected, then corrected: " + a.error));
    body.appendChild(this.el("pre", "", r.spec));
    pending.textContent = "";
    pending.appendChild(body);
    const abs = r.path;
    if (useCurrent) {
      // into the editor, as one edit that Ctrl+Z undoes
      const m = ide.models.get(abs);
      m.model.pushEditOperations([], [{ range: m.model.getFullModelRange(), text: r.spec }], () => null);
      ide.refreshDirty();
    } else {
      await ide.loadFiles();
      await ide.openFile(abs, null, true);
    }
    ide.showTab("chat");
    if (r.ok) await ide.compileNow();
  },
  async init() {
    const form = document.getElementById("chat-form");
    if (!form) return;
    const input = document.getElementById("chat-input");
    form.addEventListener("submit", e => {
      e.preventDefault();
      const t = input.value.trim();
      if (!t) return;
      input.value = "";
      this.send(t);
    });
    input.addEventListener("keydown", e => {
      if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) form.requestSubmit();
    });
    try {
      const c = await ide.api("GET", "/api/chat/config");
      document.getElementById("chat-backend").textContent = `${c.backend} · ${c.examples} examples · Ctrl+Enter`;
    } catch (e) { /* no chat on this server */ }
  },
};
window.addEventListener("load", () => chat.init());
