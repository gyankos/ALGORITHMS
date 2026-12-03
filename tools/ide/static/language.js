// The orchestration language (grammar/Orchestration.g4) in Monaco: syntax highlighting, hints
// (keywords, and the services, functions, variables and probes the specification declares),
// hovers, Ctrl+click on @inject "file" (and on a name: its declaration).
"use strict";

const NATIVE_TYPES = ["STRING", "DOUBLE", "INTEGER", "BOOLEAN", "DATE", "YEAR", "MONTH", "DAY", "WEEK", "LIST", "CONCEPT"];
const DECLARE_TEMPLATES = ["Existence", "Absence", "Exactly", "Init", "End", "RespondedExistence", "CoExistence", "Response",
  "Precedence", "Succession", "AltResponse", "AltPrecedence", "AltSuccession", "ChainResponse", "ChainPrecedence",
  "ChainSuccession", "NotCoExistence", "NotSuccession", "NotChainSuccession", "Choice", "ExclusiveChoice"];

function registerOrchestration(monaco, ide) {
  monaco.languages.register({ id: "orchestration", extensions: [".orch"] });
  monaco.languages.setLanguageConfiguration("orchestration", {
    comments: { lineComment: "//", blockComment: ["/*", "*/"] },
    brackets: [["{", "}"], ["[", "]"], ["(", ")"]],
    autoClosingPairs: [{ open: "{", close: "}" }, { open: "[", close: "]" }, { open: "(", close: ")" }, { open: '"', close: '"' }],
    surroundingPairs: [{ open: "{", close: "}" }, { open: "(", close: ")" }, { open: '"', close: '"' }],
    wordPattern: /[A-Za-z_][\w]*/,
  });
  monaco.languages.setMonarchTokensProvider("orchestration", {
    keywords: ide.keywords,
    types: NATIVE_TYPES,
    templates: DECLARE_TEMPLATES,
    tokenizer: {
      root: [
        [/[@]inject\b/, "keyword.directive"],
        // christine { … }: a module of the Christine theorem prover, in its own (Coq 6.3) syntax
        [/(christine)(\s*)(\{)/, ["keyword", "", { token: "@brackets", next: "@christine" }]],
        [/[A-Za-z_]\w*/, { cases: { "@keywords": "keyword", "@types": "type", "@templates": "type.identifier", "@default": "identifier" } }],
        { include: "@whitespace" },
        [/[{}()[\]]/, "@brackets"],
        [/<->|->|:=|<=|>=|==|!=|&&|\|\||[<>=!+\-*/:;,.]/, "operator"],
        [/\d+(\.\d+)?/, "number"],
        [/"/, { token: "string.quote", next: "@string" }],
      ],
      christine: [
        [/\(\*/, "comment", "@ccomment"],
        [/\{/, { token: "@brackets", next: "@christine" }],
        [/\}/, { token: "@brackets", next: "@pop" }],
        [/\b(Module|Inductive|Definition|Fixpoint|Theorem|Lemma|Proof|Qed|Axiom|Check|Eval|Print|Import|Require|match|with|end|fun|forall|exists|let|in|if|then|else|Prop|Type|Set)\b/, "keyword.christine"],
        [/\b(intros?|simpl|reflexivity|rewrite|induction|destruct|elim|exact|apply|split|left|right|assumption|discriminate|inversion|assert|unfold|change|ring|intuition)\b/, "type.identifier"],
        [/"[^"]*"/, "string"],
        [/\d+/, "number"],
        [/[^{}(\s]+|\(|\s+/, "christine"],
      ],
      ccomment: [[/[^(*]+/, "comment"], [/\(\*/, "comment", "@push"], [/\*\)/, "comment", "@pop"], [/[(*]/, "comment"]],
      string: [[/[^\\"]+/, "string"], [/\\./, "string.escape"], [/"/, { token: "string.quote", next: "@pop" }]],
      whitespace: [[/[ \t\r\n]+/, ""], [/\/\*/, "comment", "@comment"], [/\/\/.*$/, "comment"]],
      comment: [[/[^/*]+/, "comment"], [/\*\//, "comment", "@pop"], [/[/*]/, "comment"]],
    },
  });
  // Christine modules (.christine, injected): the Christine rules of the orchestration's tokenizer
  monaco.languages.register({ id: "christine", extensions: [".christine"] });
  monaco.languages.setLanguageConfiguration("christine", {
    comments: { blockComment: ["(*", "*)"] },
    brackets: [["(", ")"], ["{", "}"]],
    autoClosingPairs: [{ open: "(", close: ")" }, { open: '"', close: '"' }],
  });
  monaco.languages.setMonarchTokensProvider("christine", {
    tokenizer: {
      root: [
        [/\(\*/, "comment", "@ccomment"],
        [/\b(Module|Inductive|Definition|Fixpoint|Theorem|Lemma|Proof|Qed|Axiom|Check|Eval|Print|Import|Require|match|with|end|fun|forall|exists|let|in|if|then|else|Prop|Type|Set)\b/, "keyword.christine"],
        [/\b(intros?|simpl|reflexivity|rewrite|induction|destruct|elim|exact|apply|split|left|right|assumption|discriminate|inversion|assert|unfold|change|ring|intuition)\b/, "type.identifier"],
        [/"[^"]*"/, "string"],
        [/\d+/, "number"],
        [/[A-Za-z_][\w'.]*/, "christine"],
      ],
      ccomment: [[/[^(*]+/, "comment"], [/\(\*/, "comment", "@push"], [/\*\)/, "comment", "@pop"], [/[(*]/, "comment"]],
    },
  });
  monaco.editor.defineTheme("orchestration", {
    base: "vs", inherit: true,
    rules: [
      { token: "keyword", foreground: "0000c0", fontStyle: "bold" },
      { token: "keyword.directive", foreground: "a000a0", fontStyle: "bold" },
      { token: "keyword.christine", foreground: "7a2fb0", fontStyle: "bold" },
      { token: "christine", foreground: "333366" },
      { token: "type", foreground: "007070" },
      { token: "type.identifier", foreground: "8a4b00", fontStyle: "bold" },
      { token: "string", foreground: "a31515" },
      { token: "comment", foreground: "6a8a6a", fontStyle: "italic" },
      { token: "number", foreground: "098658" },
    ],
    colors: {},
  });

  const sym = () => ide.symbols || { services: [], locations: [], ontologies: [], intents: [], properties: [] };
  const sig = (s, f) => `${s.name}.${f.name}(${f.params.map(p => p.name + " : " + p.type).join(", ")})${f.result ? " -> " + f.result : ""}`;
  const findService = n => sym().services.find(s => s.name === n);
  const findLocation = n => sym().locations.find(l => l.name === n);

  // the hints
  monaco.languages.registerCompletionItemProvider("orchestration", {
    triggerCharacters: [".", '"', " "],
    provideCompletionItems(model, position) {
      const K = monaco.languages.CompletionItemKind;
      const line = model.getValueInRange({ startLineNumber: position.lineNumber, startColumn: 1, endLineNumber: position.lineNumber, endColumn: position.column });
      const word = model.getWordUntilPosition(position);
      const range = { startLineNumber: position.lineNumber, endLineNumber: position.lineNumber, startColumn: word.startColumn, endColumn: word.endColumn };
      const out = [];
      // @inject "…": the files of the root folder
      const inj = /@inject\s+"([^"]*)$/.exec(line);
      if (inj) {
        const r = { startLineNumber: position.lineNumber, endLineNumber: position.lineNumber, startColumn: position.column - inj[1].length, endColumn: position.column };
        for (const f of ide.files) out.push({ label: ide.relativeTo(model.uri.path, f), kind: K.File, insertText: ide.relativeTo(model.uri.path, f), range: r });
        return { suggestions: out };
      }
      // probe "…": the functions, by name (a probe finds one by meaning)
      if (/probe\s+"[^"]*$/.test(line)) {
        for (const s of sym().services) for (const f of s.functions) out.push({ label: f.name.replace(/_/g, " "), kind: K.Function, detail: sig(s, f), insertText: f.name.replace(/_/g, " "), range });
        return { suggestions: out };
      }
      // A.b.c: the parts after a dot
      const dotted = /([A-Za-z_]\w*)(?:\.([A-Za-z_]\w*))?\.\w*$/.exec(line);
      if (dotted) {
        const [, a, b] = dotted;
        const s = findService(a), l = findLocation(a);
        if (s && !b) {
          for (const f of s.functions) {
            const call = /\bcall\s+[\w.]*$/.test(line);
            out.push({
              label: f.name, kind: K.Function, detail: sig(s, f), documentation: f.contract.join("\n"),
              insertText: call ? `${f.name}(${f.params.map((p, i) => "${" + (i + 1) + ":" + p.name + "}").join(", ")})` : f.name,
              insertTextRules: monaco.languages.CompletionItemInsertTextRule.InsertAsSnippet, range,
            });
          }
          for (const v of s.locals) out.push({ label: v.name, kind: K.Variable, detail: `local of ${s.name} : ${v.type}`, insertText: v.name, range });
          return { suggestions: out };
        }
        if (s && b) {
          const f = s.functions.find(x => x.name === b);
          if (f) {
            for (const p of f.params) out.push({ label: p.name, kind: K.Variable, detail: `parameter of ${s.name}.${f.name} : ${p.type}`, insertText: p.name, range });
            if (f.result) out.push({ label: "result", kind: K.Variable, detail: `result of ${s.name}.${f.name} : ${f.result}`, insertText: "result", range });
            return { suggestions: out };
          }
        }
        if (l) {
          for (const v of l.variables) out.push({ label: v.name, kind: K.Variable, detail: `${l.name}.${v.name} : ${v.type}${v.init != null ? " = " + v.init : ""}${v.range ? " in " + v.range : ""}`, insertText: v.name, range });
          return { suggestions: out };
        }
        const user = sym().intents.find(i => i.name === a);
        if (user) {
          out.push({ label: "result", kind: K.Variable, detail: `the answer to ${a}`, insertText: "result", range });
          return { suggestions: out };
        }
      }
      // a word: keywords, templates, types, then the names declared
      for (const k of ide.keywords) out.push({ label: k, kind: K.Keyword, insertText: k, range });
      for (const t of DECLARE_TEMPLATES) out.push({ label: t, kind: K.Class, detail: "Declare template", insertText: t + "(${1:call S.f}, ${2:call T.g})", insertTextRules: monaco.languages.CompletionItemInsertTextRule.InsertAsSnippet, range });
      for (const t of NATIVE_TYPES) out.push({ label: t, kind: K.TypeParameter, insertText: t, range });
      for (const s of sym().services) out.push({ label: s.name, kind: K.Module, detail: `service at ${s.location}${s.ontology ? ", ontology " + s.ontology : ""}`, insertText: s.name, range });
      for (const l of sym().locations) out.push({ label: l.name, kind: K.Struct, detail: `location (${l.variables.length} variables)`, insertText: l.name, range });
      for (const i of sym().intents) out.push({ label: i.name, kind: K.User, detail: `user: ${i.service}.${i.function}`, insertText: i.name, range });
      const snippets = [
        ["@inject", '@inject "${1:file.orch}"', "inject a file"],
        ["service…", "service ${1:Name} at ${2:Location} {\n\tfunction ${3:f}(${4:x} : INTEGER) -> INTEGER {\n\t\treturn ${4:x};\n\t}\n}", "a service"],
        ["location…", "location ${1:Name} {\n\tvar ${2:x} : INTEGER = ${3:0} in [${4:0}, ${5:inf}) exact;\n}", "a location"],
        ["property…", "property ${1:name} : ${2:Response}(call ${3:S.f}, call ${4:T.g});", "a property"],
        ["intent…", "intent ${1:user} : ${2:S}.${3:f}(${4});", "a user"],
      ];
      for (const [label, text, doc] of snippets) out.push({ label, kind: K.Snippet, insertText: text, insertTextRules: monaco.languages.CompletionItemInsertTextRule.InsertAsSnippet, documentation: doc, range });
      return { suggestions: out };
    },
  });

  // the name under the cursor, with its dotted prefix: "S", "S.f", "L.v", "S.f.x"
  function dottedAt(model, position) {
    const text = model.getLineContent(position.lineNumber);
    let b = position.column - 1, e = b;
    while (b > 0 && /[\w.]/.test(text[b - 1])) b--;
    while (e < text.length && /\w/.test(text[e])) e++;
    const s = text.slice(b, e).replace(/^\.+|\.+$/g, "");
    return s ? { text: s, range: new monaco.Range(position.lineNumber, b + 1, position.lineNumber, e + 1) } : null;
  }
  function declarationOf(name) {
    const ds = ide.declarations || [];
    const parts = name.split(".");
    const tries = [name, parts.slice(0, 2).join("."), parts[0]];
    for (const t of tries) {
      const d = ds.find(x => x.name === t && x.kind !== "field" && x.kind !== "concept");
      if (d) return d;
    }
    return null;
  }
  function describe(name) {
    const parts = name.split(".");
    const s = findService(parts[0]), l = findLocation(parts[0]);
    if (s && parts.length === 1) return [`**service ${s.name}** at ${s.location}${s.ontology ? ", ontology " + s.ontology : ""}`, ...s.functions.map(f => "`" + sig(s, f) + "`")];
    if (s) {
      const f = s.functions.find(x => x.name === parts[1]);
      if (f) return ["`" + sig(s, f) + "`", ...f.contract.map(c => "- " + c), f.body ? "" : "_(body to be generated)_"];
      const v = s.locals.find(x => x.name === parts[1]);
      if (v) return [`local **${s.name}.${v.name}** : ${v.type}`];
    }
    if (l && parts.length === 1) return [`**location ${l.name}**`, ...l.variables.map(v => `- ${v.name} : ${v.type}${v.init != null ? " = " + v.init : ""}${v.range ? " in " + v.range : ""}`)];
    if (l) {
      const v = l.variables.find(x => x.name === parts[1]);
      if (v) return [`**${l.name}.${v.name}** : ${v.type}${v.init != null ? " = " + v.init : ""}${v.range ? " in " + v.range : ""}`];
    }
    const i = sym().intents.find(x => x.name === parts[0]);
    if (i) return [`**user ${i.name}** calls ${i.service}.${i.function}(${i.data.join(", ")})`];
    return null;
  }
  monaco.languages.registerHoverProvider("orchestration", {
    provideHover(model, position) {
      const line = model.getLineContent(position.lineNumber);
      const m = /@inject\s+"([^"]*)"/.exec(line);
      if (m && position.column > m.index && position.column <= m.index + m[0].length + 1) {
        const target = ide.resolve(model.uri.path, m[1]);
        const node = ide.findInjection(target);
        return { contents: [{ value: `**@inject** \`${target}\`` }, { value: node && node.error ? "⚠ " + node.error : "Ctrl+click: open it" }] };
      }
      const d = dottedAt(model, position);
      if (!d) return null;
      const lines = describe(d.text);
      return lines ? { range: d.range, contents: lines.filter(Boolean).map(value => ({ value })) } : null;
    },
  });
  // Ctrl+click: an injected file; a name's declaration
  monaco.languages.registerDefinitionProvider("orchestration", {
    provideDefinition(model, position) {
      const line = model.getLineContent(position.lineNumber);
      const re = /@inject\s+"([^"]*)"/g;
      let m;
      while ((m = re.exec(line))) {
        if (position.column >= m.index + 1 && position.column <= m.index + m[0].length + 1) {
          const target = ide.resolve(model.uri.path, m[1]);
          return { uri: monaco.Uri.file(target), range: new monaco.Range(1, 1, 1, 1) };
        }
      }
      const d = dottedAt(model, position);
      const decl = d && declarationOf(d.text);
      if (!decl) return null;
      return { uri: monaco.Uri.file(decl.file), range: new monaco.Range(decl.line, decl.column, decl.line, decl.column) };
    },
  });
  // the definition in another file: open it in the editor
  monaco.editor.registerEditorOpener({
    openCodeEditor(source, resource, selectionOrPosition) {
      ide.openFile(resource.path, selectionOrPosition && (selectionOrPosition.startLineNumber || selectionOrPosition.lineNumber));
      return true;
    },
  });
}
