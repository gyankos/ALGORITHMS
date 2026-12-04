"""The models that write specifications: each takes a conversation and returns text.

  * RetrievalBackend: no model at all -- it answers with the training pair whose request is
    nearest to the last message (a cosine of word counts).  Offline, deterministic: the tests use
    it, and every backend uses it to pick its few-shot examples.
  * OpenAIBackend: any OpenAI-compatible server (vLLM, llama.cpp's server, Ollama, SGLang,
    OpenAI).  The grammar constrains the output where the server takes one: llama.cpp's server
    reads GBNF in `grammar`; vLLM and SGLang read it in `guided_grammar` (XGrammar, which reads
    GBNF); `--grammar-field none` sends none (the answer is then checked afterwards only).
  * LocalBackend: a Hugging Face model with the LoRA adapter of train_lora.py, constrained by
    XGrammar's logits processor (which reads GBNF).  Needs torch, transformers, peft, xgrammar.

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import json
import math
import re
from collections import Counter
from pathlib import Path

WORD = re.compile(r"[a-z0-9]+")


def _bag(text: str) -> Counter:
    return Counter(w for w in WORD.findall(text.lower()) if len(w) > 2)


def _cos(a: Counter, b: Counter) -> float:
    if not a or not b:
        return 0.0
    dot = sum(v * b.get(k, 0) for k, v in a.items())
    return dot / (math.sqrt(sum(v * v for v in a.values())) * math.sqrt(sum(v * v for v in b.values())))


class Examples:
    """The training pairs (data/train.jsonl), searchable by request: the cosine of TF-IDF vectors
    (a word in every pair says nothing; a rare one, much)."""

    def __init__(self, path: Path | None = None, pairs: list[dict] | None = None):
        self.pairs = pairs if pairs is not None else [json.loads(l) for l in path.read_text(encoding="utf-8").splitlines() if l.strip()]
        raw = [_bag(p["messages"][1]["content"] + " " + p["messages"][2]["content"][:400]) for p in self.pairs]
        df = Counter(w for b in raw for w in b)
        n = max(len(raw), 1)
        self.idf = {w: math.log((1 + n) / (1 + c)) + 1 for w, c in df.items()}
        self.bags = [self._weigh(b) for b in raw]

    def _weigh(self, b: Counter) -> Counter:
        return Counter({w: c * self.idf.get(w, math.log(1 + len(self.pairs)) + 1) for w, c in b.items()})

    def nearest(self, text: str, k: int = 3, rule: str | None = None) -> list[dict]:
        q = self._weigh(_bag(text))
        scored = [(_cos(q, b), i) for i, b in enumerate(self.bags) if rule is None or self.pairs[i]["rule"] == rule]
        scored.sort(reverse=True)
        return [self.pairs[i] for s, i in scored[:k] if s > 0]


class Backend:
    name = "backend"

    def generate(self, messages: list[dict], grammar: str) -> str:
        raise NotImplementedError


class RetrievalBackend(Backend):
    name = "retrieval"

    def __init__(self, examples: Examples):
        self.examples = examples

    def generate(self, messages: list[dict], grammar: str) -> str:
        last = next((m["content"] for m in reversed(messages) if m["role"] == "user"), "")
        best = self.examples.nearest(last, 1, rule="root") or self.examples.nearest(last, 1)
        return best[0]["messages"][2]["content"] if best else "architecture Empty;\n"


class OpenAIBackend(Backend):
    name = "openai"

    def __init__(self, url: str, model: str, grammar_field: str = "grammar", api_key: str = "not-needed", temperature: float = 0.2,
                 max_tokens: int = 4096):
        from openai import OpenAI  # only for this backend

        self.client = OpenAI(base_url=url, api_key=api_key)
        self.model, self.grammar_field, self.temperature, self.max_tokens = model, grammar_field, temperature, max_tokens

    def generate(self, messages: list[dict], grammar: str) -> str:
        extra = {} if self.grammar_field == "none" else {self.grammar_field: grammar}
        r = self.client.chat.completions.create(model=self.model, messages=messages, temperature=self.temperature,
                                                max_tokens=self.max_tokens, extra_body=extra)
        return r.choices[0].message.content or ""


class LocalBackend(Backend):
    """A Hugging Face model (with the adapter of train_lora.py), constrained by XGrammar's logits
    processor, which reads GBNF.  (Outlines' cfg generation reads Lark grammars, not GBNF.)"""

    name = "local"

    def __init__(self, base_model: str, adapter: str | None, max_new_tokens: int = 2048):
        import xgrammar as xgr  # heavy: only for this backend
        from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer

        model = AutoModelForCausalLM.from_pretrained(base_model, device_map="auto", torch_dtype="auto")
        if adapter:
            from peft import PeftModel

            model = PeftModel.from_pretrained(model, adapter).merge_and_unload()
        self.model, self.tokenizer = model, AutoTokenizer.from_pretrained(base_model)
        info = xgr.TokenizerInfo.from_huggingface(self.tokenizer, vocab_size=AutoConfig.from_pretrained(base_model).vocab_size)
        self.compiler = xgr.GrammarCompiler(info)
        self.max_new_tokens = max_new_tokens
        self._compiled: dict[str, object] = {}

    def generate(self, messages: list[dict], grammar: str) -> str:
        import xgrammar as xgr

        if grammar not in self._compiled:
            self._compiled[grammar] = self.compiler.compile_grammar(grammar)
        text = self.tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
        ids = self.tokenizer(text, return_tensors="pt").input_ids.to(self.model.device)
        out = self.model.generate(ids, max_new_tokens=self.max_new_tokens,
                                  logits_processor=[xgr.contrib.hf.LogitsProcessor(self._compiled[grammar])])
        return self.tokenizer.decode(out[0][ids.shape[1]:], skip_special_tokens=True)
