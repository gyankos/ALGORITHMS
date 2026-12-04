"""Fine-tune a code model on the pairs of prepare_data.py, with LoRA (on one 16-24 GB GPU).

    pip install torch transformers peft trl datasets bitsandbytes
    python3 tools/nl2orch/prepare_data.py [--paraphrase http://localhost:8000/v1]
    python3 tools/nl2orch/train_lora.py [--model Qwen/Qwen2.5-Coder-7B-Instruct] [--epochs 3]
    python3 tools/nl2orch/chat.py ask "…" --backend local --adapter tools/nl2orch/dsl-lora-adapter

The model is loaded in 4 bits (QLoRA), with adapters on the attention and MLP projections; the
loss is on the answers only (the specifications), not on the requests.  At inference the GBNF
grammar constrains it anyway (backends.LocalBackend, or a server given the grammar): the
fine-tuning teaches the language's style and idioms, the grammar guarantees its syntax.

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent


def train(model_id: str, data: Path, out: Path, epochs: int, rank: int, max_len: int):
    import torch
    from datasets import load_dataset
    from peft import LoraConfig
    from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig
    from trl import SFTConfig, SFTTrainer

    dataset = load_dataset("json", data_files=str(data), split="train").remove_columns(["source", "rule"])
    quant = BitsAndBytesConfig(load_in_4bit=True, bnb_4bit_quant_type="nf4", bnb_4bit_compute_dtype=torch.bfloat16,
                               bnb_4bit_use_double_quant=True)
    tokenizer = AutoTokenizer.from_pretrained(model_id)
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token
    model = AutoModelForCausalLM.from_pretrained(model_id, quantization_config=quant, device_map="auto")
    lora = LoraConfig(r=rank, lora_alpha=2 * rank, lora_dropout=0.05, bias="none", task_type="CAUSAL_LM",
                      target_modules=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"])
    args = SFTConfig(output_dir=str(out), per_device_train_batch_size=4, gradient_accumulation_steps=4, learning_rate=2e-4,
                     num_train_epochs=epochs, lr_scheduler_type="cosine", warmup_ratio=0.1, logging_steps=5, save_strategy="epoch",
                     bf16=True, max_length=max_len, assistant_only_loss=True)
    trainer = SFTTrainer(model=model, train_dataset=dataset, peft_config=lora, processing_class=tokenizer, args=args)
    trainer.train()
    trainer.save_model(str(out))
    tokenizer.save_pretrained(str(out))
    print(f"adapter saved to {out}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--model", default="Qwen/Qwen2.5-Coder-7B-Instruct")
    ap.add_argument("--data", default=str(HERE / "data" / "train.jsonl"))
    ap.add_argument("--out", default=str(HERE / "dsl-lora-adapter"))
    ap.add_argument("--epochs", type=int, default=3)
    ap.add_argument("--rank", type=int, default=16)
    ap.add_argument("--max-length", type=int, default=4096, help="specifications are long: whole files are in the data")
    a = ap.parse_args()
    train(a.model, Path(a.data), Path(a.out), a.epochs, a.rank, a.max_length)


if __name__ == "__main__":
    main()
