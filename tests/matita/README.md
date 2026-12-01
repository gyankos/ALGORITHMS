# Checking the port with Matita itself

`check_port.ma` asserts, as 42 Matita `example`s, every value printed by
`examples/all_lib` (the faithful port):

* `stmc P` for all 11 example programs. The programs are defined by copying the original
  Matita text verbatim, so this also checks that the C++ programs were transcribed with the
  right structure and associativity;
* the `blocks` and `flow` queries;
* the ten `approx_XY n P` queries of `all_lib.ma` and of the commented examples;
* the six fixed points reported by `all_lib`: iterate *k* has the printed value, and
  iterate *k + 1* is the same;
* the non-convergence of VB on `e5_luglio_2012`: iterate 9 = iterate 5, and iterate 6 ≠ iterate 5.

Each one is closed by `normalize @refl`, so Matita's own reduction must produce
exactly the asserted term. `check_negative.ma` changes one number in one value and
must be **rejected** (it is, with "The term refl … is here used with type …").

The values come from `tests/reference/matita_reference.py`, whose output is identical
byte for byte to `all_lib` (ctest `all_lib_matches_reference`). Regenerate with:

```sh
python3 gen_check.py check_port.ma
python3 gen_check.py check_negative.ma --negative
```

## Running it (Matita 0.99.1, as packaged by Ubuntu)

Matita is no longer in Ubuntu's repositories (`apt install matita` finds nothing on
24.04), but the 0.99.1 package is still in the archive pool, and its batch compiler
only needs `libpcre3`:

```sh
curl -O http://archive.ubuntu.com/ubuntu/pool/universe/m/matita/matita_0.99.1-3_amd64.deb
dpkg-deb -x matita_0.99.1-3_amd64.deb root
sudo apt install libpcre3
sudo cp -r root/usr/share/matita /usr/share/ && sudo cp root/usr/bin/matitac.opt /usr/bin/
```

Copy the original library (the folder with `root` and `dataflow/`), put `check_port.ma`
into its `dataflow/` folder and run, from the library folder:

```sh
python3 axiomatize_stdlib.py . dataflow/CPan.ma   # once: see below
matitac.opt dataflow/check_port.ma                # → OK
matitac.opt dataflow/check_negative.ma            # → FAIL (expected)
```

The library bundled with 0.99.1 contains one proof, `minus_le_minus_minus_comm` in
`arithmetics/nat.ma`, that this version's automation does not close. Since the analyses only
need definitions, `axiomatize_stdlib.py` turns library lemmas whose proof fails into axioms
with the same statement. It changes only that one lemma, and it never affects a computation.
After that, the original dataflow library (including `dataflow.ma`'s own
`example ex … normalize // qed`) and `check_port.ma` compile.

Verified on 2026-11-24 with `matitac.opt` 0.99.1 (`matita_0.99.1-3_amd64.deb`) on
Ubuntu 24.04: `check_port.ma` compiles (42/42), and `check_negative.ma` is rejected.
`all_lib.ma` itself cannot be compiled with `matitac`, because some of its examples end
without `qed`; `check_port.ma` asserts its values instead.
