# Lean supplement

This library checks selected mathematical statements about greedy coin systems. See the [result-by-result guide](../docs/proof-status.md) for the correspondence with the papers and the gaps in formal coverage.

## Run the checks

Install Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). Make sure `lake` is on your path. From the repository root, run

```sh
cd lean
lake exe cache get
python3 verify.py
```

The first run downloads dependencies. The [toolchain](lean-toolchain) selects Lean 4.24.0 and the [Lake manifest](lake-manifest.json) pins mathlib and its dependencies. The cache command retrieves precompiled dependencies and may be skipped if building them locally.

[verify.py](verify.py) compares the [manifest of claims](core_claims.txt) with the axiom queries in [CoinProof.lean](CoinProof.lean) and the top-level `theorem` and `lemma` lines it recognizes in [CoinProof](CoinProof). It runs `lake build`, then reruns the entry point to obtain fresh axiom reports. It rejects missing reports and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The expected final line is `Checked 523 general declarations.` This count includes supporting lemmas.

## Read the definitions

[Blocks.lean](CoinProof/Blocks.lean) lists denominations in descending order with the unit implicit. For example, `[5, 2]` represents coins of values 1, 2 and 5. The function `total cs N` sums greedy counts for amounts 0 through N − 1. [Optimal](CoinProof/General.lean#L58) counts the unit among the k denominations and permits ties. [solve_iff](CoinProof/General.lean#L62) certifies an exhaustive solver. The faster search of Theorem 19 has only partial formal coverage.
