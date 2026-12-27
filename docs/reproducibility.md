# Reproducing the results

Start each section at the repository root. Record the revision with `git rev-parse HEAD`. Each check is independent.

## Tables, plot and examples

Use Python 3.10 or later. No third-party Python packages are needed for these commands.

```sh
python3 computation/verify.py
python3 computation/coin_solver.py batch --k 3 --values 100 --method certified --no-plots --output example-run
```

The [verifier](../computation/README.md) checks seven instances against the papers. The second command runs the original solver for one of them. Use a fresh output directory. In `example-run/batch.jsonl`, look for total 526 and the two winners (1, 5, 22) and (1, 5, 23). Timing varies. The included figure is drawn from coordinates in the TeX files. Optional batch plots use Matplotlib.

The solver uses integer comparisons for costs. A certified search covers the whole admissible domain through exhaustive evaluation or proved pruning. A window search only compares systems within its search region. Check the certification field when selecting modes automatically. Neither program implements Theorem 19 or has been formally verified.

## Manuscripts

Each language directory contains a self-contained source with an inline bibliography and plot. With Tectonic 0.17.0, run

```sh
(cd paper/english && tectonic main.tex && tectonic main.tex)
(cd paper/french && tectonic main.tex && tectonic main.tex)
```

The first build may download TeX resources. Tectonic resolves cross-references by rerunning TeX. Check the logs for unresolved references and overflow. Compare the printed statements and figures, since timestamps and font versions may change the PDF bytes.

## Lean

Follow the [pinned build and axiom checks](../lean/README.md). The [coverage table](proof-status.md) explains what a successful run establishes. A declaration count includes supporting lemmas. Inspect hypotheses and definitions alongside the paper, especially where a formal result assumes estimates or constructions that the paper derives.
