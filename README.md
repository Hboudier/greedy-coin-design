# Optimal Coin Denominations for Greedy Change-Making

[Hugo Boudier](https://github.com/Hboudier) · Research manuscripts and computational supplement

**[English paper](paper/english/main.pdf)** · **[Article en français](paper/french/main.pdf)** · [Results and proofs](docs/mathematical-results.md) · [Lean coverage](docs/proof-status.md) · [Reproduce the checks](docs/reproducibility.md)

Which three coin values make greedy change cheapest on average for amounts below 1,000? With coins 1, 10 and 100 the mean is 13.5. Increasing the last value to **105** lowers it to **13.275**. The [finite search](computation/examples.csv) finds this is the unique optimum.

## The problem

Choose exactly $k$ distinct integers $1=c_1<\cdots<c_k\le N$. For amount $n$, repeatedly take the largest coin that fits and count the coins used, $g_C(n)$. We minimize

$$F^*_{N,k}=\min_C \frac1N\sum_{n=0}^{N-1}g_C(n).$$

The choice of coins changes the cost. Greedy play itself is fixed, even when a shorter representation exists.

## Main results

Write $t=N^{1/k}$ and append $c_{k+1}=N$ as an endpoint.

- For fixed $k\ge3$, every optimal system has $c_{i+1}/c_i=t+O_k(1)$. Theorem 1 gives the oscillating correction to the leading cost.

$$F^*_{N,k}=\frac{kt}{2}-\frac{5k-1}{8}+\frac{\operatorname{dist}(kt-(k-1)/2,\mathbb Z)^2}{2(k-1)}+O_k(t^{-1}).$$

- For two coins, testing at most five integers finds all optimizers for every $N\ge2$ (Theorem 4).
- Even when $k$ varies, the optimum is asymptotic to $kt/2$ if $t\to\infty$ (Theorem 5).
- For each fixed $k\ge4$, Theorem 19 proves that a bounded number of final evaluations suffices to find all optimizers for sufficiently large $N$. **The proof gives no computable starting cutoff for this rule.** The included solver uses separate finite search methods.

## Check the evidence

The papers present mathematical proofs for all 19 numbered statements. The [formal inventory](docs/proof-status.md) distinguishes Lean counterparts, bounds and partial results. Theorem 19 lacks a complete formal proof. The code checks finite instances, including ties. A search restricted to a window yields candidates only.

With Python 3.10 or later, run

```sh
python3 computation/verify.py
```

See the [example checks](computation/README.md), [Lean setup](lean/README.md) and editable sources in [English](paper/english/main.tex) and [French](paper/french/main.tex). The [contribution statement](docs/ai-disclosure.md) describes the role of AI and the limits of review. No peer review or priority determination is claimed.

## Citation and reuse

Cite Hugo Boudier, *Optimal Coin Denominations for Greedy Change-Making*, with the [repository](https://github.com/Hboudier/greedy-coin-design) and the revision used. See [CITATION.cff](CITATION.cff).

The [MIT license](LICENSE) covers project software including Python and Lean. The [CC BY 4.0 notice](LICENSE-CC-BY-4.0) covers manuscript sources, PDFs, figures, documentation and example data. For corrections, please identify the revision, statement or input and the step you believe needs attention.
