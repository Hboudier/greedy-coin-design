# Reproduce the finite examples

From the repository root, run the following with Python 3.10 or later.
Only the standard library is needed.

```sh
python3 computation/verify.py
```

A successful run prints seven results and ends with
`All finite examples passed.` A mismatch raises an error.

[examples.csv](examples.csv) gives one row per problem. The first six
rows appear in both tables. The last row is the five-coin example in the
text. A vertical bar separates tied systems. The figure plots the distinct
pairs of N and the second or third denomination for each three-coin row.

The verifier checks both TeX tables and both sets of plotted points.
It evaluates the first listed system by direct greedy counting on amounts
0 through N−1 to get a feasible upper bound. Starting with an empty list
of winners, it then searches globally using the integer pruning rules in
the paper. Strict rejection preserves ties. Each reported winner's block
sum is checked again by direct counting.

The mean is the exact total divided by N, displayed to six decimal places.
The asymptotic column omits the error term. To check rounding, the verifier
encloses the positive kth root between rationals and requires both endpoints
to give the same displayed value. The expression increases with the root
because the squared distance to the nearest integer is 1-Lipschitz and
the linear term has the larger slope for k ≥ 3.

The script also checks the decimal-system baseline, enumerates the divisible
systems for N = 100 and k = 3, and checks the shorter representations
in the three counterexamples to greedy optimality for individual amounts.
These are computational checks of specific instances. They rely on the
paper's pruning proof and do not establish the asymptotic theorems.
