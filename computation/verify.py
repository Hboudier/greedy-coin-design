"""Reproduce the finite examples for greedy coin design, Python 3.10+."""

import csv
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def greedy(amount, coins):
    count = 0
    for coin in reversed(coins):
        q, amount = divmod(amount, coin)
        count += q
    return count


def total(n, coins):
    """Sum over 0 <= amount < n using complete blocks and a remainder."""
    if n <= 1:
        return 0
    if len(coins) == 1:
        return n * (n - 1) // 2
    a = coins[-1]
    q, r = divmod(n, a)
    large = a * q * (q - 1) // 2 + q * r
    if len(coins) == 2:
        return large + q * a * (a - 1) // 2 + r * (r - 1) // 2
    return large + q * total(a, coins[:-1]) + total(r, coins[:-1])


def solve(n, k, seed):
    """Use one feasible system as an upper bound. Rediscover all ties."""
    if not (2 <= k <= n and len(seed) == k and seed[0] == 1
            and seed[-1] <= n and all(a < b for a, b in zip(seed, seed[1:]))):
        raise ValueError("Invalid system")
    best = sum(greedy(x, seed) for x in range(n))
    winners = []

    def visit(prefix):
        nonlocal best, winners
        j = len(prefix)
        a = prefix[-1]
        if j >= 2 and n * total(a, prefix[:-1]) > best * a * 2**(k-j+1):
            return
        # num/den = product of R_i for j < i <= k.
        num = den = 1
        for i in range(j + 1, k + 1):
            num *= n + 2**(k-i+1) * best
            den *= n
        factor = n + 2**(k-j+1) * best  # n times R_j
        if a * factor * num < n * n * den:
            return
        if j == k:
            value = total(n, prefix)
            if value < best:
                best, winners = value, [prefix]
            elif value == best:
                winners.append(prefix)
            return
        low = max(a + 1, (n * den + num - 1) // num)
        high = min(n - (k - j - 1), a * factor // n)
        for v in range(low, high + 1):
            visit(prefix + (v,))

    visit((1,))
    return best, winners


def six(value):
    scaled = round(value * 10**6)
    return f"{scaled // 10**6}.{scaled % 10**6:06d}"


def asymptotic(n, k):
    """Bracket t by bisection. The displayed expression increases with t."""
    lo, hi = Fraction(1), Fraction(n)
    for _ in range(64):
        mid = (lo + hi) / 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid

    def evaluate(t):
        m = k - 1
        x = k * t - Fraction(m, 2)
        return k * t / 2 - Fraction(5*k - 1, 8) + (x - round(x))**2 / (2*m)

    lower, upper = six(evaluate(lo)), six(evaluate(hi))
    if lower != upper:
        raise ArithmeticError("Need a narrower root interval")
    return lower


def check(actual, expected):
    if actual != expected:
        raise ValueError(f"Got {actual!r}, expected {expected!r}")


def check_papers(rows):
    """Match both tables and the distinct plotted (N, denomination) pairs."""
    for language in ("english", "french"):
        path = HERE.parent / "paper" / language / "main.tex"
        lines = ["".join(line.split()) for line in path.read_text(encoding="utf-8").splitlines()]
        expected = []
        points = [set(), set()]
        for row in rows:
            if row["k"] == "5":
                continue  # Mentioned only in the text.
            systems = row["optimizers"].split("|")
            values = [row["mean"], row["asymptotic"]]
            if language == "french":
                values = [s.replace(".", ",") for s in values]
            labels = ",".join("$(" + s.replace(" ", ",") + ")$" for s in systems)
            expected.append("&".join([row["N"], row["k"], *values, labels]) + r"\\")
            if row["k"] == "3":
                for system in systems:
                    for series, coin in zip(points, system.split()[1:]):
                        series.add((int(row["N"]), int(coin)))
        check([s for s in lines if s[:1].isdigit() and s.count("&") == 4], expected)
        plots = ["coordinates{" + "".join(f"({n},{a})" for n, a in sorted(series)) + "};"
                 for series in points]
        check([s for s in lines if s.startswith("coordinates{")], plots)


def verify():
    with (HERE / "examples.csv").open(encoding="utf-8", newline="") as src:
        rows = list(csv.DictReader(src))
    check([(int(r["N"]), int(r["k"])) for r in rows],
          [(100, 3), (300, 3), (1000, 3), (3000, 3), (10000, 3), (200, 4), (80, 5)])
    check_papers(rows)
    for row in rows:
        n, k = int(row["N"]), int(row["k"])
        systems = [tuple(map(int, s.split())) for s in row["optimizers"].split("|")]
        best, winners = solve(n, k, systems[0])
        check((best, winners), (int(row["total"]), systems))
        for coins in winners:
            check(sum(greedy(x, coins) for x in range(n)), best)
        check(six(Fraction(best, n)), row["mean"])
        if k <= 4:
            check(asymptotic(n, k), row["asymptotic"])
        print(f"N={n}, k={k}, total={best}, optimizers={winners}")

    check(sum(greedy(x, (1, 10, 100)) for x in range(1000)), 13500)
    divisible = min(sum(greedy(x, (1, a, b)) for x in range(100))
                    for a, b in combinations(range(2, 101), 2) if b % a == 0)
    check(divisible, 550)
    for coins, amount, count, coin, copies in [
        ((1, 4, 14, 59), 70, 6, 14, 5),
        ((1, 4, 17, 58), 68, 5, 17, 4),
        ((1, 3, 7, 16, 36), 21, 4, 7, 3),
    ]:
        check(greedy(amount, coins), count)
        check(coin in coins and coin * copies == amount and copies < count, True)
    print("All finite examples passed.")


if __name__ == "__main__":
    verify()
