"""Finite cross-checks for the Lean driver. Only the Python standard library is needed."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import sys


def run_lean(options, inputs=""):
    cmd = ["lean", "--run", "Run.lean", *options]
    if sys.argv[1:] != ["--in-env"]:
        cmd = ["lake", "env", *cmd]
    result = subprocess.run(cmd, input=inputs, text=True, capture_output=True,
                            cwd=Path(__file__).resolve().parent)
    if result.returncode:
        raise SystemExit(result.stderr + result.stdout[:2000])
    return result.stdout.splitlines()


def divisor_sieve(limit):
    sigma = [0] * (limit + 1)
    squarefree = bytearray([1]) * (limit + 1)
    for d in range(1, limit + 1):
        for i in range(d, limit + 1, d):
            sigma[i] += d
    for d in range(2, isqrt(limit) + 1):
        for i in range(d*d, limit + 1, d*d):
            squarefree[i] = 0
    return [(sigma[n], n, n) for n in range(1, limit + 1) if squarefree[n]]


def subsets(limit):
    primes = [p for p in range(2, limit + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    for bits in product([0, 1], repeat=len(primes)):
        chosen = [p for p, bit in zip(primes, bits) if bit]
        yield prod(chosen), prod(p + 1 for p in chosen)


def check_full_index():
    lookup = {}
    for n, sigma in subsets(31):
        ratio = Fraction(sigma, n)
        if ratio in lookup:
            raise ValueError(f"duplicate ratio {ratio}")
        lookup[ratio] = n
    groups = {
        "divisor sieve": divisor_sieve(10_000),
        "prime subsets": [(r.numerator, r.denominator, n) for r, n in lookup.items()],
        "reduced fractions": [(a, b, lookup.get(Fraction(a, b))) for a in range(1, 101)
                              for b in range(1, 32) if gcd(a, b) == 1],
        "boundary controls": [(0, 3, None), (-1, 2, None), (21, 12, None), (18, 9, 6),
                              (1, 1, 1), (12, 5, 30), (5, 3, None), (9, 4, None)],
    }
    inputs = "".join(f"{a} {b}\n" for rows in groups.values() for a, b, _ in rows)
    output = run_lean(["--batch"], inputs)
    if len(output) != sum(map(len, groups.values())):
        raise ValueError(f"unexpected number of output lines: {len(output)}")
    i = 0
    for name, rows in groups.items():
        yes = 0
        for a, b, n in rows:
            expected = "none" if n is None else str(n)
            if output[i] != expected:
                raise ValueError(f"{name}, {a}/{b}: wanted {expected}, got {output[i]}")
            yes += n is not None
            i += 1
        print(f"{name}: {len(rows)} inputs, {yes} recovered, {len(rows)-yes} rejected")
    print(f"PASS: {i} full-index queries, counting overlap between groups")


def check_range():
    # An ordinary divisor sieve, independent of prime products and of the recursive listing.
    limit = 33069
    expected = [n for s, n, _ in divisor_sieve(limit) if gcd(n, s) == 1]
    actual = list(map(int, run_lean(["--range", str(limit)])))
    if actual != expected:
        raise ValueError("the two range predicates disagree")
    print(f"PASS: {len(actual)} admissible denominators through {limit}")
    # OEIS A255602, table by Amiram Eldar, retrieved 2026-12-12.
    # This digest covers the entire 10,000-row file with one ASCII space and LF.
    # https://oeis.org/A255602/b255602.txt
    odd = [d for d in actual if d % 2]
    evens = [d for d in actual if not d % 2]
    data = "".join(f"{i} {d}\n" for i, d in enumerate(odd, 1)).encode("ascii")
    reference = "9af75c9cb837ffe5ddb8f84cb34aa13353d856ee8e455b7c78cec3611d43cf09"
    if evens != [2] or len(odd) != 10000 or sha256(data).hexdigest() != reference:
        raise ValueError("disagreement with the frozen OEIS A255602 table plus the value 2")
    print("PASS: OEIS A255602, 10000 rows plus the sole even target 2")


def check_fibers():
    # Directly group all 59-smooth squarefree inputs by their actual reduced
    # denominators. Each d dividing the primorial is also used as a target,
    # even if it never appears as an output. The smoothness lemma guarantees
    # that these lists are complete, even beyond any proposed size cutoff.
    groups = defaultdict(list)
    targets = []
    for n, sigma in subsets(59):
        targets.append(n)
        groups[n // gcd(n, sigma)].append(n)
    targets.sort()
    extra = sorted(set(range(1, 60)) - set(targets))
    queries = targets + extra
    rows = run_lean(["--inventory"], "".join(f"{d}\n" for d in queries))
    if len(rows) != len(queries):
        raise ValueError(f"expected {len(queries)} output lines, got {len(rows)}")
    for d, line in zip(queries, rows):
        ref = sorted(groups.get(d, []))
        a, b, c, *vs = line.split()
        actual = [] if vs == ["none"] else list(map(int, vs))
        if (int(a), b, int(c), actual) != (d, str(bool(ref)).lower(), len(ref), ref):
            raise ValueError(f"target {d}: expected {ref}, got {line}")
    total = sum(len(v) for v in groups.values())
    sizes = Counter(map(len, groups.values()))
    print(f"PASS: {len(targets)} squarefree 59-smooth targets, {len(groups)} nonempty, "
          f"{total} preimages")
    print(f"PASS: {len(extra)} additional nonsquarefree controls through 59")
    print("nonempty fiber sizes:", sorted(sizes.items()))
    print("maximal fiber size:", max(sizes), "at", min(d for d in groups
                                                        if len(groups[d]) == max(sizes)))
    print("through 59:", sum(d <= 59 for d in groups), "nonempty,",
          sum(len(v) for d, v in groups.items() if d <= 59), "preimages")
    for d in [1, 2, 3, 4, 6, 7, 15, 21, 35, 37, 39, 59, 65, 133]:
        print(f"D = {d}: {sorted(groups.get(d, []))}")


if __name__ == "__main__":
    check_full_index()
    check_range()
    check_fibers()
