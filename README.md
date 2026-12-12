# Inverting the Abundancy Index on Squarefree Integers

**Verified recovery, enumeration and counting in Lean 4**

Anton Standrik · 12 December 2026

Write I(n) = σ(n)/n for the sum of positive divisors divided by n. Write D(n)
for its positive denominator in lowest terms. All preimages in this project
are squarefree positive integers.

- `recover x` returns the unique preimage of a rational index, or `none`.
- `admissible d` decides whether d occurs as a denominator.
- `fiber d` lists the entire denominator preimage as a finite set.
- `fiberCount d` computes its size without constructing the output list.

There is no cutoff on the integers in the answer. In particular, a composite
denominator can have several preimages. For example, 133 has seven, including
3,990. The specialized prime search is included, and
`fiber_prime` proves that its output agrees with the general algorithm.

## Reproduce from the ZIP

Use a POSIX shell, Git, [elan](https://lean-lang.org/install/) and Python 3.10
or newer with its standard library. In the extracted directory, alongside
`lean-toolchain`, run

```sh
shasum -a 256 -c SHA256SUMS
sh cache.sh
sh verify.sh
```

On Linux the checksum command may be replaced by `sha256sum -c SHA256SUMS`.
The external toolchain and libraries are not included. The initial setup
uses the network when they are missing. The first script requests the prebuilt
mathlib imports and their dependencies. If you already have the matching
Lake dependency cache, you can skip that script. Keep the manifest unchanged.

The release was checked with Lean 4.33.1 and upstream mathlib
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Only external dependency caches are needed. All local source modules must
build in the extracted project.

The verification script runs Lake, confirms an up-to-date build, checks four
audit files, replays the five modules with `leanchecker`, exercises the driver
and runs the independent Python tests. The audit checks 37 explicit theorem
types, checks each axiom list against `propext`, `Classical.choice` and
`Quot.sound`, and includes 30 examples by `decide +kernel`. Replay is a
second pass using Lean's kernel. To build just the computational part without
the additional multiplicity theorem, use `lake build AllFibers`.

## Examples

```sh
lake env lean --run Run.lean 12 5
lake env lean --run Run.lean 7 4
lake env lean --run Run.lean --fiber 133
lake env lean --run Run.lean --count 133
lake env lean --run Run.lean --range 25
```

The first query gives prime coordinates `[(2, 1), (3, 1), (5, 1)]` and returns
30. The second gives `[(2, 1), (3, 1), (7, -1)]` and returns `none`. In fact
I(4) = 7/4 but 4 is not squarefree.

For 133 the list and the count are

```text
133 266 665 798 1330 1995 3990
7
```

The last command prints each attainable denominator through 25 on its own
line. A denominator must be a positive integer at the CLI. For a full index
the numerator can be signed. For batch queries, put one pair or one target
per line, with a single space between the integers in a pair.

```sh
printf '1 1\n2 1\n5 3\n9 4\n' | lake env lean --run Run.lean --batch
printf '1\n2\n4\n6\n21\n35\n' | lake env lean --run Run.lean --fibers
printf '15\n35\n' | lake env lean --run Run.lean --inventory
```

`--fibers` prints a sorted list or `none`. The test interface `--inventory`
prints the target, Boolean range decision, count and list on each line.

## Mathematical specification

D(n) = n/gcd(n,σ(n)). A target d occurs exactly when d is squarefree and
gcd(d,σ(d)) = 1. In that case d itself belongs to its fiber. The odd
targets satisfy the prime-pair condition of
[OEIS A255602](https://oeis.org/A255602). The only even target is 2.

For an attainable d with largest prime p greater than 3, put e = d/p.
For every squarefree divisor r of p+1, recursively find all m with
D(m) = e·r and return p·m. The calls have smaller largest prime even
when the target grows. The child images are disjoint, so their counts add.
If the largest prime is at most 3 the only candidates are 1, 2, 3 and 6.
The code rejects unattainable targets before recursing.

The functions use exact arithmetic. Integer factorization, repeated subproblems
and large output sets may be expensive. We claim no asymptotic speedup.

## Proof map

Names are in the namespace `Abundancy`. The target uses
[`Nat.abundancyIndex`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/FactorisationProperties.lean#L78)
and the reduced denominator `Rat.den` directly.

| Source | Main results | Content |
|---|---|---|
| `Basis.lean` | `basis`, `value_coords`, `coords_value` | Expansion and two inverse laws |
| `Inverse.lean` | `image_iff`, `recover_some_iff`, `recover_none_iff` | Full index, success and rejection |
| `Inverse.lean` | `largest_dvd_den`, `denominator_bound` | A largest prime above 3 survives reduction |
| `Fibers.lean` | `denominator_recurrence`, `prime_denominator_iff`, `mem_primeFiber_iff` | Forward step and the prime case |
| `AllFibers.lean` | `D_idempotent`, `range_iff`, `admissible_iff`, `range_iff_odd_or_two` | Fixed points, exact image and prime-pair criterion |
| `AllFibers.lean` | `peel_iff`, `next_lt`, `mem_fiber_iff`, `fiber_step`, `fiber_prime` | Exact inverse step, termination, complete lists and prime specialization |
| `AllFibers.lean` | `branch_unique`, `card_step`, `fiberCount_eq` | No repeated branches and a verified count |
| `AllFibers.lean` | `below_iff` | A squarefree integer and its denominator agree on smoothness bounds above 3 |
| `Denominators.lean` | `large_prime_fibers`, `unbounded_count` | For every k and B some prime above B has at least 2^k preimages |

Only the last source uses Dirichlet's theorem. The files `Audit.lean`,
`AuditFibers.lean`, `AuditAllFibers.lean` and `AuditDenominators.lean`
state the contracts checked by `check_lean.py`.

## Reproducing the numerical checks

Run `python3 check_examples.py` after the build to repeat only these tests.
The executable is queried directly by Python. The finite checks and the CLI
are outside the universal proofs.

1. For full indices, a divisor sieve supplies the 6,083 squarefree arguments
   up to 10,000. A separate exact-rational table from all 2,048 subsets of
   primes through 31 checks 1,936 reduced fractions with numerator through
   100 and denominator through 31. Eight boundary cases bring the total to
   10,075 calls, including overlap.
2. A divisor sieve and an independent strikeout of multiples of squares
   check every target through 33,069. Removing 2 from the Lean list gives
   exactly the 10,000 odd terms in Amiram Eldar's
   [OEIS A255602 table](https://oeis.org/A255602/b255602.txt).
   The test compares the SHA-256 digest of the reconstructed index-value
   rows to the public file as retrieved on 12 December 2026. It makes no
   network request. Expected digest, using one space and LF per row, is
   `9af75c9cb837ffe5ddb8f84cb34aa13353d856ee8e455b7c78cec3611d43cf09`.
3. Python groups all 131,072 divisors of the product of the primes up to
   59 by their actual reduced denominators. Each divisor is also a target.
   The bound in `below_iff` guarantees complete reference lists for
   this domain. The test compares all flags, counts and sorted lists,
   including the empty ones. It also checks the 22 nonsquarefree targets
   through 59, which are outside the divisor set.

Selected expected lines

```text
PASS: 37 literal contracts and axiom lists, 30 kernel examples
PASS: 10075 full-index queries, counting overlap between groups
PASS: 10001 admissible denominators through 33069
PASS: OEIS A255602, 10000 rows plus the sole even target 2
PASS: 131072 squarefree 59-smooth targets, 6757 nonempty, 131072 preimages
PASS: 22 additional nonsquarefree controls through 59
```

## Context

The earlier [mathlib proposal #46870](https://github.com/leanprover-community/mathlib4/pull/46870/files)
proved squarefree injectivity. This project uses its product identity and
recovers injectivity from a verified inverse. It does not import the PR branch.
[Erdős (1959), p. 173](https://users.renyi.hu/~p_erdos/1959-21.pdf#page=3)
already implies uniqueness of the signed prime coordinates.
[Pollack, Theorem 4.1](https://www.pollack-math.net/combined3.pdf#page=8)
studies counts up to a size bound for fixed denominators. The accompanying
paper distinguishes these results from the verified enumeration and discloses
AI assistance.
