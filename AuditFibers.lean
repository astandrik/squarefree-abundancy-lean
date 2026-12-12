import Fibers

/-! Literal contracts use mathlib's reduced denominator directly. -/

open Abundancy

example (m p : ℕ) (hm : Squarefree m) (hp : p.Prime) (h3 : 3 < p)
    (hb : ∀ q ∈ m.primeFactors, q < p) :
    (p * m).abundancyIndex.den =
      p * (m.abundancyIndex.den / Nat.gcd m.abundancyIndex.den (p + 1)) :=
  denominator_recurrence hm hp h3 hb

example (m p : ℕ) (hm : Squarefree m) (hp : p.Prime) (h3 : 3 < p)
    (hb : ∀ q ∈ m.primeFactors, q < p) :
    (p * m).abundancyIndex.den = p ↔ m.abundancyIndex.den ∣ p + 1 :=
  den_eq_prime_iff hm hp h3 hb

example (m p : ℕ) (hm : Squarefree m) (hp : p.Prime) (h3 : 3 < p)
    (hd : m.abundancyIndex.den ∣ p + 1) : ∀ q ∈ m.primeFactors, q < p :=
  below_of_dvd_succ hm hp h3 hd

example (p n : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    Squarefree n ∧ n.abundancyIndex.den = p ↔
      ∃ m, n = p * m ∧ Squarefree m ∧ m.abundancyIndex.den ∣ p + 1 :=
  prime_denominator_iff hp h3 n

example (p n : ℕ) (hp : p.Prime) (hs : p ≤ 3) :
    Squarefree n ∧ n.abundancyIndex.den = p ↔ n = p :=
  small_prime_iff hp hs n

example (m q t : ℕ) (hm : Squarefree m) (hq : q.Prime) (h3 : 3 < q)
    (hb : ∀ r ∈ m.primeFactors, r < q) (hd : q ∣ t) :
    (q * m).abundancyIndex.den ∣ t ↔ m.abundancyIndex.den ∣ (q + 1) * (t / q) :=
  strip_iff hm hq h3 hb hd

example (b t n : ℕ) (hb : 3 < b) (ht : 0 < t) :
    n ∈ collect b t ↔
      Squarefree n ∧ (∀ q ∈ n.primeFactors, q < b) ∧ n.abundancyIndex.den ∣ t :=
  mem_collect_iff hb ht n

example (p n : ℕ) (hp : p.Prime) :
    n ∈ primeFiber p ↔ Squarefree n ∧ n.abundancyIndex.den = p :=
  mem_primeFiber_iff hp n

#print axioms Abundancy.denominator_recurrence
#print axioms Abundancy.den_eq_prime_iff
#print axioms Abundancy.below_of_dvd_succ
#print axioms Abundancy.prime_denominator_iff
#print axioms Abundancy.small_prime_iff
#print axioms Abundancy.strip_iff
#print axioms Abundancy.mem_collect_iff
#print axioms Abundancy.mem_primeFiber_iff

example : primeFiber 2 = {2} := by decide +kernel
example : primeFiber 3 = {3} := by decide +kernel
example : primeFiber 5 = {5, 10, 15, 30} := by decide +kernel
example : primeFiber 7 = {7, 14, 42} := by decide +kernel
example : primeFiber 13 = {13, 26, 78, 91, 182, 546} := by decide +kernel
example : primeFiber 59 = {59, 118, 177, 295, 354, 590, 885, 1770} := by decide +kernel
