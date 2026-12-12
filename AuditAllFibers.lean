import AllFibers

/-! Literal contracts for the range, general enumeration and counts. -/

open Abundancy

example (n : ℕ) (hn : n ≠ 0) :
    n.abundancyIndex.den = n / Nat.gcd n (∑ i ∈ n.divisors, i) := D_formula hn

example (n : ℕ) (hn : Squarefree n) :
    (n.abundancyIndex.den).abundancyIndex.den = n.abundancyIndex.den :=
  D_idempotent hn

example (d : ℕ) :
    (∃ n : ℕ, Squarefree n ∧ n.abundancyIndex.den = d) ↔
      Squarefree d ∧ d.Coprime (∑ i ∈ d.divisors, i) := range_iff d

example (d : ℕ) :
    admissible d = true ↔ Squarefree d ∧ d.Coprime (∑ i ∈ d.divisors, i) :=
  admissible_iff d

example (d : ℕ) :
    (∃ n : ℕ, Squarefree n ∧ n.abundancyIndex.den = d) ↔
      d = 2 ∨ (Odd d ∧ Squarefree d ∧
        ∀ p ∈ d.primeFactors, ∀ q ∈ d.primeFactors, q ≠ p → ¬ q ∣ p + 1) :=
  range_iff_odd_or_two d

example (n b : ℕ) (hn : Squarefree n) (hb : 3 < b) :
    (∀ p ∈ n.primeFactors, p < b) ↔ (∀ p ∈ n.abundancyIndex.den.primeFactors, p < b) :=
  below_iff hn hb

example (k r : ℕ) (hk : k ≠ 0) : r ∈ sqDivs k ↔ Squarefree r ∧ r ∣ k :=
  mem_sqDivs hk r

example (p e n : ℕ) (hp : p.Prime) (h3 : 3 < p) (h : ∀ q ∈ e.primeFactors, q < p)
    (ha : Squarefree (p * e) ∧ (p * e).Coprime (∑ i ∈ (p * e).divisors, i)) :
    Squarefree n ∧ n.abundancyIndex.den = p * e ↔
      ∃ r ∈ sqDivs (p + 1), ∃ m, n = p * m ∧ Squarefree m ∧ m.abundancyIndex.den = e * r :=
  peel_iff hp h3 h ha n

example (d r : ℕ) (ha : Allowed d) (h3 : 3 < topPrime d) (hr : r ∈ sqDivs (topPrime d + 1)) :
    topPrime (d / topPrime d * r) < topPrime d := next_lt ha h3 hr

example (d n : ℕ) :
    n ∈ fiber d ↔ Squarefree n ∧ n.abundancyIndex.den = d :=
  mem_fiber_iff d n

example (d : ℕ) : (fiber d).Nonempty ↔ admissible d = true := fiber_nonempty_iff d

example (p : ℕ) (hp : p.Prime) : fiber p = primeFiber p := fiber_prime hp

example (p n : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    n ∈ fiber p ↔ ∃ m, n = p * m ∧ Squarefree m ∧ m.abundancyIndex.den ∣ p + 1 :=
  fiber_prime_iff hp h3 n

example (p e m m' r r' : ℕ) (hp : p > 0) (he : e > 0)
    (hm : m ∈ fiber (e * r)) (hm' : m' ∈ fiber (e * r')) (h : p * m = p * m') :
    r = r' := branch_unique hp he hm hm' h

example (d : ℕ) (ha : Allowed d) (h3 : 3 < topPrime d) :
    fiber d = (sqDivs (topPrime d + 1)).biUnion fun r ↦
      (fiber (d / topPrime d * r)).image (topPrime d * ·) := fiber_step ha h3

example (d : ℕ) (ha : Allowed d) (h3 : 3 < topPrime d) :
    (fiber d).card = ∑ r ∈ sqDivs (topPrime d + 1), (fiber (d / topPrime d * r)).card :=
  card_step ha h3

example (d : ℕ) : fiberCount d = (fiber d).card := fiberCount_eq d

#print axioms Abundancy.D_formula
#print axioms Abundancy.D_idempotent
#print axioms Abundancy.range_iff
#print axioms Abundancy.admissible_iff
#print axioms Abundancy.range_iff_odd_or_two
#print axioms Abundancy.below_iff
#print axioms Abundancy.mem_sqDivs
#print axioms Abundancy.peel_iff
#print axioms Abundancy.next_lt
#print axioms Abundancy.mem_fiber_iff
#print axioms Abundancy.fiber_nonempty_iff
#print axioms Abundancy.fiber_prime
#print axioms Abundancy.fiber_prime_iff
#print axioms Abundancy.branch_unique
#print axioms Abundancy.fiber_step
#print axioms Abundancy.card_step
#print axioms Abundancy.fiberCount_eq

example : fiber 0 = ∅ := by decide +kernel
example : fiber 1 = {1, 6} := by decide +kernel
example : fiber 2 = {2} := by decide +kernel
example : fiber 3 = {3} := by decide +kernel
example : fiber 4 = ∅ := by decide +kernel
example : fiber 6 = ∅ := by decide +kernel
example : fiber 7 = {7, 14, 42} := by decide +kernel
example : fiber 15 = ∅ := by decide +kernel
example : fiber 21 = {21} := by decide +kernel
example : fiber 35 = {35, 70, 105, 210} := by decide +kernel
example : fiber 39 = {39, 273} := by decide +kernel
example : fiber 133 = {133, 266, 665, 798, 1330, 1995, 3990} := by decide +kernel
example : fiberCount 133 = 7 := by decide +kernel
