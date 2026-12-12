import Inverse

/-! Independent statements of the public claims and small kernel reductions. -/

open Abundancy

example (x : ℚ) (hx : 0 < x) :
    ∃! e : Nat.Primes →₀ ℤ,
      (∏ p ∈ e.support, (((p.val : ℚ) + 1) / p.val) ^ e p) = x :=
  basis x hx

example (x : ℚ) (hx : 0 < x) :
    (∏ p ∈ (coords x).support, (((p.val : ℚ) + 1) / p.val) ^ coords x p) = x :=
  value_coords hx

example (e : Nat.Primes →₀ ℤ) :
    coords (∏ p ∈ e.support, (((p.val : ℚ) + 1) / p.val) ^ e p) = e := coords_value e

example (x : ℚ) :
    (∃ n : ℕ, Squarefree n ∧ Nat.abundancyIndex n = x) ↔
      0 < x ∧ ∀ p : Nat.Primes, coords x p = 0 ∨ coords x p = 1 := image_iff x

example (x : ℚ) (n : ℕ) :
    recover x = some n ↔ Squarefree n ∧ Nat.abundancyIndex n = x := recover_some_iff x n

example (x : ℚ) :
    recover x = none ↔ ¬ ∃ n : ℕ, Squarefree n ∧ Nat.abundancyIndex n = x :=
  recover_none_iff x

example : Set.InjOn Nat.abundancyIndex {n : ℕ | Squarefree n} := injective_squarefree

#print axioms Abundancy.basis
#print axioms Abundancy.value_coords
#print axioms Abundancy.coords_value
#print axioms Abundancy.image_iff
#print axioms Abundancy.recover_some_iff
#print axioms Abundancy.recover_none_iff
#print axioms Abundancy.injective_squarefree

example : recover 0 = none := by decide +kernel
example : recover (-1) = none := by decide +kernel
example : recover 1 = some 1 := by decide +kernel
example : recover 2 = some 6 := by decide +kernel
example : recover (12/5) = some 30 := by decide +kernel
example : recover (7/4) = none := by decide +kernel
example : recover (9/4) = none := by decide +kernel
example : recover (6/5) = some 5 := by decide +kernel

example (n p : ℕ) (hn : Squarefree n) (hp : p ∈ n.primeFactors) :
    p ≤ max 3 (Nat.abundancyIndex n).den := denominator_bound hn hp

#print axioms Abundancy.largest_dvd_den
#print axioms Abundancy.denominator_bound

example : recover (9/5) = some 10 := by decide +kernel
example : recover (8/5) = some 15 := by decide +kernel
example : recover (5/3) = none := by decide +kernel

example (n p : ℕ) (hn : Squarefree n) (hp : p ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p) (h : 3 < p) :
    p ∣ (Nat.abundancyIndex n).den := largest_dvd_den hn hp hmax h
