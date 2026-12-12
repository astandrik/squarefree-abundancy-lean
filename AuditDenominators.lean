import Denominators

open Abundancy

example (k bound : ℕ) :
    ∃ p > bound, p.Prime ∧ ∃ s : Finset ℕ, s.card = 2 ^ k ∧
      ∀ n ∈ s, Squarefree n ∧ (Nat.abundancyIndex n).den = p :=
  large_prime_fibers k bound

#print axioms Abundancy.shared_den
#print axioms Abundancy.large_prime_fibers

example (m p : ℕ) (hm : Squarefree m) (hp : p.Prime) (hlarge : p > 3)
    (hd : m ∣ p + 1) :
    Squarefree (p * m) ∧ (Nat.abundancyIndex (p * m)).den = p :=
  shared_den hm hp hlarge hd

example (k bound : ℕ) : ∃ p > bound, p.Prime ∧ 2 ^ k ≤ fiberCount p :=
  unbounded_count k bound

#print axioms Abundancy.unbounded_count
