import AllFibers
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Many squarefree arguments can share one prime denominator

Dirichlet's theorem is used only in this module. The inverse in `Inverse` does
not need primes in arithmetic progressions.
-/

namespace Abundancy

/-- The divisibility condition m | p+1 suffices, even if m is larger than p. -/
theorem shared_den {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hlarge : 3 < p)
    (hdiv : m ∣ p + 1) :
    Squarefree (p * m) ∧ (p * m).abundancyIndex.den = p :=
  (prime_denominator_iff hp hlarge _).mpr ⟨m, rfl, hm, (D_dvd m).trans hdiv⟩

theorem assemble_injective : Function.Injective assemble := by
  intro s t h
  have he := congrArg (fun n : ℕ ↦ coords n.abundancyIndex) h
  simp only [index_assemble, coords_value] at he
  exact congrArg Finsupp.support he

/-- Arbitrarily large prime denominators occur at least 2^k times on squarefree arguments. -/
theorem large_prime_fibers (k bound : ℕ) :
    ∃ p > bound, p.Prime ∧ ∃ s : Finset ℕ, s.card = 2 ^ k ∧
      ∀ n ∈ s, Squarefree n ∧ n.abundancyIndex.den = p := by
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq Nat.Primes k
  let M := assemble t
  have : NeZero M := ⟨(assemble_sq t).ne_zero⟩
  obtain ⟨p, hlarge, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1 : ZMod M) from isUnit_one.neg) (max bound (max 3 M))
  have hd : M ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hmod, neg_add_cancel]
  let f (u : Finset Nat.Primes) : ℕ := p * assemble u
  have hi : Function.Injective f :=
    fun _ _ he ↦ assemble_injective (Nat.eq_of_mul_eq_mul_left hp.pos he)
  refine ⟨p, by omega, hp, t.powerset.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_powerset, ht]
  · intro n hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    have hsub : assemble u ∣ M :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hu)
    exact shared_den (assemble_sq u) hp (by omega) (hsub.trans hd)

/-- The executable count has no uniform bound, even on prime arguments. -/
theorem unbounded_count (k bound : ℕ) :
    ∃ p > bound, p.Prime ∧ 2 ^ k ≤ fiberCount p := by
  obtain ⟨p, hlarge, hp, s, hcard, hset⟩ := large_prime_fibers k bound
  refine ⟨p, hlarge, hp, ?_⟩
  rw [fiberCount_eq, ← hcard]
  exact Finset.card_le_card fun n hn ↦ (mem_fiber_iff p n).mpr (hset n hn)

end Abundancy
