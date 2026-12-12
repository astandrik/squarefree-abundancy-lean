import Basis

/-!
# Inverting the abundancy index on squarefree naturals

`recover` computes a preimage or rejects. Its specification uses mathlib's
`Nat.abundancyIndex` directly and applies even to nonpositive inputs.
-/

namespace Abundancy

/-- Product of the distinct primes in a finite set. -/
def assemble (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

theorem assemble_sq (s : Finset Nat.Primes) : Squarefree (assemble s) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.property q.property).mpr
      (fun he ↦ h (Subtype.ext he)))
  · intro p _
    exact (Nat.prime_iff.mp p.property).squarefree

theorem assemble_eq (s : Finset Nat.Primes) :
    assemble s = ∏ p ∈ s.image (fun p : Nat.Primes ↦ p.val), p := by
  rw [Finset.prod_image (g := fun p : Nat.Primes ↦ p.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
  rfl

theorem squarefree_assemble {n : ℕ} (hn : Squarefree n) :
    ∃ s : Finset Nat.Primes, assemble s = n := by
  let f : {p // p ∈ n.primeFactors} → Nat.Primes :=
    fun p ↦ ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
  refine ⟨n.primeFactors.attach.image f, ?_⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.val) h)
  rw [assemble, Finset.prod_image hf.injOn]
  exact (Finset.prod_attach n.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hn)

/-- The coordinate vector that selects exactly the members of s. -/
def indicator (s : Finset Nat.Primes) : Coords where
  support := s
  toFun p := if p ∈ s then 1 else 0
  mem_support_toFun p := by by_cases h : p ∈ s <;> simp [h]

theorem value_indicator (s : Finset Nat.Primes) :
    value (indicator s) = ∏ p ∈ s, weight p := by
  change (∏ p ∈ s, weight p ^ (if p ∈ s then (1 : ℤ) else 0)) = _
  exact Finset.prod_congr rfl fun p hp ↦ by rw [if_pos hp, zpow_one]

theorem sum_divisors {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, d) = ∏ p ∈ n.primeFactors, (p + 1) := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ← ArithmeticFunction.isMultiplicative_sigma.prod_primeFactors hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  simp [ArithmeticFunction.sigma_one_apply, hprime.divisors, hprime.ne_one.symm, add_comm]

private theorem index_product {n : ℕ} (hn : Squarefree n) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, ((p : ℚ) + 1) / p := by
  rw [Nat.abundancyIndex, sum_divisors hn, Finset.prod_div_distrib, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hn]
  simp

/-- The arithmetic link between a finite prime set and its binary expansion. -/
theorem index_assemble (s : Finset Nat.Primes) :
    (assemble s).abundancyIndex = value (indicator s) := by
  have hs : ∀ p ∈ s.image (fun p : Nat.Primes ↦ p.val), Nat.Prime p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  rw [index_product (assemble_sq s), assemble_eq, Nat.primeFactors_prod hs,
    Finset.prod_image (g := fun p : Nat.Primes ↦ p.val) (fun _ _ _ _ h ↦ Subtype.ext h),
    value_indicator]
  rfl

/-- Every nonzero coordinate must equal one. This test is finite and executable. -/
def binary (e : Coords) : Bool := decide (∀ p ∈ e.support, e p = 1)

theorem binary_iff (e : Coords) : binary e = true ↔ ∀ p, e p = 0 ∨ e p = 1 := by
  rw [binary, decide_eq_true_eq]
  exact ⟨fun h p ↦ or_iff_not_imp_left.mpr fun hp ↦ h p (Finsupp.mem_support_iff.mpr hp),
    fun h p hp ↦ (h p).resolve_left (Finsupp.mem_support_iff.mp hp)⟩

theorem binary_indicator (s : Finset Nat.Primes) : binary (indicator s) = true := by
  rw [binary_iff]
  intro p
  by_cases h : p ∈ s <;> simp [indicator, h]

theorem indicator_support {e : Coords} (h : binary e = true) : indicator e.support = e := by
  ext p
  rcases (binary_iff e).mp h p with h' | h' <;> simp [indicator, Finsupp.mem_support_iff, h']

/-- Returns exactly the squarefree natural with the given index, if one exists. -/
def recover (x : ℚ) : Option ℕ :=
  if 0 < x then
    let e := coords x
    if binary e then some (assemble e.support) else none
  else none

theorem recover_assemble (s : Finset Nat.Primes) :
    recover (assemble s).abundancyIndex = some (assemble s) := by
  rw [index_assemble, recover, if_pos (value_pos _)]
  simp only [coords_value, binary_indicator, if_true]
  rfl

theorem recover_index {n : ℕ} (hn : Squarefree n) :
    recover n.abundancyIndex = some n := by
  obtain ⟨s, rfl⟩ := squarefree_assemble hn
  exact recover_assemble s

/-- Exact specification of successful recovery, including uniqueness. -/
theorem recover_some_iff (x : ℚ) (n : ℕ) :
    recover x = some n ↔ Squarefree n ∧ n.abundancyIndex = x := by
  constructor
  · by_cases hx : 0 < x
    · by_cases he : binary (coords x) = true
      · simp only [recover, hx, if_true, he, Option.some.injEq]
        rintro rfl
        exact ⟨assemble_sq _, by rw [index_assemble, indicator_support he, value_coords hx]⟩
      · simp [recover, hx, he]
    · simp [recover, hx]
  · rintro ⟨hn, rfl⟩
    exact recover_index hn

/-- A negative answer rules out all squarefree inputs without a search bound. -/
theorem recover_none_iff (x : ℚ) :
    recover x = none ↔ ¬ ∃ n : ℕ, Squarefree n ∧ n.abundancyIndex = x := by
  simp only [← recover_some_iff]
  cases recover x <;> simp

/-- A rational has a squarefree preimage exactly when its coordinates are binary. -/
theorem image_iff (x : ℚ) :
    (∃ n : ℕ, Squarefree n ∧ n.abundancyIndex = x) ↔
      0 < x ∧ ∀ p, coords x p = 0 ∨ coords x p = 1 := by
  rw [← binary_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨s, rfl⟩ := squarefree_assemble hn
    rw [index_assemble, coords_value]
    exact ⟨value_pos _, binary_indicator s⟩
  · rintro ⟨hx, he⟩
    exact ⟨assemble (coords x).support, (recover_some_iff x _).mp (by simp [recover, hx, he])⟩

/-- The Erdős–Kanold observation follows from the left inverse. -/
theorem injective_squarefree :
    Set.InjOn Nat.abundancyIndex {n : ℕ | Squarefree n} := by
  intro m hm n hn he
  exact Option.some.inj ((recover_index hm).symm.trans
    ((congrArg recover he).trans (recover_index hn)))

/-- A largest prime factor above 3 survives in the reduced denominator. -/
theorem largest_dvd_den {n p : ℕ} (hn : Squarefree n) (hp : p ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p) (h : 3 < p) : p ∣ n.abundancyIndex.den := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.abundancyIndex := by
    obtain ⟨s, rfl⟩ := squarefree_assemble hn
    rw [index_assemble]
    exact value_pos _
  let a := ∏ q ∈ n.primeFactors, (q + 1)
  have he : (a : ℚ) / n =
      (n.abundancyIndex.num.natAbs : ℚ) / n.abundancyIndex.den := by
    rw [ratio_eq hpos, Nat.abundancyIndex, sum_divisors hn]
  have cross : a * n.abundancyIndex.den = n.abundancyIndex.num.natAbs * n := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne_zero)
      (Nat.cast_ne_zero.mpr n.abundancyIndex.den_ne_zero)).mp he
  have hd : p ∣ a * n.abundancyIndex.den := by
    rw [cross]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  refine (hprime.dvd_mul.mp hd).resolve_left fun ha ↦ ?_
  obtain ⟨q, hq, hdq⟩ := ((Nat.prime_iff.mp hprime).dvd_finsetProd_iff _).mp ha
  have hle := hmax q hq
  have hmem := (Nat.mem_primeFactorsList (Nat.succ_ne_zero q)).mpr ⟨hprime, hdq⟩
  by_cases hq3 : 3 < q
  · exact (not_lt.mpr hle) (smaller (Nat.prime_of_mem_primeFactors hq) hq3 hmem)
  · have := Nat.le_of_dvd (Nat.succ_pos q) hdq
    have := hprime.ne_zero
    have h4 : p ≠ 4 := fun he ↦ (by decide : ¬ Nat.Prime 4) (he ▸ hprime)
    omega

/-- Finite completeness bound used by the independent subset check. -/
theorem denominator_bound {n p : ℕ} (hn : Squarefree n) (hp : p ∈ n.primeFactors) :
    p ≤ max 3 n.abundancyIndex.den := by
  obtain ⟨q, hq, hm⟩ := Finset.exists_max_image n.primeFactors id ⟨p, hp⟩
  have hle : p ≤ q := hm p hp
  by_cases h : 3 < q
  · have hd := largest_dvd_den hn hq hm h
    exact hle.trans (le_max_of_le_right (Nat.le_of_dvd n.abundancyIndex.den_pos hd))
  · exact hle.trans (le_max_of_le_left (le_of_not_gt h))

end Abundancy
