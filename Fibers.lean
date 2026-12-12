import Inverse
import Mathlib.Data.Rat.Lemmas

/-!
# Squarefree fibers of the reduced denominator
The transition deletes the largest prime. The search also carries a strict
prime bound, so no search over possible integer sizes is necessary.
-/

namespace Abundancy

/-- Reduced denominator of the abundancy index. -/
def D (n : ℕ) : ℕ := n.abundancyIndex.den

/-- Prime factors of m are strictly below the bound b. -/
def Below (m b : ℕ) : Prop := ∀ q ∈ m.primeFactors, q < b

theorem den_scale (x : ℚ) (a : ℕ) :
    (x * a).den = x.den / x.den.gcd a := by
  rw [Rat.mul_den, Rat.den_natCast, Rat.num_natCast, Int.natAbs_mul, Int.natAbs_natCast,
    mul_one, x.reduced.gcd_mul_left_cancel, Nat.gcd_comm]

theorem den_scale_one (x : ℚ) (a : ℕ) : (x * a).den = 1 ↔ x.den ∣ a := by
  rw [den_scale]
  constructor
  · intro h
    have hc := Nat.div_mul_cancel (Nat.gcd_dvd_left x.den a)
    rw [h, one_mul] at hc
    exact hc ▸ Nat.gcd_dvd_right x.den a
  · intro h
    rw [Nat.gcd_eq_left h, Nat.div_self x.den_pos]

theorem den_scale_dvd (x : ℚ) (a b : ℕ) :
    (x * a).den ∣ b ↔ x.den ∣ a * b := by
  rw [← den_scale_one, ← den_scale_one x, Nat.cast_mul, mul_assoc]

theorem D_dvd (n : ℕ) : D n ∣ n := by
  by_cases hn : n = 0
  · rw [hn]; exact dvd_zero _
  · unfold D Nat.abundancyIndex
    rw [← den_scale_one, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Rat.den_natCast]

theorem split_data {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hb : Below m p) :
    Squarefree (p * m) ∧ p ∈ (p * m).primeFactors ∧
      ∀ q ∈ (p * m).primeFactors, q ≤ p := by
  have hc := hp.coprime_iff_not_dvd.mpr fun h ↦
    (lt_irrefl p) (hb p (hp.mem_primeFactors h hm.ne_zero))
  have hs := (Nat.squarefree_mul hc).mpr ⟨(Nat.prime_iff.mp hp).squarefree, hm⟩
  refine ⟨hs, hp.mem_primeFactors (dvd_mul_right p m) hs.ne_zero, fun q hq ↦ ?_⟩
  have hprime := Nat.prime_of_mem_primeFactors hq
  rcases hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hd | hd
  · exact ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hd).le
  · exact (hb q (hprime.mem_primeFactors hd hm.ne_zero)).le

private theorem index_split {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hb : Below m p) :
    (p * m).abundancyIndex * p = m.abundancyIndex * ↑(p + 1 : ℕ) := by
  have hc := (Nat.squarefree_mul_iff.mp (split_data hm hp hb).1).1
  have hsum : (∑ d ∈ (p * m).divisors, d) = (p + 1) * ∑ d ∈ m.divisors, d := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
    simp [hp.divisors, hp.ne_one.symm, add_comm]
  have hm0 := hm.ne_zero
  have hp0 := hp.ne_zero
  rw [Nat.abundancyIndex, Nat.abundancyIndex, hsum, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem den_step {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (h3 : 3 < p)
    (hb : Below m p) : D (p * m) = p * (m.abundancyIndex * ↑(p + 1 : ℕ)).den := by
  obtain ⟨hs, hpm, hmax⟩ := split_data hm hp hb
  have hd := largest_dvd_den hs hpm hmax h3
  rw [← index_split hm hp hb, den_scale, Nat.gcd_eq_right hd, Nat.mul_div_cancel' hd]
  rfl

/-- Exact update when adjoining the largest prime, including cancellations. -/
theorem denominator_recurrence {m p : ℕ} (hm : Squarefree m) (hp : p.Prime)
    (h3 : 3 < p) (hb : Below m p) :
    D (p * m) = p * (D m / Nat.gcd (D m) (p + 1)) := by
  rw [den_step hm hp h3 hb, den_scale]
  rfl

/-- The nonrecursive prime-denominator test for a fixed largest prime. -/
theorem den_eq_prime_iff {m p : ℕ} (hm : Squarefree m) (hp : p.Prime)
    (h3 : 3 < p) (hb : Below m p) :
    D (p * m) = p ↔ D m ∣ p + 1 := by
  rw [den_step hm hp h3 hb, D, ← den_scale_one m.abundancyIndex (p+1)]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_one p).symm),
    fun h ↦ by rw [h, mul_one]⟩

/-- Splitting off a maximal prime leaves a squarefree integer with smaller primes. -/
theorem remove_max {n p : ℕ} (hn : Squarefree n) (hp : p ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p) :
    ∃ m, n = p * m ∧ Squarefree m ∧ Below m p := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨hcop, _, hm⟩ := Nat.squarefree_mul_iff.mp hn
  refine ⟨m, rfl, hm, fun q hq ↦ ?_⟩
  have hle := hmax q (Nat.primeFactors_mono (dvd_mul_left m p) hn.ne_zero hq)
  refine lt_of_le_of_ne hle fun he ↦ ?_
  have hnot := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hcop
  exact hnot (he ▸ Nat.dvd_of_mem_primeFactors hq)

/-- If D(m) divides p+1 then the upper bound on the primes of m is automatic. -/
theorem below_of_dvd_succ {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (h3 : 3 < p)
    (hd : D m ∣ p + 1) : Below m p := by
  intro q hq
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image m.primeFactors id ⟨q, hq⟩
  have hqr : q ≤ r := hmax q hq
  by_cases hr3 : 3 < r
  · have hdiv := (largest_dvd_den hm hr hmax hr3).trans hd
    exact hqr.trans_lt (smaller hp h3 ((Nat.mem_primeFactorsList (Nat.succ_ne_zero p)).mpr
      ⟨Nat.prime_of_mem_primeFactors hr, hdiv⟩))
  · omega

/-- Full fiber for p > 3. No side conditions on the size or coprimality of m are needed. -/
theorem prime_denominator_iff {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (n : ℕ) :
    Squarefree n ∧ D n = p ↔ ∃ m, n = p * m ∧ Squarefree m ∧ D m ∣ p + 1 := by
  constructor
  · rintro ⟨hn, he⟩
    have hpn := hp.mem_primeFactors (he ▸ D_dvd n) hn.ne_zero
    have hmax : ∀ q ∈ n.primeFactors, q ≤ p := by
      intro q hq
      have h : q ≤ max 3 (D n) := denominator_bound hn hq
      rwa [he, max_eq_right h3.le] at h
    obtain ⟨m, rfl, hm, hb⟩ := remove_max hn hpn hmax
    exact ⟨m, rfl, hm, (den_eq_prime_iff hm hp h3 hb).mp he⟩
  · rintro ⟨m, rfl, hm, hd⟩
    have hb := below_of_dvd_succ hm hp h3 hd
    exact ⟨(split_data hm hp hb).1, (den_eq_prime_iff hm hp h3 hb).mpr hd⟩

theorem small_iff (n : ℕ) : Squarefree n ∧ Below n 4 ↔ n ∈ (6 : ℕ).divisors := by
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
  constructor
  · rintro ⟨hn, hb⟩
    have hs : n.primeFactors ⊆ (6 : ℕ).primeFactors := by
      intro q hq
      have := (Nat.prime_of_mem_primeFactors hq).two_le
      have := hb q hq
      rw [h6, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hd := (Nat.prod_primeFactors_dvd_iff (n := n) (by decide : 6 ≠ 0)).mpr hs
    rw [Nat.prod_primeFactors_of_squarefree hn] at hd
    exact Nat.mem_divisors.mpr ⟨hd, by decide⟩
  · intro hn
    have hd := Nat.dvd_of_mem_divisors hn
    refine ⟨Squarefree.squarefree_of_dvd hd (by decide +kernel : Squarefree 6), fun q hq ↦ ?_⟩
    have h := Nat.primeFactors_mono hd (by decide : 6 ≠ 0) hq
    rw [h6, Finset.mem_insert, Finset.mem_singleton] at h
    omega

/-- The two small primes have singleton fibers. -/
theorem small_prime_iff {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) (n : ℕ) :
    Squarefree n ∧ D n = p ↔ n = p := by
  have hcases : ∀ k ∈ ({2,3} : Finset ℕ), ∀ b ∈ (6 : ℕ).divisors,
      D b = k ↔ b = k := by decide +kernel
  have hmem : p ∈ ({2,3} : Finset ℕ) := by
    have := hp.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  constructor
  · rintro ⟨hn, he⟩
    have hb : Below n 4 := by
      intro q hq
      have h : q ≤ max 3 (D n) := denominator_bound hn hq
      omega
    exact (hcases p hmem n ((small_iff n).mp ⟨hn, hb⟩)).mp he
  · intro he
    subst n
    have hm : p ∈ (6 : ℕ).divisors := by
      have ht : ({2,3} : Finset ℕ) ⊆ (6 : ℕ).divisors := by decide +kernel
      exact ht hmem
    exact ⟨(Nat.prime_iff.mp hp).squarefree, (hcases p hmem p hm).mpr rfl⟩

/-- For q dividing t, removing q reduces a denominator divisibility test to one on m. -/
theorem strip_iff {m q t : ℕ} (hm : Squarefree m) (hq : q.Prime) (h3 : 3 < q)
    (hb : Below m q) (hd : q ∣ t) :
    D (q * m) ∣ t ↔ D m ∣ (q + 1) * (t / q) := by
  rw [den_step hm hq h3 hb, ← Nat.dvd_div_iff_mul_dvd hd, den_scale_dvd]
  rfl

/-- Allowable largest primes for squarefree n with D(n) dividing t. -/
def choices (b t : ℕ) : Finset ℕ := t.primeFactors.filter fun q ↦ 3 < q ∧ q < b

private theorem choice_info {b t q : ℕ} (h : q ∈ choices b t) :
    q.Prime ∧ q ∣ t ∧ 3 < q ∧ q < b := by
  obtain ⟨hq, h3, hb⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, h3, hb⟩

/-- Enumerate squarefree m whose primes are below b and for which D(m) divides t.
For the specification we assume b ≥ 4 and t > 0. Only b must decrease. -/
def collect (b t : ℕ) : Finset ℕ :=
  ((6 : ℕ).divisors.filter fun n ↦ D n ∣ t) ∪
    (choices b t).attach.biUnion fun q ↦
      (collect q.val ((q.val + 1) * (t / q.val))).image (q.val * ·)
termination_by b
decreasing_by exact (choice_info q.property).2.2.2

/-- Soundness and completeness of the recursive enumeration. -/
theorem mem_collect_iff {b t : ℕ} (hb : 3 < b) (ht : 0 < t) (n : ℕ) :
    n ∈ collect b t ↔ Squarefree n ∧ Below n b ∧ D n ∣ t := by
  induction b using Nat.strong_induction_on generalizing t n with
  | h b ih =>
    rw [collect, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro (⟨hs, hd⟩ | ⟨q, _, hn⟩)
      · obtain ⟨hn, hsmall⟩ := (small_iff n).mpr hs
        exact ⟨hn, fun r hr ↦ (hsmall r hr).trans_le hb, hd⟩
      · obtain ⟨hq, hd, h3, hlt⟩ := choice_info q.property
        have hpos := Nat.mul_pos (Nat.succ_pos q.val)
          (Nat.div_pos (Nat.le_of_dvd ht hd) hq.pos)
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hs, hbelow, hdiv⟩ := (ih q.val hlt h3 hpos m).mp hm
        obtain ⟨hs', _, hmax⟩ := split_data hs hq hbelow
        exact ⟨hs', fun r hr ↦ (hmax r hr).trans_lt hlt,
          (strip_iff hs hq h3 hbelow hd).mpr hdiv⟩
    · rintro ⟨hn, hbelow, hdiv⟩
      by_cases hs : Below n 4
      · exact Or.inl ⟨(small_iff n).mp ⟨hn, hs⟩, hdiv⟩
      · unfold Below at hs
        push Not at hs
        obtain ⟨r, hr, h4⟩ := hs
        obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image n.primeFactors id ⟨r, hr⟩
        have h3 : 3 < q := h4.trans (hmax r hr)
        have hlt := hbelow q hq
        have hprime := Nat.prime_of_mem_primeFactors hq
        have hd := (largest_dvd_den hn hq hmax h3).trans hdiv
        have hc : q ∈ choices b t :=
          Finset.mem_filter.mpr ⟨hprime.mem_primeFactors hd ht.ne', h3, hlt⟩
        refine Or.inr ⟨⟨q, hc⟩, Finset.mem_attach _ _, ?_⟩
        obtain ⟨m, rfl, hm, hm'⟩ := remove_max hn hq hmax
        have hpos := Nat.mul_pos (Nat.succ_pos q)
          (Nat.div_pos (Nat.le_of_dvd ht hd) hprime.pos)
        exact Finset.mem_image.mpr ⟨m, (ih q hlt h3 hpos m).mpr
          ⟨hm, hm', (strip_iff hm hprime h3 hm' hd).mp hdiv⟩, rfl⟩

/-- All squarefree integers with the given prime denominator. -/
def primeFiber (p : ℕ) : Finset ℕ :=
  if p ≤ 3 then {p} else (collect p (p + 1)).image (p * ·)

theorem mem_primeFiber_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n ∈ primeFiber p ↔ Squarefree n ∧ n.abundancyIndex.den = p := by
  change _ ↔ Squarefree n ∧ D n = p
  by_cases h : p ≤ 3
  · rw [primeFiber, if_pos h, Finset.mem_singleton, small_prime_iff hp h]
  · have h3 := lt_of_not_ge h
    rw [primeFiber, if_neg h, Finset.mem_image, prime_denominator_iff hp h3]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨hs, _, hd⟩ := (mem_collect_iff h3 (Nat.succ_pos p) m).mp hm
      exact ⟨m, rfl, hs, hd⟩
    · rintro ⟨m, rfl, hs, hd⟩
      exact ⟨m, (mem_collect_iff h3 (Nat.succ_pos p) m).mpr
        ⟨hs, below_of_dvd_succ hs hp h3 hd, hd⟩, rfl⟩

end Abundancy
