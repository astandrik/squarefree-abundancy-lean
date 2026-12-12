import Fibers

/-!
# All reduced denominators on squarefree arguments

The range consists of the squarefree fixed points of the denominator map.
The inverse below recurses on the largest prime of the target, not its size.
-/

namespace Abundancy

/-- The arithmetic condition on a target denominator, with no search over preimages. -/
def Allowed (d : ℕ) : Prop := Squarefree d ∧ d.Coprime (∑ i ∈ d.divisors, i)

/-- Use the distinct-prime product after testing squarefreeness. -/
def admissible (d : ℕ) : Bool :=
  decide (Squarefree d ∧ d.Coprime (∏ p ∈ d.primeFactors, (p + 1)))

theorem admissible_iff (d : ℕ) : admissible d = true ↔ Allowed d := by
  rw [admissible, decide_eq_true_eq, Allowed]
  by_cases hd : Squarefree d
  · rw [sum_divisors hd]
  · simp [hd]

theorem D_formula {n : ℕ} (hn : n ≠ 0) :
    D n = n / Nat.gcd n (∑ i ∈ n.divisors, i) := by
  have aux (a : ℕ) : ((a : ℚ) / n).den = n / Nat.gcd n a := by
    have he : (a : ℚ) / n = Rat.divInt a n := by simp [Rat.divInt_eq_div]
    rw [he, Rat.den_divInt, if_neg (by exact_mod_cast hn),
      Int.natAbs_natCast, Int.gcd_natCast_natCast]
  exact aux _

theorem fixed_iff_coprime {n : ℕ} (hn : n ≠ 0) :
    D n = n ↔ n.Coprime (∑ i ∈ n.divisors, i) := by
  rw [D_formula hn, Nat.div_eq_self, or_iff_right hn, Nat.coprime_iff_gcd_eq_one]

/-- On squarefree inputs D(n) is coprime even to the unreduced numerator. -/
theorem D_coprime_sigma {n : ℕ} (hn : Squarefree n) :
    (D n).Coprime (∑ i ∈ n.divisors, i) := by
  rw [D_formula hn.ne_zero, sum_divisors hn]
  exact Nat.coprime_div_gcd_of_squarefree hn
    (Finset.prod_pos fun q _ ↦ Nat.succ_pos q).ne'

/-- The image is contained in the set of allowable targets. -/
theorem allowed_D {n : ℕ} (hn : Squarefree n) : Allowed (D n) := by
  have hd := D_dvd n
  have hs := Squarefree.squarefree_of_dvd hd hn
  refine ⟨hs, Nat.Coprime.of_dvd_right ?_ (D_coprime_sigma hn)⟩
  rw [sum_divisors hs, sum_divisors hn]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn.ne_zero)

/-- The reduced denominator map is idempotent on squarefree inputs. -/
theorem D_idempotent {n : ℕ} (hn : Squarefree n) : D (D n) = D n :=
  (fixed_iff_coprime (allowed_D hn).1.ne_zero).mpr (allowed_D hn).2

/-- Exact range, including the empty fiber at zero. -/
theorem range_iff (d : ℕ) :
    (∃ n : ℕ, Squarefree n ∧ D n = d) ↔
      Squarefree d ∧ d.Coprime (∑ i ∈ d.divisors, i) := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact allowed_D hn
  · rintro ⟨hd, hc⟩
    exact ⟨d, hd, (fixed_iff_coprime hd.ne_zero).mpr hc⟩

/-- Largest prime divisor, using zero for an empty support. -/
def topPrime (d : ℕ) : ℕ := d.primeFactors.sup id

theorem le_top {d p : ℕ} (hp : p ∈ d.primeFactors) : p ≤ topPrime d :=
  Finset.le_sup (f := id) hp

theorem top_mem {d : ℕ} (h : 0 < topPrime d) : topPrime d ∈ d.primeFactors := by
  by_cases he : d.primeFactors.Nonempty
  · obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup d.primeFactors he id
    rw [topPrime, heq]
    exact hq
  · simp [topPrime, Finset.not_nonempty_iff_eq_empty.mp he] at h

theorem below_transfer {m p : ℕ} (hm : Squarefree m) (h3 : 3 < p) (h : Below (D m) p) :
    Below m p := by
  intro r hr
  obtain ⟨q, hq, he⟩ := Finset.exists_max_image m.primeFactors id ⟨r, hr⟩
  have hrq : r ≤ q := he r hr
  by_cases hq3 : 3 < q
  · have hd := largest_dvd_den hm hq he hq3
    exact hrq.trans_lt (h q ((Nat.prime_of_mem_primeFactors hq).mem_primeFactors hd
      (allowed_D hm).1.ne_zero))
  · omega

/-- A squarefree argument and its denominator agree on smoothness bounds above 3. -/
theorem below_iff {n b : ℕ} (hn : Squarefree n) (hb : 3 < b) :
    Below n b ↔ Below (D n) b :=
  ⟨fun h p hp ↦ h p (Nat.primeFactors_mono (D_dvd n) hn.ne_zero hp),
    below_transfer hn hb⟩

/-- At the target denominator p*e the remaining factor e is coprime to p+1. -/
theorem tail_coprime {p e : ℕ} (hp : p.Prime) (ha : Allowed (p * e)) :
    e.Coprime (p + 1) := by
  have hpm := hp.mem_primeFactors (Nat.dvd_mul_right p e) ha.1.ne_zero
  have hdiv : p + 1 ∣ ∑ i ∈ (p * e).divisors, i := by
    rw [sum_divisors ha.1]
    exact Finset.dvd_prod_of_mem (fun q ↦ q + 1) hpm
  exact Nat.Coprime.of_dvd_left (dvd_mul_left e p) (Nat.Coprime.of_dvd_right hdiv ha.2)

/-- Generate squarefree divisors from the support of the factorization. -/
def sqDivs (k : ℕ) : Finset ℕ :=
  k.primeFactors.powerset.image fun s ↦ ∏ q ∈ s, q

theorem mem_sqDivs {k : ℕ} (hk : k ≠ 0) (r : ℕ) :
    r ∈ sqDivs k ↔ Squarefree r ∧ r ∣ k := by
  rw [sqDivs, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsub := Finset.mem_powerset.mp hs
    have hprime : ∀ q ∈ s, Nat.Prime q := fun _ hq ↦ Nat.prime_of_mem_primeFactors (hsub hq)
    refine ⟨?_, (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans
      (Nat.prod_primeFactors_dvd k)⟩
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun q hq p hp hne ↦ ?_)
      fun q hq ↦ (Nat.prime_iff.mp (hprime q hq)).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime q hq)
      (hprime p hp)).mpr hne)
  · rintro ⟨hs, hd⟩
    exact ⟨r.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd hk),
      Nat.prod_primeFactors_of_squarefree hs⟩

private theorem next_below {p e r : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (he : Below e p) (hr : r ∣ p + 1) : Below (e * r) p := by
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  rcases pq.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hd | hd
  · exact he q (pq.mem_primeFactors hd (left_ne_zero_of_mul
      (Nat.mem_primeFactors.mp hq).2.2))
  · exact smaller hp h3 ((Nat.mem_primeFactorsList (Nat.succ_ne_zero p)).mpr ⟨pq, hd.trans hr⟩)

/-- Exact inverse step for a permissible denominator p*e with largest prime p > 3. -/
theorem peel_iff {p e : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (he : Below e p) (ha : Allowed (p * e)) (n : ℕ) :
    Squarefree n ∧ D n = p * e ↔
      ∃ r ∈ sqDivs (p + 1), ∃ m, n = p * m ∧ Squarefree m ∧ D m = e * r := by
  constructor
  · rintro ⟨hn, hd⟩
    have hdn : p * e ∣ n := hd ▸ D_dvd n
    have hpn := hp.mem_primeFactors ((dvd_mul_right p e).trans hdn) hn.ne_zero
    have hmax : ∀ q ∈ n.primeFactors, q ≤ p := by
      intro q hq
      obtain ⟨s, hs, hbig⟩ := Finset.exists_max_image n.primeFactors id ⟨q, hq⟩
      have hqs : q ≤ s := hbig q hq
      by_cases h : 3 < s
      · have hdiv : s ∣ D n := largest_dvd_den hn hs hbig h
        rw [hd] at hdiv
        have ps := Nat.prime_of_mem_primeFactors hs
        rcases ps.dvd_mul.mp hdiv with hsp | hse
        · exact hqs.trans ((Nat.prime_dvd_prime_iff_eq ps hp).mp hsp).le
        · exact hqs.trans (he s (ps.mem_primeFactors hse
            (right_ne_zero_of_mul ha.1.ne_zero))).le
      · omega
    obtain ⟨m, rfl, hm, hb⟩ := remove_max hn hpn hmax
    rw [denominator_recurrence hm hp h3 hb] at hd
    have heq := Nat.eq_of_mul_eq_mul_left hp.pos hd
    have hgd := Nat.gcd_dvd_left (D m) (p + 1)
    have hgs := Squarefree.squarefree_of_dvd hgd (allowed_D hm).1
    refine ⟨_, (mem_sqDivs (Nat.succ_ne_zero p) _).mpr ⟨hgs, Nat.gcd_dvd_right _ _⟩,
      m, rfl, hm, ?_⟩
    rw [← heq, Nat.div_mul_cancel hgd]
  · rintro ⟨r, hr, m, rfl, hm, hd⟩
    obtain ⟨hs, hdiv⟩ := (mem_sqDivs (Nat.succ_ne_zero p) r).mp hr
    have hb : Below m p := below_transfer hm h3 (by
      rw [hd]; exact next_below hp h3 he hdiv)
    have hc := tail_coprime hp ha
    refine ⟨(split_data hm hp hb).1, ?_⟩
    rw [denominator_recurrence hm hp h3 hb, hd, hc.gcd_mul_left_cancel,
      Nat.gcd_eq_left hdiv, Nat.mul_div_cancel e (Nat.pos_of_ne_zero hs.ne_zero)]

theorem top_split {d : ℕ} (ha : Allowed d) (h3 : 3 < topPrime d) :
    (topPrime d).Prime ∧ topPrime d * (d / topPrime d) = d ∧
      Below (d / topPrime d) (topPrime d) := by
  have hp := top_mem (d := d) (by omega)
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨Nat.prime_of_mem_primeFactors hp, he, ?_⟩
  obtain ⟨m, hdm, _, hb⟩ := remove_max ha.1 hp (fun _ hq ↦ le_top hq)
  have h := Nat.eq_of_mul_eq_mul_left (by omega : 0 < topPrime d) (he.trans hdm)
  rw [h]
  exact hb

theorem next_lt {d r : ℕ} (ha : Allowed d) (h3 : 3 < topPrime d)
    (hr : r ∈ sqDivs (topPrime d + 1)) :
    topPrime (d / topPrime d * r) < topPrime d := by
  obtain ⟨hp, _, hb⟩ := top_split ha h3
  have hd := ((mem_sqDivs (Nat.succ_ne_zero _) r).mp hr).2
  exact (Finset.sup_lt_iff (show (⊥ : ℕ) < topPrime d from hp.pos)).mpr
    (next_below hp h3 hb hd)

/-- Exact preimages of d on squarefree naturals. Zero, like every forbidden target,
has an empty fiber. The child denominator can exceed d, but its primes are smaller. -/
def fiber (d : ℕ) : Finset ℕ :=
  if _ha : admissible d = true then
    if _h3 : 3 < topPrime d then
      (sqDivs (topPrime d + 1)).attach.biUnion fun r ↦
        (fiber (d / topPrime d * r.val)).image (topPrime d * ·)
    else (6 : ℕ).divisors.filter fun n ↦ D n = d
  else ∅
termination_by topPrime d
decreasing_by exact next_lt ((admissible_iff d).mp _ha) _h3 r.property

/-- All and only squarefree preimages, without any externally supplied cutoff. -/
theorem mem_fiber_iff (d n : ℕ) : n ∈ fiber d ↔ Squarefree n ∧ D n = d := by
  induction d using (measure topPrime).wf.induction generalizing n with
  | h d ih =>
    rw [fiber]
    by_cases ha : admissible d = true
    · rw [dif_pos ha]
      have had := (admissible_iff d).mp ha
      by_cases h3 : 3 < topPrime d
      · rw [dif_pos h3, Finset.mem_biUnion]
        obtain ⟨hp, he, hb⟩ := top_split had h3
        have hrec := peel_iff hp h3 hb (by rw [he]; exact had) n
        rw [he] at hrec
        rw [hrec]
        constructor
        · rintro ⟨r, _, hn⟩
          obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hn
          exact ⟨r.val, r.property, m, heq.symm,
            (ih _ (next_lt had h3 r.property) m).mp hm⟩
        · rintro ⟨r, hr, m, hnm, hm⟩
          exact ⟨⟨r, hr⟩, Finset.mem_attach _ _, Finset.mem_image.mpr
            ⟨m, (ih _ (next_lt had h3 hr) m).mpr hm, hnm.symm⟩⟩
      · rw [dif_neg h3, Finset.mem_filter, ← small_iff]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, ?_⟩
        rintro ⟨hn, he⟩
        refine ⟨⟨hn, below_transfer hn (by decide : 3 < 4) ?_⟩, he⟩
        rw [he]
        intro q hq
        have := le_top hq
        omega
    · simp only [dif_neg ha, Finset.notMem_empty, false_iff]
      rintro ⟨hn, rfl⟩
      exact ha ((admissible_iff _).mpr (allowed_D hn))

theorem fiber_nonempty_iff (d : ℕ) : (fiber d).Nonempty ↔ admissible d = true := by
  rw [admissible_iff]
  change (∃ n, n ∈ fiber d) ↔ _
  simp only [mem_fiber_iff]
  exact range_iff d

/-- The earlier specialized prime search and the general enumeration agree. -/
theorem fiber_prime {p : ℕ} (hp : p.Prime) : fiber p = primeFiber p := by
  ext n
  rw [mem_fiber_iff, mem_primeFiber_iff hp]
  rfl

/-- Prime targets are a direct special case of the new interface. -/
theorem fiber_prime_iff {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (n : ℕ) :
    n ∈ fiber p ↔ ∃ m, n = p * m ∧ Squarefree m ∧ D m ∣ p + 1 := by
  rw [mem_fiber_iff, prime_denominator_iff hp h3]

/-- At fixed p and e the divisor r labelling the branch can be read from its output. -/
theorem branch_unique {p e m m' r r' : ℕ} (hp : 0 < p) (he : 0 < e)
    (hm : m ∈ fiber (e * r)) (hm' : m' ∈ fiber (e * r')) (h : p * m = p * m') :
    r = r' := by
  have heq := Nat.eq_of_mul_eq_mul_left hp h
  subst m'
  exact Nat.eq_of_mul_eq_mul_left he
    (((mem_fiber_iff _ _).mp hm).2.symm.trans ((mem_fiber_iff _ _).mp hm').2)

/-- No prime divisor q of d is allowed to cancel against a different prime's p+1. -/
def Separated (d : ℕ) : Prop :=
  ∀ p ∈ d.primeFactors, ∀ q ∈ d.primeFactors, q ≠ p → ¬ q ∣ p + 1

theorem allowed_iff_separated (d : ℕ) : Allowed d ↔ Squarefree d ∧ Separated d := by
  constructor
  · rintro ⟨hd, hc⟩
    rw [sum_divisors hd] at hc
    refine ⟨hd, fun p hp q hq _ hdiv ↦ ?_⟩
    have hcop := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hq) hc
    exact (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mp hcop
      (hdiv.trans (Finset.dvd_prod_of_mem (fun r ↦ r + 1) hp))
  · rintro ⟨hd, hh⟩
    refine ⟨hd, ?_⟩
    rw [sum_divisors hd]
    apply Nat.coprime_of_dvd
    intro q hq hqd hdiv
    obtain ⟨p, hp, hqp⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp hdiv
    by_cases h : q = p
    · subst p
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hqp)
    · exact hh p hp q (hq.mem_primeFactors hqd hd.ne_zero) h hqp

theorem odd_or_two {d : ℕ} (h : Allowed d) : Odd d ∨ d = 2 := by
  by_cases hodd : Odd d
  · exact Or.inl hodd
  right
  have h2 : 2 ∣ d := by rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.odd_iff] at hodd; omega
  have h2d := Nat.prime_two.mem_primeFactors h2 h.1.ne_zero
  have hs : d.primeFactors = {2} := by
    ext p
    rw [Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun he ↦ he ▸ h2d⟩
    by_contra hne
    have hh := (allowed_iff_separated d).mp h |>.2 p hp 2 h2d (Ne.symm hne)
    have hmod := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne)
    exact hh (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
  simpa [hs] using (Nat.prod_primeFactors_of_squarefree h.1).symm

/-- The arithmetic predicate defining OEIS A255602, together with the exceptional 2. -/
theorem range_iff_odd_or_two (d : ℕ) :
    (∃ n : ℕ, Squarefree n ∧ D n = d) ↔
      d = 2 ∨ (Odd d ∧ Squarefree d ∧ Separated d) := by
  rw [range_iff]
  change Allowed d ↔ _
  constructor
  · intro h
    rcases odd_or_two h with ho | he
    · exact Or.inr ⟨ho, (allowed_iff_separated d).mp h⟩
    · exact Or.inl he
  · rintro (he | ⟨_, hs⟩)
    · subst d
      exact (admissible_iff 2).mp (by decide +kernel)
    · exact (allowed_iff_separated d).mpr hs

/-- A set identity for the exact inverse step. -/
theorem fiber_step {d : ℕ} (ha : Allowed d) (h3 : 3 < topPrime d) :
    fiber d = (sqDivs (topPrime d + 1)).biUnion fun r ↦
      (fiber (d / topPrime d * r)).image (topPrime d * ·) := by
  rw [fiber, dif_pos ((admissible_iff d).mpr ha), dif_pos h3]
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.val, r.property, hr⟩
  · rintro ⟨r, hr, hn⟩
    exact ⟨⟨r, hr⟩, hn⟩

/-- Count a fiber by adding child counts. Distinct branches have disjoint images. -/
theorem card_step {d : ℕ} (ha : Allowed d) (h3 : 3 < topPrime d) :
    (fiber d).card = ∑ r ∈ sqDivs (topPrime d + 1), (fiber (d / topPrime d * r)).card := by
  obtain ⟨hp, he, _⟩ := top_split ha h3
  have hpos : 0 < d / topPrime d := Nat.pos_of_ne_zero
    (right_ne_zero_of_mul (he.symm ▸ ha.1.ne_zero : topPrime d * (d / topPrime d) ≠ 0))
  rw [fiber_step ha h3, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro r _ s _ hrs
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hn
    obtain ⟨k, hk, heq'⟩ := Finset.mem_image.mp hn'
    exact hrs (branch_unique hp.pos hpos hm hk (heq.trans heq'.symm))

/-- The same recurrence without materializing the list of preimages. -/
def fiberCount (d : ℕ) : ℕ :=
  if _ha : admissible d = true then
    if _h3 : 3 < topPrime d then
      ∑ r ∈ (sqDivs (topPrime d + 1)).attach, fiberCount (d / topPrime d * r.val)
    else ((6 : ℕ).divisors.filter fun n ↦ D n = d).card
  else 0
termination_by topPrime d
decreasing_by exact next_lt ((admissible_iff d).mp _ha) _h3 r.property

theorem fiberCount_eq (d : ℕ) : fiberCount d = (fiber d).card := by
  induction d using (measure topPrime).wf.induction with
  | h d ih =>
    rw [fiberCount]
    by_cases ha : admissible d = true
    · rw [dif_pos ha]
      have had := (admissible_iff d).mp ha
      by_cases h3 : 3 < topPrime d
      · rw [dif_pos h3, card_step had h3, ← Finset.sum_attach (sqDivs (topPrime d + 1))]
        exact Finset.sum_congr rfl fun r _ ↦ ih _ (next_lt had h3 r.property)
      · rw [dif_neg h3, fiber, dif_pos ha, dif_neg h3]
    · rw [dif_neg ha, fiber, dif_neg ha, Finset.card_empty]

end Abundancy
