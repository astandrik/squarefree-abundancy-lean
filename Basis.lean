import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Prime abundancy ratios as coordinates on the positive rationals

The executable map factors the numerator and denominator separately. Each column
expresses one ordinary prime in terms of the ratios `(p + 1) / p`.
-/

namespace Abundancy

abbrev Coords := Nat.Primes →₀ ℤ

def two : Nat.Primes := ⟨2, Nat.prime_two⟩
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

/- Finsupp's generic operations use classical decisions. These implementations
use decidable equality on primes and integers and compute the exact support. -/
def unitVec (p : Nat.Primes) : Coords where
  support := {p}
  toFun q := if p = q then 1 else 0
  mem_support_toFun q := by by_cases h : p = q <;> simp [h, Ne.symm, eq_comm]

def merge (f : ℤ → ℤ → ℤ) (hf : f 0 0 = 0) (u v : Coords) : Coords where
  support := (u.support ∪ v.support).filter fun p ↦ f (u p) (v p) ≠ 0
  toFun p := f (u p) (v p)
  mem_support_toFun p := by
    simp only [Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
    refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
    by_contra! h'
    exact h (by rw [h'.1, h'.2, hf])

def plus := merge (· + ·) (by decide)
def minus := merge (· - ·) (by decide)

theorem unitVec_eq (p : Nat.Primes) : unitVec p = Finsupp.single p 1 := by
  ext q
  simp [unitVec, Finsupp.single_apply]

theorem plus_eq (u v : Coords) : plus u v = u + v := by ext; rfl
theorem minus_eq (u v : Coords) : minus u v = u - v := by ext; rfl

def total (vs : List Coords) : Coords := vs.foldr plus 0

theorem total_eq (vs : List Coords) : total vs = vs.sum := by
  induction vs with
  | nil => rfl
  | cons a t ih => change plus a (total t) = _; rw [plus_eq, ih, List.sum_cons]

/-- Every prime divisor of p + 1 lies below p once p is prime and exceeds three. -/
theorem smaller {p q : ℕ} (hp : p.Prime) (h : 3 < p) (hq : q ∈ (p + 1).primeFactorsList) :
    q < p := by
  obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactorsList'.mp hq
  by_contra! hle
  have he := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero p) dvd (by omega)
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := prime.odd_of_ne_two (by omega)
  omega

/-- Coordinates of a prime. Composite arguments are unused. -/
def column (p : ℕ) : Coords :=
  if hp : p.Prime ∧ 3 < p then
    minus (total ((p+1).primeFactorsList.attach.map fun q ↦ column q.val))
      (unitVec ⟨p, hp.1⟩)
  else if p = 2 then plus (unitVec two) (unitVec three)
  else if p = 3 then plus (plus (unitVec two) (unitVec two)) (unitVec three)
  else 0
termination_by p
decreasing_by exact smaller hp.1 hp.2 q.property

def natural (n : ℕ) : Coords := total (n.primeFactorsList.map column)

/-- Coordinates of a positive rational. Theorems about its evaluation assume positivity. -/
def coords (x : ℚ) : Coords := minus (natural x.num.natAbs) (natural x.den)

theorem natural_eq (n : ℕ) : natural n = (n.primeFactorsList.map column).sum :=
  total_eq _

theorem natural_prime {p : ℕ} (hp : p.Prime) : natural p = column p := by
  simp [natural_eq, Nat.primeFactorsList_prime hp]

theorem natural_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    natural (m * n) = natural m + natural n := by
  simp only [natural_eq, ((Nat.perm_primeFactorsList_mul hm hn).map column).sum_eq,
    List.map_append, List.sum_append]

theorem column_large (p : Nat.Primes) (h : 3 < p.val) :
    column p.val = natural (p.val + 1) - unitVec p := by
  rw [column, dif_pos ⟨p.property, h⟩, List.attach_map_val, minus_eq]
  rfl

theorem column_two : column 2 = unitVec two + unitVec three := by
  rw [column, dif_neg (by decide), if_pos rfl, plus_eq]

theorem column_three : column 3 = unitVec two + unitVec two + unitVec three := by
  rw [column, dif_neg (by decide), if_neg (by decide), if_pos rfl, plus_eq, plus_eq]

def weight (p : Nat.Primes) : ℚ := ((p.val : ℚ) + 1) / p.val

theorem weight_pos (p : Nat.Primes) : 0 < weight p := by
  have := p.property.pos
  unfold weight
  positivity

/-- Evaluate any finitely supported family of integer powers. -/
def value (e : Coords) : ℚ := e.prod fun p k ↦ weight p ^ k

theorem value_pos (e : Coords) : 0 < value e := by
  exact Finset.prod_pos fun p _ ↦ zpow_pos (weight_pos p) _

@[simp] theorem value_zero : value 0 = 1 := by simp [value]

theorem value_add (u v : Coords) : value (u + v) = value u * value v :=
  Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun p ↦ zpow_add₀ (weight_pos p).ne')

theorem value_sub (u v : Coords) : value (u - v) = value u / value v := by
  rw [eq_div_iff (value_pos v).ne', ← value_add, sub_add_cancel]

theorem value_single (p : Nat.Primes) (k : ℤ) :
    value (Finsupp.single p k) = weight p ^ k :=
  Finsupp.prod_single_index (zpow_zero _)

theorem value_unit (p : Nat.Primes) : value (unitVec p) = weight p := by
  rw [unitVec_eq, value_single, zpow_one]

theorem value_sum (l : List Coords) : value l.sum = (l.map value).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.sum_cons, value_add, ih, List.map_cons, List.prod_cons]

private theorem value_natural_aux {n : ℕ} (hn : n ≠ 0)
    (ih : ∀ q ∈ n.primeFactorsList, value (column q) = q) : value (natural n) = n := by
  rw [natural_eq, value_sum, List.map_map]
  have h : n.primeFactorsList.map (value ∘ column) = n.primeFactorsList.map Nat.cast :=
    List.map_congr_left ih
  rw [h, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hn]

theorem value_column {p : ℕ} (hp : p.Prime) : value (column p) = p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : 3 < p
    · have hfac : value (natural (p + 1)) = (↑(p + 1 : ℕ) : ℚ) :=
        value_natural_aux (Nat.succ_ne_zero p) fun q hq ↦
          ih q (smaller hp h hq) (Nat.prime_of_mem_primeFactorsList hq)
      rw [column_large ⟨p, hp⟩ h, value_sub, hfac]
      erw [value_unit, weight, Nat.cast_add, Nat.cast_one]
      have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
      change ((p : ℚ) + 1) / ((p + 1 : ℚ) / p) = p
      field_simp
    · have := hp.two_le
      have hsmall : p = 2 ∨ p = 3 := by omega
      rcases hsmall with rfl | rfl
      · rw [column_two, value_add, value_unit, value_unit]
        norm_num [weight, two, three]
      · rw [column_three, value_add, value_add, value_unit, value_unit]
        norm_num [weight, two, three]

theorem value_natural {n : ℕ} (hn : n ≠ 0) : value (natural n) = n :=
  value_natural_aux hn fun _ hq ↦ value_column (Nat.prime_of_mem_primeFactorsList hq)

theorem ratio_eq {x : ℚ} (h : 0 < x) : (x.num.natAbs : ℚ) / x.den = x := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr h).le, Rat.num_div_den]

theorem numerator_ne {x : ℚ} (h : 0 < x) : x.num.natAbs ≠ 0 := by
  simpa using (Rat.num_pos.mpr h).ne'

/-- Reconstruction for every positive rational. -/
theorem value_coords {x : ℚ} (hx : 0 < x) : value (coords x) = x := by
  rw [coords, minus_eq, value_sub, value_natural (numerator_ne hx),
    value_natural x.den_ne_zero, ratio_eq hx]

/-- Passing to a reduced fraction leaves the difference of the two vectors unchanged. -/
theorem coords_div_nat {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    coords ((a : ℚ) / b) = natural a - natural b := by
  let x : ℚ := (a : ℚ) / b
  have hx : 0 < x := by unfold x; positivity
  have he : x.num.natAbs * b = a * x.den := by
    have hh := (div_eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)
      (Nat.cast_ne_zero.mpr hb)).mp (ratio_eq hx : _ = (a : ℚ) / b)
    exact_mod_cast hh
  have h := congrArg natural he
  rw [natural_mul (numerator_ne hx) hb, natural_mul ha x.den_ne_zero] at h
  change minus (natural x.num.natAbs) (natural x.den) = _
  rw [minus_eq]
  exact sub_eq_sub_iff_add_eq_add.mpr h

theorem coords_mul {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    coords (x * y) = coords x + coords y := by
  have he : x * y = ((↑(x.num.natAbs * y.num.natAbs) : ℚ) / ↑(x.den * y.den)) := by
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, ratio_eq hx, ratio_eq hy]
  rw [he, coords_div_nat (mul_ne_zero (numerator_ne hx) (numerator_ne hy))
      (mul_ne_zero x.den_ne_zero y.den_ne_zero),
    natural_mul (numerator_ne hx) (numerator_ne hy), natural_mul x.den_ne_zero y.den_ne_zero,
    coords, coords, minus_eq, minus_eq]
  abel

theorem coords_weight (p : Nat.Primes) : coords (weight p) = unitVec p := by
  rw [weight, ← Nat.cast_one (R := ℚ), ← Nat.cast_add,
    coords_div_nat (Nat.succ_ne_zero _) p.property.ne_zero, natural_prime p.property]
  by_cases h : 3 < p.val
  · rw [column_large p h]
    abel
  have := p.property.two_le
  have hp : p = two ∨ p = three := by
    have hs : p.val = 2 ∨ p.val = 3 := by omega
    exact hs.imp (fun a ↦ Subtype.ext a) (fun a ↦ Subtype.ext a)
  rcases hp with rfl | rfl
  · change natural 3 - column 2 = unitVec two
    rw [natural_prime Nat.prime_three, column_two, column_three]
    abel
  · change natural (2 * 2) - column 3 = unitVec three
    rw [natural_mul (by decide) (by decide), natural_prime Nat.prime_two, column_two, column_three]
    abel

@[simp] theorem coords_one : coords 1 = 0 := by
  simpa using coords_div_nat (a := 1) (b := 1) one_ne_zero one_ne_zero

theorem coords_pow (p : Nat.Primes) (n : ℤ) :
    coords (weight p ^ n) = Finsupp.single p n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add₀ (weight_pos p).ne', zpow_one,
      coords_mul (zpow_pos (weight_pos p) _) (weight_pos p), ih, coords_weight, unitVec_eq,
      Finsupp.single_add]
  | pred k ih =>
    have h := coords_mul (zpow_pos (weight_pos p) (-(k : ℤ) - 1)) (weight_pos p)
    rw [zpow_sub_one₀ (weight_pos p).ne', inv_mul_cancel_right₀ (weight_pos p).ne',
      ih, coords_weight, unitVec_eq] at h
    rw [zpow_sub_one₀ (weight_pos p).ne', Finsupp.single_sub, eq_sub_iff_add_eq]
    exact h.symm

/-- No two exponent families give the same rational. -/
theorem coords_value (e : Coords) : coords (value e) = e := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add p k e _ _ ih =>
    rw [value_add, coords_mul (value_pos _) (value_pos _), value_single, coords_pow, ih]

/-- The prime ratios form a multiplicative basis of the positive rationals. -/
theorem basis (x : ℚ) (hx : 0 < x) :
    ∃! e : Nat.Primes →₀ ℤ,
      (∏ p ∈ e.support, (((p.val : ℚ) + 1) / p.val) ^ e p) = x := by
  refine ⟨coords x, value_coords hx, ?_⟩
  intro e he
  exact (coords_value e).symm.trans (congrArg coords he)

end Abundancy
