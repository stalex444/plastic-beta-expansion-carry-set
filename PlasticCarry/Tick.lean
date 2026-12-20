module

public import Mathlib

@[expose] public section

/-!
# The cubic tick: triples, digits and the digit rule

Copied from `PlasticClock/Basic.lean` of the registered clock entry
(PALOMAR-2026-12-20-000061, repository plastic-beta-expansion-clock-periods): the coordinates
`a + b ρ + c ρ²` on `ℤ[ρ]`, the independence of `1, ρ, ρ²`, the tick `x ↦ ρ x - ⌊ρ x⌋`, its
digits, and `after_one` (a digit `1` is followed by four digits `0`). Only the declarations
this package uses are kept; their text is unchanged.
-/

namespace PlasticClock

open Polynomial ComplexConjugate

/-! ### Triples, values in any commutative ring -/

abbrev Tri := ℤ × ℤ × ℤ

def mulρ (t : Tri) : Tri := (t.2.2, t.1 + t.2.2, t.2.1)

/-- Division by `ρ` on triples (`ρ⁻¹ = ρ² - 1`). -/
def invρ (t : Tri) : Tri := (t.2.1 - t.1, t.2.2, t.1)

def pw : ℕ → Tri
  | 0 => (1, 0, 0)
  | k + 1 => mulρ (pw k)

/-- The value `u + v θ + w θ²`. -/
def evK {K : Type*} [CommRing K] (θ : K) (t : Tri) : K := t.1 + t.2.1 * θ + t.2.2 * θ ^ 2

section ring
variable {K : Type*} [CommRing K] {θ : K}

lemma evK_mulρ (h : θ ^ 3 = θ + 1) (t : Tri) : evK θ (mulρ t) = θ * evK θ t := by
  obtain ⟨u, v, w⟩ := t
  simp only [evK, mulρ]; push_cast
  linear_combination (-(w : K)) * h

lemma evK_invρ (h : θ ^ 3 = θ + 1) (t : Tri) : θ * evK θ (invρ t) = evK θ t := by
  obtain ⟨u, v, w⟩ := t
  simp only [evK, invρ]; push_cast
  linear_combination (u : K) * h

lemma evK_add (s t : Tri) : evK θ (s + t) = evK θ s + evK θ t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨u, v, w⟩ := t
  simp only [evK, Prod.mk_add_mk]; push_cast; ring

lemma evK_sub (s t : Tri) : evK θ (s - t) = evK θ s - evK θ t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨u, v, w⟩ := t
  simp only [evK, Prod.mk_sub_mk]; push_cast; ring

lemma evK_digit (d : ℤ) : evK θ (d, 0, 0) = d := by simp [evK]

lemma evK_one : evK θ (1, 0, 0) = 1 := by simp [evK]

lemma pow_eq_evK (h : θ ^ 3 = θ + 1) (k : ℕ) : θ ^ k = evK θ (pw k) := by
  induction k with
  | zero => simp [pw, evK]
  | succ k ih => rw [pw, evK_mulρ h, ← ih, pow_succ, mul_comm]

end ring

/-- `ρ^k ≡ 1 (mod m ℤ[ρ])`. -/
def Cong1 (m : ℤ) (k : ℕ) : Prop :=
  m ∣ (pw k).1 - 1 ∧ m ∣ (pw k).2.1 ∧ m ∣ (pw k).2.2

instance (m : ℤ) (k : ℕ) : Decidable (Cong1 m k) := by unfold Cong1; infer_instance

/-! ### Independence of `1, θ, θ²` in any characteristic-zero field -/

noncomputable def cubicZ : ℤ[X] := X ^ 3 - X - 1

lemma cubicZ_monic : cubicZ.Monic := by unfold cubicZ; monicity!

lemma cubicZ_map2 : cubicZ.map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
  unfold cubicZ
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have e : (2 : ZMod 2) = 0 := by decide
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := (C_ofNat 2).symm
      _ = C (0 : ZMod 2) := by rw [e]
      _ = 0 := by simp
  linear_combination (-(X : (ZMod 2)[X]) - 1) * h2

lemma cubic_irred_zmod2 : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    rw [Finset.mem_Icc, hd]
    omega
  · intro x
    rw [IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

lemma cubicQ_irreducible : Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  have hZ : Irreducible cubicZ := by
    apply cubicZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [cubicZ_map2]
    exact cubic_irred_zmod2
  have h := (cubicZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ
  have hmap : cubicZ.map (algebraMap ℤ ℚ) = (X ^ 3 - X - 1 : ℚ[X]) := by
    unfold cubicZ
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rwa [hmap] at h

theorem evK_eq_zero {K : Type*} [Field K] [CharZero K] {θ : K} (h : θ ^ 3 = θ + 1) (t : Tri)
    (h0 : evK θ t = 0) : t = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := t
  have hmonic : (X ^ 3 - X - 1 : ℚ[X]).Monic := by monicity!
  have hroot : aeval θ (X ^ 3 - X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    linear_combination h
  have hmin : minpoly ℚ θ = X ^ 3 - X - 1 :=
    (minpoly.eq_of_irreducible_of_monic cubicQ_irreducible hroot hmonic).symm
  set p : ℚ[X] := C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2 with hp
  have hpe : aeval θ p = 0 := by
    have e : aeval θ p = (a : K) + b * θ + c * θ ^ 2 := by
      simp only [hp, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast, Rat.cast_intCast]
    rw [e]
    simpa [evK] using h0
  have hp0 : p = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero ℚ θ hne hpe
    rw [hmin] at h1
    have h3 : (X ^ 3 - X - 1 : ℚ[X]).degree = 3 := by compute_degree!
    have h2 : p.degree ≤ 2 := by rw [hp]; compute_degree
    rw [h3] at h1
    have := h1.trans h2
    exact absurd this (by decide)
  have ca : p.coeff 0 = a := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cb : p.coeff 1 = b := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cc : p.coeff 2 = c := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hp0, coeff_zero] at ca cb cc
  have ha : a = 0 := by exact_mod_cast ca.symm
  have hb : b = 0 := by exact_mod_cast cb.symm
  have hc : c = 0 := by exact_mod_cast cc.symm
  rw [ha, hb, hc]

/-! ### The cubic tick -/

noncomputable def tick (ρ x : ℝ) : ℝ := ρ * x - ⌊ρ * x⌋

/-- The digit emitted at step `n`. -/
noncomputable def dig (ρ x : ℝ) (n : ℕ) : ℤ := ⌊ρ * (tick ρ)^[n] x⌋

lemma iter_succ (ρ x : ℝ) (n : ℕ) :
    (tick ρ)^[n + 1] x = ρ * (tick ρ)^[n] x - dig ρ x n := by
  rw [Function.iterate_succ_apply', tick, dig]

lemma tick_mem (ρ x : ℝ) : 0 ≤ tick ρ x ∧ tick ρ x < 1 := by
  unfold tick
  exact ⟨by linarith [Int.floor_le (ρ * x)], by linarith [Int.lt_floor_add_one (ρ * x)]⟩

lemma iter_mem (ρ x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ (tick ρ)^[n] x ∧ (tick ρ)^[n] x < 1 := by
  cases n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n => rw [Function.iterate_succ_apply']; exact tick_mem ρ _

lemma rho_window {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    13247 / 10000 < ρ ∧ ρ < 13248 / 10000 := by
  constructor
  · by_contra hc
    have hc' : ρ ≤ 13247 / 10000 := not_lt.mp hc
    set L : ℝ := 13247 / 10000 with hL
    have e : L ^ 3 - L - 1 = (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : L ^ 3 - L - 1 < 0 := by rw [hL]; norm_num
    have hp : 0 ≤ (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · by_contra hc
    have hc' : 13248 / 10000 ≤ ρ := not_lt.mp hc
    set U : ℝ := 13248 / 10000 with hU
    have e : U ^ 3 - U - 1 = (U - ρ) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : 0 < U ^ 3 - U - 1 := by rw [hU]; norm_num
    have hU1 : 1 < U := by rw [hU]; norm_num
    have hp : 0 ≤ (ρ - U) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith [mul_pos (by linarith : (0 : ℝ) < U) (by linarith : (0 : ℝ) < ρ)])
    linarith

section orbit
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
include h h1 hx0 hx1

lemma dig_mem (n : ℕ) : dig ρ x n = 0 ∨ dig ρ x n = 1 := by
  obtain ⟨a, b⟩ := iter_mem ρ x hx0 hx1 n
  have hw := rho_window h h1
  have lo : 0 ≤ ρ * (tick ρ)^[n] x := mul_nonneg (by linarith) a
  have hi : ρ * (tick ρ)^[n] x < 2 := by
    have := mul_lt_mul_of_pos_left b (show (0 : ℝ) < ρ by linarith)
    linarith
  have f0 : 0 ≤ dig ρ x n := Int.floor_nonneg.mpr lo
  have f1 : dig ρ x n < 2 := by
    unfold dig; rw [Int.floor_lt]; push_cast; exact hi
  omega

/-- After a digit 1, the next four digits are 0. -/
lemma after_one (n : ℕ) (hd : dig ρ x n = 1) (s : ℕ) (hs : s ≤ 3) :
    dig ρ x (n + 1 + s) = 0 ∧ (tick ρ)^[n + 1 + s] x < ρ ^ s * (ρ - 1) := by
  have hy1 : (tick ρ)^[n + 1] x < ρ - 1 := by
    rw [iter_succ, hd]; push_cast
    have := mul_lt_mul_of_pos_left (iter_mem ρ x hx0 hx1 n).2 (show (0 : ℝ) < ρ by linarith)
    linarith
  have h4 : ρ ^ 4 * (ρ - 1) = 1 := by linear_combination (ρ ^ 2 - ρ + 1) * h
  have hw := rho_window h h1
  induction s with
  | zero =>
    refine ⟨?_, by simpa using hy1⟩
    have lo : 0 ≤ ρ * (tick ρ)^[n + 1 + 0] x := by
      have := (iter_mem ρ x hx0 hx1 (n + 1 + 0)).1; positivity
    have hi : ρ * (tick ρ)^[n + 1 + 0] x < 1 := by
      simp only [add_zero]
      have := mul_lt_mul_of_pos_left hy1 (show (0 : ℝ) < ρ by linarith)
      nlinarith
    unfold dig; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  | succ s ih =>
    obtain ⟨hd', hy⟩ := ih (by omega)
    have hy' : (tick ρ)^[n + 1 + (s + 1)] x < ρ ^ (s + 1) * (ρ - 1) := by
      rw [show n + 1 + (s + 1) = (n + 1 + s) + 1 by omega, iter_succ, hd']
      have := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < ρ by linarith)
      simp only [Int.cast_zero, sub_zero]
      calc ρ * (tick ρ)^[n + 1 + s] x < ρ * (ρ ^ s * (ρ - 1)) := this
        _ = ρ ^ (s + 1) * (ρ - 1) := by ring
    refine ⟨?_, hy'⟩
    have lo : 0 ≤ ρ * (tick ρ)^[n + 1 + (s + 1)] x := by
      have := (iter_mem ρ x hx0 hx1 (n + 1 + (s + 1))).1; positivity
    have hpow : ρ ^ (s + 1 + 1) * (ρ - 1) ≤ 1 := by
      have hρ1 : 0 ≤ ρ - 1 := by linarith
      calc ρ ^ (s + 1 + 1) * (ρ - 1) ≤ ρ ^ 4 * (ρ - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1.le (by omega)) hρ1
        _ = 1 := h4
    have hi : ρ * (tick ρ)^[n + 1 + (s + 1)] x < 1 := by
      calc ρ * (tick ρ)^[n + 1 + (s + 1)] x < ρ * (ρ ^ (s + 1) * (ρ - 1)) := by
            exact mul_lt_mul_of_pos_left hy' (by linarith)
        _ = ρ ^ (s + 1 + 1) * (ρ - 1) := by ring
        _ ≤ 1 := hpow
    unfold dig; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

end orbit

/-- Non-vacuity: the hypotheses `ρ³ = ρ + 1`, `1 < ρ` are met by a real number. -/
theorem exists_rho : ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ 1 < ρ := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x - 1) 1) ((fun x : ℝ => x ^ 3 - x - 1) 2) by
      norm_num)
  refine ⟨r, by simp only at hr; linarith, lt_of_le_of_ne hr1 ?_⟩
  rintro rfl
  norm_num at hr

end PlasticClock
