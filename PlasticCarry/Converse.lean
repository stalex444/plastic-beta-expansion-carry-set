module

public import Mathlib
public import PlasticCarry.Defs

@[expose] public section

/-!
# The general converse: a conjugate outside the unit circle gives infinitely many carries

Let `β > 1` be a real number and `σ ≠ β` a complex root of the minimal polynomial of `β` over `ℚ`
with `‖σ‖ > 1`. Then the set of carries of the greedy β-transformation is infinite.

Proof (a finite telescoping estimate; README section 2):
1. With the greedy digits `d_i(t) = ⌊β T^i t⌋` and `D_K(t) = Σ_{i<K} d_i(t) X^{K-1-i}`,
   `T^K t = β^K t - D_K(t)(β)`; hence `carry β K x y = P(β)` with
   `P = ⌊x + y⌋ X^K - D_K(x) - D_K(y) + D_K(x ⊕ y) ∈ ℚ[X]`.
2. If `P(β) = P'(β)` then `P(σ) = P'(σ)` (`minpoly.dvd`); so a finite carry set gives a uniform
   bound `M` on the `σ`-images `P(σ)`.
3. On the pairs `(fract (k/β), 1/β)`, `k < n`, the `σ`-images telescope to
   `⌊n/β⌋ σ^K + D_K(fract (n/β))(σ) - n σ^(K-1)`; the digit bound `0 ≤ d_i ≤ ⌊β⌋` and
   `‖σ‖ > 1` then give `n ‖σ/β - 1‖ ≤ const + n M (‖σ‖ - 1) / ‖σ‖^(K-1)`-type estimates which fail
   for `n` and then `K` large, since `σ ≠ β`.
-/

namespace PlasticCarry
namespace Converse

open Polynomial

/-- The greedy β-transformation `T z = Int.fract (β * z)` (the map iterated in `carry`). -/
noncomputable def betaTick (β : ℝ) : ℝ → ℝ := fun z => Int.fract (β * z)

theorem carry_eq_betaTick (β : ℝ) (K : ℕ) (x y : ℝ) :
    carry β K x y = (betaTick β)^[K] x + (betaTick β)^[K] y -
      (betaTick β)^[K] (Int.fract (x + y)) := rfl

/-- The `i`-th greedy digit (from `0`) of `t`: `⌊β T^i t⌋`. -/
noncomputable def digit (β t : ℝ) (i : ℕ) : ℤ := ⌊β * (betaTick β)^[i] t⌋

/-- The digit polynomial `D_K(t) = Σ_{i<K} d_i(t) X^{K-1-i}`, by its recursion. -/
noncomputable def digitPoly (β t : ℝ) : ℕ → ℚ[X]
  | 0 => 0
  | K + 1 => X * digitPoly β t K + ((digit β t K : ℤ) : ℚ[X])

/-- The carry polynomial: `⌊x + y⌋ X^K - D_K(x) - D_K(y) + D_K(x ⊕ y)`. -/
noncomputable def carryPoly (β x y : ℝ) (K : ℕ) : ℚ[X] :=
  ((⌊x + y⌋ : ℤ) : ℚ[X]) * X ^ K - digitPoly β x K - digitPoly β y K +
    digitPoly β (Int.fract (x + y)) K

theorem betaTick_eq (β u : ℝ) : betaTick β u = β * u - ⌊β * u⌋ := by
  rw [Int.self_sub_floor]; rfl

theorem aeval_digitPoly_succ {A : Type*} [CommRing A] [Algebra ℚ A] (β t : ℝ) (a : A) (K : ℕ) :
    aeval a (digitPoly β t (K + 1)) = a * aeval a (digitPoly β t K) + (digit β t K : A) := by
  simp [digitPoly]

theorem aeval_digitPoly_zero {A : Type*} [CommRing A] [Algebra ℚ A] (β t : ℝ) (a : A) :
    aeval a (digitPoly β t 0) = 0 := by
  simp [digitPoly]

/-- Step 1: `T^K t = β^K t - D_K(t)(β)`. -/
theorem iterate_eq (β t : ℝ) (K : ℕ) :
    (betaTick β)^[K] t = β ^ K * t - aeval β (digitPoly β t K) := by
  induction K with
  | zero => simp [digitPoly]
  | succ K ih =>
    rw [Function.iterate_succ_apply', betaTick_eq, aeval_digitPoly_succ]
    have hd : (⌊β * (betaTick β)^[K] t⌋ : ℝ) = (digit β t K : ℝ) := rfl
    rw [hd, ih]
    ring

/-- Step 1: every carry is the value at `β` of a polynomial with rational coefficients. -/
theorem carry_eq_aeval (β : ℝ) (K : ℕ) (x y : ℝ) :
    carry β K x y = aeval β (carryPoly β x y K) := by
  rw [carry_eq_betaTick]
  unfold carryPoly
  rw [iterate_eq, iterate_eq, iterate_eq]
  have h := Int.floor_add_fract (x + y)
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast]
  linear_combination (-β ^ K) * h

/-- Step 2: the `σ`-image is well defined on values at `β`. -/
theorem aeval_transfer {β : ℝ} {σ : ℂ} (hσ : aeval σ (minpoly ℚ β) = 0) {P P' : ℚ[X]}
    (h : aeval β P = aeval β P') : aeval σ P = aeval σ P' := by
  have h0 : aeval β (P - P') = 0 := by rw [map_sub, h, sub_self]
  have h1 := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ β h0) hσ
  rwa [map_sub, sub_eq_zero] at h1

/-- Step 2: a finite carry set bounds the `σ`-images of all carry polynomials. -/
theorem bounded_of_finite {β : ℝ} {σ : ℂ} (hσ : aeval σ (minpoly ℚ β) = 0)
    (hS : (carrySet β).Finite) :
    ∃ M : ℝ, ∀ (K : ℕ) (x y : ℝ), 0 ≤ x → x < 1 → 0 ≤ y → y < 1 →
      ‖aeval σ (carryPoly β x y K)‖ ≤ M := by
  classical
  let g : ℝ → ℂ := fun v => if h : ∃ P : ℚ[X], aeval β P = v then aeval σ h.choose else 0
  have hg : ∀ P : ℚ[X], g (aeval β P) = aeval σ P := by
    intro P
    have h : ∃ P' : ℚ[X], aeval β P' = aeval β P := ⟨P, rfl⟩
    have hgd : g (aeval β P) = aeval σ h.choose := dite_eq_left h
    rw [hgd]
    exact aeval_transfer hσ h.choose_spec
  obtain ⟨M, hM⟩ := (hS.image (fun v => ‖g v‖)).bddAbove
  refine ⟨M, fun K x y hx0 hx1 hy0 hy1 => ?_⟩
  rw [← hg, ← carry_eq_aeval]
  exact hM ⟨_, ⟨K, x, y, hx0, hx1, hy0, hy1, rfl⟩, rfl⟩

theorem iterate_mem {β t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (i : ℕ) :
    0 ≤ (betaTick β)^[i] t ∧ (betaTick β)^[i] t < 1 := by
  cases i with
  | zero => exact ⟨ht0, ht1⟩
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem digit_nonneg {β t : ℝ} (hβ : 1 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) (i : ℕ) :
    0 ≤ digit β t i :=
  Int.floor_nonneg.mpr (mul_nonneg (by linarith) (iterate_mem ht0 ht1 i).1)

theorem digit_le {β t : ℝ} (hβ : 1 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) (i : ℕ) :
    digit β t i ≤ ⌊β⌋ :=
  Int.floor_mono (mul_le_of_le_one_right (by linarith) (iterate_mem ht0 ht1 i).2.le)

/-- The digit bound: `‖D_K(t)(σ)‖ (‖σ‖ - 1) ≤ ⌊β⌋ (‖σ‖^K - 1)`. -/
theorem norm_aeval_digitPoly_le {β t : ℝ} (hβ : 1 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) (σ : ℂ)
    (hσ1 : 1 < ‖σ‖) (K : ℕ) :
    ‖aeval σ (digitPoly β t K)‖ * (‖σ‖ - 1) ≤ (⌊β⌋ : ℝ) * (‖σ‖ ^ K - 1) := by
  induction K with
  | zero => simp [digitPoly]
  | succ K ih =>
    rw [aeval_digitPoly_succ]
    have hd0 := digit_nonneg hβ ht0 ht1 K
    have hd1 := digit_le hβ ht0 ht1 K
    have hdn : ‖((digit β t K : ℤ) : ℂ)‖ ≤ (⌊β⌋ : ℝ) := by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hd0)]
      exact_mod_cast hd1
    have htri : ‖σ * aeval σ (digitPoly β t K) + ((digit β t K : ℤ) : ℂ)‖ ≤
        ‖σ‖ * ‖aeval σ (digitPoly β t K)‖ + (⌊β⌋ : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith
    have hr : 0 < ‖σ‖ - 1 := by linarith
    calc ‖σ * aeval σ (digitPoly β t K) + ((digit β t K : ℤ) : ℂ)‖ * (‖σ‖ - 1)
        ≤ (‖σ‖ * ‖aeval σ (digitPoly β t K)‖ + (⌊β⌋ : ℝ)) * (‖σ‖ - 1) :=
          mul_le_mul_of_nonneg_right htri hr.le
      _ = ‖σ‖ * (‖aeval σ (digitPoly β t K)‖ * (‖σ‖ - 1)) + (⌊β⌋ : ℝ) * (‖σ‖ - 1) := by ring
      _ ≤ ‖σ‖ * ((⌊β⌋ : ℝ) * (‖σ‖ ^ K - 1)) + (⌊β⌋ : ℝ) * (‖σ‖ - 1) := by
          gcongr
      _ = (⌊β⌋ : ℝ) * (‖σ‖ ^ (K + 1) - 1) := by ring

theorem betaTick_zero (β : ℝ) : betaTick β 0 = 0 := by simp [betaTick]

/-- The digits of `0` vanish. -/
theorem digitPoly_zero_point (β : ℝ) (K : ℕ) : digitPoly β 0 K = 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hd : digit β 0 K = 0 := by
      unfold digit; rw [Function.iterate_fixed (betaTick_zero β)]; simp
    simp [digitPoly, ih, hd]

/-- The digits of `1/β` are `1, 0, 0, …`: `D_{K+1}(1/β)(σ) = σ^K`. -/
theorem aeval_digitPoly_inv {β : ℝ} (hβ : 1 < β) (σ : ℂ) (K : ℕ) :
    aeval σ (digitPoly β β⁻¹ (K + 1)) = σ ^ K := by
  have hβ0 : β ≠ 0 := by positivity
  have h1 : betaTick β β⁻¹ = 0 := by simp [betaTick, mul_inv_cancel₀ hβ0]
  have hz : ∀ i : ℕ, (betaTick β)^[i + 1] β⁻¹ = 0 := by
    intro i
    rw [Function.iterate_succ_apply, h1, Function.iterate_fixed (betaTick_zero β)]
  induction K with
  | zero =>
    rw [aeval_digitPoly_succ, aeval_digitPoly_zero]
    have : digit β β⁻¹ 0 = 1 := by simp [digit, mul_inv_cancel₀ hβ0]
    simp [this]
  | succ K ih =>
    rw [aeval_digitPoly_succ, ih]
    have : digit β β⁻¹ (K + 1) = 0 := by simp [digit, hz K]
    simp [this, pow_succ]
    ring

/-- The carry polynomial of the pair `(fract (k/β), 1/β)` at `σ`. -/
theorem aeval_carryPoly_step (β : ℝ) (σ : ℂ) (K k : ℕ) :
    aeval σ (carryPoly β (Int.fract ((k : ℝ) * β⁻¹)) β⁻¹ K) =
      ((⌊((k + 1 : ℕ) : ℝ) * β⁻¹⌋ - ⌊(k : ℝ) * β⁻¹⌋ : ℤ) : ℂ) * σ ^ K
        - aeval σ (digitPoly β (Int.fract ((k : ℝ) * β⁻¹)) K) - aeval σ (digitPoly β β⁻¹ K)
        + aeval σ (digitPoly β (Int.fract (((k + 1 : ℕ) : ℝ) * β⁻¹)) K) := by
  have e : Int.fract ((k : ℝ) * β⁻¹) + β⁻¹ =
      ((k + 1 : ℕ) : ℝ) * β⁻¹ - (⌊(k : ℝ) * β⁻¹⌋ : ℝ) := by
    rw [← Int.self_sub_floor]; push_cast; ring
  unfold carryPoly
  rw [e, Int.floor_sub_intCast, Int.fract_sub_intCast]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast]

/-- The telescoped sum of the `σ`-images over the pairs `(fract (k/β), 1/β)`, `k < n`. -/
theorem telescope (β : ℝ) (σ : ℂ) (K n : ℕ) :
    ∑ k ∈ Finset.range n, aeval σ (carryPoly β (Int.fract ((k : ℝ) * β⁻¹)) β⁻¹ K) =
      ((⌊(n : ℝ) * β⁻¹⌋ : ℤ) : ℂ) * σ ^ K
        + aeval σ (digitPoly β (Int.fract ((n : ℝ) * β⁻¹)) K)
        - (n : ℂ) * aeval σ (digitPoly β β⁻¹ K) := by
  induction n with
  | zero => simp [digitPoly_zero_point]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, aeval_carryPoly_step]
    push_cast
    ring

/-- **The general converse** (compared statement 1), with the root hypothesis written via `aeval`. -/
theorem pisot_converse_aeval (β : ℝ) (hβ : 1 < β) (σ : ℂ)
    (hσ : aeval σ (minpoly ℚ β) = 0) (hne : σ ≠ (β : ℂ)) (hσ1 : 1 < ‖σ‖) :
    (carrySet β).Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := bounded_of_finite hσ hfin
  have hβ0 : 0 < β := by linarith
  have hbeta : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  set r := ‖σ‖ with hr_def
  have hr1 : 0 < r - 1 := by linarith
  set L : ℝ := (⌊β⌋ : ℝ) with hL_def
  have hL : 0 ≤ L := by
    rw [hL_def]; exact_mod_cast Int.floor_nonneg.mpr (by linarith)
  set a := ‖σ * (β : ℂ)⁻¹ - 1‖ with ha_def
  have ha : 0 < a := by
    refine norm_pos_iff.mpr (fun h => hne ?_)
    exact (mul_inv_eq_one₀ hbeta).mp (sub_eq_zero.mp h)
  -- choose `n`
  obtain ⟨n, hn⟩ := exists_nat_ge ((r + (1 + L * r) / (r - 1)) / a)
  have hna : r + (1 + L * r) / (r - 1) ≤ n * a := (div_le_iff₀ ha).mp hn
  have hkey : 1 + L * r ≤ (n * a - r) * (r - 1) :=
    (div_le_iff₀ hr1).mp (by linarith)
  -- choose `K = J + 1`
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((r - 1) * (n * M)) hσ1
  -- the telescoped sum is bounded by `n M`
  have hbinv0 : (0 : ℝ) ≤ β⁻¹ := inv_nonneg.mpr hβ0.le
  have hbinv1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hsum : ‖∑ k ∈ Finset.range n,
      aeval σ (carryPoly β (Int.fract ((k : ℝ) * β⁻¹)) β⁻¹ (J + 1))‖ ≤ n * M := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.range n,
        ‖aeval σ (carryPoly β (Int.fract ((k : ℝ) * β⁻¹)) β⁻¹ (J + 1))‖ ≤ M := fun k _ =>
      hM _ _ _ (Int.fract_nonneg _) (Int.fract_lt_one _) hbinv0 hbinv1
    refine (Finset.sum_le_sum this).trans ?_
    simp
  rw [telescope, aeval_digitPoly_inv hβ] at hsum
  -- notation for the remaining pieces
  set u : ℝ := Int.fract ((n : ℝ) * β⁻¹) with hu_def
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hu1 : u < 1 := Int.fract_lt_one _
  set δ : ℂ := aeval σ (digitPoly β u (J + 1)) with hδ_def
  have hδ : ‖δ‖ * (r - 1) ≤ L * (r ^ (J + 1) - 1) :=
    norm_aeval_digitPoly_le hβ hu0 hu1 σ hσ1 (J + 1)
  set w : ℂ := ((⌊(n : ℝ) * β⁻¹⌋ : ℤ) : ℂ) * σ - n with hw_def
  -- `w = n (σ/β - 1) - σ u`
  have hfl : ((⌊(n : ℝ) * β⁻¹⌋ : ℤ) : ℂ) = (n : ℂ) * (β : ℂ)⁻¹ - (u : ℂ) := by
    have h := Int.floor_add_fract ((n : ℝ) * β⁻¹)
    have h' : ((⌊(n : ℝ) * β⁻¹⌋ : ℤ) : ℝ) = (n : ℝ) * β⁻¹ - u := by rw [hu_def]; linarith
    have h'' := congrArg (fun v : ℝ => (v : ℂ)) h'
    simpa using h''
  have hw : w = (n : ℂ) * (σ * (β : ℂ)⁻¹ - 1) - σ * (u : ℂ) := by
    rw [hw_def, hfl]; ring
  have hwlow : n * a - r ≤ ‖w‖ := by
    rw [hw]
    have h1 : ‖(n : ℂ) * (σ * (β : ℂ)⁻¹ - 1)‖ = n * a := by
      rw [norm_mul, Complex.norm_natCast]
    have h2 : ‖σ * (u : ℂ)‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      nlinarith [norm_nonneg σ]
    have h3 := norm_sub_norm_le ((n : ℂ) * (σ * (β : ℂ)⁻¹ - 1)) (σ * (u : ℂ))
    linarith
  -- the sum equals `σ^J w + δ`
  have hid : ((⌊(n : ℝ) * β⁻¹⌋ : ℤ) : ℂ) * σ ^ (J + 1) + δ - (n : ℂ) * σ ^ J =
      σ ^ J * w + δ := by
    rw [hw_def]; ring
  rw [hid] at hsum
  have hup : r ^ J * ‖w‖ ≤ n * M + ‖δ‖ := by
    have h1 : ‖σ ^ J * w‖ ≤ ‖σ ^ J * w + δ‖ + ‖δ‖ := by
      have := norm_sub_le (σ ^ J * w + δ) δ
      simpa using this
    rw [norm_mul, norm_pow] at h1
    linarith
  -- combine
  have hrJ : 0 < r ^ J := pow_pos (by linarith) J
  have hA : r ^ J * (n * a - r) ≤ n * M + ‖δ‖ :=
    (mul_le_mul_of_nonneg_left hwlow hrJ.le).trans hup
  have hB : r ^ J * (n * a - r) * (r - 1) ≤ (n * M) * (r - 1) + L * r ^ (J + 1) := by
    have := mul_le_mul_of_nonneg_right hA hr1.le
    nlinarith [hδ, hL, pow_pos (show (0:ℝ) < r by linarith) (J + 1)]
  have hC : r ^ J * (1 + L * r) ≤ r ^ J * ((n * a - r) * (r - 1)) :=
    mul_le_mul_of_nonneg_left hkey hrJ.le
  have hD : r ^ J ≤ (r - 1) * (n * M) := by
    rw [pow_succ] at hB
    nlinarith
  linarith

/-- **The general converse** (compared statement 1): if `β > 1` has a complex conjugate `σ ≠ β` (a root of
its minimal polynomial over `ℚ`) with `‖σ‖ > 1`, the set of carries of the greedy β-transformation
is infinite. -/
theorem pisot_converse (β : ℝ) (hβ : 1 < β) (σ : ℂ) (hσ : σ ∈ (minpoly ℚ β).aroots ℂ)
    (hne : σ ≠ (β : ℂ)) (hσ1 : 1 < ‖σ‖) :
    {d : ℝ | ∃ (K : ℕ) (x y : ℝ), x ∈ Set.Ico 0 1 ∧ y ∈ Set.Ico 0 1 ∧ d = carry β K x y}.Infinite := by
  have hσ' : aeval σ (minpoly ℚ β) = 0 := (mem_aroots.mp hσ).2
  have hset : {d : ℝ | ∃ (K : ℕ) (x y : ℝ), x ∈ Set.Ico 0 1 ∧ y ∈ Set.Ico 0 1 ∧
      d = carry β K x y} = carrySet β := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, carrySet]
    constructor
    · rintro ⟨K, x, y, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩, rfl⟩
      exact ⟨K, x, y, hx0, hx1, hy0, hy1, rfl⟩
    · rintro ⟨K, x, y, hx0, hx1, hy0, hy1, rfl⟩
      exact ⟨K, x, y, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩, rfl⟩
  rw [hset]
  exact pisot_converse_aeval β hβ σ hσ' hne hσ1

end Converse
end PlasticCarry
