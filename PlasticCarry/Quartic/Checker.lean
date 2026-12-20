module
public import PlasticCarry.Quartic.Basic
@[expose] public section
namespace QuarticEscape

/-!
# The certificate checker (Stage B)

An exact integer interval checker at scale `U = 2⁶⁴`. The state is
`x_j ∈ [lo/U, hi/U]` and `y_j ∈` the closed disk of centre `(cr + ci i)/U`, radius `r/U`.
`run` follows both possible digits and returns `true` only if every branch escapes the disk
`‖y‖ ≤ 243/100`. `run_sound` proves that `true` forces an escape of the complex-place orbit.
-/

/-- The scale `2⁶⁴`. -/
def U : ℤ := 18446744073709551616
/-- `QL / U < Q`. -/
def QL : ℤ := 22518753708217285081
/-- `Q < QU / U`. -/
def QU : ℤ := 22518753708217285082
/-- `|Re σ - SR / U| ≤ 1 / U`. -/
def SR : ℤ := -4577117978537150140
/-- `|Im σ - SI / U| ≤ 1 / U`. -/
def SI : ℤ := 19073602455630421454

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

/-- Escape test: `100 |c| > 243 U + 100 r`, squared. -/
def esc (cr ci r : ℤ) : Bool := decide ((243 * U + 100 * r) * (243 * U + 100 * r) <
  10000 * (cr * cr + ci * ci))

def lo0 (lo : ℤ) : ℤ := max 0 (QL * lo / U)
def hi0 (hi : ℤ) : ℤ := min U (cdiv (QU * min hi (cdiv (U * U) QL)) U)
def lo1 (lo : ℤ) : ℤ := max 0 (QL * max lo (U * U / QU) / U - U)
def hi1 (hi : ℤ) : ℤ := min U (cdiv (QU * hi) U - U)
def ncr (cr ci : ℤ) : ℤ := (SR * cr - SI * ci) / U
def nci (cr ci : ℤ) : ℤ := (SR * ci + SI * cr) / U
def nrad (cr ci r : ℤ) : ℤ :=
  cdiv (10634 * r) 10000 + 2 * ((cr.natAbs : ℤ) + (ci.natAbs : ℤ)) / U + 4

/-- The checker. -/
def run (lo hi cr ci r : ℤ) : ℕ → Bool
  | 0 => esc cr ci r
  | f + 1 => esc cr ci r ||
      ((!(decide (QL * lo < U * U)) ||
          run (lo0 lo) (hi0 hi) (ncr cr ci) (nci cr ci) (nrad cr ci r) f) &&
        (!(decide (U * U ≤ QU * hi)) ||
          run (lo1 lo) (hi1 hi) (ncr cr ci - U) (nci cr ci) (nrad cr ci r) f))


/-! ### Constants -/

/-- The centre `(cr + ci i)/U`. -/
noncomputable def cen (cr ci : ℤ) : ℂ := ⟨(cr : ℝ) / U, (ci : ℝ) / U⟩

lemma U_pos : (0 : ℝ) < U := by norm_num [U]
lemma U_pos' : (0 : ℤ) < U := by norm_num [U]
lemma QL_pos : (0 : ℝ) < QL := by norm_num [QL]
lemma QU_pos : (0 : ℝ) < QU := by norm_num [QU]
lemma QL_pos' : (0 : ℤ) < QL := by norm_num [QL]
lemma QU_pos' : (0 : ℤ) < QU := by norm_num [QU]

section consts
variable {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q)
include hQ h1

lemma QL_lt : (QL : ℝ) < Q * U := by
  have := root_gt hQ h1 (L := 22518753708217285081 / 18446744073709551616) (by norm_num)
    (by norm_num)
  rw [div_lt_iff₀ (by norm_num)] at this
  simp only [QL, U]; push_cast; linarith

lemma lt_QU : Q * U < QU := by
  have := root_lt hQ h1 (U := 22518753708217285082 / 18446744073709551616) (by norm_num)
    (by norm_num)
  rw [lt_div_iff₀ (by norm_num)] at this
  simp only [QU, U]; push_cast; linarith

omit hQ h1 in
/-- A negative `L` with `f(L) > 0` lies below `τ`. -/
lemma lt_tau {L : ℝ} (hL : L < 0) (hf : 0 < L ^ 4 - L - 1) : L < tau := by
  obtain ⟨ht, a, b⟩ := tau_spec
  by_contra hc
  push Not at hc
  have e : L ^ 4 - L - 1 = (L - tau) * (L ^ 3 + L ^ 2 * tau + L * tau ^ 2 + tau ^ 3 - 1) := by
    linear_combination ht
  have t0 : tau < 0 := by linarith
  have c1 : L ^ 3 ≤ 0 := by nlinarith [sq_nonneg L]
  have c2 : L ^ 2 * tau ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) t0.le
  have c3 : L * tau ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL.le (sq_nonneg tau)
  have c4 : tau ^ 3 ≤ 0 := by nlinarith [sq_nonneg tau]
  have : (L - tau) * (L ^ 3 + L ^ 2 * tau + L * tau ^ 2 + tau ^ 3 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

omit hQ h1 in
/-- A negative `L` with `f(L) < 0` lies above `τ`. -/
lemma tau_lt {L : ℝ} (hL : L < 0) (hf : L ^ 4 - L - 1 < 0) : tau < L := by
  obtain ⟨ht, a, b⟩ := tau_spec
  by_contra hc
  push Not at hc
  have e : L ^ 4 - L - 1 = (L - tau) * (L ^ 3 + L ^ 2 * tau + L * tau ^ 2 + tau ^ 3 - 1) := by
    linear_combination ht
  have t0 : tau < 0 := by linarith
  have c1 : L ^ 3 ≤ 0 := by nlinarith [sq_nonneg L]
  have c2 : L ^ 2 * tau ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) t0.le
  have c3 : L * tau ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL.le (sq_nonneg tau)
  have c4 : tau ^ 3 ≤ 0 := by nlinarith [sq_nonneg tau]
  have : 0 ≤ (L - tau) * (L ^ 3 + L ^ 2 * tau + L * tau ^ 2 + tau ^ 3 - 1) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith

omit hQ h1 in
lemma tau_tight : -72449195900051561158837228218703657 / 10 ^ 35 < tau ∧
    tau < -72449195900051561158837228218703656 / 10 ^ 35 :=
  ⟨lt_tau (by norm_num) (by norm_num), tau_lt (by norm_num) (by norm_num)⟩

lemma sig_re_bound : |(sig Q).re * U - SR| ≤ 1 := by
  obtain ⟨a, b⟩ := tau_tight
  have c := QL_lt hQ h1
  have d := lt_QU hQ h1
  have e : (sig Q).re * U = -(Q * U + tau * U) / 2 := by simp only [sig, e1]; ring
  rw [e, abs_le]
  simp only [QL, QU, SR, U] at c d ⊢
  push_cast at c d ⊢
  constructor <;> nlinarith

lemma sig_im_bound : |(sig Q).im * U - SI| ≤ 1 := by
  obtain ⟨a, b⟩ := tau_tight
  have hQl1 : (22518753708217285081 / 18446744073709551616 : ℝ) < Q :=
    root_gt hQ h1 (by norm_num) (by norm_num)
  have hQh1 : Q < (22518753708217285082 / 18446744073709551616 : ℝ) :=
    root_lt hQ h1 (by norm_num) (by norm_num)
  have hD : 3 * e1 Q ^ 2 - 4 * e2 Q = 3 * Q ^ 2 + 2 * Q * tau + 3 * tau ^ 2 := by
    simp only [e1, e2]; ring
  have p1 : 0 ≤ (Q - 22518753708217285081 / 18446744073709551616) *
      (3 * (Q + 22518753708217285081 / 18446744073709551616) + 2 * tau) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (-72449195900051561158837228218703656 / 10 ^ 35 - tau) *
      (-(2 * (22518753708217285081 / 18446744073709551616) +
        3 * (tau + -72449195900051561158837228218703656 / 10 ^ 35))) :=
    mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (22518753708217285082 / 18446744073709551616 - Q) *
      (3 * (22518753708217285082 / 18446744073709551616 + Q) +
        2 * (-72449195900051561158837228218703657 / 10 ^ 35)) :=
    mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ (tau - -72449195900051561158837228218703657 / 10 ^ 35) *
      (-(2 * Q + 3 * (-72449195900051561158837228218703657 / 10 ^ 35 + tau))) :=
    mul_nonneg (by linarith) (by linarith)
  have hSI : (0 : ℝ) ≤ 2 * 19073602455630421453 / 18446744073709551616 := by norm_num
  have hSI' : (0 : ℝ) ≤ 2 * 19073602455630421455 / 18446744073709551616 := by norm_num
  have s1 : 2 * 19073602455630421453 / 18446744073709551616 ≤
      Real.sqrt (3 * e1 Q ^ 2 - 4 * e2 Q) := by
    rw [Real.le_sqrt hSI (disc_pos h1), hD]
    nlinarith
  have s2 : Real.sqrt (3 * e1 Q ^ 2 - 4 * e2 Q) ≤
      2 * 19073602455630421455 / 18446744073709551616 := by
    rw [Real.sqrt_le_left hSI', hD]
    nlinarith
  have e : (sig Q).im = Real.sqrt (3 * e1 Q ^ 2 - 4 * e2 Q) / 2 := rfl
  rw [e, abs_le]
  simp only [SI, U]; push_cast
  constructor <;> linarith

end consts

/-! ### Floor and ceiling -/

lemma fl_mul_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma lt_fl_mul (a b : ℤ) (hb : 0 < b) : (a : ℝ) < ((a / b : ℤ) + 1) * b := by
  exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

lemma le_cdiv_mul (a b : ℤ) (hb : 0 < b) : (a : ℝ) ≤ (cdiv a b : ℝ) * b := by
  have h := Int.ediv_mul_le (-a) hb.ne'
  have : a ≤ cdiv a b * b := by unfold cdiv; linarith
  exact_mod_cast this

lemma cast_natAbs (a : ℤ) : (((a.natAbs : ℤ)) : ℝ) = |(a : ℝ)| := by
  rw [Int.natCast_natAbs, Int.cast_abs]

/-! ### The three step lemmas -/

section steps
variable {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q)
include hQ h1

/-- Digit `0`. -/
lemma step0 {X : ℝ} {lo hi : ℤ} (hX0 : 0 ≤ X) (hd : Q * X < 1) (hlo : (lo : ℝ) ≤ X * U)
    (hhi : X * U ≤ hi) :
    QL * lo < U * U ∧ (lo0 lo : ℝ) ≤ (Q * X) * U ∧ (Q * X) * U ≤ hi0 hi := by
  have hU := U_pos
  have hQL := QL_lt hQ h1
  have hQU := lt_QU hQ h1
  have hQL0 := QL_pos
  have hXU : 0 ≤ X * U := mul_nonneg hX0 hU.le
  have k1 : (QL : ℝ) * lo ≤ QL * (X * U) := mul_le_mul_of_nonneg_left hlo hQL0.le
  have k2 : (QL : ℝ) * (X * U) ≤ (Q * U) * (X * U) := mul_le_mul_of_nonneg_right hQL.le hXU
  have k3 : (Q * X) * (U * U) < 1 * (U * U) := mul_lt_mul_of_pos_right hd (mul_pos hU hU)
  have k4 : (Q * U) * (X * U) ≤ QU * (X * U) := mul_le_mul_of_nonneg_right hQU.le hXU
  refine ⟨?_, ?_, ?_⟩
  · have : (QL : ℝ) * lo < U * U := by nlinarith
    exact_mod_cast this
  · simp only [lo0]; push_cast
    refine max_le (mul_nonneg (mul_nonneg (by linarith) hX0) hU.le) ?_
    have f := fl_mul_le (QL * lo) U U_pos'
    push_cast at f
    refine le_of_mul_le_mul_right ?_ hU
    nlinarith
  · simp only [hi0]; push_cast
    have c := le_cdiv_mul (U * U) QL QL_pos'
    push_cast at c
    have hXc : X * U ≤ (cdiv (U * U) QL : ℝ) := by
      refine le_of_lt (lt_of_mul_lt_mul_right ?_ hQL0.le)
      nlinarith
    have hh : X * U ≤ min (hi : ℝ) (cdiv (U * U) QL : ℝ) := le_min hhi hXc
    refine le_min (by nlinarith) ?_
    have c2 := le_cdiv_mul (QU * min hi (cdiv (U * U) QL)) U U_pos'
    push_cast at c2
    refine le_of_mul_le_mul_right ?_ hU
    have k5 : (QU : ℝ) * (X * U) ≤ QU * min (hi : ℝ) (cdiv (U * U) QL : ℝ) :=
      mul_le_mul_of_nonneg_left hh QU_pos.le
    nlinarith

/-- Digit `1`. -/
lemma step1 {X : ℝ} {lo hi : ℤ} (hX0 : 0 ≤ X) (hX1 : X < 1) (hd : 1 ≤ Q * X)
    (hlo : (lo : ℝ) ≤ X * U) (hhi : X * U ≤ hi) :
    U * U ≤ QU * hi ∧ (lo1 lo : ℝ) ≤ (Q * X - 1) * U ∧ (Q * X - 1) * U ≤ hi1 hi := by
  have hU := U_pos
  have hQL := QL_lt hQ h1
  have hQU := lt_QU hQ h1
  have hQL0 := QL_pos
  have hQU0 := QU_pos
  have hQ2 := (Q_bounds hQ h1).2
  have hXU : 0 ≤ X * U := mul_nonneg hX0 hU.le
  have hX0' : 0 < X := by
    rcases hX0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hd; simp at hd; linarith
  have hXU' : 0 < X * U := mul_pos hX0' hU
  have k3 : 1 * (U * U) ≤ (Q * X) * (U * U) := mul_le_mul_of_nonneg_right hd (by positivity)
  have k4 : (Q * U) * (X * U) < QU * (X * U) := mul_lt_mul_of_pos_right hQU hXU'
  have k2 : (QL : ℝ) * (X * U) ≤ (Q * U) * (X * U) := mul_le_mul_of_nonneg_right hQL.le hXU
  have k6 : (QU : ℝ) * (X * U) ≤ QU * hi := mul_le_mul_of_nonneg_left hhi hQU0.le
  have hQX2 : Q * X < 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : (U : ℝ) * U ≤ QU * hi := by nlinarith
    exact_mod_cast this
  · simp only [lo1]; push_cast
    refine max_le (mul_nonneg (by linarith) hU.le) ?_
    have f0 := fl_mul_le (U * U) QU QU_pos'
    push_cast at f0
    have hl : max (lo : ℝ) ((U * U / QU : ℤ) : ℝ) ≤ X * U := by
      refine max_le hlo (le_of_lt (lt_of_mul_lt_mul_right ?_ hQU0.le))
      nlinarith
    have f := fl_mul_le (QL * max lo (U * U / QU)) U U_pos'
    push_cast at f
    have k1 : (QL : ℝ) * max (lo : ℝ) ((U * U / QU : ℤ) : ℝ) ≤ QL * (X * U) :=
      mul_le_mul_of_nonneg_left hl hQL0.le
    have : ((QL * max lo (U * U / QU) / U : ℤ) : ℝ) ≤ Q * X * U := by
      refine le_of_mul_le_mul_right ?_ hU
      nlinarith
    linarith
  · simp only [hi1]; push_cast
    refine le_min (by nlinarith) ?_
    have c2 := le_cdiv_mul (QU * hi) U U_pos'
    push_cast at c2
    have : Q * X * U ≤ (cdiv (QU * hi) U : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hU
      nlinarith
    linarith

end steps

lemma nrad_nonneg {cr ci r : ℤ} (hr : 0 ≤ r) : 0 ≤ nrad cr ci r := by
  have a : 0 ≤ cdiv (10634 * r) 10000 := by
    have := Int.ediv_mul_le (-(10634 * r)) (show (10000 : ℤ) ≠ 0 by norm_num)
    unfold cdiv; omega
  have b : 0 ≤ 2 * ((cr.natAbs : ℤ) + (ci.natAbs : ℤ)) / U :=
    Int.ediv_nonneg (by positivity) U_pos'.le
  unfold nrad; omega

/-- The conjugate step. -/
lemma conj_step (σ y : ℂ) (d cr ci r : ℤ) (hσ : ‖σ‖ < 10634 / 10000)
    (hre : |σ.re * U - SR| ≤ 1) (him : |σ.im * U - SI| ≤ 1) (hr : 0 ≤ r)
    (hy : ‖y - cen cr ci‖ * U ≤ r) :
    ‖(σ * y - d) - cen (ncr cr ci - d * U) (nci cr ci)‖ * U ≤ nrad cr ci r := by
  have hU := U_pos
  set E : ℂ := σ * cen cr ci - d - cen (ncr cr ci - d * U) (nci cr ci) with hE
  have split : (σ * y - d) - cen (ncr cr ci - d * U) (nci cr ci) = σ * (y - cen cr ci) + E := by
    rw [hE]; ring
  set a := σ.re * U - SR with ha
  set b := σ.im * U - SI with hb
  have hEre : E.re * U * U = ((SR * cr - SI * ci : ℤ) - (ncr cr ci : ℝ) * U) + (a * cr - b * ci) := by
    simp only [hE, cen, Complex.sub_re, Complex.mul_re, Complex.intCast_re, ha, hb]
    push_cast
    field_simp
    ring
  have hEim : E.im * U * U = ((SR * ci + SI * cr : ℤ) - (nci cr ci : ℝ) * U) + (a * ci + b * cr) := by
    simp only [hE, cen, Complex.sub_im, Complex.mul_im, Complex.intCast_im, ha, hb]
    push_cast
    field_simp
    ring
  have f1 := fl_mul_le (SR * cr - SI * ci) U U_pos'
  have f2 := lt_fl_mul (SR * cr - SI * ci) U U_pos'
  have f3 := fl_mul_le (SR * ci + SI * cr) U U_pos'
  have f4 := lt_fl_mul (SR * ci + SI * cr) U U_pos'
  rw [show (SR * cr - SI * ci) / U = ncr cr ci from rfl] at f1 f2
  rw [show (SR * ci + SI * cr) / U = nci cr ci from rfl] at f3 f4
  set S := |(cr : ℝ)| + |(ci : ℝ)| with hS
  have t1 : |a * cr - b * ci| ≤ S := by
    have := abs_sub (a * cr) (b * ci)
    rw [abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right hre (abs_nonneg (cr : ℝ))
    have := mul_le_mul_of_nonneg_right him (abs_nonneg (ci : ℝ))
    linarith
  have t2 : |a * ci + b * cr| ≤ S := by
    have := abs_add_le (a * ci) (b * cr)
    rw [abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right hre (abs_nonneg (ci : ℝ))
    have := mul_le_mul_of_nonneg_right him (abs_nonneg (cr : ℝ))
    linarith
  have r1 : |E.re| * U * U ≤ U + S := by
    have e : |E.re| * U * U = |E.re * U * U| := by
      rw [abs_mul, abs_mul, abs_of_pos hU]
    rw [e, hEre, abs_le]
    obtain ⟨u1, u2⟩ := abs_le.mp t1
    constructor <;> linarith
  have r2 : |E.im| * U * U ≤ U + S := by
    have e : |E.im| * U * U = |E.im * U * U| := by
      rw [abs_mul, abs_mul, abs_of_pos hU]
    rw [e, hEim, abs_le]
    obtain ⟨u1, u2⟩ := abs_le.mp t2
    constructor <;> linarith
  have hEn : ‖E‖ * U * U ≤ 2 * U + 2 * S := by
    have := Complex.norm_le_abs_re_add_abs_im E
    have := mul_le_mul_of_nonneg_right this (mul_pos hU hU).le
    linarith
  set fl := 2 * ((cr.natAbs : ℤ) + (ci.natAbs : ℤ)) / U with hfl
  have f5 := lt_fl_mul (2 * ((cr.natAbs : ℤ) + (ci.natAbs : ℤ))) U U_pos'
  rw [← hfl] at f5
  have hcast : ((2 * ((cr.natAbs : ℤ) + (ci.natAbs : ℤ)) : ℤ) : ℝ) = 2 * S := by
    rw [hS, Int.cast_mul, Int.cast_add, cast_natAbs, cast_natAbs]; norm_num
  rw [hcast] at f5
  have hEn' : ‖E‖ * U < (fl : ℝ) + 3 := by
    refine lt_of_mul_lt_mul_right ?_ hU.le
    linarith
  have c1 := le_cdiv_mul (10634 * r) 10000 (by norm_num)
  push_cast at c1
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hσy : ‖σ * (y - cen cr ci)‖ * U ≤ (cdiv (10634 * r) 10000 : ℝ) := by
    rw [norm_mul]
    have k1 := mul_le_mul_of_nonneg_left hy (norm_nonneg σ)
    have k2 := mul_le_mul_of_nonneg_right hσ.le hr'
    linarith
  rw [split]
  have tri := norm_add_le (σ * (y - cen cr ci)) E
  have tri' := mul_le_mul_of_nonneg_right tri hU.le
  have hn : ((nrad cr ci r : ℤ) : ℝ) = (cdiv (10634 * r) 10000 : ℝ) + (fl : ℝ) + 4 := by
    simp only [nrad, hfl, Int.cast_add, Int.cast_ofNat]
  rw [hn]
  linarith

/-- The escape test is sound. -/
lemma esc_sound (y : ℂ) {cr ci r : ℤ} (hr : 0 ≤ r) (hy : ‖y - cen cr ci‖ * U ≤ r)
    (h : esc cr ci r = true) : 243 / 100 < ‖y‖ := by
  have hU := U_pos
  simp only [esc, decide_eq_true_eq] at h
  have h' : ((243 * U + 100 * r : ℤ) : ℝ) * (243 * U + 100 * r : ℤ) <
      10000 * ((cr : ℝ) * cr + (ci : ℝ) * ci) := by exact_mod_cast h
  push_cast at h'
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : ‖cen cr ci‖ ^ 2 * (U * U) = (cr : ℝ) * cr + (ci : ℝ) * ci := by
    rw [Complex.sq_norm, Complex.normSq_mk, cen]
    field_simp
  by_contra hn
  push Not at hn
  have t := norm_sub_norm_le (cen cr ci) y
  rw [norm_sub_rev] at t
  have h2 : 100 * ‖cen cr ci‖ * U ≤ 243 * U + 100 * r := by nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

/-- **Soundness of the checker.** -/
theorem run_sound {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (x0 : ℝ) (hx0 : 0 ≤ x0)
    (hx1 : x0 < 1) : ∀ (fuel : ℕ) (lo hi cr ci r : ℤ) (j : ℕ), 0 ≤ r →
      (lo : ℝ) ≤ (tick Q)^[j] x0 * U → (tick Q)^[j] x0 * U ≤ hi →
      ‖ys Q x0 j - cen cr ci‖ * U ≤ r → run lo hi cr ci r fuel = true →
      ∃ k, 243 / 100 < ‖ys Q x0 k‖ := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi cr ci r j hr _ _ hy h
    exact ⟨j, esc_sound _ hr hy h⟩
  | succ f ih =>
    intro lo hi cr ci r j hr hlo hhi hy h
    simp only [run, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rcases h with h | ⟨h0, h1'⟩
    · exact ⟨j, esc_sound _ hr hy h⟩
    have hσ := (norm_sig_bounds hQ h1).2
    have hre := sig_re_bound hQ h1
    have him := sig_im_bound hQ h1
    obtain ⟨hX0, hX1⟩ := iter_mem Q x0 hx0 hx1 j
    have hnr := nrad_nonneg (cr := cr) (ci := ci) hr
    rcases dig_mem hQ h1 hx0 hx1 j with hd | hd
    · have hfl : Q * (tick Q)^[j] x0 < 1 := by
        have := hd; unfold dig at this; rw [Int.floor_eq_iff] at this; push_cast at this
        exact this.2.trans_eq (by ring)
      obtain ⟨a, b, c⟩ := step0 hQ h1 hX0 hfl hlo hhi
      have hr0 := h0.resolve_left (not_not.mpr a)
      refine ih _ _ _ _ _ (j + 1) hnr ?_ ?_ ?_ hr0
      · rw [iter_succ, hd]; simpa using b
      · rw [iter_succ, hd]; simpa using c
      · have := conj_step (sig Q) (ys Q x0 j) 0 cr ci r hσ hre him hr hy
        simp only [Int.cast_zero, zero_mul, sub_zero] at this
        rw [ys, hd]; simpa using this
    · have hfl : 1 ≤ Q * (tick Q)^[j] x0 := by
        have := hd; unfold dig at this; rw [Int.floor_eq_iff] at this; push_cast at this
        exact this.1
      obtain ⟨a, b, c⟩ := step1 hQ h1 hX0 hX1 hfl hlo hhi
      have hr1 := h1'.resolve_left (not_not.mpr a)
      refine ih _ _ _ _ _ (j + 1) hnr ?_ ?_ ?_ hr1
      · rw [iter_succ, hd]; simpa using b
      · rw [iter_succ, hd]; simpa using c
      · have := conj_step (sig Q) (ys Q x0 j) 1 cr ci r hσ hre him hr hy
        simp only [Int.cast_one, one_mul] at this
        rw [ys, hd]; simpa using this

end QuarticEscape
