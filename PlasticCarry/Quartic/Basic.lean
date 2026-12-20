module
public import Mathlib
@[expose] public section
namespace QuarticEscape

/-!
# The quartic tick: a conjugate escape rules out eventual periodicity (Stage A)

`Q` is the real root `> 1` of `x⁴ = x + 1` and `T x = Q x - ⌊Q x⌋` is the quartic tick.
Along the orbit `x_k = T^k x` with digits `d_k = ⌊Q x_k⌋` we run the complex-place orbit
`y_0 = x`, `y_{k+1} = σ y_k - d_k`, where `σ` is an explicit complex root of `x⁴ = x + 1`
with `|σ| ≈ 1.06334 > 1`.

* `coords`: for a rational start, `x_k = v_k(Q)` and `y_k = v_k(σ)` with the same rational
  coordinates `v_k`.
* `ys_periodic`, `ys_bounded`: an eventually periodic real orbit makes `y` eventually periodic,
  hence bounded.
* `digit_rule`: `d_k ∈ {0,1}` and a digit `1` is followed by seven `0`s.
* `tail_bound`: an eventually periodic rational orbit has `‖y_k‖ ≤ 243/100` for every `k`.
* `not_eventually_periodic_of_escape`: so a single `‖y_k‖ > 243/100` rules out eventual
  periodicity.
-/

open Polynomial ComplexConjugate

/-! ### Rational coordinates on `ℚ(θ)`, `θ⁴ = θ + 1` -/

abbrev Quad := ℚ × ℚ × ℚ × ℚ

/-- Multiplication by `θ` on coordinates (`θ⁴ = θ + 1`). -/
def mulQ (v : Quad) : Quad := (v.2.2.2, v.1 + v.2.2.2, v.2.1, v.2.2.1)

/-- The value `v₀ + v₁ θ + v₂ θ² + v₃ θ³`. -/
def evK {K : Type*} [Field K] (θ : K) (v : Quad) : K :=
  (v.1 : K) + (v.2.1 : K) * θ + (v.2.2.1 : K) * θ ^ 2 + (v.2.2.2 : K) * θ ^ 3

section ring
variable {K : Type*} [Field K] [CharZero K] {θ : K}

lemma evK_mulQ (h : θ ^ 4 = θ + 1) (v : Quad) : evK θ (mulQ v) = θ * evK θ v := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [evK, mulQ]; push_cast
  linear_combination (-(d : K)) * h

lemma evK_add (s t : Quad) : evK θ (s + t) = evK θ s + evK θ t := by
  simp only [evK, Prod.fst_add, Prod.snd_add]; push_cast; ring

lemma evK_sub (s t : Quad) : evK θ (s - t) = evK θ s - evK θ t := by
  simp only [evK, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

omit [CharZero K] in
lemma evK_digit (d : ℤ) : evK θ (((d : ℚ)), 0, 0, 0) = (d : K) := by simp [evK]

end ring

/-! ### Irreducibility and independence of `1, θ, θ², θ³` -/

/-- `X⁴ - X - 1` is irreducible over `ℚ` (Selmer's theorem, in Mathlib). -/
theorem quarticQ_irreducible : Irreducible (X ^ 4 - X - 1 : ℚ[X]) :=
  X_pow_sub_X_sub_one_irreducible_rat (by norm_num)

/-- **Independence.** If `θ⁴ = θ + 1` in a characteristic-zero field, rational coordinates
vanishing at `θ` are zero. -/
theorem evK_eq_zero {K : Type*} [Field K] [CharZero K] {θ : K} (h : θ ^ 4 = θ + 1) (v : Quad)
    (h0 : evK θ v = 0) : v = 0 := by
  obtain ⟨a, b, c, d⟩ := v
  have hmonic : (X ^ 4 - X - 1 : ℚ[X]).Monic := by monicity!
  have hroot : aeval θ (X ^ 4 - X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    linear_combination h
  have hmin : minpoly ℚ θ = X ^ 4 - X - 1 :=
    (minpoly.eq_of_irreducible_of_monic quarticQ_irreducible hroot hmonic).symm
  set p : ℚ[X] := C a + C b * X + C c * X ^ 2 + C d * X ^ 3 with hp
  have hpe : aeval θ p = 0 := by
    have e : aeval θ p = (a : K) + b * θ + c * θ ^ 2 + d * θ ^ 3 := by
      simp only [hp, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast]
    rw [e]
    simpa [evK] using h0
  have hp0 : p = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero ℚ θ hne hpe
    rw [hmin] at h1
    have h3 : (X ^ 4 - X - 1 : ℚ[X]).degree = 4 := by compute_degree!
    have h2 : p.degree ≤ 3 := by rw [hp]; compute_degree
    rw [h3] at h1
    have := h1.trans h2
    exact absurd this (by decide)
  have ca : p.coeff 0 = a := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cb : p.coeff 1 = b := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cc : p.coeff 2 = c := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cd : p.coeff 3 = d := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hp0, coeff_zero] at ca cb cc cd
  simp [← ca, ← cb, ← cc, ← cd]

/-! ### Bounds on the real roots -/

lemma root_gt {Q L : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (hL1 : 1 ≤ L)
    (hf : L ^ 4 - L - 1 < 0) : L < Q := by
  by_contra hc
  push Not at hc
  have e : L ^ 4 - L - 1 = (L - Q) * (L ^ 3 + L ^ 2 * Q + L * Q ^ 2 + Q ^ 3 - 1) := by
    linear_combination hQ
  have a : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have b : 0 ≤ L ^ 2 * Q := mul_nonneg (sq_nonneg L) (by linarith)
  have c : 0 ≤ L * Q ^ 2 := mul_nonneg (by linarith) (sq_nonneg Q)
  have d : 0 ≤ Q ^ 3 := pow_nonneg (by linarith) 3
  have : 0 ≤ (L - Q) * (L ^ 3 + L ^ 2 * Q + L * Q ^ 2 + Q ^ 3 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma root_lt {Q U : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (hU1 : 1 ≤ U)
    (hf : 0 < U ^ 4 - U - 1) : Q < U := by
  by_contra hc
  push Not at hc
  have e : U ^ 4 - U - 1 = -((Q - U) * (U ^ 3 + U ^ 2 * Q + U * Q ^ 2 + Q ^ 3 - 1)) := by
    linear_combination hQ
  have a : 1 ≤ U ^ 3 := one_le_pow₀ hU1
  have b : 0 ≤ U ^ 2 * Q := mul_nonneg (sq_nonneg U) (by linarith)
  have c : 0 ≤ U * Q ^ 2 := mul_nonneg (by linarith) (sq_nonneg Q)
  have d : 0 ≤ Q ^ 3 := pow_nonneg (by linarith) 3
  have : 0 ≤ (Q - U) * (U ^ 3 + U ^ 2 * Q + U * Q ^ 2 + Q ^ 3 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- `1.22074 < Q < 1.22075`. -/
lemma Q_bounds {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    122074 / 100000 < Q ∧ Q < 122075 / 100000 :=
  ⟨root_gt hQ h1 (by norm_num) (by norm_num), root_lt hQ h1 (by norm_num) (by norm_num)⟩

/-- The negative real root, by the intermediate value theorem. -/
lemma exists_tau : ∃ t : ℝ, t ^ 4 = t + 1 ∧ -72450 / 100000 < t ∧ t < -72449 / 100000 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1)
      (Set.Icc (-72450 / 100000) (-72449 / 100000)) := by fun_prop
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ :=
    intermediate_value_Icc' (by norm_num : (-72450 / 100000 : ℝ) ≤ -72449 / 100000) hc
      (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) (-72449 / 100000))
          ((fun x : ℝ => x ^ 4 - x - 1) (-72450 / 100000)) by norm_num)
  simp only at hr
  refine ⟨r, by linarith, lt_of_le_of_ne hr1 ?_, lt_of_le_of_ne hr2 ?_⟩
  · rintro rfl; norm_num at hr
  · rintro rfl; norm_num at hr

/-- The negative real root `τ ≈ -0.7244919590` of `x⁴ = x + 1`. -/
noncomputable def tau : ℝ := Classical.choose exists_tau

lemma tau_spec : tau ^ 4 = tau + 1 ∧ -72450 / 100000 < tau ∧ tau < -72449 / 100000 :=
  Classical.choose_spec exists_tau

/-- The stated window `-0.725 < τ < -0.724`. -/
lemma tau_window : -725 / 1000 < tau ∧ tau < -724 / 1000 := by
  obtain ⟨_, a, b⟩ := tau_spec
  constructor <;> linarith

/-! ### The conjugate `σ` -/

/-- `e₁ = Q + τ`. -/
noncomputable def e1 (Q : ℝ) : ℝ := Q + tau
/-- `e₂ = Q τ`. -/
noncomputable def e2 (Q : ℝ) : ℝ := Q * tau

/-- The complex root of `x⁴ = x + 1` in the upper half plane. -/
noncomputable def sig (Q : ℝ) : ℂ := ⟨-(e1 Q) / 2, Real.sqrt (3 * e1 Q ^ 2 - 4 * e2 Q) / 2⟩

section sigma
variable {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q)
include hQ h1

lemma e1_id : e1 Q ^ 3 - 2 * e1 Q * e2 Q = 1 := by
  obtain ⟨ht, a, _⟩ := tau_spec
  have hne : Q - tau ≠ 0 := by intro h; linarith
  have key : (Q - tau) * (e1 Q ^ 3 - 2 * e1 Q * e2 Q - 1) = 0 := by
    simp only [e1, e2]; linear_combination hQ - ht
  have := (mul_eq_zero.mp key).resolve_left hne
  linarith

lemma e2_id : e2 Q ^ 2 - e1 Q ^ 2 * e2 Q = 1 := by
  obtain ⟨ht, _, _⟩ := tau_spec
  have g := e1_id hQ h1
  simp only [e1, e2] at g ⊢
  linear_combination (-tau) * g + ht

/-- The factorization `x⁴ - x - 1 = (x² - e₁ x + e₂)(x² + e₁ x + e₁² - e₂)`. -/
lemma factor (x : ℝ) :
    x ^ 4 - x - 1 = (x ^ 2 - e1 Q * x + e2 Q) * (x ^ 2 + e1 Q * x + (e1 Q ^ 2 - e2 Q)) := by
  linear_combination x * e1_id hQ h1 + e2_id hQ h1

omit hQ in
lemma e2_neg : e2 Q < 0 := by
  obtain ⟨_, _, b⟩ := tau_spec
  simp only [e2]; nlinarith

omit hQ in
lemma disc_pos : 0 ≤ 3 * e1 Q ^ 2 - 4 * e2 Q := by
  have := e2_neg h1; nlinarith [sq_nonneg (e1 Q)]

omit hQ h1 in
lemma sig_add_conj : sig Q + conj (sig Q) = ((-e1 Q : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [sig]

omit hQ in
lemma sig_mul_conj : sig Q * conj (sig Q) = ((e1 Q ^ 2 - e2 Q : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt (disc_pos h1)
  apply Complex.ext
  · simp only [sig, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    linear_combination (1 / 4 : ℝ) * hs
  · simp only [sig, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring

omit hQ in
lemma sig_quad : sig Q ^ 2 + (e1 Q : ℂ) * sig Q + ((e1 Q ^ 2 - e2 Q : ℝ) : ℂ) = 0 := by
  have a := sig_add_conj (Q := Q)
  have b := sig_mul_conj h1
  push_cast at a b ⊢
  linear_combination (sig Q) * a - b

/-- **`σ` is a root**: `σ⁴ = σ + 1`. -/
lemma sig_quartic : sig Q ^ 4 = sig Q + 1 := by
  have hq := sig_quad h1
  have c1 : (e1 Q : ℂ) ^ 3 - 2 * (e1 Q : ℂ) * (e2 Q : ℂ) = 1 := by exact_mod_cast e1_id hQ h1
  have c2 : (e2 Q : ℂ) ^ 2 - (e1 Q : ℂ) ^ 2 * (e2 Q : ℂ) = 1 := by exact_mod_cast e2_id hQ h1
  push_cast at hq
  linear_combination (sig Q ^ 2 - (e1 Q : ℂ) * sig Q + (e2 Q : ℂ)) * hq + (sig Q) * c1 + c2

omit hQ in
lemma normSq_sig : Complex.normSq (sig Q) = e1 Q ^ 2 - e2 Q := by
  have e := sig_mul_conj h1
  rw [Complex.mul_conj] at e
  exact_mod_cast e

omit hQ in
lemma norm_sig_sq : ‖sig Q‖ ^ 2 = e1 Q ^ 2 - e2 Q := by
  rw [← Complex.normSq_eq_norm_sq]; exact normSq_sig h1

lemma normSq_mul_e2 : (e1 Q ^ 2 - e2 Q) * e2 Q = -1 := by
  linear_combination (-1 : ℝ) * e2_id hQ h1

lemma e2_bounds : -884434 / 1000000 < e2 Q ∧ e2 Q < -884413 / 1000000 := by
  obtain ⟨_, a, b⟩ := tau_spec
  obtain ⟨c, d⟩ := Q_bounds hQ h1
  simp only [e2]
  constructor
  · nlinarith [mul_pos (sub_pos.2 d) (show 0 < -tau by linarith)]
  · nlinarith [mul_pos (sub_pos.2 c) (show 0 < -tau by linarith)]

/-- `1.0633 < |σ| < 1.0634`. -/
lemma norm_sig_bounds : 10633 / 10000 < ‖sig Q‖ ∧ ‖sig Q‖ < 10634 / 10000 := by
  have hs := norm_sig_sq h1
  have hm := normSq_mul_e2 hQ h1
  obtain ⟨a, b⟩ := e2_bounds hQ h1
  have hn := e2_neg h1
  have spos : 0 < e1 Q ^ 2 - e2 Q := by nlinarith [sq_nonneg (e1 Q)]
  have slo : (10633 / 10000 : ℝ) ^ 2 < e1 Q ^ 2 - e2 Q := by
    have := mul_lt_mul_of_pos_left (show -e2 Q < 884434 / 1000000 by linarith) spos
    nlinarith
  have shi : e1 Q ^ 2 - e2 Q < (10634 / 10000 : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_left (show (884413 / 1000000 : ℝ) < -e2 Q by linarith) spos
    nlinarith
  have r0 := norm_nonneg (sig Q)
  constructor
  · by_contra hc
    push Not at hc
    have := pow_le_pow_left₀ r0 hc 2
    linarith
  · by_contra hc
    push Not at hc
    have := pow_le_pow_left₀ (by norm_num) hc 2
    linarith

lemma one_lt_norm_sig : 1 < ‖sig Q‖ := by
  have := (norm_sig_bounds hQ h1).1; linarith

/-- The constant of the tail bound: `|σ|⁷ ≤ (243/100)(|σ|⁸ - 1)`. -/
lemma key_const : ‖sig Q‖ ^ 7 ≤ 243 / 100 * (‖sig Q‖ ^ 8 - 1) := by
  obtain ⟨lo, hi⟩ := norm_sig_bounds hQ h1
  have a : (10633 / 10000 : ℝ) ^ 8 ≤ ‖sig Q‖ ^ 8 := pow_le_pow_left₀ (by norm_num) lo.le 8
  have b : ‖sig Q‖ ^ 7 ≤ (10634 / 10000 : ℝ) ^ 7 := pow_le_pow_left₀ (norm_nonneg _) hi.le 7
  have c : (10634 / 10000 : ℝ) ^ 7 ≤ 243 / 100 * ((10633 / 10000) ^ 8 - 1) := by norm_num
  linarith

end sigma

/-! ### The quartic tick, digits, and the complex-place orbit -/

/-- The quartic tick `T x = Q x - ⌊Q x⌋`. -/
noncomputable def tick (Q x : ℝ) : ℝ := Q * x - ⌊Q * x⌋

lemma tick_eq_fract (Q : ℝ) : tick Q = fun x => Int.fract (Q * x) := by
  funext x; rfl

/-- The digit emitted at step `n`. -/
noncomputable def dig (Q x : ℝ) (n : ℕ) : ℤ := ⌊Q * (tick Q)^[n] x⌋

/-- The complex-place orbit: same digits, `σ` in place of `Q`. -/
noncomputable def ys (Q x : ℝ) : ℕ → ℂ
  | 0 => (x : ℂ)
  | n + 1 => sig Q * ys Q x n - (dig Q x n : ℂ)

lemma ys_zero_rat (Q : ℝ) (r : ℚ) : ys Q (r : ℝ) 0 = (r : ℂ) := by simp [ys]

/-- Rational coordinates of the orbit of a rational start. -/
noncomputable def vs (Q : ℝ) (r : ℚ) : ℕ → Quad
  | 0 => (r, 0, 0, 0)
  | n + 1 => mulQ (vs Q r n) - (((dig Q r n : ℤ) : ℚ), 0, 0, 0)

lemma iter_succ (Q x : ℝ) (n : ℕ) :
    (tick Q)^[n + 1] x = Q * (tick Q)^[n] x - dig Q x n := by
  rw [Function.iterate_succ_apply', tick, dig]

lemma tick_mem (Q x : ℝ) : 0 ≤ tick Q x ∧ tick Q x < 1 := by
  unfold tick
  exact ⟨by linarith [Int.floor_le (Q * x)], by linarith [Int.lt_floor_add_one (Q * x)]⟩

lemma iter_mem (Q x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ (tick Q)^[n] x ∧ (tick Q)^[n] x < 1 := by
  cases n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n => rw [Function.iterate_succ_apply']; exact tick_mem Q _

/-- **Coordinates.** For a rational start `r`, `x_k = v_k(Q)` and `y_k = v_k(σ)`. -/
lemma coords {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ) (k : ℕ) :
    (tick Q)^[k] (r : ℝ) = evK Q (vs Q r k) ∧ ys Q r k = evK (sig Q) (vs Q r k) := by
  induction k with
  | zero => constructor <;> simp [vs, ys, evK]
  | succ k ih =>
    obtain ⟨hx, hy⟩ := ih
    constructor
    · rw [iter_succ, vs, evK_sub, evK_mulQ hQ, evK_digit, hx]
    · rw [ys, vs, evK_sub, evK_mulQ (sig_quartic hQ h1), evK_digit, hy]

/-- Existential form of `coords`. -/
theorem exists_coords {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ) :
    ∃ v : ℕ → Quad, ∀ k, (tick Q)^[k] (r : ℝ) = evK Q (v k) ∧ ys Q r k = evK (sig Q) (v k) :=
  ⟨vs Q r, coords hQ h1 r⟩

/-! ### Periodicity transfers to the complex place -/

lemma iter_periodic (Q x : ℝ) (n p : ℕ) (hper : (tick Q)^[n + p] x = (tick Q)^[n] x)
    (k : ℕ) (hk : n ≤ k) : (tick Q)^[k + p] x = (tick Q)^[k] x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show n + j + p = j + (n + p) by omega, Function.iterate_add_apply, hper,
    ← Function.iterate_add_apply, show j + n = n + j by omega]

/-- **Periodicity transfers.** If the real orbit of a rational start repeats with period `p`
from step `n` on, so does the complex-place orbit. -/
theorem ys_periodic {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ) (n p : ℕ)
    (hper : (tick Q)^[n + p] (r : ℝ) = (tick Q)^[n] (r : ℝ)) (k : ℕ) (hk : n ≤ k) :
    ys Q r (k + p) = ys Q r k := by
  have hx := iter_periodic Q (r : ℝ) n p hper k hk
  obtain ⟨a1, b1⟩ := coords hQ h1 r (k + p)
  obtain ⟨a2, b2⟩ := coords hQ h1 r k
  have hv : vs Q r (k + p) = vs Q r k := by
    have : evK Q (vs Q r (k + p) - vs Q r k) = 0 := by rw [evK_sub, ← a1, ← a2, hx, sub_self]
    exact sub_eq_zero.mp (evK_eq_zero hQ _ this)
  rw [b1, b2, hv]

/-- The complex-place orbit of an eventually periodic rational orbit is bounded on `[n, ∞)`. -/
theorem ys_bounded {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ) (n p : ℕ) (hp : 0 < p)
    (hper : (tick Q)^[n + p] (r : ℝ) = (tick Q)^[n] (r : ℝ)) :
    ∃ B, ∀ k, n ≤ k → ‖ys Q r k‖ ≤ B := by
  refine ⟨∑ i ∈ Finset.range p, ‖ys Q r (n + i)‖, fun k hk => ?_⟩
  have hrep : ∀ q i, ys Q r (n + i + p * q) = ys Q r (n + i) := by
    intro q i
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show n + i + p * (q + 1) = (n + i + p * q) + p by ring,
        ys_periodic hQ h1 r n p hper _ (by omega), ih]
  have hk' : k = n + (k - n) % p + p * ((k - n) / p) := by
    have := Nat.mod_add_div (k - n) p
    generalize (k - n) % p = a at this ⊢
    generalize p * ((k - n) / p) = b at this ⊢
    omega
  rw [hk', hrep]
  exact Finset.single_le_sum (f := fun i => ‖ys Q r (n + i)‖) (fun i _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt _ hp))

/-! ### The digit rule -/

section digits
variable {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
include hQ h1 hx0 hx1

lemma dig_mem (n : ℕ) : dig Q x n = 0 ∨ dig Q x n = 1 := by
  obtain ⟨a, b⟩ := iter_mem Q x hx0 hx1 n
  have hw := Q_bounds hQ h1
  have lo : 0 ≤ Q * (tick Q)^[n] x := mul_nonneg (by linarith) a
  have hi : Q * (tick Q)^[n] x < 2 := by
    have := mul_lt_mul_of_pos_left b (show (0 : ℝ) < Q by linarith)
    linarith
  have f0 : 0 ≤ dig Q x n := Int.floor_nonneg.mpr lo
  have f1 : dig Q x n < 2 := by
    unfold dig; rw [Int.floor_lt]; push_cast; exact hi
  omega

omit hx0 hx1 in
lemma Q7 : Q ^ 7 * (Q - 1) < 1 := by
  have e : Q ^ 7 * (Q - 1) = 1 - (Q - 1) ^ 2 * (Q + 1) := by
    linear_combination (Q ^ 4 - Q ^ 3 + Q) * hQ
  have : 0 < (Q - 1) ^ 2 * (Q + 1) := mul_pos (pow_pos (sub_pos.2 h1) 2) (by linarith)
  linarith

/-- After a digit 1, the next seven digits are 0. -/
lemma after_one (n : ℕ) (hd : dig Q x n = 1) (s : ℕ) (hs : s ≤ 6) :
    dig Q x (n + 1 + s) = 0 ∧ (tick Q)^[n + 1 + s] x < Q ^ s * (Q - 1) := by
  have hy1 : (tick Q)^[n + 1] x < Q - 1 := by
    rw [iter_succ, hd]; push_cast
    have := mul_lt_mul_of_pos_left (iter_mem Q x hx0 hx1 n).2 (show (0 : ℝ) < Q by linarith)
    linarith
  have h7 := Q7 hQ h1
  induction s with
  | zero =>
    refine ⟨?_, by simpa using hy1⟩
    have lo : 0 ≤ Q * (tick Q)^[n + 1 + 0] x := by
      have := (iter_mem Q x hx0 hx1 (n + 1 + 0)).1
      exact mul_nonneg (by linarith) this
    have hi : Q * (tick Q)^[n + 1 + 0] x < 1 := by
      simp only [add_zero]
      have := mul_lt_mul_of_pos_left hy1 (show (0 : ℝ) < Q by linarith)
      have hpow : Q * (Q - 1) ≤ Q ^ 7 * (Q - 1) := by
        have : Q ^ 1 ≤ Q ^ 7 := pow_le_pow_right₀ h1.le (by norm_num)
        rw [pow_one] at this
        exact mul_le_mul_of_nonneg_right this (by linarith)
      linarith
    unfold dig; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  | succ s ih =>
    obtain ⟨hd', hy⟩ := ih (by omega)
    have hy' : (tick Q)^[n + 1 + (s + 1)] x < Q ^ (s + 1) * (Q - 1) := by
      rw [show n + 1 + (s + 1) = (n + 1 + s) + 1 by omega, iter_succ, hd']
      have := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < Q by linarith)
      simp only [Int.cast_zero, sub_zero]
      calc Q * (tick Q)^[n + 1 + s] x < Q * (Q ^ s * (Q - 1)) := this
        _ = Q ^ (s + 1) * (Q - 1) := by ring
    refine ⟨?_, hy'⟩
    have lo : 0 ≤ Q * (tick Q)^[n + 1 + (s + 1)] x := by
      have := (iter_mem Q x hx0 hx1 (n + 1 + (s + 1))).1
      exact mul_nonneg (by linarith) this
    have hpow : Q ^ (s + 1 + 1) * (Q - 1) ≤ Q ^ 7 * (Q - 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1.le (by omega)) (by linarith)
    have hi : Q * (tick Q)^[n + 1 + (s + 1)] x < 1 := by
      calc Q * (tick Q)^[n + 1 + (s + 1)] x < Q * (Q ^ (s + 1) * (Q - 1)) := by
            exact mul_lt_mul_of_pos_left hy' (by linarith)
        _ = Q ^ (s + 1 + 1) * (Q - 1) := by ring
        _ ≤ Q ^ 7 * (Q - 1) := hpow
        _ < 1 := h7
    unfold dig; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- **Digit rule.** Digits are `0` or `1`, and a `1` is followed by seven `0`s. -/
theorem digit_rule (k : ℕ) :
    (dig Q x k = 0 ∨ dig Q x k = 1) ∧
      (dig Q x k = 1 → ∀ i, 1 ≤ i → i ≤ 7 → dig Q x (k + i) = 0) := by
  refine ⟨dig_mem hQ h1 hx0 hx1 k, fun hd i hi1 hi7 => ?_⟩
  have := (after_one hQ h1 hx0 hx1 k hd (i - 1) (by omega)).1
  rwa [show k + 1 + (i - 1) = k + i by omega] at this

/-- After a digit 1 the complex-place orbit runs by pure multiplication for seven steps. -/
lemma ys_after_one (j : ℕ) (hd : dig Q x j = 1) (s : ℕ) (hs : s ≤ 7) :
    ys Q x (j + 1 + s) = sig Q ^ s * ys Q x (j + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h0 := (after_one hQ h1 hx0 hx1 j hd s (by omega)).1
    rw [show j + 1 + (s + 1) = (j + 1 + s) + 1 by omega, ys, h0, ih (by omega)]
    push_cast; ring

/-- **Growth.** Above the level `243/100` the excess of `‖y‖` grows by a factor `|σ|`. -/
lemma grow (j : ℕ) (hj : 243 / 100 < ‖ys Q x j‖) :
    ∃ j', j + 1 ≤ j' ∧ ‖sig Q‖ * (‖ys Q x j‖ - 243 / 100) ≤ ‖ys Q x j'‖ - 243 / 100 := by
  have hR := one_lt_norm_sig hQ h1
  have hK := key_const hQ h1
  rcases dig_mem hQ h1 hx0 hx1 j with hd | hd
  · refine ⟨j + 1, le_rfl, ?_⟩
    have e : ys Q x (j + 1) = sig Q * ys Q x j := by rw [ys, hd]; simp
    rw [e, norm_mul]
    nlinarith
  · refine ⟨j + 8, by omega, ?_⟩
    have e : ys Q x (j + 8) = sig Q ^ 7 * (sig Q * ys Q x j - 1) := by
      rw [show j + 8 = j + 1 + 7 by omega, ys_after_one hQ h1 hx0 hx1 j hd 7 le_rfl, ys, hd]
      simp
    have hlow : ‖sig Q‖ * ‖ys Q x j‖ - 1 ≤ ‖sig Q * ys Q x j - 1‖ := by
      have := norm_sub_norm_le (sig Q * ys Q x j) 1
      rwa [norm_mul, norm_one] at this
    rw [e, norm_mul, norm_pow]
    have h7pos : 0 ≤ ‖sig Q‖ ^ 7 := pow_nonneg (norm_nonneg _) 7
    have hm := mul_le_mul_of_nonneg_left hlow h7pos
    have h8 : ‖sig Q‖ ≤ ‖sig Q‖ ^ 8 := by
      calc ‖sig Q‖ = ‖sig Q‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖sig Q‖ ^ 8 := pow_le_pow_right₀ hR.le (by norm_num)
    have hprod : 0 ≤ (‖sig Q‖ ^ 8 - ‖sig Q‖) * (‖ys Q x j‖ - 243 / 100) :=
      mul_nonneg (by linarith) (by linarith)
    have e8 : ‖sig Q‖ ^ 7 * (‖sig Q‖ * ‖ys Q x j‖ - 1) =
        ‖sig Q‖ ^ 8 * ‖ys Q x j‖ - ‖sig Q‖ ^ 7 := by ring
    nlinarith

end digits

/-! ### The tail bound -/

/-- **Tail bound.** If the orbit of a rational `x ∈ [0,1)` under the quartic tick is eventually
periodic, the complex-place orbit satisfies `‖y_k‖ ≤ 243/100` for every `k`. -/
theorem tail_bound {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ) (hx0 : (0 : ℝ) ≤ r)
    (hx1 : (r : ℝ) < 1)
    (hper : ∃ n p, 0 < p ∧ (tick Q)^[n + p] (r : ℝ) = (tick Q)^[n] (r : ℝ)) (k : ℕ) :
    ‖ys Q r k‖ ≤ 243 / 100 := by
  obtain ⟨n, p, hp, hnp⟩ := hper
  obtain ⟨B, hB⟩ := ys_bounded hQ h1 r n p hp hnp
  by_contra hk
  push Not at hk
  have hR1 := one_lt_norm_sig hQ h1
  have hε0 : 0 < ‖ys Q r k‖ - 243 / 100 := by linarith
  have iter : ∀ m : ℕ, ∃ j, k + m ≤ j ∧
      ‖sig Q‖ ^ m * (‖ys Q r k‖ - 243 / 100) ≤ ‖ys Q r j‖ - 243 / 100 := by
    intro m
    induction m with
    | zero => exact ⟨k, by omega, by simp⟩
    | succ m ih =>
      obtain ⟨j, hj, hjε⟩ := ih
      have hpos : 0 < ‖sig Q‖ ^ m * (‖ys Q r k‖ - 243 / 100) :=
        mul_pos (pow_pos (by linarith) m) hε0
      obtain ⟨j', hj', hg⟩ := grow hQ h1 hx0 hx1 j (by linarith)
      refine ⟨j', by omega, ?_⟩
      calc ‖sig Q‖ ^ (m + 1) * (‖ys Q r k‖ - 243 / 100)
          = ‖sig Q‖ * (‖sig Q‖ ^ m * (‖ys Q r k‖ - 243 / 100)) := by ring
        _ ≤ ‖sig Q‖ * (‖ys Q r j‖ - 243 / 100) :=
          mul_le_mul_of_nonneg_left hjε (by linarith)
        _ ≤ _ := hg
  obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (B / (‖ys Q r k‖ - 243 / 100)) hR1
  obtain ⟨j, hj, hjε⟩ := iter (m0 + n)
  have hBj := hB j (by omega)
  have hmono : ‖sig Q‖ ^ m0 ≤ ‖sig Q‖ ^ (m0 + n) := pow_le_pow_right₀ hR1.le (by omega)
  have hB' : B < ‖sig Q‖ ^ m0 * (‖ys Q r k‖ - 243 / 100) := by
    rwa [div_lt_iff₀ hε0] at hm0
  have := mul_le_mul_of_nonneg_right hmono hε0.le
  linarith

/-- **Escape rules out eventual periodicity.** -/
theorem not_eventually_periodic_of_escape {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ)
    (hx0 : (0 : ℝ) ≤ r) (hx1 : (r : ℝ) < 1) (hesc : ∃ k, 243 / 100 < ‖ys Q r k‖) :
    ¬ ∃ n p, 0 < p ∧ (tick Q)^[n + p] (r : ℝ) = (tick Q)^[n] (r : ℝ) := by
  intro hper
  obtain ⟨k, hk⟩ := hesc
  have := tail_bound hQ h1 r hx0 hx1 hper k
  linarith

/-- The same, with `Int.fract (Q * ·)` in place of `tick`. -/
theorem not_eventually_periodic_of_escape_fract {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q)
    (r : ℚ) (hx0 : (0 : ℝ) ≤ r) (hx1 : (r : ℝ) < 1) (hesc : ∃ k, 243 / 100 < ‖ys Q r k‖) :
    ¬ ∃ n p, 0 < p ∧ (fun x => Int.fract (Q * x))^[n + p] (r : ℝ) =
      (fun x => Int.fract (Q * x))^[n] (r : ℝ) := by
  rw [← tick_eq_fract]
  exact not_eventually_periodic_of_escape hQ h1 r hx0 hx1 hesc

/-- Non-vacuity: the hypotheses `Q⁴ = Q + 1`, `1 < Q` are met by a real number. -/
theorem exists_Q : ∃ Q : ℝ, Q ^ 4 = Q + 1 ∧ 1 < Q := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨r, ⟨hr1, _⟩, hr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) 1) ((fun x : ℝ => x ^ 4 - x - 1) 2) by
      norm_num)
  refine ⟨r, by simp only at hr; linarith, lt_of_le_of_ne hr1 ?_⟩
  rintro rfl
  norm_num at hr

end QuarticEscape
