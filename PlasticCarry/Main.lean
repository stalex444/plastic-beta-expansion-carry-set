module

public import PlasticCarry.Check
public import PlasticCarry.QuarticCarry

@[expose] public section

/-!
# The 43 carries of the plastic number

* Bounds: `Ln < ρ · Dn < Un` (`Dn = 10³⁰`), hence `lbD t ≤ Dn² · (a + b ρ + c ρ²) ≤ ubD t`.
* Lower bound (`wit_mem`): each witness of `witCheck` realises its carry.
* Upper bound: along any pair `x, y ∈ [0, 1)` the carries `D_K` satisfy `D_0 = ⌊x + y⌋`,
  `D_{K+1} = ρ D_K - e_K` with `e_K` = digit of `x` + digit of `y` - digit of `x ⊕ y`
  (`carry_eq_trip`); each digit sequence obeys "a `1` is followed by four `0`s" (`after_one`), so
  the state (ticks since the last `1` for `x`, `y`, `x ⊕ y`; the carry triple) follows a kept edge
  of the automaton of `autoCheck` at every step (`traj_good`). A dead state of rank `d` only leads
  to dead states of rank `< d`, while the real trajectory never stops, so every state met is live
  (`traj_live`), and live states carry one of the 43 triples (`traj_mem`).
-/

namespace PlasticCarry

open PlasticClock

/-! ### Bounds on `ρ` -/

section bounds
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ)
include h h1

lemma rho_bounds : (Ln : ℝ) < ρ * Dn ∧ ρ * Dn < (Un : ℝ) := by
  simp only [Ln, Un, Dn]
  push_cast
  constructor
  · by_contra hc
    have hc' : ρ ≤ 1324717957244746025960908854478 / 1000000000000000000000000000000 := by
      linarith [not_lt.mp hc]
    set L : ℝ := 1324717957244746025960908854478 / 1000000000000000000000000000000 with hL
    have e : L ^ 3 - L - 1 = (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : L ^ 3 - L - 1 < 0 := by rw [hL]; norm_num
    have hp : 0 ≤ (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · by_contra hc
    have hc' : 1324717957244746025960908854479 / 1000000000000000000000000000000 ≤ ρ := by
      linarith [not_lt.mp hc]
    set U : ℝ := 1324717957244746025960908854479 / 1000000000000000000000000000000 with hU
    have e : U ^ 3 - U - 1 = (U - ρ) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : 0 < U ^ 3 - U - 1 := by rw [hU]; norm_num
    have hp : 0 ≤ (ρ - U) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

omit h h1 in
lemma loT_le (v lo hi : ℤ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (loT v lo hi : ℝ) ≤ v * x := by
  unfold loT
  split_ifs with hv
  · push_cast; exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hv)
  · push_cast; exact mul_le_mul_of_nonpos_left h2 (by exact_mod_cast (not_le.mp hv).le)

omit h h1 in
lemma le_hiT (v lo hi : ℤ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    v * x ≤ (hiT v lo hi : ℝ) := by
  unfold hiT
  split_ifs with hv
  · push_cast; exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hv)
  · push_cast; exact mul_le_mul_of_nonpos_left h1 (by exact_mod_cast (not_le.mp hv).le)

lemma sandwich :
    ((Ln * Dn : ℤ) : ℝ) ≤ ρ * Dn * Dn ∧ ρ * Dn * Dn ≤ ((Un * Dn : ℤ) : ℝ) ∧
    ((Ln ^ 2 : ℤ) : ℝ) ≤ (ρ * Dn) ^ 2 ∧ (ρ * Dn) ^ 2 ≤ ((Un ^ 2 : ℤ) : ℝ) := by
  obtain ⟨hL, hU⟩ := rho_bounds h h1
  have hD : (0 : ℝ) ≤ Dn := by simp [Dn]
  have hL0 : (0 : ℝ) ≤ Ln := by simp [Ln]
  push_cast
  refine ⟨mul_le_mul_of_nonneg_right hL.le hD, mul_le_mul_of_nonneg_right hU.le hD, ?_, ?_⟩
  · exact pow_le_pow_left₀ hL0 hL.le 2
  · exact pow_le_pow_left₀ (hL0.trans hL.le) hU.le 2

omit h h1 in
lemma ev_scaled (t : Tri) :
    (Dn : ℝ) ^ 2 * evK ρ t = t.1 * Dn ^ 2 + t.2.1 * (ρ * Dn * Dn) + t.2.2 * (ρ * Dn) ^ 2 := by
  simp only [evK]; ring

lemma lbD_le (t : Tri) : (lbD t : ℝ) ≤ Dn ^ 2 * evK ρ t := by
  obtain ⟨a1, a2, a3, a4⟩ := sandwich h h1
  rw [ev_scaled]
  have := loT_le t.2.1 _ _ _ a1 a2
  have := loT_le t.2.2 _ _ _ a3 a4
  simp only [lbD]; push_cast; linarith

lemma le_ubD (t : Tri) : Dn ^ 2 * evK ρ t ≤ (ubD t : ℝ) := by
  obtain ⟨a1, a2, a3, a4⟩ := sandwich h h1
  rw [ev_scaled]
  have := le_hiT t.2.1 _ _ _ a1 a2
  have := le_hiT t.2.2 _ _ _ a3 a4
  simp only [ubD]; push_cast; linarith

omit h h1 in
lemma Dn_sq_pos : (0 : ℝ) < (Dn : ℝ) ^ 2 := by simp [Dn]

/-- A value in `(-1, 2)` is kept. -/
lemma keep_of (t : Tri) (hlo : -1 < evK ρ t) (hhi : evK ρ t < 2) : keep t = true := by
  have a := lbD_le h h1 t
  have b := le_ubD h h1 t
  have hD := Dn_sq_pos
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · have : ((-Dn ^ 2 : ℤ) : ℝ) < ubD t := by push_cast; nlinarith
    exact_mod_cast this
  · have : (lbD t : ℝ) < ((2 * Dn ^ 2 : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this

/-- A certified value lies in `[0, 1)`. -/
lemma validW_sound (t : Tri) (hv : validW t = true) : 0 ≤ evK ρ t ∧ evK ρ t < 1 := by
  simp only [validW, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨h0, h2⟩ := hv
  have a := lbD_le h h1 t
  have b := le_ubD h h1 t
  have hD := Dn_sq_pos
  have h0' : (0 : ℝ) ≤ lbD t := by exact_mod_cast h0
  have h2' : (ubD t : ℝ) < Dn ^ 2 := by exact_mod_cast h2
  constructor <;> nlinarith

/-- One certified tick. -/
lemma tick_stepW (t : Tri) (hv : validW (stepW t) = true) :
    tick ρ (evK ρ t) = evK ρ (stepW t) := by
  obtain ⟨v0, v1⟩ := validW_sound h h1 _ hv
  have e : evK ρ (stepW t) = ρ * evK ρ t - ((lbD (mulρ t) / Dn ^ 2 : ℤ) : ℝ) := by
    rw [← evK_mulρ h]
    simp only [stepW, evK]
    push_cast
    ring
  have hfl : ⌊ρ * evK ρ t⌋ = lbD (mulρ t) / Dn ^ 2 := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [tick, hfl, ← e]

theorem runOK_sound : ∀ (n : ℕ) (t : Tri), runOK n t = true →
    validW t = true ∧ (tick ρ)^[n] (evK ρ t) = evK ρ (stepW^[n] t) := by
  intro n
  induction n with
  | zero => intro t ht; exact ⟨ht, rfl⟩
  | succ n ih =>
    intro t ht
    simp only [runOK, Bool.and_eq_true] at ht
    obtain ⟨hv, hr⟩ := ih _ ht.2
    refine ⟨ht.1, ?_⟩
    rw [Function.iterate_succ_apply, tick_stepW h h1 t hv, hr, Function.iterate_succ_apply]

end bounds

/-! ### The tick in `carry` is `tick` -/

lemma carry_tick (ρ : ℝ) (K : ℕ) (x y : ℝ) :
    carry ρ K x y = (tick ρ)^[K] x + (tick ρ)^[K] y - (tick ρ)^[K] (Int.fract (x + y)) := rfl

/-! ### Lower bound: the witnesses -/

section lower
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ)
include h h1

theorem wit_mem (w : Tri × Tri × ℤ × ℕ × Tri) (hw : witOK w = true) :
    evK ρ w.2.2.2.2 ∈ carrySet ρ := by
  obtain ⟨x, y, f, K, D⟩ := w
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hx, hy⟩, hs⟩, hD⟩ := hw
  obtain ⟨vx, ix⟩ := runOK_sound h h1 K x hx
  obtain ⟨vy, iy⟩ := runOK_sound h h1 K y hy
  obtain ⟨vs, is⟩ := runOK_sound h h1 K _ hs
  obtain ⟨x0, x1⟩ := validW_sound h h1 x vx
  obtain ⟨y0, y1⟩ := validW_sound h h1 y vy
  obtain ⟨s0, s1⟩ := validW_sound h h1 _ vs
  refine ⟨K, evK ρ x, evK ρ y, x0, x1, y0, y1, ?_⟩
  have hfr : Int.fract (evK ρ x + evK ρ y) = evK ρ (x + y - (f, 0, 0)) := by
    rw [Int.fract_eq_iff]
    refine ⟨s0, s1, f, ?_⟩
    rw [evK_sub, evK_add, evK_digit]
    ring
  rw [carry_tick, hfr, ix, iy, is, ← hD, evK_sub, evK_add]

theorem lower (t : Tri) (ht : t ∈ plasticCarryTriples) : evK ρ t ∈ carrySet ρ := by
  have hw := wit_ok
  simp only [witCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hw
  obtain ⟨w, hwm, hwt⟩ := hw.2 t ht
  have := wit_mem h h1 w (hw.1 w hwm)
  rwa [hwt] at this

end lower

/-! ### Upper bound: the automaton -/

/-- Ticks since the last digit `1` of `z`, capped at 4 (4 before any `1`). -/
noncomputable def cnt (ρ z : ℝ) : ℕ → ℕ
  | 0 => 4
  | K + 1 => stepC (cnt ρ z K) (dig ρ z K)

lemma stepC_le (c : ℕ) (a : ℤ) : stepC c a ≤ 4 := by
  unfold stepC; split_ifs <;> omega

lemma cnt_le (ρ z : ℝ) (K : ℕ) : cnt ρ z K ≤ 4 := by
  cases K with
  | zero => simp [cnt]
  | succ K => exact stepC_le _ _

lemma cnt_lt (ρ z : ℝ) : ∀ K, cnt ρ z K < 4 → ∃ n, dig ρ z n = 1 ∧ K = n + 1 + cnt ρ z K
  | 0 => by simp [cnt]
  | K + 1 => by
    intro hc
    simp only [cnt, stepC] at hc ⊢
    split_ifs at hc ⊢ with hd
    · exact ⟨K, hd, by omega⟩
    · have : cnt ρ z K < 4 := by omega
      obtain ⟨n, hn, hK⟩ := cnt_lt ρ z K this
      exact ⟨n, hn, by omega⟩

/-- The digit at step `K` is allowed by the counter. -/
lemma dig_allowed {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (K : ℕ) : dig ρ z K ∈ allowed (cnt ρ z K) := by
  have hle := cnt_le ρ z K
  rcases dig_mem h h1 hz0 hz1 K with hd | hd
  · unfold allowed; split_ifs <;> simp [hd]
  · by_cases hc : cnt ρ z K = 4
    · simp [allowed, hc, hd]
    · obtain ⟨n, hn, hK⟩ := cnt_lt ρ z K (by omega)
      have := (after_one h h1 hz0 hz1 n hn (cnt ρ z K) (by omega)).1
      rw [← hK, hd] at this
      norm_num at this

/-- The carry triple along the pair `x, y`. -/
noncomputable def trip (ρ x y : ℝ) : ℕ → Tri
  | 0 => (⌊x + y⌋, 0, 0)
  | K + 1 => mulρ (trip ρ x y K) - (dig ρ x K + dig ρ y K - dig ρ (Int.fract (x + y)) K, 0, 0)

lemma carry_eq_trip {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (x y : ℝ) (K : ℕ) :
    carry ρ K x y = evK ρ (trip ρ x y K) := by
  induction K with
  | zero =>
    simp only [carry_tick, Function.iterate_zero, id, trip, evK, Int.fract]
    push_cast; ring
  | succ K ih =>
    rw [carry_tick] at ih ⊢
    rw [iter_succ, iter_succ, iter_succ, trip, evK_sub, evK_mulρ h, ← ih, evK_digit]
    push_cast; ring

/-- The automaton state along the pair `x, y`. -/
noncomputable def st (ρ x y : ℝ) (K : ℕ) : St :=
  (cnt ρ x K, cnt ρ y K, cnt ρ (Int.fract (x + y)) K, trip ρ x y K)

lemma st_succ (ρ x y : ℝ) (K : ℕ) :
    st ρ x y (K + 1) =
      nextSt (st ρ x y K) (dig ρ x K) (dig ρ y K) (dig ρ (Int.fract (x + y)) K) := rfl

lemma succAll_apply (P : St → Bool) (s : St) (hs : succAll P s = true) (ax ay az : ℤ)
    (hax : ax ∈ allowed s.1) (hay : ay ∈ allowed s.2.1) (haz : az ∈ allowed s.2.2.1)
    (hk : keep (nextSt s ax ay az).2.2.2 = true) : P (nextSt s ax ay az) = true := by
  simp only [succAll, List.all_eq_true] at hs
  have := hs ax hax ay hay az haz
  simpa [hk] using this

lemma vals50_length : vals50.length = 50 := rfl

lemma key_div (s : St) (hi : vals50.idxOf s.2.2.2 < 51) :
    keyOf s / 51 = (s.1 * 5 + s.2.1) * 5 + s.2.2.1 ∧ keyOf s % 51 = vals50.idxOf s.2.2.2 := by
  unfold keyOf; constructor <;> omega

lemma decode_key (s : St) (h1 : s.1 ≤ 4) (h2 : s.2.1 ≤ 4) (h3 : s.2.2.1 ≤ 4)
    (hi : vals50.idxOf s.2.2.2 < 50) : decodeK (keyOf s) = s := by
  obtain ⟨a, b, c, D⟩ := s
  obtain ⟨e1, e2⟩ := key_div (a, b, c, D) (by omega)
  simp only at h1 h2 h3 hi e1 e2
  simp only [decodeK, e1, e2]
  have hmem : vals50.idxOf D < vals50.length := by rw [vals50_length]; exact hi
  refine Prod.ext (by simp; omega) (Prod.ext (by simp; omega) (Prod.ext (by simp; omega) ?_))
  simp only
  rw [List.getD_eq_getElem _ _ hmem, List.getElem_idxOf]

/-- A good state: counters at most 4, label nonzero. -/
def Good (s : St) : Prop := s.1 ≤ 4 ∧ s.2.1 ≤ 4 ∧ s.2.2.1 ≤ 4 ∧ lab (keyOf s) ≠ 0

lemma good_facts (s : St) (hs : Good s) :
    vals50.idxOf s.2.2.2 < 50 ∧
      (lab (keyOf s) = 1 → s.2.2.2 ∈ plasticCarryTriples ∧
        succAll (fun n => lab (keyOf n) != 0) s = true) ∧
      (lab (keyOf s) ≠ 1 → succAll (fun n => decide (2 ≤ lab (keyOf n)) &&
        decide (lab (keyOf n) < lab (keyOf s))) s = true) := by
  obtain ⟨h1, h2, h3, h0⟩ := hs
  have hall := auto_ok
  simp only [autoCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hall
  have hle : vals50.idxOf s.2.2.2 ≤ 50 := by
    have := List.idxOf_le_length (a := s.2.2.2) (l := vals50)
    rwa [vals50_length] at this
  have hk : keyOf s < 6375 := by unfold keyOf; nlinarith
  have hc := hall.1.1 _ hk
  obtain ⟨_, e2⟩ := key_div s (by omega)
  simp only [keyCheck, Bool.or_eq_true, beq_iff_eq, h0, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hmod, hrest⟩ := hc
  have hi : vals50.idxOf s.2.2.2 < 50 := by omega
  have hdec := decode_key s h1 h2 h3 hi
  rw [hdec] at hrest
  refine ⟨hi, fun hl => ?_, fun hl => ?_⟩
  · simp only [hl, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hrest
    exact hrest
  · simp only [hl, ite_false] at hrest
    exact hrest

section traj
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
  (hy0 : 0 ≤ y) (hy1 : y < 1)
include h h1 hx0 hx1 hy0 hy1

omit h h1 in
lemma carry_range (K : ℕ) : -1 < carry ρ K x y ∧ carry ρ K x y < 2 := by
  have a := iter_mem ρ x hx0 hx1 K
  have b := iter_mem ρ y hy0 hy1 K
  have c := iter_mem ρ _ (Int.fract_nonneg (x + y)) (Int.fract_lt_one (x + y)) K
  rw [carry_tick]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The real step is a kept edge from a good state. -/
lemma step_edge (K : ℕ) :
    dig ρ x K ∈ allowed (st ρ x y K).1 ∧ dig ρ y K ∈ allowed (st ρ x y K).2.1 ∧
      dig ρ (Int.fract (x + y)) K ∈ allowed (st ρ x y K).2.2.1 ∧
      keep (nextSt (st ρ x y K) (dig ρ x K) (dig ρ y K) (dig ρ (Int.fract (x + y)) K)).2.2.2 =
        true := by
  refine ⟨dig_allowed h h1 hx0 hx1 K, dig_allowed h h1 hy0 hy1 K,
    dig_allowed h h1 (Int.fract_nonneg _) (Int.fract_lt_one _) K, ?_⟩
  rw [← st_succ]
  obtain ⟨lo, hi⟩ := carry_range hx0 hx1 hy0 hy1 (K + 1)
  rw [carry_eq_trip h] at lo hi
  exact keep_of h h1 _ lo hi

theorem traj_good (K : ℕ) : Good (st ρ x y K) := by
  induction K with
  | zero =>
    have hall := auto_ok
    simp only [autoCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
    refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
    have h0 : 0 ≤ ⌊x + y⌋ := Int.floor_nonneg.mpr (by linarith)
    have h2 : ⌊x + y⌋ < 2 := by rw [Int.floor_lt]; push_cast; linarith
    have : ⌊x + y⌋ = 0 ∨ ⌊x + y⌋ = 1 := by omega
    simp only [st, cnt, trip]
    rcases this with e | e <;> rw [e]
    · exact hall.1.2
    · exact hall.2
  | succ K ih =>
    obtain ⟨ex, ey, es, hk⟩ := step_edge h h1 hx0 hx1 hy0 hy1 K
    have hf := good_facts _ ih
    rw [st_succ]
    refine ⟨stepC_le _ _, stepC_le _ _, stepC_le _ _, ?_⟩
    by_cases hl : lab (keyOf (st ρ x y K)) = 1
    · have := succAll_apply _ _ (hf.2.1 hl).2 _ _ _ ex ey es hk
      simpa using this
    · have := succAll_apply _ _ (hf.2.2 hl) _ _ _ ex ey es hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega

theorem traj_live (K : ℕ) : lab (keyOf (st ρ x y K)) = 1 := by
  have key : ∀ l, ∀ K, lab (keyOf (st ρ x y K)) = l → 2 ≤ l → False := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro K hK h2
      obtain ⟨ex, ey, es, hk⟩ := step_edge h h1 hx0 hx1 hy0 hy1 K
      have hf := good_facts _ (traj_good h h1 hx0 hx1 hy0 hy1 K)
      have := succAll_apply _ _ (hf.2.2 (by omega)) _ _ _ ex ey es hk
      rw [← st_succ] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ih _ (by omega) (K + 1) rfl this.1
  have hg := (traj_good h h1 hx0 hx1 hy0 hy1 K).2.2.2
  by_contra hne
  exact key _ K rfl (by omega)

theorem traj_mem (K : ℕ) : trip ρ x y K ∈ plasticCarryTriples :=
  ((good_facts _ (traj_good h h1 hx0 hx1 hy0 hy1 K)).2.1 (traj_live h h1 hx0 hx1 hy0 hy1 K)).1

end traj

/-! ### The theorem -/

theorem evK_injective {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) : Function.Injective (evK ρ) := by
  intro s t hst
  have : evK ρ (s - t) = 0 := by rw [evK_sub, hst, sub_self]
  exact sub_eq_zero.mp (evK_eq_zero h _ this)

theorem plastic_carry_set_aux (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    carrySet ρ =
        (fun t : ℤ × ℤ × ℤ => (t.1 : ℝ) + t.2.1 * ρ + t.2.2 * ρ ^ 2) '' {t | t ∈ plasticCarryTriples} ∧
      (carrySet ρ).ncard = 43 := by
  have hset : carrySet ρ =
      (fun t : ℤ × ℤ × ℤ => (t.1 : ℝ) + t.2.1 * ρ + t.2.2 * ρ ^ 2) '' {t | t ∈ plasticCarryTriples} := by
    ext c
    constructor
    · rintro ⟨K, x, y, hx0, hx1, hy0, hy1, rfl⟩
      exact ⟨trip ρ x y K, traj_mem hρ h1 hx0 hx1 hy0 hy1 K, (carry_eq_trip hρ x y K).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact lower hρ h1 t ht
  refine ⟨hset, ?_⟩
  rw [hset]
  show (evK ρ '' {t | t ∈ plasticCarryTriples}).ncard = 43
  rw [Set.ncard_image_of_injective _ (evK_injective hρ)]
  have e : {t | t ∈ plasticCarryTriples} = (plasticCarryTriples.toFinset : Set (ℤ × ℤ × ℤ)) := by
    ext t; simp
  rw [e, Set.ncard_coe_finset]
  decide +kernel

end PlasticCarry
