module

public import PlasticCarry.Main

@[expose] public section

/-!
# Vacuity controls (not compared)

* `carrySet_two`: for `β = 2` (which satisfies `1 < β`) the carry set is `{0, 1}`. So the equation
  `ρ³ = ρ + 1` is what produces 43 carries, and `quartic_carry_set_infinite` fails when
  `Q⁴ = Q + 1` is replaced by `Q = 2`: the hypotheses on the base are used.
* `one_lt_of_cubic`: `1 < ρ` follows from `ρ³ = ρ + 1` for real `ρ` (the cubic has one real root),
  so in `plastic_carry_set` that hypothesis is redundant; it is kept to name the root.
* `exists_neg_quartic_root`: `x⁴ = x + 1` has a real root `< 0`, so in
  `quartic_carry_set_infinite` the hypothesis `1 < Q` is what selects `Q`.
* The non-vacuity theorems `exists_plastic`, `exists_quartic` are compared.
-/

namespace PlasticCarry

open PlasticClock

/-- One step of the carry, for every base. -/
lemma carry_succ (β : ℝ) (K : ℕ) (x y : ℝ) :
    carry β (K + 1) x y =
      β * carry β K x y - (dig β x K + dig β y K - dig β (Int.fract (x + y)) K) := by
  rw [carry_tick, carry_tick, iter_succ, iter_succ, iter_succ]; ring

lemma carry_zero (β x y : ℝ) : carry β 0 x y = ⌊x + y⌋ := by
  simp only [carry_tick, Function.iterate_zero, id, Int.fract]; ring

/-- **Control: for `β = 2` the carry set is `{0, 1}`.** -/
theorem carrySet_two : carrySet 2 = {0, 1} := by
  ext c
  constructor
  · rintro ⟨K, x, y, hx0, hx1, hy0, hy1, rfl⟩
    have hint : ∀ K, ∃ n : ℤ, carry 2 K x y = n := by
      intro K
      induction K with
      | zero => exact ⟨_, carry_zero 2 x y⟩
      | succ K ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨2 * n - (dig 2 x K + dig 2 y K - dig 2 (Int.fract (x + y)) K), ?_⟩
        rw [carry_succ, hn]; push_cast; ring
    obtain ⟨n, hn⟩ := hint K
    obtain ⟨lo, hi⟩ := carry_range hx0 hx1 hy0 hy1 K
    rw [hn] at lo hi
    have lo' : -1 < n := by exact_mod_cast lo
    have hi' : n < 2 := by exact_mod_cast hi
    have : n = 0 ∨ n = 1 := by omega
    rcases this with e | e <;> simp [hn, e]
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp [carry_zero]⟩
    · refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [carry_zero]; norm_num

/-- Control: with `Q = 2` in place of `Q⁴ = Q + 1`, the carry set is finite. -/
theorem carrySet_two_finite : (carrySet 2).Finite := by
  rw [carrySet_two]; exact Set.toFinite _

/-- Control: `1 < ρ` is implied by `ρ³ = ρ + 1` over the reals. -/
theorem one_lt_of_cubic (ρ : ℝ) (h : ρ ^ 3 = ρ + 1) : 1 < ρ := by
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (ρ + 1), sq_nonneg (ρ - 1), sq_nonneg ρ, mul_self_nonneg (3 * ρ ^ 2 - 1)]

/-- Control: `x⁴ = x + 1` has a negative real root, excluded by `1 < Q`. -/
theorem exists_neg_quartic_root : ∃ t : ℝ, t ^ 4 = t + 1 ∧ t < 0 := by
  obtain ⟨t, ht, _, h2⟩ := QuarticEscape.exists_tau
  exact ⟨t, ht, by linarith⟩

end PlasticCarry
