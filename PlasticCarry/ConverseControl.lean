module

public import Mathlib
public import PlasticCarry.ConverseQuartic

@[expose] public section

/-!
# Vacuity control for the general converse

* Non-vacuity: the hypotheses of `pisot_converse` are met (`β = Q`, by `quartic_conjugate`).
* Deleting `hne : σ ≠ β` breaks the statement: for `β = 2`, `σ = 2` is a root of `minpoly ℚ 2`
  with `‖σ‖ > 1`, but every carry is an integer in `(-1, 2)`, so the carry set is finite.
-/

namespace PlasticCarry
namespace Converse

open Polynomial

/-- Non-vacuity: some `β, σ` satisfy every hypothesis of `pisot_converse`. -/
theorem pisot_converse_hyps_satisfiable :
    ∃ (β : ℝ) (σ : ℂ), 1 < β ∧ σ ∈ (minpoly ℚ β).aroots ℂ ∧ σ ≠ (β : ℂ) ∧ 1 < ‖σ‖ := by
  obtain ⟨Q, hQ, h1⟩ : ∃ Q : ℝ, Q ^ 4 = Q + 1 ∧ 1 < Q := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Set.Icc 1 2) := by fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) 1)
        ((fun x : ℝ => x ^ 4 - x - 1) 2) := by constructor <;> norm_num
    obtain ⟨Q, ⟨hQ0, _⟩, hQ⟩ := intermediate_value_Icc (by norm_num) hcont hmem
    simp only at hQ
    refine ⟨Q, by linarith, lt_of_le_of_ne hQ0 ?_⟩
    rintro rfl; norm_num at hQ
  obtain ⟨σ, hσ, hne, hσ1⟩ := quartic_conjugate hQ h1
  exact ⟨Q, σ, h1, hσ, hne, hσ1⟩

theorem aeval_two_digitPoly_int (t : ℝ) (K : ℕ) :
    ∃ m : ℤ, aeval (2 : ℝ) (digitPoly 2 t K) = m := by
  induction K with
  | zero => exact ⟨0, by simp [digitPoly]⟩
  | succ K ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨2 * m + digit 2 t K, by rw [aeval_digitPoly_succ, hm]; push_cast; ring⟩

/-- For `β = 2` every carry is `0` or `1`. -/
theorem carrySet_two_subset : carrySet 2 ⊆ {0, 1} := by
  rintro d ⟨K, x, y, hx0, hx1, hy0, hy1, rfl⟩
  -- integrality
  obtain ⟨m, hm⟩ : ∃ m : ℤ, carry 2 K x y = m := by
    obtain ⟨a, ha⟩ := aeval_two_digitPoly_int x K
    obtain ⟨b, hb⟩ := aeval_two_digitPoly_int y K
    obtain ⟨c, hc⟩ := aeval_two_digitPoly_int (Int.fract (x + y)) K
    refine ⟨⌊x + y⌋ * 2 ^ K - a - b + c, ?_⟩
    rw [carry_eq_aeval]
    unfold carryPoly
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, ha, hb, hc]
    push_cast; ring
  -- range
  have hs0 : 0 ≤ Int.fract (x + y) := Int.fract_nonneg _
  have hs1 : Int.fract (x + y) < 1 := Int.fract_lt_one _
  have hX := iterate_mem (β := 2) hx0 hx1 K
  have hY := iterate_mem (β := 2) hy0 hy1 K
  have hS := iterate_mem (β := 2) hs0 hs1 K
  have hlo : (-1 : ℝ) < carry 2 K x y := by rw [carry_eq_betaTick]; linarith [hX.1, hY.1, hS.2]
  have hhi : carry 2 K x y < 2 := by rw [carry_eq_betaTick]; linarith [hX.2, hY.2, hS.1]
  rw [hm] at hlo hhi ⊢
  have h1 : -1 < m := by exact_mod_cast hlo
  have h2 : m < 2 := by exact_mod_cast hhi
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- Deleting `hne` breaks the converse: the statement without `σ ≠ β` is false (`β = σ = 2`). -/
theorem pisot_converse_needs_hne :
    ¬ ∀ (β : ℝ) (σ : ℂ), 1 < β → σ ∈ (minpoly ℚ β).aroots ℂ → 1 < ‖σ‖ →
      (carrySet β).Infinite := by
  intro h
  have hmin : minpoly ℚ (2 : ℝ) = X - C 2 := by
    have := minpoly.eq_X_sub_C ℝ (2 : ℚ)
    simpa using this
  have hroot : (2 : ℂ) ∈ (minpoly ℚ (2 : ℝ)).aroots ℂ := by
    rw [hmin, mem_aroots]
    exact ⟨X_sub_C_ne_zero 2, by simp⟩
  have hinf := h 2 2 (by norm_num) hroot (by simp)
  exact hinf (((Set.finite_singleton 1).insert 0).subset carrySet_two_subset)

end Converse
end PlasticCarry
