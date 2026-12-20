module

public import Mathlib
public import PlasticCarry.Converse

@[expose] public section

/-!
# The instance `Q` of the general converse

For `Q > 1` with `Q⁴ = Q + 1`: the minimal polynomial of `Q` over `ℚ` is `X⁴ - X - 1` (Selmer's
irreducibility, `Polynomial.X_pow_sub_X_sub_one_irreducible_rat`), and it has a complex root
`σ ≠ Q` with `‖σ‖ > 1`. Route: a second real root `q ∈ [-0.8, -0.7]` (intermediate value theorem);
then `x⁴ - x - 1 = (x - Q)(x - q)(x² + (Q + q) x + c)` with `c = Q² + Q q + q² = 1/(Q |q|) > 1`,
so one of the two roots of the quadratic factor has modulus `> 1`, and it is not `Q`.
`PlasticCarry.Converse.pisot_converse` then gives infinitely many carries.
-/

namespace PlasticCarry
namespace Converse

open Polynomial

/-- `minpoly ℚ Q = X⁴ - X - 1`. -/
theorem minpoly_quartic {Q : ℝ} (hQ : Q ^ 4 = Q + 1) :
    minpoly ℚ Q = (X ^ 4 - X - 1 : ℚ[X]) := by
  refine (minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_X_sub_one_irreducible_rat (by norm_num)) ?_ ?_).symm
  · simp [hQ]
  · monicity!

/-- A second real root of `x⁴ = x + 1`, in `[-0.8, -0.7]`. -/
theorem exists_neg_root : ∃ q : ℝ, q ^ 4 = q + 1 ∧ -(4 / 5 : ℝ) ≤ q ∧ q ≤ -(7 / 10 : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Set.Icc (-(4 / 5 : ℝ)) (-(7 / 10))) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) (-(7 / 10)))
      ((fun x : ℝ => x ^ 4 - x - 1) (-(4 / 5))) := by
    constructor <;> norm_num
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  exact ⟨q, by simp only at hq; linarith, hq0, hq1⟩

/-- `x⁴ = x + 1` has a complex root `σ ≠ Q` of modulus `> 1`, and it is a root of `minpoly ℚ Q`. -/
theorem quartic_conjugate {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    ∃ σ : ℂ, σ ∈ (minpoly ℚ Q).aroots ℂ ∧ σ ≠ (Q : ℂ) ∧ 1 < ‖σ‖ := by
  obtain ⟨q, hq, hq0, hq1⟩ := exists_neg_root
  have hQ54 : Q < 5 / 4 := by nlinarith [sq_nonneg (Q - 1), sq_nonneg Q]
  have hQq : Q ≠ q := by intro h; linarith
  set c : ℝ := Q ^ 2 + Q * q + q ^ 2 with hc_def
  -- `Q³ + q c = 1`
  have hsym : Q ^ 3 + q * c = 1 := by
    have h : (Q - q) * (Q ^ 3 + q * c - 1) = 0 := by rw [hc_def]; linear_combination hQ - hq
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hQq
    · linarith
  have hcprod : c * (Q * (-q)) = 1 := by linear_combination (-Q) * hsym + hQ
  have hm0 : 0 < Q * (-q) := by nlinarith
  have hm1 : Q * (-q) < 1 := by nlinarith
  have hc1 : 1 < c := by nlinarith
  -- a root of the quadratic factor
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
    (discrim (1 : ℂ) ((Q : ℂ) + q) (c : ℂ))
  obtain ⟨σ₁, hσ₁⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨s, hs⟩
  set σ₂ : ℂ := -((Q : ℂ) + q) - σ₁ with hσ₂_def
  have hσ₁' : σ₁ ^ 2 + ((Q : ℂ) + q) * σ₁ + c = 0 := by linear_combination hσ₁
  have hσ₂' : σ₂ ^ 2 + ((Q : ℂ) + q) * σ₂ + c = 0 := by rw [hσ₂_def]; linear_combination hσ₁'
  have hprod : σ₁ * σ₂ = c := by rw [hσ₂_def]; linear_combination -hσ₁'
  -- a root of the quadratic factor is a root of `x⁴ - x - 1` and is not `Q`
  have hQc : ((Q : ℂ)) ^ 4 = Q + 1 := by exact_mod_cast hQ
  have hsymc : ((Q : ℂ)) ^ 3 + q * c = 1 := by exact_mod_cast hsym
  have hcc : (c : ℂ) = (Q : ℂ) ^ 2 + Q * q + q ^ 2 := by rw [hc_def]; push_cast; ring
  have hroot : ∀ σ : ℂ, σ ^ 2 + ((Q : ℂ) + q) * σ + c = 0 →
      σ ∈ (minpoly ℚ Q).aroots ℂ ∧ σ ≠ (Q : ℂ) := by
    intro σ hσ
    refine ⟨?_, ?_⟩
    · rw [minpoly_quartic hQ, mem_aroots]
      refine ⟨X_pow_sub_X_sub_one_irreducible_rat (by norm_num) |>.ne_zero, ?_⟩
      simp only [map_sub, map_pow, aeval_X, map_one]
      rw [hcc] at hσ hsymc
      linear_combination (σ - Q) * (σ - q) * hσ + hQc + (σ - Q) * hsymc
    · intro h
      rw [h] at hσ
      have hreal : ((Q ^ 2 + (Q + q) * Q + c : ℝ) : ℂ) = 0 := by push_cast; exact hσ
      have hpos : (0 : ℝ) < Q ^ 2 + (Q + q) * Q + c := by
        rw [hc_def]; nlinarith [sq_nonneg (Q + q)]
      exact hpos.ne' (by exact_mod_cast hreal)
  -- one of the two roots has modulus `> 1`
  have hnorm : ‖σ₁‖ * ‖σ₂‖ = c := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  by_cases h : 1 < ‖σ₁‖
  · exact ⟨σ₁, (hroot σ₁ hσ₁').1, (hroot σ₁ hσ₁').2, h⟩
  · refine ⟨σ₂, (hroot σ₂ hσ₂').1, (hroot σ₂ hσ₂').2, ?_⟩
    rw [not_lt] at h
    by_contra h2
    rw [not_lt] at h2
    have : ‖σ₁‖ * ‖σ₂‖ ≤ 1 :=
      calc ‖σ₁‖ * ‖σ₂‖ ≤ 1 * 1 := mul_le_mul h h2 (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    linarith

/-- **The instance `Q`** of the general converse: for `Q > 1` with `Q⁴ = Q + 1`, the set of carries
is infinite. -/
theorem quartic_carry_set_infinite_of_converse (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    {d : ℝ | ∃ (K : ℕ) (x y : ℝ), x ∈ Set.Ico 0 1 ∧ y ∈ Set.Ico 0 1 ∧
      d = carry Q K x y}.Infinite := by
  obtain ⟨σ, hσ, hne, hσ1⟩ := quartic_conjugate hQ h1
  exact pisot_converse Q h1 σ hσ hne hσ1

end Converse
end PlasticCarry
