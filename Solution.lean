module

public import Mathlib
public import PlasticCarry.Main
public import PlasticCarry.Converse

@[expose] public section

/-!
# Proofs of the compared statements

The statements are those of `Challenge.lean`, word for word; the definitions are those of
`PlasticCarry/Defs.lean`, which `Challenge.lean` carries byte-identically. The proofs:
`PlasticCarry.Main` (the 43 carries: kernel-checked automaton and witnesses, `PlasticCarry.Check`),
`PlasticCarry.QuarticCarry` (the quartic case, from the never-returns lemma for `1/2`) and
`PlasticCarry.Converse` (the converse, by a finite telescoping estimate at the conjugate `σ`).
-/

namespace PlasticCarry

/-- **The converse.** If `β > 1` has a conjugate `σ ≠ β` over `ℚ` with `|σ| > 1`,
the set of carries of the greedy β-transformation is infinite. -/
theorem pisot_converse (β : ℝ) (hβ : 1 < β) (σ : ℂ) (hσ : σ ∈ (minpoly ℚ β).aroots ℂ)
    (hne : σ ≠ (β : ℂ)) (hσ1 : 1 < ‖σ‖) :
    {d : ℝ | ∃ (K : ℕ) (x y : ℝ), x ∈ Set.Ico 0 1 ∧ y ∈ Set.Ico 0 1 ∧ d = carry β K x y}.Infinite :=
  PlasticCarry.Converse.pisot_converse β hβ σ hσ hne hσ1

/-- **The 43 carries of the plastic number.** The set of all carries of the greedy
β-transformation of `ρ` is the set of the values `a + b ρ + c ρ²` of the triples in
`plasticCarryTriples`, and it has exactly 43 elements. -/
theorem plastic_carry_set (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    carrySet ρ =
        (fun t : ℤ × ℤ × ℤ => (t.1 : ℝ) + t.2.1 * ρ + t.2.2 * ρ ^ 2) '' {t | t ∈ plasticCarryTriples} ∧
      (carrySet ρ).ncard = 43 :=
  plastic_carry_set_aux ρ hρ h1

/-- **Infinitely many carries for `Q`.** For the real root `Q > 1` of `x⁴ = x + 1`, the set of all
carries of the greedy β-transformation is infinite. -/
theorem quartic_carry_set_infinite (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    (carrySet Q).Infinite :=
  quartic_carry_set_infinite_aux Q hQ h1

/-- Non-vacuity: the hypotheses `ρ³ = ρ + 1` and `1 < ρ` are met by a real number. -/
theorem exists_plastic : ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ 1 < ρ := PlasticClock.exists_rho

/-- Non-vacuity: the hypotheses `Q⁴ = Q + 1` and `1 < Q` are met by a real number. -/
theorem exists_quartic : ∃ Q : ℝ, Q ^ 4 = Q + 1 ∧ 1 < Q := QuarticEscape.exists_Q

end PlasticCarry
