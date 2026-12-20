module

public import PlasticCarry.Quartic.Checker
public import PlasticCarry.Defs

@[expose] public section

/-!
# Infinitely many carries for `Q` (`x⁴ = x + 1`)

The orbit of `1/2` under the quartic tick is not eventually periodic: this is the case `m = 2` of
`QuarticEscape.unit_fractions_not_eventually_periodic` (the quartic never-returns entry,
github.com/stalex444/quartic-beta-expansion-never-periodic), whose proof is carried here
(`PlasticCarry/Quartic/Basic.lean`, `PlasticCarry/Quartic/Checker.lean`, copied unchanged apart
from one import path, and the certificate for `m = 2` below, copied from its `Main.lean`).
The labels "Stage A", "Stage B" and "the stated window" in the copied files are the source
repository's.

For `x = y = 1/2` the sum `x ⊕ y = Int.fract 1 = 0` is a fixed point of the tick, so the carry after
`K` ticks is `2 T^K(1/2)`. Finitely many carries would make the orbit of `1/2` take finitely many
values, hence repeat, hence be eventually periodic.
-/

namespace QuarticEscape

/-- The kernel certificate for `m = 2` (the first entry of `cert_1` of the never-returns entry). -/
theorem cert_two : run (U / ((2 : ℕ) : ℤ)) (cdiv U (2 : ℕ)) (U / ((2 : ℕ) : ℤ)) 0 1 300 = true := by
  decide +kernel

section main
variable {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q)
include hQ h1

/-- `direct_escape` of the never-returns entry, with the certificate as a hypothesis. -/
theorem escape_of_cert (m : ℕ) (h2 : 2 ≤ m)
    (hcert : run (U / (m : ℤ)) (cdiv U m) (U / (m : ℤ)) 0 1 300 = true) :
    ∃ k, 243 / 100 < ‖ys Q (1 / (m : ℝ)) k‖ := by
  have hU := U_pos
  have hm : (0 : ℤ) < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) / m < 1 := by
    rw [div_lt_one hmR]; exact_mod_cast (show 1 < m by omega)
  have f1 := fl_mul_le U m hm
  have f2 := lt_fl_mul U m hm
  have c1 := le_cdiv_mul U m hm
  push_cast at f1 f2 c1
  refine run_sound hQ h1 (1 / (m : ℝ)) (by positivity) hm1 300 _ _ _ _ _ 0 (by norm_num)
    ?_ ?_ ?_ hcert
  · simp only [Function.iterate_zero, id]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hmR]; exact f1
  · simp only [Function.iterate_zero, id]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hmR]; exact c1
  · have e : ys Q (1 / (m : ℝ)) 0 - cen (U / (m : ℤ)) 0 =
        (((1 / (m : ℝ)) - ((U / (m : ℤ) : ℤ) : ℝ) / U : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ys, cen]
    rw [e, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hU, ← abs_mul, abs_of_pos hU]
    have e2 : ((1 / (m : ℝ)) - ((U / (m : ℤ) : ℤ) : ℝ) / U) * U =
        ((U : ℝ) - ((U / (m : ℤ) : ℤ) : ℝ) * m) / m := by
      field_simp
    rw [e2, abs_le]
    push_cast
    constructor
    · rw [le_div_iff₀ hmR]; linarith
    · rw [div_le_iff₀ hmR]; linarith

/-- **The orbit of `1/2` under the quartic tick is not eventually periodic** (the case `m = 2`). -/
theorem half_not_eventually_periodic :
    ¬ ∃ n p, 0 < p ∧ (fun x => Int.fract (Q * x))^[n + p] (1 / ((2 : ℕ) : ℝ)) =
      (fun x => Int.fract (Q * x))^[n] (1 / ((2 : ℕ) : ℝ)) := by
  have e : (((1 / ((2 : ℕ) : ℚ) : ℚ)) : ℝ) = 1 / ((2 : ℕ) : ℝ) := by push_cast; ring
  rw [← e]
  refine not_eventually_periodic_of_escape_fract hQ h1 _ ?_ ?_ ?_
  · rw [e]; norm_num
  · rw [e]; norm_num
  · rw [e]; exact escape_of_cert hQ h1 2 le_rfl cert_two

end main

end QuarticEscape

namespace PlasticCarry

/-- The greedy β-transformation (local name; `carry` writes it as a lambda). -/
noncomputable def fractTick (β x : ℝ) : ℝ := Int.fract (β * x)

/-- `0` is a fixed point of every tick. -/
lemma fractTick_iterate_zero (β : ℝ) (K : ℕ) : (fractTick β)^[K] 0 = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Function.iterate_succ_apply', ih, fractTick, mul_zero, Int.fract_zero]

/-- For `x = y = 1/2` the carry after `K` ticks is `2 T^K(1/2)`. -/
lemma carry_half (β : ℝ) (K : ℕ) : carry β K (1 / 2) (1 / 2) = 2 * (fractTick β)^[K] (1 / 2) := by
  have h : Int.fract ((1 : ℝ) / 2 + 1 / 2) = 0 := by norm_num
  show (fractTick β)^[K] (1 / 2) + (fractTick β)^[K] (1 / 2) -
      (fractTick β)^[K] (Int.fract ((1 : ℝ) / 2 + 1 / 2)) = _
  rw [h, fractTick_iterate_zero]; ring

/-- **Infinitely many carries for `Q`.** -/
theorem quartic_carry_set_infinite_aux (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    (carrySet Q).Infinite := by
  intro hfin
  have hmem : ∀ K : ℕ, 2 * (fractTick Q)^[K] (1 / 2) ∈ carrySet Q := fun K =>
    ⟨K, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, carry_half Q K⟩
  obtain ⟨i, j, hij, he⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  apply QuarticEscape.half_not_eventually_periodic hQ h1
  refine ⟨i, j - i, by omega, ?_⟩
  rw [show i + (j - i) = j by omega]
  have e2 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [e2]
  have : (fractTick Q)^[j] (1 / 2) = (fractTick Q)^[i] (1 / 2) := by linarith
  exact this

end PlasticCarry
