module

public import PlasticCarry.Data
public import PlasticCarry.Defs

@[expose] public section

/-!
# The kernel checks

* `autoCheck`: the labelled automaton is closed (every computed successor of a reachable state is
  reachable), every successor of a dead state of rank `d` is dead of rank `< d`, the two start
  states are reachable, and every live state carries one of the 43 triples.
* `witCheck`: each of the 43 witnesses runs its three orbits (`x`, `y`, `x ⊕ y`) inside `[0, 1)`
  with certified digits and ends on its carry triple.

Both are decided by `decide +kernel` (no `native_decide`). A successor is discarded only when its
value is certainly outside `(-1, 2)`, by the integer bounds `lbD ≤ Dn² · value ≤ ubD`; these are
exact on the integer triples `(-1, 0, 0)` and `(2, 0, 0)`, the only candidates on the boundary.
-/

namespace PlasticCarry

open PlasticClock

/-- Lower and upper bounds for one coefficient times a quantity in `[lo, hi]`. -/
def loT (v lo hi : ℤ) : ℤ := if 0 ≤ v then v * lo else v * hi
def hiT (v lo hi : ℤ) : ℤ := if 0 ≤ v then v * hi else v * lo

/-- `Dn² ·` (a lower bound for `a + b ρ + c ρ²`). -/
def lbD (t : Tri) : ℤ :=
  t.1 * Dn ^ 2 + loT t.2.1 (Ln * Dn) (Un * Dn) + loT t.2.2 (Ln ^ 2) (Un ^ 2)

/-- `Dn² ·` (an upper bound for `a + b ρ + c ρ²`). -/
def ubD (t : Tri) : ℤ :=
  t.1 * Dn ^ 2 + hiT t.2.1 (Ln * Dn) (Un * Dn) + hiT t.2.2 (Ln ^ 2) (Un ^ 2)

/-! ### The automaton -/

/-- A state: ticks since the last digit `1` of `x`, `y`, `x ⊕ y` (capped at 4), and the carry. -/
abbrev St := ℕ × ℕ × ℕ × Tri

def stepC (c : ℕ) (a : ℤ) : ℕ := if a = 1 then 0 else min (c + 1) 4

/-- The digits allowed after `c` ticks since the last `1`: a `1` needs four `0`s before it. -/
def allowed (c : ℕ) : List ℤ := if c = 4 then [0, 1] else [0]

/-- `false` only if the value is certainly outside `(-1, 2)`. -/
def keep (t : Tri) : Bool := decide (-Dn ^ 2 < ubD t) && decide (lbD t < 2 * Dn ^ 2)

def nextSt (s : St) (ax ay az : ℤ) : St :=
  (stepC s.1 ax, stepC s.2.1 ay, stepC s.2.2.1 az, mulρ s.2.2.2 - (ax + ay - az, 0, 0))

/-- `P` holds at every kept successor of `s`. -/
def succAll (P : St → Bool) (s : St) : Bool :=
  (allowed s.1).all fun ax => (allowed s.2.1).all fun ay => (allowed s.2.2.1).all fun az =>
    !keep (nextSt s ax ay az).2.2.2 || P (nextSt s ax ay az)

def keyOf (s : St) : ℕ := ((s.1 * 5 + s.2.1) * 5 + s.2.2.1) * 51 + vals50.idxOf s.2.2.2

def decodeK (k : ℕ) : St := (k / 51 / 25, k / 51 / 5 % 5, k / 51 % 5, vals50.getD (k % 51) (0, 0, 0))

def lab (k : ℕ) : ℕ := (TBL >>> (4 * k)) % 16

def keyCheck (k : ℕ) : Bool :=
  lab k == 0 ||
    (decide (k % 51 < 50) &&
      (if lab k = 1 then
        decide ((decodeK k).2.2.2 ∈ plasticCarryTriples) &&
          succAll (fun n => lab (keyOf n) != 0) (decodeK k)
      else
        succAll (fun n => decide (2 ≤ lab (keyOf n)) && decide (lab (keyOf n) < lab k))
          (decodeK k)))

def autoCheck : Bool :=
  (List.range 6375).all keyCheck && lab (keyOf (4, 4, 4, (0, 0, 0))) != 0 &&
    lab (keyOf (4, 4, 4, (1, 0, 0))) != 0

theorem auto_ok : autoCheck = true := by decide +kernel

/-! ### The witnesses -/

/-- The value lies in `[0, 1)`, certified. -/
def validW (t : Tri) : Bool := decide (0 ≤ lbD t) && decide (ubD t < Dn ^ 2)

/-- One tick on a triple: multiply by `ρ`, subtract the digit read off the lower bound. -/
def stepW (t : Tri) : Tri := let s := mulρ t; (s.1 - lbD s / Dn ^ 2, s.2.1, s.2.2)

/-- `n` ticks, every point certified in `[0, 1)`. -/
def runOK : ℕ → Tri → Bool
  | 0, t => validW t
  | n + 1, t => validW t && runOK n (stepW t)

def witOK (w : Tri × Tri × ℤ × ℕ × Tri) : Bool :=
  let x := w.1
  let y := w.2.1
  let f := w.2.2.1
  let K := w.2.2.2.1
  let D := w.2.2.2.2
  let s := x + y - (f, 0, 0)
  runOK K x && runOK K y && runOK K s &&
    decide (stepW^[K] x + stepW^[K] y - stepW^[K] s = D)

def witCheck : Bool :=
  witnesses.all witOK && plasticCarryTriples.all fun t => witnesses.any fun w => decide (w.2.2.2.2 = t)

theorem wit_ok : witCheck = true := by decide +kernel

end PlasticCarry
