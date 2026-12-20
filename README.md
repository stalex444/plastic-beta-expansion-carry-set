# The carries of the greedy β-transformation

For a real β > 1 let T x = βx − ⌊βx⌋ be the greedy β-transformation on [0, 1), and write
x ⊕ y = x + y mod 1. The tick is additive up to a carry:

  D_K(x, y) = T^K x + T^K y − T^K (x ⊕ y).

This repository proves, in Lean 4 with Mathlib, that the set of all carries, over every K ≥ 0 and every
pair of real numbers x, y ∈ [0, 1),

* is **infinite** whenever β has a conjugate σ ≠ β with |σ| > 1, and
* has **exactly 43 elements** for the plastic number ρ, the real root of x³ = x + 1 and the smallest
  Pisot number.

For a Pisot base the carry set is finite (Frougny 1992, credited below, not compared). So, for an
algebraic integer β > 1 with no conjugate on the unit circle, greedy carries are finite exactly when β is
a Pisot number, and for the smallest Pisot number the finite set is listed.

## 1. The compared statements (namespace `PlasticCarry`)

In Lean, T is `fun z => Int.fract (β * z)`, `carry β K x y` is D_K(x, y), and `carrySet β` is the set
of all carries. `Challenge.lean` carries these definitions and imports Mathlib only.

1. `pisot_converse`: if β > 1 is real and some complex root σ ≠ β of the minimal polynomial of β over ℚ
   has |σ| > 1, the carry set of β is infinite. There is no integrality, unit or degree hypothesis.
2. `plastic_carry_set`: for ρ³ = ρ + 1, the carry set is the set of the values a + bρ + cρ² of the 43
   integer triples listed in `plasticCarryTriples`, and it has exactly 43 elements.
3. `quartic_carry_set_infinite`: for Q, the real root > 1 of x⁴ = x + 1 (its complex conjugates have
   modulus about 1.0633), the carry set is infinite.
4. `exists_plastic`, 5. `exists_quartic`: non-vacuity, ρ and Q exist.

The 43 carries lie between −0.8946 and 1.8946. Each is 0, ±ρ^m or ±(ρ^m + ρ^n) with −13 ≤ m, n ≤ 2
(computed outside Lean, `sanity/automaton_output.txt`).

All five statements are about the **greedy** expansion, with digits ⌊β T^k x⌋. Over a redundant digit
set, every base with no conjugate on the unit circle, Q included, admits parallel addition with bounded
carry propagation (Frougny, Pelantová and Svobodová 2011), so statements 1 and 3 say nothing about
addition in such representations.

## 2. The proofs

**Carries are integers of the field.** With e_K the digit of x plus the digit of y minus the digit of
x ⊕ y, D_0 = ⌊x + y⌋ and D_{K+1} = βD_K − e_K. So every carry is an integer polynomial in β, for any
real x, y.

**Statement 2 (ρ).** In base ρ a digit 1 is followed by at least four digits 0 (the expansion of 1 is
10001). A state records, for each of x, y and x ⊕ y, the ticks since its last digit 1 (capped at 4), and
the carry as an integer triple; carries lie in (−1, 2). The automaton has 1,110 reachable states. The 280
with no infinite continuation are shown to die within six steps, so a real trajectory never meets them;
the 830 others carry 43 values. That is the upper bound. The lower bound is 43 explicit witnesses
(K ≤ 19). Both are certificates checked by `decide +kernel` (no `native_decide`), with integer bounds on
ρ at scale 10³⁰.

**Statement 1 (the converse).** If the carry set were finite, the values of the carry polynomials at σ
would be bounded (equal carries have equal images at σ, since the minimal polynomial divides their
difference). On the pairs (fract(k/β), 1/β), k < n, the images at σ telescope, and with |σ| > 1 and
digits between 0 and ⌊β⌋ the bound forces 1/σ = 1/β, which contradicts σ ≠ β. The argument is a finite
estimate; it needs no infinite series.

**Statement 3 (Q).** For x = y = 1/2, x ⊕ y = 0 is fixed by the tick, so D_K = 2 T^K(1/2). The orbit of
1/2 under the quartic tick is not eventually periodic (the author's entry on the quartic tick, whose
proof is carried here), so its values never repeat. Statement 3 is also the instance β = Q of statement 1
(proved, not compared).

## 3. Prior work and credits

* **Finiteness for Pisot bases (not compared).** Each carry is, up to sign, a state of Frougny's zero
  automaton, which is finite in a Pisot base (Frougny 1992; stated explicitly as Lemma 3.6 of Frougny and
  Steiner 2008). That finiteness is the theorem statement 1 is a converse of. It is neither compared nor
  proved here.
* **The known converses.** Berend and Frougny (1994) show that normalization is not finite-state for a
  non-Pisot base on alphabets containing {0, …, ⌊β⌋ + 1}; the zero-automaton theorems of Akiyama and
  Komornik (2013), Feng (2016) and Frougny and Pelantová (2018) concern all representations of zero.
  Statement 1 concerns only the carries of greedy pairs, a thin subset, and follows from none of them.
* **The last step of statement 1** (evaluating the conjugate identity next to 1/β) is the method of the
  new proof of Schmidt's theorems by Charlier, Cisternino and Kreczman (2024, §5). They derive their
  identity from rationality and periodicity; here it comes from bounded carries.
* **The escape argument** behind statement 3 is Akiyama's (2016, Lemma 2.1).
* **Not found.** The count 43, any carry set or addition automaton for ρ, and statements 1 and 3 as
  stated were searched for in papers, theses, OEIS, the Palomar registry and code repositories, and not
  found. Frougny 1992 and Berend–Frougny 1994 were known through quotations only.
* **The author's entries.** The β-transformation of ρ is that of the registered entry
  PALOMAR-2026-12-20-000061 (return times of 1/m), whose `PlasticClock/Basic.lean` is reused in
  `PlasticCarry/Tick.lean`.
* **Context.** In OpenAI's unrefereed preprint proving the extended Riemann hypothesis (2026, §14,
  (14.5) and (14.7)), a lift carry is copied once and charged log |𝒞| for the alphabet 𝒞 of its values:
  the size of a carry's value set is a quantity such an argument pays for.

## 4. Layout

* `Challenge.lean`: the five compared statements and the definitions they use; imports Mathlib only.
* `Solution.lean`: the same statements, proved.
* `PlasticCarry/Defs.lean`: the definitions, byte-identical with the block in `Challenge.lean`
  (`scripts/check_defs.sh`).
* `PlasticCarry/Tick.lean`: the tick, the coordinates in ℤ[ρ] and the digit rule, from the clock entry.
* `PlasticCarry/Data.lean`, `PlasticCarry/Check.lean`, `PlasticCarry/Main.lean`: statement 2 (the
  automaton data, the kernel certificates, the soundness argument).
* `PlasticCarry/Converse.lean`, `PlasticCarry/ConverseQuartic.lean`: statement 1 and its instance Q.
* `PlasticCarry/Quartic/`, `PlasticCarry/QuarticCarry.lean`: statement 3.
* `PlasticCarry/Controls.lean`, `PlasticCarry/ConverseControl.lean`: controls, not compared. For β = 2
  the carry set is {0, 1}; statement 1 is false without σ ≠ β; its hypotheses are satisfiable;
  1 < ρ follows from ρ³ = ρ + 1; x⁴ = x + 1 has a negative root, so 1 < Q selects Q.
* `Axioms.lean`: the axiom audit (`lake env lean Axioms.lean`).
* `scripts/gen_data.py`: generates `PlasticCarry/Data.lean`'s data from the automaton and
  `scripts/witnesses43.txt`, re-running every kernel check in exact integer arithmetic (outputs in
  `scripts/out/`).
* `sanity/automaton.py`, `sanity/quartic_half.py` with their outputs: independent checks outside Lean.
* `comparator.json`, `formalization.yaml`, `BUILD.txt`: the registry configuration, the metadata, and
  the build record with file hashes.

## 5. Build

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`lean-toolchain`,
`lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` builds `PlasticCarry`, `Challenge` and `Solution`; the warnings are the five placeholders
of `Challenge.lean`. The compared statements depend on the axioms `propext`, `Classical.choice` and
`Quot.sound` only. `BUILD.txt` records the build, the axioms and a local run of the registry's
Comparator.

## 6. Scope: the author's physical reading

The author's framework, Pisot Dimensional Theory, reads ρ and Q physically: multiplication by ρ is its
cubic tick of time, T is that tick read on [0, 1) (companion repository
[arithmetic-of-time](https://github.com/stalex444/arithmetic-of-time/tree/c48eb12817dd1d7ff3dc4d92306c7a4f249e6d7d)),
and the sign of log |σ| at the complex place, contraction or expansion, marks the boundary between the
classical and the quantum. On that reading the carry is the part of the clock that is not additive:
statement 2 says the plastic tick, on the classical side, carries exactly 43 values, and statements 1
and 3 say that a tick with a conjugate on the quantum side, Q among them, carries unboundedly many.
These are identifications of the framework, the same kind of statement as "the metric tensor is
spacetime geometry"; no theorem settles them, and no compared statement is a physical claim. The
mathematics stands regardless.

## 7. Authorship, production and licence

Stephanie Alexander. The Lean was developed with AI assistance (Anthropic Claude, in Claude Code) under
the author's direction. The prior-art check was made in AI-assisted sessions and checked by separate
audit passes; the builds and a local run of the registry's Comparator were made on the author's machine.
`formalization.yaml` (`automation`, `review`) gives the account.

Licence: MIT (`LICENSE`).

## References

* S. Akiyama, A family of non-sofic beta expansions, Ergodic Theory Dynam. Systems 36 (2016) 343–354,
  doi:10.1017/etds.2014.60.
* S. Akiyama, V. Komornik, Discrete spectra and Pisot numbers, J. Number Theory 133 (2013) 375–390,
  doi:10.1016/j.jnt.2012.07.015.
* D. Berend, C. Frougny, Computability by finite automata and Pisot bases, Math. Systems Theory 27 (1994)
  275–282, doi:10.1007/BF01578846.
* É. Charlier, C. Cisternino, S. Kreczman, On periodic alternate base expansions, J. Number Theory 254
  (2024) 184–198, doi:10.1016/j.jnt.2023.07.008.
* D.-J. Feng, On the topology of polynomials with bounded integer coefficients, J. Eur. Math. Soc. 18
  (2016) 181–193, doi:10.4171/JEMS/587.
* C. Frougny, Representations of numbers and finite automata, Math. Systems Theory 25 (1992) 37–60,
  doi:10.1007/BF01368783.
* C. Frougny, E. Pelantová, Two applications of the spectrum of numbers, Acta Math. Hungar. 156 (2018)
  391–407, doi:10.1007/s10474-018-0856-1.
* C. Frougny, E. Pelantová, M. Svobodová, Parallel addition in non-standard numeration systems, Theoret.
  Comput. Sci. 412 (2011) 5714–5727, doi:10.1016/j.tcs.2011.06.028.
* C. Frougny, W. Steiner, Minimal weight expansions in Pisot bases, J. Math. Cryptol. 2 (2008) 365–392,
  doi:10.1515/JMC.2008.017.
* W. Parry, On the β-expansions of real numbers, Acta Math. Acad. Sci. Hungar. 11 (1960) 401–416,
  doi:10.1007/BF02020954.
* A. Rényi, Representations for real numbers and their ergodic properties, Acta Math. Acad. Sci. Hungar.
  8 (1957) 477–493, doi:10.1007/BF02020331.
* S. Alexander, The return time of 1/m under the beta-transformation of the plastic number is the order
  of the plastic number modulo m, for every m ≥ 2, Palomar registry PALOMAR-2026-12-20-000061.
* S. Alexander, The greedy expansion of 1/m in base Q, the real root of x⁴ = x + 1, is never eventually
  periodic, github.com/stalex444/quartic-beta-expansion-never-periodic (Palomar entry pending).
* OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, preprint, 11 December 2026,
  github.com/openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
  `preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026`.
