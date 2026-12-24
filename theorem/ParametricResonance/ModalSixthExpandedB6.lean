import theorem.ParametricResonance.ModalSixthExpandedShared1

/-! # Block cores at sixth order: part 6 of the pump `b₆` as an expanded sum of path words

`ModalSixthOrder.resB6` states the sixth-order pump `b₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_q` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{qp} c₅(m)_p`, `X_{qq} c₅(m)_q`) and the stable row
(`X_{q·} c₅(m)_y`). This file is part 6 of that expansion: its contributions are those of `c₅(±1)`,
which `a₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared1` (4037 monomials, as explicit polynomials in the
critical entries, the critical unit `(jν)⁻¹` and path words).

* `resB6x6a`, `resB6x6b`, `resB6x6c`, `resB6x6d`: the groups (definitions).
* `resB6x6a_eq`, `resB6x6b_eq`, `resB6x6c_eq`, `resB6x6d_eq`: each group is the sum of its
  contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared1`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resB6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`b₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `a₆`, `ModalSixthExpandedShared1`, produced by a generator outside the
library from the groups of this file as first expanded (symbolic evaluation of the harmonic
recursion with non-commuting path words, checked numerically against a direct recursion, `|Y| = 3`,
random real harmonic data) and checked exactly against them; `ModalSixthOrder.resB6`
(`theorem/ParametricResonance/ModalSixthExpandedShared1.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resB6x6a`, `resB6x6b`, `resB6x6c`, `resB6x6d` — groups of `b₆` (definitions).
* `resB6x6a_eq`, `resB6x6b_eq`, `resB6x6c_eq`, `resB6x6d_eq` — each group is the sum of its
  contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resB6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedB6

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFifthHarmonicsNeg (resC4m1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthExpandedShared1

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `b₆`**: the contributions listed in `resB6x6a_eq`, read off the expansion `c5p1q1`
that `ModalSixthExpandedShared1` shares with `a₆`. -/
def resB6x6a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  M iq iq * c5p1q1 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x6a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x6a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x6a ν R C P M =
      M iq iq * solveR ν R 1 (C *ᵥ resC4p1 ν R C P M) iq := by
  rw [resB6x6a, c5p1q1_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x6b_eq`, read off the expansion `c5p1s1`
that `ModalSixthExpandedShared1` shares with `a₆`. -/
def resB6x6b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5p1s1 (rowS M 1) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x6b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x6b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x6b ν R C P M =
      rowS M 1 ⬝ᵥ (fun y => solveR ν R 1 (C *ᵥ resC4p1 ν R C P M) (Sum.inr y)) := by
  rw [resB6x6b, c5p1s1_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x6c_eq`, read off the expansion `c5p1q2`
that `ModalSixthExpandedShared1` shares with `a₆`. -/
def resB6x6c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  M iq iq * c5p1q2 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x6c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x6c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x6c ν R C P M =
      M iq iq * solveR ν R 1 (P *ᵥ resC4m1 ν R C P M) iq := by
  rw [resB6x6c, c5p1q2_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x6d_eq`, read off the expansion `c5p1s2`
that `ModalSixthExpandedShared1` shares with `a₆`. -/
def resB6x6d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5p1s2 (rowS M 1) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x6d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x6d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x6d ν R C P M =
      rowS M 1 ⬝ᵥ (fun y => solveR ν R 1 (P *ᵥ resC4m1 ν R C P M) (Sum.inr y)) := by
  rw [resB6x6d, c5p1s2_eq]

end powerlib.ParametricResonance.ModalSixthExpandedB6
