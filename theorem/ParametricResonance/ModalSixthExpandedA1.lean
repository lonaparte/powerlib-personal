import theorem.ParametricResonance.ModalSixthExpandedShared1

/-! # Block cores at sixth order: part 1 of the shift `a₆` as an expanded sum of path words

`ModalSixthOrder.resA6` states the sixth-order shift `a₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_p` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{pp} c₅(m)_p`, `X_{pq} c₅(m)_q`) and the stable row
(`X_{p·} c₅(m)_y`). This file is part 1 of that expansion: its contributions are those of `c₅(±1)`,
which `b₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared1` (4037 monomials, as explicit polynomials in the
critical entries, the critical unit `(jν)⁻¹` and path words).

* `resA6x1a`, `resA6x1b`, `resA6x1c`, `resA6x1d`: the groups (definitions).
* `resA6x1a_eq`, `resA6x1b_eq`, `resA6x1c_eq`, `resA6x1d_eq`: each group is the sum of its
  contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared1`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resA6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `b₆`, `ModalSixthExpandedShared1`, produced by a generator outside the
library from the groups of this file as first expanded (symbolic evaluation of the harmonic
recursion with non-commuting path words, checked numerically against a direct recursion, `|Y| = 3`,
random real harmonic data) and checked exactly against them; `ModalSixthOrder.resA6`
(`theorem/ParametricResonance/ModalSixthExpandedShared1.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resA6x1a`, `resA6x1b`, `resA6x1c`, `resA6x1d` — groups of `a₆` (definitions).
* `resA6x1a_eq`, `resA6x1b_eq`, `resA6x1c_eq`, `resA6x1d_eq` — each group is the sum of its
  contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resA6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedA1

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFifthHarmonicsNeg (resC4m1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthExpandedShared1

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `a₆`**: the contributions listed in `resA6x1a_eq`, read off the expansion `c5p1q1`
that `ModalSixthExpandedShared1` shares with `b₆`. -/
def resA6x1a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C ip iq * c5p1q1 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x1a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x1a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x1a ν R C P M =
      C ip iq * solveR ν R 1 (C *ᵥ resC4p1 ν R C P M) iq := by
  rw [resA6x1a, c5p1q1_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x1b_eq`, read off the expansion `c5p1s1`
that `ModalSixthExpandedShared1` shares with `b₆`. -/
def resA6x1b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5p1s1 (rowS C 0) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x1b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x1b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x1b ν R C P M =
      rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (C *ᵥ resC4p1 ν R C P M) (Sum.inr y)) := by
  rw [resA6x1b, c5p1s1_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x1c_eq`, read off the expansion `c5p1q2`
that `ModalSixthExpandedShared1` shares with `b₆`. -/
def resA6x1c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C ip iq * c5p1q2 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x1c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x1c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x1c ν R C P M =
      C ip iq * solveR ν R 1 (P *ᵥ resC4m1 ν R C P M) iq := by
  rw [resA6x1c, c5p1q2_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x1d_eq`, read off the expansion `c5p1s2`
that `ModalSixthExpandedShared1` shares with `b₆`. -/
def resA6x1d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5p1s2 (rowS C 0) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x1d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x1d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x1d ν R C P M =
      rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (P *ᵥ resC4m1 ν R C P M) (Sum.inr y)) := by
  rw [resA6x1d, c5p1s2_eq]

end powerlib.ParametricResonance.ModalSixthExpandedA1
