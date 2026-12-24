import theorem.ParametricResonance.ModalSixthExpandedShared3

/-! # Block cores at sixth order: part 1 of the pump `b₆` as an expanded sum of path words

`ModalSixthOrder.resB6` states the sixth-order pump `b₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_q` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{qp} c₅(m)_p`, `X_{qq} c₅(m)_q`) and the stable row
(`X_{q·} c₅(m)_y`). This file is part 1 of that expansion: its contributions are those of `c₅(±1)`,
which `a₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared3` (4704 monomials, as explicit polynomials in the
critical entries, the critical unit `(jν)⁻¹` and path words).

* `resB6x1a`, `resB6x1b`, `resB6x1c`, `resB6x1d`, `resB6x1e`: the groups (definitions).
* `resB6x1a_eq`, `resB6x1b_eq`, `resB6x1c_eq`, `resB6x1d_eq`, `resB6x1e_eq`: each group is the sum
  of its contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared3`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resB6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`b₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `a₆`, `ModalSixthExpandedShared3`, produced by a generator outside the
library from the groups of this file as first expanded (symbolic evaluation of the harmonic
recursion with non-commuting path words, checked numerically against a direct recursion, `|Y| = 3`,
random real harmonic data) and checked exactly against them; `ModalSixthOrder.resB6`
(`theorem/ParametricResonance/ModalSixthExpandedShared3.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resB6x1a`, `resB6x1b`, `resB6x1c`, `resB6x1d`, `resB6x1e` — groups of monomials of `b₆`
  (definitions).
* `resB6x1a_eq`, `resB6x1b_eq`, `resB6x1c_eq`, `resB6x1d_eq`, `resB6x1e_eq` — each group is the sum
  of its contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resB6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedB1

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthExpandedShared3

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `b₆`**: the contributions listed in `resB6x1a_eq`, read off the expansion `c5m1p1`
that `ModalSixthExpandedShared3` shares with `a₆`. -/
def resB6x1a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C iq ip * c5m1p1 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x1a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x1a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x1a ν R C P M =
      C iq ip * solveR ν R (-1) (C *ᵥ resC4m1 ν R C P M) ip := by
  rw [resB6x1a, c5m1p1_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x1b_eq`, read off the expansion `c5m1s1`
that `ModalSixthExpandedShared3` shares with `a₆`. -/
def resB6x1b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5m1s1 (rowS C 1) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x1b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x1b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x1b ν R C P M =
      rowS C 1 ⬝ᵥ (fun y => solveR ν R (-1) (C *ᵥ resC4m1 ν R C P M) (Sum.inr y)) := by
  rw [resB6x1b, c5m1s1_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x1c_eq`, read off the expansion `c5m1p2`
that `ModalSixthExpandedShared3` shares with `a₆`. -/
def resB6x1c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C iq ip * c5m1p2 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x1c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x1c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x1c ν R C P M =
      C iq ip * solveR ν R (-1) (P *ᵥ resC4m3 ν R C P M) ip := by
  rw [resB6x1c, c5m1p2_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x1d_eq`, read off the expansion `c5m1s2`
that `ModalSixthExpandedShared3` shares with `a₆`. -/
def resB6x1d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5m1s2 (rowS C 1) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x1d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x1d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x1d ν R C P M =
      rowS C 1 ⬝ᵥ (fun y => solveR ν R (-1) (P *ᵥ resC4m3 ν R C P M) (Sum.inr y)) := by
  rw [resB6x1d, c5m1s2_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x1e_eq`, read off the expansion `c5m1p3`
that `ModalSixthExpandedShared3` shares with `a₆`. -/
def resB6x1e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C iq ip * c5m1p3 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x1e` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x1e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x1e ν R C P M =
      C iq ip * solveR ν R (-1) (M *ᵥ resC4p1 ν R C P M) ip := by
  rw [resB6x1e, c5m1p3_eq]

end powerlib.ParametricResonance.ModalSixthExpandedB1
