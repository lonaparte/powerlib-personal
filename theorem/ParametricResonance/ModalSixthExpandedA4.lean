import theorem.ParametricResonance.ModalSixthExpandedShared3
import theorem.ParametricResonance.ModalSixthExpandedShared4

/-! # Block cores at sixth order: part 4 of the shift `a₆` as an expanded sum of path words

`ModalSixthOrder.resA6` states the sixth-order shift `a₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_p` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{pp} c₅(m)_p`, `X_{pq} c₅(m)_q`) and the stable row
(`X_{p·} c₅(m)_y`). This file is part 4 of that expansion: its contributions are those of `c₅(±1)`,
which `b₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared3`, `ModalSixthExpandedShared4` (4915 monomials, as
explicit polynomials in the critical entries, the critical unit `(jν)⁻¹` and path words).

* `resA6x4a`, `resA6x4b`, `resA6x4c`, `resA6x4d`, `resA6x4e`: the groups (definitions).
* `resA6x4a_eq`, `resA6x4b_eq`, `resA6x4c_eq`, `resA6x4d_eq`, `resA6x4e_eq`: each group is the sum
  of its contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared3`,
  `ModalSixthExpandedShared4`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resA6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `b₆`, `ModalSixthExpandedShared3`, `ModalSixthExpandedShared4`, produced
by a generator outside the library from the groups of this file as first expanded (symbolic
evaluation of the harmonic recursion with non-commuting path words, checked numerically against a
direct recursion, `|Y| = 3`, random real harmonic data) and checked exactly against them;
`ModalSixthOrder.resA6` (`theorem/ParametricResonance/ModalSixthExpandedShared3.lean`,
`theorem/ParametricResonance/ModalSixthExpandedShared4.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resA6x4a`, `resA6x4b`, `resA6x4c`, `resA6x4d`, `resA6x4e` — groups of monomials of `a₆`
  (definitions).
* `resA6x4a_eq`, `resA6x4b_eq`, `resA6x4c_eq`, `resA6x4d_eq`, `resA6x4e_eq` — each group is the sum
  of its contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resA6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedA4

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthExpandedShared3
open ModalSixthExpandedShared4

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `a₆`**: the contributions listed in `resA6x4a_eq`, read off the expansion `c5m1p2`
that `ModalSixthExpandedShared3` shares with `b₆`. -/
def resA6x4a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  P ip ip * c5m1p2 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x4a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x4a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4a ν R C P M =
      P ip ip * solveR ν R (-1) (P *ᵥ resC4m3 ν R C P M) ip := by
  rw [resA6x4a, c5m1p2_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x4b_eq`, read off the expansion `c5m1s2`
that `ModalSixthExpandedShared3` shares with `b₆`. -/
def resA6x4b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5m1s2 (rowS P 0) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x4b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x4b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4b ν R C P M =
      rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (P *ᵥ resC4m3 ν R C P M) (Sum.inr y)) := by
  rw [resA6x4b, c5m1s2_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x4c_eq`, read off the expansion `c5m1p3`
that `ModalSixthExpandedShared3` shares with `b₆`. -/
def resA6x4c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  P ip ip * c5m1p3 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x4c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x4c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4c ν R C P M =
      P ip ip * solveR ν R (-1) (M *ᵥ resC4p1 ν R C P M) ip := by
  rw [resA6x4c, c5m1p3_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x4d_eq`, read off the expansion `c5m1s3`
that `ModalSixthExpandedShared3` shares with `b₆`. -/
def resA6x4d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5m1s3 (rowS P 0) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x4d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x4d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4d ν R C P M =
      rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (M *ᵥ resC4p1 ν R C P M) (Sum.inr y)) := by
  rw [resA6x4d, c5m1s3_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x4e_eq`, read off the expansions
`c5m1p4`, `c5m1s4` that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x4e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(P ip ip * c5m1p4 ν R C P M) + -(c5m1s4 (rowS P 0) ν R C P M)

omit [DecidableEq Y] in
/-- **The group `resA6x4e` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x4e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4e ν R C P M =
      -(P ip ip * solveR ν R (-1) (C ip ip • resC4m1 ν R C P M) ip) + -(rowS P 0 ⬝ᵥ (fun y => solveR
      ν R (-1) (C ip ip • resC4m1 ν R C P M) (Sum.inr y))) := by
  rw [resA6x4e, c5m1p4_eq, c5m1s4_eq]

end powerlib.ParametricResonance.ModalSixthExpandedA4
