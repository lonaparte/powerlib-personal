import theorem.ParametricResonance.ModalSixthExpandedShared1
import theorem.ParametricResonance.ModalSixthExpandedShared2

/-! # Block cores at sixth order: part 2 of the shift `a₆` as an expanded sum of path words

`ModalSixthOrder.resA6` states the sixth-order shift `a₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_p` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{pp} c₅(m)_p`, `X_{pq} c₅(m)_q`) and the stable row
(`X_{p·} c₅(m)_y`). This file is part 2 of that expansion: its contributions are those of `c₅(±1)`,
which `b₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared1`, `ModalSixthExpandedShared2` (4786 monomials, as
explicit polynomials in the critical entries, the critical unit `(jν)⁻¹` and path words).

* `resA6x2a`, `resA6x2b`, `resA6x2c`, `resA6x2d`, `resA6x2e`: the groups (definitions).
* `resA6x2a_eq`, `resA6x2b_eq`, `resA6x2c_eq`, `resA6x2d_eq`, `resA6x2e_eq`: each group is the sum
  of its contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared1`,
  `ModalSixthExpandedShared2`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋` (the groups with conjugated harmonics: `conj R(m) = R(−m)` and real modal
  matrices); an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resA6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `b₆`, `ModalSixthExpandedShared1`, `ModalSixthExpandedShared2`, produced
by a generator outside the library from the groups of this file as first expanded (symbolic
evaluation of the harmonic recursion with non-commuting path words, checked numerically against a
direct recursion, `|Y| = 3`, random real harmonic data) and checked exactly against them;
`ModalSixthOrder.resA6` (`theorem/ParametricResonance/ModalSixthExpandedShared1.lean`,
`theorem/ParametricResonance/ModalSixthExpandedShared2.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resA6x2a`, `resA6x2b`, `resA6x2c`, `resA6x2d`, `resA6x2e` — groups of monomials of `a₆`
  (definitions).
* `resA6x2a_eq`, `resA6x2b_eq`, `resA6x2c_eq`, `resA6x2d_eq`, `resA6x2e_eq` — each group is the sum
  of its contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resA6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedA2

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (resC3p1)
open ModalFifthHarmonicsNeg (resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalSixthOrder
open ModalSixthExpandedShared1
open ModalSixthExpandedShared2

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `a₆`**: the contributions listed in `resA6x2a_eq`, read off the expansion `c5p1q3`
that `ModalSixthExpandedShared1` shares with `b₆`. -/
def resA6x2a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C ip iq * c5p1q3 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x2a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x2a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x2a ν R C P M =
      C ip iq * solveR ν R 1 (M *ᵥ resC4p3 ν R C P M) iq := by
  rw [resA6x2a, c5p1q3_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x2b_eq`, read off the expansion `c5p1s3`
that `ModalSixthExpandedShared1` shares with `b₆`. -/
def resA6x2b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5p1s3 (rowS C 0) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x2b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x2b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x2b ν R C P M =
      rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (M *ᵥ resC4p3 ν R C P M) (Sum.inr y)) := by
  rw [resA6x2b, c5p1s3_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x2c_eq`, read off the expansion `c5p1q4`
that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x2c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(C ip iq * c5p1q4 ν R C P M)

omit [DecidableEq Y] in
/-- **The group `resA6x2c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x2c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x2c ν R C P M =
      -(C ip iq * solveR ν R 1 (C ip ip • resC4p1 ν R C P M) iq) := by
  rw [resA6x2c, c5p1q4_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x2d_eq`, read off the expansions
`c5p1s4`, `c5p1q5` that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x2d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5p1s4 (rowS C 0) ν R C P M) + -(C ip iq * c5p1q5 ν R C P M)

/-- **The group `resA6x2d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x2d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x2d ν R C P M =
      -(rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (C ip ip • resC4p1 ν R C P M) (Sum.inr y))) + -(C ip iq *
      solveR ν R 1 (M iq ip • cjS 1 (resC4m1 ν R C P M)) iq) := by
  rw [resA6x2d, c5p1s4_eq, c5p1q5_eq ν R C P M hR hC hP]

/-- **A group of `a₆`**: the contributions listed in `resA6x2e_eq`, read off the expansions
`c5p1s5`, `c5p1q6` that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x2e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5p1s5 (rowS C 0) ν R C P M) + -(C ip iq * c5p1q6 ν R C P M)

/-- **The group `resA6x2e` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x2e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x2e ν R C P M =
      -(rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (M iq ip • cjS 1 (resC4m1 ν R C P M)) (Sum.inr y))) +
      -(C ip iq * solveR ν R 1 (resA2 ν R C P M • resC3p1 ν R C P M) iq) := by
  rw [resA6x2e, c5p1s5_eq (rowS C 0) ν R C P M hR hC hP, c5p1q6_eq]

end powerlib.ParametricResonance.ModalSixthExpandedA2
