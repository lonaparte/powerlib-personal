import theorem.ParametricResonance.ModalSixthExpandedShared3
import theorem.ParametricResonance.ModalSixthExpandedShared4

/-! # Block cores at sixth order: part 2 of the pump `b₆` as an expanded sum of path words

`ModalSixthOrder.resB6` states the sixth-order pump `b₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_q` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{qp} c₅(m)_p`, `X_{qq} c₅(m)_q`) and the stable row
(`X_{q·} c₅(m)_y`). This file is part 2 of that expansion: its contributions are those of `c₅(±1)`,
which `a₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared3`, `ModalSixthExpandedShared4` (4294 monomials, as
explicit polynomials in the critical entries, the critical unit `(jν)⁻¹` and path words).

* `resB6x2a`, `resB6x2b`, `resB6x2c`, `resB6x2d`, `resB6x2e`: the groups (definitions).
* `resB6x2a_eq`, `resB6x2b_eq`, `resB6x2c_eq`, `resB6x2d_eq`, `resB6x2e_eq`: each group is the sum
  of its contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared3`,
  `ModalSixthExpandedShared4`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋` (the groups with conjugated harmonics: `conj R(m) = R(−m)` and real modal
  matrices); an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resB6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`b₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `a₆`, `ModalSixthExpandedShared3`, `ModalSixthExpandedShared4`, produced
by a generator outside the library from the groups of this file as first expanded (symbolic
evaluation of the harmonic recursion with non-commuting path words, checked numerically against a
direct recursion, `|Y| = 3`, random real harmonic data) and checked exactly against them;
`ModalSixthOrder.resB6` (`theorem/ParametricResonance/ModalSixthExpandedShared3.lean`,
`theorem/ParametricResonance/ModalSixthExpandedShared4.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resB6x2a`, `resB6x2b`, `resB6x2c`, `resB6x2d`, `resB6x2e` — groups of monomials of `b₆`
  (definitions).
* `resB6x2a_eq`, `resB6x2b_eq`, `resB6x2c_eq`, `resB6x2d_eq`, `resB6x2e_eq` — each group is the sum
  of its contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resB6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedB2

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (resC3m1 resC3p1)
open ModalFifthHarmonicsNeg (resC4m1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthExpandedShared3
open ModalSixthExpandedShared4

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `b₆`**: the contributions listed in `resB6x2a_eq`, read off the expansion `c5m1s3`
that `ModalSixthExpandedShared3` shares with `a₆`. -/
def resB6x2a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5m1s3 (rowS C 1) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resB6x2a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x2a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x2a ν R C P M =
      rowS C 1 ⬝ᵥ (fun y => solveR ν R (-1) (M *ᵥ resC4p1 ν R C P M) (Sum.inr y)) := by
  rw [resB6x2a, c5m1s3_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x2b_eq`, read off the expansions
`c5m1p4`, `c5m1s4` that `ModalSixthExpandedShared4` shares with `a₆`. -/
def resB6x2b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(C iq ip * c5m1p4 ν R C P M) + -(c5m1s4 (rowS C 1) ν R C P M)

omit [DecidableEq Y] in
/-- **The group `resB6x2b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x2b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x2b ν R C P M =
      -(C iq ip * solveR ν R (-1) (C ip ip • resC4m1 ν R C P M) ip) + -(rowS C 1 ⬝ᵥ (fun y => solveR
      ν R (-1) (C ip ip • resC4m1 ν R C P M) (Sum.inr y))) := by
  rw [resB6x2b, c5m1p4_eq, c5m1s4_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x2c_eq`, read off the expansion `c5m1p5`
that `ModalSixthExpandedShared4` shares with `a₆`. -/
def resB6x2c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(C iq ip * c5m1p5 ν R C P M)

/-- **The group `resB6x2c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x2c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x2c ν R C P M =
      -(C iq ip * solveR ν R (-1) (M iq ip • cjS 1 (resC4p1 ν R C P M)) ip) := by
  rw [resB6x2c, c5m1p5_eq ν R C P M hR hC hP]

/-- **A group of `b₆`**: the contributions listed in `resB6x2d_eq`, read off the expansions
`c5m1s5`, `c5m1p6` that `ModalSixthExpandedShared4` shares with `a₆`. -/
def resB6x2d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5m1s5 (rowS C 1) ν R C P M) + -(C iq ip * c5m1p6 ν R C P M)

/-- **The group `resB6x2d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x2d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x2d ν R C P M =
      -(rowS C 1 ⬝ᵥ (fun y => solveR ν R (-1) (M iq ip • cjS 1 (resC4p1 ν R C P M)) (Sum.inr y))) +
      -(C iq ip * solveR ν R (-1) (resA2 ν R C P M • resC3m1 ν R C P M) ip) := by
  rw [resB6x2d, c5m1s5_eq (rowS C 1) ν R C P M hR hC hP, c5m1p6_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x2e_eq`, read off the expansions
`c5m1s6`, `c5m1p7`, `c5m1s7`, `c5m1p8` that `ModalSixthExpandedShared4` shares with `a₆`. -/
def resB6x2e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5m1s6 (rowS C 1) ν R C P M) + -(C iq ip * c5m1p7 ν R C P M) + -(c5m1s7 (rowS C 1) ν R C P M) +
    -(C iq ip * c5m1p8 ν R C P M)

/-- **The group `resB6x2e` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x2e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x2e ν R C P M =
      -(rowS C 1 ⬝ᵥ (fun y => solveR ν R (-1) (resA2 ν R C P M • resC3m1 ν R C P M) (Sum.inr y))) +
      -(C iq ip * solveR ν R (-1) (resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)) ip) + -(rowS C 1 ⬝ᵥ
      (fun y => solveR ν R (-1) (resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)) (Sum.inr y))) +
      -(C iq ip * solveR ν R (-1) (resA3 ν R C P M • resC2m1 ν R C P M) ip) := by
  rw [resB6x2e, c5m1s6_eq, c5m1p7_eq ν R C P M hR hC hP, c5m1s7_eq (rowS C 1) ν R C P M hR hC hP,
    c5m1p8_eq]

end powerlib.ParametricResonance.ModalSixthExpandedB2
