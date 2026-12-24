import theorem.ParametricResonance.ModalSixthExpandedShared2

/-! # Block cores at sixth order: part 8 of the pump `b₆` as an expanded sum of path words

`ModalSixthOrder.resB6` states the sixth-order pump `b₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_q` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{qp} c₅(m)_p`, `X_{qq} c₅(m)_q`) and the stable row
(`X_{q·} c₅(m)_y`). This file is part 8 of that expansion: its contributions are those of `c₅(±1)`,
which `a₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared2` (3093 monomials, as explicit polynomials in the
critical entries, the critical unit `(jν)⁻¹` and path words).

* `resB6x8a`, `resB6x8b`, `resB6x8c`, `resB6x8d`: the groups (definitions).
* `resB6x8a_eq`, `resB6x8b_eq`, `resB6x8c_eq`, `resB6x8d_eq`: each group is the sum of its
  contributions (proof: the shared identities `…_eq` of `ModalSixthExpandedShared2`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋` (the groups with conjugated harmonics: `conj R(m) = R(−m)` and real modal
  matrices); an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resB6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`b₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `a₆`, `ModalSixthExpandedShared2`, produced by a generator outside the
library from the groups of this file as first expanded (symbolic evaluation of the harmonic
recursion with non-commuting path words, checked numerically against a direct recursion, `|Y| = 3`,
random real harmonic data) and checked exactly against them; `ModalSixthOrder.resB6`
(`theorem/ParametricResonance/ModalSixthExpandedShared2.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resB6x8a`, `resB6x8b`, `resB6x8c`, `resB6x8d` — groups of `b₆` (definitions).
* `resB6x8a_eq`, `resB6x8b_eq`, `resB6x8c_eq`, `resB6x8d_eq` — each group is the sum of its
  contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resB6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedB8

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (resA4 resB4 resC3m1 resC3p1)
open ModalSixthOrder
open ModalSixthExpandedShared2

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `b₆`**: the contributions listed in `resB6x8a_eq`, read off the expansions
`c5p1s6`, `c5p1q7`, `c5p1s7` that `ModalSixthExpandedShared2` shares with `a₆`. -/
def resB6x8a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5p1s6 (rowS M 1) ν R C P M) + -(M iq iq * c5p1q7 ν R C P M) + -(c5p1s7 (rowS M 1) ν R C P M)

/-- **The group `resB6x8a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x8a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x8a ν R C P M =
      -(rowS M 1 ⬝ᵥ (fun y => solveR ν R 1 (resA2 ν R C P M • resC3p1 ν R C P M) (Sum.inr y))) +
      -(M iq iq * solveR ν R 1 (resB2 ν R C P M • cjS 1 (resC3m1 ν R C P M)) iq) + -(rowS M 1 ⬝ᵥ
      (fun y => solveR ν R 1 (resB2 ν R C P M • cjS 1 (resC3m1 ν R C P M)) (Sum.inr y))) := by
  rw [resB6x8a, c5p1s6_eq, c5p1q7_eq ν R C P M hR hC hP, c5p1s7_eq (rowS M 1) ν R C P M hR hC hP]

/-- **A group of `b₆`**: the contributions listed in `resB6x8b_eq`, read off the expansions
`c5p1q8`, `c5p1s8`, `c5p1q9` that `ModalSixthExpandedShared2` shares with `a₆`. -/
def resB6x8b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(M iq iq * c5p1q8 ν R C P M) + -(c5p1s8 (rowS M 1) ν R C P M) + -(M iq iq * c5p1q9 ν R C P M)

/-- **The group `resB6x8b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x8b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x8b ν R C P M =
      -(M iq iq * solveR ν R 1 (resA3 ν R C P M • resC2p1 ν R C P M) iq) + -(rowS M 1 ⬝ᵥ (fun y =>
      solveR ν R 1 (resA3 ν R C P M • resC2p1 ν R C P M) (Sum.inr y))) + -(M iq iq * solveR ν R 1
      (resB3 ν R C P M • cjS 1 (resC2m1 ν R C P M)) iq) := by
  rw [resB6x8b, c5p1q8_eq, c5p1s8_eq, c5p1q9_eq ν R C P M hR hC hP]

/-- **A group of `b₆`**: the contributions listed in `resB6x8c_eq`, read off the expansions
`c5p1s9`, `c5p1q10`, `c5p1s10` that `ModalSixthExpandedShared2` shares with `a₆`. -/
def resB6x8c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5p1s9 (rowS M 1) ν R C P M) + -(M iq iq * c5p1q10 ν R C P M) + -(c5p1s10 (rowS M 1) ν R C P M)

/-- **The group `resB6x8c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x8c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x8c ν R C P M =
      -(rowS M 1 ⬝ᵥ (fun y => solveR ν R 1 (resB3 ν R C P M • cjS 1 (resC2m1 ν R C P M)) (Sum.inr
      y))) + -(M iq iq * solveR ν R 1 (resA4 ν R C P M • resC1p1 ν R C P M) iq) + -(rowS M 1 ⬝ᵥ (fun
      y => solveR ν R 1 (resA4 ν R C P M • resC1p1 ν R C P M) (Sum.inr y))) := by
  rw [resB6x8c, c5p1s9_eq (rowS M 1) ν R C P M hR hC hP, c5p1q10_eq, c5p1s10_eq]

/-- **A group of `b₆`**: the contributions listed in `resB6x8d_eq`, read off the expansions
`c5p1q11`, `c5p1s11` that `ModalSixthExpandedShared2` shares with `a₆`. -/
def resB6x8d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(M iq iq * c5p1q11 ν R C P M) + -(c5p1s11 (rowS M 1) ν R C P M)

/-- **The group `resB6x8d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_q` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resB6x8d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6x8d ν R C P M =
      -(M iq iq * solveR ν R 1 (resB4 ν R C P M • cjS 1 (resC1m1 ν R C P M)) iq) + -(rowS M 1 ⬝ᵥ
      (fun y => solveR ν R 1 (resB4 ν R C P M • cjS 1 (resC1m1 ν R C P M)) (Sum.inr y))) := by
  rw [resB6x8d, c5p1q11_eq ν R C P M hR hP, c5p1s11_eq (rowS M 1) ν R C P M hR hP]

end powerlib.ParametricResonance.ModalSixthExpandedB8
