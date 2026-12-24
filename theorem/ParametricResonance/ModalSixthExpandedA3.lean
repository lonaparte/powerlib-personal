import theorem.ParametricResonance.ModalSixthExpandedShared2
import theorem.ParametricResonance.ModalSixthExpandedShared3

/-! # Block cores at sixth order: part 3 of the shift `a₆` as an expanded sum of path words

`ModalSixthOrder.resA6` states the sixth-order shift `a₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_p` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{pp} c₅(m)_p`, `X_{pq} c₅(m)_q`) and the stable row
(`X_{p·} c₅(m)_y`). This file is part 3 of that expansion: its contributions are those of `c₅(±1)`,
which `b₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared2`, `ModalSixthExpandedShared3` (4917 monomials, as
explicit polynomials in the critical entries, the critical unit `(jν)⁻¹` and path words).

* `resA6x3a`, `resA6x3b`, `resA6x3c`, `resA6x3d`, `resA6x3e`, `resA6x3f`: the groups (definitions).
* `resA6x3a_eq`, `resA6x3b_eq`, `resA6x3c_eq`, `resA6x3d_eq`, `resA6x3e_eq`, `resA6x3f_eq`: each
  group is the sum of its contributions (proof: the shared identities `…_eq` of
  `ModalSixthExpandedShared2`, `ModalSixthExpandedShared3`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋` (the groups with conjugated harmonics: `conj R(m) = R(−m)` and real modal
  matrices); an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resA6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `b₆`, `ModalSixthExpandedShared2`, `ModalSixthExpandedShared3`, produced
by a generator outside the library from the groups of this file as first expanded (symbolic
evaluation of the harmonic recursion with non-commuting path words, checked numerically against a
direct recursion, `|Y| = 3`, random real harmonic data) and checked exactly against them;
`ModalSixthOrder.resA6` (`theorem/ParametricResonance/ModalSixthExpandedShared2.lean`,
`theorem/ParametricResonance/ModalSixthExpandedShared3.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resA6x3a`, `resA6x3b`, `resA6x3c`, `resA6x3d`, `resA6x3e`, `resA6x3f` — groups of `a₆`
  (definitions).
* `resA6x3a_eq`, `resA6x3b_eq`, `resA6x3c_eq`, `resA6x3d_eq`, `resA6x3e_eq`, `resA6x3f_eq` — each
  group is the sum of its contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resA6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedA3

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (resA4 resB4 resC3m1 resC3p1)
open ModalFifthHarmonicsNeg (resC4m1)
open ModalSixthOrder
open ModalSixthExpandedShared2
open ModalSixthExpandedShared3

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `a₆`**: the contributions listed in `resA6x3a_eq`, read off the expansions
`c5p1s6`, `c5p1q7`, `c5p1s7` that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x3a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5p1s6 (rowS C 0) ν R C P M) + -(C ip iq * c5p1q7 ν R C P M) + -(c5p1s7 (rowS C 0) ν R C P M)

/-- **The group `resA6x3a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x3a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x3a ν R C P M =
      -(rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (resA2 ν R C P M • resC3p1 ν R C P M) (Sum.inr y))) +
      -(C ip iq * solveR ν R 1 (resB2 ν R C P M • cjS 1 (resC3m1 ν R C P M)) iq) + -(rowS C 0 ⬝ᵥ
      (fun y => solveR ν R 1 (resB2 ν R C P M • cjS 1 (resC3m1 ν R C P M)) (Sum.inr y))) := by
  rw [resA6x3a, c5p1s6_eq, c5p1q7_eq ν R C P M hR hC hP, c5p1s7_eq (rowS C 0) ν R C P M hR hC hP]

/-- **A group of `a₆`**: the contributions listed in `resA6x3b_eq`, read off the expansions
`c5p1q8`, `c5p1s8`, `c5p1q9` that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x3b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(C ip iq * c5p1q8 ν R C P M) + -(c5p1s8 (rowS C 0) ν R C P M) + -(C ip iq * c5p1q9 ν R C P M)

/-- **The group `resA6x3b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x3b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x3b ν R C P M =
      -(C ip iq * solveR ν R 1 (resA3 ν R C P M • resC2p1 ν R C P M) iq) + -(rowS C 0 ⬝ᵥ (fun y =>
      solveR ν R 1 (resA3 ν R C P M • resC2p1 ν R C P M) (Sum.inr y))) + -(C ip iq * solveR ν R 1
      (resB3 ν R C P M • cjS 1 (resC2m1 ν R C P M)) iq) := by
  rw [resA6x3b, c5p1q8_eq, c5p1s8_eq, c5p1q9_eq ν R C P M hR hC hP]

/-- **A group of `a₆`**: the contributions listed in `resA6x3c_eq`, read off the expansions
`c5p1s9`, `c5p1q10`, `c5p1s10` that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x3c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5p1s9 (rowS C 0) ν R C P M) + -(C ip iq * c5p1q10 ν R C P M) + -(c5p1s10 (rowS C 0) ν R C P M)

/-- **The group `resA6x3c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x3c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x3c ν R C P M =
      -(rowS C 0 ⬝ᵥ (fun y => solveR ν R 1 (resB3 ν R C P M • cjS 1 (resC2m1 ν R C P M)) (Sum.inr
      y))) + -(C ip iq * solveR ν R 1 (resA4 ν R C P M • resC1p1 ν R C P M) iq) + -(rowS C 0 ⬝ᵥ (fun
      y => solveR ν R 1 (resA4 ν R C P M • resC1p1 ν R C P M) (Sum.inr y))) := by
  rw [resA6x3c, c5p1s9_eq (rowS C 0) ν R C P M hR hC hP, c5p1q10_eq, c5p1s10_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x3d_eq`, read off the expansions
`c5p1q11`, `c5p1s11` that `ModalSixthExpandedShared2` shares with `b₆`. -/
def resA6x3d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(C ip iq * c5p1q11 ν R C P M) + -(c5p1s11 (rowS C 0) ν R C P M)

/-- **The group `resA6x3d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x3d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x3d ν R C P M =
      -(C ip iq * solveR ν R 1 (resB4 ν R C P M • cjS 1 (resC1m1 ν R C P M)) iq) + -(rowS C 0 ⬝ᵥ
      (fun y => solveR ν R 1 (resB4 ν R C P M • cjS 1 (resC1m1 ν R C P M)) (Sum.inr y))) := by
  rw [resA6x3d, c5p1q11_eq ν R C P M hR hP, c5p1s11_eq (rowS C 0) ν R C P M hR hP]

/-- **A group of `a₆`**: the contributions listed in `resA6x3e_eq`, read off the expansion `c5m1p1`
that `ModalSixthExpandedShared3` shares with `b₆`. -/
def resA6x3e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  P ip ip * c5m1p1 ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x3e` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x3e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x3e ν R C P M =
      P ip ip * solveR ν R (-1) (C *ᵥ resC4m1 ν R C P M) ip := by
  rw [resA6x3e, c5m1p1_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x3f_eq`, read off the expansion `c5m1s1`
that `ModalSixthExpandedShared3` shares with `b₆`. -/
def resA6x3f (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  c5m1s1 (rowS P 0) ν R C P M

omit [DecidableEq Y] in
/-- **The group `resA6x3f` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x3f_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x3f ν R C P M =
      rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (C *ᵥ resC4m1 ν R C P M) (Sum.inr y)) := by
  rw [resA6x3f, c5m1s1_eq]

end powerlib.ParametricResonance.ModalSixthExpandedA3
