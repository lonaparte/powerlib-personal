import theorem.ParametricResonance.ModalSixthExpandedShared4

/-! # Block cores at sixth order: part 5 of the shift `a₆` as an expanded sum of path words

`ModalSixthOrder.resA6` states the sixth-order shift `a₆` of a block core in resolvent form as the
pair projection `(X c₅(m))_p` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand sides,
each split into the critical rows (`X_{pp} c₅(m)_p`, `X_{pq} c₅(m)_q`) and the stable row
(`X_{p·} c₅(m)_y`). This file is part 5 of that expansion: its contributions are those of `c₅(±1)`,
which `b₆` reads as well, so each group is a critical entry times, or a row vector in, the
expansions shared in `ModalSixthExpandedShared4` (4444 monomials, as explicit polynomials in the
critical entries, the critical unit `(jν)⁻¹` and path words).

* `resA6x5a`, `resA6x5b`, `resA6x5c`, `resA6x5d`, `resA6x5e`, `resA6x5f`: the groups (definitions).
* `resA6x5a_eq`, `resA6x5b_eq`, `resA6x5c_eq`, `resA6x5d_eq`, `resA6x5e_eq`, `resA6x5f_eq`: each
  group is the sum of its contributions (proof: the shared identities `…_eq` of
  `ModalSixthExpandedShared4`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal matrices
  `C`, `A₊`, `A₋` (the groups with conjugated harmonics: `conj R(m) = R(−m)` and real modal
  matrices); an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resA6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); the expansions of the `c₅(±1)`
contributions shared with `b₆`, `ModalSixthExpandedShared4`, produced by a generator outside the
library from the groups of this file as first expanded (symbolic evaluation of the harmonic
recursion with non-commuting path words, checked numerically against a direct recursion, `|Y| = 3`,
random real harmonic data) and checked exactly against them; `ModalSixthOrder.resA6`
(`theorem/ParametricResonance/ModalSixthExpandedShared4.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`).

Results.
* `resA6x5a`, `resA6x5b`, `resA6x5c`, `resA6x5d`, `resA6x5e`, `resA6x5f` — groups of `a₆`
  (definitions).
* `resA6x5a_eq`, `resA6x5b_eq`, `resA6x5c_eq`, `resA6x5d_eq`, `resA6x5e_eq`, `resA6x5f_eq` — each
  group is the sum of its contributions.

Corrections.
None: a regrouping of the expansion of `ModalSixthOrder.resA6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedA5

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (resA4 resB4 resC3m1 resC3p1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthExpandedShared4

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A group of `a₆`**: the contributions listed in `resA6x5a_eq`, read off the expansion `c5m1p5`
that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x5a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(P ip ip * c5m1p5 ν R C P M)

/-- **The group `resA6x5a` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x5a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x5a ν R C P M =
      -(P ip ip * solveR ν R (-1) (M iq ip • cjS 1 (resC4p1 ν R C P M)) ip) := by
  rw [resA6x5a, c5m1p5_eq ν R C P M hR hC hP]

/-- **A group of `a₆`**: the contributions listed in `resA6x5b_eq`, read off the expansions
`c5m1s5`, `c5m1p6` that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x5b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5m1s5 (rowS P 0) ν R C P M) + -(P ip ip * c5m1p6 ν R C P M)

/-- **The group `resA6x5b` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x5b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x5b ν R C P M =
      -(rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (M iq ip • cjS 1 (resC4p1 ν R C P M)) (Sum.inr y))) +
      -(P ip ip * solveR ν R (-1) (resA2 ν R C P M • resC3m1 ν R C P M) ip) := by
  rw [resA6x5b, c5m1s5_eq (rowS P 0) ν R C P M hR hC hP, c5m1p6_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x5c_eq`, read off the expansions
`c5m1s6`, `c5m1p7`, `c5m1s7`, `c5m1p8` that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x5c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5m1s6 (rowS P 0) ν R C P M) + -(P ip ip * c5m1p7 ν R C P M) + -(c5m1s7 (rowS P 0) ν R C P M) +
    -(P ip ip * c5m1p8 ν R C P M)

/-- **The group `resA6x5c` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x5c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x5c ν R C P M =
      -(rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (resA2 ν R C P M • resC3m1 ν R C P M) (Sum.inr y))) +
      -(P ip ip * solveR ν R (-1) (resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)) ip) + -(rowS P 0 ⬝ᵥ
      (fun y => solveR ν R (-1) (resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)) (Sum.inr y))) +
      -(P ip ip * solveR ν R (-1) (resA3 ν R C P M • resC2m1 ν R C P M) ip) := by
  rw [resA6x5c, c5m1s6_eq, c5m1p7_eq ν R C P M hR hC hP, c5m1s7_eq (rowS P 0) ν R C P M hR hC hP,
    c5m1p8_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x5d_eq`, read off the expansions
`c5m1s8`, `c5m1p9`, `c5m1s9` that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x5d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(c5m1s8 (rowS P 0) ν R C P M) + -(P ip ip * c5m1p9 ν R C P M) + -(c5m1s9 (rowS P 0) ν R C P M)

/-- **The group `resA6x5d` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x5d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6x5d ν R C P M =
      -(rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (resA3 ν R C P M • resC2m1 ν R C P M) (Sum.inr y))) +
      -(P ip ip * solveR ν R (-1) (resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)) ip) + -(rowS P 0 ⬝ᵥ
      (fun y => solveR ν R (-1) (resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)) (Sum.inr y))) := by
  rw [resA6x5d, c5m1s8_eq, c5m1p9_eq ν R C P M hR hC hP, c5m1s9_eq (rowS P 0) ν R C P M hR hC hP]

/-- **A group of `a₆`**: the contributions listed in `resA6x5e_eq`, read off the expansions
`c5m1p10`, `c5m1s10` that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x5e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(P ip ip * c5m1p10 ν R C P M) + -(c5m1s10 (rowS P 0) ν R C P M)

omit [DecidableEq Y] in
/-- **The group `resA6x5e` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x5e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x5e ν R C P M =
      -(P ip ip * solveR ν R (-1) (resA4 ν R C P M • resC1m1 ν R C P M) ip) + -(rowS P 0 ⬝ᵥ (fun y
      => solveR ν R (-1) (resA4 ν R C P M • resC1m1 ν R C P M) (Sum.inr y))) := by
  rw [resA6x5e, c5m1p10_eq, c5m1s10_eq]

/-- **A group of `a₆`**: the contributions listed in `resA6x5f_eq`, read off the expansions
`c5m1p11`, `c5m1s11` that `ModalSixthExpandedShared4` shares with `b₆`. -/
def resA6x5f (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  -(P ip ip * c5m1p11 ν R C P M) + -(c5m1s11 (rowS P 0) ν R C P M)

/-- **The group `resA6x5f` is the sum of its contributions**: the critical-row and stable-row parts
of `(X (solveR ν R m t))_p` for the listed terms `t` of the right-hand sides of
`ModalSixthOrder.resC5…` (with the sign they carry there), by the shared expansions. -/
@[tmio T, powerlib_foundation] theorem resA6x5f_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j)) :
    resA6x5f ν R C P M =
      -(P ip ip * solveR ν R (-1) (resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)) ip) + -(rowS P 0 ⬝ᵥ
      (fun y => solveR ν R (-1) (resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)) (Sum.inr y))) := by
  rw [resA6x5f, c5m1p11_eq ν R C P M hR hC, c5m1s11_eq (rowS P 0) ν R C P M hR hC]

end powerlib.ParametricResonance.ModalSixthExpandedA5
