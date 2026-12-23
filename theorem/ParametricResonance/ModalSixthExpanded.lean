import theorem.ParametricResonance.ModalSixthExpandedA1
import theorem.ParametricResonance.ModalSixthExpandedA2
import theorem.ParametricResonance.ModalSixthExpandedA3
import theorem.ParametricResonance.ModalSixthExpandedA4
import theorem.ParametricResonance.ModalSixthExpandedA5
import theorem.ParametricResonance.ModalSixthExpandedA6
import theorem.ParametricResonance.ModalSixthExpandedA7
import theorem.ParametricResonance.ModalSixthExpandedA8
import theorem.ParametricResonance.ModalSixthExpandedB1
import theorem.ParametricResonance.ModalSixthExpandedB2
import theorem.ParametricResonance.ModalSixthExpandedB3
import theorem.ParametricResonance.ModalSixthExpandedB4
import theorem.ParametricResonance.ModalSixthExpandedB5
import theorem.ParametricResonance.ModalSixthExpandedB6
import theorem.ParametricResonance.ModalSixthExpandedB7
import theorem.ParametricResonance.ModalSixthExpandedB8

/-! # Block cores at sixth order: `a₆` and `b₆` as expanded sums of path words

`ModalSixthOrder.coeffs6_resolvent_form` writes the sixth-order shift `a₆` and pump `b₆` of a block
core in resolvent form, `resA6`, `resB6`: pair projections of the fifth-order harmonics
`c₅(m)`, themselves nested solves of the lower harmonics. This file assembles the expansion of
the groups `ModalSixthExpandedA1` … `ModalSixthExpandedB8`: `a₆` and `b₆` are explicit
polynomials in the critical entries `X_ab` (`X = C, A₊, A₋`), the critical unit `(jν)⁻¹` and the
path words `u L₁ ⋯ L_k w` through at most five resolvents `R(m) = (jmν − A_s)⁻¹`
(37423 and 34562 monomials as the groups list them; 28568 and 26197 once like terms of different
groups are combined).

* `mulVec_inl_split`: a modal matrix read at a critical row splits into the two critical columns
  and the stable row.
* `resA6x`, `resB6x`: the expanded sums (definitions: the sums of the groups).
* `resA6_expanded`, `resB6_expanded`: `resA6 ν R 1 C P M = resA6x ν R C P M` and the same for
  `b₆`, for every `ν`, every family `R(m)` with `conj R(m) = R(−m)` and modal matrices of a real
  system (proof: the groups' `…_eq`, the solve by parts, the vanishing contributions of
  `c₀`, `c₁`, and `ring`).
* `coeffs6_expanded`: for harmonic data of a real system, `aS D 6 = resA6x …` and
  `bS D 6 = resB6x …` with the matrix resolvents `D.res`.

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` with
  `conj R(m) = R(−m)` entrywise (the resolvents of a real `A_s`: `ModalThirdOrder.res_map_star`)
  and modal matrices `C`, `A₊`, `A₋` of a real system.
* The expansion was produced and cross-checked symbolically outside the library (non-commuting
  path words; the sum of the groups agrees with a direct evaluation of the recursion to within
  `5 · 10⁻¹²` for coefficients of size `3 · 10³`–`5 · 10³`, `|Y| = 3`, random real data); in the
  library it is proved by the group identities and `ring`.
* Not covered: `c₅(m)` monomial by monomial, and orders beyond six.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆`, `b₆` monomial by monomial, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); `ModalSixthOrder.resA6`,
`ModalSixthOrder.resB6`, `ModalSixthOrder.coeffs6_resolvent_form`,
`ModalSixthConjugates.solveR_p1_ip`, `ModalSixthConjugates.solveR_m1_iq`
(`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalSixthConjugates.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `resA6_expanded`, `resB6_expanded` — `a₆`, `b₆` in resolvent form as expanded sums of path
  words, for real data.
* `coeffs6_expanded` — the same for `aS D 6`, `bS D 6` of harmonic data of a real system.
* `mulVec_inl_split` — the critical-row split of a modal matrix-vector product.

Corrections.
None: an expansion of `ModalSixthOrder.resA6`, `resB6`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpanded

open Matrix Complex
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic (aS bS)
open ModalThirdOrder
open ModalFourthOrder (pathW resA4 resB4 resC3m3 resC3m1 resC3p1 resC3p3)
open ModalFifthOrder (resA5 resB5)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalSixthHarmonics (resC4m5 resC4p5)
open ModalSixthOrder
open ModalSixthConjugates
open ModalSixthExpandedA1
open ModalSixthExpandedA2
open ModalSixthExpandedA3
open ModalSixthExpandedA4
open ModalSixthExpandedA5
open ModalSixthExpandedA6
open ModalSixthExpandedA7
open ModalSixthExpandedA8
open ModalSixthExpandedB1
open ModalSixthExpandedB2
open ModalSixthExpandedB3
open ModalSixthExpandedB4
open ModalSixthExpandedB5
open ModalSixthExpandedB6
open ModalSixthExpandedB7
open ModalSixthExpandedB8

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- A modal matrix acting on any vector, read at a critical row: the critical columns and the
stable row `rowS`. -/
@[tmio T, powerlib_foundation] theorem mulVec_inl_split (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (s : Fin 2 ⊕ Y → ℂ) (a : Fin 2) :
    (X *ᵥ s) (Sum.inl a) = X (Sum.inl a) ip * s ip + X (Sum.inl a) iq * s iq +
      rowS X a ⬝ᵥ fun y => s (Sum.inr y) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, rowS]

/-- **The sixth-order shift `a₆` as an expanded sum of path words**: the sum of the
groups `resA6x1a`, `resA6x1b`, …, `resA6x8g` of `ModalSixthExpandedA1` … (each an explicit
polynomial in the critical entries, `(jν)⁻¹` and path words through at most five resolvents). -/
def resA6x (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  resA6x1a ν R C P M + resA6x1b ν R C P M + resA6x1c ν R C P M + resA6x1d ν R C P M +
  resA6x2a ν R C P M + resA6x2b ν R C P M + resA6x2c ν R C P M + resA6x2d ν R C P M +
  resA6x2e ν R C P M + resA6x3a ν R C P M + resA6x3b ν R C P M + resA6x3c ν R C P M +
  resA6x3d ν R C P M + resA6x3e ν R C P M + resA6x3f ν R C P M + resA6x4a ν R C P M +
  resA6x4b ν R C P M + resA6x4c ν R C P M + resA6x4d ν R C P M + resA6x4e ν R C P M +
  resA6x5a ν R C P M + resA6x5b ν R C P M + resA6x5c ν R C P M + resA6x5d ν R C P M +
  resA6x5e ν R C P M + resA6x5f ν R C P M + resA6x6a ν R C P M + resA6x6b ν R C P M +
  resA6x6c ν R C P M + resA6x6d ν R C P M + resA6x7a ν R C P M + resA6x7b ν R C P M +
  resA6x7c ν R C P M + resA6x7d ν R C P M + resA6x7e ν R C P M + resA6x8a ν R C P M +
  resA6x8b ν R C P M + resA6x8c ν R C P M + resA6x8d ν R C P M + resA6x8e ν R C P M +
  resA6x8f ν R C P M + resA6x8g ν R C P M

/-- **The sixth-order pump `b₆` as an expanded sum of path words**: the sum of the
groups `resB6x1a`, `resB6x1b`, …, `resB6x8d` of `ModalSixthExpandedB1` … (each an explicit
polynomial in the critical entries, `(jν)⁻¹` and path words through at most five resolvents). -/
def resB6x (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  resB6x1a ν R C P M + resB6x1b ν R C P M + resB6x1c ν R C P M + resB6x1d ν R C P M +
  resB6x1e ν R C P M + resB6x2a ν R C P M + resB6x2b ν R C P M + resB6x2c ν R C P M +
  resB6x2d ν R C P M + resB6x2e ν R C P M + resB6x3a ν R C P M + resB6x3b ν R C P M +
  resB6x3c ν R C P M + resB6x3d ν R C P M + resB6x3e ν R C P M + resB6x3f ν R C P M +
  resB6x4a ν R C P M + resB6x4b ν R C P M + resB6x4c ν R C P M + resB6x4d ν R C P M +
  resB6x4e ν R C P M + resB6x4f ν R C P M + resB6x5a ν R C P M + resB6x5b ν R C P M +
  resB6x5c ν R C P M + resB6x5d ν R C P M + resB6x5e ν R C P M + resB6x6a ν R C P M +
  resB6x6b ν R C P M + resB6x6c ν R C P M + resB6x6d ν R C P M + resB6x7a ν R C P M +
  resB6x7b ν R C P M + resB6x7c ν R C P M + resB6x7d ν R C P M + resB6x7e ν R C P M +
  resB6x8a ν R C P M + resB6x8b ν R C P M + resB6x8c ν R C P M + resB6x8d ν R C P M

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`a₆` in resolvent form is the expanded sum of path words, for real data**: for all `ν`,
all `R` with `conj R(m) = R(−m)` entrywise and all modal matrices of a real system
(`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`),
`ModalSixthOrder.resA6 ν R 1 C P M = resA6x ν R C P M`. -/
@[tmio T, powerlib_foundation] theorem resA6_expanded (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resA6 ν R 1 C P M = resA6x ν R C P M := by
  have z1 : solveR ν R 1 (resA5 ν R C P M • c0 1) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z2 : solveR ν R 1 (resB5 ν R C P M • cj (c0 (-1))) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z3 : solveR ν R (-1) (resA5 ν R C P M • c0 (-1)) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z4 : solveR ν R (-1) (resB5 ν R C P M • cj (c0 1)) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z5 : solveR ν R 3 (resA5 ν R C P M • c0 3) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z6 : solveR ν R 3 (resB5 ν R C P M • cj (c0 (-3))) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z7 : solveR ν R 3 (resB4 ν R C P M • cj 0) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  rw [resA6x]
  rw [resA6x1a_eq ν R C P M, resA6x1b_eq ν R C P M, resA6x1c_eq ν R C P M, resA6x1d_eq ν R C P M,
    resA6x2a_eq ν R C P M, resA6x2b_eq ν R C P M, resA6x2c_eq ν R C P M,
    resA6x2d_eq ν R C P M hR hC hP, resA6x2e_eq ν R C P M hR hC hP, resA6x3a_eq ν R C P M hR hC hP,
    resA6x3b_eq ν R C P M hR hC hP, resA6x3c_eq ν R C P M hR hC hP, resA6x3d_eq ν R C P M hR hC hP,
    resA6x3e_eq ν R C P M, resA6x3f_eq ν R C P M, resA6x4a_eq ν R C P M, resA6x4b_eq ν R C P M,
    resA6x4c_eq ν R C P M, resA6x4d_eq ν R C P M, resA6x4e_eq ν R C P M,
    resA6x5a_eq ν R C P M hR hC hP, resA6x5b_eq ν R C P M hR hC hP, resA6x5c_eq ν R C P M hR hC hP,
    resA6x5d_eq ν R C P M hR hC hP, resA6x5e_eq ν R C P M, resA6x5f_eq ν R C P M hR hC hP,
    resA6x6a_eq ν R C P M, resA6x6b_eq ν R C P M, resA6x6c_eq ν R C P M, resA6x6d_eq ν R C P M,
    resA6x7a_eq ν R C P M, resA6x7b_eq ν R C P M, resA6x7c_eq ν R C P M, resA6x7d_eq ν R C P M,
    resA6x7e_eq ν R C P M, resA6x8a_eq ν R C P M, resA6x8b_eq ν R C P M hR hC hP,
    resA6x8c_eq ν R C P M hR hC hP, resA6x8d_eq ν R C P M hR hC hP, resA6x8e_eq ν R C P M hR hC hP,
    resA6x8f_eq ν R C P M, resA6x8g_eq ν R C P M]
  rw [resA6, resC5p1, resC5m1, resC5p3]
  simp only [solveR_add, solveR_sub, z1, z2, z3, z4, z5, z6, z7, smul_zero, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
    mulVec_inl_split, solveR_p1_ip, solveR_m1_iq, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero]
  ring

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`b₆` in resolvent form is the expanded sum of path words, for real data**: for all `ν`,
all `R` with `conj R(m) = R(−m)` entrywise and all modal matrices of a real system
(`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`),
`ModalSixthOrder.resB6 ν R 1 C P M = resB6x ν R C P M`. -/
@[tmio T, powerlib_foundation] theorem resB6_expanded (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resB6 ν R 1 C P M = resB6x ν R C P M := by
  have z1 : solveR ν R (-1) (resA5 ν R C P M • c0 (-1)) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z2 : solveR ν R (-1) (resB5 ν R C P M • cj (c0 1)) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z3 : solveR ν R (-3) (resA5 ν R C P M • c0 (-3)) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z4 : solveR ν R (-3) (resB5 ν R C P M • cj (c0 3)) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z5 : solveR ν R (-3) (resA4 ν R C P M • 0) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z6 : solveR ν R 1 (resA5 ν R C P M • c0 1) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  have z7 : solveR ν R 1 (resB5 ν R C P M • cj (c0 (-1))) = 0 := by
    funext i; rcases i with k | k
    · fin_cases k <;> simp [solveR, c0, cj]
    · simp [solveR, c0, cj, Matrix.mulVec, dotProduct]
  rw [resB6x]
  rw [resB6x1a_eq ν R C P M, resB6x1b_eq ν R C P M, resB6x1c_eq ν R C P M, resB6x1d_eq ν R C P M,
    resB6x1e_eq ν R C P M, resB6x2a_eq ν R C P M, resB6x2b_eq ν R C P M,
    resB6x2c_eq ν R C P M hR hC hP, resB6x2d_eq ν R C P M hR hC hP, resB6x2e_eq ν R C P M hR hC hP,
    resB6x3a_eq ν R C P M hR hC hP, resB6x3b_eq ν R C P M, resB6x3c_eq ν R C P M hR hC hP,
    resB6x3d_eq ν R C P M, resB6x3e_eq ν R C P M, resB6x3f_eq ν R C P M, resB6x4a_eq ν R C P M,
    resB6x4b_eq ν R C P M, resB6x4c_eq ν R C P M, resB6x4d_eq ν R C P M, resB6x4e_eq ν R C P M,
    resB6x4f_eq ν R C P M, resB6x5a_eq ν R C P M hR hC hP, resB6x5b_eq ν R C P M hR hC hP,
    resB6x5c_eq ν R C P M hR hC hP, resB6x5d_eq ν R C P M hR hC hP, resB6x5e_eq ν R C P M hR hC hP,
    resB6x6a_eq ν R C P M, resB6x6b_eq ν R C P M, resB6x6c_eq ν R C P M, resB6x6d_eq ν R C P M,
    resB6x7a_eq ν R C P M, resB6x7b_eq ν R C P M, resB6x7c_eq ν R C P M,
    resB6x7d_eq ν R C P M hR hC hP, resB6x7e_eq ν R C P M hR hC hP, resB6x8a_eq ν R C P M hR hC hP,
    resB6x8b_eq ν R C P M hR hC hP, resB6x8c_eq ν R C P M hR hC hP, resB6x8d_eq ν R C P M hR hC hP]
  rw [resB6, resC5m1, resC5m3, resC5p1]
  simp only [solveR_add, solveR_sub, z1, z2, z3, z4, z5, z6, z7, smul_zero, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
    mulVec_inl_split, solveR_p1_ip, solveR_m1_iq, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero]
  ring

/-- **`a₆` and `b₆` of harmonic data of a real system, monomial by monomial**: for harmonic data
`D` whose modal matrices come from a real system, `aS D 6` and `bS D 6` are the expanded sums
`resA6x`, `resB6x` of `(D.ν, D.res, D.C, D.Ap, D.Am)`. -/
@[tmio T, powerlib_foundation] theorem coeffs6_expanded (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 6 = resA6x D.ν D.res D.C D.Ap D.Am ∧ bS D 6 = resB6x D.ν D.res D.C D.Ap D.Am := by
  obtain ⟨ha, hb⟩ := coeffs6_resolvent_form D hC hP
  exact ⟨ha.trans (resA6_expanded _ _ _ _ _ (res_map_star D) hC hP),
    hb.trans (resB6_expanded _ _ _ _ _ (res_map_star D) hC hP)⟩

end powerlib.ParametricResonance.ModalSixthExpanded
