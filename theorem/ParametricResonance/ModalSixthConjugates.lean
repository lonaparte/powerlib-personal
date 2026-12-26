import theorem.ParametricResonance.ModalSixthOrder
import theorem.Dynamics.PolyIdentityField

/-! # Block cores at sixth order: the conjugated lower harmonics and the solve, by parts

`ModalSixthOrder.resC5m3`, …, `resC5p3` build the fifth-order harmonics from the lower harmonics
`c₁ … c₄` in resolvent form and their conjugates `cjS Γ (c_k(−m))`. For real data (`conj R(m) =
R(−m)` entrywise, `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`) and
`Γ = 1`, this file writes every conjugate that enters as a polynomial in the same atoms as the
harmonics themselves (critical entries, `(jν)⁻¹`, path words), and the harmonic solve
`ModalSixthOrder.solveR` part by part at `m = ±1, ±3`; `ModalSixthExpanded` uses them to expand
`a₆`, `b₆`.

* `cjS_resC1m1`, `cjS_resC1p1`, `cjS_resC1p3`, `cjS_resC2m3`, …, `cjS_resC4p3`: `cjS 1 (c_k(m))`
  is `Sum.elim ![p, q] (R(−m) v)` with `p`, `q`, `v` explicit polynomials in the critical
  entries, `(jν)⁻¹` and path words through `R(−m)` and the other resolvents.
* `solveR_m3`, `solveR_m1`, `solveR_p1`, `solveR_p3`: `solveR ν R m (p, q, w)` is
  `(p (jν)⁻¹/(m − 1), q (jν)⁻¹/(m + 1), R(m) w)`, with the critical rows of `m = ±1` equal to `0`.
* `solveR_p1_ip`, `solveR_m1_iq`: the critical rows along the kernel vanish.
* `solveR_add`, `solveR_sub`: the solve is additive.

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` with
  `conj R(m) = R(−m)` and modal matrices `C`, `A₊`, `A₋` of a real system (the resolvents of a
  real `A_s` satisfy it: `ModalThirdOrder.res_map_star`).
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆`, `b₆` as expanded sums of path words, left open
in `theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); `ModalSixthOrder.resC5m3`,
`ModalThirdOrder.cj_elim`, `ModalThirdOrder.star_mulVec_map`, `ModalFourthOrder.star_rowS_eq`,
`ModalFifthThirdHarmonics.star_dot` (`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalFifthThirdHarmonics.lean`); symbolic evaluation of the harmonic
recursion with non-commuting path words (checked numerically outside the library).

Results.
* `cjS_resC1m1`, `cjS_resC1p1`, `cjS_resC1p3`, `cjS_resC2m3`, `cjS_resC2m1`, `cjS_resC2p1`,
  `cjS_resC2p3`, `cjS_resC3m3`, `cjS_resC3m1`, `cjS_resC3p1`, `cjS_resC3p3`, `cjS_resC4m3`,
  `cjS_resC4m1`, `cjS_resC4p1`, `cjS_resC4p3` — the conjugated harmonics.
* `solveR_m3`, `solveR_m1`, `solveR_p1`, `solveR_p3`, `solveR_p1_ip`, `solveR_m1_iq`,
  `solveR_add`, `solveR_sub` — the solve by parts.

Corrections.
None: identities of polynomials in path words.

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthConjugates

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (pathW star_rowS_eq toBlocks₂₂_map_star)
open ModalFifthThirdHarmonics (star_dot)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalSixthOrder

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The solve at `m = −3` by parts: `(−p (jν)⁻¹/4, −q (jν)⁻¹/2, R(−3) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R (-3) (Sum.elim ![x, y] w) =
      Sum.elim ![-(x * ci ν / 4), -(y * ci ν / 2)] (R (-3) *ᵥ w) := by
  refine elim_ext ?_ ?_ rfl <;> simp only [Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, ci] <;> push_cast <;> ring

omit [DecidableEq Y] in
/-- The solve at `m = −1` by parts: `(−p (jν)⁻¹/2, 0, R(−1) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R (-1) (Sum.elim ![x, y] w) =
      Sum.elim ![-(x * ci ν / 2), 0] (R (-1) *ᵥ w) := by
  refine elim_ext ?_ ?_ rfl <;> simp only [Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, ci] <;> push_cast <;> ring

omit [DecidableEq Y] in
/-- The solve at `m = 1` by parts: `(0, q (jν)⁻¹/2, R(1) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R 1 (Sum.elim ![x, y] w) =
      Sum.elim ![0, y * ci ν / 2] (R 1 *ᵥ w) := by
  refine elim_ext ?_ ?_ rfl <;> simp only [Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, ci] <;> push_cast <;> ring

omit [DecidableEq Y] in
/-- The solve at `m = 3` by parts: `(p (jν)⁻¹/2, q (jν)⁻¹/4, R(3) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R 3 (Sum.elim ![x, y] w) =
      Sum.elim ![x * ci ν / 2, y * ci ν / 4] (R 3 *ᵥ w) := by
  refine elim_ext ?_ ?_ rfl <;> simp only [Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, ci] <;> push_cast <;> ring

omit [DecidableEq Y] in
/-- The critical row `p` of the solve vanishes at `m = 1` (no component along the kernel). -/
@[tmio T, powerlib_foundation] theorem solveR_p1_ip (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : solveR ν R 1 v ip = 0 := by
  simp [solveR]

omit [DecidableEq Y] in
/-- The critical row `q` of the solve vanishes at `m = −1` (no component along the kernel). -/
@[tmio T, powerlib_foundation] theorem solveR_m1_iq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : solveR ν R (-1) v iq = 0 := by
  simp [solveR]

omit [DecidableEq Y] in
/-- The solve is additive. -/
@[tmio T, powerlib_foundation] theorem solveR_add (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ)
    (u v : Fin 2 ⊕ Y → ℂ) : solveR ν R m (u + v) = solveR ν R m u + solveR ν R m v := by
  rw [solveR, solveR, solveR, elim_add]
  refine elim_ext ?_ ?_ ?_
  · simp [add_div]
  · simp [add_div]
  · rw [← Matrix.mulVec_add]; rfl

omit [DecidableEq Y] in
/-- The solve commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem solveR_sub (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ)
    (u v : Fin 2 ⊕ Y → ℂ) : solveR ν R m (u - v) = solveR ν R m u - solveR ν R m v := by
  rw [solveR, solveR, solveR, elim_sub]
  refine elim_ext ?_ ?_ ?_
  · simp [sub_div]
  · simp [sub_div]
  · rw [← Matrix.mulVec_sub]; rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c1(-1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC1m1` is a polynomial in the same atoms, through `R(1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC1m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (_hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC1m1 ν R C P M) =
      Sum.elim ![0, P iq iq * ci ν / 2] (R 1 *ᵥ ((colS P 1))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC1m1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c1(1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC1p1` is a polynomial in the same atoms, through `R(-1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC1p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC1p1 ν R C P M) =
      Sum.elim ![-C ip iq * ci ν / 2, 0] (R (-1) *ᵥ ((colS C 1))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC1p1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c1(3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC1p3` is a polynomial in the same atoms, through `R(-3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC1p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (_hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC1p3 ν R C P M) =
      Sum.elim ![-M ip iq * ci ν / 4, -M iq iq * ci ν / 2] (R (-3) *ᵥ ((colS M 1))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC1p3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c2(-3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC2m3` is a polynomial in the same atoms, through `R(3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC2m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (_hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC2m3 ν R C P M) =
      Sum.elim ![path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * P ip iq *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4, P iq iq ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 16] (R 3 *ᵥ ((P iq iq * ci ν / 2) • (colS P 1) + (-P ip iq) • (R 3 *ᵥ
      (colS P 0)) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC2m3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c2(-1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC2m1` is a polynomial in the same atoms, through `R(1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC2m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC2m1 ν R C P M) =
      Sum.elim ![0, path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4] (R 1 *ᵥ ((P iq iq * ci ν / 2) • (colS C 1) +
      (-C ip iq * ci ν / 2) • (colS P 0) + (-P ip iq) • (R 1 *ᵥ (colS C 0)) + (-C iq iq) • (R 1 *ᵥ
      (colS P 1)) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC2m1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c2(1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC2p1` is a polynomial in the same atoms, through `R(-1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC2p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC2p1 ν R C P M) =
      Sum.elim ![-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M ip iq *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4, 0] (R (-1) *ᵥ ((-C ip iq *
      ci ν / 2) • (colS C 0) + (P iq iq * ci ν / 2) • (colS M 1) + (-M ip iq * ci ν / 4) •
      (colS P 0) + (-M iq iq * ci ν / 2) • (colS P 1) + (-C iq iq) • (R (-1) *ᵥ (colS C 1)) +
      (-P ip iq) • (R (-1) *ᵥ (colS M 0)) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))) + (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (colS P 1))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC2p1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c2(3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC2p3` is a polynomial in the same atoms, through `R(-3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC2p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC2p3 ν R C P M) =
      Sum.elim ![-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 +
      C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 16, -path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8] (R (-3) *ᵥ ((-M ip iq * ci ν / 4) • (colS C 0) +
      (-M iq iq * ci ν / 2) • (colS C 1) + (-C ip iq * ci ν / 2) • (colS M 0) + (-C iq iq) • (R (-3)
      *ᵥ (colS M 1)) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC2p3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c3(-3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC3m3` is a polynomial in the same atoms, through `R(3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC3m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC3m3 ν R C P M) =
      Sum.elim ![path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 + C ip ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 16 - C ip iq *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 4 - C iq iq * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      C iq iq * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - P ip iq * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 + P iq iq * path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip * P ip iq *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      P iq iq * ci ν ^ (3 : ℕ) / 8 - 7 * C ip iq * P ip iq * P iq ip * ci ν ^ (3 : ℕ) / 32 +
      C iq iq * P ip ip * P ip iq * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * P iq iq *
      ci ν ^ (3 : ℕ) / 8, path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν / 4 +
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν / 4 +
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν / 4 - C ip iq *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      P ip iq * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - P ip iq *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 - P iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 - P iq ip * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 +
      P iq iq * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C ip ip * P ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 64 + C ip iq * P ip ip * P iq ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq *
      P iq ip * P iq iq * ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip ip * P ip iq *
      ci ν ^ (3 : ℕ) / 32 - C iq ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P ip iq *
      P iq ip * ci ν ^ (3 : ℕ) / 64] (R 3 *ᵥ ((path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
      P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) •
      (colS C 0) + (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 1) (colS P 1) *
      ci ν / 4 - P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (colS C 1) +
      (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) •
      (colS P 1) + (-P ip ip * P ip iq * ci ν / 2) • (R 3 *ᵥ (colS C 0)) + (-P ip iq * P iq ip *
      ci ν / 4) • (R 3 *ᵥ (colS C 1)) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R 3 *ᵥ (colS P 0)) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq *
      ci ν / 2) • (R 3 *ᵥ (colS P 1)) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (colS P 1))) + (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (-C ip iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C ip ip * P ip iq + C iq iq * P ip iq) •
      (R 3 *ᵥ (R 3 *ᵥ (colS P 0))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) +
      (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-P ip iq) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) +
      (-P ip iq) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq iq) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1))))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC3m3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c3(-1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC3m1` is a polynomial in the same atoms, through `R(1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC3m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC3m1 ν R C P M) =
      Sum.elim ![0, path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq * pathSq R (-1) (rowS P 1) (colS C 1) *
      ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - P ip iq * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν / 2 - P ip iq * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq ^ (2 : ℕ) * M iq iq *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      P iq iq * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      P ip ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 +
      P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 + P ip iq * P iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 4 - P iq ip * P iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 16] (R 1 *ᵥ ((path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (colS C 1) + (path1 R 1 (rowS P 0) (colS P 1) *
      ci ν / 2 - P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) •
      (colS M 0) + (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 1) (colS P 1) *
      ci ν / 4 - P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (colS M 1) +
      (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 -
      C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4) • (colS P 0) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R 1 *ᵥ (colS C 0)) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq *
      ci ν / 2) • (R 1 *ᵥ (colS C 1)) + (-P ip ip * P ip iq * ci ν / 2) • (R 1 *ᵥ (colS M 0)) +
      (-P ip iq * P iq ip * ci ν / 4) • (R 1 *ᵥ (colS M 1)) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (R 1 *ᵥ (colS P 0)) + (-path1 R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip *
      ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (R 1 *ᵥ (colS P 1)) + (P iq iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 0))) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (-C ip iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS M 1))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) +
      (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) + (C ip ip * P ip iq +
      C iq iq * P ip iq) • (R 1 *ᵥ (R 1 *ᵥ (colS C 0))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) •
      (R 1 *ᵥ (R 1 *ᵥ (colS P 1))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) +
      (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ
      (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS C 1)))) + (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) +
      (-P ip iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq iq) • (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-P ip iq) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (colS P 0)))) + (-C iq iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-P ip iq) •
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (colS P 1))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) +
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS P 1))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))))
      := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC3m1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c3(1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC3p1` is a polynomial in the same atoms, through `R(-1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC3p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC3p1 ν R C P M) =
      Sum.elim ![-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν / 2 - C ip ip ^ (2 : ℕ) *
      C ip iq * ci ν ^ (3 : ℕ) / 8 + C ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      C ip ip * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq ^ (2 : ℕ) *
      C iq ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * pathSq R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - P iq iq * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * C iq iq *
      ci ν ^ (3 : ℕ) / 4 - 3 * C ip ip * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 + C ip ip *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 +
      C ip ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * M ip ip *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip iq *
      M iq ip * ci ν ^ (3 : ℕ) / 4 + 3 * C ip iq * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 -
      C ip iq * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * M ip iq *
      ci ν ^ (3 : ℕ) / 16 + 3 * C iq iq * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C iq iq *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 -
      C iq iq * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8, 0] (R (-1) *ᵥ
      ((-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M ip iq *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (colS C 0) +
      (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) •
      (colS M 1) + (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 +
      C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (colS P 0) + (-path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν / 2 - path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) • (colS P 1) + (C ip iq *
      C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R (-1) *ᵥ (colS C 0)) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R (-1) *ᵥ (colS C 1)) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R (-1) *ᵥ (colS M 0)) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq *
      ci ν / 2) • (R (-1) *ᵥ (colS M 1)) + (C iq iq * M ip iq * ci ν / 4) • (R (-1) *ᵥ (colS P 0)) +
      (C iq iq * M iq iq * ci ν / 2) • (R (-1) *ᵥ (colS P 1)) + (-C ip iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 1))) + (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-M iq iq *
      ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (colS C 1))) + (-C ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) +
      (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0))) + (-M iq iq * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 0))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))) +
      (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))) + (-C iq iq) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) +
      (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C iq iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1)))) + (-P ip iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) +
      (-P ip iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq iq) • (R (-1) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C iq iq) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1)))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) +
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) + (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS P 1))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) +
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC3p1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c3(3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC3p3` is a polynomial in the same atoms, through `R(-3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC3p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC3p3 ν R C P M) =
      Sum.elim ![-path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν / 4 -
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν / 4 -
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν / 4 -
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν / 4 - C ip ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (3 : ℕ) / 64 + C ip ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 + C ip ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      C ip iq ^ (2 : ℕ) * M iq ip * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (3 : ℕ) / 64 - C iq iq * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 -
      C iq iq * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + C iq iq *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + P ip ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + 3 * P ip iq * M ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 32 - P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + P iq ip * M ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 64 - P iq iq * path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      M ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - 3 * C ip ip * C ip iq * M ip ip *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 + C ip ip * C iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * C iq iq * M ip ip * ci ν ^ (3 : ℕ) / 32 +
      C ip iq * C iq iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 24 - P ip ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 48 - P ip iq * M ip ip *
      M iq iq * ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 + P iq iq *
      M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 16,
      -path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν / 2 + C ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + C iq iq *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 - P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + P iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - P iq iq * M iq iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 16 - P iq iq * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      P iq iq * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C ip iq * C iq ip *
      M ip ip * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * M iq iq * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq * M ip iq * ci ν ^ (3 : ℕ) / 32 -
      P ip ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 16 + P ip iq * M ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 - P iq ip * M ip ip *
      M ip iq * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 48 + 3 *
      P iq iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32] (R (-3) *ᵥ
      ((-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 - path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 + C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 +
      C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip iq * ci ν ^ (2 : ℕ) / 16) •
      (colS C 0) + (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) • (colS C 1) + (-path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν / 2 + C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 +
      P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (colS M 0) +
      (-path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 + M ip ip * M ip iq * ci ν ^ (2 : ℕ) / 24 +
      M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 12) • (colS P 0) + (M iq iq ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 - path1 R (-3) (rowS M 1) (colS M 1) * ci ν / 4 + M ip iq * M iq ip *
      ci ν ^ (2 : ℕ) / 16) • (colS P 1) + (C iq iq * M ip iq * ci ν / 4) • (R (-3) *ᵥ (colS C 0)) +
      (C iq iq * M iq iq * ci ν / 2) • (R (-3) *ᵥ (colS C 1)) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (R (-3) *ᵥ (colS M 0)) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R (-3) *ᵥ (colS M 1)) + (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS C 0))) + (-M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) + (-C ip iq *
      ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (-C ip iq * ci ν / 2) • (M.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (colS C 0))) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) +
      (-M ip iq * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-M iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ
      (colS M 0))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))) + (-C iq iq) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS M 0)))) + (-C iq iq) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) +
      (-C iq iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-P ip iq) • (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 1))))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) +
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) + (M.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 1))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC3p3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c4(-3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC4m3` is a polynomial in the same atoms, through `R(3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC4m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC4m3 ν R C P M) =
      Sum.elim ![pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 + C ip ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 +
      C ip ip * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C ip iq *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq ^ (2 : ℕ) *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) *
      pathW (rowS P 0) [R 1, R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq * pathW (rowS C 0) [R 3,
      P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq * pathW (rowS C 0) [R 3, R 3,
      P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - C iq iq * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS P 1) * ci ν / 2 - C iq iq * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) * ci ν / 2 - C iq iq * pathW (rowS P 0) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS P 1) * ci ν / 2 - C iq iq * pathW (rowS P 0) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - P ip ip ^ (3 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 32 +
      P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 +
      P ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      P ip iq ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq ^ (2 : ℕ) *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq ^ (2 : ℕ) *
      pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 0) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS M 0) [R 5, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + P iq iq ^ (3 : ℕ) *
      M ip iq * ci ν ^ (4 : ℕ) / 96 + P iq iq ^ (2 : ℕ) * path1 R 3 (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 + P iq iq ^ (2 : ℕ) * path1 R 5 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + P iq iq ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + P iq iq * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + P iq iq * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + P iq iq * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + P iq iq * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + P iq iq * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + M ip ip * path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - M ip iq * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 + M ip iq * path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS P 1) *
      ci ν ^ (2 : ℕ) / 12 - M iq iq * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS C 0) (colS P 1) * path1 R 3 (rowS C 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 (rowS P 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS C 0) (colS P 1) * pathSq R 3 (rowS C 0) (colS P 0) *
      ci ν / 2 - path1 R 1 (rowS C 0) (colS P 1) * pathSq R 1 (rowS P 0) (colS C 0) * ci ν / 2 +
      path1 R 3 (rowS C 0) (colS C 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 3 (rowS C 0) (colS C 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 3 (rowS C 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 3 (rowS C 0) (colS P 1) * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 3 (rowS C 0) (colS P 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 5 (rowS M 0) (colS P 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 5 (rowS M 0) (colS P 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS M 1) (colS P 1) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 1) (colS P 1) * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
      path1 R 1 (rowS P 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS P 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS P 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS P 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 1 (rowS P 0) (colS C 0) * ci ν / 2 -
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 + C ip ip *
      C ip iq * P iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32 + C ip ip * C ip iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip ip * C iq iq *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq iq *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip ^ (2 : ℕ) * P ip ip *
      P ip iq * ci ν ^ (4 : ℕ) / 16 - C ip ip * P ip ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip ^ (2 : ℕ) * P ip iq * P iq iq * ci ν ^ (4 : ℕ) / 16 - C ip ip *
      P ip iq * path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * pathW (rowS C 0)
      [R 3, R 3, R 3] (colS P 0) * ci ν / 2 + C ip ip * P ip iq * pathW (rowS P 0) [R 1, R 1,
      R 1] (colS C 0) * ci ν / 2 + C ip ip * P iq iq * path1 R 3 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P iq iq * path1 R 1 (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + 3 * C ip iq * C iq ip * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * pathSq R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * P iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32 - C ip iq *
      C iq iq * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq iq *
      pathSq R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + 7 * C ip iq ^ (2 : ℕ) * P ip ip *
      P iq ip * ci ν ^ (4 : ℕ) / 64 + C ip iq * P ip ip * path1 R 1 (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * path1 R 3 (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * path1 R 1 (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * pathSq R 3 (rowS C 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip iq * path1 R 1 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - 3 * C ip iq * P ip iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq * P ip iq * path1 R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P ip iq * path1 R (-1) (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip iq * pathSq R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 - C ip iq * P ip iq * pathSq R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 - 5 * C ip iq ^ (2 : ℕ) * P iq ip * P iq iq * ci ν ^ (4 : ℕ) / 64 - 3 *
      C ip iq * P iq ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq *
      P iq ip * path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - 3 * C ip iq * P iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq iq *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq iq *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq iq *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - C iq ip * P ip iq *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - C iq ip * P ip iq *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - C iq ip * P ip iq *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - C iq ip * P ip iq *
      pathSq R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq *
      pathSq R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq ^ (2 : ℕ) * P ip ip *
      P ip iq * ci ν ^ (4 : ℕ) / 16 + C iq iq * P ip ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip ip * pathSq R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq iq * P ip ip * pathSq R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) * P ip iq * P iq iq * ci ν ^ (4 : ℕ) / 16 + C iq iq *
      P ip iq * path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P ip iq *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P ip iq *
      pathW (rowS C 0) [R 3, R 3, R 3] (colS P 0) * ci ν / 2 + C iq iq * P ip iq * pathW (rowS P 0)
      [R 1, R 1, R 1] (colS C 0) * ci ν / 2 - C iq iq * P iq iq * path1 R 3 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq iq * path1 R 1 (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq iq * pathSq R 3 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * P iq iq * pathSq R 1 (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + 3 * P ip ip ^ (2 : ℕ) * P ip iq * M ip ip * ci ν ^ (4 : ℕ) / 64 -
      P ip ip * P ip iq ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 4 - P ip ip ^ (2 : ℕ) * P ip iq *
      M iq iq * ci ν ^ (4 : ℕ) / 16 + P ip ip * P ip iq * path1 R 1 (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * path1 R 3 (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 4 + P ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * path1 R 3 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * path1 R 5 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 4 + P ip ip * P ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * path1 R 1 (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 4 + P ip ip * P ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * pathSq R 1 (rowS C 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq * pathSq R 3 (rowS C 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq * pathSq R 3 (rowS M 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq * pathSq R 5 (rowS M 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq * pathSq R 1 (rowS P 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq * pathSq R (-1) (rowS P 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 4 - P ip ip * P iq iq ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 32 +
      P ip ip ^ (2 : ℕ) * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 16 - P ip ip * P iq iq *
      path1 R 1 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P ip ip * P iq iq *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - P ip ip * P iq iq *
      path1 R (-1) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip iq *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip iq *
      path1 R (-1) (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P ip iq ^ (2 : ℕ) * P iq ip *
      M ip ip * ci ν ^ (4 : ℕ) / 32 - P ip iq ^ (2 : ℕ) * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 -
      3 * P ip iq * P iq ip * path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P ip iq *
      P iq ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - 3 * P ip iq * P iq ip *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P ip iq * P iq ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - P ip iq * P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq ip *
      pathSq R 3 (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq ip *
      pathSq R 5 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq ip *
      pathSq R 1 (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip iq * P iq iq ^ (2 : ℕ) *
      M ip ip * ci ν ^ (4 : ℕ) / 64 + P ip iq ^ (2 : ℕ) * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 4 +
      P ip iq * P iq iq ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 32 + P ip iq * P iq iq *
      path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * P iq iq *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * P iq iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 - 3 * P ip iq * M ip ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M ip ip *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M ip ip *
      pathSq R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M ip ip *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 18 - P ip iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip iq *
      pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip * pathW (rowS P 0)
      [R 1, R 1, R 1] (colS P 1) * ci ν / 2 + P ip iq * M iq iq * path1 R 1 (rowS P 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip iq * M iq iq * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - P ip iq * M iq iq * path1 R (-1) (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + 5 * P iq ip * M ip iq * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq * pathSq R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 + P iq iq * M ip ip * path1 R 3 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - P iq iq * M ip iq * path1 R 1 (rowS P 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + P iq iq * M ip iq * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 48 + P iq iq * M ip iq * path1 R 3 (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 24 - C ip ip * C ip iq * P ip ip * P iq iq * ci ν ^ (4 : ℕ) / 16 - 3 *
      C ip ip * C ip iq * P ip iq * P iq ip * ci ν ^ (4 : ℕ) / 128 + C ip ip * C iq iq * P ip ip *
      P ip iq * ci ν ^ (4 : ℕ) / 8 - C ip ip * C iq iq * P ip iq * P iq iq * ci ν ^ (4 : ℕ) / 8 +
      7 * C ip iq * C iq ip * P ip ip * P ip iq * ci ν ^ (4 : ℕ) / 64 - 3 * C ip iq * C iq ip *
      P ip iq * P iq iq * ci ν ^ (4 : ℕ) / 64 + C ip iq * C iq iq * P ip ip * P iq iq *
      ci ν ^ (4 : ℕ) / 16 + 3 * C ip iq * C iq iq * P ip iq * P iq ip * ci ν ^ (4 : ℕ) / 128 -
      P ip ip * P ip iq * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 576 - P ip ip * P ip iq * P iq iq *
      M ip ip * ci ν ^ (4 : ℕ) / 32 + P ip iq * P iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 576,
      pathW (rowS C 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 +
      pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 +
      pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 +
      pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 +
      pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 +
      pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 +
      pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 +
      pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 +
      pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 +
      pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 +
      C ip iq ^ (2 : ℕ) * P iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - C ip iq *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 - 5 *
      C iq ip ^ (2 : ℕ) * P ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 + C iq ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq ^ (2 : ℕ) *
      pathW (rowS P 1) [R 1, R 1, R 1] (colS P 1) * ci ν / 4 - C iq iq * pathW (rowS C 1) [R 3,
      P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 4 - C iq iq * pathW (rowS C 1) [R 3, R 3,
      P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 - C iq iq * pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS P 1) * ci ν / 4 - C iq iq * pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) * ci ν / 4 - C iq iq * pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS P 1) * ci ν / 4 - C iq iq * pathW (rowS P 1) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 4 - P ip iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * pathW (rowS C 1) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) *
      ci ν / 4 - P ip iq * pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 4 -
      P ip iq * pathW (rowS C 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 - P ip iq *
      pathW (rowS C 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 - P ip iq *
      pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 4 - P ip iq *
      pathW (rowS M 1) [R 5, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 - P ip iq *
      pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 4 - P ip iq *
      pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 4 - P ip iq *
      pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 4 - P ip iq *
      pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 - P ip iq *
      pathW (rowS P 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 - P ip iq *
      pathW (rowS P 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 - P iq ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 +
      P iq iq ^ (3 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 48 + P iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq ^ (2 : ℕ) *
      path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - 3 * P iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
      path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M iq iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 24 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 3 (rowS C 1) (colS C 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 3 (rowS C 1) (colS C 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
      path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 +
      path1 R 3 (rowS C 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 -
      path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS M 1) (colS P 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
      path1 R 1 (rowS M 1) (colS P 1) * pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 +
      path1 R 5 (rowS M 1) (colS P 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 5 (rowS M 1) (colS P 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 +
      path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-1) (rowS P 0) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
      path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS P 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
      path1 R 1 (rowS P 1) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 -
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 + C ip ip *
      C ip iq * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip ip * C iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip ip ^ (2 : ℕ) * P ip iq *
      P iq ip * ci ν ^ (4 : ℕ) / 256 + C ip ip * P ip iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 64 + C ip ip * P ip iq * path1 R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 64 + C ip ip * P ip iq * pathSq R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 + C ip ip * P ip iq * pathSq R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 16 + C ip ip * P ip iq * pathW (rowS C 1) [R 3, R 3, R 3] (colS P 0) *
      ci ν / 4 + C ip ip * P ip iq * pathW (rowS P 1) [R 1, R 1, R 1] (colS C 0) * ci ν / 4 +
      C ip ip * P iq ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 64 + C ip ip *
      P iq ip * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + 3 * C ip iq * C iq ip *
      P ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 + C ip iq * C iq ip * P iq iq ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 64 - C ip iq * C iq ip * path1 R 1 (rowS P 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * pathSq R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq * path1 R 1 (rowS P 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq iq * pathSq R 1 (rowS P 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 + C ip iq * P ip ip * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 + C ip iq * P ip ip * path1 R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 + C ip iq * P ip ip * pathSq R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 + C ip iq * P ip ip * pathSq R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 + C ip iq * P iq ip * path1 R 1 (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq ip * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq ip * path1 R 3 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq ip * path1 R (-1) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq ip * path1 R 1 (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq iq * path1 R 1 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq iq * path1 R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq iq * path1 R (-1) (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq iq * pathSq R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq iq * pathSq R 1 (rowS P 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * C iq iq * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - C iq ip * C iq iq * pathSq R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - 3 * C iq ip * P ip ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip iq * path1 R 3 (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - 3 * C iq ip * P ip iq * path1 R 3 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip iq * path1 R 1 (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip iq * path1 R 1 (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - C iq ip * P ip iq * pathSq R 3 (rowS C 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip iq * pathSq R 3 (rowS C 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip iq * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip iq * pathSq R 1 (rowS P 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 8 - 3 * C iq ip * P iq iq * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq * path1 R 3 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq * path1 R 1 (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - 3 * C iq ip * P iq iq * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq ^ (2 : ℕ) * P ip iq * P iq ip * ci ν ^ (4 : ℕ) / 256 - C iq iq *
      P ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 64 - C iq iq * P ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + C iq iq * P ip iq * pathW (rowS C 1)
      [R 3, R 3, R 3] (colS P 0) * ci ν / 4 + C iq iq * P ip iq * pathW (rowS P 1) [R 1, R 1,
      R 1] (colS C 0) * ci ν / 4 - C iq iq * P iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 64 - C iq iq * P iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 64 + C iq iq * P iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 + C iq iq * P iq ip * pathSq R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 - C iq iq * P iq iq * pathSq R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * P iq iq * pathSq R 3 (rowS C 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * P iq iq * pathSq R 1 (rowS P 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * P iq iq * pathSq R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 8 - P ip ip ^ (2 : ℕ) * P ip iq * M iq ip * ci ν ^ (4 : ℕ) / 32 - 3 *
      P ip ip * P ip iq * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - 3 * P ip ip *
      P ip iq * path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * P ip ip * P ip iq *
      path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P ip ip * P ip iq *
      pathSq R 3 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - P ip ip * P ip iq *
      pathSq R 5 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - P ip ip * P ip iq *
      pathSq R 1 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - P ip ip ^ (2 : ℕ) * P iq ip *
      M ip iq * ci ν ^ (4 : ℕ) / 128 + P ip ip * P iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + P ip ip * M ip iq * path1 R 1 (rowS P 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 + P ip ip * M iq ip * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 256 -
      P ip iq ^ (2 : ℕ) * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 64 + P ip iq * P iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 64 - P ip iq * P iq ip *
      path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 64 - P ip iq * P iq ip *
      path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 64 - P ip iq * P iq ip *
      path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
      pathSq R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - P ip iq * P iq ip *
      pathSq R 3 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq * P iq ip *
      pathSq R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - P ip iq * P iq ip *
      pathSq R 5 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq * P iq ip *
      pathSq R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - P ip iq * P iq ip *
      pathSq R 1 (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + 3 * P ip iq * P iq iq ^ (2 : ℕ) *
      M iq ip * ci ν ^ (4 : ℕ) / 32 - 3 * P ip iq * P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq * path1 R 3 (rowS C 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - 3 * P ip iq * P iq iq * path1 R 3 (rowS M 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq * path1 R 5 (rowS M 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 + P ip iq * P iq iq * path1 R 1 (rowS P 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 16 - 3 * P ip iq * P iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * P iq iq * pathSq R 1 (rowS C 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq iq * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq iq * pathSq R (-1) (rowS P 1) (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * path1 R 1 (rowS P 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * M ip ip * pathSq R 1 (rowS P 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M iq ip * path1 R 3 (rowS P 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq ip * pathSq R 3 (rowS P 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 + P ip iq * M iq ip * pathSq R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 + P ip iq * M iq ip * pathW (rowS P 1) [R 1, R 1, R 1] (colS P 1) *
      ci ν / 4 + P ip iq * M iq iq * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - 5 *
      P ip iq * M iq iq * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 288 - P ip iq *
      M iq iq * pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - P iq ip *
      P iq iq ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 64 - P iq ip * P iq iq *
      path1 R 1 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P iq ip * P iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * P iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * P iq iq *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - P iq ip * P iq iq *
      path1 R (-1) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - P iq ip * P iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M ip iq *
      path1 R (-1) (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 64 + P iq ip * M ip iq *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - P iq iq * M ip iq *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq ip *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 24 + P iq iq * M iq iq *
      path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 - P iq iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - 3 * C ip ip * C ip iq * P ip ip *
      P iq ip * ci ν ^ (4 : ℕ) / 128 + 5 * C ip ip * C ip iq * P iq ip * P iq iq *
      ci ν ^ (4 : ℕ) / 128 - 3 * C ip ip * C iq ip * P ip ip * P ip iq * ci ν ^ (4 : ℕ) / 128 + 11 *
      C ip ip * C iq ip * P ip iq * P iq iq * ci ν ^ (4 : ℕ) / 128 + C ip ip * C iq iq * P ip iq *
      P iq ip * ci ν ^ (4 : ℕ) / 128 - 3 * C ip iq * C iq ip * P ip iq * P iq ip *
      ci ν ^ (4 : ℕ) / 64 + 3 * C ip iq * C iq iq * P ip ip * P iq ip * ci ν ^ (4 : ℕ) / 128 - 5 *
      C ip iq * C iq iq * P iq ip * P iq iq * ci ν ^ (4 : ℕ) / 128 + 3 * C iq ip * C iq iq *
      P ip ip * P ip iq * ci ν ^ (4 : ℕ) / 128 - 11 * C iq ip * C iq iq * P ip iq * P iq iq *
      ci ν ^ (4 : ℕ) / 128 + P ip ip * P ip iq * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 32 - 5 *
      P ip ip * P ip iq * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 144 - P ip ip * P ip iq * P iq iq *
      M iq ip * ci ν ^ (4 : ℕ) / 16 + P ip ip * P iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 32 +
      P ip iq * P iq ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 288] (R 3 *ᵥ
      ((path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 + C ip ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 16 - C ip iq *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 4 - C iq iq * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      C iq iq * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - P ip iq * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 + P iq iq * path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip * P ip iq *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      P iq iq * ci ν ^ (3 : ℕ) / 8 - 7 * C ip iq * P ip iq * P iq ip * ci ν ^ (3 : ℕ) / 32 +
      C iq iq * P ip ip * P ip iq * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * P iq iq *
      ci ν ^ (3 : ℕ) / 8) • (colS C 0) + (path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) *
      ci ν / 4 + path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν / 4 +
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν / 4 - C ip iq *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      P ip iq * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - P ip iq *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 - P iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 - P iq ip * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 +
      P iq iq * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C ip ip * P ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 64 + C ip iq * P ip ip * P iq ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq *
      P iq ip * P iq iq * ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip ip * P ip iq *
      ci ν ^ (3 : ℕ) / 32 - C iq ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P ip iq *
      P iq ip * ci ν ^ (3 : ℕ) / 64) • (colS C 1) +
      (path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS P 1) * ci ν / 4 - 3 * P ip ip ^ (2 : ℕ) * P ip iq *
      ci ν ^ (3 : ℕ) / 32 + P ip ip * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 -
      P ip iq ^ (2 : ℕ) * P iq ip * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 +
      P ip iq * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - P ip iq *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P iq iq * path1 R 3 (rowS P 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 + P ip ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 16) • (colS M 0) +
      (P iq iq ^ (3 : ℕ) * ci ν ^ (3 : ℕ) / 48 + path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS P 1) *
      ci ν / 6 - P ip iq * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 - P ip iq *
      pathSq R 3 (rowS P 1) (colS P 0) * ci ν / 6 + P iq ip * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 12 + P iq iq * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 24 +
      P iq iq * path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 12 - P ip ip * P ip iq *
      P iq ip * ci ν ^ (3 : ℕ) / 18 + 7 * P ip iq * P iq ip * P iq iq * ci ν ^ (3 : ℕ) / 288) •
      (colS M 1) + (path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq * pathSq R (-1) (rowS P 1) (colS C 1) *
      ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - P ip iq * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν / 2 - P ip iq * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq ^ (2 : ℕ) * M iq iq *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      P iq iq * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      P ip ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 +
      P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 + P ip iq * P iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 4 - P iq ip * P iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 16) • (colS P 1) + (C ip iq * P ip ip ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν / 2 - P ip ip * path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 2 - P ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 - P ip iq * path1 R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 - C ip iq * P ip ip * P iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      P iq iq * ci ν ^ (2 : ℕ) / 4) • (R 3 *ᵥ (colS C 0)) + (-C iq iq * P iq iq ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 - P ip iq * path1 R 1 (rowS P 1) (colS C 0) *
      ci ν / 4 - P iq ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν / 4 - P iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 4 + C ip ip * P ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 16 + C ip iq * P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq ip *
      P iq iq * ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 8 - C iq ip *
      P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 8) • (R 3 *ᵥ (colS C 1)) + (-P ip ip ^ (2 : ℕ) *
      P ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq ^ (2 : ℕ) * P iq ip * ci ν ^ (2 : ℕ) / 16 - P ip iq *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4) • (R 3 *ᵥ (colS M 0)) + (-P ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 - P ip ip * P ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 12 - P ip iq * P iq ip * P iq iq * ci ν ^ (2 : ℕ) / 24) • (R 3 *ᵥ
      (colS M 1)) + (-path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) -
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) -
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) -
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) + C iq iq *
      pathSq R 1 (rowS C 0) (colS P 1) + C iq iq * pathSq R (-1) (rowS P 0) (colS C 1) + P ip iq *
      pathSq R 1 (rowS C 0) (colS C 0) + P ip iq * pathSq R 3 (rowS M 0) (colS P 0) + P ip iq *
      pathSq R (-1) (rowS P 0) (colS M 0) + C ip iq ^ (2 : ℕ) * P iq ip * ci ν ^ (2 : ℕ) / 4 +
      C ip iq * path1 R 1 (rowS C 0) (colS P 0) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + C ip iq * path1 R (-1) (rowS P 0) (colS C 0) *
      ci ν / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      P ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 - P iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (2 : ℕ) / 8 - P iq iq * path1 R 1 (rowS C 0) (colS C 1) * ci ν / 2 - P iq iq *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν / 2 - P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
      ci ν / 2 - M ip ip * path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 + M ip iq *
      path1 R (-1) (rowS P 0) (colS P 0) * ci ν / 4 - M ip iq * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν / 4 + M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq *
      P ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      C iq iq * P ip ip * ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 2 -
      P ip ip * P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 - P ip iq * P iq iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4) • (R 3 *ᵥ (colS P 0)) + (-C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν / 2 - C iq iq * path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν / 2 - P ip iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS P 1) * ci ν / 2 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 + C ip ip * C iq ip * P ip iq *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq *
      P iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 4 - P ip iq * P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 +
      P ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + P iq ip * P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 8) • (R 3 *ᵥ (colS P 1)) + (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
      P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) + (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) + (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) +
      (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 +
      P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))) +
      (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 -
      P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))) +
      (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
      P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 0))) + (C ip ip * P ip ip * P ip iq * ci ν / 2 + C iq iq * P ip ip * P ip iq *
      ci ν / 2) • (R 3 *ᵥ (R 3 *ᵥ (colS C 0))) + (C ip ip * P ip iq * P iq ip * ci ν / 4 + C iq iq *
      P ip iq * P iq ip * ci ν / 4) • (R 3 *ᵥ (R 3 *ᵥ (colS C 1))) + (C ip ip *
      path1 R 1 (rowS C 0) (colS P 1) + C ip ip * path1 R (-1) (rowS P 0) (colS C 1) + C iq iq *
      path1 R 1 (rowS C 0) (colS P 1) + C iq iq * path1 R (-1) (rowS P 0) (colS C 1) + P ip iq *
      path1 R 1 (rowS C 0) (colS C 0) + P ip iq * path1 R (-1) (rowS C 1) (colS C 1) + P ip iq *
      path1 R 3 (rowS M 0) (colS P 0) + P ip iq * path1 R 1 (rowS M 1) (colS P 1) + P ip iq *
      path1 R (-1) (rowS P 0) (colS M 0) + P ip iq * path1 R (-3) (rowS P 1) (colS M 1) - C ip ip *
      C ip iq * P ip ip * ci ν / 2 + C ip ip * C ip iq * P iq iq * ci ν / 2 - C ip iq * C iq iq *
      P ip ip * ci ν / 2 + C ip iq * C iq iq * P iq iq * ci ν / 2) • (R 3 *ᵥ (R 3 *ᵥ (colS P 0))) +
      (C iq iq ^ (2 : ℕ) * P iq iq * ci ν / 2 + C ip ip * C iq ip * P ip iq * ci ν / 2 + C iq ip *
      C iq iq * P ip iq * ci ν / 2 + P ip iq * P iq iq * M iq ip * ci ν / 2) • (R 3 *ᵥ (R 3 *ᵥ
      (colS P 1))) + (-P ip ip * P ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
      (colS C 0)))) + (-P ip iq * P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
      (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) +
      C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3
      *ᵥ (colS P 0)))) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 1)))) + (-P ip ip * P ip iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (colS P 0)))) + (-P ip iq * P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq ip * P ip iq * ci ν / 2 -
      C iq iq * P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 1)))) + (-P ip ip *
      P ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 0)))) + (-P ip iq * P iq ip *
      ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 1)))) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-P ip ip * P ip iq * ci ν / 2) •
      (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0)))) + (-P ip iq * P iq ip * ci ν / 4) • (R 3 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C iq ip * P ip iq * ci ν / 2 -
      C iq iq * P iq iq * ci ν / 2) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1)))) + (-P ip ip *
      P ip iq * ci ν / 2) • (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0)))) + (-P ip iq * P iq ip *
      ci ν / 4) • (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) +
      (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS C 1)))) + (-P ip ip * P ip iq * ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS M 0)))) + (-P ip iq * P iq ip * ci ν / 4) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS M 1)))) + (C ip iq * C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip *
      ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) +
      (-C ip ip ^ (2 : ℕ) * P ip iq - C iq iq ^ (2 : ℕ) * P ip iq - P ip iq ^ (2 : ℕ) * M iq ip -
      C ip ip * C iq iq * P ip iq) • (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (P iq iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (P iq iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (C ip ip * P ip iq +
      C iq iq * P ip iq) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0))))) + (P iq iq *
      ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (P iq iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (P iq iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (-C ip iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (P iq iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (-M ip iq *
      ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))))) + (-M iq iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))))) + (C ip ip *
      P ip iq + C iq iq * P ip iq) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (colS P 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (R 3 *ᵥ (colS P 0))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) •
      (R 3 *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) + (C ip ip * P ip iq + C iq iq *
      P ip iq) • (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) + (C iq iq ^ (2 : ℕ) +
      P ip iq * M iq ip) • (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) + (-P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) •
      (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) • (R 3
      *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (R 3 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (R 3 *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (C.toBlocks₂₂ *ᵥ (R 3
      *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ (R 3
      *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ (R 3
      *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (M.toBlocks₂₂ *ᵥ
      (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (P.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (P.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (P.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1))))))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 1))))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC4m3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c4(-1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC4m1` is a polynomial in the same atoms, through `R(1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC4m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC4m1 ν R C P M) =
      Sum.elim ![0, pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 + pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 + pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - C ip iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      C ip iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      C iq iq ^ (2 : ℕ) * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) * ci ν / 2 +
      C iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 -
      C iq iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 - C iq iq *
      pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 - C iq iq *
      pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 - C iq iq *
      pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 - C iq iq *
      pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 - C iq iq *
      pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      pathW (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 - P ip iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - P ip iq *
      pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - P ip iq *
      pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - P ip iq *
      pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - P iq ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      P iq iq ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 -
      P iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 +
      P iq iq ^ (2 : ℕ) * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 -
      P iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 - M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 -
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R 3 (rowS M 1) (colS P 0) * ci ν / 2 -
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 1) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 1) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 -
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS P 1) * path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 1) (colS P 1) * pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 -
      path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 +
      path1 R 3 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 3 (rowS M 1) (colS C 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS P 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 3 (rowS M 1) (colS P 0) * ci ν / 2 -
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 -
      path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS P 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS P 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 -
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip ip ^ (2 : ℕ) * C ip iq * P iq ip * ci ν ^ (4 : ℕ) / 16 + C ip ip * C ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * C ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip ^ (2 : ℕ) * C iq ip *
      P ip iq * ci ν ^ (4 : ℕ) / 16 + C ip ip * C iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * path1 R 3 (rowS M 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * pathSq R 1 (rowS C 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip iq * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip iq * pathSq R (-1) (rowS P 1) (colS M 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip iq * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) *
      ci ν / 2 + C ip ip * P ip iq * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) * ci ν / 2 +
      C ip ip * P ip iq * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 +
      C ip ip * P iq ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip *
      P iq ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip ^ (2 : ℕ) * P ip iq *
      ci ν ^ (4 : ℕ) / 16 + C ip iq ^ (2 : ℕ) * C iq ip * P iq ip * ci ν ^ (4 : ℕ) / 16 + C ip iq *
      C iq ip * path1 R 1 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      path1 R (-1) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq ^ (2 : ℕ) *
      P iq ip * ci ν ^ (4 : ℕ) / 16 - C ip iq * C iq iq * path1 R 1 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * path1 R (-1) (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq iq * pathSq R 1 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq * pathSq R (-1) (rowS P 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 8 + C ip iq *
      P ip ip * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip *
      pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip *
      pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P iq ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (4 : ℕ) / 16 + C ip iq * P iq ip * path1 R (-1) (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq ip * path1 R 1 (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq ip * path1 R 1 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq ip * path1 R 3 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq ip * path1 R (-3) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 32 - C ip iq *
      P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq *
      path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * M ip ip *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq ip *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * C iq iq ^ (2 : ℕ) *
      P ip iq * ci ν ^ (4 : ℕ) / 16 - C iq ip * C iq iq * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * C iq iq * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq * pathSq R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq * pathSq R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 32 + C iq ip *
      P ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq ^ (2 : ℕ) *
      M iq ip * ci ν ^ (4 : ℕ) / 4 + C iq ip * P ip iq * path1 R 1 (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * path1 R 1 (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 + C iq ip * P ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq * path1 R 3 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * path1 R 3 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 + C iq ip * P ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * path1 R (-1) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 + C iq ip * P ip iq * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq * pathSq R 1 (rowS C 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * pathSq R 1 (rowS C 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * pathSq R 3 (rowS M 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * pathSq R 3 (rowS M 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * pathSq R (-1) (rowS P 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * pathSq R (-1) (rowS P 1) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P iq iq * path1 R 1 (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq iq * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq iq * path1 R 3 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq iq * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip iq * path1 R (-1) (rowS P 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq * path1 R 1 (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * path1 R 3 (rowS M 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) *
      ci ν / 2 + C iq iq * P ip iq * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) * ci ν / 2 +
      C iq iq * P ip iq * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 -
      C iq iq * P iq ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq *
      P iq ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P iq iq *
      pathSq R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P iq iq *
      pathSq R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P iq iq *
      pathSq R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * M ip iq *
      pathSq R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C iq iq * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq iq *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq * M iq iq *
      pathSq R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq *
      path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - P ip ip * P ip iq *
      path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip ip * P ip iq *
      pathSq R 1 (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq *
      pathSq R 3 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip * P iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * P iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - P ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - 3 * P ip iq * P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - 3 * P ip iq * P iq ip *
      path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * P iq ip *
      pathSq R 1 (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip iq * P iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * P iq ip *
      pathSq R 3 (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq *
      pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq *
      pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M ip ip *
      pathSq R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M ip ip *
      pathSq R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) * ci ν / 2 + P ip iq * M iq ip * pathW (rowS P 1)
      [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 + P ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - 3 * P ip iq * M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * P ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq iq *
      pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - P ip iq * M iq iq *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip * P iq iq *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * P iq iq *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * P iq iq *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * P iq iq *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip iq *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip * M ip iq *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - 3 * P iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - 3 * P iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M ip iq *
      path1 R (-1) (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M ip iq *
      path1 R (-3) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq iq *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq iq *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * C ip iq * C iq ip *
      P ip ip * ci ν ^ (4 : ℕ) / 8 + C ip ip * C ip iq * C iq iq * P iq ip * ci ν ^ (4 : ℕ) / 8 +
      C ip ip * C iq ip * C iq iq * P ip iq * ci ν ^ (4 : ℕ) / 8 - 3 * C ip ip * P ip ip * P iq ip *
      M ip iq * ci ν ^ (4 : ℕ) / 64 - C ip ip * P ip iq * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 128 +
      3 * C ip ip * P iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 64 + C ip iq * C iq ip *
      C iq iq * P ip ip * ci ν ^ (4 : ℕ) / 8 - C ip iq * P ip ip * P iq ip * M ip ip *
      ci ν ^ (4 : ℕ) / 32 + C ip iq * P ip ip * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 - 3 *
      C ip iq * P ip ip * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 16 - 17 * C ip iq * P ip iq *
      P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 64 - C ip iq * P iq ip * P iq iq * M ip ip *
      ci ν ^ (4 : ℕ) / 32 - 3 * C ip iq * P iq ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 64 +
      C iq ip * P ip ip * P ip iq * M ip ip * ci ν ^ (4 : ℕ) / 8 - 9 * C iq ip * P ip ip * P ip iq *
      M iq iq * ci ν ^ (4 : ℕ) / 64 + C iq ip * P ip ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 32 +
      3 * C iq ip * P ip iq * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 64 - C iq ip * P ip iq *
      P iq iq * M ip ip * ci ν ^ (4 : ℕ) / 16 + C iq ip * P ip iq * P iq iq * M iq iq *
      ci ν ^ (4 : ℕ) / 64 + 3 * C iq iq * P ip ip * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 64 +
      C iq iq * P ip iq * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 128 - 3 * C iq iq * P iq ip *
      P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 64] (R 1 *ᵥ
      ((path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq * pathSq R (-1) (rowS P 1) (colS C 1) *
      ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - P ip iq * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν / 2 - P ip iq * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq ^ (2 : ℕ) * M iq iq *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      P iq iq * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      P ip ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 +
      P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 + P ip iq * P iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 4 - P iq ip * P iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 16) • (colS C 1) +
      (path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 + C ip ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 16 - C ip iq *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 4 - C iq iq * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      C iq iq * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - P ip iq * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 + P iq iq * path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip * P ip iq *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      P iq iq * ci ν ^ (3 : ℕ) / 8 - 7 * C ip iq * P ip iq * P iq ip * ci ν ^ (3 : ℕ) / 32 +
      C iq iq * P ip ip * P ip iq * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * P iq iq *
      ci ν ^ (3 : ℕ) / 8) • (colS M 0) + (path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) *
      ci ν / 4 + path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν / 4 +
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν / 4 - C ip iq *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      P ip iq * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - P ip iq *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 - P iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 - P iq ip * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 +
      P iq iq * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C ip ip * P ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 64 + C ip iq * P ip ip * P iq ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq *
      P iq ip * P iq iq * ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip ip * P ip iq *
      ci ν ^ (3 : ℕ) / 32 - C iq ip * P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P ip iq *
      P iq ip * ci ν ^ (3 : ℕ) / 64) • (colS M 1) +
      (-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν / 2 - C ip ip ^ (2 : ℕ) *
      C ip iq * ci ν ^ (3 : ℕ) / 8 + C ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      C ip ip * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq ^ (2 : ℕ) *
      C iq ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * pathSq R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - P iq iq * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * C iq iq *
      ci ν ^ (3 : ℕ) / 4 - 3 * C ip ip * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 + C ip ip *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 +
      C ip ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * M ip ip *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip iq *
      M iq ip * ci ν ^ (3 : ℕ) / 4 + 3 * C ip iq * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 -
      C ip iq * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * M ip iq *
      ci ν ^ (3 : ℕ) / 16 + 3 * C iq iq * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C iq iq *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 -
      C iq iq * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8) • (colS P 0) +
      (-path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) -
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) -
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) -
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) + C iq iq *
      pathSq R 1 (rowS C 0) (colS P 1) + C iq iq * pathSq R (-1) (rowS P 0) (colS C 1) + P ip iq *
      pathSq R 1 (rowS C 0) (colS C 0) + P ip iq * pathSq R 3 (rowS M 0) (colS P 0) + P ip iq *
      pathSq R (-1) (rowS P 0) (colS M 0) + C ip iq ^ (2 : ℕ) * P iq ip * ci ν ^ (2 : ℕ) / 4 +
      C ip iq * path1 R 1 (rowS C 0) (colS P 0) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + C ip iq * path1 R (-1) (rowS P 0) (colS C 0) *
      ci ν / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      P ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 - P iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (2 : ℕ) / 8 - P iq iq * path1 R 1 (rowS C 0) (colS C 1) * ci ν / 2 - P iq iq *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν / 2 - P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
      ci ν / 2 - M ip ip * path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 + M ip iq *
      path1 R (-1) (rowS P 0) (colS P 0) * ci ν / 4 - M ip iq * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν / 4 + M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq *
      P ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      C iq iq * P ip ip * ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 2 -
      P ip ip * P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 - P ip iq * P iq iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4) • (R 1 *ᵥ (colS C 0)) + (-C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν / 2 - C iq iq * path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν / 2 - P ip iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS P 1) * ci ν / 2 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 + C ip ip * C iq ip * P ip iq *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq *
      P iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 4 - P ip iq * P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 +
      P ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + P iq ip * P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 8) • (R 1 *ᵥ (colS C 1)) + (C ip iq * P ip ip ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν / 2 - P ip ip * path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 2 - P ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 - P ip iq * path1 R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 - C ip iq * P ip ip * P iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      P iq iq * ci ν ^ (2 : ℕ) / 4) • (R 1 *ᵥ (colS M 0)) + (-C iq iq * P iq iq ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 - P ip iq * path1 R 1 (rowS P 1) (colS C 0) *
      ci ν / 4 - P iq ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν / 4 - P iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 4 + C ip ip * P ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 16 + C ip iq * P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq ip *
      P iq iq * ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 8 - C iq ip *
      P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 8) • (R 1 *ᵥ (colS M 1)) + (-C ip iq ^ (2 : ℕ) *
      C iq ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν / 2 + C ip iq * path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 + C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν / 2 + M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 2 - C ip ip * C ip iq * C iq iq *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip ip * M ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip iq *
      M iq ip * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      P iq iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * M ip iq * ci ν ^ (2 : ℕ) / 4 -
      C iq iq * P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P ip iq * M ip ip *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 4) • (R 1 *ᵥ (colS P 0)) +
      (-path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) -
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) -
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) -
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) -
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) -
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) + C iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) + C iq iq * pathSq R 1 (rowS M 1) (colS P 1) + C iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) + P ip iq * pathSq R (-1) (rowS C 1) (colS M 0) +
      P ip iq * pathSq R 1 (rowS M 1) (colS C 0) + C ip iq * path1 R (-1) (rowS C 1) (colS C 0) *
      ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS P 0) * ci ν / 2 + C ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν / 2 + C iq ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + C iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * ci ν / 2 + P iq iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 1) * ci ν / 2 + P iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + M ip iq * path1 R (-1) (rowS C 1) (colS P 0) *
      ci ν / 4 + M ip iq * path1 R (-3) (rowS P 1) (colS C 0) * ci ν / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + M iq iq * path1 R (-1) (rowS C 1) (colS P 1) *
      ci ν / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 + M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) * ci ν / 2 - C ip ip * C ip iq * C iq ip *
      ci ν ^ (2 : ℕ) / 4 - C ip ip * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 + C ip iq * C iq ip *
      C iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq * M ip ip *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (R 1 *ᵥ (colS P 1)) + (path1 R 1 (rowS C 1) (colS P 1) *
      ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS C 1))) + (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * P ip iq *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS M 0))) + (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 1) (colS P 1) *
      ci ν / 4 - P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) +
      (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 -
      C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) +
      (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 +
      P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) +
      (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 -
      P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) +
      (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 0))) + (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) +
      (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 - path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 + C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 +
      C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip iq * ci ν ^ (2 : ℕ) / 16) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) +
      (C ip ip * path1 R 1 (rowS C 0) (colS P 1) + C ip ip * path1 R (-1) (rowS P 0) (colS C 1) +
      C iq iq * path1 R 1 (rowS C 0) (colS P 1) + C iq iq * path1 R (-1) (rowS P 0) (colS C 1) +
      P ip iq * path1 R 1 (rowS C 0) (colS C 0) + P ip iq * path1 R (-1) (rowS C 1) (colS C 1) +
      P ip iq * path1 R 3 (rowS M 0) (colS P 0) + P ip iq * path1 R 1 (rowS M 1) (colS P 1) +
      P ip iq * path1 R (-1) (rowS P 0) (colS M 0) + P ip iq * path1 R (-3) (rowS P 1) (colS M 1) -
      C ip ip * C ip iq * P ip ip * ci ν / 2 + C ip ip * C ip iq * P iq iq * ci ν / 2 - C ip iq *
      C iq iq * P ip ip * ci ν / 2 + C ip iq * C iq iq * P iq iq * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ
      (colS C 0))) + (C iq iq ^ (2 : ℕ) * P iq iq * ci ν / 2 + C ip ip * C iq ip * P ip iq *
      ci ν / 2 + C iq ip * C iq iq * P ip iq * ci ν / 2 + P ip iq * P iq iq * M iq ip * ci ν / 2) •
      (R 1 *ᵥ (R 1 *ᵥ (colS C 1))) + (C ip ip * P ip ip * P ip iq * ci ν / 2 + C iq iq * P ip ip *
      P ip iq * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ (colS M 0))) + (C ip ip * P ip iq * P iq ip * ci ν / 4 +
      C iq iq * P ip iq * P iq ip * ci ν / 4) • (R 1 *ᵥ (R 1 *ᵥ (colS M 1))) + (-C ip iq *
      C iq iq ^ (2 : ℕ) * ci ν / 2 - C ip ip * P ip iq * M ip ip * ci ν / 2 - C ip iq * P ip iq *
      M iq ip * ci ν / 2 - C iq iq * P ip iq * M ip ip * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ (colS P 0))) +
      (2 * C iq iq * path1 R (-1) (rowS C 1) (colS C 1) + 2 * C iq iq *
      path1 R 1 (rowS M 1) (colS P 1) + 2 * C iq iq * path1 R (-3) (rowS P 1) (colS M 1) + P ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) + M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) - C ip iq *
      C iq ip * C iq iq * ci ν - C ip iq * P ip ip * M iq ip * ci ν / 2 + C ip iq * P iq iq *
      M iq ip * ci ν / 2 - C iq ip * P ip iq * M ip ip * ci ν / 2 + C iq ip * P ip iq * M iq iq *
      ci ν / 2 - C iq iq * P iq ip * M ip iq * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ (colS P 1))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) +
      (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1
      *ᵥ (colS C 1)))) + (-P ip ip * P ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (colS M 0)))) + (-P ip iq * P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (colS M 1)))) + (C ip iq * C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (C.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip *
      ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) +
      (-P ip ip * P ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS C 0)))) + (-P ip iq *
      P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS C 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) +
      (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3
      *ᵥ (colS P 1)))) + (C ip iq * C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip *
      ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) +
      C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (R (-1) *ᵥ (colS M 0)))) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS P 0)))) + (C iq iq * M iq iq * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq ip * P ip iq * ci ν / 2 -
      C iq iq * P iq iq * ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1)))) + (-P ip ip *
      P ip iq * ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0)))) + (-P ip iq * P iq ip *
      ci ν / 4) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1)))) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-P ip ip * P ip iq * ci ν / 2) •
      (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0)))) + (-P ip iq * P iq ip * ci ν / 4) • (R 1 *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C iq ip * P ip iq * ci ν / 2 -
      C iq iq * P iq iq * ci ν / 2) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1)))) + (C ip iq *
      C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) +
      (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS P 0)))) + (C iq iq * M iq iq * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS P 1)))) + (-C ip ip ^ (2 : ℕ) * P ip iq - C iq iq ^ (2 : ℕ) * P ip iq -
      P ip iq ^ (2 : ℕ) * M iq ip - C ip ip * C iq iq * P ip iq) • (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (colS C 0)))) + (-C iq iq ^ (3 : ℕ) - C ip ip * P ip iq * M iq ip - 2 * C iq iq * P ip iq *
      M iq ip) • (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))))) + (-M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq *
      M iq ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) + (P iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (P iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (C ip ip * P ip iq +
      C iq iq * P ip iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0))))) + (-C ip iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) +
      (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 1))))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS P 0))))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS P 1))))) + (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (colS P 0))))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS C 0))))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq +
      C iq iq * P ip iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C ip ip * P ip iq + C iq iq * P ip iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (colS C 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (R 1 *ᵥ (colS P 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ
      (R 3 *ᵥ (R 3 *ᵥ (colS P 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq + C iq iq *
      P ip iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C ip ip *
      P ip iq + C iq iq * P ip iq) • (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 1 *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ
      (R 3 *ᵥ (colS P 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 1 *ᵥ
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1
      *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3
      *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (P.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) +
      (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) +
      (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) +
      (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1)))))) + (-P ip iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS C 0)))))) + (-C iq iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1)))))) + (-P ip iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (colS P 0)))))) + (-C iq iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1)))))) + (-P ip iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 0)))))) + (-P ip iq) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
      (colS P 0)))))) + (-P ip iq) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS C 0)))))) + (-C iq iq) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1)))))) + (-C iq iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1)))))) + (-P ip iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 0)))))) + (-P ip iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS C 0)))))) + (-C iq iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1)))))) + (-C iq iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1)))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS C 1))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 1))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ
      (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) +
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS P 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC4m1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c4(1)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC4p1` is a polynomial in the same atoms, through `R(-1)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC4p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC4p1 ν R C P M) =
      Sum.elim ![-pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 - pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 - pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 - pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 2 + C ip ip ^ (3 : ℕ) * C ip iq * ci ν ^ (4 : ℕ) / 16 - C ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      C iq iq ^ (3 : ℕ) * ci ν ^ (4 : ℕ) / 16 + C ip iq ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq ^ (2 : ℕ) *
      path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      C iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 -
      C iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      C iq iq ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 -
      C iq iq * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq ^ (2 : ℕ) *
      pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      C iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 2 +
      C iq iq * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 +
      C iq iq * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 + C iq iq *
      pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + C iq iq *
      pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 + C iq iq *
      pathW (rowS C 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + C iq iq *
      pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + C iq iq *
      pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 -
      P ip ip ^ (2 : ℕ) * path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 48 + P ip ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      P ip iq ^ (2 : ℕ) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 -
      P ip iq ^ (2 : ℕ) * pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 + P ip iq *
      pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 -
      P iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      M ip ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      M ip iq ^ (2 : ℕ) * path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + M ip iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      M iq iq ^ (2 : ℕ) * path1 R (-3) (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + M iq iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 +
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 +
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 12 - path1 R 1 (rowS M 1) (colS P 1) * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) (rowS C 0) (colS C 1) *
      ci ν / 2 + path1 R 1 (rowS M 1) (colS P 1) * pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 +
      path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 +
      path1 R (-1) (rowS P 0) (colS C 1) * pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 +
      path1 R (-3) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 +
      path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 - 3 *
      C ip ip * C ip iq ^ (2 : ℕ) * C iq ip * ci ν ^ (4 : ℕ) / 16 - 3 * C ip ip ^ (2 : ℕ) *
      C ip iq * C iq iq * ci ν ^ (4 : ℕ) / 16 + 3 * C ip ip * C ip iq * C iq iq ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 16 - C ip ip * C ip iq * path1 R (-1) (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 4 + C ip ip * C ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 - C ip ip * C ip iq * path1 R 1 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 4 + C ip ip * C ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 - C ip ip * C ip iq * path1 R (-3) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 4 + C ip ip * C ip iq * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip ip * C iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip ip * C iq iq * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip ip * C iq iq * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq iq * pathSq R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq iq * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq iq * pathSq R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + 7 * C ip ip ^ (2 : ℕ) * P ip ip * M ip iq * ci ν ^ (4 : ℕ) / 128 - 3 *
      C ip ip * P ip ip * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip *
      P ip ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip ^ (2 : ℕ) *
      P ip iq * M ip ip * ci ν ^ (4 : ℕ) / 16 + C ip ip ^ (2 : ℕ) * P ip iq * M iq iq *
      ci ν ^ (4 : ℕ) / 16 + C ip ip * P ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq * path1 R 1 (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * pathW (rowS C 0) [R (-1), R (-1),
      R (-1)] (colS M 0) * ci ν / 2 - C ip ip * P ip iq * pathW (rowS M 0) [R 1, R 1,
      R 1] (colS C 0) * ci ν / 2 - C ip ip ^ (2 : ℕ) * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 16 +
      C ip ip * P iq iq * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip *
      P iq iq * path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + 3 * C ip iq ^ (2 : ℕ) * C iq ip *
      C iq iq * ci ν ^ (4 : ℕ) / 16 + C ip iq * C iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip iq * C iq ip * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip iq * C iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq ip * pathSq R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip * pathSq R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq * path1 R (-1) (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip iq * C iq iq * path1 R 1 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 + C ip iq * C iq iq * path1 R (-3) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq iq * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq iq * pathSq R (-1) (rowS C 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq * pathSq R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * pathSq R 1 (rowS M 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq * pathSq R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * pathSq R (-3) (rowS P 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq * pathSq R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + 3 * C ip iq ^ (2 : ℕ) * P ip ip * M iq ip * ci ν ^ (4 : ℕ) / 32 +
      C ip iq * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq *
      P ip ip * path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq ^ (2 : ℕ) * P iq ip *
      M ip ip * ci ν ^ (4 : ℕ) / 32 + C ip iq ^ (2 : ℕ) * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 32 +
      C ip iq * P iq ip * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C ip iq *
      P iq ip * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq ^ (2 : ℕ) * P iq iq *
      M iq ip * ci ν ^ (4 : ℕ) / 8 - C ip iq * P iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq * path1 R (-1) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq * path1 R 1 (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq * path1 R 1 (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq iq * pathSq R (-1) (rowS C 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * P iq iq * pathSq R 1 (rowS M 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M ip ip * path1 R (-1) (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M ip ip * path1 R (-3) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip iq * path1 R 1 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip iq * path1 R (-1) (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * M ip iq * path1 R (-1) (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip iq * path1 R (-3) (rowS P 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip * path1 R (-1) (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip * path1 R (-3) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq * path1 R (-1) (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq iq * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq iq * path1 R (-1) (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq * path1 R (-3) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq iq * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq iq * path1 R (-3) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 - C iq ip * P ip iq * path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq * pathSq R (-1) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * pathSq R 1 (rowS M 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * path1 R (-1) (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq * path1 R (-3) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 + 7 * C iq iq ^ (2 : ℕ) * P ip ip * M ip iq * ci ν ^ (4 : ℕ) / 128 + 3 *
      C iq iq * P ip ip * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq iq *
      P ip ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq iq * P ip ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq * P ip ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq ^ (2 : ℕ) * P ip iq *
      M ip ip * ci ν ^ (4 : ℕ) / 16 + C iq iq ^ (2 : ℕ) * P ip iq * M iq iq * ci ν ^ (4 : ℕ) / 16 -
      C iq iq * P ip iq * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq *
      P ip iq * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P ip iq *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 - C iq iq * P ip iq *
      pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) * ci ν / 2 - C iq iq ^ (2 : ℕ) * P iq iq *
      M ip iq * ci ν ^ (4 : ℕ) / 16 - C iq iq * P iq iq * path1 R (-1) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq iq * path1 R 1 (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq iq * P iq iq * pathSq R (-1) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq * pathSq R 1 (rowS M 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * M ip ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * M ip ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq iq * M ip ip * pathSq R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq iq * M ip ip * pathSq R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + 3 * C iq iq * M ip iq * path1 R (-1) (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + 3 * C iq iq * M ip iq * path1 R (-3) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * M ip iq * pathSq R (-1) (rowS C 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * M ip iq * pathSq R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * M ip iq * pathSq R (-3) (rowS P 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * M ip iq * pathSq R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq iq * path1 R (-1) (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq iq * path1 R (-3) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq iq * pathSq R (-1) (rowS C 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq iq * pathSq R (-3) (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + 3 * P ip ip * P ip iq * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 +
      P ip ip * P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 + 3 * P ip ip * P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P ip ip * P ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P ip iq *
      pathSq R 1 (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - 7 * P ip ip * P iq ip *
      M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 128 + P ip ip * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
      M ip iq * ci ν ^ (4 : ℕ) / 96 + P ip ip * M ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip ip * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip ip * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 + P ip ip ^ (2 : ℕ) * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 96 - P ip ip *
      M ip iq * path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + 3 * P ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * P ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * P ip ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P ip iq * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - P ip iq * P iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 24 + P ip iq * P iq ip *
      pathSq R 1 (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq iq *
      M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 16 + P ip iq * P iq iq * M iq iq ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 32 - P ip iq * P iq iq * path1 R 1 (rowS M 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq iq * path1 R (-3) (rowS M 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 - P ip iq ^ (2 : ℕ) * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 4 - P ip iq *
      M ip ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M ip ip *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M ip ip *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M ip ip *
      pathSq R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M ip ip *
      pathSq R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M ip ip *
      pathSq R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M ip ip *
      pathSq R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M ip ip *
      pathSq R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M ip ip *
      pathSq R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip iq * M ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M ip iq *
      pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M ip iq *
      pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq ^ (2 : ℕ) * M iq ip *
      M iq iq * ci ν ^ (4 : ℕ) / 4 - P ip iq * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip * pathSq R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip * pathW (rowS C 0) [R (-1), R (-1),
      R (-1)] (colS C 1) * ci ν / 2 - P ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1,
      R 1] (colS P 1) * ci ν / 2 - P ip iq * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
      R (-3)] (colS M 1) * ci ν / 2 - P ip iq * M iq iq * path1 R (-1) (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip iq * M iq iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq iq * path1 R (-3) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq iq * path1 R 1 (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip iq * M iq iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq iq * path1 R (-1) (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq iq * path1 R (-3) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip iq * M iq iq * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq iq * path1 R (-5) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 + P iq ip * P iq iq * M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 16 + 3 *
      P iq ip * M ip iq * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + 3 * P iq ip *
      M ip iq * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + 3 * P iq ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M ip iq *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M ip iq *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq ^ (2 : ℕ) * M ip ip *
      M ip iq * ci ν ^ (4 : ℕ) / 32 - P iq iq * M ip ip * path1 R 1 (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip ip * path1 R 3 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 8 - P iq iq ^ (2 : ℕ) * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 32 + P iq iq *
      M ip iq * path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip iq *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M ip iq *
      path1 R (-1) (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq iq *
      path1 R (-3) (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 24 - M ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + M ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * C ip iq * P ip ip *
      M ip ip * ci ν ^ (4 : ℕ) / 64 + 3 * C ip ip * C ip iq * P ip ip * M iq iq *
      ci ν ^ (4 : ℕ) / 64 + C ip ip * C ip iq * P ip iq * M iq ip * ci ν ^ (4 : ℕ) / 4 - 13 *
      C ip ip * C ip iq * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 64 + C ip ip * C ip iq * P iq iq *
      M ip ip * ci ν ^ (4 : ℕ) / 16 + 3 * C ip ip * C iq ip * P ip iq * M ip iq *
      ci ν ^ (4 : ℕ) / 64 - 7 * C ip ip * C iq iq * P ip ip * M ip iq * ci ν ^ (4 : ℕ) / 64 +
      C ip ip * C iq iq * P ip iq * M ip ip * ci ν ^ (4 : ℕ) / 8 - C ip ip * C iq iq * P ip iq *
      M iq iq * ci ν ^ (4 : ℕ) / 8 + C ip ip * C iq iq * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 8 -
      C ip iq * C iq ip * P ip ip * M ip iq * ci ν ^ (4 : ℕ) / 16 + 7 * C ip iq * C iq ip *
      P ip iq * M ip ip * ci ν ^ (4 : ℕ) / 32 - 5 * C ip iq * C iq ip * P ip iq * M iq iq *
      ci ν ^ (4 : ℕ) / 32 + C ip iq * C iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 32 + 3 *
      C ip iq * C iq iq * P ip ip * M ip ip * ci ν ^ (4 : ℕ) / 64 - 3 * C ip iq * C iq iq *
      P ip ip * M iq iq * ci ν ^ (4 : ℕ) / 64 - C ip iq * C iq iq * P ip iq * M iq ip *
      ci ν ^ (4 : ℕ) / 4 + 13 * C ip iq * C iq iq * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 64 -
      C ip iq * C iq iq * P iq iq * M ip ip * ci ν ^ (4 : ℕ) / 16 - 3 * C iq ip * C iq iq *
      P ip iq * M ip iq * ci ν ^ (4 : ℕ) / 64 - P ip ip * P ip iq * M ip ip * M iq iq *
      ci ν ^ (4 : ℕ) / 32 + 5 * P ip ip * P ip iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 32 +
      P ip ip * P iq iq * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 32 + 17 * P ip iq * P iq ip *
      M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 192 - 17 * P ip iq * P iq ip * M ip iq * M iq iq *
      ci ν ^ (4 : ℕ) / 192 - 11 * P ip iq * P iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 64, 0]
      (R (-1) *ᵥ ((-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν / 2 - C ip ip ^ (2 : ℕ) *
      C ip iq * ci ν ^ (3 : ℕ) / 8 + C ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      C ip ip * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq ^ (2 : ℕ) *
      C iq ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * pathSq R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - P iq iq * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * C iq iq *
      ci ν ^ (3 : ℕ) / 4 - 3 * C ip ip * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 + C ip ip *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 +
      C ip ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * M ip ip *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip iq *
      M iq ip * ci ν ^ (3 : ℕ) / 4 + 3 * C ip iq * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 -
      C ip iq * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * M ip iq *
      ci ν ^ (3 : ℕ) / 16 + 3 * C iq iq * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C iq iq *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 -
      C iq iq * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8) • (colS C 0) +
      (path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 +
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 +
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq * pathSq R (-1) (rowS P 1) (colS C 1) *
      ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - P ip iq * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν / 2 - P ip iq * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq ^ (2 : ℕ) * M iq iq *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      P iq iq * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      P ip ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 - P ip ip * P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 +
      P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 + P ip iq * P iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 4 - P iq ip * P iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 16) • (colS M 1) +
      (-path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν / 4 -
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν / 4 -
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν / 4 -
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν / 4 - C ip ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (3 : ℕ) / 64 + C ip ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 + C ip ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      C ip iq ^ (2 : ℕ) * M iq ip * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (3 : ℕ) / 64 - C iq iq * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 -
      C iq iq * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + C iq iq *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + P ip ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + 3 * P ip iq * M ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 32 - P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + P iq ip * M ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 64 - P iq iq * path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      M ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - 3 * C ip ip * C ip iq * M ip ip *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 + C ip ip * C iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * C iq iq * M ip ip * ci ν ^ (3 : ℕ) / 32 +
      C ip iq * C iq iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 24 - P ip ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 48 - P ip iq * M ip ip *
      M iq iq * ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 + P iq iq *
      M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 16) • (colS P 0) +
      (-path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν / 2 + C ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + C iq iq *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 - P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + P iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - P iq iq * M iq iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 16 - P iq iq * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      P iq iq * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C ip iq * C iq ip *
      M ip ip * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * M iq iq * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq * M ip iq * ci ν ^ (3 : ℕ) / 32 -
      P ip ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 16 + P ip iq * M ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 - P iq ip * M ip ip *
      M ip iq * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 48 + 3 *
      P iq iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32) • (colS P 1) + (-C ip iq ^ (2 : ℕ) *
      C iq ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν / 2 + C ip iq * path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 + C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν / 2 + M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 2 - C ip ip * C ip iq * C iq iq *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip ip * M ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip iq *
      M iq ip * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      P iq iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * M ip iq * ci ν ^ (2 : ℕ) / 4 -
      C iq iq * P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P ip iq * M ip ip *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 4) • (R (-1) *ᵥ (colS C 0)) +
      (-path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) -
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) -
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) -
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) -
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) -
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) + C iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) + C iq iq * pathSq R 1 (rowS M 1) (colS P 1) + C iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) + P ip iq * pathSq R (-1) (rowS C 1) (colS M 0) +
      P ip iq * pathSq R 1 (rowS M 1) (colS C 0) + C ip iq * path1 R (-1) (rowS C 1) (colS C 0) *
      ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS P 0) * ci ν / 2 + C ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν / 2 + C iq ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + C iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * ci ν / 2 + P iq iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 1) * ci ν / 2 + P iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + M ip iq * path1 R (-1) (rowS C 1) (colS P 0) *
      ci ν / 4 + M ip iq * path1 R (-3) (rowS P 1) (colS C 0) * ci ν / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + M iq iq * path1 R (-1) (rowS C 1) (colS P 1) *
      ci ν / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 + M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) * ci ν / 2 - C ip ip * C ip iq * C iq ip *
      ci ν ^ (2 : ℕ) / 4 - C ip ip * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 + C ip iq * C iq ip *
      C iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq * M ip ip *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (R (-1) *ᵥ (colS C 1)) +
      (-path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 1) -
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) -
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) -
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) + C iq iq *
      pathSq R 1 (rowS C 0) (colS P 1) + C iq iq * pathSq R (-1) (rowS P 0) (colS C 1) + P ip iq *
      pathSq R 1 (rowS C 0) (colS C 0) + P ip iq * pathSq R 3 (rowS M 0) (colS P 0) + P ip iq *
      pathSq R (-1) (rowS P 0) (colS M 0) + C ip iq ^ (2 : ℕ) * P iq ip * ci ν ^ (2 : ℕ) / 4 +
      C ip iq * path1 R 1 (rowS C 0) (colS P 0) * ci ν / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + C ip iq * path1 R (-1) (rowS P 0) (colS C 0) *
      ci ν / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      P ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 - P iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (2 : ℕ) / 8 - P iq iq * path1 R 1 (rowS C 0) (colS C 1) * ci ν / 2 - P iq iq *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν / 2 - P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
      ci ν / 2 - M ip ip * path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 + M ip iq *
      path1 R (-1) (rowS P 0) (colS P 0) * ci ν / 4 - M ip iq * path1 R 1 (rowS P 1) (colS P 1) *
      ci ν / 4 + M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq *
      P ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      C iq iq * P ip ip * ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 2 -
      P ip ip * P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 - P ip iq * P iq iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4) • (R (-1) *ᵥ (colS M 0)) + (-C iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν / 2 - C iq iq * path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν / 2 - P ip iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS P 1) * ci ν / 2 - P iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 + C ip ip * C iq ip * P ip iq *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq *
      P iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip * P ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 4 - P ip iq * P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 +
      P ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + P iq ip * P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 8) • (R (-1) *ᵥ (colS M 1)) + (C iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (2 : ℕ) / 16 + C iq iq * path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + C iq iq *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - P ip iq * M ip ip ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 + P ip iq * path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - P iq ip *
      M ip iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 16 + M ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν / 4 + M ip iq * path1 R 1 (rowS M 1) (colS P 1) * ci ν / 4 + M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 4 - C ip ip * C iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 16 - C ip iq * C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq *
      M ip ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq * M iq iq * ci ν ^ (2 : ℕ) / 8 + P ip iq *
      M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (R (-1) *ᵥ (colS P 0)) + (C iq iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + C iq iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν / 2 + P ip iq * path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν / 2 + M iq iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν / 2 + M iq iq * path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 - C ip iq * C iq ip *
      M iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      C iq iq * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      P ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 8) • (R (-1) *ᵥ (colS P 1)) + (-path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν / 2 + C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 +
      P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 0))) + (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) +
      (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 - path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 + C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 +
      C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip iq * ci ν ^ (2 : ℕ) / 16) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) +
      (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
      P ip ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq iq * ci ν ^ (2 : ℕ) / 4) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 0))) + (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 +
      C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0))) +
      (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 - path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) + (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 - path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 0))) + (-path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 + M ip ip * M ip iq *
      ci ν ^ (2 : ℕ) / 24 + M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 12) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS P 0))) + (M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 - path1 R (-3) (rowS M 1) (colS M 1) *
      ci ν / 4 + M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS P 1))) + (-C ip iq * C iq iq ^ (2 : ℕ) * ci ν / 2 - C ip ip * P ip iq * M ip ip *
      ci ν / 2 - C ip iq * P ip iq * M iq ip * ci ν / 2 - C iq iq * P ip iq * M ip ip * ci ν / 2) •
      (R (-1) *ᵥ (R (-1) *ᵥ (colS C 0))) + (2 * C iq iq * path1 R (-1) (rowS C 1) (colS C 1) + 2 *
      C iq iq * path1 R 1 (rowS M 1) (colS P 1) + 2 * C iq iq * path1 R (-3) (rowS P 1) (colS M 1) +
      P ip iq * path1 R (-1) (rowS C 1) (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) +
      M iq ip * path1 R 1 (rowS C 0) (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) -
      C ip iq * C iq ip * C iq iq * ci ν - C ip iq * P ip ip * M iq ip * ci ν / 2 + C ip iq *
      P iq iq * M iq ip * ci ν / 2 - C iq ip * P ip iq * M ip ip * ci ν / 2 + C iq ip * P ip iq *
      M iq iq * ci ν / 2 - C iq iq * P iq ip * M ip iq * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ
      (colS C 1))) + (C ip ip * path1 R 1 (rowS C 0) (colS P 1) + C ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) + C iq iq * path1 R 1 (rowS C 0) (colS P 1) + C iq iq *
      path1 R (-1) (rowS P 0) (colS C 1) + P ip iq * path1 R 1 (rowS C 0) (colS C 0) + P ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) + P ip iq * path1 R 3 (rowS M 0) (colS P 0) + P ip iq *
      path1 R 1 (rowS M 1) (colS P 1) + P ip iq * path1 R (-1) (rowS P 0) (colS M 0) + P ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) - C ip ip * C ip iq * P ip ip * ci ν / 2 + C ip ip *
      C ip iq * P iq iq * ci ν / 2 - C ip iq * C iq iq * P ip ip * ci ν / 2 + C ip iq * C iq iq *
      P iq iq * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))) + (C iq iq ^ (2 : ℕ) * P iq iq *
      ci ν / 2 + C ip ip * C iq ip * P ip iq * ci ν / 2 + C iq ip * C iq iq * P ip iq * ci ν / 2 +
      P ip iq * P iq iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS M 1))) +
      (-C iq iq ^ (2 : ℕ) * M ip iq * ci ν / 4 - P ip iq * M ip iq * M iq ip * ci ν / 4) • (R (-1)
      *ᵥ (R (-1) *ᵥ (colS P 0))) + (-C iq iq ^ (2 : ℕ) * M iq iq * ci ν / 2 - P ip iq * M iq ip *
      M iq iq * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS P 1))) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS M 0)))) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (C.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (R (-1) *ᵥ (colS P 0)))) + (C iq iq * M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (R (-1) *ᵥ (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq ip * P ip iq * ci ν / 2 -
      C iq iq * P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 1)))) + (-P ip ip *
      P ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 0)))) + (-P ip iq * P iq ip *
      ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 1)))) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (C iq iq * M ip iq * ci ν / 4) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS C 0)))) + (C iq iq * M iq iq * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS C 1)))) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (C ip iq * C iq iq *
      ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 0)))) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) • (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0)))) + (C iq iq * M iq iq * ci ν / 2) • (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq *
      ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C iq ip * P ip iq *
      ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1)))) +
      (-P ip ip * P ip iq * ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0)))) +
      (-P ip iq * P iq ip * ci ν / 4) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1)))) +
      (C ip iq * C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip *
      ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) +
      (C iq iq * M ip iq * ci ν / 4) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0)))) +
      (C iq iq * M iq iq * ci ν / 2) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1)))) +
      (C ip iq * C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip *
      ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1)))) + (-C iq iq ^ (3 : ℕ) - C ip ip * P ip iq * M iq ip - 2 * C iq iq * P ip iq *
      M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-C ip ip ^ (2 : ℕ) * P ip iq -
      C iq iq ^ (2 : ℕ) * P ip iq - P ip iq ^ (2 : ℕ) * M iq ip - C ip ip * C iq iq * P ip iq) •
      (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))))) + (-M iq iq *
      ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))))) +
      (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) +
      (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) +
      (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS C 0))))) + (-M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (P iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (P iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (-C ip iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (P iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))))) + (-M iq iq * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))))) + (C ip ip * P ip iq +
      C iq iq * P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (colS P 1))))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (colS C 0))))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS M 0))))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))))) + (-M ip iq * ci ν / 4) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0))))) + (-M iq iq *
      ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1))))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
      (colS M 1))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C ip ip * P ip iq + C iq iq *
      P ip iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C iq iq ^ (2 : ℕ) +
      P ip iq * M iq ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
      (colS M 1))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-1) *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-1)
      *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq *
      M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) +
      (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1)
      *ᵥ (colS C 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1)
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1
      *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C iq iq) • (P.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) +
      (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 0)))))) + (-C iq iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS C 1)))))) + (-P ip iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-P ip iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (colS P 1)))))) + (-P ip iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ
      (R 3 *ᵥ (colS P 0)))))) + (-C iq iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS M 0)))))) + (-C iq iq) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) +
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (colS P 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (M.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (M.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) +
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC4p1, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The conjugate of `c4(3)` in resolvent form, for real data**: with `conj R(m) = R(−m)`,
`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), the conjugation
`cjS 1` of `ModalSixthOrder.resC4p3` is a polynomial in the same atoms, through `R(-3)`. -/
@[tmio T, powerlib_foundation] theorem cjS_resC4p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cjS 1 (resC4p3 ν R C P M) =
      Sum.elim ![-pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 4 - pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) *
      ci ν / 4 - pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) *
      ci ν / 4 + C ip ip ^ (3 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 256 - C ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + C ip ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 -
      C ip iq ^ (2 : ℕ) * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 -
      C ip iq ^ (2 : ℕ) * path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 -
      C iq iq ^ (3 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 256 - C iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - C iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + C iq iq ^ (2 : ℕ) *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + C iq iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - C iq iq *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - C iq iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      C iq iq ^ (2 : ℕ) * pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 4 -
      C iq iq * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      C iq iq * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - C iq iq *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 -
      C iq iq ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 4 -
      C iq iq * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 +
      C iq iq * pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 +
      C iq iq * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 4 +
      C iq iq * pathW (rowS C 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 +
      C iq iq * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 +
      C iq iq * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 4 +
      C iq iq * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 4 + C iq iq *
      pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + C iq iq *
      pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 + C iq iq *
      pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 + C iq iq *
      pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 + C iq iq *
      pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + C iq iq *
      pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 + P ip ip *
      path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 24 + P ip ip *
      path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 24 + P ip ip *
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 24 - P ip iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - P ip iq *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - P ip iq *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 4 + P ip iq *
      pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 + P ip iq *
      pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 4 + P ip iq *
      pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 4 + P ip iq *
      pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 + P ip iq *
      pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 - P iq iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + 3 *
      M ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + 3 *
      M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + M ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      M ip iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 64 +
      M ip iq ^ (2 : ℕ) * path1 R (-3) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + M ip iq *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path2 R (-3) (-5) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      M iq iq ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 -
      M iq iq ^ (2 : ℕ) * path1 R (-5) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + M iq iq *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R (-3) (-5) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 +
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 +
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS C 0) * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 + path1 R (-3) (rowS C 0) (colS C 0) *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 +
      path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 + path1 R (-3) (rowS C 0) (colS M 1) *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 -
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 +
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-5) (rowS P 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 16 - path1 R (-3) (rowS C 0) (colS M 1) *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 +
      path1 R (-3) (rowS C 0) (colS P 0) * path1 R (-3) (rowS M 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 24 + path1 R (-3) (rowS C 0) (colS P 1) *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - path1 R 1 (rowS C 1) (colS P 1) *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS C 1) (colS C 1) *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 +
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-1) (rowS M 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 + path1 R (-1) (rowS M 0) (colS C 1) *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 -
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 - path1 R (-1) (rowS M 0) (colS M 0) *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-5) (rowS P 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 24 + path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-3) (rowS C 0) (colS M 1) *
      ci ν / 4 + path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 +
      path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-5) (rowS P 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 + path1 R (-1) (rowS P 0) (colS C 1) *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + path1 R (-3) (rowS P 1) (colS M 1) *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + path1 R (-3) (rowS P 1) (colS M 1) *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + 7 * C ip ip ^ (2 : ℕ) * C ip iq * M ip ip *
      ci ν ^ (4 : ℕ) / 128 + 3 * C ip ip * C ip iq ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 64 +
      C ip ip ^ (2 : ℕ) * C ip iq * M iq iq * ci ν ^ (4 : ℕ) / 128 - 3 * C ip ip * C ip iq *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * C ip iq *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip ^ (2 : ℕ) * C iq iq *
      M ip iq * ci ν ^ (4 : ℕ) / 256 + 3 * C ip ip * C iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (4 : ℕ) / 256 + C ip ip * C iq iq * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + C ip ip * C iq iq * path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq iq * pathSq R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 - C ip ip * C iq iq * pathSq R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 - 5 * C ip ip * P ip ip * path1 R (-3) (rowS M 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 288 - 7 * C ip ip * P ip iq * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 128 +
      C ip ip * P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 128 + C ip ip * P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 64 - C ip ip * P ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip * P ip iq *
      pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 4 - 3 * C ip ip * P iq ip *
      M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 256 + C ip ip * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M ip iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M ip iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M ip iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq ^ (2 : ℕ) * C iq ip *
      M ip ip * ci ν ^ (4 : ℕ) / 32 - C ip iq ^ (2 : ℕ) * C iq ip * M iq iq * ci ν ^ (4 : ℕ) / 32 -
      C ip iq * C iq ip * pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C ip iq *
      C iq ip * pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + 7 * C ip iq *
      C iq iq ^ (2 : ℕ) * M ip ip * ci ν ^ (4 : ℕ) / 128 - 3 * C ip iq ^ (2 : ℕ) * C iq iq *
      M iq ip * ci ν ^ (4 : ℕ) / 64 + C ip iq * C iq iq ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 128 +
      3 * C ip iq * C iq iq * path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq *
      C iq iq * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * C iq iq *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * C iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * C iq iq *
      pathSq R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq *
      pathSq R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - 5 * C ip iq * P ip ip *
      M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 192 + C ip iq * P ip ip * M iq iq ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 192 + C ip iq * P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P ip ip * path1 R (-3) (rowS M 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 48 - C ip iq * P ip ip * path1 R (-3) (rowS M 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 96 - C ip iq * P ip ip * pathSq R (-1) (rowS M 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 + 3 * C ip iq * P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P ip iq * path1 R (-3) (rowS M 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - C ip iq * P ip iq * pathSq R (-1) (rowS M 1) (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 + C ip iq * P iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 48 + 3 * C ip iq * P iq iq * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 +
      C ip iq * P iq iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - C ip iq * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq iq *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M ip ip *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M ip ip *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C ip iq * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq iq *
      path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq iq *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P ip ip *
      M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 384 + C iq ip * P ip iq *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * P ip iq *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 96 + C iq ip * P ip iq *
      pathSq R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq *
      M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 128 + C iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + 5 * C iq iq * P ip ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 288 - C iq iq * P ip ip *
      pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + 7 * C iq iq * P ip iq *
      M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 128 - C iq iq * P ip iq * M iq iq ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 128 - C iq iq * P ip iq * path1 R (-1) (rowS M 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 64 + C iq iq * P ip iq * path1 R (-3) (rowS M 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 64 + C iq iq * P ip iq * pathSq R (-1) (rowS M 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 16 - C iq iq * P ip iq * pathSq R (-3) (rowS M 1) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 - C iq iq * P ip iq * pathW (rowS M 0) [R (-1), R (-1),
      R (-1)] (colS M 0) * ci ν / 4 + 3 * C iq iq * P iq ip * M ip iq ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 256 - C iq iq * P iq iq * path1 R (-1) (rowS M 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq iq * P iq iq * pathSq R (-1) (rowS M 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 8 + 3 * C iq iq * M ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + 3 * C iq iq * M ip ip * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + 3 * C iq iq * M ip ip * path1 R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip ip * pathSq R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip ip * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip ip * pathSq R (-3) (rowS P 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * M ip iq * path1 R (-3) (rowS C 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq iq * M ip iq * path1 R (-1) (rowS M 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq iq * M ip iq * path1 R (-5) (rowS P 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * path1 R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * pathSq R (-3) (rowS C 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 16 + C iq iq * M ip iq * pathSq R (-1) (rowS C 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 - C iq iq * M ip iq * pathSq R (-1) (rowS M 0) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 + C iq iq * M ip iq * pathSq R 1 (rowS M 1) (colS P 1) *
      ci ν ^ (2 : ℕ) / 16 - C iq iq * M ip iq * pathSq R (-5) (rowS P 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 16 + C iq iq * M ip iq * pathSq R (-3) (rowS P 1) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 + C iq iq * M iq iq * path1 R (-3) (rowS C 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq iq * M iq iq * path1 R (-1) (rowS M 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq iq * M iq iq * path1 R (-5) (rowS P 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 - C iq iq * M iq iq * pathSq R (-3) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * M iq iq * pathSq R (-1) (rowS M 0) (colS P 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * M iq iq * pathSq R (-5) (rowS P 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 8 - P ip ip * M ip ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 24 - P ip ip * M ip ip * path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 24 - P ip ip * M ip iq * path1 R (-3) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip iq * path1 R (-5) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 96 - P ip ip * M ip iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 48 - P ip ip * M ip iq * path1 R (-1) (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip iq * path1 R (-3) (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 96 - P ip ip * M ip iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 48 - P ip ip * M iq iq * path1 R (-5) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 48 - P ip ip * M iq iq * path1 R (-3) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 48 + 3 * P ip iq * M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 + 3 * P ip iq * M ip ip * path1 R (-3) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 + 3 * P ip iq * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 + 3 * P ip iq * M ip ip * path1 R (-1) (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip ip * pathSq R (-1) (rowS C 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * pathSq R (-3) (rowS C 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * pathSq R (-1) (rowS M 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 64 - P ip iq * M ip iq * path1 R (-5) (rowS C 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 64 - P ip iq * M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 64 - P ip iq * M ip iq * path1 R (-3) (rowS M 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 64 + P ip iq * M ip iq * pathSq R (-1) (rowS C 1) (colS M 0) *
      ci ν ^ (2 : ℕ) / 16 + P ip iq * M ip iq * pathSq R 1 (rowS M 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 + P ip iq * M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 - P ip iq * M iq ip * pathW (rowS C 0) [R (-3), R (-3),
      R (-3)] (colS M 1) * ci ν / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
      R (-1)] (colS C 1) * ci ν / 4 - P ip iq * M iq iq * path1 R (-3) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 16 - P ip iq * M iq iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq iq * path1 R (-5) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq iq * path1 R (-1) (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - P ip iq * M iq iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq iq * path1 R (-3) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + P iq ip * M ip iq * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + P iq ip * M ip iq * path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip iq * pathSq R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 - P iq ip * M ip iq * pathSq R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 16 + P iq iq * M ip ip * path1 R (-1) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * M ip ip * path1 R 1 (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 + P iq iq * M ip iq * path1 R (-3) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 16 - P iq iq * M ip iq * path1 R (-1) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + P iq iq * M ip iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + P iq iq * M ip iq * path1 R (-1) (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 - P iq iq * M ip iq * path1 R 1 (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + P iq iq * M ip iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - M ip ip * M ip iq * path1 R (-1) (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 32 - M ip ip * M ip iq * path1 R (-3) (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 96 + M ip ip * M ip iq * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - M ip ip * M ip iq * path1 R (-3) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 32 - M ip ip * M ip iq * path1 R (-5) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 96 + M ip ip * M ip iq * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq iq * path1 R (-1) (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq iq * path1 R (-3) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - M ip iq * M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq ip * path1 R (-3) (rowS C 0) (colS P 1) *
      ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq ip * path1 R (-5) (rowS P 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq iq * path1 R (-3) (rowS C 0) (colS P 0) *
      ci ν ^ (3 : ℕ) / 48 - M ip iq * M iq iq * path1 R 1 (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq iq * path1 R (-1) (rowS C 1) (colS P 1) *
      ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq iq * path1 R (-5) (rowS P 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 48 - M ip iq * M iq iq * path1 R (-1) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq iq * path1 R (-3) (rowS P 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq * C iq ip * M ip iq * ci ν ^ (4 : ℕ) / 64 - 7 *
      C ip ip * C ip iq * C iq iq * M ip ip * ci ν ^ (4 : ℕ) / 64 - C ip ip * C ip iq * C iq iq *
      M iq iq * ci ν ^ (4 : ℕ) / 64 + 11 * C ip ip * P ip ip * M ip ip * M ip iq *
      ci ν ^ (4 : ℕ) / 288 + 5 * C ip ip * P ip ip * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 576 + 3 *
      C ip ip * P ip iq * M ip ip * M iq iq * ci ν ^ (4 : ℕ) / 64 + C ip ip * P ip iq * M ip iq *
      M iq ip * ci ν ^ (4 : ℕ) / 64 - 3 * C ip ip * P iq iq * M ip ip * M ip iq *
      ci ν ^ (4 : ℕ) / 64 + C ip iq * C iq ip * C iq iq * M ip iq * ci ν ^ (4 : ℕ) / 64 + C ip iq *
      P ip ip * M ip ip * M iq iq * ci ν ^ (4 : ℕ) / 48 + 7 * C ip iq * P ip ip * M ip iq *
      M iq ip * ci ν ^ (4 : ℕ) / 192 + C ip iq * P ip iq * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 64 +
      7 * C ip iq * P ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 - 11 * C ip iq * P iq ip *
      M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 192 - C ip iq * P iq ip * M ip iq * M iq iq *
      ci ν ^ (4 : ℕ) / 192 - 3 * C ip iq * P iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 64 + 11 *
      C iq ip * P ip iq * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 192 + C iq ip * P ip iq * M ip iq *
      M iq iq * ci ν ^ (4 : ℕ) / 192 - 11 * C iq iq * P ip ip * M ip ip * M ip iq *
      ci ν ^ (4 : ℕ) / 288 - 5 * C iq iq * P ip ip * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 576 - 3 *
      C iq iq * P ip iq * M ip ip * M iq iq * ci ν ^ (4 : ℕ) / 64 - C iq iq * P ip iq * M ip iq *
      M iq ip * ci ν ^ (4 : ℕ) / 64 + 3 * C iq iq * P iq iq * M ip ip * M ip iq *
      ci ν ^ (4 : ℕ) / 64, -pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1] (colS P 1) * ci ν / 2 - pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS C 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1] (colS P 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
      R 1] (colS P 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - pathW (rowS P 1) [R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 1) * ci ν / 2 - pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 + C ip iq *
      path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 -
      C iq iq ^ (2 : ℕ) * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 2 -
      C iq iq ^ (2 : ℕ) * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 +
      C iq iq * pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 +
      C iq iq * pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 +
      C iq iq * pathW (rowS C 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 +
      C iq iq * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 +
      C iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 +
      C iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 + C iq iq *
      pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + C iq iq *
      pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 - P ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + P ip iq *
      pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 + P iq ip *
      path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
      path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 12 - P iq iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq *
      path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-3) (-5) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      M iq iq ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + M iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - M iq iq ^ (2 : ℕ) *
      path1 R (-5) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - M iq iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-3) (-5) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 +
      path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 +
      path1 R (-3) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 1) (colS C 1) * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-3) (rowS C 1) (colS P 0) * path1 R (-3) (rowS M 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 12 + path1 R (-3) (rowS C 1) (colS P 1) *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS M 0) (colS P 1) *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + path1 R (-1) (rowS M 0) (colS C 1) *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + path1 R (-1) (rowS M 0) (colS C 1) *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + path1 R (-3) (rowS M 0) (colS M 1) *
      path1 R (-5) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 12 - path1 R 1 (rowS M 1) (colS P 1) *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + path1 R 1 (rowS M 1) (colS P 1) *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + path1 R 1 (rowS M 1) (colS P 1) *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + path1 R (-1) (rowS M 1) (colS C 0) *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + path1 R (-1) (rowS M 1) (colS C 1) *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - path1 R (-1) (rowS M 1) (colS C 1) *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + path1 R (-1) (rowS M 1) (colS C 1) *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - path1 R (-1) (rowS M 1) (colS M 0) *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - path1 R (-1) (rowS M 1) (colS M 1) *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + path1 R (-3) (rowS M 1) (colS M 1) *
      path1 R (-5) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + path1 R (-1) (rowS P 0) (colS C 1) *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + path1 R (-3) (rowS P 1) (colS M 1) *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + path1 R (-3) (rowS P 1) (colS M 1) *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip ip ^ (2 : ℕ) * C ip iq * M iq ip *
      ci ν ^ (4 : ℕ) / 16 - C ip ip * C ip iq * path1 R (-3) (rowS C 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * C ip iq * path1 R (-1) (rowS M 1) (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip ip ^ (2 : ℕ) * C iq ip * M ip iq * ci ν ^ (4 : ℕ) / 128 - C ip ip *
      C iq ip * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip iq *
      pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 - C ip ip * P iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 72 - C ip ip * M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (4 : ℕ) / 32 - 3 * C ip iq ^ (2 : ℕ) * C iq ip * M iq ip *
      ci ν ^ (4 : ℕ) / 32 - C ip iq * C iq ip * path1 R (-3) (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * C iq ip * path1 R (-1) (rowS M 0) (colS C 0) *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * C iq ip * pathSq R (-3) (rowS C 1) (colS M 1) *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip * pathSq R (-1) (rowS M 1) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 16 + C ip iq *
      C iq iq * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq *
      pathSq R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq *
      pathSq R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip iq *
      M iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 4 + C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
      ci ν ^ (4 : ℕ) / 96 + C ip iq * P iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 24 - C ip iq *
      P iq ip * path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 24 + C ip iq * P iq ip *
      path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 48 - C ip iq * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P iq iq *
      path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * C iq iq ^ (2 : ℕ) *
      M ip iq * ci ν ^ (4 : ℕ) / 128 + C iq ip * C iq iq * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 32 + C iq ip * C iq iq * path1 R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (3 : ℕ) / 32 - C iq ip * C iq iq * pathSq R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * C iq iq * pathSq R (-1) (rowS M 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * P ip ip * path1 R (-3) (rowS M 0) (colS M 1) *
      ci ν ^ (3 : ℕ) / 48 - 5 * C iq ip * P ip iq * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - 3 *
      C iq ip * P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 + 3 * C iq ip * P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C iq ip * P ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * P ip iq *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - 5 * C iq ip * P iq ip *
      M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 384 + C iq ip * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P iq iq *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 48 - C iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq *
      path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq iq * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * P ip iq * pathW (rowS M 1)
      [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 + C iq iq * P iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 72 - C iq iq * P iq ip *
      pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 + C iq iq * P iq iq *
      pathSq R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P iq iq *
      pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq * M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq *
      pathSq R (-3) (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip iq *
      pathSq R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip iq *
      pathSq R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq iq *
      pathSq R (-3) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq iq *
      pathSq R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq iq *
      pathSq R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip * M ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P ip iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M ip ip *
      pathSq R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M ip ip *
      pathSq R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 2 - P ip iq * M iq ip *
      pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 - P ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq *
      pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip iq *
      path1 R (-5) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip iq *
      path1 R (-3) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip iq *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M ip iq *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M iq iq *
      path1 R (-5) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 24 + P iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M iq iq *
      path1 R (-3) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 24 + P iq iq * M ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip iq *
      path1 R (-5) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M ip iq *
      path1 R (-3) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M iq iq *
      path1 R (-5) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M iq iq *
      path1 R (-3) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M ip iq *
      path1 R (-3) (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip * M ip iq *
      path1 R (-5) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + M ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + M ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - M ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + M ip iq * M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + M ip iq * M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - M ip iq * M iq ip *
      path1 R (-5) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip iq * M iq iq *
      path1 R (-3) (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + M ip iq * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - M ip iq * M iq iq *
      path1 R (-5) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 24 - M iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - M iq ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + 3 * C ip ip * C ip iq * C iq ip *
      M ip ip * ci ν ^ (4 : ℕ) / 64 - 3 * C ip ip * C ip iq * C iq ip * M iq iq *
      ci ν ^ (4 : ℕ) / 64 - C ip ip * C ip iq * C iq iq * M iq ip * ci ν ^ (4 : ℕ) / 8 - C ip ip *
      C iq ip * C iq iq * M ip iq * ci ν ^ (4 : ℕ) / 64 + 3 * C ip ip * P ip ip * M ip iq *
      M iq ip * ci ν ^ (4 : ℕ) / 64 + 5 * C ip ip * P iq ip * M ip ip * M ip iq *
      ci ν ^ (4 : ℕ) / 576 - 5 * C ip ip * P iq ip * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 576 - 7 *
      C ip ip * P iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 128 - 3 * C ip iq * C iq ip *
      C iq iq * M ip ip * ci ν ^ (4 : ℕ) / 64 + 3 * C ip iq * C iq ip * C iq iq * M iq iq *
      ci ν ^ (4 : ℕ) / 64 - 3 * C ip iq * P ip ip * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 32 + 3 *
      C ip iq * P ip ip * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 32 - C ip iq * P iq ip * M ip ip *
      M iq iq * ci ν ^ (4 : ℕ) / 48 - 19 * C ip iq * P iq ip * M ip iq * M iq ip *
      ci ν ^ (4 : ℕ) / 192 + 9 * C ip iq * P iq iq * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 64 - 5 *
      C ip iq * P iq iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 + C iq ip * P ip ip * M ip ip *
      M ip iq * ci ν ^ (4 : ℕ) / 48 - C iq ip * P ip ip * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 48 +
      5 * C iq ip * P ip iq * M ip ip * M iq iq * ci ν ^ (4 : ℕ) / 32 + 5 * C iq ip * P ip iq *
      M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 32 - 5 * C iq ip * P iq iq * M ip ip * M ip iq *
      ci ν ^ (4 : ℕ) / 192 + 11 * C iq ip * P iq iq * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 192 - 3 *
      C iq iq * P ip ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 64 - 5 * C iq iq * P iq ip *
      M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 576 + 5 * C iq iq * P iq ip * M ip iq * M iq iq *
      ci ν ^ (4 : ℕ) / 576 + 7 * C iq iq * P iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 128]
      (R (-3) *ᵥ ((-path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν / 4 -
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν / 4 -
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν / 4 -
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν / 4 - C ip ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (3 : ℕ) / 64 + C ip ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν ^ (2 : ℕ) / 16 + C ip ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      C ip iq ^ (2 : ℕ) * M iq ip * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq ^ (2 : ℕ) * M ip iq *
      ci ν ^ (3 : ℕ) / 64 - C iq iq * path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 -
      C iq iq * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + C iq iq *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + P ip ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + 3 * P ip iq * M ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 32 - P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + P iq ip * M ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 64 - P iq iq * path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      M ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - 3 * C ip ip * C ip iq * M ip ip *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 + C ip ip * C iq iq *
      M ip iq * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * C iq iq * M ip ip * ci ν ^ (3 : ℕ) / 32 +
      C ip iq * C iq iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 24 - P ip ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 48 - P ip iq * M ip ip *
      M iq iq * ci ν ^ (3 : ℕ) / 16 - P ip iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 + P iq iq *
      M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 16) • (colS C 0) +
      (-path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν / 2 + C ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + C iq iq *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 - P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + P iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - P iq iq * M iq iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 16 - P iq iq * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      P iq iq * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C ip iq * C iq ip *
      M ip ip * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * M iq iq * ci ν ^ (3 : ℕ) / 16 + C ip iq *
      C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq * M ip iq * ci ν ^ (3 : ℕ) / 32 -
      P ip ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 16 + P ip iq * M ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 - P iq ip * M ip ip *
      M ip iq * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 48 + 3 *
      P iq iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32) • (colS C 1) +
      (-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 -
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 -
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν / 2 - C ip ip ^ (2 : ℕ) *
      C ip iq * ci ν ^ (3 : ℕ) / 8 + C ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν ^ (2 : ℕ) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 +
      C ip ip * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq ^ (2 : ℕ) *
      C iq ip * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C ip iq *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * pathSq R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * pathSq R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - P iq iq * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M ip iq *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * C iq iq *
      ci ν ^ (3 : ℕ) / 4 - 3 * C ip ip * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 + C ip ip *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 +
      C ip ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * M ip ip *
      ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip iq *
      M iq ip * ci ν ^ (3 : ℕ) / 4 + 3 * C ip iq * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 -
      C ip iq * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq * M ip iq *
      ci ν ^ (3 : ℕ) / 16 + 3 * C iq iq * P ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C iq iq *
      P ip iq * M ip ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq * M iq iq * ci ν ^ (3 : ℕ) / 8 -
      C iq iq * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8) • (colS M 0) +
      (-path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) * ci ν / 6 -
      path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν / 6 -
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν / 6 + C ip ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 36 - C ip iq * M ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 48 - C ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 48 + C ip iq *
      path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12 + C ip iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 24 - C iq ip * M ip iq ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 48 - C iq iq * path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 36 +
      C iq iq * pathSq R (-3) (rowS M 0) (colS M 1) * ci ν / 6 + M ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + M ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 24 + M ip iq *
      path1 R (-5) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 24 + M ip iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
      path1 R (-3) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 24 + M ip iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 12 + M iq iq *
      path1 R (-5) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 + M iq iq *
      path1 R (-3) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 12 - 5 * C ip ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 288 - C ip ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 72 - C ip iq * M ip ip *
      M iq iq * ci ν ^ (3 : ℕ) / 48 - 5 * C ip iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 96 + 5 *
      C iq iq * M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 288 + C iq iq * M ip iq * M iq iq *
      ci ν ^ (3 : ℕ) / 72) • (colS P 0) + (-path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) *
      ci ν / 4 - path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) * ci ν / 4 -
      path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) * ci ν / 4 + C ip iq *
      path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + C iq iq *
      pathSq R (-3) (rowS M 1) (colS M 1) * ci ν / 4 + M ip iq *
      path1 R (-5) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq *
      path1 R (-3) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M iq iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-5) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R (-3) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 64 - C ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq *
      M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 96 -
      5 * C iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 96 + C iq iq * M ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 64) • (colS P 1) + (C iq iq ^ (2 : ℕ) * M ip iq * ci ν ^ (2 : ℕ) / 16 +
      C iq iq * path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + C iq iq *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - P ip iq * M ip ip ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 + P ip iq * path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - P iq ip *
      M ip iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 16 + M ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
      ci ν / 4 + M ip iq * path1 R 1 (rowS M 1) (colS P 1) * ci ν / 4 + M ip iq *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 4 - C ip ip * C iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 16 - C ip iq * C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq *
      M ip ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq * M iq iq * ci ν ^ (2 : ℕ) / 8 + P ip iq *
      M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (R (-3) *ᵥ (colS C 0)) + (C iq iq *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + C iq iq * path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν / 2 + P ip iq * path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν / 2 + M iq iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν / 2 + M iq iq * path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 - C ip iq * C iq ip *
      M iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      C iq iq * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      P ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 8) • (R (-3) *ᵥ (colS C 1)) + (-C ip iq ^ (2 : ℕ) * C iq ip *
      ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 + C ip iq *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS P 1) *
      ci ν / 2 + C ip iq * path1 R (-3) (rowS P 1) (colS M 1) * ci ν / 2 + C iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq * path1 R 1 (rowS M 0) (colS P 1) *
      ci ν / 2 + C iq iq * path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq * path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 1) * ci ν / 2 + M ip ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν / 2 - C ip ip * C ip iq * C iq iq *
      ci ν ^ (2 : ℕ) / 4 - C ip iq * P ip ip * M ip ip * ci ν ^ (2 : ℕ) / 4 + C ip iq * P ip iq *
      M iq ip * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      P iq iq * M ip ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * M ip iq * ci ν ^ (2 : ℕ) / 4 -
      C iq iq * P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P ip iq * M ip ip *
      ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 + C iq iq * P iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 4) • (R (-3) *ᵥ (colS M 0)) +
      (-path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) -
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) -
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) -
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) -
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) -
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) -
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) + C iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) + C iq iq * pathSq R 1 (rowS M 1) (colS P 1) + C iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) + P ip iq * pathSq R (-1) (rowS C 1) (colS M 0) +
      P ip iq * pathSq R 1 (rowS M 1) (colS C 0) + C ip iq * path1 R (-1) (rowS C 1) (colS C 0) *
      ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS P 0) * ci ν / 2 + C ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      ci ν / 2 + C iq ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + C iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * ci ν / 2 + P iq iq * path1 R (-3) (rowS C 1) (colS M 1) *
      ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 1) * ci ν / 2 + P iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + M ip iq * path1 R (-1) (rowS C 1) (colS P 0) *
      ci ν / 4 + M ip iq * path1 R (-3) (rowS P 1) (colS C 0) * ci ν / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + M iq iq * path1 R (-1) (rowS C 1) (colS P 1) *
      ci ν / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 + M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) * ci ν / 2 - C ip ip * C ip iq * C iq ip *
      ci ν ^ (2 : ℕ) / 4 - C ip ip * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 + C ip iq * C iq ip *
      C iq iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq * M ip ip *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * P iq iq * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (R (-3) *ᵥ (colS M 1)) + (C iq iq *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 - C iq iq * M ip ip * M ip iq *
      ci ν ^ (2 : ℕ) / 24 - C iq iq * M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 12) • (R (-3) *ᵥ
      (colS P 0)) + (-C iq iq * M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + C iq iq *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν / 4 - C iq iq * M ip iq * M iq ip *
      ci ν ^ (2 : ℕ) / 16) • (R (-3) *ᵥ (colS P 1)) + (-path1 R (-3) (rowS C 0) (colS M 1) *
      ci ν / 4 - path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq *
      ci ν ^ (2 : ℕ) / 16 + C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq *
      ci ν ^ (2 : ℕ) / 8 - C iq iq * M ip iq * ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS C 0))) + (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 +
      C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) +
      (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 -
      C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) +
      (-path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 + M ip ip * M ip iq * ci ν ^ (2 : ℕ) / 24 +
      M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 12) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS P 0))) +
      (M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 - path1 R (-3) (rowS M 1) (colS M 1) * ci ν / 4 +
      M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS P 1))) +
      (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * ci ν ^ (2 : ℕ) / 4 -
      C ip iq * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq *
      M ip ip * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq iq * ci ν ^ (2 : ℕ) / 4 - P iq iq * M ip iq *
      ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) +
      (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
      C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 +
      C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) +
      (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 - path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) + (-path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 +
      M ip ip * M ip iq * ci ν ^ (2 : ℕ) / 24 + M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 12) •
      (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS C 0))) + (M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν / 4 + M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
      (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS C 1))) + (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * ci ν ^ (2 : ℕ) / 16 +
      C ip iq * M ip ip * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq iq *
      M ip iq * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0))) +
      (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 - path1 R (-1) (rowS M 1) (colS C 1) *
      ci ν / 2 + C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8) •
      (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1))) + (-C iq iq ^ (2 : ℕ) * M ip iq * ci ν / 4 -
      P ip iq * M ip iq * M iq ip * ci ν / 4) • (R (-3) *ᵥ (R (-3) *ᵥ (colS C 0))) +
      (-C iq iq ^ (2 : ℕ) * M iq iq * ci ν / 2 - P ip iq * M iq ip * M iq iq * ci ν / 2) • (R (-3)
      *ᵥ (R (-3) *ᵥ (colS C 1))) + (-C ip iq * C iq iq ^ (2 : ℕ) * ci ν / 2 - C ip ip * P ip iq *
      M ip ip * ci ν / 2 - C ip iq * P ip iq * M iq ip * ci ν / 2 - C iq iq * P ip iq * M ip ip *
      ci ν / 2) • (R (-3) *ᵥ (R (-3) *ᵥ (colS M 0))) + (2 * C iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) + 2 * C iq iq * path1 R 1 (rowS M 1) (colS P 1) + 2 *
      C iq iq * path1 R (-3) (rowS P 1) (colS M 1) + P ip iq * path1 R (-1) (rowS C 1) (colS M 0) +
      P ip iq * path1 R 1 (rowS M 1) (colS C 0) + M iq ip * path1 R 1 (rowS C 0) (colS P 1) +
      M iq ip * path1 R (-1) (rowS P 0) (colS C 1) - C ip iq * C iq ip * C iq iq * ci ν - C ip iq *
      P ip ip * M iq ip * ci ν / 2 + C ip iq * P iq iq * M iq ip * ci ν / 2 - C iq ip * P ip iq *
      M ip ip * ci ν / 2 + C iq ip * P ip iq * M iq iq * ci ν / 2 - C iq iq * P iq ip * M ip iq *
      ci ν / 2) • (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))) + (C iq iq * M ip iq * ci ν / 4) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS C 0)))) + (C iq iq * M iq iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS C 1)))) + (C ip iq * C iq iq * ci ν / 2 +
      P ip iq * M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (C ip iq * C iq iq *
      ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS M 0)))) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (M.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) • (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (R (-1) *ᵥ (colS P 0)))) + (C iq iq * M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (R (-1) *ᵥ (colS P 1)))) + (C iq iq * M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ
      (R (-5) *ᵥ (R (-5) *ᵥ (colS M 0)))) + (C iq iq * M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ
      (R (-5) *ᵥ (R (-5) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) • (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0)))) + (C iq iq * M iq iq * ci ν / 2) • (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1)))) + (C ip iq * C iq iq * ci ν / 2 + P ip iq *
      M ip ip * ci ν / 2) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0)))) +
      (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) + (C ip iq * C iq iq *
      ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
      path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq *
      ci ν / 4) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) + C ip iq * P ip ip *
      ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS M 0)))) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq * ci ν / 2) • (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1)))) + (C iq iq * M ip iq * ci ν / 4) • (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0)))) + (C iq iq * M iq iq * ci ν / 2) • (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1)))) + (C iq iq * M ip iq * ci ν / 4) • (R (-3) *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0)))) + (C iq iq * M iq iq * ci ν / 2) • (R (-3) *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1)))) + (-C iq iq ^ (3 : ℕ) - C ip ip * P ip iq *
      M iq ip - 2 * C iq iq * P ip iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) +
      (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS C 0))))) + (-M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 0))))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (colS C 0))))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-3)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))))) + (-M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))))) + (-M ip iq * ci ν / 4) • (C.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0))))) + (-M iq iq * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1))))) + (C iq iq ^ (2 : ℕ) +
      P ip iq * M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))))) +
      (-C ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 0))))) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS P 0))))) + (-M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (colS P 1))))) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (-M ip iq * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0))))) + (-M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq *
      M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip *
      P ip iq + C iq iq * P ip iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS M 0))))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-5)
      *ᵥ (colS M 0))))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-5) *ᵥ (colS M 1))))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS C 0))))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-5)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) •
      (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C iq iq ^ (2 : ℕ) +
      P ip iq * M iq ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) +
      (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (colS M 0))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C iq iq ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-3)
      *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (C.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) +
      (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1)))))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS C 1)))))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS M 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂
      *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1)
      *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-5)
      *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ
      (R (-5) *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (R (-3)
      *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-P ip iq) •
      (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) +
      (-C iq iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (colS C 1)))))) + (-P ip iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1)
      *ᵥ (colS M 0)))))) + (-P ip iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS C 0)))))) + (-C iq iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1
      *ᵥ (colS P 1)))))) + (-C iq iq) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 1)))))) + (-C iq iq) • (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂
      *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (C.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) +
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1))))))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (colS M 1))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))))) + (M.toBlocks₂₂
      *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))) +
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
      (colS M 1))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-1) *ᵥ (colS C 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ
      (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) + (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ
      (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))))))) := by
  have hM : ∀ i j, star (M i j) = P (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (P (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [resC4p3, cjS_one, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM, star_colS_eq hC, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> poly_field
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, star_one, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP,
      star_rowS_eq hM] <;> module

end powerlib.ParametricResonance.ModalSixthConjugates
