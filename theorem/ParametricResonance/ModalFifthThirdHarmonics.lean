import theorem.ParametricResonance.ModalFourthOrder

/-! # Block cores toward fifth order: the third-order harmonics in resolvent form, completed

The fifth-order coefficients `a₅ = (lin c₄)(1)_p`, `b₅ = (lin c₄)(−1)_q` of the harmonic recursion
(`BlockAllOrdersHarmonic.aS D 5`, `bS D 5`) need the fourth-order harmonics `c₄(m)`,
`m = −3, −1, 1, 3`, and these need every third-order harmonic `c₃(m)`, `|m| ≤ 5`, and the
conjugates `cj c₃(m)`, `|m| ≤ 3`. `ModalFourthOrder` gives `c₃(m)` for `|m| ≤ 3` in resolvent form
(`R(m) = (jmν − A_s)⁻¹`, any finite stable block). This file adds the rest, for real harmonic data
(`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`).

* `c3_m5`, `c3_p5`: `c₃(∓5)` in resolvent form, `p`, `q` polynomials in the critical entries,
  `(jν)⁻¹` and path words, `y = R(m) v`.
* `cj_c2_p5`: the conjugate of `c₂(5)` (`ModalThirdOrder.c2_p5`); with
  `ModalFourthOrder.cj_c2_m3` … `cj_c2_p3` every conjugate of a nonzero `c₂(m)` is in resolvent
  form.
* `cj_resC3m3`, `cj_resC3m1`, `cj_resC3p1`, `cj_resC3p3`: the conjugates of the third-order
  harmonics `ModalFourthOrder.resC3m3` … `resC3p3` (`cj c₃(m)` for `R = D.res` by
  `ModalFourthOrder.c3_m3` … `c3_p3`) in resolvent form, for any family `R(m)` with
  `conj R(m) = R(−m)`: `y`-part `R(−m)` applied to the conjugated `y`-part of `c₃(m)` (`C₂₂`
  stays, `P₂₂ ↔ M₂₂`, `colS X a ↦ colS X' ā`, `R(n) ↦ R(−n)`).
* `star_dot`: conjugation of a dot product of complex vectors, `conj (u ⬝ v) = ū ⬝ v̄`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite), any real `A_s` and any `ν`
  (Lean's matrix inverse, as in `ModalThirdOrder`), real harmonic data.
* Used by `theorem/ParametricResonance/ModalFifthHarmonicsNeg.lean`,
  `theorem/ParametricResonance/ModalFifthHarmonicsPos.lean` (`c₄`) and
  `theorem/ParametricResonance/ModalFifthOrder.lean` (`a₅`, `b₅`, the fifth-order verdict).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fifth order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ModalFourthOrder.lean`, Scope); symbolic
evaluation of the harmonic recursion with non-commuting path words (checked numerically outside
the library, proved here by `ring` and `module`); `ModalFourthOrder.c3_m3`,
`ModalFourthOrder.cj_c2_m3`, `ModalThirdOrder.c2_p5`
(`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `star_dot` — conjugation of a dot product.
* `cj_c2_p5` — the conjugate of `c₂(5)`.
* `c3_m5`, `c3_p5` — the third-order harmonics at `∓5`.
* `cj_resC3m3`, `cj_resC3m1`, `cj_resC3p1`, `cj_resC3p3` — the conjugates of the third-order
  harmonics.

Corrections.
None: an extension (the third order of `ModalFourthOrder`, completed for the fifth order).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthThirdHarmonics

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- **Conjugation of a dot product of complex vectors**: `conj (u ⬝ w) = ū ⬝ w̄`. -/
@[tmio T, powerlib_foundation] theorem star_dot (u w : Y → ℂ) :
    star (u ⬝ᵥ w) = star u ⬝ᵥ star w := by
  rw [← Matrix.star_dotProduct_star, dotProduct_comm]

variable (D : HData Y)

set_option maxHeartbeats 4000000 in
/-- The conjugate of the second-order harmonic `c₂(5)` in resolvent form
(real harmonic data). -/
@[tmio T, powerlib_foundation] theorem cj_c2_p5
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c2 5) = Sum.elim ![-path1 D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν / 6 +
        D.Am ip ip * D.Am ip iq * ci D.ν ^ 2 / 24 + D.Am ip iq * D.Am iq iq * ci D.ν ^ 2 / 12,
        D.Am iq iq ^ 2 * ci D.ν ^ 2 / 8 - path1 D.res (-3) (rowS D.Am 1) (colS D.Am 1) *
        ci D.ν / 4 + D.Am ip iq * D.Am iq ip * ci D.ν ^ 2 / 16] (D.res (-5) *ᵥ ((-D.Am ip iq *
        ci D.ν / 4) • (colS D.Am 0) + (-D.Am iq iq * ci D.ν / 2) • (colS D.Am 1) + (D.Am.toBlocks₂₂
        *ᵥ (D.res (-3) *ᵥ (colS D.Am 1))))) := by
  have hM := star_Am hP
  rw [c2_p5 D, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, res_map_star, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM,
      star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> ring
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, res_map_star, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM,
      star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg,
      neg_neg] <;> ring
  · rw [star_res_mulVec]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, res_map_star,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hP, star_colS_eq hM, star_mul',
      star_div₀, star_ci, star_ofNat, star_pow, star_zero, hP, hM, swap_ip, swap_iq, r0, r1,
      Int.reduceNeg,
      neg_neg, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, star_dot,
      star_rowS_eq hP, star_rowS_eq hM]
    module

set_option maxHeartbeats 16000000 in
/-- **The third-order harmonic `c₃(-5)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_m5
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 (-5) = Sum.elim ![-D.Am ip ip ^ 3 * ci D.ν ^ 3 / 48 -
        path2 D.res (-3) (-1) (rowS D.Am 0) D.Am.toBlocks₂₂ (colS D.Am 0) * ci D.ν / 6 +
        D.Am ip ip * path1 D.res (-1) (rowS D.Am 0) (colS D.Am 0) * ci D.ν ^ 2 / 24 + D.Am ip ip *
        path1 D.res (-3) (rowS D.Am 0) (colS D.Am 0) * ci D.ν ^ 2 / 12 + D.Am ip iq *
        path1 D.res (-1) (rowS D.Am 1) (colS D.Am 0) * ci D.ν ^ 2 / 12 - D.Am iq ip *
        path1 D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν ^ 2 / 36 + D.Am iq ip *
        pathSq D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν / 6 - 7 * D.Am ip ip * D.Am ip iq *
        D.Am iq ip * ci D.ν ^ 3 / 288 + D.Am ip iq * D.Am iq ip * D.Am iq iq * ci D.ν ^ 3 / 18,
        -path2 D.res (-3) (-1) (rowS D.Am 1) D.Am.toBlocks₂₂ (colS D.Am 0) * ci D.ν / 4 -
        D.Am ip ip ^ 2 * D.Am iq ip * ci D.ν ^ 3 / 32 + D.Am ip ip *
        path1 D.res (-3) (rowS D.Am 1) (colS D.Am 0) * ci D.ν ^ 2 / 8 + D.Am ip iq *
        D.Am iq ip ^ 2 * ci D.ν ^ 3 / 32 + 3 * D.Am iq ip * D.Am iq iq ^ 2 * ci D.ν ^ 3 / 32 +
        D.Am iq ip * path1 D.res (-1) (rowS D.Am 0) (colS D.Am 0) * ci D.ν ^ 2 / 16 - D.Am iq ip *
        path1 D.res (-3) (rowS D.Am 1) (colS D.Am 1) * ci D.ν ^ 2 / 16 + D.Am iq ip *
        pathSq D.res (-3) (rowS D.Am 1) (colS D.Am 1) * ci D.ν / 4 + D.Am iq iq *
        path1 D.res (-1) (rowS D.Am 1) (colS D.Am 0) * ci D.ν ^ 2 / 8 - D.Am ip ip * D.Am iq ip *
        D.Am iq iq * ci D.ν ^ 3 / 16] (D.res (-5) *ᵥ ((D.Am ip ip ^ 2 * ci D.ν ^ 2 / 8 -
        path1 D.res (-1) (rowS D.Am 0) (colS D.Am 0) * ci D.ν / 4 - D.Am ip iq * D.Am iq ip *
        ci D.ν ^ 2 / 16) • (colS D.Am 0) + (-path1 D.res (-1) (rowS D.Am 1) (colS D.Am 0) *
        ci D.ν / 2 + D.Am ip ip * D.Am iq ip * ci D.ν ^ 2 / 4 - D.Am iq ip * D.Am iq iq *
        ci D.ν ^ 2 / 4) • (colS D.Am 1) + (D.Am ip iq * D.Am iq ip * ci D.ν / 4) • (D.res (-5) *ᵥ
        (colS D.Am 0)) + (D.Am iq ip * D.Am iq iq * ci D.ν / 2) • (D.res (-5) *ᵥ (colS D.Am 1)) +
        (-D.Am ip ip * ci D.ν / 2) • (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (colS D.Am 0))) +
        (-D.Am iq ip) • (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (D.res (-3) *ᵥ (colS D.Am 1)))) +
        (-D.Am iq ip) • (D.res (-5) *ᵥ (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (colS D.Am 1)))) +
        (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (D.Am.toBlocks₂₂ *ᵥ (D.res (-1) *ᵥ (colS D.Am 0)))))))
        := by
  have z2m5 : D.c2 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z2m7 : D.c2 (-7) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z1m5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z1p5 : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0m5 : (c0 (-5) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0p5 : (c0 5 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c2_p5 D hP, z2m5, z2m7, z1m5, z1p5, z0m5, z0p5]
  simp only [c2_m3 D hP, resC2m3, z2m5, z2m7, z1m5, z1p5, z0m5, z0p5, c0_one, mulVec_elim, elim_add,
    elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, resA3, resB3, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, ci]
    module

set_option maxHeartbeats 16000000 in
/-- **The third-order harmonic `c₃(5)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_p5
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 5 = Sum.elim ![path2 D.res 5 3 (rowS D.C 0) D.Ap.toBlocks₂₂ (colS D.Ap 0) * ci D.ν / 4 +
        path2 D.res 3 3 (rowS D.Ap 0) D.C.toBlocks₂₂ (colS D.Ap 0) * ci D.ν / 4 +
        path2 D.res 3 1 (rowS D.Ap 0) D.Ap.toBlocks₂₂ (colS D.C 0) * ci D.ν / 4 - D.C ip ip *
        pathSq D.res 3 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν / 4 + D.C ip iq *
        path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν ^ 2 / 24 + D.C iq ip *
        path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν ^ 2 / 8 + D.Ap ip ip *
        path1 D.res 3 (rowS D.C 0) (colS D.Ap 0) * ci D.ν ^ 2 / 8 + D.Ap ip ip *
        path1 D.res 5 (rowS D.C 0) (colS D.Ap 0) * ci D.ν ^ 2 / 8 + D.Ap ip ip *
        path1 D.res 1 (rowS D.Ap 0) (colS D.C 0) * ci D.ν ^ 2 / 8 + D.Ap ip ip *
        path1 D.res 3 (rowS D.Ap 0) (colS D.C 0) * ci D.ν ^ 2 / 8 + D.Ap ip iq *
        path1 D.res 3 (rowS D.C 1) (colS D.Ap 0) * ci D.ν ^ 2 / 16 + D.Ap ip iq *
        path1 D.res 1 (rowS D.Ap 1) (colS D.C 0) * ci D.ν ^ 2 / 16 + D.Ap iq ip *
        path1 D.res 5 (rowS D.C 0) (colS D.Ap 1) * ci D.ν ^ 2 / 16 + D.Ap iq ip *
        path1 D.res 3 (rowS D.Ap 0) (colS D.C 1) * ci D.ν ^ 2 / 16 - D.C ip ip * D.Ap ip iq *
        D.Ap iq ip * ci D.ν ^ 3 / 64 + 5 * D.C ip iq * D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 3 / 96 +
        D.C ip iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 96 + 3 * D.C iq ip * D.Ap ip ip *
        D.Ap ip iq * ci D.ν ^ 3 / 32 + D.C iq ip * D.Ap ip iq * D.Ap iq iq * ci D.ν ^ 3 / 32 +
        D.C iq iq * D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 3 / 64,
        path2 D.res 5 3 (rowS D.C 1) D.Ap.toBlocks₂₂ (colS D.Ap 0) * ci D.ν / 6 +
        path2 D.res 3 3 (rowS D.Ap 1) D.C.toBlocks₂₂ (colS D.Ap 0) * ci D.ν / 6 +
        path2 D.res 3 1 (rowS D.Ap 1) D.Ap.toBlocks₂₂ (colS D.C 0) * ci D.ν / 6 - D.C ip ip *
        path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν ^ 2 / 36 - D.C ip ip *
        pathSq D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν / 6 + D.C ip iq * D.Ap iq ip ^ 2 *
        ci D.ν ^ 3 / 48 + D.C iq ip * D.Ap ip ip ^ 2 * ci D.ν ^ 3 / 48 + D.C iq ip *
        D.Ap iq iq ^ 2 * ci D.ν ^ 3 / 48 + D.C iq ip * path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0) *
        ci D.ν ^ 2 / 24 + D.C iq ip * path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν ^ 2 / 12 +
        D.C iq iq * path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν ^ 2 / 36 + D.Ap ip ip *
        path1 D.res 5 (rowS D.C 1) (colS D.Ap 0) * ci D.ν ^ 2 / 12 + D.Ap ip ip *
        path1 D.res 3 (rowS D.Ap 1) (colS D.C 0) * ci D.ν ^ 2 / 12 + D.Ap iq ip *
        path1 D.res 3 (rowS D.C 0) (colS D.Ap 0) * ci D.ν ^ 2 / 12 + D.Ap iq ip *
        path1 D.res 5 (rowS D.C 1) (colS D.Ap 1) * ci D.ν ^ 2 / 24 + D.Ap iq ip *
        path1 D.res 1 (rowS D.Ap 0) (colS D.C 0) * ci D.ν ^ 2 / 12 + D.Ap iq ip *
        path1 D.res 3 (rowS D.Ap 1) (colS D.C 1) * ci D.ν ^ 2 / 24 + D.Ap iq iq *
        path1 D.res 3 (rowS D.C 1) (colS D.Ap 0) * ci D.ν ^ 2 / 24 + D.Ap iq iq *
        path1 D.res 1 (rowS D.Ap 1) (colS D.C 0) * ci D.ν ^ 2 / 24 - D.C ip ip * D.Ap ip ip *
        D.Ap iq ip * ci D.ν ^ 3 / 72 - 5 * D.C ip ip * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 288 +
        D.C iq ip * D.Ap ip ip * D.Ap iq iq * ci D.ν ^ 3 / 48 + 5 * D.C iq ip * D.Ap ip iq *
        D.Ap iq ip * ci D.ν ^ 3 / 96 + D.C iq iq * D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 3 / 72 + 5 *
        D.C iq iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 288] (D.res 5 *ᵥ
        ((path1 D.res 3 (rowS D.C 0) (colS D.Ap 0) * ci D.ν / 2 +
        path1 D.res 1 (rowS D.Ap 0) (colS D.C 0) * ci D.ν / 2 + D.C ip iq * D.Ap iq ip *
        ci D.ν ^ 2 / 8 + D.C iq ip * D.Ap ip iq * ci D.ν ^ 2 / 4) • (colS D.Ap 0) +
        (path1 D.res 3 (rowS D.C 1) (colS D.Ap 0) * ci D.ν / 4 +
        path1 D.res 1 (rowS D.Ap 1) (colS D.C 0) * ci D.ν / 4 - D.C ip ip * D.Ap iq ip *
        ci D.ν ^ 2 / 16 + D.C iq ip * D.Ap ip ip * ci D.ν ^ 2 / 8 + D.C iq ip * D.Ap iq iq *
        ci D.ν ^ 2 / 8 + D.C iq iq * D.Ap iq ip * ci D.ν ^ 2 / 16) • (colS D.Ap 1) +
        (D.Ap ip ip ^ 2 * ci D.ν ^ 2 / 8 + path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν / 4 +
        D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16) • (colS D.C 0) +
        (path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν / 6 + D.Ap ip ip * D.Ap iq ip *
        ci D.ν ^ 2 / 12 + D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 2 / 24) • (colS D.C 1) + (-D.C ip ip *
        D.Ap ip ip * ci D.ν / 2) • (D.res 5 *ᵥ (colS D.Ap 0)) + (-D.C ip ip * D.Ap iq ip *
        ci D.ν / 4) • (D.res 5 *ᵥ (colS D.Ap 1)) + (D.C iq ip * ci D.ν / 2) • (D.Ap.toBlocks₂₂ *ᵥ
        (D.res 3 *ᵥ (colS D.Ap 1))) + (D.Ap ip ip * ci D.ν / 2) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.C 0))) + (D.Ap iq ip * ci D.ν / 4) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.C 1))) + (D.Ap ip ip * ci D.ν / 2) • (D.C.toBlocks₂₂ *ᵥ (D.res 5 *ᵥ
        (colS D.Ap 0))) + (D.Ap iq ip * ci D.ν / 4) • (D.C.toBlocks₂₂ *ᵥ (D.res 5 *ᵥ
        (colS D.Ap 1))) + (-D.C ip ip) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0)))) + (-D.C ip ip) • (D.res 5 *ᵥ (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0)))) + (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ (D.Ap.toBlocks₂₂ *ᵥ (D.res 1 *ᵥ
        (colS D.C 0))))) + (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ (D.C.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0))))) + (D.C.toBlocks₂₂ *ᵥ (D.res 5 *ᵥ (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0))))))) := by
  have z2p7 : D.c2 7 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z2m5 : D.c2 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z1p5 : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z1m5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0p5 : (c0 5 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0m5 : (c0 (-5) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [z2p7, z2m5, z1p5, z1m5, z0p5, z0m5]
  simp only [c2_p3 D, resC2p3, c2_p5 D, z2p7, z2m5, z1p5, z1m5, z0p5, z0m5, c0_one, mulVec_elim,
    elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, resA3, resB3, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, ci]
    module

omit [DecidableEq Y] in
set_option maxHeartbeats 4000000 in
/-- **The conjugate of `c₃(-3)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC3m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC3m3 ν R C P M) = Sum.elim ![path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) *
        ci ν / 2 + path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
        path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 + C ip ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ 2 / 4 + C ip iq * P ip ip ^ 2 *
        ci ν ^ 3 / 8 + C ip iq * P iq iq ^ 2 * ci ν ^ 3 / 16 - C ip iq *
        path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ 2 / 4 + C ip iq *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ 2 / 8 - C iq ip * P ip iq ^ 2 *
        ci ν ^ 3 / 4 - C iq iq * path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ 2 / 4 -
        C iq iq * pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip *
        path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ 2 / 4 - P ip ip *
        path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ 2 / 4 - P ip iq *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ 2 / 4 + P ip iq *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ 2 / 4 - P ip iq *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ 2 / 4 + P ip iq *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ 2 / 4 - P ip iq *
        pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - P ip iq *
        pathSq R 1 (rowS P 0) (colS C 0) * ci ν / 2 + P iq iq *
        path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ 2 / 4 + P iq iq *
        path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ 2 / 4 - C ip ip * P ip ip *
        P ip iq * ci ν ^ 3 / 8 + C ip ip * P ip iq * P iq iq * ci ν ^ 3 / 8 -
        C ip iq * P ip ip * P iq iq * ci ν ^ 3 / 8 - 7 * C ip iq * P ip iq *
        P iq ip * ci ν ^ 3 / 32 + C iq iq * P ip ip * P ip iq * ci ν ^ 3 / 8 -
        C iq iq * P ip iq * P iq iq * ci ν ^ 3 / 8,
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν / 4 +
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν / 4 +
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν / 4 - C ip iq *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ 2 / 8 + C iq ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ 2 / 8 - C iq iq *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ 2 / 16 - P ip iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ 2 / 16 - P ip iq *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - P ip iq *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 - P iq ip *
        path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ 2 / 16 - P iq ip *
        path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ 2 / 16 + P iq iq *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ 2 / 8 + P iq iq *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ 2 / 8 + P iq iq *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ 2 / 8 + P iq iq *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ 2 / 8 + C ip ip * P ip iq *
        P iq ip * ci ν ^ 3 / 64 + C ip iq * P ip ip * P iq ip * ci ν ^ 3 / 32 - 3 *
        C ip iq * P iq ip * P iq iq * ci ν ^ 3 / 32 - 3 * C iq ip * P ip ip *
        P ip iq * ci ν ^ 3 / 32 - C iq ip * P ip iq * P iq iq * ci ν ^ 3 / 32 -
        C iq iq * P ip iq * P iq ip * ci ν ^ 3 / 64] (R 3 *ᵥ
        ((path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip *
        ci ν ^ 2 / 4 - C iq ip * P ip iq * ci ν ^ 2 / 4) • (colS P 1) +
        (path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - P ip ip * P ip iq *
        ci ν ^ 2 / 4 + P ip iq * P iq iq * ci ν ^ 2 / 4) • (colS C 0) +
        (P iq iq ^ 2 * ci ν ^ 2 / 8 + path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 -
        P ip iq * P iq ip * ci ν ^ 2 / 16) • (colS C 1) +
        (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) +
        C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R 3 *ᵥ
        (colS P 0)) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq *
        ci ν / 2) • (R 3 *ᵥ (colS P 1)) + (-P ip ip * P ip iq * ci ν / 2) •
        (R 3 *ᵥ (colS C 0)) + (-P ip iq * P iq ip * ci ν / 4) • (R 3 *ᵥ
        (colS C 1)) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))) + (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 1))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 1))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 3 *ᵥ (R 3
        *ᵥ (colS P 0))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS P 1)))) + (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS C 0)))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS P 0)))) + (-C iq iq) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))) + (-P ip iq) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))) + (-P ip iq) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))))) := by
  have hM := star_Am hP
  rw [resC3m3, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW,
      List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM]
    module

omit [DecidableEq Y] in
set_option maxHeartbeats 4000000 in
/-- **The conjugate of `c₃(-1)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC3m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC3m1 ν R C P M) = Sum.elim ![0,
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν / 2 +
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν / 2 +
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν / 2 +
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 +
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 +
        path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 - C ip iq *
        path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ 2 / 4 - C ip iq *
        path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ 2 / 4 - C iq ip *
        path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ 2 / 4 - C iq ip *
        path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ 2 / 4 - C iq iq *
        pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - C iq iq *
        pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - P ip iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ 2 / 4 - P ip iq *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ 2 / 4 - P ip iq *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ 2 / 4 - P ip iq *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - P ip iq *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν / 2 - P ip iq *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - P iq ip *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ 2 / 4 - P iq ip *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ 2 / 4 - P iq ip *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ 2 / 4 + P iq iq ^ 2 *
        M iq iq * ci ν ^ 3 / 16 + P iq iq * path1 R 1 (rowS C 1) (colS C 1) *
        ci ν ^ 2 / 4 - P iq iq * path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ 2 / 4 -
        P iq iq * path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ 2 / 4 + P iq iq *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ 2 / 4 + P iq iq *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ 2 / 4 - P iq iq *
        path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ 2 / 4 - M ip iq *
        path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ 2 / 8 + M iq ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ 2 / 4 + M iq iq *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ 2 / 8 - M iq iq *
        path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ 2 / 4 + C ip ip * C ip iq *
        P iq ip * ci ν ^ 3 / 8 + C ip ip * C iq ip * P ip iq * ci ν ^ 3 / 8 +
        C ip iq * C iq ip * P ip ip * ci ν ^ 3 / 8 - C ip iq * C iq iq * P iq ip *
        ci ν ^ 3 / 8 - C iq ip * C iq iq * P ip iq * ci ν ^ 3 / 8 - P ip ip *
        P ip iq * M iq ip * ci ν ^ 3 / 4 + P ip ip * P iq ip * M ip iq *
        ci ν ^ 3 / 16 + P ip iq * P iq ip * M iq iq * ci ν ^ 3 / 32 + P ip iq *
        P iq iq * M iq ip * ci ν ^ 3 / 4 - P iq ip * P iq iq * M ip iq *
        ci ν ^ 3 / 16] (R 1 *ᵥ ((path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
        P ip ip * P ip iq * ci ν ^ 2 / 4 + P ip iq * P iq iq * ci ν ^ 2 / 4) •
        (colS M 0) + (P iq iq ^ 2 * ci ν ^ 2 / 8 +
        path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - P ip iq * P iq ip *
        ci ν ^ 2 / 16) • (colS M 1) + (-path1 R (-1) (rowS C 0) (colS C 1) *
        ci ν / 2 - path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq *
        ci ν ^ 2 / 4 - C ip iq * C iq iq * ci ν ^ 2 / 4 + P ip ip * M ip iq *
        ci ν ^ 2 / 8 - P ip iq * M ip ip * ci ν ^ 2 / 4 + P ip iq * M iq iq *
        ci ν ^ 2 / 4 - P iq iq * M ip iq * ci ν ^ 2 / 4) • (colS P 0) +
        (path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip *
        ci ν ^ 2 / 4 - C iq ip * P ip iq * ci ν ^ 2 / 4) • (colS C 1) + (-P ip ip *
        P ip iq * ci ν / 2) • (R 1 *ᵥ (colS M 0)) + (-P ip iq * P iq ip *
        ci ν / 4) • (R 1 *ᵥ (colS M 1)) + (C ip iq * C iq iq * ci ν / 2 +
        P ip iq * M ip ip * ci ν / 2) • (R 1 *ᵥ (colS P 0)) +
        (-path1 R (-1) (rowS C 1) (colS C 1) - path1 R 1 (rowS M 1) (colS P 1) -
        path1 R (-3) (rowS P 1) (colS M 1) + C ip iq * C iq ip * ci ν / 2 +
        P iq ip * M ip iq * ci ν / 4) • (R 1 *ᵥ (colS P 1)) +
        (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) +
        C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R 1 *ᵥ
        (colS C 0)) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq *
        ci ν / 2) • (R 1 *ᵥ (colS C 1)) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (colS P 1))) + (P iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 1))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 0))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 1))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 0))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 1))) + (C iq iq ^ 2 + P ip iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ
        (colS P 1))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R 1 *ᵥ (R 1
        *ᵥ (colS C 0))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS P 0)))) + (-P ip iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS M 0)))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS P 1)))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS C 0)))) + (-P ip iq) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))) + (-P ip iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))) + (-C iq iq) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (-C iq iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))) + (-P ip iq) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 1))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))))) := by
  have hM := star_Am hP
  rw [resC3m1, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg]
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW,
      List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM]
    module

omit [DecidableEq Y] in
set_option maxHeartbeats 4000000 in
/-- **The conjugate of `c₃(1)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC3p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC3p1 ν R C P M) = Sum.elim ![-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) *
        ci ν / 2 - path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
        path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
        path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν / 2 -
        path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν / 2 -
        path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
        path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν / 2 -
        C ip ip ^ 2 * C ip iq * ci ν ^ 3 / 8 + C ip ip *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ 2 / 4 + C ip ip *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ 2 / 4 + C ip ip *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ 2 / 4 + C ip iq ^ 2 * C iq ip *
        ci ν ^ 3 / 8 - C ip iq * C iq iq ^ 2 * ci ν ^ 3 / 8 + C ip iq *
        path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ 2 / 4 - C ip iq *
        path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ 2 / 4 + C ip iq *
        path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ 2 / 4 - C ip iq *
        path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ 2 / 4 + C ip iq *
        path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ 2 / 4 - C ip iq *
        path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ 2 / 4 - C iq iq *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ 2 / 4 - C iq iq *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ 2 / 4 - C iq iq *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ 2 / 4 + C iq iq *
        pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + C iq iq *
        pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 + C iq iq *
        pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + P ip ip *
        path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ 2 / 8 + P ip ip *
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ 2 / 8 - P ip iq *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ 2 / 4 + P ip iq *
        path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ 2 / 4 - P ip iq *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ 2 / 4 + P ip iq *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ 2 / 4 + P ip iq *
        pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip iq *
        pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 - P iq iq *
        path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ 2 / 4 - P iq iq *
        path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ 2 / 4 - M ip ip *
        path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ 2 / 4 - M ip ip *
        path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ 2 / 4 + M ip iq *
        path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ 2 / 8 - M ip iq *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ 2 / 4 + M ip iq *
        path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ 2 / 8 - M ip iq *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ 2 / 4 + M iq iq *
        path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ 2 / 4 + M iq iq *
        path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ 2 / 4 + C ip ip * C ip iq *
        C iq iq * ci ν ^ 3 / 4 - 3 * C ip ip * P ip ip * M ip iq * ci ν ^ 3 / 32 +
        C ip ip * P ip iq * M ip ip * ci ν ^ 3 / 8 - C ip ip * P ip iq * M iq iq *
        ci ν ^ 3 / 8 + C ip ip * P iq iq * M ip iq * ci ν ^ 3 / 8 + C ip iq *
        P ip ip * M ip ip * ci ν ^ 3 / 16 - C ip iq * P ip ip * M iq iq *
        ci ν ^ 3 / 16 - C ip iq * P ip iq * M iq ip * ci ν ^ 3 / 4 + 3 * C ip iq *
        P iq ip * M ip iq * ci ν ^ 3 / 16 - C ip iq * P iq iq * M ip ip *
        ci ν ^ 3 / 8 - C iq ip * P ip iq * M ip iq * ci ν ^ 3 / 16 + 3 * C iq iq *
        P ip ip * M ip iq * ci ν ^ 3 / 32 - C iq iq * P ip iq * M ip ip *
        ci ν ^ 3 / 8 + C iq iq * P ip iq * M iq iq * ci ν ^ 3 / 8 - C iq iq *
        P iq iq * M ip iq * ci ν ^ 3 / 8,
        0] (R (-1) *ᵥ ((path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip *
        ci ν ^ 2 / 4 - C iq ip * P ip iq * ci ν ^ 2 / 4) • (colS M 1) +
        (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq *
        ci ν ^ 2 / 16 + C ip iq * M ip ip * ci ν ^ 2 / 8 + C ip iq * M iq iq *
        ci ν ^ 2 / 8 - C iq iq * M ip iq * ci ν ^ 2 / 16) • (colS P 0) +
        (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip *
        ci ν ^ 2 / 4 + C iq ip * M ip iq * ci ν ^ 2 / 8) • (colS P 1) +
        (-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq *
        ci ν ^ 2 / 4 - C ip iq * C iq iq * ci ν ^ 2 / 4 + P ip ip * M ip iq *
        ci ν ^ 2 / 8 - P ip iq * M ip ip * ci ν ^ 2 / 4 + P ip iq * M iq iq *
        ci ν ^ 2 / 4 - P iq iq * M ip iq * ci ν ^ 2 / 4) • (colS C 0) +
        (-path1 R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS P 0) (colS C 1) +
        C ip iq * P ip ip * ci ν / 2 - C ip iq * P iq iq * ci ν / 2) • (R (-1) *ᵥ
        (colS M 0)) + (-C iq ip * P ip iq * ci ν / 2 - C iq iq * P iq iq *
        ci ν / 2) • (R (-1) *ᵥ (colS M 1)) + (C iq iq * M ip iq * ci ν / 4) •
        (R (-1) *ᵥ (colS P 0)) + (C iq iq * M iq iq * ci ν / 2) • (R (-1) *ᵥ
        (colS P 1)) + (C ip iq * C iq iq * ci ν / 2 + P ip iq * M ip ip *
        ci ν / 2) • (R (-1) *ᵥ (colS C 0)) + (-path1 R (-1) (rowS C 1) (colS C 1) -
        path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) +
        C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (R (-1) *ᵥ
        (colS C 1)) + (-C ip iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))) + (P iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 1))) + (-C ip iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 0))) + (-M ip iq * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS C 0))) + (-M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS C 1))) + (P iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 1))) + (-M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 0))) + (-M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 1))) + (-C ip iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 0))) + (C ip ip * P ip iq + C iq iq * P ip iq) • (R (-1) *ᵥ
        (R (-1) *ᵥ (colS M 0))) + (C iq iq ^ 2 + P ip iq * M iq ip) • (R (-1) *ᵥ
        (R (-1) *ᵥ (colS C 1))) + (-C iq iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS P 1)))) + (-P ip iq) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS C 0)))) + (-C iq iq) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 1)))) + (-P ip iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS M 0)))) + (-C iq iq) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (-C iq iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))) + (-P ip iq) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))) + (-C iq iq) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 1)))) + (-P ip iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))) + (-C iq iq) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 1))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 1))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))))) := by
  have hM := star_Am hP
  rw [resC3p1, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg]
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW,
      List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM]
    module

omit [DecidableEq Y] in
set_option maxHeartbeats 4000000 in
/-- **The conjugate of `c₃(3)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC3p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC3p3 ν R C P M) = Sum.elim ![-path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) *
        ci ν / 4 - path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν / 4 -
        path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν / 4 -
        path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν / 4 -
        path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν / 4 -
        path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν / 4 -
        C ip ip ^ 2 * M ip iq * ci ν ^ 3 / 64 + C ip ip *
        path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ 2 / 16 + C ip ip *
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ 2 / 16 - C ip iq ^ 2 * M iq ip *
        ci ν ^ 3 / 16 + C ip iq * path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ 2 / 8 +
        C ip iq * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ 2 / 8 + C ip iq *
        path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ 2 / 8 + C ip iq *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ 2 / 8 - C iq iq ^ 2 * M ip iq *
        ci ν ^ 3 / 64 - C iq iq * path1 R (-3) (rowS C 0) (colS M 1) *
        ci ν ^ 2 / 16 - C iq iq * path1 R (-1) (rowS M 0) (colS C 1) *
        ci ν ^ 2 / 16 + C iq iq * pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 +
        C iq iq * pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + P ip ip *
        path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ 2 / 24 + 3 * P ip iq *
        M ip ip ^ 2 * ci ν ^ 3 / 32 - P ip iq * M iq iq ^ 2 * ci ν ^ 3 / 32 -
        P ip iq * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ 2 / 16 + P ip iq *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ 2 / 16 + P ip iq *
        pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + P iq ip * M ip iq ^ 2 *
        ci ν ^ 3 / 64 - P iq iq * path1 R (-1) (rowS M 0) (colS M 1) *
        ci ν ^ 2 / 8 + M ip ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ 2 / 8 +
        M ip ip * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ 2 / 8 + M ip ip *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ 2 / 8 + M ip iq *
        path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ 2 / 16 - M ip iq *
        path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ 2 / 16 + M ip iq *
        path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ 2 / 16 - M ip iq *
        path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ 2 / 16 + M ip iq *
        path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ 2 / 16 - M ip iq *
        path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ 2 / 16 + M iq iq *
        path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ 2 / 8 + M iq iq *
        path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ 2 / 8 + M iq iq *
        path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ 2 / 8 - 3 * C ip ip * C ip iq *
        M ip ip * ci ν ^ 3 / 32 - C ip ip * C ip iq * M iq iq * ci ν ^ 3 / 32 +
        C ip ip * C iq iq * M ip iq * ci ν ^ 3 / 32 + 3 * C ip iq * C iq iq *
        M ip ip * ci ν ^ 3 / 32 + C ip iq * C iq iq * M iq iq * ci ν ^ 3 / 32 -
        P ip ip * M ip ip * M ip iq * ci ν ^ 3 / 24 - P ip ip * M ip iq *
        M iq iq * ci ν ^ 3 / 48 - P ip iq * M ip ip * M iq iq * ci ν ^ 3 / 16 -
        P ip iq * M ip iq * M iq ip * ci ν ^ 3 / 32 + P iq iq * M ip ip *
        M ip iq * ci ν ^ 3 / 16,
        -path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν / 2 -
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν / 2 -
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν / 2 -
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν / 2 -
        path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν / 2 -
        path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν / 2 + C ip iq *
        path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ 2 / 4 + C ip iq *
        path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ 2 / 4 + C iq ip *
        path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ 2 / 8 + C iq ip *
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ 2 / 8 + C iq iq *
        pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + C iq iq *
        pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 - P ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ 2 / 4 + P ip iq *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + P iq ip *
        path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ 2 / 12 - P iq iq *
        M iq iq ^ 2 * ci ν ^ 3 / 16 - P iq iq *
        path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ 2 / 4 + P iq iq *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ 2 / 8 + M ip iq *
        path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ 2 / 8 + M ip iq *
        path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ 2 / 8 + M ip iq *
        path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ 2 / 8 + M iq ip *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ 2 / 4 + M iq ip *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ 2 / 4 + M iq ip *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ 2 / 4 - M iq iq *
        path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ 2 / 4 + M iq iq *
        path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ 2 / 4 - M iq iq *
        path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ 2 / 4 + M iq iq *
        path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ 2 / 4 - M iq iq *
        path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ 2 / 4 + M iq iq *
        path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ 2 / 4 - C ip ip * C ip iq *
        M iq ip * ci ν ^ 3 / 8 - C ip ip * C iq ip * M ip iq * ci ν ^ 3 / 32 -
        C ip iq * C iq ip * M ip ip * ci ν ^ 3 / 16 + C ip iq * C iq ip * M iq iq *
        ci ν ^ 3 / 16 + C ip iq * C iq iq * M iq ip * ci ν ^ 3 / 8 + C iq ip *
        C iq iq * M ip iq * ci ν ^ 3 / 32 - P ip ip * M ip iq * M iq ip *
        ci ν ^ 3 / 16 + P ip iq * M ip ip * M iq ip * ci ν ^ 3 / 4 - P ip iq *
        M iq ip * M iq iq * ci ν ^ 3 / 4 - P iq ip * M ip ip * M ip iq *
        ci ν ^ 3 / 48 + P iq ip * M ip iq * M iq iq * ci ν ^ 3 / 48 + 3 * P iq iq *
        M ip iq * M iq ip * ci ν ^ 3 / 32] (R (-3) *ᵥ
        ((-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq *
        ci ν ^ 2 / 4 - C ip iq * C iq iq * ci ν ^ 2 / 4 + P ip ip * M ip iq *
        ci ν ^ 2 / 8 - P ip iq * M ip ip * ci ν ^ 2 / 4 + P ip iq * M iq iq *
        ci ν ^ 2 / 4 - P iq iq * M ip iq * ci ν ^ 2 / 4) • (colS M 0) +
        (-path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 + M ip ip * M ip iq *
        ci ν ^ 2 / 24 + M ip iq * M iq iq * ci ν ^ 2 / 12) • (colS P 0) +
        (M iq iq ^ 2 * ci ν ^ 2 / 8 - path1 R (-3) (rowS M 1) (colS M 1) *
        ci ν / 4 + M ip iq * M iq ip * ci ν ^ 2 / 16) • (colS P 1) +
        (-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq *
        ci ν ^ 2 / 16 + C ip iq * M ip ip * ci ν ^ 2 / 8 + C ip iq * M iq iq *
        ci ν ^ 2 / 8 - C iq iq * M ip iq * ci ν ^ 2 / 16) • (colS C 0) +
        (-path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip *
        ci ν ^ 2 / 4 + C iq ip * M ip iq * ci ν ^ 2 / 8) • (colS C 1) + (C ip iq *
        C iq iq * ci ν / 2 + P ip iq * M ip ip * ci ν / 2) • (R (-3) *ᵥ
        (colS M 0)) + (-path1 R (-1) (rowS C 1) (colS C 1) -
        path1 R 1 (rowS M 1) (colS P 1) - path1 R (-3) (rowS P 1) (colS M 1) +
        C ip iq * C iq ip * ci ν / 2 + P iq ip * M ip iq * ci ν / 4) • (R (-3) *ᵥ
        (colS M 1)) + (C iq iq * M ip iq * ci ν / 4) • (R (-3) *ᵥ (colS C 0)) +
        (C iq iq * M iq iq * ci ν / 2) • (R (-3) *ᵥ (colS C 1)) + (P iq iq *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip iq *
        ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-M iq iq *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1))) + (-C ip iq *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (-M ip iq *
        ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0))) + (-M iq iq *
        ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1))) + (-C ip iq *
        ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (-M ip iq *
        ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0))) + (-M iq iq *
        ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) + (C iq iq ^ 2 +
        P ip iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))) + (-P ip iq) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C iq iq) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-C iq iq) •
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-P ip iq) •
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C iq iq) •
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-C iq iq) •
        (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) + (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) + (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (P.toBlocks₂₂ *ᵥ
        (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))))) := by
  have hM := star_Am hP
  rw [resC3p3, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil,
      star_dot, star_mulVec_map, hR, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq,
      path2, pathW,
      List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM]
    module

end powerlib.ParametricResonance.ModalFifthThirdHarmonics
