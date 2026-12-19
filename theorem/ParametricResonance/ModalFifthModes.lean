import theorem.ParametricResonance.ModalFifthOrder

/-! # Block cores at fifth order: diagonalizable stable blocks, sums over the modes

`ModalFifthOrder` writes the fifth-order coefficients `a₅`, `b₅` and the fifth-order quantity
`harmK 4` of a block core through the resolvents `R(m) = (jmν − A_s)⁻¹` of its stable block
(`ModalFifthOrder.resA5`, `resB5`, `resFifthK`), for every real `A_s`. This file gives the modal
form for a diagonalizable `A_s = V diag(λ) W`, as `ModalFourthOrder` does at fourth order.

* Change of stable coordinates (`stab_mulVec_inl`, `resC4m3_stab`, `resC4m1_stab`,
  `resC4p1_stab`, `resC4p3_stab`, `res_stab5`). For `V W = 1` the fourth-order harmonics of
  `(W R V, stab W V C, stab W V P, stab W V M)` are those of `(R, C, P, M)` with the stable part
  `y ↦ W y`, and `resA5`, `resB5` are invariant.
* The coefficients for a diagonalizable block (`coeffs5_modal`, `fifthK_modal`,
  `core_fifth_modal`): `a₅`, `b₅` and `harmK 4` are `resA5`, `resB5`, `resFifthK` of the diagonal
  resolvents `ModalThirdOrder.modalRes ν λ` and the modal matrices in the eigenbasis
  `ModalThirdOrder.stab W V C`, …
* The four-resolvent words as sums over the modes (`pathW_modalRes_RKRKRKR`,
  `pathW_modalRes_RKRKRR`, `pathW_modalRes_RKRRKR`, `pathW_modalRes_RRKRKR`, `pathW_modalRes_RKRRR`,
  `pathW_modalRes_RRKRR`, `pathW_modalRes_RRRKR`, `pathW_modalRes_RRRR`): the eight word shapes of
  `resA5`, `resB5` through four resolvents (runs `R(m)^r` of equal resolvents separated by
  stable–stable blocks), with the poles `(jmν − λᵢ)^r`. The words through at most three
  resolvents are `ModalThirdOrder.path1_modalRes`, `pathSq_modalRes`, `path2_modalRes` and
  `ModalFourthOrder.pathW_modalRes`, `pathW_modalRes_RRKR`, `pathW_modalRes_RKRR`,
  `pathW_modalRes_RRR`.
* Verdicts (`modal_fifth_order`, in physical coordinates `physical_modal_fifth_order`): for
  `A_s = V diag(λ) W`, `Re λᵢ < 0`, on the first-order boundary with
  `BlockCoreClosedForm.blockMixed = 0` and the modal `ModalThirdOrder.resThirdK = 0`,
  `ModalFourthOrder.resFourthK = 0`, the sign of the modal sum `resFifthK` decides (inside the
  unit circle / Floquet unstable, all small `ε > 0`); the same modal sum gives the frame exponent
  `κ₄ = T resFifthK/(2(shiftRe B − s))` and the critical multiplier
  `−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵ + O(ε⁶)`, in physical coordinates
  `−1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with real harmonic data;
  `A_s = V diag(λ) W` with `W V = 1`, complex `λᵢ`, `Re λᵢ ≠ 0` (the verdicts: `Re λᵢ < 0`,
  `ω > 0`, `T = 2π/ω`, all sufficiently small `ε > 0`).
* Defective (Jordan) stable blocks at fifth order: `JordanFifthOrder`.
* Sixth order: `ModalSixthModes` (diagonalizable and Jordan stable blocks, the verdict, `κ₅` and
  the critical multiplier); path words of every length as sums over the modes:
  `ModalWordSums.pathW_modalRes_runWord`, of which the lemmas `pathW_modalRes_*` here are the
  cases with four resolvents.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the explicit mode sums at fifth order, left open in
`theorem/ParametricResonance/ModalFifthOrder.lean`, Scope);
`ModalFifthOrder.coeffs5_resolvent_form`, `ModalFifthOrder.fifthK_resolvent_form`,
`ModalFifthOrder.core_fifth_resolvent_form`, `ModalFifthOrder.resolvent_fifth_kappa`,
`ModalFifthOrder.resolvent_fifth_multiplier`,
`ModalFifthOrder.resolvent_fifth_order`, `ModalFifthOrder.physical_resolvent_fifth_order`,
`ModalFourthOrder.res_stab4`, `ModalFourthOrder.mulVec_stab`, `ModalFourthOrder.dot_stab`,
`ModalThirdOrder.res_conj_modal`, `ModalThirdOrder.spectralRadius_expS_modal`
(`theorem/ParametricResonance/ModalFifthOrder.lean`,
`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `stab_mulVec_inl` — the critical rows of a modal matrix in the eigenbasis.
* `resC4m3_stab`, `resC4m1_stab`, `resC4p1_stab`, `resC4p3_stab`, `res_stab5` — the change of
  stable coordinates.
* `coeffs5_modal`, `fifthK_modal`, `core_fifth_modal` — diagonalizable stable blocks.
* `pathW_modalRes_RKRKRKR`, `pathW_modalRes_RKRKRR`, `pathW_modalRes_RKRRKR`,
  `pathW_modalRes_RRKRKR`, `pathW_modalRes_RKRRR`, `pathW_modalRes_RRKRR`, `pathW_modalRes_RRRKR`,
  `pathW_modalRes_RRRR` — the four-resolvent words as sums over the modes.
* `modal_fifth_order`, `physical_modal_fifth_order` — the verdicts, `κ₄` and the critical
  multiplier.

Corrections.
None: an extension (the modal sums of `ModalFifthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthModes

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic (aS bS)
open AllOrdersIdentification (harmK)
open ModalThirdOrder
open ModalFourthOrder (pathW resFourthK res_stab4 mulVec_stab dot_stab core_fourth_resolvent_form
  core_fourth_modal)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalFifthOrder (resA5 resB5 resFifthK coeffs5_resolvent_form fifthK_resolvent_form
  core_fifth_resolvent_form resolvent_fifth_order resolvent_fifth_kappa resolvent_fifth_multiplier
  physical_resolvent_fifth_order)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Change of stable coordinates -/

section Stab

/-- **The critical rows of a modal matrix in the eigenbasis** (`V W = 1`): `stab W V X` acting on
a vector whose stable part is `W y` has the critical rows of `X` acting on the vector with stable
part `y`. -/
@[tmio T, powerlib_foundation] theorem stab_mulVec_inl {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (x : Fin 2 ⊕ Y → ℂ) (a : Fin 2) :
    (stab W V X *ᵥ Sum.elim (fun a => x (Sum.inl a)) (W *ᵥ fun y => x (Sum.inr y))) (Sum.inl a) =
      (X *ᵥ x) (Sum.inl a) := by
  have h : fromBlocks 1 0 0 V *ᵥ Sum.elim (fun a => x (Sum.inl a)) (W *ᵥ fun y => x (Sum.inr y)) =
      x := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      Matrix.mulVec_mulVec, hVW, Matrix.zero_mul, add_zero, zero_add]
    funext i; rcases i with i | i <;> rfl
  rw [stab, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.fromBlocks_mulVec]
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-3)` in the eigenbasis** (`V W = 1`): `resC4m3` of
`(W R V, stab W V C, stab W V P, stab W V M)` has the critical part of `resC4m3` of `(R, C, P, M)`
and the stable part `W y`. -/
@[tmio T, powerlib_foundation] theorem resC4m3_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resC4m3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) =
      Sum.elim (fun a => resC4m3 ν R C P M (Sum.inl a))
        (W *ᵥ fun y => resC4m3 ν R C P M (Sum.inr y)) := by
  rw [resC4m3, resC4m3]
  simp only [Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-1)` in the eigenbasis** (`V W = 1`): `resC4m1` of
`(W R V, stab W V C, stab W V P, stab W V M)` has the critical part of `resC4m1` of `(R, C, P, M)`
and the stable part `W y`. -/
@[tmio T, powerlib_foundation] theorem resC4m1_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resC4m1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) =
      Sum.elim (fun a => resC4m1 ν R C P M (Sum.inl a))
        (W *ᵥ fun y => resC4m1 ν R C P M (Sum.inr y)) := by
  rw [resC4m1, resC4m1]
  simp only [Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(1)` in the eigenbasis** (`V W = 1`): `resC4p1` of
`(W R V, stab W V C, stab W V P, stab W V M)` has the critical part of `resC4p1` of `(R, C, P, M)`
and the stable part `W y`. -/
@[tmio T, powerlib_foundation] theorem resC4p1_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resC4p1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) =
      Sum.elim (fun a => resC4p1 ν R C P M (Sum.inl a))
        (W *ᵥ fun y => resC4p1 ν R C P M (Sum.inr y)) := by
  rw [resC4p1, resC4p1]
  simp only [Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(3)` in the eigenbasis** (`V W = 1`): `resC4p3` of
`(W R V, stab W V C, stab W V P, stab W V M)` has the critical part of `resC4p3` of `(R, C, P, M)`
and the stable part `W y`. -/
@[tmio T, powerlib_foundation] theorem resC4p3_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resC4p3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) =
      Sum.elim (fun a => resC4p3 ν R C P M (Sum.inl a))
        (W *ᵥ fun y => resC4p3 ν R C P M (Sum.inr y)) := by
  rw [resC4p3, resC4p3]
  simp only [Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- **The fifth-order coefficients are invariant under a change of stable coordinates**: for
`V W = 1`, `resA5`, `resB5` of `(R, C, P, M)` and of `(W R V, stab W V C, stab W V P,
stab W V M)` agree. -/
@[tmio T, powerlib_foundation] theorem res_stab5 {V W : Matrix Y Y ℂ} (hVW : V * W = 1) (ν : ℝ)
    (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA5 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resA5 ν R C P M ∧
      resB5 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resB5 ν R C P M := by
  refine ⟨?_, ?_⟩
  · rw [resA5, resA5, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      resC4p1_stab hVW, resC4m1_stab hVW, resC4p3_stab hVW, stab_mulVec_inl hVW,
      stab_mulVec_inl hVW, stab_mulVec_inl hVW]
  · rw [resB5, resB5, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      resC4m1_stab hVW, resC4m3_stab hVW, resC4p1_stab hVW, stab_mulVec_inl hVW,
      stab_mulVec_inl hVW, stab_mulVec_inl hVW]

end Stab

/-! ## Diagonalizable stable blocks: sums over the modes -/

section Modal

/-- **The fifth-order coefficients for a diagonalizable stable block, as sums over its modes.**
For real harmonic data `D` with `A_s = V diag(λ) W` (`W V = 1`, complex `λᵢ`, `Re λᵢ ≠ 0`):
`a₅ = aS D 5`, `b₅ = bS D 5` are `resA5`, `resB5` with the diagonal resolvents `modalRes ν λ` and
the modal matrices in the eigenbasis `stab W V C`, … (every path word is then a finite sum over
the modes: `pathW_modalRes_RKRKRKR`, `pathW_modalRes_RKRKRR`, `pathW_modalRes_RKRRKR`,
`pathW_modalRes_RRKRKR`, `pathW_modalRes_RKRRR`, `pathW_modalRes_RRKRR`, `pathW_modalRes_RRRKR`,
`pathW_modalRes_RRRR` and the words through at most three resolvents of
`ModalFourthOrder.coeffs4_modal`). -/
@[tmio T, powerlib_foundation] theorem coeffs5_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 5 = resA5 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      bS D 5 = resB5 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) := by
  obtain ⟨h1, h2⟩ := coeffs5_resolvent_form D hC hP
  obtain ⟨e1, e2⟩ := res_stab5 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_modal D hWV hAs hlam] at e1 e2
  exact ⟨h1.trans e1.symm, h2.trans e2.symm⟩

/-- **The fifth-order quantity for a diagonalizable stable block** (hypotheses of
`coeffs5_modal`): `harmK D 4` is `resFifthK` of the diagonal resolvents and the modal matrices in
the eigenbasis. -/
@[tmio T, powerlib_foundation] theorem fifthK_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 4 = resFifthK D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap)
      (stab W V D.Am) := by
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  obtain ⟨e6, e7⟩ := res_stab4 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  obtain ⟨e8, e9⟩ := res_stab5 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_modal D hWV hAs hlam] at e2 e3 e4 e5 e6 e7 e8 e9
  rw [fifthK_resolvent_form D hC hP, resFifthK, resFifthK, e2, e3, e4, e5, e6, e7, e8, e9,
    stab_crit, stab_crit]

/-- **The fifth-order quantity of a block core with a diagonalizable stable block, as a sum over
its modes.** With `A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ ≠ 0`): `harmK 4` of the core is
`resFifthK` of `modalRes (ω/2) λ` and `stab W V (coreC s d B)`, `stab W V (coreP A)`,
`stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_fifth_modal (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 4 =
      resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
        (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  exact fifthK_modal _ hWV hAs hlam (coreC_star s d B) (coreP_star A)

/-- **The path word `u R(m) K R(n) K' R(k) K'' R(p) w` through diagonal resolvents**, a
four-resolvent word of `ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the
couplings `uᵢ`, the entries of the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one
for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RKRKRKR (ν : ℝ) (lam : Y → ℂ)
    (m n k p : ℤ) (u : Y → ℂ) (K K' K'' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, K, modalRes ν lam n, K', modalRes ν lam k, K'', modalRes ν lam p] w =
      ∑ i, ∑ j, ∑ l, ∑ t, u i * K i j * K' j l * K'' l t * w t / ((I * (m : ℂ) * (ν : ℂ) - lam i) *
        (I * (n : ℂ) * (ν : ℂ) - lam j) * (I * (k : ℂ) * (ν : ℂ) - lam l) *
        (I * (p : ℂ) * (ν : ℂ) - lam t)) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m) K R(n) K' R(k)² w` through diagonal resolvents**, a four-resolvent word
of `ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries
of the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RKRKRR (ν : ℝ) (lam : Y → ℂ)
    (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, K, modalRes ν lam n, K', modalRes ν lam k, modalRes ν lam k] w =
      ∑ i, ∑ j, ∑ l, u i * K i j * K' j l * w l / ((I * (m : ℂ) * (ν : ℂ) - lam i) *
        (I * (n : ℂ) * (ν : ℂ) - lam j) * (I * (k : ℂ) * (ν : ℂ) - lam l) ^ 2) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m) K R(n)² K' R(k) w` through diagonal resolvents**, a four-resolvent word
of `ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries
of the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RKRRKR (ν : ℝ) (lam : Y → ℂ)
    (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, K, modalRes ν lam n, modalRes ν lam n, K', modalRes ν lam k] w =
      ∑ i, ∑ j, ∑ l, u i * K i j * K' j l * w l / ((I * (m : ℂ) * (ν : ℂ) - lam i) *
        (I * (n : ℂ) * (ν : ℂ) - lam j) ^ 2 * (I * (k : ℂ) * (ν : ℂ) - lam l)) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m)² K R(n) K' R(k) w` through diagonal resolvents**, a four-resolvent word
of `ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries
of the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RRKRKR (ν : ℝ) (lam : Y → ℂ)
    (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, modalRes ν lam m, K, modalRes ν lam n, K', modalRes ν lam k] w =
      ∑ i, ∑ j, ∑ l, u i * K i j * K' j l * w l / ((I * (m : ℂ) * (ν : ℂ) - lam i) ^ 2 *
        (I * (n : ℂ) * (ν : ℂ) - lam j) * (I * (k : ℂ) * (ν : ℂ) - lam l)) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m) K R(n)³ w` through diagonal resolvents**, a four-resolvent word of
`ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries of
the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RKRRR (ν : ℝ) (lam : Y → ℂ)
    (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, K, modalRes ν lam n, modalRes ν lam n, modalRes ν lam n] w =
      ∑ i, ∑ j, u i * K i j * w j / ((I * (m : ℂ) * (ν : ℂ) - lam i) *
        (I * (n : ℂ) * (ν : ℂ) - lam j) ^ 3) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m)² K R(n)² w` through diagonal resolvents**, a four-resolvent word of
`ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries of
the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RRKRR (ν : ℝ) (lam : Y → ℂ)
    (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, modalRes ν lam m, K, modalRes ν lam n, modalRes ν lam n] w =
      ∑ i, ∑ j, u i * K i j * w j / ((I * (m : ℂ) * (ν : ℂ) - lam i) ^ 2 *
        (I * (n : ℂ) * (ν : ℂ) - lam j) ^ 2) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m)³ K R(n) w` through diagonal resolvents**, a four-resolvent word of
`ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries of
the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RRRKR (ν : ℝ) (lam : Y → ℂ)
    (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, modalRes ν lam m, modalRes ν lam m, K, modalRes ν lam n] w =
      ∑ i, ∑ j, u i * K i j * w j / ((I * (m : ℂ) * (ν : ℂ) - lam i) ^ 3 *
        (I * (n : ℂ) * (ν : ℂ) - lam j)) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- **The path word `u R(m)⁴ w` through diagonal resolvents**, a four-resolvent word of
`ModalFifthOrder.resA5`, `resB5`, as a finite sum over the modes: the couplings `uᵢ`, the entries of
the stable–stable blocks and `wⱼ`, over the poles `(jmν − λᵢ)^r`, one for each run `R(m)^r`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_RRRR (ν : ℝ) (lam : Y → ℂ)
    (m : ℤ) (u : Y → ℂ) (w : Y → ℂ) :
    pathW u [modalRes ν lam m, modalRes ν lam m, modalRes ν lam m, modalRes ν lam m] w =
      ∑ i, u i * w i / (I * (m : ℂ) * (ν : ℂ) - lam i) ^ 4 := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [pathW, List.foldr_cons, List.foldr_nil, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring


/-- **A block core with a diagonalizable stable block on its fourth-order boundary, decided by
sums over the modes.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `A_s = V diag(λ) W`
(`W V = 1`, `Re λᵢ < 0`), on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² =
|g/2|²`, `s > shiftRe B`, with `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the modal
`ModalThirdOrder.resThirdK = 0`, `ModalFourthOrder.resFourthK = 0` at
`(ω/2, modalRes (ω/2) λ, stab W V (coreC s d B), stab W V (coreP A), stab W V (coreP Ā))`: the
sign of the modal sum `resFifthK` at the same data decides — positive puts every Floquet
multiplier inside the unit circle, negative gives Floquet instability, for all small `ε > 0`.
The size of the effect is the same modal sum: the frame exponents `κ_j` vanish for `j < 4`,
`κ₄ = T resFifthK/(2(shiftRe B − s))` (`T = 2π/ω`), and there is `K ≥ 0` such that for all small
`ε > 0` the monodromy has a real eigenvalue within `K ε⁶` of
`−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵` (`ModalFifthOrder.resolvent_fifth_kappa`,
`ModalFifthOrder.resolvent_fifth_multiplier`, `core_fifth_modal`). -/
@[tmio T, powerlib_foundation] theorem modal_fifth_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) ∧
      (∀ j < 4, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
      BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 4 =
        2 * Real.pi / ω * resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) / (2 * (shiftRe B - s)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
        (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
          Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
            0 ∧
        |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (modalRes (ω / 2) lam)
            (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
            (2 * (shiftRe B - s)) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form s d ω As A B).2, (core_modal s d ω hWV hAs hl A B).2]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form s d ω As A B, core_fourth_modal s d ω hWV hAs hl A B]
    exact hk4
  have h := resolvent_fifth_order hω As A B hρ hs hb hm hk' hk4'
  have hκ := resolvent_fifth_kappa hω As A B hρ hs hb hm hk' hk4'
  have hμ := resolvent_fifth_multiplier hω As A B hρ hs hb hm hk' hk4'
  rw [← core_fifth_resolvent_form s d ω As A B, core_fifth_modal s d ω hWV hAs hl A B] at h hκ hμ
  exact ⟨h.1, h.2, hκ.1, hκ.2, hμ⟩

end Modal

/-! ## Physical coordinates -/

section Physical

open Transform (complexSymm)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The fifth-order verdict and critical multiplier in physical coordinates for a
diagonalizable stable block.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`),
`A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ < 0`), `A = Q A₁ P`, `B = Q A₀' P`, on the first-order
boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`, with
`blockMixed 0 0 ω A_s A B = 0` and the modal `resThirdK = resFourthK = 0` at
`(ω/2, modalRes (ω/2) λ, stab W V (coreC 0 0 B), stab W V (coreP A), stab W V (coreP Ā))`. Then,
for all small `ε > 0`, for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: the modal sum `resFifthK > 0` at the
same data puts every Floquet multiplier inside the unit circle, `resFifthK < 0` gives Floquet
instability, and there is a real multiplier `μ_c = −1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`
(`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem physical_modal_fifth_order {ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (modalRes (ω / 2) lam)
          (stab W V (coreC 0 0 B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * shiftRe B) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form 0 0 ω As A B).2, (core_modal 0 0 ω hWV hAs hl A B).2]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form 0 0 ω As A B, core_fourth_modal 0 0 ω hWV hAs hl A B]
    exact hk4
  have h := physical_resolvent_fifth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk' hk4'
  rwa [← core_fifth_resolvent_form 0 0 ω As A B, core_fifth_modal 0 0 ω hWV hAs hl A B] at h

end Physical

end powerlib.ParametricResonance.ModalFifthModes
