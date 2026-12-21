import theorem.ParametricResonance.ModalFourthOrder
import theorem.ParametricResonance.ThreeStateFourthOrder

/-! # Block cores at third and fourth order: resolvent form at one stable mode is the closed form

`ModalThirdOrder.resThirdK` and `ModalFourthOrder.resFourthK` are the third- and fourth-order
quantities `thirdK`, `fourthK` of a block core in resolvent form, for every stable block;
`ThreeStateThirdOrderGeneral.closedThirdK` and `ThreeStateFourthOrder.closedFourthK` are the same
quantities in closed form for one real stable mode `l` (polynomials in the modal entries, the
critical unit `(jν)⁻¹` and the scalar resolvents `ThreeStateThirdOrderGeneral.rs ν l m =
(jmν − l)⁻¹`). The two were generated independently (path-word engine against scalar computer
algebra). This file checks them against each other in Lean, as `ModalFifthOneMode` does at fifth
order.

* `res_one_mode`: the resolvents of the harmonic data `(ν, [l], C, P, M)` are the `1 × 1`
  matrices `[rs ν l m]` for every `m` (also where `jmν = l`, where both are `0`).
* `resThirdK_one_mode`, `resFourthK_one_mode`: for `ν ≠ 0`, every real `l` and all modal matrices
  `C`, `P`, `M` on `Fin 2 ⊕ Fin 1` from a real system (`conj C_ij = C_{σi σj}`,
  `conj P_ij = M_{σi σj}`, `σ = swapS`), `resThirdK ν (m ↦ [rs ν l m]) C P M =
  closedThirdK ν l C P M` and `resFourthK ν (m ↦ [rs ν l m]) C P M = closedFourthK ν l C P M`:
  identities of rational functions of the entries, `ν` and `l`. Both sides are `thirdK`,
  `fourthK` of the harmonic data `(ν, [l], C, P, M)` (`ModalThirdOrder.thirdK_resolvent_form`,
  `ThreeStateThirdOrderGeneral.thirdK_closed_form`, `ModalFourthOrder.fourthK_resolvent_form`,
  `ThreeStateFourthOrder.fourthK_closed_form`).

Scope.
* Generic mathematics: one real stable mode, `ν ≠ 0`, real harmonic data.
* Fifth order: `ModalFifthOneMode.resFifthK_one_mode`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (a cross-check of the two fourth-order evaluations,
left open by the report of `theorem/ParametricResonance/ModalFifthOneMode.lean`);
`ModalThirdOrder.thirdK_resolvent_form`, `ModalFourthOrder.fourthK_resolvent_form`,
`ThreeStateThirdOrderGeneral.thirdK_closed_form`, `ThreeStateFourthOrder.fourthK_closed_form`,
`ThreeStateThirdOrder.res_one` (`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`,
`theorem/ParametricResonance/ThreeStateFourthOrder.lean`,
`theorem/ParametricResonance/ThreeStateThirdOrder.lean`).

Results.
* `res_one_mode` — the resolvents of one real stable mode, at every `m`.
* `resThirdK_one_mode` — the third-order resolvent form at one stable mode is the closed form.
* `resFourthK_one_mode` — the fourth-order resolvent form at one stable mode is the closed form.

Corrections.
None: a cross-check of `ModalThirdOrder`, `ModalFourthOrder` against
`ThreeStateThirdOrderGeneral`, `ThreeStateFourthOrder`.

Family and connection conclusions.
None: identities of rational functions.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFourthOneMode

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder (swapS resThirdK thirdK_resolvent_form)
open ModalFourthOrder (resFourthK fourthK_resolvent_form)
open ThreeStateThirdOrderGeneral (rs closedThirdK thirdK_closed_form)
open ThreeStateFourthOrder (closedFourthK fourthK_closed_form)

/-- **The resolvents of one real stable mode.** For harmonic data on `Fin 2 ⊕ Fin 1` with stable
block `[l]`, `D.res m = [(jmν − l)⁻¹]` for every `m`; where `jmν = l` both sides are `0`
(the inverse of a singular matrix and of `0` are `0`). -/
@[tmio T, powerlib_foundation] theorem res_one_mode (D : HData (Fin 1)) {l : ℝ}
    (hAs : D.As = !![l]) : D.res = fun m => !![rs D.ν l m] := by
  funext m
  by_cases hz : I * (m : ℂ) * (D.ν : ℂ) - l = 0
  · have hS : (I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        D.As.map (algebraMap ℝ ℂ) = 0 := by
      ext i j; fin_cases i; fin_cases j
      simpa [hAs] using hz
    rw [HData.res, hS, Matrix.inv_zero, rs, hz, _root_.inv_zero]
    ext i j; fin_cases i; fin_cases j; rfl
  · exact ThreeStateThirdOrder.res_one D hAs hz

/-- **The third-order quantity in resolvent form at one real stable mode is the closed form.**
For `ν ≠ 0`, a real `l` and modal matrices `C`, `P`, `M` on `Fin 2 ⊕ Fin 1` of a real system
(`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapS`):
`resThirdK ν (m ↦ [(jmν − l)⁻¹]) C P M = closedThirdK ν l C P M`. -/
@[tmio T, powerlib_foundation] theorem resThirdK_one_mode {ν : ℝ} (hν : ν ≠ 0) (l : ℝ)
    {C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ}
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resThirdK ν (fun m => !![rs ν l m]) C P M = closedThirdK ν l C P M := by
  set D : HData (Fin 1) := ⟨ν, !![l], C, P, M⟩
  have hR : D.res = fun m => !![rs ν l m] := res_one_mode D rfl
  rw [← hR, ← thirdK_resolvent_form D hC hP]
  exact thirdK_closed_form (D := D) rfl hν hC hP

/-- **The fourth-order quantity in resolvent form at one real stable mode is the closed form.**
For `ν ≠ 0`, a real `l` and modal matrices `C`, `P`, `M` on `Fin 2 ⊕ Fin 1` of a real system
(`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapS`):
`resFourthK ν (m ↦ [(jmν − l)⁻¹]) C P M = closedFourthK ν l C P M`. -/
@[tmio T, powerlib_foundation] theorem resFourthK_one_mode {ν : ℝ} (hν : ν ≠ 0) (l : ℝ)
    {C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ}
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resFourthK ν (fun m => !![rs ν l m]) C P M = closedFourthK ν l C P M := by
  set D : HData (Fin 1) := ⟨ν, !![l], C, P, M⟩
  have hR : D.res = fun m => !![rs ν l m] := res_one_mode D rfl
  rw [← hR, ← fourthK_resolvent_form D hC hP]
  exact fourthK_closed_form (D := D) rfl hν hC hP

end powerlib.ParametricResonance.ModalFourthOneMode
