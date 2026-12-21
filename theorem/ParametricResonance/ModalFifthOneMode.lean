import theorem.ParametricResonance.ModalFifthOrder
import theorem.ParametricResonance.ThreeStateFifthOrderGeneral

/-! # Block cores at fifth order: the resolvent form at one stable mode is the closed form

`ModalFifthOrder.resFifthK` is the fifth-order quantity `harmK 4` of a block core in resolvent
form, for every stable block; `ThreeStateFifthOrderGeneral.closedFifthK` is the same quantity in
closed form for one real stable mode `l` (a polynomial in the modal entries, the critical unit
`(jν)⁻¹` and the scalar resolvents `ThreeStateThirdOrderGeneral.rs ν l m = (jmν − l)⁻¹`). The two
were generated independently (path-word engine against scalar computer algebra). This file
checks them against each other in Lean.

* `resFifthK_one_mode`: for `ν ≠ 0`, every real `l` and all modal matrices `C`, `P`, `M` on
  `Fin 2 ⊕ Fin 1` from a real system (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`,
  `σ = swapS`), `resFifthK ν (m ↦ [rs ν l m]) C P M = closedFifthK ν l C P M`: the resolvent form
  with the `1 × 1` resolvents `[(jmν − l)⁻¹]` is the closed form, as an identity of rational
  functions of the entries, `ν` and `l`. Both sides are `harmK 4` of the harmonic data
  `(ν, [l], C, P, M)` (`ModalFifthOrder.fifthK_resolvent_form`,
  `ThreeStateFifthOrderGeneral.fifthK_closed_form`); the `1 × 1` resolvent is
  `ThreeStateThirdOrder.res_one`, and at `m = 0`, `l = 0` both resolvents are `0`.

Scope.
* Generic mathematics: one real stable mode, `ν ≠ 0`, real harmonic data.
* Third and fourth order: `ModalFourthOneMode.resThirdK_one_mode`,
  `ModalFourthOneMode.resFourthK_one_mode`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (a cross-check of the two fifth-order evaluations,
left open by the report of `theorem/ParametricResonance/ModalFifthOrder.lean`);
`ModalFifthOrder.fifthK_resolvent_form`, `ThreeStateFifthOrderGeneral.fifthK_closed_form`,
`ThreeStateThirdOrder.res_one` (`theorem/ParametricResonance/ModalFifthOrder.lean`,
`theorem/ParametricResonance/ThreeStateFifthOrderGeneral.lean`,
`theorem/ParametricResonance/ThreeStateThirdOrder.lean`).

Results.
* `resFifthK_one_mode` — the resolvent form at one stable mode is the closed form.

Corrections.
None: a cross-check of `ModalFifthOrder` against `ThreeStateFifthOrderGeneral`.

Family and connection conclusions.
None: an identity of rational functions.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthOneMode

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder (swapS)
open ModalFifthOrder (resFifthK fifthK_resolvent_form)
open ThreeStateThirdOrderGeneral (rs)
open ThreeStateFifthOrderGeneral (closedFifthK fifthK_closed_form)

/-- **The fifth-order quantity in resolvent form at one real stable mode is the closed form.**
For `ν ≠ 0`, a real `l` and modal matrices `C`, `P`, `M` on `Fin 2 ⊕ Fin 1` of a real system
(`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapS`):
`resFifthK ν (m ↦ [(jmν − l)⁻¹]) C P M = closedFifthK ν l C P M`. -/
@[tmio T, powerlib_foundation] theorem resFifthK_one_mode {ν : ℝ} (hν : ν ≠ 0) (l : ℝ)
    {C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ}
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    resFifthK ν (fun m => !![rs ν l m]) C P M = closedFifthK ν l C P M := by
  set D : HData (Fin 1) := ⟨ν, !![l], C, P, M⟩
  have hR : D.res = fun m => !![rs ν l m] := by
    funext m
    by_cases hz : I * (m : ℂ) * (ν : ℂ) - l = 0
    · have hS : (I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
          D.As.map (algebraMap ℝ ℂ) = 0 := by
        ext i j; fin_cases i; fin_cases j
        simpa [D] using hz
      rw [HData.res, hS, Matrix.inv_zero, rs, hz, _root_.inv_zero]
      ext i j; fin_cases i; fin_cases j; rfl
    · exact ThreeStateThirdOrder.res_one D rfl hz
  rw [← hR, ← fifthK_resolvent_form D hC hP]
  exact fifthK_closed_form (D := D) rfl hν hC hP

end powerlib.ParametricResonance.ModalFifthOneMode
