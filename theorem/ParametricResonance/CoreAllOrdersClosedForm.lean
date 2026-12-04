import theorem.ParametricResonance.ThirdOrderIdentification
import theorem.ParametricResonance.BlockAllOrders

/-! # Block cores at every order: the first coefficients in closed form, physical coordinates

`theorem/ParametricResonance/BlockAllOrders.lean` decides a block core
`BlockAveraging.fullN s d ω A_s A₁ B 0 ε` on its first-order boundary at every order, by the first
nonvanishing Taylor coefficient `κₖ` of its critical exponent (`BlockAllOrders.core_all_orders`;
`BlockAllOrders.core_flat` if every `κₖ` vanishes). This file reads the first three coefficients in
the harmonic closed form of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` and
transfers the verdict at every order to physical coordinates.

* Closed forms on the first-order boundary (`core_kappa_low`): with `D` the harmonic data of the
  core (`BlockThirdOrderClosedForm.coreData`), `T = 2π/ω` and the first-order damping
  `s − a > 0` (`a = BlockAveraging.shiftRe B`): `κ₀ = 0`, `κ₁ = −T secondM(D)/(s − a)`, and, where
  `secondM(D) = 0`, `κ₂ = −T thirdK(D)/(2(s − a))` (through `BlockAllOrders.frameKappa_low`,
  `ThirdOrderIdentification.frame_mixed_closed_form`, `ThirdOrderIdentification.first_order_data`
  and `ThirdOrderIdentification.frameThird_eq_thirdK`). So the second-order verdict is the sign of
  `secondM`, the third-order verdict the sign of `thirdK`, and where both vanish the verdict is the
  first nonvanishing `κₖ` with `k ≥ 3`; `κ₃ = frameFourth/(T tr F̄₁₁)`
  (`BlockAllOrders.frameKappa_low`) is the next coefficient.
* Physical coordinates (`physical_all_orders`, `physical_flat`): for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`
  with real modal coordinates `P`, `Q = P⁻¹` (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`), on the
  first-order boundary `|λ₁| = |g/2|` with `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`), the first
  nonvanishing coefficient `κₖ` of the modal core `fullN 0 0 ω A_s (Q A₁ P) (Q A₀' P) 0` decides:
  `κₖ < 0` all multipliers inside the unit circle, `κₖ > 0` Floquet instability; if every `κₖ`
  vanishes, `−1` is a multiplier and none lies outside the unit circle, for all small `ε > 0`.

Scope.
* Generic: the block cores of `theorem/ParametricResonance/BlockAllOrders.lean` on `Fin 2 ⊕ Y`
  (`Y` finite), `ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`, on the first-order boundary with positive
  first-order damping; physical systems on any finite state space with real modal coordinates as
  hypotheses; statements for all sufficiently small `ε > 0`.
* The closed form of `κ₃` free of `e^{TA_s}` (the harmonic recursion one step beyond
  `BlockThirdOrderClosedForm.thirdK`) is not derived here.
* Generic mathematics; no model family.

Source: the open items of `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` (the doubly
degenerate boundary points of `Driven` and `Converse`) and
`theorem/ParametricResonance/BlockAllOrders.lean` (the coefficients in closed form);
`BlockAllOrders.core_all_orders`, `BlockAllOrders.frame_flat`, `BlockAllOrders.frameKappa_low`,
`ThirdOrderIdentification.frame_mixed_closed_form`, `ThirdOrderIdentification.frameThird_eq_thirdK`,
`BlockThirdOrderClosedForm.physical_transfer`.

Results.
* `core_kappa_low` — `κ₀ = 0`, `κ₁ = −T secondM/(s − a)`, `κ₂ = −T thirdK/(2(s − a))`.
* `modal_boundary`, `physical_all_orders`, `physical_flat` — the verdict at every order in
  physical coordinates.

Corrections.
None: an extension.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoreAllOrders

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open BlockThirdOrderClosedForm (coreData thirdK secondM)
open BlockAllOrders (frameKappa)
open TwoToOne (left right)
open Transform (complexSymm)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The first coefficients of the critical exponent of a core, in closed form.** For a core
`fullN s d ω A_s A₁ B 0 ε` with `ρ(e^{TA_s}) < 1` on its first-order boundary with positive
first-order damping `s − a > 0`, with harmonic data `D` and `T = 2π/ω`: `κ₀ = 0`,
`κ₁ = −T secondM(D)/(s − a)`, and if `secondM(D) = 0`, `κ₂ = −T thirdK(D)/(2(s − a))`. -/
@[tmio T, powerlib_foundation] theorem core_kappa_low {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - BlockAveraging.shiftRe B)
    (hb : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2) :
    frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) 0 = 0 ∧
      frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
          (BlockAveraging.expS As (2 * Real.pi / ω)) 1 =
        -(2 * Real.pi / ω *
            secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) /
          (s - BlockAveraging.shiftRe B)) ∧
      (secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0 →
        frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
            (BlockAveraging.expS As (2 * Real.pi / ω)) 2 =
          -(2 * Real.pi / ω *
              thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) /
            (2 * (s - BlockAveraging.shiftRe B)))) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hF11 := BlockAveraging.average_toBlocks₁₁ s d hω As A B
  have htr : ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
      BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁.trace =
      -2 * (s - BlockAveraging.shiftRe B) := by
    rw [hF11, trace_slowFlowMatrix]
  have htr0 : ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
      BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁.trace ≠ 0 := by
    rw [htr]; nlinarith
  obtain ⟨k1, k2, -⟩ := BlockAllOrders.frameKappa_low
    (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) hT.ne'
    (BlockAveraging.expS As (2 * Real.pi / ω)) htr0
  obtain ⟨-, hδ⟩ := ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ
  have hδ0 : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2 = 0 := by
    rw [hδ, hb]; ring
  have hmix := ThirdOrderIdentification.frame_mixed_closed_form (s := s) (d := d) hω As A B hρ
  rw [hδ0, mul_zero, add_zero] at hmix
  have hne : s - BlockAveraging.shiftRe B ≠ 0 := hs.ne'
  refine ⟨?_, ?_, fun hm => ?_⟩
  · simp [frameKappa, CriticalBranch.kappaCoeff]
  · rw [k1, hmix, htr]
    field_simp
  · have hab : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
        ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ := by
      have h2 : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 =
          ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2 := by
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
    rw [hm, mul_zero] at hmix
    rw [k2 hmix, ThirdOrderIdentification.frameThird_eq_thirdK hω As A B hρ hab hm, htr]
    field_simp

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq Y] [DecidableEq X] in
/-- **The physical first-order boundary is that of the modal core.** With `λ₁ = u A₀' r` and
`g = u A₁ r̄` (`u = physLeft Q`, `r = physRight P`): `Re λ₁ < 0` and `|λ₁| = |g/2|` give positive
first-order damping `0 − shiftRe(Q A₀' P) > 0` and the first-order boundary of the modal core
`fullN 0 0 ω A_s (Q A₁ P) (Q A₀' P) 0`. -/
@[tmio T, powerlib_foundation] theorem modal_boundary {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hs : (BlockAveraging.physLeft Q ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)).re < 0)
    (hb : ‖BlockAveraging.physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)‖ =
      ‖BlockAveraging.physLeft Q ⬝ᵥ (A1 *ᵥ star (BlockAveraging.physRight P)) / 2‖) :
    0 < 0 - BlockAveraging.shiftRe (Q * A0' * P) ∧
      (0 - BlockAveraging.shiftRe (Q * A0' * P)) ^ 2 +
          (0 - BlockAveraging.shiftIm (Q * A0' * P)) ^ 2 =
        ‖Element.pump (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ left
          right / 2‖ ^ 2 := by
  rw [BlockAveraging.shift_conj P Q A0'] at hs hb
  rw [← BlockAveraging.pump_conj P Q A1] at hb
  refine ⟨by simp at hs; linarith, ?_⟩
  rw [← hb, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

/-- **The verdict at every order in physical coordinates.** With real modal coordinates `P`,
`Q = P⁻¹` of the critical matrix (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`), on
the
first-order boundary `|λ₁| = |g/2|` with `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`,
`u = physLeft Q`, `r = physRight P`), let `κₖ` be the first nonvanishing coefficient of the
critical exponent of the modal core `fullN 0 0 ω A_s (Q A₁ P) (Q A₀' P) 0`: `κₖ < 0` puts every
Floquet multiplier of `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside the unit circle and `κₖ > 0` gives
Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_all_orders {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hs : (BlockAveraging.physLeft Q ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)).re < 0)
    (hb : ‖BlockAveraging.physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)‖ =
      ‖BlockAveraging.physLeft Q ⬝ᵥ (A1 *ᵥ star (BlockAveraging.physRight P)) / 2‖)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {k : ℕ} (hk : ∀ j < k, frameKappa (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) :
    (frameKappa (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < frameKappa (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  obtain ⟨hs', hb'⟩ := modal_boundary A0' A1 hs hb
  obtain ⟨c1, c2⟩ := BlockAllOrders.core_all_orders hω As _ _ hs' hb' hρ hk
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  exact ⟨fun h => t1 (c1 h), fun h => t2 (c2 h)⟩

/-- **The flat case in physical coordinates.** In the setting of `physical_all_orders`, if every
coefficient `κₖ` of the modal core vanishes, then for all small `ε > 0` the physical system has
the Floquet multiplier `−1` and no multiplier outside the unit circle. -/
@[tmio T, powerlib_foundation] theorem physical_flat {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hs : (BlockAveraging.physLeft Q ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)).re < 0)
    (hb : ‖BlockAveraging.physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)‖ =
      ‖BlockAveraging.physLeft Q ⬝ᵥ (A1 *ᵥ star (BlockAveraging.physRight P)) / 2‖)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hflat : ∀ k, frameKappa (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1 := by
  obtain ⟨hs', hb'⟩ := modal_boundary A0' A1 hs hb
  set Aq := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)
  set B := Q * A0' * P
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As Aq B
  have hF11 := BlockAveraging.average_toBlocks₁₁ 0 0 hω As Aq B
  have hdet : (slowFlowMatrix (0 - BlockAveraging.shiftRe B) (0 - BlockAveraging.shiftIm B)
      (Element.pump Aq.toBlocks₁₁ left right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, ← hb']; ring
  have htr : (slowFlowMatrix (0 - BlockAveraging.shiftRe B) (0 - BlockAveraging.shiftIm B)
      (Element.pump Aq.toBlocks₁₁ left right / 2)).trace < 0 := by
    rw [trace_slowFlowMatrix]; linarith
  rw [← hF11] at hdet htr
  have h := BlockAllOrders.frame_flat hT hM hρ
    (fun ε _ _ => BlockThirdOrder.monodromy_fullB_frame 0 0 hω As Aq B ε) hdet htr hflat
  filter_upwards [h] with ε hε
  obtain ⟨-, hm1, hle⟩ := hε
  have hfun : BlockAveraging.physJ A0c A0' A1 0 ω ε =
      fun t => P * BlockAveraging.fullN 0 0 ω As Aq B 0 ε t * Q :=
    funext fun t => (by
      rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 0 ε t]
      simp only [show (fun ε t => Q * (0 : ℝ → ℝ → Matrix X X ℝ) ε t * P) = 0 from by
        funext ε t; simp]
      rfl)
  have hmono : Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0 =
      P * Periodic.monodromy (BlockAveraging.fullN 0 0 ω As Aq B 0 ε) (2 * Real.pi / ω) 0 * Q := by
    rw [hfun, Periodic.monodromy, zero_add, BlockAveraging.transition_conj
      (BlockAveraging.continuous_fullN _ _ _ _ _ _ 0 _ continuous_const) hPQ hQP hT.le,
          Periodic.monodromy, zero_add]
  rw [hmono]
  refine ⟨(Set.ext_iff.1 (BlockAveraging.spectrum_conj hPQ hQP _) _).2 hm1, fun μ hμ => ?_⟩
  obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
  obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hPQ hQP hv hMv
  exact hle μ (LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨_, hw, hw'⟩)

end Physical

end powerlib.ParametricResonance.CoreAllOrders
