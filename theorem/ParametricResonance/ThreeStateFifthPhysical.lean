import theorem.ParametricResonance.ThreeStateFifthOrderGeneral

/-! # The general three-state core at fifth order: critical exponent, multiplier, physical form

`ThreeStateFifthOrderGeneral.three_state_fifth_order` decides the general three-state core
`BlockAveraging.fullN s d ω [l] A B 0 ε` on its fourth-order boundary by the sign of the closed
form `closedFifthK = harmK D 4`. This file adds the size of the effect and the physical form.

* The critical exponent (`three_state_fifth_kappa`): on the fourth-order boundary
  (`|a₁| = |b₁|`, `blockMixed = closedThirdK = closedFourthK = 0`) the Taylor coefficients
  `κⱼ = BlockAllOrders.frameKappa F T E j` of the critical exponent vanish for `j < 4` and
  `κ₄ = T closedFifthK/(2(shiftRe B − s))` (`AllOrdersIdentification.frameKappa_harmonic` at
  `k = 4`, `ThreeStateFifthOrderGeneral.core_fifthK`, `Re a₁ = shiftRe B − s`).
* The critical multiplier (`three_state_fifth_multiplier`): for all small `ε > 0` the monodromy
  has a real eigenvalue `μ_c = −1 − (T closedFifthK/(2(shiftRe B − s))) ε⁵ + O(ε⁶)`.
* Physical coordinates (`physical_three_state_fifth_order`): for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`
  with `Q A₀c P = diag(complexSymm(0, ω/2), [l])`, `A = Q A₁ P`, `B = Q A₀' P`, on the
  fourth-order boundary, `closedFifthK (ω/2) l (modalC 0 0 B) (modalP A) (modalP Ā)` decides
  (positive: every multiplier inside the unit circle; negative: Floquet unstable), and the
  critical multiplier is `−1 − (T closedFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`
  (`AllOrdersIdentification.physical_all_orders_harmonic` at `k = 4`).

Scope.
* Generic mathematics: the general three-state core (one real stable mode `l < 0`), `ω > 0`,
  `T = 2π/ω`, all sufficiently small `ε > 0`; physical systems with real modal coordinates
  `P Q = Q P = 1` on any finite state space `X`.
* Larger stable blocks at fifth order in resolvent form: `ModalFifthOrder`
  (`resolvent_fifth_order`, `resolvent_fifth_kappa`, `resolvent_fifth_multiplier`,
  `physical_resolvent_fifth_order`).
* Not covered: sixth and higher orders in closed form (decided by
  `AllOrdersIdentification.core_all_orders_harmonic`).
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/ThreeStateFifthOrderGeneral.lean` (wave 14:
a physical-coordinate fifth-order verdict and the critical multiplier of the general core);
`AllOrdersIdentification.frameKappa_harmonic`,
`AllOrdersIdentification.core_critical_multiplier_harmonic`,
`AllOrdersIdentification.physical_all_orders_harmonic`, `ThirdOrderIdentification.first_order_data`,
`ThreeStateFifthOrderGeneral.core_fifthK`, `ThreeStateThirdOrderGeneral.coreData_boundary`.

Results.
* `three_state_fifth_kappa` — the critical exponent through fourth order.
* `three_state_fifth_multiplier` — the critical multiplier to `O(ε⁶)`.
* `physical_three_state_fifth_order` — the verdict and the multiplier in physical coordinates.

Corrections.
None: an extension (the size of the fifth-order effect and the physical form of
`ThreeStateFifthOrderGeneral.three_state_fifth_order`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateFifthPhysical

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm
open AllOrdersIdentification (harmK harmK_low)
open ThreeStateThirdOrderGeneral (closedThirdK modalC modalP core_thirdK blockMixed_eq_secondM
  coreData_boundary)
open ThreeStateFourthOrder (closedFourthK core_fourthK)
open ThreeStateFifthOrderGeneral (closedFifthK core_fifthK)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)
open Transform (complexSymm)

/-- The fourth-order boundary of the general three-state core in harmonic form: `Re a₁ < 0` and
`harmK D i = 0` for `i < 4`. -/
@[tmio T, powerlib_foundation] private theorem fourth_boundary {s d ω l : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0)
    (hk4 : closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0) :
    (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ∀ i < 4, harmK (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
  obtain ⟨ha, hb'⟩ := coreData_boundary (ω := ω) (l := l) A B hs hb
  obtain ⟨h0, h1, h2, h3⟩ :=
    harmK_low (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))
  refine ⟨ha, fun i hi => ?_⟩
  interval_cases i
  · rw [h0, hb', sub_self]
  · rw [h1]; have := blockMixed_eq_secondM hω s d l A B; linarith
  · rw [h2, core_thirdK hω]; exact hk
  · rw [h3, core_fourthK hω]; exact hk4

/-- **The critical exponent of the general three-state core on its fourth-order boundary.**
Under the hypotheses of `ThreeStateFifthOrderGeneral.three_state_fifth_order`, the Taylor
coefficients `κⱼ` of the critical exponent of the frame family
`BlockAveraging.Fzc s d ω T [l] A B` (`T = 2π/ω`) vanish for `j < 4` and
`κ₄ = T closedFifthK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)/(2(shiftRe B − s))`. -/
@[tmio T, powerlib_foundation] theorem three_state_fifth_kappa {s d ω l : ℝ} (hω : 0 < ω)
    (hl : l < 0) (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0)
    (hk4 : closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0) :
    (∀ j < 4, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) !![l] A B)
      (2 * Real.pi / ω) (BlockAveraging.expS !![l] (2 * Real.pi / ω)) j = 0) ∧
    BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) !![l] A B)
        (2 * Real.pi / ω) (BlockAveraging.expS !![l] (2 * Real.pi / ω)) 4 =
      2 * Real.pi / ω * closedFifthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) /
        (2 * (shiftRe B - s)) := by
  have hρ := BlockAveraging.spectralRadius_expS_fin_one_lt_one hl
    (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨ha, hK⟩ := fourth_boundary hω A B hs hb hm hk hk4
  have h := AllOrdersIdentification.frameKappa_harmonic hω !![l] A B hρ ha.ne (k := 4)
    (by norm_num) hK
  rw [core_fifthK hω, (ThirdOrderIdentification.first_order_data (s := s) (d := d) hω !![l] A B
    hρ).1, neg_sub] at h
  exact h

/-- **The critical Floquet multiplier of the general three-state core on its fourth-order
boundary.** Under the hypotheses of `ThreeStateFifthOrderGeneral.three_state_fifth_order` there
is `K ≥ 0` such that for all small `ε > 0` the monodromy of `BlockAveraging.fullN s d ω [l] A B 0 ε`
has a real eigenvalue
`μ_c = −1 − (T closedFifthK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)/(2(shiftRe B − s))) ε⁵`
up to `K ε⁶` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem three_state_fifth_multiplier {s d ω l : ℝ} (hω : 0 < ω)
    (hl : l < 0) (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0)
    (hk4 : closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) -
        Periodic.monodromy (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω) 0).det =
          0 ∧
      |μ - (-1 - 2 * Real.pi / ω *
          closedFifthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) /
          (2 * (shiftRe B - s)) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have hρ := BlockAveraging.spectralRadius_expS_fin_one_lt_one hl
    (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨ha, hK⟩ := fourth_boundary hω A B hs hb hm hk hk4
  have h := AllOrdersIdentification.core_critical_multiplier_harmonic hω !![l] A B hρ ha (k := 4)
    (by norm_num) hK
  rw [core_fifthK hω, (ThirdOrderIdentification.first_order_data (s := s) (d := d) hω !![l] A B
    hρ).1, neg_sub] at h
  exact h

/-- **The fifth-order verdict and critical multiplier for a physical system with one real
stable mode, in closed form.** Let `Q A₀c P = diag(complexSymm(0, ω/2), [l])` (`P Q = Q P = 1`,
`l < 0`), `A = Q A₁ P`, `B = Q A₀' P` (the modal modulation and constant part), on the
first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0` (`g = u A₁₁ r̄`), with
`blockMixed 0 0 ω [l] A B = 0` and `closedThirdK = closedFourthK = 0` at
`(ω/2, l, modalC 0 0 B, modalP A, modalP Ā)`. Then, for all small `ε > 0`, for
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: `closedFifthK > 0` at the same data puts every Floquet
multiplier inside the unit circle, `closedFifthK < 0` gives Floquet instability, and there is a
real multiplier `μ_c = −1 − (T closedFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem physical_three_state_fifth_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω l : ℝ} (hω : 0 < ω) (hl : l < 0) {P : Matrix X (Fin 2 ⊕ Fin 1) ℝ}
    {Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 !![l]) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ}
    {B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) = 0)
    (hk4 : closedFourthK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) = 0) :
    (0 < closedFifthK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (closedFifthK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω *
          closedFifthK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) /
          (2 * shiftRe B) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have h0 : B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = B := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> simp [slowFlowMatrix]
  have hρ := BlockAveraging.spectralRadius_expS_fin_one_lt_one hl
    (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨ha, hK⟩ := fourth_boundary (s := 0) (d := 0) hω A B (by linarith)
    (by rw [zero_sub, zero_sub, neg_sq, neg_sq]; exact hb) hm hk hk4
  have h5 := core_fifthK hω 0 0 l A B
  have h1 := (ThirdOrderIdentification.first_order_data (s := 0) (d := 0) hω !![l] A B hρ).1
  rw [h0] at ha hK h5 h1
  rw [zero_sub, neg_neg] at h1
  subst hA hB
  have h := AllOrdersIdentification.physical_all_orders_harmonic hω hPQ hQP !![l] hA0 A0' A1 hρ ha
    (k := 4) (by norm_num) hK
  rw [h5, h1] at h
  exact h

end powerlib.ParametricResonance.ThreeStateFifthPhysical
