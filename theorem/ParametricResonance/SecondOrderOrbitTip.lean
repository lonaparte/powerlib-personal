import theorem.ParametricResonance.SecondOrderOrbit
import theorem.ParametricResonance.SecondOrderTip

/-! # The tongue tip at second order for the physical system and the forced orbit

`SecondOrderTip` proves the cluster and tongue-tip statements (`Data.tip_stable2`,
`Data.tip_unstable2`, `Data.tip_threshold`, `Data.tip_threshold_unif`,
`Data.tip_threshold_compact`) for a modal system `SecondOrderAveraging.Data`. This module carries
them to the physical variational matrix `BlockAveraging.physJ` through the modal change `L · R`
(`physJ_modal`), as `physJ_simple` does for a simple mode, and then to the variational matrix of
the forced orbit of a smooth field driven by a phasor (`orbit_physJ_second`), whose second-order
coefficient `N₂` is given in closed form by `SecondOrderOrbit` (`n2Coef`). The last gives the
corrected tip threshold `x + χx² = 1` of the five-types document end to end for a forced orbit,
with `c = σ₂ + Re κ₂` computed from the orbit data.

Model boundary.
* Physical system: `physJ A₀c A₀' A₁ R_ε` on a finite state space `X`; complex modal
  coordinates `L`, `R` (`L R = I`, `R L = I`, `L A₀c R = diag λ`) on `Fin 2 ⊕ Z`, the cluster
  `inl` with both multipliers `e^{Tλ} = c`, `|c| = 1`, `T = 2π/ω`, `ω > 0`; the first-order data
  `modalPump L R λ A₀' A₁` (`Mhat` does not depend on the second-order harmonics, written with
  `n = 0` in the uniform statements); a first-order tip `det S₁ = 0` (`S₁ = M̂₁₁`). The `ε²`
  remainder `R_ε = N + εR₃` at the given `ε`: `R_ε` continuous, `N = Σ_b e^{jf_bωt} n_b`,
  `‖R₃‖ ≤ C_R` (one `C_R` for all remainders and all `σ₂`).
* Forced orbit: a field `C⁴` at an equilibrium `q₀`, `I − e^{TA₀}` invertible, the phasor drive
  `d = Re{ŵ e^{jωt}}`, its first-order response `(jωI − A₀) z = ∂_wF ŵ`, `A₁ = smA1V F q₀ ŵ z`
  and the second-order harmonics `n2Coef` of `N₂` (`orbit_physJ_second`); every family of forced
  orbits `y_ε` of radius `cε`.
* At a fixed coefficient: `Re κ₂ < 0` (`κ₂ = tipCoeff S₁ S₂`, `S₂ = N̂₁₁`) gives Floquet
  stability, `Re κ₂ > 0` a multiplier `|μ| > 1`, and with `Re κ₂ = c − σ₂` the sign of
  `x + χx² − 1` decides at every `σ₂ ≠ c` (`σ = εG/2 + ε²σ₂`, `ε₁ = 2σ/G`, `χ = ε₁²c/σ`,
  `x = ε/ε₁`), for the physical system and for the forced orbit.
* Uniform over a compact parameter set `S` (threshold `c₂ + O(ε)`: the sign of `x + χx² − 1`
  decides for `0 < ε < ε₀` and `|c₂(p) − σ₂(p)| ≥ C_bε`; one `ε₀` for all `p ∈ S` when `c₂` is
  continuous and `c₂ ≠ σ₂` on `S`).
  - Physical system (`physJ_tip_threshold_unif`, `physJ_tip_threshold_compact`): `L`, `R`, `λ`
    (one resonance pattern on `S`), `A₀'`, `A₁` and the harmonics `n` continuous in `p`, one
    `C_R` for all remainders.
  - Family of fields `F_p` (`orbit_physJ_second_compact`, `orbit_tip_threshold_unif`,
    `orbit_tip_threshold_compact`): `F_p` `C⁴` on a ball `B(q₀(p), r)` of fixed radius with
    `‖DᵏF_p‖ ≤ B` there for `k = 2, 3, 4` (`Dᵏ` the iterated `fderiv`), `p ↦ DᵏF_p(q₀(p))`
    continuous on `S` for `k = 1, 2, 3`, `A₀'` continuous on `S`, and for every `p ∈ S` the
    equilibrium `F_p(q₀(p)) = 0`, `I − e^{TA₀(p)}` invertible and the first-order response
    `(jωI − A₀(p)) z(p) = ∂_wF_p ŵ`; `A₀(p) = matX F_p q₀(p)`, `A₁(p)`, `n2Coef`, `z(p)`,
    `(I − e^{TA₀(p)})⁻¹` are then continuous on `S`. The orbit constants are uniform through the
    family forms `ForcedOrbit.forced_orbit_family`, `ForcedOrbit.smooth_estimates_family`,
    `ForcedOrbit.orbit_second_family`, `ForcedOrbit.orbit_jacobian_second_family` and
    `orbit_physJ_second_family` (one radius `r/2` and one Lipschitz constant from the mean value
    inequality, one Green bound from `sup_S ‖(I − e^{TA₀})⁻¹‖` and `sup ‖e^{sA₀}‖` on
    `S × [0, T]`). `ForcedOrbit.orbit_x2` and `ForcedOrbit.smooth_link_vec` carry no constants,
    so their pointwise statements apply at each `p`.
  - `p = σ₂ ∈ [a, b]` with a fixed field and the cluster damping `−ε²σ₂P` (an extra harmonic `0`
    of `N`) is the case of a constant family; it is not stated separately.
* Not claimed: the band `|c − σ₂| < C_bε`, a double root of the slow flow, and the numerical
  values of the source (`χ = 0.272` for dVOC D, `4.02°` against Floquet `4.06°`).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3
(`χ = ε₁² Re s₂/σ`), §2 conclusion 4 (`ε = ε₁(√(1 + 4χ) − 1)/(2χ)`), §5 step 2.

Results.
* `modal_norm_le` (`‖L M R‖ ≤ ‖L‖ C ‖R‖`).
* The physical system: `physJ_tip_stable2`, `physJ_tip_unstable2`, `physJ_tip_threshold`,
  `physJ_tip_threshold_unif`, `physJ_tip_threshold_compact`.
* The forced orbit of a smooth field: `orbit_tip_stable2`, `orbit_tip_unstable2`,
  `orbit_tip_threshold`.
* Uniformly over a compact family of fields: `orbit_physJ_second_compact`,
  `orbit_tip_threshold_unif`, `orbit_tip_threshold_compact`.

Corrections.
* Five-types §1.3, conclusion 4 and §5 step 2: for the variational matrix of a forced orbit the
  coefficient of `χ` is `c = σ₂ + Re κ₂` with `κ₂ = tipCoeff S₁ N̂₁₁` and `N̂` the second-order
  coefficient of `modalPump` with the orbit's harmonics `n2Coef` (`orbit_tip_threshold`), not
  `Re s₂` of the `A₁` part (`SecondOrderTip`, `SecondOrderOrbit` Corrections).

Family and connection conclusions.
* None: generic statements about modulated linear systems and smooth periodically forced fields;
  no model family.
-/

noncomputable section

namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (physJ expS)
open ForcedOrbit (matX jacX smDx smMwV smJV harm fderivWC smA1V n2Coef)

section PhysicalTip

variable {X β Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- `‖L M R‖ ≤ ‖L‖ C ‖R‖` for `‖M‖ ≤ C` (operator norms). -/
@[tmio T, powerlib_foundation] theorem modal_norm_le {ι : Type*} [Fintype ι] (L : Matrix ι X ℂ)
    (R : Matrix X ι ℂ) {M : Matrix X X ℂ} {C : ℝ} (hM : ‖M‖ ≤ C) :
    ‖L * M * R‖ ≤ ‖L‖ * C * ‖R‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _)))
    (norm_nonneg _))

/-- **Floquet stability at a tongue tip, physical system.** `Data.tip_stable2` for
`physJ A₀c A₀' A₁ R_ε` through the modal change `L · R` (`physJ_modal`): with the cluster and
stable rest of `L A₀c R = diag λ`, a first-order tip `det S₁ = 0`, `Re tr S₁ < 0` and
`Re κ₂ < 0` (`modalPump`), for all small `ε > 0` and every remainder `R_ε = N + εR₃`
(`‖R₃‖ ≤ C_R`) every Floquet multiplier of `physJ` has `|μ| < 1`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_stable2 (L : Matrix (Fin 2 ⊕ Z) X ℂ)
    (R : Matrix X (Fin 2 ⊕ Z) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ}
    {lam : Fin 2 ⊕ Z → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (K₂ : Finset β) (f₂ : β → ℤ)
    (n : β → Matrix X X ℂ) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z))‖ < 1)
    (hdet : (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁.trace.re < 0)
    (hκ : (tipCoeff (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁
      (modalPump L R lam A0' A1 ω K₂ f₂ n).Nhat.toBlocks₁₁).re < 0) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ),
      Continuous (Rm ε) →
      (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ t) →
      (∀ t, ‖R₃ t‖ ≤ CR) → ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  filter_upwards [(modalPump L R lam A0' A1 ω K₂ f₂ n).tip_stable2 hω hc1 hc hrest hdet htr hκ
    (‖L‖ * CR * ‖R‖)] with ε h Rm R₃ hRc hRm hR₃ μ v hv hμv
  obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ n hRc hRm
    (2 * Real.pi / ω)
  obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
  exact h _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY μ w hw hYw

/-- **Floquet instability at a tongue tip, physical system.** `Data.tip_unstable2` for `physJ`
(`physJ_modal`): with the cluster of `L A₀c R = diag λ` non-resonant with the rest, a first-order
tip `det S₁ = 0`, `tr S₁ ≠ 0` and `Re κ₂ > 0`, for all small `ε > 0` and every remainder
`R_ε = N + εR₃` (`‖R₃‖ ≤ C_R`) the monodromy of `physJ` has a multiplier `|μ| > 1`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_unstable2 (L : Matrix (Fin 2 ⊕ Z) X ℂ)
    (R : Matrix X (Fin 2 ⊕ Z) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ}
    {lam : Fin 2 ⊕ Z → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (K₂ : Finset β) (f₂ : β → ℤ)
    (n : β → Matrix X X ℂ) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z)) ≠ c)
    (hdet : (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁.trace ≠ 0)
    (hκ : 0 < (tipCoeff (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁
      (modalPump L R lam A0' A1 ω K₂ f₂ n).Nhat.toBlocks₁₁).re) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ),
      Continuous (Rm ε) →
      (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ t) →
      (∀ t, ‖R₃ t‖ ≤ CR) → ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖ := by
  filter_upwards [(modalPump L R lam A0' A1 ω K₂ f₂ n).tip_unstable2 hω hc1 hc hnr hdet htr hκ
    (‖L‖ * CR * ‖R‖)] with ε h Rm R₃ hRc hRm hR₃
  obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ n hRc hRm
    (2 * Real.pi / ω)
  obtain ⟨μ, w, hw, hYw, hμ⟩ := h _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY
  obtain ⟨v, hv, hμv⟩ := (hiff μ).2 ⟨w, hw, hYw⟩
  exact ⟨μ, v, hv, hμv, hμ⟩

/-- **The corrected threshold, physical system** (five-types conclusion 4). `Data.tip_threshold`
for `physJ` (`physJ_modal`): at a first-order tip with stable rest and `Re κ₂ = c − σ₂`, for all
small `ε > 0`, `σ = εG/2 + ε²σ₂`, `ε₁ = 2σ/G`, `χ = ε₁²c/σ`, `x = ε/ε₁` and every remainder
`R_ε = N + εR₃` (`‖R₃‖ ≤ C_R`): `x + χx² < 1` gives `|μ| < 1` for every Floquet multiplier of
`physJ`, `x + χx² > 1` a multiplier `|μ| > 1`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_threshold (L : Matrix (Fin 2 ⊕ Z) X ℂ)
    (R : Matrix X (Fin 2 ⊕ Z) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ}
    {lam : Fin 2 ⊕ Z → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (K₂ : Finset β) (f₂ : β → ℤ)
    (n : β → Matrix X X ℂ) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z))‖ < 1)
    (hdet : (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁.trace.re < 0) {G c₂ σ₂ : ℝ}
    (hG : 0 < G) (hκ : (tipCoeff (modalPump L R lam A0' A1 ω K₂ f₂ n).Mhat.toBlocks₁₁
      (modalPump L R lam A0' A1 ω K₂ f₂ n).Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  filter_upwards [(modalPump L R lam A0' A1 ω K₂ f₂ n).tip_threshold hω hc1 hc hrest hdet htr hG
    hκ (‖L‖ * CR * ‖R‖)] with ε h σ hσ
  obtain ⟨hS, hU⟩ := h σ hσ
  refine ⟨fun hx Rm R₃ hRc hRm hR₃ μ v hv hμv => ?_, fun hx Rm R₃ hRc hRm hR₃ => ?_⟩
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ n hRc hRm
      (2 * Real.pi / ω)
    obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
    exact hS hx _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY μ w hw hYw
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ n hRc hRm
      (2 * Real.pi / ω)
    obtain ⟨μ, w, hw, hYw, hμ⟩ := hU hx _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY
    obtain ⟨v, hv, hμv⟩ := (hiff μ).2 ⟨w, hw, hYw⟩
    exact ⟨μ, v, hv, hμv, hμ⟩

/-- **The corrected threshold, physical system, uniformly over a compact family.**
`Data.tip_threshold_unif` for `physJ` (`physJ_modal`): let the modal coordinates `L(p)`, `R(p)`,
the eigenvalues `λ(p)` (fixed resonance pattern), the first-order data `A₀'(p)`, `A₁(p)` and the
second-order harmonics `n(p)` depend continuously on `p`, `S` compact, and for every `p ∈ S` let
the cluster of `L A₀c R = diag λ` be resonant with stable rest at a first-order tip with
`Re κ₂(p) = c(p) − σ₂(p)` (`σ₂` continuous on `S`). There are `C_b`, `ε₀ > 0` such that for
`0 < ε < ε₀`, `p ∈ S` with `|c(p) − σ₂(p)| ≥ C_bε` and every remainder `N(p) + εR₃`
(`‖R₃‖ ≤ C_R`) the sign of `x + χx² − 1` decides Floquet stability of `physJ`. For
`p = σ₂ ∈ [a, b]` with the rest fixed the threshold in `σ₂` is `c + O(ε)`, uniformly on
`[a, b]`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_threshold_unif {P : Type*} [TopologicalSpace P]
    {L : P → Matrix (Fin 2 ⊕ Z) X ℂ} {R : P → Matrix X (Fin 2 ⊕ Z) ℂ} (hLc : Continuous L)
    (hRc : Continuous R) {A0c : P → Matrix X X ℝ} {lam : P → Fin 2 ⊕ Z → ℂ}
    (hlam : Continuous lam) {ω : ℝ} (hω : 0 < ω)
    (hres : ∀ (k : ℤ) i j p q, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {A0' : P → Matrix X X ℝ} (hA0' : Continuous A0') {A1 : P → Matrix X X ℂ}
    (hA1 : Continuous A1) (K₂ : Finset β) (f₂ : β → ℤ) {n : P → β → Matrix X X ℂ}
    (hn : ∀ b ∈ K₂, Continuous fun p => n p b) {S : Set P} (hS : IsCompact S)
    (hLR : ∀ p ∈ S, L p * R p = 1) (hRL : ∀ p ∈ S, R p * L p = 1)
    (hΛ : ∀ p ∈ S, L p * (A0c p).map (algebraMap ℝ ℂ) * R p = diagonal (lam p)) {c : P → ℂ}
    (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S,
      (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S,
      (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Mhat.toBlocks₁₁.trace.re < 0)
    {G : ℝ} (hG : 0 < G) {σ₂ c₂ : P → ℝ} (hσ₂ : ContinuousOn σ₂ S)
    (hκ : ∀ p ∈ S,
      (tipCoeff (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Mhat.toBlocks₁₁
        (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Nhat.toBlocks₁₁).re =
        c₂ p - σ₂ p) (CR : ℝ) :
    ∃ Cb ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ p ∈ S, Cb * ε ≤ |c₂ p - σ₂ p| →
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ p →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n p) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (physJ (A0c p) (A0' p) (A1 p) Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n p) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
          (Periodic.monodromy (physJ (A0c p) (A0' p) (A1 p) Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  have hm : ∀ a ∈ (Finset.univ : Finset (Fin 3)), Continuous fun p =>
      (![L p * (A0' p).map (algebraMap ℝ ℂ) * R p, (1 / 2 : ℂ) • (L p * A1 p * R p),
        (1 / 2 : ℂ) • (L p * (A1 p).map (starRingEnd ℂ) * R p)] : Fin 3 → Matrix _ _ ℂ) a := by
    intro a _
    fin_cases a
    · exact (hLc.matrix_mul (hA0'.matrix_map (continuous_algebraMap ℝ ℂ))).matrix_mul hRc
    · exact (((hLc.matrix_mul hA1).matrix_mul hRc).const_smul (1 / 2 : ℂ) :)
    · exact (((hLc.matrix_mul (hA1.matrix_map Complex.continuous_conj)).matrix_mul
        hRc).const_smul (1 / 2 : ℂ) :)
  have hn' : ∀ b ∈ K₂, Continuous fun p => L p * n p b * R p := fun b hb =>
    (hLc.matrix_mul (hn b hb)).matrix_mul hRc
  obtain ⟨BL, hBL⟩ := hS.exists_bound_of_continuousOn (hLc.norm.mul hRc.norm).continuousOn
  obtain ⟨Cb, ε₀, hε₀, h⟩ := Data.tip_threshold_unif hω hlam hm hn' hres hS hc1 hc hrest hdet htr
    hG hσ₂ hκ (|BL| * |CR|)
  refine ⟨Cb, ε₀, hε₀, fun ε hε hεε p hp hband σ hσ => ?_⟩
  obtain ⟨hS', hU⟩ := h ε hε hεε p hp hband σ hσ
  have hb3 : ∀ {R₃ : ℝ → Matrix X X ℂ}, (∀ t, ‖R₃ t‖ ≤ CR) → ∀ t,
      ‖L p * R₃ t * R p‖ ≤ |BL| * |CR| := fun {R₃} hR₃ t => by
    have h1 := modal_norm_le (L p) (R p) (hR₃ t)
    have h2 : ‖L p‖ * ‖R p‖ ≤ |BL| := (Real.le_norm_self _).trans ((hBL p hp).trans (le_abs_self _))
    have h3 : CR ≤ |CR| := le_abs_self _
    have h4 : 0 ≤ CR := (norm_nonneg _).trans (hR₃ 0)
    calc ‖L p * R₃ t * R p‖ ≤ ‖L p‖ * CR * ‖R p‖ := h1
      _ = (‖L p‖ * ‖R p‖) * CR := by ring
      _ ≤ |BL| * |CR| := mul_le_mul h2 h3 h4 (abs_nonneg _)
  refine ⟨fun hx Rm R₃ hRc' hRm hR₃ μ v hv hμv => ?_, fun hx Rm R₃ hRc' hRm hR₃ => ?_⟩
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal (L p) (R p) (hLR p hp) (hRL p hp) (hΛ p hp)
      (A0' p) (A1 p) ω K₂ f₂ (n p) hRc' hRm (2 * Real.pi / ω)
    obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
    exact hS' hx _ (fun t _ => hb3 hR₃ t) Y hY0 hY μ w hw hYw
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal (L p) (R p) (hLR p hp) (hRL p hp) (hΛ p hp)
      (A0' p) (A1 p) ω K₂ f₂ (n p) hRc' hRm (2 * Real.pi / ω)
    obtain ⟨μ, w, hw, hYw, hμ⟩ := hU hx _ (fun t _ => hb3 hR₃ t) Y hY0 hY
    obtain ⟨v, hv, hμv⟩ := (hiff μ).2 ⟨w, hw, hYw⟩
    exact ⟨μ, v, hv, hμv, hμ⟩

/-- **The corrected threshold, physical system, on a compact family avoiding `c`.**
`Data.tip_threshold_compact` for `physJ` (`physJ_modal`): in the setting of
`physJ_tip_threshold_unif` with `c` continuous on `S` and `c(p) ≠ σ₂(p)` on `S`, one `ε₀ > 0`
serves every `p ∈ S`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_threshold_compact {P : Type*} [TopologicalSpace P]
    {L : P → Matrix (Fin 2 ⊕ Z) X ℂ} {R : P → Matrix X (Fin 2 ⊕ Z) ℂ} (hLc : Continuous L)
    (hRc : Continuous R) {A0c : P → Matrix X X ℝ} {lam : P → Fin 2 ⊕ Z → ℂ}
    (hlam : Continuous lam) {ω : ℝ} (hω : 0 < ω)
    (hres : ∀ (k : ℤ) i j p q, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {A0' : P → Matrix X X ℝ} (hA0' : Continuous A0') {A1 : P → Matrix X X ℂ}
    (hA1 : Continuous A1) (K₂ : Finset β) (f₂ : β → ℤ) {n : P → β → Matrix X X ℂ}
    (hn : ∀ b ∈ K₂, Continuous fun p => n p b) {S : Set P} (hS : IsCompact S)
    (hLR : ∀ p ∈ S, L p * R p = 1) (hRL : ∀ p ∈ S, R p * L p = 1)
    (hΛ : ∀ p ∈ S, L p * (A0c p).map (algebraMap ℝ ℂ) * R p = diagonal (lam p)) {c : P → ℂ}
    (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S,
      (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S,
      (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Mhat.toBlocks₁₁.trace.re < 0)
    {G : ℝ} (hG : 0 < G) {σ₂ c₂ : P → ℝ} (hσ₂ : ContinuousOn σ₂ S)
    (hc₂ : ContinuousOn c₂ S) (hne : ∀ p ∈ S, c₂ p ≠ σ₂ p)
    (hκ : ∀ p ∈ S,
      (tipCoeff (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Mhat.toBlocks₁₁
        (modalPump (L p) (R p) (lam p) (A0' p) (A1 p) ω K₂ f₂ (n p)).Nhat.toBlocks₁₁).re =
        c₂ p - σ₂ p) (CR : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ p ∈ S,
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ p →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n p) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (physJ (A0c p) (A0' p) (A1 p) Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n p) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
          (Periodic.monodromy (physJ (A0c p) (A0' p) (A1 p) Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  have hm : ∀ a ∈ (Finset.univ : Finset (Fin 3)), Continuous fun p =>
      (![L p * (A0' p).map (algebraMap ℝ ℂ) * R p, (1 / 2 : ℂ) • (L p * A1 p * R p),
        (1 / 2 : ℂ) • (L p * (A1 p).map (starRingEnd ℂ) * R p)] : Fin 3 → Matrix _ _ ℂ) a := by
    intro a _
    fin_cases a
    · exact (hLc.matrix_mul (hA0'.matrix_map (continuous_algebraMap ℝ ℂ))).matrix_mul hRc
    · exact (((hLc.matrix_mul hA1).matrix_mul hRc).const_smul (1 / 2 : ℂ) :)
    · exact (((hLc.matrix_mul (hA1.matrix_map Complex.continuous_conj)).matrix_mul
        hRc).const_smul (1 / 2 : ℂ) :)
  have hn' : ∀ b ∈ K₂, Continuous fun p => L p * n p b * R p := fun b hb =>
    (hLc.matrix_mul (hn b hb)).matrix_mul hRc
  obtain ⟨BL, hBL⟩ := hS.exists_bound_of_continuousOn (hLc.norm.mul hRc.norm).continuousOn
  obtain ⟨ε₀, hε₀, h⟩ := Data.tip_threshold_compact hω hlam hm hn' hres hS hc1 hc hrest hdet
    htr hG hσ₂ hc₂ hne hκ (|BL| * |CR|)
  refine ⟨ε₀, hε₀, fun ε hε hεε p hp σ hσ => ?_⟩
  obtain ⟨hS', hU⟩ := h ε hε hεε p hp σ hσ
  have hb3 : ∀ {R₃ : ℝ → Matrix X X ℂ}, (∀ t, ‖R₃ t‖ ≤ CR) → ∀ t,
      ‖L p * R₃ t * R p‖ ≤ |BL| * |CR| := fun {R₃} hR₃ t => by
    have h1 := modal_norm_le (L p) (R p) (hR₃ t)
    have h2 : ‖L p‖ * ‖R p‖ ≤ |BL| := (Real.le_norm_self _).trans ((hBL p hp).trans (le_abs_self _))
    have h3 : CR ≤ |CR| := le_abs_self _
    have h4 : 0 ≤ CR := (norm_nonneg _).trans (hR₃ 0)
    calc ‖L p * R₃ t * R p‖ ≤ ‖L p‖ * CR * ‖R p‖ := h1
      _ = (‖L p‖ * ‖R p‖) * CR := by ring
      _ ≤ |BL| * |CR| := mul_le_mul h2 h3 h4 (abs_nonneg _)
  refine ⟨fun hx Rm R₃ hRc' hRm hR₃ μ v hv hμv => ?_, fun hx Rm R₃ hRc' hRm hR₃ => ?_⟩
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal (L p) (R p) (hLR p hp) (hRL p hp) (hΛ p hp)
      (A0' p) (A1 p) ω K₂ f₂ (n p) hRc' hRm (2 * Real.pi / ω)
    obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
    exact hS' hx _ (fun t _ => hb3 hR₃ t) Y hY0 hY μ w hw hYw
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal (L p) (R p) (hLR p hp) (hRL p hp) (hΛ p hp)
      (A0' p) (A1 p) ω K₂ f₂ (n p) hRc' hRm (2 * Real.pi / ω)
    obtain ⟨μ, w, hw, hYw, hμ⟩ := hU hx _ (fun t _ => hb3 hR₃ t) Y hY0 hY
    obtain ⟨v, hv, hμv⟩ := (hiff μ).2 ⟨w, hw, hYw⟩
    exact ⟨μ, v, hv, hμv, hμ⟩

end PhysicalTip

section OrbitTip

variable {X U Z : Type*} [Fintype X] [DecidableEq X] [Fintype U] [Fintype Z] [DecidableEq Z]

/-- **Floquet stability at a tongue tip, forced orbit.** A field `C⁴` at an equilibrium `q₀` with
`I − e^{TA₀}` invertible, the phasor drive `d = Re{ŵ e^{jωt}}`, its first-order response `z`,
and the cluster of `L A₀ R = diag λ` with stable rest. If the modal data of the orbit's
variational matrix (`modalPump` with `A₁ = smA1V F q₀ ŵ z` and the harmonics `n2Coef` of `N₂`)
have a first-order tip `det S₁ = 0`, `Re tr S₁ < 0` and `Re κ₂ < 0`, then for every family of
forced orbits `y_ε` (radius `rε`) and all small `ε > 0` every Floquet multiplier of the
variational equation along `y_ε` has `|μ| < 1` (`orbit_physJ_second`, `physJ_tip_stable2`). -/
@[tmio T, powerlib_foundation] theorem orbit_tip_stable2 {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    (w : U → ℂ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 w)
    (A0' : Matrix X X ℝ) (L : Matrix (Fin 2 ⊕ Z) X ℂ) (R : Matrix X (Fin 2 ⊕ Z) ℂ)
    (hLR : L * R = 1) (hRL : R * L = 1) {lam : Fin 2 ⊕ Z → ℂ}
    (hΛ : L * (matX F q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z))‖ < 1)
    (hdet : (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁.trace.re < 0)
    (hκ : (tipCoeff (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁
      (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Nhat.toBlocks₁₁).re < 0) :
    ∃ r ε1 : ℝ, 0 < ε1 ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ r * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ r * ε) ∧
        ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t) +
          ε • (A0' *ᵥ y ε t)) t) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨r, ε1, CR, hε1, hex, hfam⟩ := orbit_physJ_second hF hF0 hω w hL hR hz A0'
  refine ⟨r, ε1, hε1, hex, fun y hy => ?_⟩
  obtain ⟨Rm, R₃, hRR⟩ := hfam y hy
  filter_upwards [physJ_tip_stable2 L R hLR hRL hΛ hω A0' (smA1V F q0 w z) Finset.univ
    twoHarmFreq (n2Coef F q0 A0' z w ω) hc1 hc hrest hdet htr hκ CR, Ioc_mem_nhdsGT hε1]
    with ε h ⟨h0, h1⟩
  obtain ⟨hJ, hRc, hRm, hR₃⟩ := hRR ε h0 h1
  rw [← hJ]
  exact h Rm (R₃ ε) hRc hRm hR₃

/-- **Floquet instability at a tongue tip, forced orbit.** In the setting of `orbit_tip_stable2`
with the cluster non-resonant with the rest, a first-order tip `det S₁ = 0`, `tr S₁ ≠ 0` and
`Re κ₂ > 0`: for every family of forced orbits and all small `ε > 0` the variational equation
along `y_ε` has a Floquet multiplier `|μ| > 1` (`orbit_physJ_second`, `physJ_tip_unstable2`). -/
@[tmio T, powerlib_foundation] theorem orbit_tip_unstable2 {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    (w : U → ℂ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 w)
    (A0' : Matrix X X ℝ) (L : Matrix (Fin 2 ⊕ Z) X ℂ) (R : Matrix X (Fin 2 ⊕ Z) ℂ)
    (hLR : L * R = 1) (hRL : R * L = 1) {lam : Fin 2 ⊕ Z → ℂ}
    (hΛ : L * (matX F q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z)) ≠ c)
    (hdet : (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁.trace ≠ 0)
    (hκ : 0 < (tipCoeff (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁
      (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Nhat.toBlocks₁₁).re) :
    ∃ r ε1 : ℝ, 0 < ε1 ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ r * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ r * ε) ∧
        ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t) +
          ε • (A0' *ᵥ y ε t)) t) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖ := by
  obtain ⟨r, ε1, CR, hε1, hex, hfam⟩ := orbit_physJ_second hF hF0 hω w hL hR hz A0'
  refine ⟨r, ε1, hε1, hex, fun y hy => ?_⟩
  obtain ⟨Rm, R₃, hRR⟩ := hfam y hy
  filter_upwards [physJ_tip_unstable2 L R hLR hRL hΛ hω A0' (smA1V F q0 w z) Finset.univ
    twoHarmFreq (n2Coef F q0 A0' z w ω) hc1 hc hnr hdet htr hκ CR, Ioc_mem_nhdsGT hε1]
    with ε h ⟨h0, h1⟩
  obtain ⟨hJ, hRc, hRm, hR₃⟩ := hRR ε h0 h1
  rw [← hJ]
  exact h Rm (R₃ ε) hRc hRm hR₃

/-- **The corrected tip threshold of a forced orbit** (five-types §1.3, conclusion 4, §5 step 2,
end to end). In the setting of `orbit_tip_stable2`, let `Re κ₂ = c − σ₂` with `κ₂` computed from
the orbit data (`modalPump` with `A₁ = smA1V F q₀ ŵ z` and the harmonics `n2Coef` of
`N₂`). For every family of forced orbits and all small `ε > 0`, with `σ = εG/2 + ε²σ₂`,
`ε₁ = 2σ/G`, `χ = ε₁²c/σ`, `x = ε/ε₁`: `x + χx² < 1` gives `|μ| < 1` for every Floquet
multiplier of the variational equation along `y_ε`, `x + χx² > 1` a multiplier `|μ| > 1`
(`orbit_physJ_second`, `physJ_tip_threshold`). -/
@[tmio T, powerlib_foundation] theorem orbit_tip_threshold {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    (w : U → ℂ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 w)
    (A0' : Matrix X X ℝ) (L : Matrix (Fin 2 ⊕ Z) X ℂ) (R : Matrix X (Fin 2 ⊕ Z) ℂ)
    (hLR : L * R = 1) (hRL : R * L = 1) {lam : Fin 2 ⊕ Z → ℂ}
    (hΛ : L * (matX F q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z))‖ < 1)
    (hdet : (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁.trace.re < 0)
    {G c₂ σ₂ : ℝ} (hG : 0 < G)
    (hκ : (tipCoeff (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Mhat.toBlocks₁₁
      (modalPump L R lam A0' (smA1V F q0 w z) ω Finset.univ twoHarmFreq
      (n2Coef F q0 A0' z w ω)).Nhat.toBlocks₁₁).re = c₂ - σ₂) :
    ∃ r ε1 : ℝ, 0 < ε1 ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ r * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ r * ε) ∧
        ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t) +
          ε • (A0' *ᵥ y ε t)) t) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  obtain ⟨r, ε1, CR, hε1, hex, hfam⟩ := orbit_physJ_second hF hF0 hω w hL hR hz A0'
  refine ⟨r, ε1, hε1, hex, fun y hy => ?_⟩
  obtain ⟨Rm, R₃, hRR⟩ := hfam y hy
  filter_upwards [physJ_tip_threshold L R hLR hRL hΛ hω A0' (smA1V F q0 w z) Finset.univ
    twoHarmFreq (n2Coef F q0 A0' z w ω) hc1 hc hrest hdet htr hG hκ CR, Ioc_mem_nhdsGT hε1]
    with ε h ⟨h0, h1⟩ σ hσ
  obtain ⟨hJ, hRc, hRm, hR₃⟩ := hRR ε h0 h1
  rw [← hJ]
  exact ⟨fun hx => (h σ hσ).1 hx Rm (R₃ ε) hRc hRm hR₃,
    fun hx => (h σ hσ).2 hx Rm (R₃ ε) hRc hRm hR₃⟩


omit [DecidableEq X] in
set_option maxSynthPendingDepth 2 in
/-- The derivatives of `∂ₓF` from those of `F` (`jacX F q = DF(q) ∘ inl`): for `F` `C⁴` on an
open set, at each of its points `F`, `DF`, `D²F`, `D³F`, `∂ₓF` and `D(∂ₓF)` are differentiable,
`D(∂ₓF)[v] = D²F[v] ∘ inl` and `D²(∂ₓF)[u, v] = D³F[u, v] ∘ inl`. -/
@[tmio T, powerlib_foundation] private theorem jacX_jet {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {s : Set ((X → ℝ) × (U → ℝ))}
    (hs : IsOpen s) (hF : ContDiffOn ℝ 4 F s) {q : (X → ℝ) × (U → ℝ)} (hq : q ∈ s) :
    DifferentiableAt ℝ F q ∧ DifferentiableAt ℝ (fderiv ℝ F) q ∧
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q ∧
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q ∧
    DifferentiableAt ℝ (jacX F) q ∧ DifferentiableAt ℝ (fderiv ℝ (jacX F)) q ∧
    (∀ v, fderiv ℝ (jacX F) q v =
      (fderiv ℝ (fderiv ℝ F) q v).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ))) ∧
    ∀ u v, fderiv ℝ (fderiv ℝ (jacX F)) q u v =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q u v).comp
        (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ)) := by
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ F) s := hF.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ F)) s := h1.fderiv_of_isOpen hs (by norm_num)
  have h3 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) s :=
    h2.fderiv_of_isOpen hs (by norm_num)
  have d0 : ∀ x ∈ s, DifferentiableAt ℝ F x := fun x hx =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)
  have d1 : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ F) x := fun x hx =>
    (h1.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)
  have d2 : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) x := fun x hx =>
    (h2.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)
  have d3 : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) x := fun x hx =>
    (h3.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)
  set Φ := (ContinuousLinearMap.compL ℝ (X → ℝ) ((X → ℝ) × (U → ℝ)) (X → ℝ)).flip
    (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ)) with hΦ
  set Φ₁ := ContinuousLinearMap.compL ℝ ((X → ℝ) × (U → ℝ))
    ((X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ)) ((X → ℝ) →L[ℝ] (X → ℝ)) Φ with hΦ₁
  have hJ : jacX F = fun x => Φ (fderiv ℝ F x) := rfl
  have e1 : ∀ x ∈ s, fderiv ℝ (jacX F) x = Φ₁ (fderiv ℝ (fderiv ℝ F) x) := fun x hx => by
    rw [hJ]; exact (Φ.hasFDerivAt.comp x (d1 x hx).hasFDerivAt).fderiv
  have ev : fderiv ℝ (jacX F) =ᶠ[𝓝 q] fun x => Φ₁ (fderiv ℝ (fderiv ℝ F) x) :=
    Filter.eventually_of_mem (hs.mem_nhds hq) e1
  have dJ : DifferentiableAt ℝ (fderiv ℝ (jacX F)) q :=
    (Φ₁.differentiableAt.comp q (d2 q hq)).congr_of_eventuallyEq ev
  refine ⟨d0 q hq, d1 q hq, d2 q hq, d3 q hq, ?_, dJ, fun v => ?_, fun u v => ?_⟩
  · rw [hJ]; exact Φ.differentiableAt.comp q (d1 q hq)
  · rw [e1 q hq]; rfl
  · have hh : HasFDerivAt (fun x => Φ₁ (fderiv ℝ (fderiv ℝ F) x))
        (Φ₁.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q)) q :=
      Φ₁.hasFDerivAt.comp q (d2 q hq).hasFDerivAt
    rw [ev.fderiv_eq, hh.fderiv]; rfl

omit [DecidableEq X] in
set_option maxSynthPendingDepth 2 in
/-- `‖A‖ ≤ ‖M‖` for `A v = M v ∘ inl`. -/
@[tmio T, powerlib_foundation] private theorem norm_comp_inl_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] V}
    {M : (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] V}
    (h : ∀ v, A v = (M v).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ))) : ‖A‖ ≤ ‖M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v => by
    rw [h]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _)
        (ContinuousLinearMap.norm_inl_le_one ℝ _ _)).trans (M.le_opNorm v))


omit [DecidableEq X] in
set_option maxSynthPendingDepth 2 in
/-- `‖A‖ ≤ ‖M‖` for `A u v = M u v ∘ inl`. -/
@[tmio T, powerlib_foundation] private theorem norm_comp_inl_le₂ {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] V}
    {M : (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] V}
    (h : ∀ u v, A u v = (M u v).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ))) :
    ‖A‖ ≤ ‖M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun u =>
    (norm_comp_inl_le (h u)).trans (M.le_opNorm u)

omit [Fintype U] in
/-- The solution of a resolvent equation `(μ I − A) z = b` with `μ I − A` invertible is
`z = (μ I − A)⁻¹ b`. -/
@[tmio T, powerlib_foundation] private theorem resolvent_solve {A : Matrix X X ℝ} {μ : ℂ}
    (h : IsUnit (Linear.characteristicMatrix A μ).det) {z b : X → ℂ}
    (hz : μ • z - A.map (algebraMap ℝ ℂ) *ᵥ z = b) :
    z = (Linear.characteristicMatrix A μ)⁻¹ *ᵥ b := by
  have e : Linear.characteristicMatrix A μ *ᵥ z = b := by
    rw [Linear.characteristicMatrix, sub_mulVec, smul_mulVec, one_mulVec]; exact hz
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]

omit [Fintype U] in
/-- `(A, t) ↦ e^{tA}` is jointly continuous. -/
@[tmio T, powerlib_foundation] private theorem continuous_expS_joint :
    Continuous fun x : Matrix X X ℝ × ℝ => expS x.1 x.2 :=
  NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst)

section C

variable {P : Type*} [TopologicalSpace P] {F : P → (X → ℝ) × (U → ℝ) → X → ℝ}
  {q0 : P → (X → ℝ) × (U → ℝ)}

omit [Fintype X] [DecidableEq X] [Fintype U] in
/-- `p ↦ a(p) + j b(p)` is continuous. -/
@[tmio T, powerlib_foundation] private theorem continuous_complex_mk {a b : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => (⟨a p, b p⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)

omit [DecidableEq X] in
set_option maxSynthPendingDepth 2 in
/-- A family `A_p v = M_p v ∘ inl` is continuous when `M_p` is. -/
@[tmio T, powerlib_foundation] private theorem continuous_comp_inl_of
    {A : P → (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)}
    {M : P → (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ)}
    (h : ∀ p v, A p v = (M p v).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ)))
    (hM : Continuous M) : Continuous A := by
  set Φ := (ContinuousLinearMap.compL ℝ (X → ℝ) ((X → ℝ) × (U → ℝ)) (X → ℝ)).flip
    (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ))
  set Φ₁ := ContinuousLinearMap.compL ℝ ((X → ℝ) × (U → ℝ))
    ((X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ)) ((X → ℝ) →L[ℝ] (X → ℝ)) Φ
  have e : A = fun p => Φ₁ (M p) :=
    funext fun p => ContinuousLinearMap.ext fun v => by rw [h]; rfl
  rw [e]
  exact Φ₁.continuous.comp hM

omit [DecidableEq X] in
set_option maxSynthPendingDepth 2 in
/-- A family `A_p u v = M_p u v ∘ inl` is continuous when `M_p` is. -/
@[tmio T, powerlib_foundation] private theorem continuous_comp_inl_of₂
    {A : P → (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)}
    {M : P → (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ]
      (X → ℝ)}
    (h : ∀ p u v, A p u v = (M p u v).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ)))
    (hM : Continuous M) : Continuous A := by
  set Φ := (ContinuousLinearMap.compL ℝ (X → ℝ) ((X → ℝ) × (U → ℝ)) (X → ℝ)).flip
    (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ))
  set Φ₁ := ContinuousLinearMap.compL ℝ ((X → ℝ) × (U → ℝ))
    ((X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ)) ((X → ℝ) →L[ℝ] (X → ℝ)) Φ
  set Φ₂ := ContinuousLinearMap.compL ℝ ((X → ℝ) × (U → ℝ))
    ((X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ))
    ((X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) Φ₁
  have e : A = fun p => Φ₂ (M p) := funext fun p => ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun v => by rw [h]; rfl
  rw [e]
  exact Φ₂.continuous.comp hM

/-- `p ↦ ∂ₓF_p(q₀(p))` (as a matrix) is continuous when `p ↦ DF_p(q₀(p))` is. -/
@[tmio T, powerlib_foundation] private theorem continuous_matX_of
    (hD : Continuous fun p => fderiv ℝ (F p) (q0 p)) :
    Continuous fun p => matX (F p) (q0 p) :=
  continuous_matrix fun i j => by
    simp only [matX, LinearMap.toMatrix'_apply]
    exact (continuous_apply i).comp (hD.clm_apply continuous_const)

omit [DecidableEq X] in
/-- `p ↦ ∂_wF_p(q₀(p)) ŵ` is continuous when `p ↦ DF_p(q₀(p))` is. -/
@[tmio T, powerlib_foundation] private theorem continuous_fderivWC_of
    (hD : Continuous fun p => fderiv ℝ (F p) (q0 p)) (w : U → ℂ) :
    Continuous fun p => fderivWC (F p) (q0 p) w :=
  continuous_pi fun i => continuous_complex_mk
    ((continuous_apply i).comp (hD.clm_apply continuous_const))
    ((continuous_apply i).comp (hD.clm_apply continuous_const))

omit [Fintype U] in
/-- The inverse of a continuous family of invertible matrices is continuous. -/
@[tmio T, powerlib_foundation] private theorem continuous_matrix_inv_of {𝕜 : Type*}
    [NormedField 𝕜] {M : P → Matrix X X 𝕜}
    (hM : Continuous M) (hu : ∀ p, (M p).det ≠ 0) : Continuous fun p => (M p)⁻¹ := by
  have e : (fun p => (M p)⁻¹) = fun p => ((M p).det)⁻¹ • (M p).adjugate :=
    funext fun p => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hM.matrix_det.inv₀ hu).smul hM.matrix_adjugate

omit [Fintype U] in
/-- `p ↦ μ I − A(p)` is continuous when `A` is. -/
@[tmio T, powerlib_foundation] private theorem continuous_charMatrix_of {A : P → Matrix X X ℝ}
    (hA : Continuous A) (μ : ℂ) :
    Continuous fun p => Linear.characteristicMatrix (A p) μ :=
  continuous_const.sub (hA.matrix_map Complex.continuous_ofReal)

/-- `p ↦ D_x(∂ₓF_p)(q₀(p)) y(p)` is continuous when `p ↦ D(∂ₓF_p)(q₀(p))` and `y` are. -/
@[tmio T, powerlib_foundation] private theorem continuous_smDx_of
    (hJ : Continuous fun p => fderiv ℝ (jacX (F p)) (q0 p))
    {y : P → X → ℝ} (hy : Continuous y) : Continuous fun p => smDx (F p) (q0 p) (y p) :=
  continuous_matrix fun i j => by
    simp only [smDx, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe]
    exact (continuous_apply i).comp
      ((hJ.clm_apply (hy.prodMk continuous_const)).clm_apply continuous_const)

/-- `p ↦ D_w(∂ₓF_p)(q₀(p)) a(p)` is continuous when `p ↦ D(∂ₓF_p)(q₀(p))` and `a` are. -/
@[tmio T, powerlib_foundation] private theorem continuous_smMwV_of
    (hJ : Continuous fun p => fderiv ℝ (jacX (F p)) (q0 p))
    {y : P → U → ℝ} (hy : Continuous y) : Continuous fun p => smMwV (F p) (q0 p) (y p) :=
  continuous_matrix fun i j => by
    simp only [smMwV, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe]
    exact (continuous_apply i).comp
      ((hJ.clm_apply (continuous_const.prodMk hy)).clm_apply continuous_const)

omit [Fintype X] [DecidableEq X] [Fintype U] in
/-- `p ↦ D_p(Re v(p)) + j D_p(Im v(p))` (`DxC`) is continuous when `D_p` is continuous along
continuous arguments and `v` is continuous. -/
@[tmio T, powerlib_foundation] private theorem continuous_DxC_of {V : Type*}
    {Dx : P → (V → ℝ) →ₗ[ℝ] Matrix X X ℝ} {v : P → V → ℂ}
    (hDx : ∀ y : P → V → ℝ, Continuous y → Continuous fun p => Dx p (y p))
    (hv : Continuous v) : Continuous fun p => ForcedOrbit.DxC (Dx p) (v p) :=
  continuous_matrix fun i j => continuous_complex_mk
    ((hDx _ (continuous_pi fun k => Complex.continuous_re.comp
      ((continuous_apply k).comp hv))).matrix_elem i j)
    ((hDx _ (continuous_pi fun k => Complex.continuous_im.comp
      ((continuous_apply k).comp hv))).matrix_elem i j)

omit [Fintype X] [DecidableEq X] [Fintype U] in
/-- The coefficients `twoHarmCoef M₀ P₁ P₂` depend continuously on `M₀`, `P₁`, `P₂`. -/
@[tmio T, powerlib_foundation] private theorem continuous_twoHarmCoef {M₀ : P → Matrix X X ℝ}
    {P₁ P₂ : P → Matrix X X ℂ}
    (h0 : Continuous M₀) (h1 : Continuous P₁) (h2 : Continuous P₂) (b : Fin 5) :
    Continuous fun p => twoHarmCoef (M₀ p) (P₁ p) (P₂ p) b := by
  fin_cases b
  · exact h0.matrix_map (continuous_algebraMap ℝ ℂ)
  · exact (continuous_const (y := (1 / 2 : ℂ))).smul h1
  · exact (continuous_const (y := (1 / 2 : ℂ))).smul (h1.matrix_map Complex.continuous_conj)
  · exact (continuous_const (y := (1 / 2 : ℂ))).smul h2
  · exact (continuous_const (y := (1 / 2 : ℂ))).smul (h2.matrix_map Complex.continuous_conj)

set_option maxSynthPendingDepth 2 in
/-- The first-order modulation `A₁ = smA1V F q₀ ŵ z` and the second-order harmonics `n2Coef` of
the forced orbit depend continuously on `p` when `D²F_p(q₀(p))`, the first two derivatives of
`∂ₓF_p` at `q₀(p)`, `A₀(p)`, `A₀'(p)` and `z(p)` do and `A₀(p)`, `jωI − A₀(p)`, `2jωI − A₀(p)`
are invertible. -/
@[tmio T, powerlib_foundation] private theorem continuous_orbit_coef (w : U → ℂ) (ω : ℝ)
    {A0' : P → Matrix X X ℝ} {z : P → X → ℂ}
    (hD2 : Continuous fun p => fderiv ℝ (fderiv ℝ (F p)) (q0 p))
    (hJ : Continuous fun p => fderiv ℝ (jacX (F p)) (q0 p))
    (hJ2 : Continuous fun p => fderiv ℝ (fderiv ℝ (jacX (F p))) (q0 p))
    (hA : Continuous fun p => matX (F p) (q0 p)) (hA0' : Continuous A0') (hz : Continuous z)
    (h0 : ∀ p, (matX (F p) (q0 p)).det ≠ 0)
    (h1 : ∀ p, (Linear.characteristicMatrix (matX (F p) (q0 p)) ((ω : ℂ) * I)).det ≠ 0)
    (h2 : ∀ p,
      (Linear.characteristicMatrix (matX (F p) (q0 p)) (((2 * ω : ℝ) : ℂ) * I)).det ≠ 0) :
    Continuous (fun p => smA1V (F p) (q0 p) w (z p)) ∧
      ∀ b, Continuous fun p => n2Coef (F p) (q0 p) (A0' p) (z p) w ω b := by
  have hre : Continuous fun p => ForcedOrbit.pairRe (z p) w :=
    (continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hz)).prodMk
      continuous_const
  have him : Continuous fun p => ForcedOrbit.pairIm (z p) w :=
    (continuous_pi fun i => Complex.continuous_im.comp ((continuous_apply i).comp hz)).prodMk
      continuous_const
  have hd2J : ∀ {u v : P → (X → ℝ) × (U → ℝ)}, Continuous u → Continuous v →
      Continuous fun p => ForcedOrbit.d2J (F p) (q0 p) (u p) (v p) := fun hu hv =>
    continuous_matrix fun i j => by
      simp only [ForcedOrbit.d2J, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
      exact (continuous_apply i).comp (((hJ2.clm_apply hu).clm_apply hv).clm_apply
        continuous_const)
  have hB : ∀ {u v : P → (X → ℝ) × (U → ℝ)}, Continuous u → Continuous v →
      Continuous fun p => fderiv ℝ (fderiv ℝ (F p)) (q0 p) (u p) (v p) := fun hu hv =>
    (hD2.clm_apply hu).clm_apply hv
  have hofv : ∀ {y : P → X → ℝ}, Continuous y → Continuous fun p => ForcedOrbit.ofv (y p) :=
    fun hy => continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hy)
  have hh2m : Continuous fun p => ForcedOrbit.h2Mean (F p) (q0 p) (z p) w :=
    (continuous_const (y := (1 / 4 : ℝ))).smul ((hB hre hre).add (hB him him))
  have hh2s : Continuous fun p => ForcedOrbit.h2Second (F p) (q0 p) (z p) w :=
    (hofv ((continuous_const (y := (1 / 4 : ℝ))).smul ((hB hre hre).sub (hB him him)))).add
      ((continuous_const (y := I)).smul (hofv ((continuous_const (y := (1 / 4 : ℝ))).smul
        ((hB hre him).add (hB him hre)))))
  have hx2m : Continuous fun p => ForcedOrbit.x2Mean (F p) (q0 p) (z p) w :=
    ((continuous_matrix_inv_of hA h0).matrix_mulVec hh2m).neg
  have hx2f : Continuous fun p => ForcedOrbit.x2First (F p) (q0 p) (A0' p) (z p) ω :=
    (continuous_matrix_inv_of (continuous_charMatrix_of hA _) h1).matrix_mulVec
      ((hA0'.matrix_map (continuous_algebraMap ℝ ℂ)).matrix_mulVec hz)
  have hx2s : Continuous fun p => ForcedOrbit.x2Second (F p) (q0 p) (z p) w ω :=
    (continuous_matrix_inv_of (continuous_charMatrix_of hA _) h2).matrix_mulVec hh2s
  have hDs : ∀ {v : P → X → ℂ}, Continuous v →
      Continuous fun p => ForcedOrbit.DxC (smDx (F p) (q0 p)) (v p) := fun hv =>
    continuous_DxC_of (fun _ hy => continuous_smDx_of hJ hy) hv
  refine ⟨(hDs hz).add (continuous_DxC_of (fun _ hy => continuous_smMwV_of hJ hy)
    continuous_const), continuous_twoHarmCoef ?_ (hDs hx2f) ?_⟩
  · exact (continuous_smDx_of hJ hx2m).add
      ((continuous_const (y := (1 / 4 : ℝ))).smul ((hd2J hre hre).add (hd2J him him)))
  · exact (hDs hx2s).add (((((continuous_const (y := (1 / 4 : ℝ))).smul ((hd2J hre hre).sub
      (hd2J him him))).matrix_map (continuous_algebraMap ℝ ℂ))).add
      ((continuous_const (y := I)).smul (((continuous_const (y := (1 / 4 : ℝ))).smul
        ((hd2J hre him).add (hd2J him hre))).matrix_map (continuous_algebraMap ℝ ℂ))))

end C

set_option maxSynthPendingDepth 3 in
/-- **The variational matrix of the forced orbit, uniformly over a compact family of fields.**
`orbit_physJ_second` with one radius `c`, one `ε₁` and one `C_R` for all `p` in a compact `S`:
fields `F_p` `C⁴` on a fixed ball `B(q₀(p), r)` with `‖D²F_p‖, ‖D³F_p‖, ‖D⁴F_p‖ ≤ B` there,
`p ↦ DF_p(q₀(p))`, `D²F_p(q₀(p))`, `D³F_p(q₀(p))` and `A₀'` continuous on `S`, and for every
`p ∈ S` the equilibrium `F_p(q₀(p)) = 0`, `I − e^{TA₀(p)}` invertible and
`(jωI − A₀(p)) z(p) = ∂_wF_p(q₀(p)) ŵ`. Moreover `A₁(p) = smA1V` and the harmonics `n2Coef` of
`N₂` are continuous on `S`. The ball data of `orbit_physJ_second_family` come from the mean value
inequality on `B(q₀(p), r/2)`, the Green bound from `sup_S ‖(I − e^{TA₀})⁻¹‖` and
`sup ‖e^{sA₀(p)}‖` over `S × [0, T]` (compactness). -/
@[tmio T, powerlib_foundation] theorem orbit_physJ_second_compact {P : Type*}
    [TopologicalSpace P] {S : Set P} (hS : IsCompact S) {F : P → (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : P → (X → ℝ) × (U → ℝ)}
    {r B : ℝ} (hr : 0 < r) (hF : ∀ p ∈ S, ContDiffOn ℝ 4 (F p) (Metric.ball (q0 p) r))
    (hB : ∀ p ∈ S, ∀ q ∈ Metric.ball (q0 p) r, ‖fderiv ℝ (fderiv ℝ (F p)) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (F p)))) q‖ ≤ B)
    (hD1 : ContinuousOn (fun p => fderiv ℝ (F p) (q0 p)) S)
    (hD2 : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (F p)) (q0 p)) S)
    (hD3 : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) (q0 p)) S)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {ω : ℝ} (hω : 0 < ω) (w : U → ℂ)
    {Minv : P → Matrix X X ℝ}
    (hL : ∀ p ∈ S, Minv p * (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) = 1)
    (hR : ∀ p ∈ S, (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) * Minv p = 1)
    {z : P → X → ℂ} (hz : ∀ p ∈ S, ((ω : ℂ) * I) • z p -
      (matX (F p) (q0 p)).map (algebraMap ℝ ℂ) *ᵥ z p = fderivWC (F p) (q0 p) w)
    {A0' : P → Matrix X X ℝ} (hA0' : ContinuousOn A0' S) :
    ∃ c ε1 CR : ℝ, 0 < ε1 ∧ ContinuousOn (fun p => smA1V (F p) (q0 p) w (z p)) S ∧
      (∀ b, ContinuousOn (fun p => n2Coef (F p) (q0 p) (A0' p) (z p) w ω b) S) ∧ ∀ p ∈ S,
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (F p ((q0 p).1 + y t,
          (q0 p).2 + ε • harm w ω t) + ε • (A0' p *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt (y ε) (F p ((q0 p).1 + y ε t, (q0 p).2 + ε • harm w ω t) +
          ε • (A0' p *ᵥ y ε t)) t) →
      ∃ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → ℝ → Matrix X X ℂ), ∀ ε, 0 < ε → ε ≤ ε1 →
        physJ (matX (F p) (q0 p)) (A0' p) (smA1V (F p) (q0 p) w (z p)) Rm ω ε =
          (fun t => smJV (F p) (q0 p) (harm w ω) (A0' p) ε t (y ε t)) ∧ Continuous (Rm ε) ∧
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig Finset.univ twoHarmFreq
          (n2Coef (F p) (q0 p) (A0' p) (z p) w ω) ω t + (ε : ℂ) • R₃ ε t) ∧
        ∀ t, ‖R₃ ε t‖ ≤ CR := by
  have hT0 : 0 < 2 * Real.pi / ω := by positivity
  have jet := fun p (hp : p ∈ S) q (hq : q ∈ Metric.ball (q0 p) r) =>
    jacX_jet Metric.isOpen_ball (hF p hp) hq
  have h0 : ∀ p, q0 p ∈ Metric.ball (q0 p) r := fun p => Metric.mem_ball_self hr
  have hsub : ∀ p, Metric.closedBall (q0 p) (r / 2) ⊆ Metric.ball (q0 p) r :=
    fun p => Metric.closedBall_subset_ball (by linarith)
  have hcv : ∀ p, Convex ℝ (Metric.closedBall (q0 p) (r / 2)) := fun p => convex_closedBall _ _
  have hr2 : 0 < r / 2 := by linarith
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hBB : B ≤ B' := le_max_left _ _
  -- the ball data at radius `r / 2`
  have hl1 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) (r / 2),
      ∀ q' ∈ Metric.closedBall (q0 p) (r / 2),
      ‖fderiv ℝ (F p) q - fderiv ℝ (F p) q'‖ ≤ B' * ‖q - q'‖ := fun p hp q hq q' hq' =>
    (hcv p).norm_image_sub_le_of_norm_fderiv_le (fun x hx => (jet p hp x (hsub p hx)).2.1)
      (fun x hx => (hB p hp x (hsub p hx)).1.trans (le_max_left _ _)) hq' hq
  have hl3 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) (r / 2),
      ∀ q' ∈ Metric.closedBall (q0 p) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (F p)) q - fderiv ℝ (fderiv ℝ (F p)) q'‖ ≤ B' * ‖q - q'‖ :=
    fun p hp q hq q' hq' => (hcv p).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (jet p hp x (hsub p hx)).2.2.1)
      (fun x hx => (hB p hp x (hsub p hx)).2.1.trans (le_max_left _ _)) hq' hq
  have hl5 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) (r / 2),
      ∀ q' ∈ Metric.closedBall (q0 p) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) q - fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) q'‖ ≤
        B' * ‖q - q'‖ :=
    fun p hp q hq q' hq' => (hcv p).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (jet p hp x (hsub p hx)).2.2.2.1)
      (fun x hx => (hB p hp x (hsub p hx)).2.2.trans (le_max_left _ _)) hq' hq
  have hl2 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) (r / 2),
      ∀ q' ∈ Metric.closedBall (q0 p) (r / 2),
      ‖fderiv ℝ (jacX (F p)) q - fderiv ℝ (jacX (F p)) q'‖ ≤ B' * ‖q - q'‖ :=
    fun p hp q hq q' hq' => (norm_comp_inl_le fun v => by
      rw [_root_.sub_apply, _root_.sub_apply,
        (jet p hp q (hsub p hq)).2.2.2.2.2.2.1, (jet p hp q' (hsub p hq')).2.2.2.2.2.2.1,
        ContinuousLinearMap.sub_comp]).trans (hl3 p hp q hq q' hq')
  have hl4 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) (r / 2),
      ∀ q' ∈ Metric.closedBall (q0 p) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (jacX (F p))) q - fderiv ℝ (fderiv ℝ (jacX (F p))) q'‖ ≤
        B' * ‖q - q'‖ :=
    fun p hp q hq q' hq' => (norm_comp_inl_le₂ fun u v => by
      rw [_root_.sub_apply, _root_.sub_apply,
        _root_.sub_apply, _root_.sub_apply,
        (jet p hp q (hsub p hq)).2.2.2.2.2.2.2, (jet p hp q' (hsub p hq')).2.2.2.2.2.2.2,
        ContinuousLinearMap.sub_comp]).trans (hl5 p hp q hq q' hq')
  -- continuity on `S`, through the subtype
  have hD1' : Continuous fun p : S => fderiv ℝ (F p) (q0 p) :=
    continuousOn_iff_continuous_domRestrict.1 hD1
  have hJ' : Continuous fun p : S => fderiv ℝ (jacX (F p)) (q0 p) :=
    continuous_comp_inl_of (fun p => (jet p p.2 _ (h0 p)).2.2.2.2.2.2.1)
      (continuousOn_iff_continuous_domRestrict.1 hD2)
  have hJ2' : Continuous fun p : S => fderiv ℝ (fderiv ℝ (jacX (F p))) (q0 p) :=
    continuous_comp_inl_of₂ (fun p => (jet p p.2 _ (h0 p)).2.2.2.2.2.2.2)
      (continuousOn_iff_continuous_domRestrict.1 hD3)
  have hA' : Continuous fun p : S => matX (F p) (q0 p) := continuous_matX_of hD1'
  have u0 : ∀ p : S, (matX (F p) (q0 p)).det ≠ 0 := fun p =>
    (ForcedOrbit.isUnit_det_of_exp (hL p p.2)).ne_zero
  have u1 : ∀ p : S,
      (Linear.characteristicMatrix (matX (F p) (q0 p)) ((ω : ℂ) * I)).det ≠ 0 := fun p => by
    have u := ForcedOrbit.isUnit_det_resolvent_int hω.ne' (hL p p.2) 1
    rw [Int.cast_one, one_mul] at u
    exact u.ne_zero
  have u2 : ∀ p : S, (Linear.characteristicMatrix (matX (F p) (q0 p))
      (((2 * ω : ℝ) : ℂ) * I)).det ≠ 0 := fun p => by
    have u := ForcedOrbit.isUnit_det_resolvent_int hω.ne' (hL p p.2) 2
    rw [Int.cast_ofNat] at u
    exact u.ne_zero
  have hzc : Continuous fun p : S => z p := by
    have e : (fun p : S => z p) = fun p : S => (Linear.characteristicMatrix (matX (F p) (q0 p))
        ((ω : ℂ) * I))⁻¹ *ᵥ fderivWC (F p) (q0 p) w :=
      funext fun p => resolvent_solve (isUnit_iff_ne_zero.2 (u1 p)) (hz p p.2)
    rw [e]
    exact (continuous_matrix_inv_of (continuous_charMatrix_of hA' _) u1).matrix_mulVec
      (continuous_fderivWC_of hD1' w)
  obtain ⟨hA1c, hnc⟩ := continuous_orbit_coef (F := fun p : S => F p) (q0 := fun p : S => q0 p)
    w ω (continuousOn_iff_continuous_domRestrict.1 hD2) hJ' hJ2' hA'
    (continuousOn_iff_continuous_domRestrict.1 hA0') hzc u0 u1 u2
  -- the uniform bounds, by compactness
  have := isCompact_iff_compactSpace.1 hS
  obtain ⟨B1, hB1⟩ := hS.exists_bound_of_continuousOn hD1
  obtain ⟨MA, hMA⟩ := hS.exists_bound_of_continuousOn hA0'
  obtain ⟨Zb, hZb⟩ :=
    hS.exists_bound_of_continuousOn (continuousOn_iff_continuous_domRestrict.2 hzc)
  have hE : Continuous fun x : S × ℝ => expS (matX (F x.1) (q0 x.1)) x.2 :=
    continuous_expS_joint.comp ((hA'.comp continuous_fst).prodMk continuous_snd)
  have hMc : Continuous fun p : S => Minv p := by
    have e : (fun p : S => Minv p) =
        fun p : S => (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω))⁻¹ :=
      funext fun p => (Matrix.inv_eq_left_inv (hL p p.2)).symm
    rw [e]
    exact continuous_matrix_inv_of (continuous_const.sub (hE.comp
      (continuous_id.prodMk continuous_const))) fun p =>
      (Matrix.isUnit_det_of_left_inverse (hL p p.2)).ne_zero
  obtain ⟨Mb, hMb⟩ :=
    hS.exists_bound_of_continuousOn (continuousOn_iff_continuous_domRestrict.2 hMc)
  obtain ⟨Eb, hEb⟩ := (isCompact_univ.prod
    (isCompact_Icc (a := 0) (b := 2 * Real.pi / ω))).exists_bound_of_continuousOn
    hE.continuousOn
  have hEb' : ∀ p ∈ S, ∀ s ∈ Icc 0 (2 * Real.pi / ω),
      ‖expS (matX (F p) (q0 p)) s‖ ≤ max Eb 0 := fun p hp s hs =>
    (hEb (⟨p, hp⟩, s) ⟨trivial, hs⟩).trans (le_max_left _ _)
  have hMb' : ∀ p ∈ S, ‖Minv p‖ ≤ max Mb 0 := fun p hp => (hMb p hp).trans (le_max_left _ _)
  have hCL : ∀ p ∈ S, ∀ (h : ℝ → X → ℝ) (H : ℝ), Continuous h → (∀ s, ‖h s‖ ≤ H) →
      ∀ t, ‖ForcedOrbit.green (matX (F p) (q0 p)) (Minv p) (2 * Real.pi / ω) h t‖ ≤
        max Mb 0 * max Eb 0 * (2 * Real.pi / ω) * H := fun p hp h H hc hH t =>
    ForcedOrbit.green_bound_le (A := matX (F p) (q0 p)) (Minv := Minv p)
      (T := 2 * Real.pi / ω) hT0.le (hEb' p hp) (hMb' p hp) h H hc hH t
  obtain ⟨c, ε1, CR, hε1, hfam⟩ := orbit_physJ_second_family hr2 hB'
    (fun p hp q hq => (jet p hp q (hsub p hq)).1.hasFDerivAt) hl1 hr2 hB'
    (fun p hp q hq => (jet p hp q (hsub p hq)).2.2.2.2.1.hasFDerivAt) hl2 hr2 hB'
    (fun p hp q hq => (jet p hp q (hsub p hq)).2.1.hasFDerivAt) hl3 hr2 hB'
    (fun p hp q hq => (jet p hp q (hsub p hq)).2.2.2.2.2.1.hasFDerivAt) hl4 hF0 hω w hL hR hz
    (by positivity) hCL hB1 (fun p hp => (hB p hp _ (h0 p)).1.trans hBB)
    (fun p hp => (norm_comp_inl_le (jet p hp _ (h0 p)).2.2.2.2.2.2.1).trans
      ((hB p hp _ (h0 p)).1.trans hBB))
    (fun p hp => (norm_comp_inl_le₂ (jet p hp _ (h0 p)).2.2.2.2.2.2.2).trans
      ((hB p hp _ (h0 p)).2.1.trans hBB)) hMA hZb
  exact ⟨c, ε1, CR, hε1, continuousOn_iff_continuous_domRestrict.2 hA1c,
    fun b => continuousOn_iff_continuous_domRestrict.2 (hnc b), hfam⟩

set_option maxSynthPendingDepth 3 in
/-- **The corrected threshold for the forced orbit, uniformly over a compact family of fields**
(five-types conclusion 4). In the setting of `orbit_physJ_second_compact`, with modal
coordinates `L(p)`, `R(p)` and eigenvalues `λ(p)` continuous on `S` (fixed resonance pattern on
`S`), and for every `p ∈ S` the cluster of `L A₀(p) R = diag λ` resonant with stable rest at a
first-order tip with `Re κ₂(p) = c₂(p) − σ₂(p)` (`σ₂` continuous on `S`): there are `a`,
`ε₁ ≥ ε₀ > 0` and `C_b` such that for every `p ∈ S` the forced orbits of radius `aε` exist on
`(0, ε₁]`, and for every such family and `0 < ε < ε₀` with `|c₂(p) − σ₂(p)| ≥ C_bε`,
`x + χx² < 1` gives Floquet stability of the variational equation along `y_ε` and
`x + χx² > 1` a multiplier `|μ| > 1` (`physJ_tip_threshold_unif` on the subtype `S`). -/
@[tmio T, powerlib_foundation] theorem orbit_tip_threshold_unif {P : Type*}
    [TopologicalSpace P] {S : Set P} (hS : IsCompact S) {F : P → (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : P → (X → ℝ) × (U → ℝ)}
    {r B : ℝ} (hr : 0 < r) (hF : ∀ p ∈ S, ContDiffOn ℝ 4 (F p) (Metric.ball (q0 p) r))
    (hB : ∀ p ∈ S, ∀ q ∈ Metric.ball (q0 p) r, ‖fderiv ℝ (fderiv ℝ (F p)) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (F p)))) q‖ ≤ B)
    (hD1 : ContinuousOn (fun p => fderiv ℝ (F p) (q0 p)) S)
    (hD2 : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (F p)) (q0 p)) S)
    (hD3 : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) (q0 p)) S)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {ω : ℝ} (hω : 0 < ω) (w : U → ℂ)
    {Minv : P → Matrix X X ℝ}
    (hL : ∀ p ∈ S, Minv p * (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) = 1)
    (hR : ∀ p ∈ S, (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) * Minv p = 1)
    {z : P → X → ℂ} (hz : ∀ p ∈ S, ((ω : ℂ) * I) • z p -
      (matX (F p) (q0 p)).map (algebraMap ℝ ℂ) *ᵥ z p = fderivWC (F p) (q0 p) w)
    {A0' : P → Matrix X X ℝ} (hA0' : ContinuousOn A0' S) {L : P → Matrix (Fin 2 ⊕ Z) X ℂ}
    {R : P → Matrix X (Fin 2 ⊕ Z) ℂ} (hLc : ContinuousOn L S) (hRc : ContinuousOn R S)
    (hLR : ∀ p ∈ S, L p * R p = 1) (hRL : ∀ p ∈ S, R p * L p = 1)
    {lam : P → Fin 2 ⊕ Z → ℂ} (hlam : ContinuousOn lam S)
    (hΛ : ∀ p ∈ S, L p * (matX (F p) (q0 p)).map (algebraMap ℝ ℂ) * R p = diagonal (lam p))
    (hres : ∀ (k : ℤ) i j, ∀ p ∈ S, ∀ q ∈ S, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {c : P → ℂ} (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S, (modalPump (L p) (R p) (lam p) (A0' p) (smA1V (F p) (q0 p) w (z p)) ω
      Finset.univ twoHarmFreq (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S, (modalPump (L p) (R p) (lam p) (A0' p) (smA1V (F p) (q0 p) w (z p)) ω
      Finset.univ twoHarmFreq
        (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Mhat.toBlocks₁₁.trace.re < 0)
    {G : ℝ} (hG : 0 < G) {σ₂ c₂ : P → ℝ} (hσ₂ : ContinuousOn σ₂ S)
    (hκ : ∀ p ∈ S, (tipCoeff (modalPump (L p) (R p) (lam p) (A0' p)
      (smA1V (F p) (q0 p) w (z p)) ω Finset.univ twoHarmFreq
        (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Mhat.toBlocks₁₁
      (modalPump (L p) (R p) (lam p) (A0' p) (smA1V (F p) (q0 p) w (z p)) ω Finset.univ
        twoHarmFreq (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Nhat.toBlocks₁₁).re =
        c₂ p - σ₂ p) :
    ∃ a ε1 ε₀ Cb : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε1 ∧ ∀ p ∈ S,
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ a * ε) ∧ ∀ t, HasDerivAt y (F p ((q0 p).1 + y t,
          (q0 p).2 + ε • harm w ω t) + ε • (A0' p *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ a * ε) ∧
        ∀ t, HasDerivAt (y ε) (F p ((q0 p).1 + y ε t, (q0 p).2 + ε • harm w ω t) +
          ε • (A0' p *ᵥ y ε t)) t) →
      ∀ ε, 0 < ε → ε < ε₀ → Cb * ε ≤ |c₂ p - σ₂ p| →
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ p →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => smJV (F p) (q0 p) (harm w ω) (A0' p) ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 →
        ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (fun t => smJV (F p) (q0 p) (harm w ω) (A0' p) ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  obtain ⟨a, ε1, CR, hε1, hA1, hn, hfam⟩ := orbit_physJ_second_compact hS hr hF hB hD1 hD2 hD3
    hF0 hω w hL hR hz hA0'
  have := isCompact_iff_compactSpace.1 hS
  obtain ⟨Cb, ε₀, hε₀, hth⟩ := physJ_tip_threshold_unif (P := S) (L := fun p : S => L p)
    (R := fun p : S => R p) (continuousOn_iff_continuous_domRestrict.1 hLc)
    (continuousOn_iff_continuous_domRestrict.1 hRc) (A0c := fun p : S => matX (F p) (q0 p))
    (lam := fun p : S => lam p) (continuousOn_iff_continuous_domRestrict.1 hlam) hω
    (fun k i j p q => hres k i j p p.2 q q.2) (A0' := fun p : S => A0' p)
    (continuousOn_iff_continuous_domRestrict.1 hA0')
    (A1 := fun p : S => smA1V (F p) (q0 p) w (z p)) (continuousOn_iff_continuous_domRestrict.1 hA1)
    Finset.univ twoHarmFreq (n := fun p : S => n2Coef (F p) (q0 p) (A0' p) (z p) w ω)
    (fun b _ => continuousOn_iff_continuous_domRestrict.1 (hn b)) isCompact_univ
    (fun p _ => hLR p p.2) (fun p _ => hRL p p.2) (fun p _ => hΛ p p.2) (c := fun p : S => c p)
    (fun p _ => hc1 p p.2) (fun p _ => hc p p.2) (fun p _ => hrest p p.2) (fun p _ => hdet p p.2)
    (fun p _ => htr p p.2) hG (σ₂ := fun p : S => σ₂ p) (c₂ := fun p : S => c₂ p)
    (continuousOn_iff_continuous_domRestrict.1 hσ₂).continuousOn (fun p _ => hκ p p.2) CR
  refine ⟨a, ε1, min ε₀ ε1, Cb, lt_min hε₀ hε1, min_le_right _ _, fun p hp =>
    ⟨(hfam p hp).1, fun y hy ε hε hεε hband σ hσ => ?_⟩⟩
  obtain ⟨Rm, R₃, hRR⟩ := (hfam p hp).2 y hy
  obtain ⟨hJ, hRc', hRm, hR₃⟩ := hRR ε hε (hεε.le.trans (min_le_right _ _))
  obtain ⟨hs, hu⟩ := hth ε hε (hεε.trans_le (min_le_left _ _)) ⟨p, hp⟩ trivial hband σ hσ
  rw [← hJ]
  exact ⟨fun hx => hs hx Rm (R₃ ε) hRc' hRm hR₃, fun hx => hu hx Rm (R₃ ε) hRc' hRm hR₃⟩

set_option maxSynthPendingDepth 3 in
/-- **The corrected threshold for the forced orbit on a compact family avoiding `c₂`.**
`orbit_tip_threshold_unif` with `c₂` continuous and `c₂(p) ≠ σ₂(p)` on `S`: one `ε₀ > 0` serves
every `p ∈ S` (`physJ_tip_threshold_compact` on the subtype `S`). -/
@[tmio T, powerlib_foundation] theorem orbit_tip_threshold_compact {P : Type*}
    [TopologicalSpace P] {S : Set P} (hS : IsCompact S) {F : P → (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : P → (X → ℝ) × (U → ℝ)}
    {r B : ℝ} (hr : 0 < r) (hF : ∀ p ∈ S, ContDiffOn ℝ 4 (F p) (Metric.ball (q0 p) r))
    (hB : ∀ p ∈ S, ∀ q ∈ Metric.ball (q0 p) r, ‖fderiv ℝ (fderiv ℝ (F p)) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (F p)))) q‖ ≤ B)
    (hD1 : ContinuousOn (fun p => fderiv ℝ (F p) (q0 p)) S)
    (hD2 : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (F p)) (q0 p)) S)
    (hD3 : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (fderiv ℝ (F p))) (q0 p)) S)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {ω : ℝ} (hω : 0 < ω) (w : U → ℂ)
    {Minv : P → Matrix X X ℝ}
    (hL : ∀ p ∈ S, Minv p * (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) = 1)
    (hR : ∀ p ∈ S, (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) * Minv p = 1)
    {z : P → X → ℂ} (hz : ∀ p ∈ S, ((ω : ℂ) * I) • z p -
      (matX (F p) (q0 p)).map (algebraMap ℝ ℂ) *ᵥ z p = fderivWC (F p) (q0 p) w)
    {A0' : P → Matrix X X ℝ} (hA0' : ContinuousOn A0' S) {L : P → Matrix (Fin 2 ⊕ Z) X ℂ}
    {R : P → Matrix X (Fin 2 ⊕ Z) ℂ} (hLc : ContinuousOn L S) (hRc : ContinuousOn R S)
    (hLR : ∀ p ∈ S, L p * R p = 1) (hRL : ∀ p ∈ S, R p * L p = 1)
    {lam : P → Fin 2 ⊕ Z → ℂ} (hlam : ContinuousOn lam S)
    (hΛ : ∀ p ∈ S, L p * (matX (F p) (q0 p)).map (algebraMap ℝ ℂ) * R p = diagonal (lam p))
    (hres : ∀ (k : ℤ) i j, ∀ p ∈ S, ∀ q ∈ S, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {c : P → ℂ} (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S, (modalPump (L p) (R p) (lam p) (A0' p) (smA1V (F p) (q0 p) w (z p)) ω
      Finset.univ twoHarmFreq (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S, (modalPump (L p) (R p) (lam p) (A0' p) (smA1V (F p) (q0 p) w (z p)) ω
      Finset.univ twoHarmFreq
        (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Mhat.toBlocks₁₁.trace.re < 0)
    {G : ℝ} (hG : 0 < G) {σ₂ c₂ : P → ℝ} (hσ₂ : ContinuousOn σ₂ S)
    (hc₂ : ContinuousOn c₂ S) (hne : ∀ p ∈ S, c₂ p ≠ σ₂ p)
    (hκ : ∀ p ∈ S, (tipCoeff (modalPump (L p) (R p) (lam p) (A0' p)
      (smA1V (F p) (q0 p) w (z p)) ω Finset.univ twoHarmFreq
        (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Mhat.toBlocks₁₁
      (modalPump (L p) (R p) (lam p) (A0' p) (smA1V (F p) (q0 p) w (z p)) ω Finset.univ
        twoHarmFreq (n2Coef (F p) (q0 p) (A0' p) (z p) w ω)).Nhat.toBlocks₁₁).re =
        c₂ p - σ₂ p) :
    ∃ a ε1 ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε1 ∧ ∀ p ∈ S,
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ a * ε) ∧ ∀ t, HasDerivAt y (F p ((q0 p).1 + y t,
          (q0 p).2 + ε • harm w ω t) + ε • (A0' p *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ a * ε) ∧
        ∀ t, HasDerivAt (y ε) (F p ((q0 p).1 + y ε t, (q0 p).2 + ε • harm w ω t) +
          ε • (A0' p *ᵥ y ε t)) t) →
      ∀ ε, 0 < ε → ε < ε₀ → ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ p →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => smJV (F p) (q0 p) (harm w ω) (A0' p) ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 →
        ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (fun t => smJV (F p) (q0 p) (harm w ω) (A0' p) ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  obtain ⟨a, ε1, CR, hε1, hA1, hn, hfam⟩ := orbit_physJ_second_compact hS hr hF hB hD1 hD2 hD3
    hF0 hω w hL hR hz hA0'
  have := isCompact_iff_compactSpace.1 hS
  obtain ⟨ε₀, hε₀, hth⟩ := physJ_tip_threshold_compact (P := S) (L := fun p : S => L p)
    (R := fun p : S => R p) (continuousOn_iff_continuous_domRestrict.1 hLc)
    (continuousOn_iff_continuous_domRestrict.1 hRc) (A0c := fun p : S => matX (F p) (q0 p))
    (lam := fun p : S => lam p) (continuousOn_iff_continuous_domRestrict.1 hlam) hω
    (fun k i j p q => hres k i j p p.2 q q.2) (A0' := fun p : S => A0' p)
    (continuousOn_iff_continuous_domRestrict.1 hA0')
    (A1 := fun p : S => smA1V (F p) (q0 p) w (z p)) (continuousOn_iff_continuous_domRestrict.1 hA1)
    Finset.univ twoHarmFreq (n := fun p : S => n2Coef (F p) (q0 p) (A0' p) (z p) w ω)
    (fun b _ => continuousOn_iff_continuous_domRestrict.1 (hn b)) isCompact_univ
    (fun p _ => hLR p p.2) (fun p _ => hRL p p.2) (fun p _ => hΛ p p.2) (c := fun p : S => c p)
    (fun p _ => hc1 p p.2) (fun p _ => hc p p.2) (fun p _ => hrest p p.2) (fun p _ => hdet p p.2)
    (fun p _ => htr p p.2) hG (σ₂ := fun p : S => σ₂ p) (c₂ := fun p : S => c₂ p)
    (continuousOn_iff_continuous_domRestrict.1 hσ₂).continuousOn
    (continuousOn_iff_continuous_domRestrict.1 hc₂).continuousOn (fun p _ => hne p p.2)
    (fun p _ => hκ p p.2) CR
  refine ⟨a, ε1, min ε₀ ε1, lt_min hε₀ hε1, min_le_right _ _, fun p hp =>
    ⟨(hfam p hp).1, fun y hy ε hε hεε σ hσ => ?_⟩⟩
  obtain ⟨Rm, R₃, hRR⟩ := (hfam p hp).2 y hy
  obtain ⟨hJ, hRc', hRm, hR₃⟩ := hRR ε hε (hεε.le.trans (min_le_right _ _))
  obtain ⟨hs, hu⟩ := hth ε hε (hεε.trans_le (min_le_left _ _)) ⟨p, hp⟩ trivial σ hσ
  rw [← hJ]
  exact ⟨fun hx => hs hx Rm (R₃ ε) hRc' hRm hR₃, fun hx => hu hx Rm (R₃ ε) hRc' hRm hR₃⟩

end OrbitTip

end powerlib.ParametricResonance.SecondOrderAveraging
