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
* Uniform in `σ₂ ∈ [a, b]` (threshold `c + O(ε)`): for the physical system, with second-order
  harmonics `n(σ₂)` continuous in `σ₂` (`physJ_tip_threshold_unif`, `physJ_tip_threshold_compact`).
  A family of forced orbits whose `N₂` varies with `σ₂` while `A₀`, `A₀'`, `A₁` stay fixed (for
  instance the orbit's variational matrix plus a cluster damping `−ε²σ₂P`) is an instance of these
  physical statements once its remainders are bounded uniformly. For a fixed field and the added
  damping the orbit and `R₃` of `orbit_physJ_second` do not depend on `σ₂` (the damping is an
  extra harmonic `0` of `N`); this instance is not stated as a theorem.
* Uniform over a family of fields `F_p` (`p` in a compact `S`, `p ↦ F_p` continuous in `C⁴` at
  `q₀(p)`, `F_p(q₀(p)) = 0`, `I − e^{TA₀(p)}` invertible for every `p`): not proved. The exact
  missing steps are two.
  (1) Parametric versions of `ForcedOrbit.smooth_estimates_vec`, `orbit_second`, `orbit_x2`,
  `ForcedOrbit.smooth_link_vec` and `orbit_jacobian_second`, with the constants
  `K, ρ, ε₀, K_J, K_D` and `c, C, ε₁` independent of `p`. The proofs for one field take the
  radius and the Lipschitz constants of `F` and `∂ₓF` at `q₀` from
  `ForcedOrbit.exists_lipschitz_ball`, and the Green's-function bound from
  `‖(I − e^{TA₀})⁻¹‖`. The uniform version needs one radius and one constant for all `p ∈ S`
  (a uniform `C⁴` modulus, by compactness) and `sup_{p ∈ S} ‖(I − e^{TA₀(p)})⁻¹‖ < ∞`. With
  them, `orbit_physJ_second` gives one `C_R` for all `p`.
  (2) Tip statements with varying first-order data. `physJ_tip_threshold_unif`,
  `Data.tip_unif` and `Data.monodromy_family` keep `λ`, `M` fixed (hence `A₀`, `A₀'`, `A₁`, `L`,
  `R`) and vary only the second-order harmonics `n`. A family of fields moves
  `A₀(p) = matX F_p q₀(p)`, `A₁(p)` and the modal coordinates `L(p)`, `R(p)`. So
  `Data.monodromy_family` and `slow_roots` must take a compact family of `λ` and `m` as well:
  the generators `W`, `V` are continuous in `λ`, `m` on a fixed resonance set, and the cluster
  separation `d₀` has to hold uniformly.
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
open ForcedOrbit (matX smJV harm fderivWC smA1V n2Coef)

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

/-- **The corrected threshold, physical system, uniform in the second-order damping.**
`Data.tip_threshold_unif` for `physJ` (`physJ_modal`): with second-order harmonics `n(σ₂)`
continuous in `σ₂ ∈ [a, b]` and `Re κ₂(σ₂) = c − σ₂`, there are `C_b`, `ε₀ > 0` such that for
`0 < ε < ε₀`, `σ₂ ∈ [a, b]` with `|c − σ₂| ≥ C_bε` and every remainder `N(σ₂) + εR₃`
(`‖R₃‖ ≤ C_R`) the sign of `x + χx² − 1` decides Floquet stability of `physJ`: the threshold in
`σ₂` is `c + O(ε)`, uniformly on `[a, b]`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_threshold_unif (L : Matrix (Fin 2 ⊕ Z) X ℂ)
    (R : Matrix X (Fin 2 ⊕ Z) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ}
    {lam : Fin 2 ⊕ Z → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (K₂ : Finset β) (f₂ : β → ℤ)
    {n : ℝ → β → Matrix X X ℂ} (hn : ∀ b ∈ K₂, Continuous fun σ₂ => n σ₂ b) {c : ℂ}
    (hc1 : ‖c‖ = 1) (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z))‖ < 1)
    (hdet : (modalPump L R lam A0' A1 ω K₂ f₂ 0).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' A1 ω K₂ f₂ 0).Mhat.toBlocks₁₁.trace.re < 0) {G c₂ a b : ℝ}
    (hG : 0 < G) (hκ : ∀ σ₂ ∈ Icc a b,
      (tipCoeff (modalPump L R lam A0' A1 ω K₂ f₂ 0).Mhat.toBlocks₁₁
        (modalPump L R lam A0' A1 ω K₂ f₂ (n σ₂)).Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∃ Cb ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ σ₂ ∈ Icc a b, Cb * ε ≤ |c₂ - σ₂| →
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n σ₂) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n σ₂) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  obtain ⟨Cb, ε₀, hε₀, h⟩ := (modalPump L R lam A0' A1 ω K₂ f₂ 0).tip_threshold_unif hω hc1 hc
    hrest hdet htr (n := fun σ₂ b => L * n σ₂ b * R)
    (fun b hb => (continuous_const.matrix_mul (hn b hb)).matrix_mul continuous_const) hG hκ
    (‖L‖ * CR * ‖R‖)
  refine ⟨Cb, ε₀, hε₀, fun ε hε hεε σ₂ hσ₂ hband σ hσ => ?_⟩
  obtain ⟨hS, hU⟩ := h ε hε hεε σ₂ hσ₂ hband σ hσ
  refine ⟨fun hx Rm R₃ hRc hRm hR₃ μ v hv hμv => ?_, fun hx Rm R₃ hRc hRm hR₃ => ?_⟩
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ (n σ₂) hRc hRm
      (2 * Real.pi / ω)
    obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
    exact hS hx _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY μ w hw hYw
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ (n σ₂) hRc hRm
      (2 * Real.pi / ω)
    obtain ⟨μ, w, hw, hYw, hμ⟩ := hU hx _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY
    obtain ⟨v, hv, hμv⟩ := (hiff μ).2 ⟨w, hw, hYw⟩
    exact ⟨μ, v, hv, hμv, hμ⟩

/-- **The corrected threshold, physical system, on a compact range avoiding `c`.**
`Data.tip_threshold_compact` for `physJ` (`physJ_modal`): in the setting of
`physJ_tip_threshold_unif` with `c ∉ [a, b]`, one `ε₀ > 0` serves every `σ₂ ∈ [a, b]`. -/
@[tmio T, powerlib_foundation] theorem physJ_tip_threshold_compact (L : Matrix (Fin 2 ⊕ Z) X ℂ)
    (R : Matrix X (Fin 2 ⊕ Z) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ}
    {lam : Fin 2 ⊕ Z → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (K₂ : Finset β) (f₂ : β → ℤ)
    {n : ℝ → β → Matrix X X ℂ} (hn : ∀ b ∈ K₂, Continuous fun σ₂ => n σ₂ b) {c : ℂ}
    (hc1 : ‖c‖ = 1) (hc : ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z))‖ < 1)
    (hdet : (modalPump L R lam A0' A1 ω K₂ f₂ 0).Mhat.toBlocks₁₁.det = 0)
    (htr : (modalPump L R lam A0' A1 ω K₂ f₂ 0).Mhat.toBlocks₁₁.trace.re < 0) {G c₂ a b : ℝ}
    (hG : 0 < G) (hc₂ : c₂ ∉ Icc a b) (hκ : ∀ σ₂ ∈ Icc a b,
      (tipCoeff (modalPump L R lam A0' A1 ω K₂ f₂ 0).Mhat.toBlocks₁₁
        (modalPump L R lam A0' A1 ω K₂ f₂ (n σ₂)).Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ σ₂ ∈ Icc a b,
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n σ₂) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → Matrix X X ℂ), Continuous (Rm ε) →
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ (n σ₂) ω t + (ε : ℂ) • R₃ t) →
        (∀ t, ‖R₃ t‖ ≤ CR) → ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  obtain ⟨ε₀, hε₀, h⟩ := (modalPump L R lam A0' A1 ω K₂ f₂ 0).tip_threshold_compact hω hc1 hc
    hrest hdet htr (n := fun σ₂ b => L * n σ₂ b * R)
    (fun b hb => (continuous_const.matrix_mul (hn b hb)).matrix_mul continuous_const) hG hc₂ hκ
    (‖L‖ * CR * ‖R‖)
  refine ⟨ε₀, hε₀, fun ε hε hεε σ₂ hσ₂ σ hσ => ?_⟩
  obtain ⟨hS, hU⟩ := h ε hε hεε σ₂ hσ₂ σ hσ
  refine ⟨fun hx Rm R₃ hRc hRm hR₃ μ v hv hμv => ?_, fun hx Rm R₃ hRc hRm hR₃ => ?_⟩
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ (n σ₂) hRc hRm
      (2 * Real.pi / ω)
    obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
    exact hS hx _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY μ w hw hYw
  · obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ (n σ₂) hRc hRm
      (2 * Real.pi / ω)
    obtain ⟨μ, w, hw, hYw, hμ⟩ := hU hx _ (fun t _ => modal_norm_le L R (hR₃ t)) Y hY0 hY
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

end OrbitTip

end powerlib.ParametricResonance.SecondOrderAveraging
