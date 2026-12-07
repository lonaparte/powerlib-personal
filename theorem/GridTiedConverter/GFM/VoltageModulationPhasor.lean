import theorem.GridTiedConverter.GFM.VoltageModulationSmooth
import theorem.ParametricResonance.PortDisturbance

/-! # The GFM synchronizing core under a general grid phasor source

`VoltageModulationSmooth` drives the synchronizing core (general `C³` power map `P(δ, V)`) by the
grid-voltage magnitude alone, and `VoltageModulation` treats magnitude and angle separately. Here
the source is the grid phasor `V∠θ_g` with both channels, `V = V₀ + ε Re{v̂ e^{jω_pt}}`,
`θ_g = ε Re{θ̂ e^{jω_pt}}` with any complex `v̂, θ̂` (any relative phase), through the multi-channel
theorems of `SmoothForcedOrbitVec`. The core under the grid phasor is the grid-phasor model
`PortDisturbance.phasor` of `sfield` with the relative angle along `e_δ` (`psfield`), so the
general source form of `PortDisturbance` (`forced_phasor`, `smA1V_phasor`) applies; only the
closed forms of the core are stated here:
* the relative response: `z_δ = z_V,δ v̂ + z_θ,δ θ̂` with `z_θ,δ = −S(s) θ̂`, `S = 1 − d₀/D(s)`;
* the modulation: the single element `(P_f, δ)` by `ω_c(P_δδ z_δ + P_δV v̂)`
  (`smA1_sfield`);
* the pump: `g = v̂ g_V + θ̂ g_θ`.

Model boundary.
* States `(φ, Δω, P_f)` with the absolute angle `φ`: `φ̇ = ω₀Δω`, `2HΔω̇ = P* − P_f − DΔω`,
  `Ṗ_f = ω_c(P(φ − θ_g, V) − P_f)` (`psfield`); `P` of class `C³`; operating point
  `(δ₀, 0, P(δ₀, V₀))` with `V = V₀`, `θ_g = 0`; the core coefficients are the partial
  derivatives of `P` there.
* Hopf point `aω_c = Ω²`, `d₀ = d₂Ω²`, `d₂ > 0`, drive at `2Ω`, state perturbation `εA₀'`
  (decay and detuning of order `ε`).

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`A₁ = Σ (∂A/∂x_l) z_l + G û`), §3 (VSG core); the
two-channel grid source is new.

Results.
* `psfield` — the model, relative angle along `e_δ = Pi.single 0 1`; with `θ_g = 0` it is
  `sfield` (`PortDisturbance.phasor_mag`).
* `hz_sfield` — the relative forced response `(2jΩ − A₀)(z_V v̂ + z_θ θ̂) = v̂ B_V − 2jΩθ̂ e_δ`
  (`Core.forcedV_eq`, `Core.forcedθ_eq`); the relative angle forced by `θ̂` is `−S(s)θ̂`
  (`Core.forcedθδ_eq`).
* `pump_phasor`, `pump_phasor_flat` — `g = v̂ g_V + θ̂ g_θ`; with `P_δδ = 0` only the magnitude
  channel pumps.
* The end-to-end Floquet statements are those of `VoltageModulationPort`
  (`orbit_chart_stable`, `orbit_chart_unstable`, `orbit_chart_exp_stable`): the grid phasor
  itself is the chart `Φ(w) = (V₀, 0) + w` with `(V̂, θ̂) = w`.

Corrections.
None: an extension.

Family and connection conclusions.
* The GFL counterpart is `GFL.Parametric.GridModulation`: both converters are grid-phasor models
  `PortDisturbance.phasor` of a magnitude-driven field and satisfy the same general source form
  `PortDisturbance.forced_phasor`, `PortDisturbance.smA1V_phasor`; the GFM core modulates one
  element, the GFL converter five.
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace Core
open Complex Matrix Filter Topology
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (ofv matX smDx smM1 harm DxC smA1V smJV
  fderivWC gridSrc)

variable (c : Core)

/-- The synchronizing core under the grid phasor `w = (V, θ_g)`, in the absolute angle `φ`:
`φ̇ = ω₀Δω`, `2HΔω̇ = P* − P_f − DΔω`, `Ṗ_f = ω_c(P(φ − θ_g, V) − P_f)`; the grid-phasor model of
`sfield` with the relative angle along `e_δ`. -/
def psfield (P : ℝ × ℝ → ℝ) (Pset : ℝ) : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ :=
  PortDisturbance.phasor (c.sfield P Pset) (Pi.single 0 1)

/-! ### The relative response to the grid source -/

/-- The relative forced response to the grid source `(v̂, θ̂)` at `2jΩ`:
`(2jΩ − A₀)(z_V v̂ + z_θ θ̂) = v̂ B_V − 2jΩθ̂ e_δ`; in the absolute angle the response is
`z_V v̂ + z_θ θ̂ + θ̂ e_δ` (`PortDisturbance.forced_phasor`). -/
@[tmio M, powerlib_domain] theorem hz_sfield {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 3 P)
    {δ0 V0 Ω : ℝ} (hΩ : Ω ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0)
    (hH1 : c.a * c.ωc = (Ω : ℂ) ^ 2) (hH2 : c.d0 = (c.a + c.ωc) * (Ω : ℂ) ^ 2)
    (hPδ : PDE.dx P (δ0, V0) = c.Pδ) (hPV : fderiv ℝ P (δ0, V0) (0, 1) = c.PV) (v θ : ℂ) :
    (((2 * Ω : ℝ) : ℂ) * I) • (c.forcedV (2 * Ω * I) v + c.forcedθ (2 * Ω * I) θ) -
        (matX (c.sfield P (P (δ0, V0))) (sxeq P δ0 V0, V0)).map (algebraMap ℝ ℂ) *ᵥ
          (c.forcedV (2 * Ω * I) v + c.forcedθ (2 * Ω * I) θ) =
      v • ofv (fderiv ℝ (c.sfield P (P (δ0, V0))) (sxeq P δ0 V0, V0) (0, 1)) -
        ((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv (Pi.single 0 1) := by
  have hcp := c.charP_two_ne hΩ hH1 hH2
  rw [c.fderivW_sfield hP hPV, c.matX_sxeq hP hPδ, A0r_map]
  have h1 := c.forcedV_eq v hω0 hH hcp
  have h2 := c.forcedθ_eq θ hω0 hH hcp
  have he : ![-((2 * Ω * I : ℂ) * θ), 0, 0] = -((2 * Ω * I : ℂ) * θ) • ofv (Pi.single 0 1) := by
    funext i; fin_cases i <;> simp [ofv]
  rw [he, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  push_cast
  rw [Matrix.mulVec_add, smul_add]
  calc (2 * (Ω : ℂ) * I) • c.forcedV (2 * Ω * I) v + (2 * (Ω : ℂ) * I) • c.forcedθ (2 * Ω * I) θ -
        (c.A0 *ᵥ c.forcedV (2 * Ω * I) v + c.A0 *ᵥ c.forcedθ (2 * Ω * I) θ) =
      ((2 * (Ω : ℂ) * I) • c.forcedV (2 * Ω * I) v - c.A0 *ᵥ c.forcedV (2 * Ω * I) v) +
        ((2 * (Ω : ℂ) * I) • c.forcedθ (2 * Ω * I) θ - c.A0 *ᵥ c.forcedθ (2 * Ω * I) θ) := by abel
    _ = _ := by rw [h1, h2]; module

/-- The GFM pump of the source `(v̂, θ̂)`: the single element gives
`g = −(d₀/D'(λ)) (P_δδ z_δ,rel + P_δV v̂)/P_δ`, with `z_δ,rel = z_V,δ v̂ − S θ̂`. -/
@[tmio M, powerlib_domain] theorem pump_phasor (s l0 v θ : ℂ) (hPδ : c.Pδ ≠ 0) :
    Element.pump (c.A1 (c.forcedVδ s v + c.forcedθδ s θ) v) (c.left l0) (c.right l0) =
      v * Element.pump (c.A1 (c.forcedVδ s 1) 1) (c.left l0) (c.right l0) +
        θ * Element.pump (c.A1 (c.forcedθδ s 1) 0) (c.left l0) (c.right l0) := by
  rw [c.pump_eq _ _ _ hPδ, c.pump_eq _ _ _ hPδ, c.pump_eq _ _ _ hPδ]
  simp only [forcedVδ, forcedθδ]
  ring

/-- With a flat power curve at the operating point (`P_δδ = 0`; the lossless link at no load) the
angle channel does not pump: `g = −(d₀/D'(λ)) P_δV v̂/P_δ` whatever the response. -/
@[tmio M, powerlib_domain] theorem pump_phasor_flat (l0 v zδ : ℂ) (hPδ : c.Pδ ≠ 0)
    (h : c.Pδδ = 0) :
    Element.pump (c.A1 zδ v) (c.left l0) (c.right l0) =
      -(c.d0 / c.charD l0) * (c.PδV * v / c.Pδ) := by
  rw [c.pump_eq _ _ _ hPδ, h]
  simp

end Core
end VoltageModulation
end powerlib.GFM
