import theorem.GridTiedConverter.GFM.VoltageModulation
import theorem.GridTiedConverter.GFM.VoltageModulationSmooth

/-! # The voltage-modulated VSG with a lossless link: forced orbit and Floquet multipliers

End-to-end statements for the nonlinear VSG of `VoltageModulation.Model` (constant EMF `E` behind
a quasi-static lossless reactance `X`) under the grid-voltage modulation
`V(t) = V₀ + ε V̂ cos 2Ωt`, with the state matrix moved by `ε A₀'`. The model's field is written
out in its own parameters (`field`); it is the synchronizing core with the power map
`P(δ, V) = E V sin δ/X` (`field_eq_sfield`), whose partial derivatives at `(δ₀, V₀)` are the core
`core δ₀ V₀` (`Model.partials`). The Hopf point is stated in the model parameters:
`(D/2H) ω_c = Ω²` and `ω₀ω_c P_δ/2H = (D/2H + ω_c)Ω²` with `P_δ = E V₀ cos δ₀/X`. Then
`Core.orbit_smooth_stable` / `orbit_smooth_unstable` give, for all small `ε > 0`, the forced
orbit (unique in the ball of radius `kε`) and the Floquet criterion `|g_V/2| ≶ |λ₁|`, with the
closed-form voltage pump `g_V = gV` of `VoltageModulationFloquet`.

Model boundary.
* `VoltageModulation.Model`: states `(δ, Δω, P_f)`, `δ̇ = ω₀Δω`, `2HΔω̇ = P* − P_f − DΔω`,
  `Ṗ_f = ω_c(EV sin δ/X − P_f)`, `P* = E V₀ sin δ₀/X`; operating point `(δ₀, 0, P*)`; the grid
  angle is constant; no network dynamics, Q–V droop or limits.
* Hopf point of the core (`(D/2H) ω_c = Ω²`, `ω₀ω_c P_δ/2H = (D/2H + ω_c)Ω²`,
  `D/2H + ω_c > 0`), `ω₀ ≠ 0`, `H ≠ 0`, `P_δ ≠ 0`, `V₀ ≠ 0`; drive at `2Ω`; any real `A₀'`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2 (framework, first-order averaging), §3 (VSG core); the voltage
excitation is new.

Results.
* `field`, `field_eq_sfield`, `field_xs` — the model's field, the core with `P = E V sin δ/X`,
  and the operating point.
* `hopf_core` — the Hopf conditions in the model parameters are those of `core δ₀ V₀`.
* `orbit_voltage_stable`, `orbit_voltage_unstable` — the end-to-end Floquet statements for the
  model.

Corrections.
None: an extension.

Family and connection conclusions.
None: static evidence on the voltage-modulated VSG (forced orbit, Floquet multipliers).
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace Model
open Complex Matrix Filter Topology
open powerlib.ParametricResonance.ForcedOrbit (smJ)

variable (p : Model)

/-- The field of the VSG with a lossless link at the setpoint `P*`, states `x = (δ, Δω, P_f)` and
the grid-voltage magnitude `V`: `δ̇ = ω₀Δω`, `Δω̇ = (P* − P_f − DΔω)/(2H)`,
`Ṗ_f = ω_c(EV sin δ/X − P_f)`. -/
def field (Pset : ℝ) (q : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  ![p.ω0 * q.1 1, (Pset - q.1 2 - p.D * q.1 1) / (2 * p.H),
    p.ωc * (p.E * q.2 * Real.sin (q.1 0) / p.X - q.1 2)]

/-- The model's field is the synchronizing core `core δ₀ V₀` with the power map `P`, at every
operating point. -/
@[tmio M, powerlib_domain] theorem field_eq_sfield (δ0 V0 Pset : ℝ) :
    p.field Pset = (p.core δ0 V0).sfield p.P Pset := rfl

/-- The operating point `(δ₀, 0, E V₀ sin δ₀/X)` with `V = V₀` is an equilibrium. -/
@[tmio M, powerlib_domain] theorem field_xs (δ0 V0 : ℝ) :
    p.field (p.P (δ0, V0)) (Core.sxeq p.P δ0 V0, V0) = 0 := by
  rw [p.field_eq_sfield δ0 V0]
  exact Core.sfield_eq_zero _ _ _ _

/-- The Hopf conditions in the model parameters, `(D/2H) ω_c = Ω²` and
`ω₀ω_c (E V₀ cos δ₀/X)/2H = (D/2H + ω_c)Ω²`, are those of the core `core δ₀ V₀`. -/
@[tmio M, powerlib_domain] theorem hopf_core {δ0 V0 Ω : ℝ}
    (hH1 : p.D / (2 * p.H) * p.ωc = Ω ^ 2)
    (hH2 : p.ω0 * p.ωc * (p.E * V0 * Real.cos δ0 / p.X) / (2 * p.H) =
      (p.D / (2 * p.H) + p.ωc) * Ω ^ 2) :
    (p.core δ0 V0).a * (p.core δ0 V0).ωc = (Ω : ℂ) ^ 2 ∧
      (p.core δ0 V0).d0 = ((p.core δ0 V0).a + (p.core δ0 V0).ωc) * (Ω : ℂ) ^ 2 := by
  constructor
  · simp only [Core.a, core]
    exact_mod_cast hH1
  · simp only [Core.a, Core.d0, core]
    exact_mod_cast hH2

/-- The VSG with a lossless link, grid-voltage modulation `V₀ + ε V̂ cos 2Ωt`, end-to-end,
stability: at the Hopf point of the model, `Re λ₁ < 0` and `|g_V/2| < |λ₁|`
(`λ₁ = u A₀' r`, `g_V = gV`) give, for all small `ε > 0`, the forced periodic orbit (unique in
the ball of radius `kε`) with all Floquet multipliers inside the unit circle. -/
@[tmio M, powerlib_domain] theorem orbit_voltage_stable {δ0 V0 Vh Ω : ℝ} (hΩ : 0 < Ω)
    (hω0 : p.ω0 ≠ 0) (hH : p.H ≠ 0) (hd2 : 0 < p.D / (2 * p.H) + p.ωc)
    (hPδ : p.E * V0 * Real.cos δ0 / p.X ≠ 0) (hV0 : V0 ≠ 0)
    (hH1 : p.D / (2 * p.H) * p.ωc = Ω ^ 2)
    (hH2 : p.ω0 * p.ωc * (p.E * V0 * Real.cos δ0 / p.X) / (2 * p.H) =
      (p.D / (2 * p.H) + p.ωc) * Ω ^ 2)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ((p.core δ0 V0).left (Ω * I) ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ (p.core δ0 V0).right (Ω * I))).re < 0)
    (hg : ‖(p.core δ0 V0).gV V0 Ω Vh / 2‖ ^ 2 < ‖(p.core δ0 V0).left (Ω * I) ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ (p.core δ0 V0).right (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (p.field (p.P (δ0, V0)) (Core.sxeq p.P δ0 V0 + y t,
          V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (p.field (p.P (δ0, V0)) (Core.sxeq p.P δ0 V0 + y t,
          V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJ (p.field (p.P (δ0, V0))) (Core.sxeq p.P δ0 V0, V0)
            Vh (2 * Ω) A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v =
            μ • v → ‖μ‖ < 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := p.partials δ0 V0
  obtain ⟨hc1, hc2⟩ := p.hopf_core hH1 hH2
  rw [p.field_eq_sfield δ0 V0]
  exact (p.core δ0 V0).orbit_smooth_stable p.contDiff_P hΩ hω0 hH hd2 hPδ hV0 hc1 hc2 h1 h2 h3
    h4 Vh A0' hs hg

/-- The VSG with a lossless link, grid-voltage modulation, end-to-end, parametric instability:
`|λ₁| < |g_V/2|` makes the forced periodic orbit Floquet unstable for all small `ε > 0`. -/
@[tmio M, powerlib_domain] theorem orbit_voltage_unstable {δ0 V0 Vh Ω : ℝ} (hΩ : 0 < Ω)
    (hω0 : p.ω0 ≠ 0) (hH : p.H ≠ 0) (hd2 : 0 < p.D / (2 * p.H) + p.ωc)
    (hPδ : p.E * V0 * Real.cos δ0 / p.X ≠ 0) (hV0 : V0 ≠ 0)
    (hH1 : p.D / (2 * p.H) * p.ωc = Ω ^ 2)
    (hH2 : p.ω0 * p.ωc * (p.E * V0 * Real.cos δ0 / p.X) / (2 * p.H) =
      (p.D / (2 * p.H) + p.ωc) * Ω ^ 2)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ‖(p.core δ0 V0).left (Ω * I) ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ (p.core δ0 V0).right (Ω * I))‖ ^ 2 <
        ‖(p.core δ0 V0).gV V0 Ω Vh / 2‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (p.field (p.P (δ0, V0)) (Core.sxeq p.P δ0 V0 + y t,
          V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (p.field (p.P (δ0, V0)) (Core.sxeq p.P δ0 V0 + y t,
          V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ (p.field (p.P (δ0, V0)))
          (Core.sxeq p.P δ0 V0, V0) Vh (2 * Ω) A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨h1, h2, h3, h4⟩ := p.partials δ0 V0
  obtain ⟨hc1, hc2⟩ := p.hopf_core hH1 hH2
  rw [p.field_eq_sfield δ0 V0]
  exact (p.core δ0 V0).orbit_smooth_unstable p.contDiff_P hΩ hω0 hH hd2 hPδ hV0 hc1 hc2 h1 h2
    h3 h4 Vh A0' hg

end Model
end VoltageModulation
end powerlib.GFM
