import theorem.GridTiedConverter.GFM.VoltageModulationPhasor

/-! # The GFM synchronizing core under port disturbances: voltage, current and power

A disturbance is an external source at the grid port (`ParametricResonance.PortDisturbance`): the
grid-voltage magnitude and angle, and either the magnitude and angle of an injected current (VI
chart) or the injected active and reactive power (PQV chart). The synchronizing core
(`VoltageModulation.Core`, general `C³` power map `P(δ, V)` of the Thevenin source) is driven by
a chart `Φ` of the magnitude and the angle of the Thevenin source at the port
(`reparam psfield Φ`); the end-to-end theorems are the Core instances of
`PortDisturbance.orbit_phasor_port_stable`, `_unstable` and `_exp_stable` with the three-state
modal coordinates `BlockAveraging.stable_modal_three`, as for the other
GFM models in `VoltageModulationPortVariants`. For a chart with Thevenin amplitudes `(V̂, θ̂)`:
* the relative angle `z_δ = z_V,δ V̂ − S(s) θ̂`;
* the single modulated element `(P_f, δ)`: `ω_c(P_δδ z_δ + P_δV V̂)`;
* the pump `g = V̂ g_V + θ̂ g_θ` (`pump_phasor`).

For the VI chart of a port `pt` with the Thevenin magnitude `pt.V0 = V₀`,
`obtain ⟨hΦ, hΦ0, hvθ⟩ := pt.chartAbs hN hV ŵ` (`PortDisturbance.Port.chartAbs`) gives the chart
hypotheses of `orbit_chart_stable` with `(V̂, θ̂) = (V₀ pt.effV ŵ, pt.effθ ŵ)`; for the PQV chart
`PortDisturbance.PQVPort.chartAbs` does the same.

Model boundary.
* `VoltageModulation.Core` with `P` the power for the Thevenin source behind the port impedance
  (with the power measured at the converter port this holds by `PortDisturbance.port_thevenin`);
  a chart `Φ` of class `C³` at `0` with `Φ(0) = (V₀, 0)` (magnitude and angle of the Thevenin
  source, `PortDisturbance.thPolarAbs`); Hopf point as in `VoltageModulationPhasor`, decay and
  detuning `εA₀'` of order `ε`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2.1–§2.2, §3 (VSG core); the
port disturbances are new.

Results.
* `orbit_chart_stable`, `orbit_chart_unstable`, `orbit_chart_exp_stable` — end-to-end Floquet
  statements and exponential stability for every chart.

Corrections.
None: an extension.

Family and connection conclusions.
* The GFL counterpart is `GFL.Parametric.PortModulation`; the other GFM models are in
  `GFM.VoltageModulationPortVariants`.
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace Core
open Complex Matrix Filter Topology
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX harm smJV gridSrc reparam linCV)

variable (c : Core)
variable {P : ℝ × ℝ → ℝ} {δ0 V0 : ℝ} {W : Type*} [Fintype W] {Φ : (W → ℝ) → Fin 2 → ℝ}

/-- The GFM synchronizing core under a port disturbance `ŵ` of any chart `Φ` with Thevenin
amplitudes `(V̂, θ̂)`, end-to-end, stability: at the Hopf point, `Re λ₁ < 0` and `|g/2| < |λ₁|`
with `g = l A₁(z_V,δ V̂ + z_θ,δ θ̂, V̂) r̄` give for all small `ε > 0` the forced orbit with all
Floquet multipliers inside the unit circle. -/
@[tmio M, powerlib_domain] theorem orbit_chart_stable (hP : ContDiff ℝ 3 P) {Ω : ℝ} (hΩ : 0 < Ω)
    (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hd2 : 0 < c.d2) (hH1 : c.a * c.ωc = (Ω : ℂ) ^ 2)
    (hH2 : c.d0 = (c.a + c.ωc) * (Ω : ℂ) ^ 2) (hPδ : Pd P (δ0, V0) = c.Pδ)
    (hPV : fderiv ℝ P (δ0, V0) (0, 1) = c.PV) (hPδδ : fderiv ℝ (Pd P) (δ0, V0) (1, 0) = c.Pδδ)
    (hPδV : fderiv ℝ (Pd P) (δ0, V0) (0, 1) = c.PδV) (hΦ : ContDiffAt ℝ 3 Φ 0)
    (hΦ0 : Φ 0 = ![V0, 0]) {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (c.left (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ c.right (Ω * I))).re < 0)
    (hg : ‖Element.pump (c.A1 (c.forcedVδ (2 * Ω * I) v + c.forcedθδ (2 * Ω * I) θ) v)
        (c.left (Ω * I)) (c.right (Ω * I)) / 2‖ ^ 2 <
      ‖c.left (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ c.right (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (reparam (c.psfield P (P (δ0, V0))) Φ
          ((sxeq P δ0 V0, (0 : W → ℝ)).1 + y t, (sxeq P δ0 V0, (0 : W → ℝ)).2 +
            ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (reparam (c.psfield P (P (δ0, V0))) Φ
          ((sxeq P δ0 V0, (0 : W → ℝ)).1 + y t, (sxeq P δ0 V0, (0 : W → ℝ)).2 +
            ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (u : Fin 3 → ℂ), u ≠ 0 →
          (Periodic.monodromy (fun t => smJV (reparam (c.psfield P (P (δ0, V0))) Φ)
            (sxeq P δ0 V0, 0) (harm w (2 * Ω)) A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) 0).map
            (algebraMap ℝ ℂ) *ᵥ u = μ • u → ‖μ‖ < 1 := by
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := c.hopf_eigendata hΩ.ne' hω0 hH hH1 hH2
  have hm : matX (c.sfield P (P (δ0, V0))) (sxeq P δ0 V0, V0) = c.A0r := by
    rw [c.matX_sfield hP, c.sjac_eq hPδ]
  rw [← hm] at hr hu hr3 hu3
  rw [Element.pump] at hg
  exact PortDisturbance.orbit_phasor_port_stable (c.contDiff_sfield hP _).contDiffAt
    (c.sfield_eq_zero P δ0 V0) eδ hΦ hΦ0 hvθ hΩ
    (BlockAveraging.stable_modal_three hΩ.ne' (neg_neg_of_pos hd2) hr hu hur hr3 hu3 hur3
      (by positivity))
    (c.hz_sfield hP hΩ.ne' hω0 hH hH1 hH2 hPδ hPV v θ) A0' hs
    (by rw [c.smA1_sfield hP hPδδ hPδV]; exact hg)

/-- The GFM synchronizing core under a chart disturbance, end-to-end, parametric instability:
`|λ₁| < |g/2|`. -/
@[tmio M, powerlib_domain] theorem orbit_chart_unstable (hP : ContDiff ℝ 3 P) {Ω : ℝ}
    (hΩ : 0 < Ω) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hd2 : 0 < c.d2)
    (hH1 : c.a * c.ωc = (Ω : ℂ) ^ 2) (hH2 : c.d0 = (c.a + c.ωc) * (Ω : ℂ) ^ 2)
    (hPδ : Pd P (δ0, V0) = c.Pδ) (hPV : fderiv ℝ P (δ0, V0) (0, 1) = c.PV)
    (hPδδ : fderiv ℝ (Pd P) (δ0, V0) (1, 0) = c.Pδδ)
    (hPδV : fderiv ℝ (Pd P) (δ0, V0) (0, 1) = c.PδV) (hΦ : ContDiffAt ℝ 3 Φ 0)
    (hΦ0 : Φ 0 = ![V0, 0]) {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ‖c.left (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ c.right (Ω * I))‖ ^ 2 <
      ‖Element.pump (c.A1 (c.forcedVδ (2 * Ω * I) v + c.forcedθδ (2 * Ω * I) θ) v)
        (c.left (Ω * I)) (c.right (Ω * I)) / 2‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (reparam (c.psfield P (P (δ0, V0))) Φ
          ((sxeq P δ0 V0, (0 : W → ℝ)).1 + y t, (sxeq P δ0 V0, (0 : W → ℝ)).2 +
            ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (reparam (c.psfield P (P (δ0, V0))) Φ
          ((sxeq P δ0 V0, (0 : W → ℝ)).1 + y t, (sxeq P δ0 V0, (0 : W → ℝ)).2 +
            ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJV (reparam (c.psfield P (P (δ0, V0))) Φ)
          (sxeq P δ0 V0, 0) (harm w (2 * Ω)) A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := c.hopf_eigendata hΩ.ne' hω0 hH hH1 hH2
  have hm : matX (c.sfield P (P (δ0, V0))) (sxeq P δ0 V0, V0) = c.A0r := by
    rw [c.matX_sfield hP, c.sjac_eq hPδ]
  rw [← hm] at hr hu hr3 hu3
  rw [Element.pump] at hg
  exact PortDisturbance.orbit_phasor_port_unstable (c.contDiff_sfield hP _).contDiffAt
    (c.sfield_eq_zero P δ0 V0) eδ hΦ hΦ0 hvθ hΩ
    (BlockAveraging.stable_modal_three hΩ.ne' (neg_neg_of_pos hd2) hr hu hur hr3 hu3 hur3
      (by positivity))
    (c.hz_sfield hP hΩ.ne' hω0 hH hH1 hH2 hPδ hPV v θ) A0'
    (by rw [c.smA1_sfield hP hPδδ hPδV]; exact hg)

/-- The GFM synchronizing core under a chart disturbance, end-to-end with orbital stability. -/
@[tmio M, powerlib_domain] theorem orbit_chart_exp_stable (hP : ContDiff ℝ 3 P) {Ω : ℝ}
    (hΩ : 0 < Ω) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hd2 : 0 < c.d2)
    (hH1 : c.a * c.ωc = (Ω : ℂ) ^ 2) (hH2 : c.d0 = (c.a + c.ωc) * (Ω : ℂ) ^ 2)
    (hPδ : Pd P (δ0, V0) = c.Pδ) (hPV : fderiv ℝ P (δ0, V0) (0, 1) = c.PV)
    (hPδδ : fderiv ℝ (Pd P) (δ0, V0) (1, 0) = c.Pδδ)
    (hPδV : fderiv ℝ (Pd P) (δ0, V0) (0, 1) = c.PδV) (hΦ : ContDiffAt ℝ 3 Φ 0)
    (hΦ0 : Φ 0 = ![V0, 0]) {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (c.left (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ c.right (Ω * I))).re < 0)
    (hg : ‖Element.pump (c.A1 (c.forcedVδ (2 * Ω * I) v + c.forcedθδ (2 * Ω * I) θ) v)
        (c.left (Ω * I)) (c.right (Ω * I)) / 2‖ ^ 2 <
      ‖c.left (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ c.right (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
      (∀ t, HasDerivAt y (reparam (c.psfield P (P (δ0, V0))) Φ
        ((sxeq P δ0 V0, (0 : W → ℝ)).1 + y t, (sxeq P δ0 V0, (0 : W → ℝ)).2 +
          ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
        IsIntegralCurveOn x (fun t a => reparam (c.psfield P (P (δ0, V0))) Φ
          ((sxeq P δ0 V0, (0 : W → ℝ)).1 + a, (sxeq P δ0 V0, (0 : W → ℝ)).2 +
            ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ a)) (Set.Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := c.hopf_eigendata hΩ.ne' hω0 hH hH1 hH2
  have hm : matX (c.sfield P (P (δ0, V0))) (sxeq P δ0 V0, V0) = c.A0r := by
    rw [c.matX_sfield hP, c.sjac_eq hPδ]
  rw [← hm] at hr hu hr3 hu3
  rw [Element.pump] at hg
  exact PortDisturbance.orbit_phasor_port_exp_stable (c.contDiff_sfield hP _).contDiffAt
    (c.sfield_eq_zero P δ0 V0) eδ hΦ hΦ0 hvθ hΩ
    (BlockAveraging.stable_modal_three hΩ.ne' (neg_neg_of_pos hd2) hr hu hur hr3 hu3 hur3
      (by positivity))
    (c.hz_sfield hP hΩ.ne' hω0 hH hH1 hH2 hPδ hPV v θ) A0' hs
    (by rw [c.smA1_sfield hP hPδδ hPδV]; exact hg)

end Core
end VoltageModulation
end powerlib.GFM
