import theorem.GridTiedConverter.GFL.Parametric.GridModulation

/-! # GFL converter under port disturbances: voltage, current and power, magnitude and angle

A disturbance is an external source at the grid port (`ParametricResonance.PortDisturbance`): the
grid-voltage magnitude and angle behind `jX_g`, and either the magnitude and angle of a current
injected at the PCC (VI chart) or the active and reactive power injected at the PCC (PQV chart).
The PLL and the dc-link power see the network only through the PCC voltage, i.e. through the
Thevenin source `e` at the PCC; the field is the field `gfield` of `GridModulation` driven by a
chart `Φ`, the relative magnitude and the angle of `e` (`reparam gfield Φ`). Since `gfield` is the
grid-phasor model of `vfield`, the end-to-end theorems are the GFL instances of
`PortDisturbance.orbit_phasor_port_stable`, `_unstable` and `_exp_stable`. For a chart with
Thevenin amplitudes `(v̂, θ̂)`:
* the forced response `z = v̂ z_V + θ̂ (z⁽¹⁾ + e₁)`;
* `A₁ = A₁^{(θ)}(v̂ z_V + θ̂ z⁽¹⁾) + v̂ A₀^{(V)}` on the five modulated elements;
* the pump `g = v̂ g_V + θ̂ g_θ`.

The grid source itself is the chart `Φ = id` (`orbit_gfl_grid_stable`). For the VI chart of a
port `pt` with `Z_g = jX_g` and the Thevenin magnitude `pt.V0 = V₀` of the model,
`obtain ⟨hΦ, hΦ0, hvθ⟩ := pt.chart hN hV ŵ` (`PortDisturbance.Port.chart`) gives the chart
hypotheses of `orbit_gfl_chart_stable` with `(v̂, θ̂) = (pt.effV ŵ, pt.effθ ŵ)`; for the PQV chart
`PortDisturbance.PQVPort.chart` does the same.

Model boundary.
* The GFL model of `AngleModulation`/`GridModulation`; a chart `Φ` of class `C³` at `0` with
  `Φ(0) = 0` (relative magnitude and angle of the Thevenin source, `PortDisturbance.thPolar`).
* The end-to-end statements at the Hopf point of the DVC mode with the decay and detuning `εA₀'`
  of order `ε`, as in `AngleModulationHopf`; the modal coordinates are those of
  `ForcedOrbit.stable_modal_of_hurwitz`.

Source: slides "Hidden Instability of Grid-Following Converters Under Small Grid Angle
Variations" (KTH, 2026-11-27) (model); the port disturbances are new, in the form of technical
report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2.1.

Results.
* `orbit_gfl_chart_stable`, `orbit_gfl_chart_unstable`, `orbit_gfl_chart_exp_stable` —
  end-to-end Floquet statements and exponential stability for every chart.
* `orbit_gfl_grid_stable`, `orbit_gfl_grid_unstable`, `orbit_gfl_grid_exp_stable` — the general
  grid source `V = V₀(1 + ε Re{v̂ e^{j2Ωt}})`, `θ_g = θ_{g0} + ε Re{θ̂ e^{j2Ωt}}` (`Φ = id`).

Corrections.
None: an extension.

Family and connection conclusions.
* The GFM counterparts are `GFM.VoltageModulationPort` (synchronizing core) and
  `GFM.VoltageModulationPortVariants`: the same charts and Thevenin amplitudes; the GFL converter
  modulates five elements, the GFM synchronizing core one.
-/

noncomputable section
namespace powerlib.GFL.Parametric.AngleModulation
open Complex Matrix Filter Topology
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (harm matX smJV gridSrc reparam linCV)
open scoped Matrix.Norms.Operator

namespace Params
variable (p : Params)

/-- The GFL converter under a port disturbance `ŵ` of any chart `Φ` with Thevenin amplitudes
`(v̂, θ̂)` (voltage or current magnitude and angle, active and reactive power), end-to-end,
stability: at the Hopf point of `A₀`, `Re λ₁ < 0` and `|g/2| < |λ₁|` with
`g = l [A₁^{(θ)}(v̂ z_V + θ̂ z⁽¹⁾) + v̂ A₀^{(V)}] r̄` give for all small `ε > 0` the forced orbit
with all Floquet multipliers inside the unit circle. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_chart_stable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    {W : Type*} [Fintype W] {Φ : (W → ℝ) → Fin 2 → ℝ} (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = 0)
    {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ)
    (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : (p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))).re < 0)
    (hg : ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I))) / 2‖ ^ 2 <
      ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (reparam p.gfield Φ ((p.xs, (0 : W → ℝ)).1 + y t,
          (p.xs, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (reparam p.gfield Φ ((p.xs, (0 : W → ℝ)).1 + y t,
          (p.xs, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (u : Fin 4 → ℂ), u ≠ 0 →
          (Periodic.monodromy (fun t => smJV (reparam p.gfield Φ) (p.xs, 0) (harm w (2 * Ω)) A0' ε t
            (y t)) (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ u = μ • u → ‖μ‖ < 1 := by
  obtain ⟨hr, hu, hur, hsimple, hstab⟩ := p.gspectral hC hΩ.ne' hki hL hA hB h3 hq
  obtain ⟨-, -, hD2⟩ := p.ghopf_facts hΩ.ne' hA hB h3
  obtain ⟨Pm, Qm, As, hPQ, hQP, hA0, hLm, hRm, hsrs⟩ :=
    ParametricResonance.ForcedOrbit.stable_modal_of_hurwitz (n := 4) (m := 2) rfl hΩ.ne' hr hu hur
      hsimple hstab (T := 2 * Real.pi / (2 * Ω)) (by positivity)
  have hA0' : Qm * matX p.vfield (p.xs, 0) * Pm =
      Matrix.fromBlocks (Transform.complexSymm 0 (2 * Ω / 2)) 0 0 As := by
    rw [p.matX_vfield_xs hsd, hA0, mul_div_cancel_left₀ Ω two_ne_zero]
  exact PortDisturbance.orbit_phasor_port_stable (p.contDiffAt_vfield (by simp [xs]))
    (p.vfield_xs hsd) e0 hΦ (by rw [hΦ0]; funext k; fin_cases k <;> simp) hvθ
    (by positivity : (0 : ℝ) < 2 * Ω) hPQ hQP As hA0' hsrs (p.hz_vfield hsd hD2 v θ) A0'
    (by rw [hLm, hRm]; exact hs) (by rw [hLm, hRm, p.DxC_vfield hsd, p.smM1_vfield hsd]; exact hg)

/-- The GFL converter under a chart disturbance, end-to-end, parametric instability:
`|λ₁| < |g/2|`. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_chart_unstable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    {W : Type*} [Fintype W] {Φ : (W → ℝ) → Fin 2 → ℝ} (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = 0)
    {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ)
    (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖ ^ 2 <
      ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I))) / 2‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (reparam p.gfield Φ ((p.xs, (0 : W → ℝ)).1 + y t,
          (p.xs, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (reparam p.gfield Φ ((p.xs, (0 : W → ℝ)).1 + y t,
          (p.xs, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable
          (fun t => smJV (reparam p.gfield Φ) (p.xs, 0) (harm w (2 * Ω)) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨hr, hu, hur, hsimple, hstab⟩ := p.gspectral hC hΩ.ne' hki hL hA hB h3 hq
  obtain ⟨-, -, hD2⟩ := p.ghopf_facts hΩ.ne' hA hB h3
  obtain ⟨Pm, Qm, As, hPQ, hQP, hA0, hLm, hRm, hsrs⟩ :=
    ParametricResonance.ForcedOrbit.stable_modal_of_hurwitz (n := 4) (m := 2) rfl hΩ.ne' hr hu hur
      hsimple hstab (T := 2 * Real.pi / (2 * Ω)) (by positivity)
  have hA0' : Qm * matX p.vfield (p.xs, 0) * Pm =
      Matrix.fromBlocks (Transform.complexSymm 0 (2 * Ω / 2)) 0 0 As := by
    rw [p.matX_vfield_xs hsd, hA0, mul_div_cancel_left₀ Ω two_ne_zero]
  exact PortDisturbance.orbit_phasor_port_unstable (p.contDiffAt_vfield (by simp [xs]))
    (p.vfield_xs hsd) e0 hΦ (by rw [hΦ0]; funext k; fin_cases k <;> simp) hvθ
    (by positivity : (0 : ℝ) < 2 * Ω) hPQ hQP As hA0' hsrs (p.hz_vfield hsd hD2 v θ) A0'
    (by rw [hLm, hRm, p.DxC_vfield hsd, p.smM1_vfield hsd]; exact hg)

/-- The GFL converter under a chart disturbance, end-to-end with orbital stability: in the
stable case the forced orbit is locally exponentially stable. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_chart_exp_stable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    {W : Type*} [Fintype W] {Φ : (W → ℝ) → Fin 2 → ℝ} (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = 0)
    {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ)
    (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : (p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))).re < 0)
    (hg : ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I))) / 2‖ ^ 2 <
      ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
      (∀ t, HasDerivAt y (reparam p.gfield Φ ((p.xs, (0 : W → ℝ)).1 + y t,
        (p.xs, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 4 → ℝ),
        IsIntegralCurveOn x (fun t a => reparam p.gfield Φ ((p.xs, (0 : W → ℝ)).1 + a,
          (p.xs, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ a)) (Set.Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨hr, hu, hur, hsimple, hstab⟩ := p.gspectral hC hΩ.ne' hki hL hA hB h3 hq
  obtain ⟨-, -, hD2⟩ := p.ghopf_facts hΩ.ne' hA hB h3
  obtain ⟨Pm, Qm, As, hPQ, hQP, hA0, hLm, hRm, hsrs⟩ :=
    ParametricResonance.ForcedOrbit.stable_modal_of_hurwitz (n := 4) (m := 2) rfl hΩ.ne' hr hu hur
      hsimple hstab (T := 2 * Real.pi / (2 * Ω)) (by positivity)
  have hA0' : Qm * matX p.vfield (p.xs, 0) * Pm =
      Matrix.fromBlocks (Transform.complexSymm 0 (2 * Ω / 2)) 0 0 As := by
    rw [p.matX_vfield_xs hsd, hA0, mul_div_cancel_left₀ Ω two_ne_zero]
  exact PortDisturbance.orbit_phasor_port_exp_stable (p.contDiffAt_vfield (by simp [xs]))
    (p.vfield_xs hsd) e0 hΦ (by rw [hΦ0]; funext k; fin_cases k <;> simp) hvθ
    (by positivity : (0 : ℝ) < 2 * Ω) hPQ hQP As hA0' hsrs (p.hz_vfield hsd hD2 v θ) A0'
    (by rw [hLm, hRm]; exact hs) (by rw [hLm, hRm, p.DxC_vfield hsd, p.smM1_vfield hsd]; exact hg)

/-! ### The grid source: the chart `Φ = id` -/

/-- The GFL converter under the grid source `V = V₀(1 + ε Re{v̂ e^{j2Ωt}})`,
`θ_g = θ_{g0} + ε Re{θ̂ e^{j2Ωt}}` (any complex `v̂, θ̂`), end-to-end, stability. At a Hopf point of
`A₀`, with the damping and detuning `εA₀'`, `Re λ₁ < 0` and `|g/2| < |λ₁|`
(`g = l [A₁^{(θ)}(v̂ z_V + θ̂ z⁽¹⁾) + v̂ A₀^{(V)}] r̄` at `2jΩ`) give, for all small `ε > 0`, the
forced orbit with all Floquet multipliers inside the unit circle. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_grid_stable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    (v θ : ℂ) (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : (p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))).re < 0)
    (hg : ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I))) / 2‖ ^ 2 <
      ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (w : Fin 4 → ℂ), w ≠ 0 →
          (Periodic.monodromy (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε t
            (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ w = μ • w → ‖μ‖ < 1 :=
  p.orbit_gfl_chart_stable hsd hΩ hC hki hL hA hB h3 hq (Φ := id) contDiffAt_id rfl
    (by rw [fderiv_id]; funext k; simp [linCV]) A0' hs hg

/-- The GFL converter under the grid source `(v̂, θ̂)`, end-to-end, parametric instability:
`|λ₁| < |g/2|`. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_grid_unstable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    (v θ : ℂ) (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖ ^ 2 <
      ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I))) / 2‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable
          (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) :=
  p.orbit_gfl_chart_unstable hsd hΩ hC hki hL hA hB h3 hq (Φ := id) contDiffAt_id rfl
    (by rw [fderiv_id]; funext k; simp [linCV]) A0' hg

/-- The GFL converter under the grid source `(v̂, θ̂)`, end-to-end with orbital stability: in the
stable case the forced orbit is locally exponentially stable for the nonlinear driven system. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_grid_exp_stable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    (v θ : ℂ) (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : (p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))).re < 0)
    (hg : ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I))) / 2‖ ^ 2 <
      ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
      (∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
        ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 4 → ℝ),
        IsIntegralCurveOn x (fun t w => p.gfield ((p.xs, 0).1 + w, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ w)) (Set.Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ :=
  p.orbit_gfl_chart_exp_stable hsd hΩ hC hki hL hA hB h3 hq (Φ := id) contDiffAt_id rfl
    (by rw [fderiv_id]; funext k; simp [linCV]) A0' hs hg

end Params
end powerlib.GFL.Parametric.AngleModulation
