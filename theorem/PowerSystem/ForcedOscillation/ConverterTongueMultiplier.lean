import theorem.ParametricResonance.TongueRealMultiplier
import theorem.ParametricResonance.CombinationSignature
import theorem.GridTiedConverter.GFL.Parametric.PortModulation
import theorem.GridTiedConverter.GFM.DroopVoltageOrbit

/-! # Converter tongue modes without a multiplier hypothesis: real `μ < −1` and rule P½

`ForcedOscillation.ConverterSignature` (`gfl_tongue_signature`, `droop_tongue_signature`) gives
the half-integer signature of a converter tongue mode under the HYPOTHESIS of a real multiplier
`μ ≤ −1` with a real eigenvector. Here the hypothesis is discharged for the forced orbits of two
converter models inside the 2:1 tongue: `ParametricResonance.TongueRealMultiplier` proves the
real multiplier `μ < −1` along the first-order averaging chain, and
`CombinationSignature.tongue_signature` gives the signature.

Model boundary.
* GFL: the converter of `GFL.Parametric.AngleModulation` (PLL and dc-voltage loop) under a port
  disturbance of any chart `Φ` (`GFL.Parametric.AngleModulation.Params.orbit_gfl_chart_unstable`)
  and under the grid source `(v̂, θ̂)` (`orbit_gfl_chart_unstable` at `Φ = id`; the grid-angle
  source of `ConverterSignature` is `(v̂, θ̂) = (0, 1)`): the DVC mode at a Hopf point of `A₀`,
  detuning and damping `εA₀'`, inside the tongue `|λ₁| < |g/2|`.
* GFM: the two-filter droop core under voltage modulation `V₀ + εV̂ cos 2Ωt`
  (`GFM.VoltageModulation.Droop.orbit_droop_unstable`), at its Hopf point, inside the tongue
  `|λ₁| < |g_V/2|`.
* Statements for all small `ε > 0` along every small periodic solution (the forced orbit, which
  exists); the variational matrix is that of the full nonlinear field (level L0). Records are the
  variational modes; no measured record (Rules §2a).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1, §3.4–§3.5;
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026) (converter-driven
oscillations); the models and sources of `GFL.Parametric.PortModulation` (KTH slides, 2026-11-27)
and `GFM.DroopVoltageOrbit` (report `GFM_five_unified_A0A1_Gamma`, 2026-11-07, §2–§3).

Results.
* `gfl_chart_real_multiplier` — GFL, any chart: the variational matrix along the small orbit is
  continuous and periodic, and its monodromy has a real eigenvalue `μ < −1` with a real
  eigenvector.
* `gfl_grid_tongue_mode` — GFL, grid source: the real tongue mode, its half-integer content, no
  integer content, and every LTI explanation has an eigenvalue on `ρ + i(ℤ + ½)Ω`.
* `droop_voltage_tongue_mode` — the same for the voltage-modulated droop core.

Corrections.
* `ConverterSignature` lists the real multiplier `μ ≤ −1` as a hypothesis "not proved here"; it
  holds (strictly, `μ < −1`) for these converter forced orbits inside the tongue.
-/

noncomputable section
namespace powerlib.ForcedOscillation.ConverterTongueMultiplier

open Complex Matrix Set Filter Topology
open powerlib.Periodic (monodromy transition)
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (harm matX smJV smJ gridSrc reparam linCV)

/-! ## Grid-following converter -/

/-- **GFL under a port disturbance inside the tongue: a real multiplier below `−1`.** Under the
hypotheses of `orbit_gfl_chart_unstable` (Hopf point of the DVC mode, `|λ₁| < |g/2|`), for all
small `ε > 0` the variational matrix along every small periodic solution is continuous and
`π/Ω`-periodic and its monodromy has a real eigenvalue `μ < −1` with a real eigenvector. -/
@[tmio M, powerlib_domain] theorem gfl_chart_real_multiplier
    (p : GFL.Parametric.AngleModulation.Params)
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
        Continuous (fun t => smJV (reparam p.gfield Φ) (p.xs, 0) (harm w (2 * Ω)) A0' ε t
          (y t)) ∧
          Function.Periodic (fun t => smJV (reparam p.gfield Φ) (p.xs, 0) (harm w (2 * Ω)) A0'
            ε t (y t)) (2 * Real.pi / (2 * Ω)) ∧
          ∃ μ : ℝ, μ < -1 ∧ ∃ w' : Fin 4 → ℝ, w' ≠ 0 ∧
            monodromy (fun t => smJV (reparam p.gfield Φ) (p.xs, 0) (harm w (2 * Ω)) A0' ε t
              (y t)) (2 * Real.pi / (2 * Ω)) 0 *ᵥ w' = μ • w' := by
  obtain ⟨hmod, hD2⟩ := p.hopf_modal hsd hΩ hC hki hL hA hB h3 hq
  exact TongueRealMultiplier.orbit_phasor_port_real_multiplier
    (p.contDiffAt_vfield (by simp [GFL.Parametric.AngleModulation.Params.xs]))
    (p.vfield_xs hsd) _ hΦ (by rw [hΦ0]; funext k; fin_cases k <;> simp) hvθ hΩ
    ((p.matX_vfield_xs hsd) ▸ hmod) (p.hz_vfield hsd hD2 v θ) A0'
    (by rw [p.DxC_vfield hsd, p.smM1_vfield hsd]; exact hg)

/-- **GFL under the grid source inside the tongue: the real tongue mode and its signature.**
Under the hypotheses of `orbit_gfl_chart_unstable` at `Φ = id` (grid source
`V = V₀(1 + ε Re{v̂ e^{j2Ωt}})`, `θ_g = θ_{g0} + ε Re{θ̂ e^{j2Ωt}}`, Hopf point of the DVC mode,
`|λ₁| < |g/2|`), for all small `ε > 0` and every small periodic solution `y`: the variational
equation has a real multiplier `μ < −1` with a real eigenvector `w`, the mode `Φ(t, 0)w`
(`ρ = ln(−μ)/T`, `T = π/Ω`) has a nonzero half-integer coefficient of `e^{−ρt}Φ(t, 0)w` over
`[0, 2T]` and no integer one, and every LTI explanation of it (continuous `T`-periodic input,
`e^{ρt}`-bounded state) has an eigenvalue on `ρ + i(ℤ + ½)2Ω`: rule P½ classifies it parametric,
without the multiplier hypothesis of `ConverterSignature.gfl_tongue_signature`. -/
@[tmio M, powerlib_domain] theorem gfl_grid_tongue_mode {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (p : GFL.Parametric.AngleModulation.Params)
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
        ∃ μ : ℝ, μ < -1 ∧ ∃ w : Fin 4 → ℝ, w ≠ 0 ∧
          monodromy (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε t
            (y t)) (2 * Real.pi / (2 * Ω)) 0 *ᵥ w = μ • w ∧
          (∃ (i : Fin 4) (k : ℤ), coeff
            (mul_pos two_pos (div_pos Real.two_pi_pos (mul_pos two_pos hΩ)))
            (fun t => Real.exp (-(Real.log (-μ) / (2 * Real.pi / (2 * Ω)) * t)) *
              (transition (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε
                t (y t)) t 0 *ᵥ w) i) (2 * k + 1) ≠ 0) ∧
          (∀ (i : Fin 4) (m : ℤ), Even m → coeff
            (mul_pos two_pos (div_pos Real.two_pi_pos (mul_pos two_pos hΩ)))
            (fun t => Real.exp (-(Real.log (-μ) / (2 * Real.pi / (2 * Ω)) * t)) *
              (transition (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε
                t (y t)) t 0 *ᵥ w) i) m = 0) ∧
          ∀ (A' : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix (Fin 4) ι ℝ)
            (D : Matrix (Fin 4) κ ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (K : ℝ),
            ContinuousOn u (Ici 0) → (∀ t, 0 ≤ t → u (t + 2 * Real.pi / (2 * Ω)) = u t) →
            (∀ t, 0 ≤ t → HasDerivAt x (A' *ᵥ x t + B *ᵥ u t) t) →
            (∀ t, 0 ≤ t →
              ‖Real.exp (-(Real.log (-μ) / (2 * Real.pi / (2 * Ω)) * t)) • x t‖ ≤ K) →
            (∀ t, 0 ≤ t → transition (fun t => smJV p.gfield (p.xs, 0)
              (harm (gridSrc v θ) (2 * Ω)) A0' ε t (y t)) t 0 *ᵥ w = C *ᵥ x t + D *ᵥ u t) →
            ∃ k : ℤ, (Linear.characteristicMatrix A'
              ((Real.log (-μ) / (2 * Real.pi / (2 * Ω)) : ℝ) +
                (((2 * k + 1) * Real.pi / (2 * Real.pi / (2 * Ω)) : ℝ) : ℂ) * I)).det = 0 := by
  obtain ⟨k, hk, h1, h2⟩ := gfl_chart_real_multiplier p hsd hΩ hC hki hL hA hB h3 hq (Φ := id)
    (w := gridSrc v θ) contDiffAt_id rfl (by rw [fderiv_id]; funext k; simp [linCV]) A0' hg
  refine ⟨k, hk, h1, ?_⟩
  filter_upwards [h2] with ε hε y hy1 hy2 hy3
  obtain ⟨hc, hp, μ, hμ, w, hw0, hw⟩ := hε y hy1 hy2 hy3
  exact ⟨μ, hμ, w, hw0, hw, CombinationSignature.tongue_signature (ι := ι) (κ := κ) hc hp
    (by positivity) hμ.le hw0 hw⟩

/-! ## Grid-forming converter: the two-filter droop core under voltage modulation -/

open GFM.VoltageModulation.Droop in
/-- **The voltage-modulated droop core inside the tongue: the real tongue mode and its
signature.** Under the hypotheses of `GFM.VoltageModulation.Droop.orbit_droop_unstable` (Hopf
point `ω₁ω_m = Ω²`, `m_p ω₁ ω_m P_δ = (ω₁ + ω_m)Ω²`, drive `V₀ + εV̂ cos 2Ωt`,
`|λ₁| < |g_V/2|`), for all small `ε > 0` and every small periodic solution `y`: a real multiplier
`μ < −1` with a real eigenvector `w`, half-integer content of the mode, no integer content, and
every LTI explanation has an eigenvalue on `ρ + i(ℤ + ½)2Ω` (`T = π/Ω`, `ρ = ln(−μ)/T`). -/
@[tmio M, powerlib_domain] theorem droop_voltage_tongue_mode {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (mp ω1 ωm : ℝ) {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 3 P)
    {δ0 V0 Ω Pδ PV Pδδ PδV : ℝ} (hΩ : 0 < Ω) (hmp : mp ≠ 0) (hω1 : ω1 ≠ 0)
    (hd2 : 0 < ω1 + ωm) (hPδ0 : Pδ ≠ 0) (hV0 : V0 ≠ 0) (hH1 : ω1 * ωm = Ω ^ 2)
    (hH2 : mp * ω1 * ωm * Pδ = (ω1 + ωm) * Ω ^ 2) (hPδ : PDE.dx P (δ0, V0) = Pδ)
    (hPV : fderiv ℝ P (δ0, V0) (0, 1) = PV) (hPδδ : fderiv ℝ (PDE.dx P) (δ0, V0) (1, 0) = Pδδ)
    (hPδV : fderiv ℝ (PDE.dx P) (δ0, V0) (0, 1) = PδV) (Vh : ℝ) (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ‖dleft mp ω1 ωm Pδ PV Pδδ PδV Ω ⬝ᵥ
        (A0'.map (algebraMap ℝ ℂ) *ᵥ dright mp ω1 ωm Pδ PV Pδδ PδV Ω)‖ ^ 2 <
      ‖(core mp ω1 ωm Pδ PV Pδδ PδV).gV V0 Ω Vh / 2‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (dfield mp ω1 ωm P (P (δ0, V0)) (dxeq P δ0 V0 + y t,
          V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (dfield mp ω1 ωm P (P (δ0, V0)) (dxeq P δ0 V0 + y t,
          V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) →
        ∃ μ : ℝ, μ < -1 ∧ ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
          monodromy (fun t => smJ (dfield mp ω1 ωm P (P (δ0, V0))) (dxeq P δ0 V0, V0) Vh
            (2 * Ω) A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) 0 *ᵥ w = μ • w ∧
          (∃ (i : Fin 3) (k : ℤ), coeff
            (mul_pos two_pos (div_pos Real.two_pi_pos (mul_pos two_pos hΩ)))
            (fun t => Real.exp (-(Real.log (-μ) / (2 * Real.pi / (2 * Ω)) * t)) *
              (transition (fun t => smJ (dfield mp ω1 ωm P (P (δ0, V0))) (dxeq P δ0 V0, V0) Vh
                (2 * Ω) A0' ε t (y t)) t 0 *ᵥ w) i) (2 * k + 1) ≠ 0) ∧
          (∀ (i : Fin 3) (m : ℤ), Even m → coeff
            (mul_pos two_pos (div_pos Real.two_pi_pos (mul_pos two_pos hΩ)))
            (fun t => Real.exp (-(Real.log (-μ) / (2 * Real.pi / (2 * Ω)) * t)) *
              (transition (fun t => smJ (dfield mp ω1 ωm P (P (δ0, V0))) (dxeq P δ0 V0, V0) Vh
                (2 * Ω) A0' ε t (y t)) t 0 *ᵥ w) i) m = 0) ∧
          ∀ (A' : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix (Fin 3) ι ℝ)
            (D : Matrix (Fin 3) κ ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (K : ℝ),
            ContinuousOn u (Ici 0) → (∀ t, 0 ≤ t → u (t + 2 * Real.pi / (2 * Ω)) = u t) →
            (∀ t, 0 ≤ t → HasDerivAt x (A' *ᵥ x t + B *ᵥ u t) t) →
            (∀ t, 0 ≤ t →
              ‖Real.exp (-(Real.log (-μ) / (2 * Real.pi / (2 * Ω)) * t)) • x t‖ ≤ K) →
            (∀ t, 0 ≤ t → transition (fun t => smJ (dfield mp ω1 ωm P (P (δ0, V0)))
              (dxeq P δ0 V0, V0) Vh (2 * Ω) A0' ε t (y t)) t 0 *ᵥ w = C *ᵥ x t + D *ᵥ u t) →
            ∃ k : ℤ, (Linear.characteristicMatrix A'
              ((Real.log (-μ) / (2 * Real.pi / (2 * Ω)) : ℝ) +
                (((2 * k + 1) * Real.pi / (2 * Real.pi / (2 * Ω)) : ℝ) : ℂ) * I)).det = 0 := by
  obtain ⟨hd2c, hr, hu, hur, hr3, hu3, hur3, hz, hp⟩ := droop_data mp ω1 ωm hP hΩ hmp hω1 hd2
    hPδ0 hV0 hH1 hH2 hPδ hPV hPδδ hPδV Vh
  obtain ⟨k, hk, h1, h2⟩ := TongueRealMultiplier.smooth_orbit_real_multiplier
    (contDiff_dfield mp ω1 ωm hP _).contDiffAt (dfield_eq_zero mp ω1 ωm P δ0 V0) hΩ
    (BlockAveraging.stable_modal_three hΩ.ne' (neg_neg_of_pos hd2c) hr hu hur
      hr3 hu3 hur3 (by positivity)) hz A0' (by rw [hp]; exact hg)
  refine ⟨k, hk, h1, ?_⟩
  filter_upwards [h2] with ε hε y hy1 hy2 hy3
  obtain ⟨hc, hpe, μ, hμ, w, hw0, hw⟩ := hε y hy1 hy2 hy3
  exact ⟨μ, hμ, w, hw0, hw, CombinationSignature.tongue_signature (ι := ι) (κ := κ) hc hpe
    (by positivity) hμ.le hw0 hw⟩

end powerlib.ForcedOscillation.ConverterTongueMultiplier
