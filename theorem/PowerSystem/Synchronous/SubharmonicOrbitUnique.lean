import theorem.PowerSystem.Synchronous.SubharmonicOrbit

/-! # Uniqueness of the subharmonic swing orbit in its tube

`theorem/PowerSystem/Synchronous/SubharmonicOrbit.lean` gives, for every nondegenerate
phase-locked state `w*` of the averaged amplitude equation, the periodic solution of the cut-off
scaled model, unique near the locked state (`SubharmonicOrbit.scaled_orbit_unique`, Bogoliubov's
second theorem `Averaging.exists_periodic_orbit`). Here it is transferred to TR-110's swing model:
a `2π/ν`-periodic swing solution `δ_ε(t) = √ε Re(w* e^{jνt}) + O(ε^{3/2})`, the only
`2π/ν`-periodic solution of the swing model whose phase-plane point stays in the tube of radius
`√ε r₀` around `√ε w* e^{jνt}`.

Model boundary.
* The swing model of `SubharmonicOrbit`: one generator, TR-110's swing equation (3-8) with
  `P_e = K_s(t) sin δ + K_d Δω`, `K_s(t) = K_s(1 + ε cos 2νt)`, `P_m = 0`, `Params.Pos`, state
  `(δ, δ̇)`, continuous time, in the weakly nonlinear scaling `2ξω_n = εb`, `ω_n² = ν² − εd`.
* The tube is measured in the phase-plane norm `‖vdp ν t δ δ̇ − √ε w*‖ =
  |δ − jδ̇/ν − √ε w* e^{jνt}|` of the van der Pol amplitude, for all `t`; the radius `√ε r₀`
  (`r₀ > 0` depending on `b, d, ν, w*` only) is of the order of the amplitude. Periodic solutions
  of other periods are not considered; all `2π/ν`-periodic solutions starting in a phase-plane
  disc of radius `√ε R` (any `R`) are classified in
  `theorem/PowerSystem/Synchronous/SubharmonicClassification.lean`
  (`SubharmonicOrbit.subharmonic_classification`).
* Excluded as in `SubharmonicOrbit`: a loaded operating point (its uniqueness is
  `LoadedSubharmonicOrbit.loaded_orbit_unique`), AVR/PSS, network and multi-machine
  dynamics, a modulation of `K_d`.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.3, eqs. (3-8)–(3-11);
Bogoliubov–Mitropolsky, *Asymptotic Methods in the Theory of Non-Linear Oscillations* (the second
theorem of Bogoliubov, uniqueness of the periodic solution near a hyperbolic equilibrium of the
averaged system, `Averaging.exists_periodic_orbit`); the scaled swing model
`SubharmonicOrbit.hasDerivAt_scaled_limit`, `SubharmonicOrbit.swing_orbit_of_real`,
`SubharmonicOrbit.scaled_orbit_unique`.

Results.
* `subharmonic_orbit_unique` — **the sustained subharmonic oscillation, unique in its tube**: the
  `2π/ν`-periodic swing solution `(δ_ε, δ̇_ε)` with `|δ_ε − √ε Re(w* e^{jνt})| ≤ C ε √ε` stays in
  the tube of radius `√ε r₀`, and every `2π/ν`-periodic swing solution that stays in this tube is
  `(δ_ε, δ̇_ε)`.
-/

noncomputable section
namespace powerlib.Synchronous.SubharmonicOrbit

open Complex Set Filter Topology
open powerlib.Synchronous.OscillationPhasor
open powerlib.Synchronous.ParametricSwing (frozen natFreq)
open powerlib.Synchronous.ParametricSaturation (modKs remainder)
open powerlib.ParametricResonance
open powerlib.ParametricResonance.DuffingMathieu (pos vel vdp accel vdpField vdp_pos_vel)
open powerlib.ParametricResonance.Saturation (ampField ampSystem ampJacobian)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {p : Params}

@[tmio T, powerlib_foundation] private theorem exp_period' {ν : ℝ} (hν : 0 < ν) :
    Complex.exp (-(((ν * (2 * Real.pi / ν) : ℝ) : ℂ) * I)) = 1 := by
  rw [show ν * (2 * Real.pi / ν) = 2 * Real.pi by field_simp]
  rw [show -(((2 * Real.pi : ℝ) : ℂ) * I) = -(2 * Real.pi * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- **The subharmonic swing orbit is unique in its tube.** Let `w*` be a nondegenerate
phase-locked state of the averaged limit amplitude equation (`limitAmp b d ν w* = 0`,
`det (limitJac b d ν w*) ≠ 0`). There are `ε₀ > 0`, `C ≥ 0` and `r₀ > 0` (depending on
`b, d, ν, w*` only) such that for every `0 < ε ≤ ε₀` and every machine of the scaling
`2ξω_n = εb`, `ω_n² = ν² − εd`, the swing model has a `2π/ν`-periodic solution `(δ_ε, δ̇_ε)` with
`|δ_ε(t) − √ε Re(w* e^{jνt})| ≤ C ε √ε`, whose phase-plane point stays within `√ε r₀` of
`√ε w* e^{jνt}`, and every `2π/ν`-periodic solution `(δ, δ̇)` of the swing model with
`‖vdp ν t δ(t) δ̇(t) − √ε w*‖ ≤ √ε r₀` for all `t` equals `(δ_ε, δ̇_ε)` (the uniqueness of
`Averaging.exists_periodic_orbit` for the scaled model, `hasDerivAt_scaled_limit`). -/
@[tmio M, powerlib_domain] theorem subharmonic_orbit_unique {b d ν : ℝ} (hν : 0 < ν)
    {wstar : ℂ} (hw0 : limitAmp b d ν wstar = 0) (hdet : (limitJac b d ν wstar).det ≠ 0) :
    ∃ ε₀ C r₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ 0 < r₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      2 * p.dampingRatio * natFreq p = ε * b → natFreq p ^ 2 = ν ^ 2 - ε * d →
      ∃ δε δε' : ℝ → ℝ, (∀ t, HasDerivAt δε (δε' t) t) ∧
        (∀ t, HasDerivAt δε' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δε t) (δε' t)) t) ∧
        (∀ t, δε (t + 2 * Real.pi / ν) = δε t ∧ δε' (t + 2 * Real.pi / ν) = δε' t) ∧
        (∀ t, |δε t - √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε * √ε) ∧
        (∀ t, ‖vdp ν t (δε t) (δε' t) - ((√ε : ℝ) : ℂ) * wstar‖ ≤ √ε * r₀) ∧
        ∀ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) →
          (∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t) →
          (∀ t, δ (t + 2 * Real.pi / ν) = δ t ∧ δ' (t + 2 * Real.pi / ν) = δ' t) →
          (∀ t, ‖vdp ν t (δ t) (δ' t) - ((√ε : ℝ) : ℂ) * wstar‖ ≤ √ε * r₀) →
          δ = δε ∧ δ' = δε' := by
  obtain ⟨ε₁, C, r₀, hε₁, hC, hCε₁, hr₀, hr₀h, horb⟩ := scaled_orbit_unique hν hw0 hdet
  refine ⟨min ε₁ (r₀ / (C + 1)), C, r₀, lt_min hε₁ (by positivity), hC, hr₀, ?_⟩
  intro ε hε hεε₀ p hp hb hd
  have hεε₁ : ε ≤ ε₁ := hεε₀.trans (min_le_left _ _)
  have hCr : C * ε ≤ r₀ := by
    have h1 : ε ≤ r₀ / (C + 1) := hεε₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs0' : ((√ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  set ρc := ‖wstar‖ + 3 with hρc
  set T := 2 * Real.pi / ν with hT
  obtain ⟨x, hx, hper, hbd, huniq⟩ := horb ε hε hεε₁ (natFreq p) hd
  have hCε : C * ε ≤ 1 := (mul_le_mul_of_nonneg_left hεε₁ hC).trans hCε₁
  obtain ⟨h1, h2, h3, h4⟩ := swing_orbit_of_real hp hν hε hb hd hx hper hbd hCε
  -- the phase-plane point of the orbit
  have hvdpε : ∀ t, vdp ν t (pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t)
      (vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t) = ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t) :=
    fun t => vdp_pos_vel hν.ne' _ t
  refine ⟨_, _, h1, h2, h3, h4, fun t => ?_, ?_⟩
  · rw [hvdpε, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have e : PhasePlane.complexIso.symm (x t) - wstar = PhasePlane.complexIso.symm (x t - PhasePlane.complexIso wstar) := by
      simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [e, PhasePlane.complexIso.symm.norm_map]
    exact mul_le_mul_of_nonneg_left ((hbd t).trans hCr) hs0.le
  intro δ δ' hδ hδ' hδper htube
  -- the scaled amplitude of `(δ, δ̇)` solves the cut-off scaled model
  set z : ℝ → ℝ² := fun t => PhasePlane.complexIso (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (δ t) (δ' t)) with hz
  have hzw : ∀ t, ‖PhasePlane.complexIso.symm (z t) - wstar‖ ≤ r₀ := fun t => by
    simp only [hz, LinearIsometryEquiv.symm_apply_apply]
    have h5 := htube t
    have e : vdp ν t (δ t) (δ' t) - ((√ε : ℝ) : ℂ) * wstar =
        ((√ε : ℝ) : ℂ) * (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (δ t) (δ' t) - wstar) := by
      field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le] at h5
    exact le_of_mul_le_mul_left h5 hs0
  have hzin : ∀ t, ‖PhasePlane.complexIso.symm (z t)‖ ≤ ρc := fun t => by
    have := norm_le_norm_add_norm_sub' (PhasePlane.complexIso.symm (z t)) wstar
    have := hzw t
    rw [hρc]; linarith
  have hzsol : ∀ t, HasDerivAt z (ε • realField (limitCut b d ν ρc) (z t) t +
      ε ^ 2 • realField (rCut (natFreq p) ν d ε ρc) (z t) t) t := by
    intro t
    have h5 := hasDerivAt_scaled_limit hp hν hε hb hd hδ hδ' t
    have h6 := PhasePlane.complexIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h5
    refine h6.congr_deriv ?_
    have hcoe (q : ℂ) :
        PhasePlane.complexIso.toContinuousLinearEquiv q = PhasePlane.complexIso q := rfl
    have hcl := DuffingMathieu.clampC_of_norm_le (hzin t)
    simp only [hz, LinearIsometryEquiv.symm_apply_apply] at hcl
    simp only [ContinuousLinearEquiv.coe_coe, map_add, map_smul, hz, realField,
      hcoe, LinearIsometryEquiv.symm_apply_apply, limitCut, rCut, DuffingMathieu.cutField, hcl]
  have hzT : z T = z 0 := by
    have e1 : δ T = δ 0 := by have := (hδper 0).1; rwa [zero_add] at this
    have e2 : δ' T = δ' 0 := by have := (hδper 0).2; rwa [zero_add] at this
    have hE : Complex.exp (-(((ν * T : ℝ) : ℂ) * I)) = 1 := exp_period' hν
    simp only [hz, e1, e2, vdp, hE, mul_zero, Complex.ofReal_zero, zero_mul, neg_zero,
      Complex.exp_zero]
  have hz0 : ‖z 0 - PhasePlane.complexIso wstar‖ ≤ r₀ := by
    rw [← PhasePlane.complexIso.symm.norm_map, map_sub]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    simpa [hz] using hzw 0
  have hzx : z = x := huniq z hzsol hzT hz0
  -- back to the swing model
  have hδeq : ∀ t, ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t) = vdp ν t (δ t) (δ' t) := fun t => by
    rw [← hzx]
    simp only [hz, LinearIsometryEquiv.symm_apply_apply]
    field_simp
  constructor
  · funext t
    show δ t = pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t
    rw [hδeq, DuffingMathieu.pos_vdp]
  · funext t
    show δ' t = vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t
    rw [hδeq, DuffingMathieu.vel_vdp hν.ne']

end powerlib.Synchronous.SubharmonicOrbit
