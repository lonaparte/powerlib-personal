import theorem.PowerSystem.Synchronous.ConstantPowerSubharmonicOrbit
import theorem.ParametricResonance.MixedSignature

/-! # The constant-power subharmonic orbit carries sustained half-integer content

`SubharmonicSignature.subharmonic_orbit_signature` and `loaded_subharmonic_orbit_signature`
(wave 12, D8) prove that the half-frequency orbits of the unloaded and loaded swing carry
sustained half-integer content. The constant-power orbit of
`ConstantPowerOrbit.const_subharmonic_orbit` was not instantiated (D8, "Not done"). Its shifted
state differs from `√ε Re(w* e^{jνt})` by `Cε` after removing the operating angle and the forced
response `εRe(X̂ e^{2jνt})`, which is `π/ν`-periodic; so the half-integer energy of the rotor
angle is pinned by the locked amplitude `w*` alone.

Scope.
* Domain: the constant-power swing (`P_m = K_s sin δ₀`, `P_e = K_s(1 + ε cos 2νt) sin δ`) at a
  stable loaded point `cos δ₀ > 0`, in the scaling `D/M = εb`, `ω_L² = ν² − εd`, for the orbits
  that `const_subharmonic_orbit` produces (`0 < ε ≤ ε₀`, its `ε₀` and `C`); the pump period is
  `T = π/ν`, the orbit period `2T`.
* With `PeriodDoubledRecord.principal_complete_two_periodic` the record of such an orbit is
  classified principal parametric under the record hypotheses there (opposite-sign stroboscopic
  samples, half-line energy, readings); this file states the content, not a record.

Source: wave-13 brief, item 5; wave-12 report D8 ("Not done"); Kundur, *Power System Stability
and Control* (1994), §3.9 (swing equation, constant mechanical power); IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023), §3.1; `MixedSignature.halfEnergy_two_periodic`,
`MixedSignature.halfEnergy_near_halfWave`, `MixedSignature.tendsto_halfEnergy_of_tendsto`.

Results.
* `const_subharmonic_orbit_signature` — the half-integer energy of the rotor angle is constant
  over windows, lies in `[ε‖w*‖²/4 − C²ε², ε‖w*‖² + 2C²ε²]`, and if `4C²ε < ‖w*‖²` it is positive,
  every window has a nonzero half-integer coefficient, and `δ − y ↛ 0` for every `T`-periodic `y`
  (in particular for the forced orbit).

Corrections.
None.

Family and connection conclusions.
None: the statement is a symbolic property of the orbits of the constant-power swing model.
-/

noncomputable section
namespace powerlib.Synchronous.ConstantPowerSignature

open Complex Set Filter Topology
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.ParametricResonance.MixedSignature (halfEnergy halfEnergy_two_periodic
  halfEnergy_near_halfWave tendsto_halfEnergy_of_tendsto)
open powerlib.Synchronous.OscillationPhasor
open powerlib.ParametricResonance.DuffingMathieu (vdp exp_shift_of_mul_eq_int_mul_pi)
open powerlib.ParametricResonance.QuadraticCubic (phase)
open powerlib.ParametricResonance.ForcedPump (forcedDen resp respVel)
open powerlib.Synchronous.LoadedSwing (loadedFreqSq)
open powerlib.Synchronous.ConstantPower (constSwing respConst)
open powerlib.Synchronous.ConstantPowerOrbit

/-- **The constant-power subharmonic orbit carries sustained half-integer content.** For the
orbits `δ_ε` of `const_subharmonic_orbit` (period `2π/ν`, pump period `T = π/ν`), the
half-integer energy of the rotor angle is the same over every window `[s, s + 2T]` and lies in
`[ε‖w*‖²/4 − C²ε², ε‖w*‖² + 2C²ε²]`; if `4C²ε < ‖w*‖²` it is positive, every window has a nonzero
half-integer coefficient, and `δ_ε − y ↛ 0` for every `T`-periodic `y`. -/
@[tmio M, powerlib_domain] theorem const_subharmonic_orbit_signature {b d ν δ₀ : ℝ} (hν : 0 < ν)
    (hc : 0 < Real.cos δ₀) {wstar : ℂ} (hw0 : constAmp b d ν δ₀ wstar = 0)
    (hdet : (constJac b d ν δ₀ wstar).det ≠ 0) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      p.D / p.M = ε * b → loadedFreqSq p δ₀ = ν ^ 2 - ε * d →
      ∃ δε δε' : ℝ → ℝ, (∀ t, HasDerivAt δε (δε' t) t) ∧
        (∀ t, HasDerivAt δε' ((constSwing p δ₀ ε (2 * ν) t).accel (δε t) (δε' t)) t) ∧
        (∀ t, δε (t + 2 * Real.pi / ν) = δε t) ∧
        (∀ s, halfEnergy (Real.pi / ν) δε s = halfEnergy (Real.pi / ν) δε 0) ∧
        (∀ s, ε * ‖wstar‖ ^ 2 / 4 - C ^ 2 * ε ^ 2 ≤ halfEnergy (Real.pi / ν) δε s ∧
          halfEnergy (Real.pi / ν) δε s ≤ ε * ‖wstar‖ ^ 2 + 2 * C ^ 2 * ε ^ 2) ∧
        (4 * C ^ 2 * ε < ‖wstar‖ ^ 2 → ∀ s, 0 < halfEnergy (Real.pi / ν) δε s ∧
          (∃ k : ℤ, coeff (mul_pos two_pos (div_pos Real.pi_pos hν)) (fun t => δε (s + t))
            (2 * k + 1) ≠ 0) ∧
          ∀ y : ℝ → ℝ, (∀ t, y (t + Real.pi / ν) = y t) →
            ¬ Tendsto (fun t => δε t - y t) atTop (𝓝 0)) := by
  obtain ⟨ε₀, C, r₀, hε₀, hC, -, horb⟩ := const_subharmonic_orbit hν hc hw0 hdet
  refine ⟨ε₀, C, hε₀, hC, fun ε hε hεε₀ p hp hb hd => ?_⟩
  obtain ⟨-, δε, δε', h1, h2, h3, h4, -, -⟩ := horb ε hε hεε₀ p hp hb hd
  have hT : 0 < Real.pi / ν := div_pos Real.pi_pos hν
  have hδc : Continuous δε := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have hp2 : ∀ t, δε (t + 2 * (Real.pi / ν)) = δε t := fun t => by
    rw [show 2 * (Real.pi / ν) = 2 * Real.pi / ν by ring]; exact (h3 t).1
  -- the operating angle plus the forced response is `π/ν`-periodic
  set X := respConst p δ₀ ν with hX
  have hresp : ∀ t, resp ν X (t + Real.pi / ν) = resp ν X t := fun t => by
    have hsh : phase ν (t + Real.pi / ν) = (-1) ^ (1 : ℤ) * phase ν t :=
      exp_shift_of_mul_eq_int_mul_pi t (Real.pi / ν) 1 (by push_cast; field_simp)
    simp only [ParametricResonance.ForcedPump.resp_eq, hsh]
    ring_nf
  set g : ℝ → ℝ := fun t => δ₀ + ε * resp ν X t with hg
  have hgp : ∀ t, g (t + Real.pi / ν) = g t := fun t => by simp only [hg, hresp]
  have hdev : ∀ t, |δε t - g t - ((((√ε : ℝ) : ℂ) * wstar) *
      Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε := fun t => by
    have e : δε t - g t - ((((√ε : ℝ) : ℂ) * wstar) * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re =
        δε t - δ₀ - ε * resp ν X t - √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]; simp only [hg]; ring
    rw [e]; exact h4 t
  have ha : ‖((√ε : ℝ) : ℂ) * wstar‖ ^ 2 = ε * ‖wstar‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hε.le]
  have hbd := fun s => halfEnergy_near_halfWave hν hδc hgp hdev s
  obtain ⟨hconst, hpos⟩ := halfEnergy_two_periodic hT hδc hp2
  refine ⟨δε, δε', h1, h2, fun t => (h3 t).1, hconst, fun s => ?_, fun hsmall s => ?_⟩
  · rw [ha, mul_pow] at hbd
    exact ⟨by linarith [(hbd s).1], by linarith [(hbd s).2]⟩
  · have h0 : 0 < halfEnergy (Real.pi / ν) δε 0 := by
      have := (hbd 0).1
      rw [ha, mul_pow] at this
      nlinarith
    have hne : ∃ t, δε (t + Real.pi / ν) ≠ δε t := by
      by_contra h
      push Not at h
      have : halfEnergy (Real.pi / ν) δε 0 = 0 := by simp [halfEnergy, h]
      linarith
    obtain ⟨hp1, hp2'⟩ := hpos hne s
    refine ⟨hp1, hp2', fun y hy hlim => ?_⟩
    have ht := tendsto_halfEnergy_of_tendsto hT hy hlim
    have ht' : Tendsto (fun _ : ℝ => halfEnergy (Real.pi / ν) δε 0) atTop (𝓝 0) :=
      ht.congr fun r => hconst r
    have := tendsto_nhds_unique tendsto_const_nhds ht'
    linarith

end powerlib.Synchronous.ConstantPowerSignature
