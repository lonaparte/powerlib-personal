import theorem.ParametricResonance.MixedSignature
import theorem.PowerSystem.Synchronous.LoadedSubharmonicOrbitUnique
import theorem.PowerSystem.Synchronous.SubharmonicOrbitUnique

/-! # Half-integer signature of the swing-model subharmonic orbits

The period-doubled orbits of the single-machine swing model under a pumped synchronizing
coefficient (`SubharmonicOrbit.subharmonic_orbit_unique`, no load) and of the loaded swing
model (`LoadedSubharmonicOrbit.loaded_orbit_unique`) have period `2π/ν = 2T`, twice the pump
period `T = π/ν`, and are a half-frequency wave `√ε Re(w* e^{iνt})` up to `O(ε√ε)`, resp. `O(ε)`,
around a `T`-periodic part (`0`, resp. `δ₀`). Their half-integer energy over every window
`[s, s + 2T]` (`MixedSignature.halfEnergy`) is therefore constant in `s`, of size `ε‖w*‖²` with
explicit two-sided bounds, and, once `ε` is small against `‖w*‖`, positive with a nonzero
coefficient at some `(k + ½)·2ν` in every window; such an orbit is asymptotic to no `T`-periodic
signal, in particular to no forced orbit of the pumped model. This instantiates the saturated
(period-doubled) regime of `MixedSignature` on the swing models; the period-doubling
(flip) boundary is where the multiplier `−1` mode of
`SubharmonicContent.antiperiodic_mode_coeff_odd` appears.

Model boundary. Single-machine swing models of `SubharmonicOrbit` (pumped `K_s`, scaled damping
`2ζω_n = εb`, detuning `ω_n² = ν² − εd`) and `LoadedSubharmonicOrbit` (operating angle `δ₀` with
`cos δ₀ > 0`, `D/M = εb`); nondegenerate amplitude-equation roots `w*`; `0 < ε ≤ ε₀` with the
`ε₀, C` of those theorems. No measured record; the statements hold for the orbits those theorems
produce.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2, §3.1, §3.4 (harmonic
content of forced responses); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2 July 2026) §1.1–§1.2; period doubling in parametrically excited oscillators (Nayfeh–Mook,
"Nonlinear Oscillations", 1979, §5.7; Guckenheimer–Holmes, 1983, §3.5).

Results.
* `subharmonic_orbit_signature` — unloaded swing model: constant half-integer energy in
  `[ε‖w*‖²/4 − C²ε³, ε‖w*‖² + 2C²ε³]`; for `4C²ε² < ‖w*‖²` positive, a nonzero half-integer
  coefficient in every window, no convergence to any `T`-periodic signal.
* `loaded_subharmonic_orbit_signature` — loaded swing model: the same with
  `[ε‖w*‖²/4 − C²ε², ε‖w*‖² + 2C²ε²]` and the condition `4C²ε < ‖w*‖²`.

Corrections. TR-110 §3.1/§3.4 treat harmonic content as an indicator of a forced oscillation;
these orbits are not forced responses (they coexist with the small `T`-periodic one) and their
spectrum sits at the half-integer frequencies `(k + ½)·2ν`, with energy of order `ε‖w*‖²`.
-/

noncomputable section
namespace powerlib.Synchronous.SubharmonicSignature

open Complex Set Filter Topology
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.ParametricResonance.MixedSignature
open powerlib.Synchronous.OscillationPhasor
open powerlib.Synchronous.ParametricSwing (frozen natFreq)
open powerlib.Synchronous.ParametricSaturation (modKs)
open powerlib.Synchronous.SubharmonicOrbit
open powerlib.Synchronous.LoadedSubharmonicOrbit
open powerlib.Synchronous.LoadedSwing (loadedSwing loadedFreqSq)

/-- The half-integer signature of a `2T`-periodic record near a half-frequency wave around a
`T`-periodic part (`T = π/ν`). -/
@[tmio M, powerlib_domain] private theorem signature_bundle {ν : ℝ} (hν : 0 < ν) {f g : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ t, f (t + 2 * Real.pi / ν) = f t)
    (hg : ∀ t, g (t + Real.pi / ν) = g t) {a : ℂ} {c : ℝ}
    (hd : ∀ t, |f t - g t - (a * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ c) :
    (∀ s, halfEnergy (Real.pi / ν) f s = halfEnergy (Real.pi / ν) f 0) ∧
      (∀ s, ‖a‖ ^ 2 / 4 - c ^ 2 ≤ halfEnergy (Real.pi / ν) f s ∧
        halfEnergy (Real.pi / ν) f s ≤ ‖a‖ ^ 2 + 2 * c ^ 2) ∧
      (4 * c ^ 2 < ‖a‖ ^ 2 → ∀ s, 0 < halfEnergy (Real.pi / ν) f s ∧
        (∃ k : ℤ, coeff (mul_pos two_pos (div_pos Real.pi_pos hν)) (fun t => f (s + t))
          (2 * k + 1) ≠ 0) ∧
        ∀ y : ℝ → ℝ, (∀ t, y (t + Real.pi / ν) = y t) →
          ¬ Tendsto (fun t => f t - y t) atTop (𝓝 0)) := by
  have hT : 0 < Real.pi / ν := div_pos Real.pi_pos hν
  have hp2 : ∀ t, f (t + 2 * (Real.pi / ν)) = f t := fun t => by
    rw [show 2 * (Real.pi / ν) = 2 * Real.pi / ν by ring]; exact hp t
  obtain ⟨hconst, hpos⟩ := halfEnergy_two_periodic hT hf hp2
  have hb := fun s => halfEnergy_near_halfWave hν hf hg hd s
  refine ⟨hconst, hb, fun hc s => ?_⟩
  have h0 : 0 < halfEnergy (Real.pi / ν) f 0 := by linarith [(hb 0).1]
  have hne : ∃ t, f (t + Real.pi / ν) ≠ f t := by
    by_contra h
    push Not at h
    have : halfEnergy (Real.pi / ν) f 0 = 0 := by simp [halfEnergy, h]
    linarith
  obtain ⟨h1, h2⟩ := hpos hne s
  refine ⟨h1, h2, fun y hy hlim => ?_⟩
  have ht := tendsto_halfEnergy_of_tendsto hT hy hlim
  have ht' : Tendsto (fun _ : ℝ => halfEnergy (Real.pi / ν) f 0) atTop (𝓝 0) :=
    ht.congr fun r => hconst r
  have := tendsto_nhds_unique tendsto_const_nhds ht'
  linarith

@[tmio M, powerlib_domain] private theorem norm_sqrt_mul {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖((√ε : ℝ) : ℂ) * w‖ ^ 2 = ε * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hε.le]

@[tmio M, powerlib_domain] private theorem re_sqrt_mul (ε : ℝ) (w z : ℂ) :
    (((√ε : ℝ) : ℂ) * w * z).re = √ε * (w * z).re := by
  rw [mul_assoc, Complex.re_ofReal_mul]

/-- **The unloaded swing-model subharmonic orbit carries sustained half-integer content.**
For the orbits of `subharmonic_orbit_unique` (period `2π/ν`, pump period `T = π/ν`), the
half-integer energy is the same over every window `[s, s + 2T]` and lies in
`[ε‖w*‖²/4 − C²ε³, ε‖w*‖² + 2C²ε³]`; if `4C²ε² < ‖w*‖²` it is positive, every window has a nonzero
half-integer coefficient, and `δ − y ↛ 0` for every `T`-periodic `y`. -/
@[tmio M, powerlib_domain] theorem subharmonic_orbit_signature {b d ν : ℝ} (hν : 0 < ν)
    {wstar : ℂ} (hw0 : limitAmp b d ν wstar = 0) (hdet : (limitJac b d ν wstar).det ≠ 0) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      2 * p.dampingRatio * natFreq p = ε * b → natFreq p ^ 2 = ν ^ 2 - ε * d →
      ∃ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) ∧
        (∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t) ∧
        (∀ t, δ (t + 2 * Real.pi / ν) = δ t) ∧
        (∀ s, halfEnergy (Real.pi / ν) δ s = halfEnergy (Real.pi / ν) δ 0) ∧
        (∀ s, ε * ‖wstar‖ ^ 2 / 4 - C ^ 2 * ε ^ 3 ≤ halfEnergy (Real.pi / ν) δ s ∧
          halfEnergy (Real.pi / ν) δ s ≤ ε * ‖wstar‖ ^ 2 + 2 * C ^ 2 * ε ^ 3) ∧
        (4 * C ^ 2 * ε ^ 2 < ‖wstar‖ ^ 2 → ∀ s, 0 < halfEnergy (Real.pi / ν) δ s ∧
          (∃ k : ℤ, coeff (mul_pos two_pos (div_pos Real.pi_pos hν)) (fun t => δ (s + t))
            (2 * k + 1) ≠ 0) ∧
          ∀ y : ℝ → ℝ, (∀ t, y (t + Real.pi / ν) = y t) →
            ¬ Tendsto (fun t => δ t - y t) atTop (𝓝 0)) := by
  obtain ⟨ε₀, C, r₀, hε₀, hC, -, horb⟩ := subharmonic_orbit_unique hν hw0 hdet
  refine ⟨ε₀, C, hε₀, hC, fun ε hε hεε₀ p hp hb hd => ?_⟩
  obtain ⟨δ, δ', h1, h2, h3, h4, -, -⟩ := horb ε hε hεε₀ p hp hb hd
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  obtain ⟨hc, hbd, hpos⟩ := signature_bundle hν hδc (fun t => (h3 t).1)
    (g := fun _ => 0) (fun _ => rfl) (a := ((√ε : ℝ) : ℂ) * wstar) (c := C * ε * √ε)
    (fun t => by rw [sub_zero, re_sqrt_mul]; exact h4 t)
  have ha := norm_sqrt_mul hε wstar
  have hc2 : (C * ε * √ε) ^ 2 = C ^ 2 * ε ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hε.le]; ring
  refine ⟨δ, δ', h1, h2, fun t => (h3 t).1, hc, fun s => ?_, fun hsmall => ?_⟩
  · rw [ha, hc2] at hbd
    exact ⟨by linarith [(hbd s).1], by linarith [(hbd s).2]⟩
  · refine hpos ?_
    rw [ha, hc2]
    nlinarith

/-- **The loaded swing-model subharmonic orbit carries sustained half-integer content.** For the
orbits of `loaded_orbit_unique` around the operating angle `δ₀` (period `2π/ν`, pump period
`T = π/ν`), the half-integer energy is constant over windows and lies in
`[ε‖w*‖²/4 − C²ε², ε‖w*‖² + 2C²ε²]` (the constant `δ₀` cancels); if `4C²ε < ‖w*‖²` it is
positive, every window has a nonzero half-integer coefficient, and `δ − y ↛ 0` for every
`T`-periodic `y`. -/
@[tmio M, powerlib_domain] theorem loaded_subharmonic_orbit_signature {b d ν δ₀ : ℝ}
    (hν : 0 < ν) (hcos : 0 < Real.cos δ₀) {wstar : ℂ} (hw0 : loadedAmp b d ν δ₀ wstar = 0)
    (hdet : (loadedJac b d ν δ₀ wstar).det ≠ 0) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      p.D / p.M = ε * b → loadedFreqSq p δ₀ = ν ^ 2 - ε * d →
      ∃ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) ∧
        (∀ t, HasDerivAt δ' ((loadedSwing p δ₀ ε (2 * ν) t).accel (δ t) (δ' t)) t) ∧
        (∀ t, δ (t + 2 * Real.pi / ν) = δ t) ∧
        (∀ s, halfEnergy (Real.pi / ν) δ s = halfEnergy (Real.pi / ν) δ 0) ∧
        (∀ s, ε * ‖wstar‖ ^ 2 / 4 - C ^ 2 * ε ^ 2 ≤ halfEnergy (Real.pi / ν) δ s ∧
          halfEnergy (Real.pi / ν) δ s ≤ ε * ‖wstar‖ ^ 2 + 2 * C ^ 2 * ε ^ 2) ∧
        (4 * C ^ 2 * ε < ‖wstar‖ ^ 2 → ∀ s, 0 < halfEnergy (Real.pi / ν) δ s ∧
          (∃ k : ℤ, coeff (mul_pos two_pos (div_pos Real.pi_pos hν)) (fun t => δ (s + t))
            (2 * k + 1) ≠ 0) ∧
          ∀ y : ℝ → ℝ, (∀ t, y (t + Real.pi / ν) = y t) →
            ¬ Tendsto (fun t => δ t - y t) atTop (𝓝 0)) := by
  obtain ⟨ε₀, C, r₀, hε₀, hC, -, horb⟩ := loaded_orbit_unique hν hcos hw0 hdet
  refine ⟨ε₀, C, hε₀, hC, fun ε hε hεε₀ p hp hb hd => ?_⟩
  obtain ⟨δ, δ', h1, h2, h3, h4, -, -⟩ := horb ε hε hεε₀ p hp hb hd
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  obtain ⟨hc, hbd, hpos⟩ := signature_bundle hν hδc (fun t => (h3 t).1)
    (g := fun _ => δ₀) (fun _ => rfl) (a := ((√ε : ℝ) : ℂ) * wstar) (c := C * ε)
    (fun t => by rw [re_sqrt_mul]; exact h4 t)
  have ha := norm_sqrt_mul hε wstar
  have hc2 : (C * ε) ^ 2 = C ^ 2 * ε ^ 2 := by ring
  refine ⟨δ, δ', h1, h2, fun t => (h3 t).1, hc, fun s => ?_, fun hsmall => ?_⟩
  · rw [ha, hc2] at hbd
    exact ⟨by linarith [(hbd s).1], by linarith [(hbd s).2]⟩
  · refine hpos ?_
    rw [ha, hc2]
    nlinarith

end powerlib.Synchronous.SubharmonicSignature
