import theorem.PowerSystem.Synchronous.ParametricSaturationRigorous
import theorem.Averaging.PeriodicOrbitStability

/-! # The saturated half-frequency swing oscillation is a periodic solution of the swing model

`theorem/PowerSystem/Synchronous/ParametricSaturation.lean` derives the saturated amplitudes of a
half-frequency (subharmonic) swing oscillation from the averaged amplitude equation, and
`theorem/PowerSystem/Synchronous/ParametricSaturationRigorous.lean` shows that the swing model
follows the averaged amplitude on the time scale `1/ε`. Neither makes the oscillation a property of
the swing model for all time. Here Bogoliubov's second theorem `Averaging.exists_periodic_orbit`
is applied to the scaled van der Pol form of TR-110's swing model (the `sin δ` remainder
included): every nondegenerate phase-locked state `w*` of the averaged amplitude equation is,
for all small depths `ε`, a genuine `2π/ν`-periodic solution of the swing model — twice the
pump period — with `δ_ε(t) = √ε Re(w* e^{jνt}) + O(ε^{3/2})` uniformly in `t ∈ ℝ`. It is
exponentially stable in the swing model when the averaged Jacobian at `w*` is Hurwitz, and
unstable when that Jacobian has an eigenvalue with positive real part
(`Averaging.exp_stable_of_hurwitz`, `Averaging.unstable_of_root`), deviations being measured in
the phase-plane norm `|Δδ − jΔδ̇/ν|` of the van der Pol amplitude.

Model boundary.
* One generator, TR-110's swing equation (3-8) with `P_e = K_s(t) sin δ + K_d Δω`, `Δω = δ̇/ω₀`,
  `P_m = 0`, as in `ParametricSaturation`: the nonlinear swing model `Params.toSwing` with `K_s`
  frozen at `K_s(t) = K_s(1 + ε cos 2νt)` (`ParametricSaturation.modKs`, pump frequency `Ω = 2ν`,
  `ν > 0`), `Params.Pos`, state `(δ, δ̇)`, continuous time, `δ` from the unloaded equilibrium
  `δ = 0` (rad). Solutions are global `C²` curves.
* The weakly nonlinear limit: `b`, `d`, `ν` are fixed and the machine is scaled with the depth
  `ε → 0` by `2ξω_n = εb`, `ω_n² = ν² − εd` (damping and detuning of the order of the depth,
  `ξ` the damping ratio (3-11), `ω_n = √(ω₀K_s/(2H))`); amplitudes are of order `√ε`
  (`δ = √ε Re(w e^{jνt})`). The constants `ε₀`, `C` depend on `b, d, ν, w*` only, and every
  machine of the scaling with `0 < ε ≤ ε₀` is covered.
* First-order field: the limit van der Pol field `limitField b d ν` (`ω_n → ν`); its period
  average is `limitAmp b d ν = ampField (b/2) (d/(2ν)) (jν/4) 0 (−ν/16)`, the averaged swing
  equation of `ParametricSaturation.averaged_swing` at `ω_n = ν` in the scaled variables. The
  `O(ε)` changes of pump and cubic coefficient and the `sin δ` truncation remainder form the
  second-order part `rfull = detuneRem + ε⁻² qrem`, with `ε`-independent bounds (`rLip`,
  `rBound`) on discs.
* Phase-locked states are the zeros of `limitAmp b d ν`; nondegenerate means
  `det (limitJac b d ν w*) ≠ 0` (no fold). Their amplitudes and Jacobian criterion are those of
  `Saturation.shift_states` / `Saturation.shift_stable_iff` and `ParametricSaturation.swing_states`
  / `ParametricSaturation.swing_hurwitz_iff` (scaled coefficients); they are not restated here.
* The proof works in the real coordinates `(Re w, Im w)` (`realField`) of the field cut off
  outside the disc `‖w‖ ≤ ‖w*‖ + 3` (`DuffingMathieu.cutField`, `rCut`); the periodic solution
  stays in the disc `‖w − w*‖ ≤ 1` where the cut-off is the identity.
* Excluded as in `ParametricSaturation`: a loaded operating point, AVR/PSS, network and
  multi-machine dynamics, a modulation of `K_d`.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.3, eqs. (3-8)–(3-11);
Bogoliubov–Mitropolsky, *Asymptotic Methods in the Theory of Non-Linear Oscillations* (the second
theorem of Bogoliubov, `Averaging.exists_periodic_orbit`, with the stability statements
`Averaging.exp_stable_of_hurwitz`, `Averaging.unstable_of_root`); the exact scaled van der Pol form
`ParametricSaturation.hasDerivAt_scaled` and the remainder bound
`ParametricSaturation.remainder_le`; the exact period average
`DuffingMathieu.fieldAverage_vdpField`; the cut-off `DuffingMathieu.cutField_hyp`; the averaged
Jacobian `Saturation.hasFDerivAt_ampSystem`.

Corrections and sharpenings.
* `ParametricSaturation`, `ParametricSaturationRigorous` and `LoadedSwing` state the saturated
  half-frequency oscillation for the averaged equation, or for the swing model on `[0, L/ε]`.
  Here a nondegenerate locked state is a periodic solution of the swing model itself for all
  `t ∈ ℝ`, with the uniform error `C ε √ε`.

Results.
* `oscillator_of_vdp` (private) — the van der Pol coordinates read backwards.
* `detuneRem`, `qrem`, `rfull`, `limitField`, `vdpField_detune` — the decomposition
  `ε vdpField(ω_n) = ε limitField + ε² detuneRem`.
* `hasDerivAt_scaled_limit`, `swing_of_scaled` — the scaled amplitude of a swing solution solves
  `ẇ = ε limitField w t + ε² rfull w t`, and conversely.
* `posCLM`, `velCLM`, `vdpDeriv`, `hasFDerivAt_vdpField`, `norm_vdpDeriv_sub_le`,
  `continuous_vdpDeriv` — the van der Pol field is `C¹` in the amplitude with a Lipschitz
  derivative on discs.
* `abs_remainder_sub_le`, `norm_qrem_sub_le`, `norm_detuneRem_sub_le`, `norm_detuneRem_le`,
  `rLip`, `rBound`, `norm_rfull_sub_le`, `norm_rfull_le`, `rfull_periodic`, `continuous_rfull` —
  the second-order part is Lipschitz and bounded on discs, uniformly in `0 < ε ≤ 1`, and
  `2π/ν`-periodic.
* `realField`, `realField_hyp`, `fieldAverage_realField`, `hasFDerivAt_realField`,
  `norm_conj_complexIso_le` — fields read in the real coordinates.
* `limitAmp`, `limitJac`, `fieldAverage_limitField`, `limitCut`, `rCut`, `rCut_hyp`,
  `limitDeriv`, `hasFDerivAt_limitCut`, `norm_limitDeriv_sub_le`, `continuous_limitDeriv`,
  `fieldAverage_limitCut`, `averaged_limitCut_at` — the hypotheses of Bogoliubov's theorem for the
  scaled swing model.
* `scaled_orbit`, `uncut_of_real`, `swing_orbit_of_real` — the periodic solution of the scaled
  model and the swing solution it carries.
* `subharmonic_orbit` — **the sustained subharmonic oscillation**: for `0 < ε ≤ ε₀` a
  `2π/ν`-periodic solution of the swing model with `|δ(t) − √ε Re(w* e^{jνt})| ≤ C ε √ε`.
* `swing_field_lipschitz`, `swing_unique_Icc`, `exists_swing_solution` — the swing field is
  globally Lipschitz; uniqueness on intervals and global existence of swing solutions.
* `subharmonic_orbit_stable` — a Hurwitz averaged Jacobian at `w*`: the subharmonic orbit attracts
  every swing solution starting within `√ε δ₀` in the phase-plane norm `|Δδ − jΔδ̇/ν|`, at the
  rate `βε`, uniformly in the initial time.
* `subharmonic_orbit_unstable`, `subharmonic_orbit_saddle` — a characteristic root `Re μ > 0` of
  the averaged Jacobian (e.g. `det < 0`, the saddle branch): the subharmonic orbit is unstable,
  swing solutions starting within `√ε η` (any `η > 0`) reach the distance `√ε δ₀`.
  (Uniqueness of the orbit in its tube: `SubharmonicOrbitUnique.subharmonic_orbit_unique`; all
  small periodic solutions: `SubharmonicOrbit.subharmonic_classification`.)
-/

noncomputable section
namespace powerlib.Synchronous.SubharmonicOrbit

open Complex Set Filter Topology
open powerlib.Synchronous.OscillationPhasor
open powerlib.Synchronous.ParametricSwing (frozen natFreq)
open powerlib.Synchronous.ParametricSaturation (modKs remainder)
open powerlib.ParametricResonance
open powerlib.ParametricResonance.DuffingMathieu (pos vel vdp accel vdpField)
open powerlib.ParametricResonance.Saturation (ampField ampSystem ampJacobian)

/-! ## The van der Pol coordinates read backwards -/

/-- **From the van der Pol amplitude back to the oscillator.** If `z` solves the standard form
`ż = vdpField b k₀ k₁ γ ν z t − (j/ν) u(t) e^{−jνt}` of `DuffingMathieu.hasDerivAt_vdp`, then
`x = pos ν z t`, `ẋ = vel ν z t` solve the forced oscillator: `ẋ = vel` and
`(d/dt) vel = accel b k₀ k₁ γ ν t x ẋ + u(t)`. -/
@[tmio M, powerlib_foundation] private theorem oscillator_of_vdp {b k₀ k₁ γ ν : ℝ} (hν : ν ≠ 0)
    {z : ℝ → ℂ} {u : ℝ → ℝ} (t : ℝ)
    (hz : HasDerivAt z (vdpField b k₀ k₁ γ ν (z t) t -
      I / ν * (u t : ℂ) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I))) t) :
    HasDerivAt (fun t => pos ν (z t) t) (vel ν (z t) t) t ∧
      HasDerivAt (fun t => vel ν (z t) t)
        (accel b k₀ k₁ γ ν t (pos ν (z t) t) (vel ν (z t) t) + u t) t := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have h1 : HasDerivAt (fun t : ℝ => ((ν * t : ℝ) : ℂ)) (ν : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul ν).ofReal_comp; simpa using this
  have hE := (h1.mul_const I).cexp
  set E := Complex.exp (((ν * t : ℝ) : ℂ) * I) with hEdef
  have hEinv : Complex.exp (-(((ν * t : ℝ) : ℂ) * I)) * E = 1 := by
    rw [hEdef, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hZ := hz.mul hE
  set Z' := (vdpField b k₀ k₁ γ ν (z t) t - I / ν * (u t : ℂ) *
      Complex.exp (-(((ν * t : ℝ) : ℂ) * I))) * E + z t * (E * ((ν : ℂ) * I)) with hZ'
  -- the derivative of `z e^{jνt}`
  have hkey : Z' = ((vel ν (z t) t : ℝ) : ℂ) -
      (((accel b k₀ k₁ γ ν t (pos ν (z t) t) (vel ν (z t) t) + u t) / ν : ℝ) : ℂ) * I := by
    have hzE : z t * E = ((pos ν (z t) t : ℝ) : ℂ) - (((vel ν (z t) t) / ν : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [pos, hEdef]
      · simp [vel, hEdef]; field_simp
    have e1 : (vdpField b k₀ k₁ γ ν (z t) t - I / ν * (u t : ℂ) *
        Complex.exp (-(((ν * t : ℝ) : ℂ) * I))) * E =
        -(I / ν) * (((accel b k₀ k₁ γ ν t (pos ν (z t) t) (vel ν (z t) t) +
          ν ^ 2 * pos ν (z t) t : ℝ) : ℂ) + (u t : ℂ)) := by
      simp only [vdpField]
      linear_combination (-(I / ν) * (((accel b k₀ k₁ γ ν t (pos ν (z t) t) (vel ν (z t) t) +
          ν ^ 2 * pos ν (z t) t : ℝ) : ℂ) + (u t : ℂ))) * hEinv
    rw [hZ', e1, show z t * (E * ((ν : ℂ) * I)) = (z t * E) * ((ν : ℂ) * I) by ring, hzE]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [hkey] at hZ
  constructor
  · have h := (Complex.reCLM.hasFDerivAt (x := z t * E)).comp_hasDerivAt t hZ
    simpa [pos, Function.comp_def] using h
  · have h := ((Complex.imCLM.hasFDerivAt (x := z t * E)).comp_hasDerivAt t hZ).const_mul (-ν)
    have e : -ν * Complex.imCLM (((vel ν (z t) t : ℝ) : ℂ) -
        (((accel b k₀ k₁ γ ν t (pos ν (z t) t) (vel ν (z t) t) + u t) / ν : ℝ) : ℂ) * I) =
        accel b k₀ k₁ γ ν t (pos ν (z t) t) (vel ν (z t) t) + u t := by
      simp; field_simp
    rw [e] at h
    simpa [vel, Function.comp_def] using h

/-! ## The scaled swing model as `ẇ = ε f(w, t) + ε² r(w, t)` with `f` independent of `ε` -/

/-- The detuning part of the pump and of the cubic stiffness:
`(jd/ν) (x³/6 − cos(2νt) x) e^{−jνt}`, `x = pos ν w t`. -/
def detuneRem (d ν : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  I * ((d / ν : ℝ) : ℂ) * ((pos ν w t ^ 3 / 6 - Real.cos (2 * ν * t) * pos ν w t : ℝ) : ℂ) *
    Complex.exp (-(((ν * t : ℝ) : ℂ) * I))

/-- The scaled `sin δ` truncation remainder of `ParametricSaturationRigorous.remainder_le` as a
function of the scaled amplitude `w`: `(1/√ε)(j/ν) R(t, √ε pos ν w t) e^{−jνt}`. -/
def qrem (ωn ν ε : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  ((√ε : ℝ) : ℂ)⁻¹ * (I / (ν : ℂ) *
    (remainder ωn ε (2 * ν) t (pos ν (((√ε : ℝ) : ℂ) * w) t) : ℂ) *
      Complex.exp (-(((ν * t : ℝ) : ℂ) * I)))

/-- The full second-order part `r = detuneRem + ε⁻² qrem` of the scaled swing model. -/
def rfull (ωn ν d ε : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  detuneRem d ν w t + ((ε ^ 2)⁻¹ : ℝ) • qrem ωn ν ε w t

/-- The van der Pol field of the limit `ε → 0` (`ω_n² → ν²`): damping `b`, stiffness `ν² − d`,
pump `ν²`, cubic coefficient `−ν²/6`. -/
abbrev limitField (b d ν : ℝ) : ℂ → ℝ → ℂ := vdpField b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν

/-- The detuned field is the limit field plus `ε detuneRem`. -/
@[tmio M, powerlib_foundation] theorem vdpField_detune (b d ν ε : ℝ) (w : ℂ) (t : ℝ) :
    vdpField b (ν ^ 2 - d) (ν ^ 2 - ε * d) (-(ν ^ 2 - ε * d) / 6) ν w t =
      limitField b d ν w t + ε • detuneRem d ν w t := by
  simp only [limitField, vdpField, accel, detuneRem, Complex.real_smul]
  push_cast
  ring

variable {p : Params}

/-- **The scaled swing model with an `ε`-independent first-order field.** Under `2ξω_n = εb` and
`ω_n² = ν² − εd`, the scaled van der Pol amplitude `w = z/√ε` of a solution of the swing model
with `K_s(t) = K_s(1 + ε cos 2νt)` obeys `ẇ = ε limitField b d ν w t + ε² rfull ω_n ν d ε w t`
(`ParametricSaturation.hasDerivAt_scaled` and `vdpField_detune`). -/
@[tmio M, powerlib_domain] theorem hasDerivAt_scaled_limit (hp : p.Pos) {ν b d ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hb : 2 * p.dampingRatio * natFreq p = ε * b)
    (hd : natFreq p ^ 2 = ν ^ 2 - ε * d) {δ δ' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t)
    (hδ' : ∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t)
    (t : ℝ) :
    HasDerivAt (fun t => ((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (δ t) (δ' t))
      (ε • limitField b d ν (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (δ t) (δ' t)) t +
        ε ^ 2 • rfull (natFreq p) ν d ε (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (δ t) (δ' t)) t) t := by
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs0' : ((√ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have h := ParametricSaturation.hasDerivAt_scaled hp hν hε hb hd hδ hδ' t
  have hz : ((√ε : ℝ) : ℂ) * (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (δ t) (δ' t)) =
      vdp ν t (δ t) (δ' t) := by field_simp
  convert h using 1
  rw [hd, vdpField_detune, rfull, qrem, hz, DuffingMathieu.pos_vdp, smul_add, smul_add,
    smul_smul, smul_smul]
  have hε2 : ε ^ 2 * (ε ^ 2)⁻¹ = 1 := by field_simp
  rw [hε2, one_smul, sq]
  abel

/-- **A solution of the scaled limit form is a solution of the swing model.** If `w` solves
`ẇ = ε limitField b d ν w t + ε² rfull ω_n ν d ε w t` (`2ξω_n = εb`, `ω_n² = ν² − εd`), then
`δ = pos ν (√ε w) t`, `δ̇ = vel ν (√ε w) t` solve TR-110's swing model with
`K_s(t) = K_s(1 + ε cos 2νt)` (the converse of `hasDerivAt_scaled_limit`). -/
@[tmio M, powerlib_domain] theorem swing_of_scaled (hp : p.Pos) {ν b d ε : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) (hb : 2 * p.dampingRatio * natFreq p = ε * b)
    (hd : natFreq p ^ 2 = ν ^ 2 - ε * d) {w : ℝ → ℂ} (t : ℝ)
    (hw : HasDerivAt w (ε • limitField b d ν (w t) t +
      ε ^ 2 • rfull (natFreq p) ν d ε (w t) t) t) :
    HasDerivAt (fun t => pos ν (((√ε : ℝ) : ℂ) * w t) t) (vel ν (((√ε : ℝ) : ℂ) * w t) t) t ∧
      HasDerivAt (fun t => vel ν (((√ε : ℝ) : ℂ) * w t) t)
        ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (pos ν (((√ε : ℝ) : ℂ) * w t) t)
          (vel ν (((√ε : ℝ) : ℂ) * w t) t)) t := by
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs0' : ((√ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set u : ℝ → ℝ := fun t => -remainder (natFreq p) ε (2 * ν) t
    (pos ν (((√ε : ℝ) : ℂ) * w t) t) with hu
  have hz : HasDerivAt (fun t => ((√ε : ℝ) : ℂ) * w t)
      (vdpField (2 * p.dampingRatio * natFreq p) (natFreq p ^ 2) (ε * natFreq p ^ 2)
        (-(natFreq p ^ 2) / 6) ν (((√ε : ℝ) : ℂ) * w t) t -
        I / ν * (u t : ℂ) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I))) t := by
    have h := hw.const_mul ((√ε : ℝ) : ℂ)
    convert h using 1
    have e1 := DuffingMathieu.vdpField_scaled hε.le b d (natFreq p ^ 2) (-(natFreq p ^ 2) / 6) ν
      (w t) t
    rw [← hd] at e1
    rw [hb, e1, hd, vdpField_detune, rfull, qrem, hu]
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  have hosc := oscillator_of_vdp hν.ne' t hz
  refine ⟨hosc.1, ?_⟩
  have e := ParametricSaturation.accel_eq_duffing hp ε (2 * ν) t (pos ν (((√ε : ℝ) : ℂ) * w t) t)
    (vel ν (((√ε : ℝ) : ℂ) * w t) t)
  rw [show 2 * ν / 2 = ν by ring] at e
  rw [e]
  convert hosc.2 using 1

/-! ## The derivative of the van der Pol field in the amplitude -/

/-- `w ↦ pos ν w t = Re(w e^{jνt})` as a continuous real-linear map. -/
def posCLM (ν t : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (Complex.exp (((ν * t : ℝ) : ℂ) * I)))

/-- `w ↦ vel ν w t = −ν Im(w e^{jνt})` as a continuous real-linear map. -/
def velCLM (ν t : ℝ) : ℂ →L[ℝ] ℝ :=
  (-ν) • Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip
    (Complex.exp (((ν * t : ℝ) : ℂ) * I)))

@[tmio T, powerlib_foundation] theorem posCLM_apply (ν t : ℝ) (w : ℂ) :
    posCLM ν t w = pos ν w t := rfl

@[tmio T, powerlib_foundation] theorem velCLM_apply (ν t : ℝ) (w : ℂ) :
    velCLM ν t w = vel ν w t := by
  simp [velCLM, vel]; left; ring

/-- The derivative of `w ↦ vdpField b k₀ k₁ γ ν w t`:
`h ↦ −(j/ν)((ν² − k₀ − k₁ cos 2νt − 3γ x²) pos h − b vel h) e^{−jνt}`, `x = pos ν w t`. -/
def vdpDeriv (b k₀ k₁ γ ν : ℝ) (w : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  (-(I / ν) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I))) •
    Complex.ofRealCLM.comp (((ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) - 3 * γ * pos ν w t ^ 2) •
      posCLM ν t - b • velCLM ν t)

@[tmio M, powerlib_foundation] theorem vdpDeriv_apply (b k₀ k₁ γ ν : ℝ) (w : ℂ) (t : ℝ) (h : ℂ) :
    vdpDeriv b k₀ k₁ γ ν w t h = -(I / ν) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I)) *
      ((((ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) - 3 * γ * pos ν w t ^ 2) * pos ν h t -
        b * vel ν h t : ℝ) : ℂ) := by
  simp only [vdpDeriv, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, posCLM_apply, velCLM_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]

/-- **The van der Pol field is differentiable in the amplitude** with derivative `vdpDeriv`. -/
@[tmio M, powerlib_foundation] theorem hasFDerivAt_vdpField (b k₀ k₁ γ ν : ℝ) (w : ℂ) (t : ℝ) :
    HasFDerivAt (fun z => vdpField b k₀ k₁ γ ν z t) (vdpDeriv b k₀ k₁ γ ν w t) w := by
  have hp : HasFDerivAt (fun z => pos ν z t) (posCLM ν t) w := (posCLM ν t).hasFDerivAt
  have hv : HasFDerivAt (fun z => vel ν z t) (velCLM ν t) w := by
    have e : (fun z => vel ν z t) = ⇑(velCLM ν t) := funext fun z => (velCLM_apply ν t z).symm
    rw [e]; exact (velCLM ν t).hasFDerivAt
  have hg : HasFDerivAt (fun z => (ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) * pos ν z t -
      b * vel ν z t - γ * pos ν z t ^ 3) _ w :=
    ((hp.const_mul _).sub (hv.const_mul b)).sub ((hp.pow 3).const_mul γ)
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp w hg).const_mul
    (-(I / ν) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I)))
  have e : (fun z => vdpField b k₀ k₁ γ ν z t) = fun z =>
      -(I / ν) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I)) *
        (Complex.ofRealCLM ∘ fun z => (ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) * pos ν z t -
          b * vel ν z t - γ * pos ν z t ^ 3) z := by
    funext z
    simp only [vdpField, accel, Function.comp_apply, Complex.ofRealCLM_apply]
    push_cast; ring
  have hc' : HasFDerivAt (fun z => vdpField b k₀ k₁ γ ν z t)
      ((-(I / ν) * Complex.exp (-(((ν * t : ℝ) : ℂ) * I))) • Complex.ofRealCLM.comp
        ((ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) • posCLM ν t - b • velCLM ν t -
          γ • (3 • pos ν w t ^ (3 - 1)) • posCLM ν t)) w := by
    rw [e]; exact hc
  refine hc'.congr_fderiv ?_
  ext h
  rw [vdpDeriv_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, sub_apply,
    smul_eq_mul, posCLM_apply, velCLM_apply, nsmul_eq_mul]
  push_cast
  ring

@[tmio T, powerlib_foundation] private theorem abs_pos_sub_le' (ν : ℝ) (z w : ℂ) (t : ℝ) :
    |pos ν z t - pos ν w t| ≤ ‖z - w‖ := by
  have : pos ν z t - pos ν w t = ((z - w) * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re := by
    simp only [pos, sub_mul, Complex.sub_re]
  rw [this]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[tmio T, powerlib_foundation] private theorem abs_pos_le' (ν : ℝ) (z : ℂ) (t : ℝ) :
    |pos ν z t| ≤ ‖z‖ := by
  have := abs_pos_sub_le' ν z 0 t
  simpa [pos] using this

@[tmio T, powerlib_foundation] private theorem abs_vel_sub_le' {ν : ℝ} (hν : 0 ≤ ν) (z w : ℂ)
    (t : ℝ) : |vel ν z t - vel ν w t| ≤ ν * ‖z - w‖ := by
  have : vel ν z t - vel ν w t = -ν * ((z - w) * Complex.exp (((ν * t : ℝ) : ℂ) * I)).im := by
    simp only [vel, sub_mul, Complex.sub_im]; ring
  rw [this, abs_mul, abs_neg, abs_of_nonneg hν]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) hν
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[tmio T, powerlib_foundation] private theorem norm_exp_neg_I (x : ℝ) :
    ‖Complex.exp (-(((x : ℝ) : ℂ) * I))‖ = 1 := by
  rw [show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- **The derivative of the van der Pol field is Lipschitz on discs**: for `‖z‖, ‖w‖ ≤ r`,
`‖vdpDeriv z t − vdpDeriv w t‖ ≤ (6|γ| r/ν) ‖z − w‖`. -/
@[tmio M, powerlib_foundation] theorem norm_vdpDeriv_sub_le {b k₀ k₁ γ ν : ℝ} (hν : 0 < ν)
    {r : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) (t : ℝ) :
    ‖vdpDeriv b k₀ k₁ γ ν z t - vdpDeriv b k₀ k₁ γ ν w t‖ ≤ 6 * |γ| * r / ν * ‖z - w‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [sub_apply, vdpDeriv_apply, vdpDeriv_apply, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hν.le,
    norm_exp_neg_I, Complex.norm_real, Real.norm_eq_abs]
  have e : ((ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) - 3 * γ * pos ν z t ^ 2) * pos ν h t -
      b * vel ν h t - (((ν ^ 2 - k₀ - k₁ * Real.cos (2 * ν * t)) - 3 * γ * pos ν w t ^ 2) *
        pos ν h t - b * vel ν h t) =
      -(3 * γ) * ((pos ν z t + pos ν w t) * (pos ν z t - pos ν w t)) * pos ν h t := by ring
  rw [e, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul]
  have h1 : |pos ν z t + pos ν w t| ≤ 2 * r := by
    calc |pos ν z t + pos ν w t| ≤ |pos ν z t| + |pos ν w t| := abs_add_le _ _
      _ ≤ r + r := add_le_add ((abs_pos_le' ν z t).trans hz) ((abs_pos_le' ν w t).trans hw)
      _ = 2 * r := by ring
  have h2 := abs_pos_sub_le' ν z w t
  have h3 : |pos ν h t| ≤ ‖h‖ := abs_pos_le' ν h t
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc 1 / ν * 1 * (3 * |γ| * (|pos ν z t + pos ν w t| * |pos ν z t - pos ν w t|) * |pos ν h t|)
      ≤ 1 / ν * 1 * (3 * |γ| * (2 * r * ‖z - w‖) * ‖h‖) := by gcongr
    _ = 6 * |γ| * r / ν * ‖z - w‖ * ‖h‖ := by field_simp; ring

/-- The derivative of the van der Pol field is continuous in time. -/
@[tmio M, powerlib_foundation] theorem continuous_vdpDeriv (b k₀ k₁ γ ν : ℝ) (w : ℂ) :
    Continuous (vdpDeriv b k₀ k₁ γ ν w) := by
  refine continuous_clm_apply.mpr fun h => ?_
  simp only [vdpDeriv_apply, pos, vel]
  fun_prop

/-! ## The second-order part of the scaled swing model: bounds and Lipschitz constants -/

/-- `cos x ≤ 1 − x²/2 + x⁴/24` for every real `x`. -/
@[tmio T, powerlib_foundation] private theorem cos_le_quartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hpos : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    let m (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
    have hderiv (t : ℝ) : deriv m t = Real.sin t - (t - t ^ 3 / 6) := by
      simp (disch := fun_prop) [m]; ring
    have hmono : MonotoneOn m (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro t ht
      rw [interior_Ici] at ht
      rw [hderiv]
      linarith [Real.sin_ge_sub_cube (le_of_lt ht)]
    intro t ht
    have := hmono Set.self_mem_Ici ht ht
    simp only [m] at this
    simp at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have := hpos (-x) (by linarith)
    rw [Real.cos_neg] at this
    have e1 : (-x) ^ 2 = x ^ 2 := by ring
    have e2 : (-x) ^ 4 = x ^ 4 := by ring
    rw [e1, e2] at this
    exact this

/-- The cubic truncation error of `sin` is Lipschitz with constant `m⁴/24` on `[−m, m]`. -/
@[tmio T, powerlib_foundation] private theorem abs_sinCubic_sub_le {x y m : ℝ} (hx : |x| ≤ m)
    (hy : |y| ≤ m) :
    |(Real.sin x - (x - x ^ 3 / 6)) - (Real.sin y - (y - y ^ 3 / 6))| ≤ m ^ 4 / 24 * |x - y| := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hx
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Real.sin u - (u - u ^ 3 / 6)) (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (s := Icc (-m) m) (C := m ^ 4 / 24)
    (fun u _ => by
      have hd : HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2))
          u := by
        have := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub
          ((hasDerivAt_pow 3 u).div_const 6))
        exact this.congr_deriv (by push_cast; ring)
      exact hd.hasDerivWithinAt)
    (fun u hu => by
      have h1 := cos_le_quartic u
      have h2 := Real.one_sub_sq_div_two_le_cos (x := u)
      have hu' : |u| ≤ m := abs_le.mpr hu
      have h3 : u ^ 4 ≤ m ^ 4 := by
        rw [show u ^ 4 = |u| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
        exact pow_le_pow_left₀ (abs_nonneg _) hu' 4
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg u])
    (convex_Icc _ _) (abs_le.mp hy) (abs_le.mp hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- **The truncation remainder is Lipschitz in the angle**: for `|x|, |y| ≤ m`, `ε ≥ 0`,
`|R(x) − R(y)| ≤ ω_n²((1 + ε) m⁴/24 + ε m²/2) |x − y|`. -/
@[tmio M, powerlib_domain] theorem abs_remainder_sub_le {ωn ε Ω t x y m : ℝ} (hε : 0 ≤ ε)
    (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |remainder ωn ε Ω t x - remainder ωn ε Ω t y| ≤
      ωn ^ 2 * ((1 + ε) * (m ^ 4 / 24) + ε * (m ^ 2 / 2)) * |x - y| := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hx
  have hc := Real.abs_cos_le_one (Ω * t)
  have hs := abs_sinCubic_sub_le hx hy
  have h3 : |x ^ 3 - y ^ 3| ≤ 3 * m ^ 2 * |x - y| := by
    have e : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
    rw [e, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hx2 : x ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : y ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hxy : |x * y| ≤ m ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hm
    calc |x ^ 2 + x * y + y ^ 2| ≤ |x ^ 2| + |x * y| + |y ^ 2| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ m ^ 2 + m ^ 2 + m ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg y)]
          gcongr
      _ = 3 * m ^ 2 := by ring
  have e : remainder ωn ε Ω t x - remainder ωn ε Ω t y =
      ωn ^ 2 * ((1 + ε * Real.cos (Ω * t)) *
        ((Real.sin x - (x - x ^ 3 / 6)) - (Real.sin y - (y - y ^ 3 / 6))) -
        ε * Real.cos (Ω * t) * (x ^ 3 - y ^ 3) / 6) := by
    simp only [remainder]; ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg ωn), mul_assoc (ωn ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ωn)
  obtain ⟨hcl, hcu⟩ := abs_le.mp hc
  have h1 : |1 + ε * Real.cos (Ω * t)| ≤ 1 + ε := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : |ε * Real.cos (Ω * t)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hε]; nlinarith
  calc |(1 + ε * Real.cos (Ω * t)) * ((Real.sin x - (x - x ^ 3 / 6)) -
        (Real.sin y - (y - y ^ 3 / 6))) - ε * Real.cos (Ω * t) * (x ^ 3 - y ^ 3) / 6|
      ≤ |1 + ε * Real.cos (Ω * t)| * |(Real.sin x - (x - x ^ 3 / 6)) -
          (Real.sin y - (y - y ^ 3 / 6))| + |ε * Real.cos (Ω * t)| * |x ^ 3 - y ^ 3| / 6 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    _ ≤ (1 + ε) * (m ^ 4 / 24 * |x - y|) + ε * (3 * m ^ 2 * |x - y|) / 6 := by
        gcongr
    _ = ((1 + ε) * (m ^ 4 / 24) + ε * (m ^ 2 / 2)) * |x - y| := by ring

@[tmio T, powerlib_foundation] private theorem pos_ofReal_mul (ν s : ℝ) (w : ℂ) (t : ℝ) :
    pos ν ((s : ℂ) * w) t = s * pos ν w t := by
  simp only [pos, mul_assoc, Complex.re_ofReal_mul]

/-- **The scaled truncation remainder is Lipschitz of second order** on the disc `‖w‖ ≤ r`:
`‖qrem w − qrem w'‖ ≤ ε² (ω_n²/ν)((1 + ε) r⁴/24 + r²/2) ‖w − w'‖`. -/
@[tmio M, powerlib_domain] theorem norm_qrem_sub_le {ωn ν ε r : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    {w w' : ℂ} (hw : ‖w‖ ≤ r) (hw' : ‖w'‖ ≤ r) (t : ℝ) :
    ‖qrem ωn ν ε w t - qrem ωn ν ε w' t‖ ≤
      ε ^ 2 * (ωn ^ 2 / ν * ((1 + ε) * (r ^ 4 / 24) + r ^ 2 / 2)) * ‖w - w'‖ := by
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  set δ := pos ν (((√ε : ℝ) : ℂ) * w) t with hδ
  set δ' := pos ν (((√ε : ℝ) : ℂ) * w') t with hδ'
  have hδm : |δ| ≤ √ε * r := by
    rw [hδ, pos_ofReal_mul, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left ((abs_pos_le' ν w t).trans hw) hs0.le
  have hδm' : |δ'| ≤ √ε * r := by
    rw [hδ', pos_ofReal_mul, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left ((abs_pos_le' ν w' t).trans hw') hs0.le
  have hδδ : |δ - δ'| ≤ √ε * ‖w - w'‖ := by
    rw [hδ, hδ', pos_ofReal_mul, pos_ofReal_mul, ← mul_sub, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left (abs_pos_sub_le' ν w w' t) hs0.le
  have hR := abs_remainder_sub_le (ωn := ωn) (Ω := 2 * ν) (t := t) hε.le hδm hδm'
  have hn : ‖qrem ωn ν ε w t - qrem ωn ν ε w' t‖ =
      |remainder ωn ε (2 * ν) t δ - remainder ωn ε (2 * ν) t δ'| / (√ε * ν) := by
    simp only [qrem, ← hδ, ← hδ']
    rw [← mul_sub, ← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul,
      norm_exp_neg_I, norm_inv, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hν.le, Real.norm_eq_abs]
    field_simp
  rw [hn, div_le_iff₀ (by positivity)]
  refine hR.trans ?_
  have hm4 : (√ε * r) ^ 4 = ε ^ 2 * r ^ 4 := by
    rw [mul_pow, show √ε ^ 4 = (√ε ^ 2) ^ 2 by ring, hs2]
  have hm2 : (√ε * r) ^ 2 = ε * r ^ 2 := by rw [mul_pow, hs2]
  rw [hm4, hm2]
  calc ωn ^ 2 * ((1 + ε) * (ε ^ 2 * r ^ 4 / 24) + ε * (ε * r ^ 2 / 2)) * |δ - δ'|
      ≤ ωn ^ 2 * ((1 + ε) * (ε ^ 2 * r ^ 4 / 24) + ε * (ε * r ^ 2 / 2)) * (√ε * ‖w - w'‖) := by
        gcongr
    _ = ε ^ 2 * (ωn ^ 2 / ν * ((1 + ε) * (r ^ 4 / 24) + r ^ 2 / 2)) * ‖w - w'‖ * (√ε * ν) := by
        field_simp

/-- The detuning part is Lipschitz on the disc `‖w‖ ≤ r` with constant `(|d|/ν)(r²/2 + 1)`. -/
@[tmio M, powerlib_domain] theorem norm_detuneRem_sub_le {d ν r : ℝ} (hν : 0 < ν) {w w' : ℂ}
    (hw : ‖w‖ ≤ r) (hw' : ‖w'‖ ≤ r) (t : ℝ) :
    ‖detuneRem d ν w t - detuneRem d ν w' t‖ ≤ |d| / ν * (r ^ 2 / 2 + 1) * ‖w - w'‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  set x := pos ν w t
  set y := pos ν w' t
  have hx : |x| ≤ r := (abs_pos_le' ν w t).trans hw
  have hy : |y| ≤ r := (abs_pos_le' ν w' t).trans hw'
  have hxy : |x - y| ≤ ‖w - w'‖ := abs_pos_sub_le' ν w w' t
  have hc := Real.abs_cos_le_one (2 * ν * t)
  simp only [detuneRem]
  rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul, norm_exp_neg_I,
    Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_of_pos hν]
  have e : x ^ 3 / 6 - Real.cos (2 * ν * t) * x - (y ^ 3 / 6 - Real.cos (2 * ν * t) * y) =
      (x - y) * ((x ^ 2 + x * y + y ^ 2) / 6 - Real.cos (2 * ν * t)) := by ring
  rw [e, abs_mul]
  have hq : |(x ^ 2 + x * y + y ^ 2) / 6 - Real.cos (2 * ν * t)| ≤ r ^ 2 / 2 + 1 := by
    have hx2 : x ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : y ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hxy2 : |x * y| ≤ r ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hr
    obtain ⟨hcl, hcu⟩ := abs_le.mp hc
    obtain ⟨hxyl, hxyu⟩ := abs_le.mp hxy2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  calc 1 * (|d| / ν) * (|x - y| * |(x ^ 2 + x * y + y ^ 2) / 6 - Real.cos (2 * ν * t)|) * 1
      ≤ 1 * (|d| / ν) * (‖w - w'‖ * (r ^ 2 / 2 + 1)) * 1 := by gcongr
    _ = |d| / ν * (r ^ 2 / 2 + 1) * ‖w - w'‖ := by ring

/-- The detuning part is bounded on the disc `‖w‖ ≤ r` by `(|d|/ν)(r³/6 + r)`. -/
@[tmio M, powerlib_domain] theorem norm_detuneRem_le {d ν r : ℝ} (hν : 0 < ν) {w : ℂ}
    (hw : ‖w‖ ≤ r) (t : ℝ) : ‖detuneRem d ν w t‖ ≤ |d| / ν * (r ^ 3 / 6 + r) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  have hx : |pos ν w t| ≤ r := (abs_pos_le' ν w t).trans hw
  have hc := Real.abs_cos_le_one (2 * ν * t)
  simp only [detuneRem]
  rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_I, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hν]
  have h1 : |pos ν w t ^ 3 / 6 - Real.cos (2 * ν * t) * pos ν w t| ≤ r ^ 3 / 6 + r := by
    calc |pos ν w t ^ 3 / 6 - Real.cos (2 * ν * t) * pos ν w t|
        ≤ |pos ν w t ^ 3 / 6| + |Real.cos (2 * ν * t) * pos ν w t| := abs_sub _ _
      _ = |pos ν w t| ^ 3 / 6 + |Real.cos (2 * ν * t)| * |pos ν w t| := by
          rw [abs_div, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ ≤ r ^ 3 / 6 + 1 * r := by
          gcongr
      _ = r ^ 3 / 6 + r := by ring
  calc 1 * (|d| / ν) * |pos ν w t ^ 3 / 6 - Real.cos (2 * ν * t) * pos ν w t| * 1
      ≤ 1 * (|d| / ν) * (r ^ 3 / 6 + r) * 1 := by gcongr
    _ = |d| / ν * (r ^ 3 / 6 + r) := by ring

/-- The Lipschitz constant of `rfull` on the disc of radius `r` (for `ω_n² ≤ K`, `0 < ε ≤ 1`). -/
def rLip (ν d K r : ℝ) : ℝ := |d| / ν * (r ^ 2 / 2 + 1) + K / ν * (r ^ 4 / 12 + r ^ 2 / 2)

/-- The bound of `rfull` on the disc of radius `r` (for `ω_n² ≤ K`, `0 < ε ≤ 1`). -/
def rBound (ν d K r : ℝ) : ℝ := |d| / ν * (r ^ 3 / 6 + r) + K / ν * (r ^ 5 / 60 + r ^ 3 / 6)

@[tmio M, powerlib_domain] theorem norm_rfull_sub_le {ωn ν d ε K r : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : ωn ^ 2 ≤ K) {w w' : ℂ} (hw : ‖w‖ ≤ r) (hw' : ‖w'‖ ≤ r)
    (t : ℝ) : ‖rfull ωn ν d ε w t - rfull ωn ν d ε w' t‖ ≤ rLip ν d K r * ‖w - w'‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  have h1 := norm_detuneRem_sub_le (d := d) hν hw hw' t
  have h2 := norm_qrem_sub_le (ωn := ωn) hν hε hw hw' t
  have e : rfull ωn ν d ε w t - rfull ωn ν d ε w' t = (detuneRem d ν w t - detuneRem d ν w' t) +
      ((ε ^ 2)⁻¹ : ℝ) • (qrem ωn ν ε w t - qrem ωn ν ε w' t) := by
    simp only [rfull, smul_sub]; abel
  rw [e]
  have h3 : ‖((ε ^ 2)⁻¹ : ℝ) • (qrem ωn ν ε w t - qrem ωn ν ε w' t)‖ ≤
      K / ν * (r ^ 4 / 12 + r ^ 2 / 2) * ‖w - w'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε ^ 2)⁻¹ * ‖qrem ωn ν ε w t - qrem ωn ν ε w' t‖
        ≤ (ε ^ 2)⁻¹ * (ε ^ 2 * (ωn ^ 2 / ν * ((1 + ε) * (r ^ 4 / 24) + r ^ 2 / 2)) * ‖w - w'‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ωn ^ 2 / ν * ((1 + ε) * (r ^ 4 / 24) + r ^ 2 / 2) * ‖w - w'‖ := by field_simp
      _ ≤ K / ν * (r ^ 4 / 12 + r ^ 2 / 2) * ‖w - w'‖ := by
          have hK0 : 0 ≤ K := (sq_nonneg _).trans hK
          have ha : ωn ^ 2 / ν ≤ K / ν := div_le_div_of_nonneg_right hK hν.le
          have hb : (1 + ε) * (r ^ 4 / 24) + r ^ 2 / 2 ≤ r ^ 4 / 12 + r ^ 2 / 2 := by
            nlinarith [pow_nonneg hr 4]
          have hc : ωn ^ 2 / ν * ((1 + ε) * (r ^ 4 / 24) + r ^ 2 / 2) ≤
              K / ν * (r ^ 4 / 12 + r ^ 2 / 2) :=
            mul_le_mul ha hb (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  calc _ ≤ |d| / ν * (r ^ 2 / 2 + 1) * ‖w - w'‖ + K / ν * (r ^ 4 / 12 + r ^ 2 / 2) * ‖w - w'‖ :=
        (norm_add_le _ _).trans (add_le_add h1 h3)
    _ = rLip ν d K r * ‖w - w'‖ := by rw [rLip]; ring

@[tmio M, powerlib_domain] theorem norm_rfull_le {ωn ν d ε K r : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : ωn ^ 2 ≤ K) {w : ℂ} (hw : ‖w‖ ≤ r) (t : ℝ) :
    ‖rfull ωn ν d ε w t‖ ≤ rBound ν d K r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  have h1 := norm_detuneRem_le (d := d) hν hw t
  have h2 := ParametricSaturation.remainder_le (R := r - 1) (w := w) hν hε ωn (by linarith) t
  have h3 : ‖((ε ^ 2)⁻¹ : ℝ) • qrem ωn ν ε w t‖ ≤ K / ν * (r ^ 5 / 60 + r ^ 3 / 6) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε ^ 2)⁻¹ * ‖qrem ωn ν ε w t‖
        ≤ (ε ^ 2)⁻¹ * (ε * (ε * ParametricSaturation.remConst ωn ν ε (r - 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ParametricSaturation.remConst ωn ν ε (r - 1) := by field_simp
      _ ≤ K / ν * (r ^ 5 / 60 + r ^ 3 / 6) := by
          simp only [ParametricSaturation.remConst, sub_add_cancel]
          have hK0 : 0 ≤ K := (sq_nonneg _).trans hK
          have ha : ωn ^ 2 / ν ≤ K / ν := div_le_div_of_nonneg_right hK hν.le
          have hb : (1 + ε) * r ^ 5 / 120 + r ^ 3 / 6 ≤ r ^ 5 / 60 + r ^ 3 / 6 := by
            nlinarith [pow_nonneg hr 5]
          exact mul_le_mul ha hb (by positivity) (by positivity)
  calc ‖rfull ωn ν d ε w t‖ ≤ ‖detuneRem d ν w t‖ + ‖((ε ^ 2)⁻¹ : ℝ) • qrem ωn ν ε w t‖ :=
        norm_add_le _ _
    _ ≤ rBound ν d K r := by rw [rBound]; linarith

@[tmio T, powerlib_foundation] private theorem exp_period (ν t : ℝ) (hν : 0 < ν) :
    Complex.exp (-(((ν * (t + 2 * Real.pi / ν) : ℝ) : ℂ) * I)) =
      Complex.exp (-(((ν * t : ℝ) : ℂ) * I)) := by
  have h : ν * (t + 2 * Real.pi / ν) = ν * t + 2 * Real.pi := by field_simp
  rw [h, show -(((ν * t + 2 * Real.pi : ℝ) : ℂ) * I) = -(((ν * t : ℝ) : ℂ) * I) -
    2 * Real.pi * I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

@[tmio T, powerlib_foundation] private theorem pos_period {ν : ℝ} (hν : 0 < ν) (w : ℂ) (t : ℝ) :
    pos ν w (t + 2 * Real.pi / ν) = pos ν w t := by
  have he : Complex.exp (((ν * (t + 2 * Real.pi / ν) : ℝ) : ℂ) * I) =
      Complex.exp (((ν * t : ℝ) : ℂ) * I) := by
    have h : ν * (t + 2 * Real.pi / ν) = ν * t + 2 * Real.pi := by field_simp
    rw [h, show ((ν * t + 2 * Real.pi : ℝ) : ℂ) * I = ((ν * t : ℝ) : ℂ) * I +
      2 * Real.pi * I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [pos, he]

@[tmio T, powerlib_foundation] private theorem cos_period {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    Real.cos (2 * ν * (t + 2 * Real.pi / ν)) = Real.cos (2 * ν * t) := by
  rw [show 2 * ν * (t + 2 * Real.pi / ν) = 2 * ν * t + (2 : ℕ) * (2 * Real.pi) by
    field_simp; push_cast; ring]
  exact Real.cos_periodic.nat_mul 2 _

@[tmio M, powerlib_domain] theorem rfull_periodic {ωn ν d ε : ℝ} (hν : 0 < ν) (w : ℂ) (t : ℝ) :
    rfull ωn ν d ε w (t + 2 * Real.pi / ν) = rfull ωn ν d ε w t := by
  simp only [rfull, detuneRem, qrem, remainder, pos_period hν, cos_period hν, exp_period ν t hν]

@[tmio M, powerlib_domain] theorem continuous_rfull (ωn ν d ε : ℝ) :
    Continuous fun q : ℂ × ℝ => rfull ωn ν d ε q.1 q.2 := by
  simp only [rfull, detuneRem, qrem, remainder, pos]
  fun_prop

/-! ## The cut-off fields in the real coordinates `(Re w, Im w)` -/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

@[tmio T, powerlib_foundation] private theorem norm_complexIso_symm (x : ℝ²) :
    ‖PhasePlane.complexIso.symm x‖ = ‖x‖ := by
  have h := PhasePlane.complexIso.norm_map (PhasePlane.complexIso.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- A field on `ℂ` read in the real coordinates `(Re w, Im w)`. -/
def realField (g : ℂ → ℝ → ℂ) (x : ℝ²) (t : ℝ) : ℝ² := PhasePlane.complexIso (g (PhasePlane.complexIso.symm x) t)

/-- **The hypotheses of `Averaging.kbm_first_order` survive the real coordinates.** -/
@[tmio T, powerlib_foundation] theorem realField_hyp {g : ℂ → ℝ → ℂ} {T ℓ M : ℝ}
    (hg : 0 < T ∧ 0 ≤ ℓ ∧ Continuous (Function.uncurry g) ∧ (∀ x t, g x (t + T) = g x t) ∧
      (∀ x y t, ‖g x t - g y t‖ ≤ ℓ * ‖x - y‖) ∧ ∀ x t, ‖g x t‖ ≤ M) :
    0 < T ∧ 0 ≤ ℓ ∧ Continuous (Function.uncurry (realField g)) ∧
      (∀ x t, realField g x (t + T) = realField g x t) ∧
      (∀ x y t, ‖realField g x t - realField g y t‖ ≤ ℓ * ‖x - y‖) ∧
      ∀ x t, ‖realField g x t‖ ≤ M := by
  refine ⟨hg.1, hg.2.1, ?_, fun x t => by simp only [realField, hg.2.2.2.1], fun x y t => ?_,
    fun x t => ?_⟩
  · have : Function.uncurry (realField g) =
        (fun q : ℂ × ℝ => PhasePlane.complexIso (g q.1 q.2)) ∘ fun q : ℝ² × ℝ => (PhasePlane.complexIso.symm q.1, q.2) := by
      funext q; rfl
    rw [this]
    exact (PhasePlane.complexIso.continuous.comp hg.2.2.1).comp
      ((PhasePlane.complexIso.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  · simp only [realField]
    rw [← map_sub, PhasePlane.complexIso.norm_map, ← norm_complexIso_symm (x - y), map_sub]
    exact hg.2.2.2.2.1 _ _ _
  · simp only [realField]
    rw [PhasePlane.complexIso.norm_map]
    exact hg.2.2.2.2.2 _ _

/-- The period average commutes with the real coordinates. -/
@[tmio T, powerlib_foundation] theorem fieldAverage_realField {g : ℂ → ℝ → ℂ} {T : ℝ}
    (hg : ∀ w, Continuous (g w)) (x : ℝ²) :
    Averaging.fieldAverage (realField g) T x =
      PhasePlane.complexIso (Averaging.fieldAverage g T (PhasePlane.complexIso.symm x)) := by
  simp only [Averaging.fieldAverage, realField, map_smul]
  congr 1
  exact ContinuousLinearMap.intervalIntegral_comp_comm PhasePlane.complexIso.toContinuousLinearEquiv.toContinuousLinearMap
    ((hg _).intervalIntegrable _ _)

/-- The derivative of a field read in the real coordinates. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_realField {g : ℂ → ℝ → ℂ} {D : ℂ →L[ℝ] ℂ}
    {x : ℝ²} {t : ℝ} (h : HasFDerivAt (fun w => g w t) D (PhasePlane.complexIso.symm x)) :
    HasFDerivAt (fun y => realField g y t)
      (PhasePlane.complexIso.toContinuousLinearEquiv.toContinuousLinearMap.comp (D.comp PhasePlane.complexIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
  PhasePlane.complexIso.toContinuousLinearEquiv.hasFDerivAt.comp x (h.comp x PhasePlane.complexIso.symm.toContinuousLinearEquiv.hasFDerivAt)

/-- The real-coordinate conjugate of an operator has the same norm bound. -/
@[tmio T, powerlib_foundation] theorem norm_conj_complexIso_le (D : ℂ →L[ℝ] ℂ) :
    ‖PhasePlane.complexIso.toContinuousLinearEquiv.toContinuousLinearMap.comp (D.comp PhasePlane.complexIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  change ‖PhasePlane.complexIso (D (PhasePlane.complexIso.symm h))‖ ≤ ‖D‖ * ‖h‖
  rw [PhasePlane.complexIso.norm_map, ← norm_complexIso_symm h]
  exact D.le_opNorm _

/-! ## The scaled swing model in the hypotheses of Bogoliubov's theorem -/

/-- The averaged amplitude field of the limit field: `σ = b/2`, `Δ = d/(2ν)`, `c = jν/4`,
`η = 0`, `β = −ν/16` (`ParametricSaturation.averaged_swing` with `ω_n = ν`). -/
abbrev limitAmp (b d ν : ℝ) : ℂ → ℂ :=
  ampField (b / 2) (d / (2 * ν)) (I * ((ν / 4 : ℝ) : ℂ)) 0 (-ν / 16)

/-- The Jacobian of the averaged limit field at `w` in the real coordinates `(Re w, Im w)`. -/
abbrev limitJac (b d ν : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ampJacobian (b / 2) (d / (2 * ν)) (I * ((ν / 4 : ℝ) : ℂ)) 0 (-ν / 16) (PhasePlane.complexIso w)

/-- The period average of the limit field is the averaged limit amplitude field. -/
@[tmio M, powerlib_foundation] theorem fieldAverage_limitField {b d ν : ℝ} (hν : 0 < ν) (w : ℂ) :
    Averaging.fieldAverage (limitField b d ν) (2 * Real.pi / ν) w = limitAmp b d ν w := by
  rw [limitField, DuffingMathieu.fieldAverage_vdpField hν]
  have e1 : (ν ^ 2 - (ν ^ 2 - d)) / (2 * ν) = d / (2 * ν) := by ring
  have e2 : ν ^ 2 / (4 * ν) = ν / 4 := by field_simp
  have e3 : 3 * (-(ν ^ 2) / 6) / (8 * ν) = -ν / 16 := by field_simp; ring
  rw [e1, e2, e3]

/-- The cut-off limit field. -/
abbrev limitCut (b d ν ρc : ℝ) : ℂ → ℝ → ℂ :=
  DuffingMathieu.cutField b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν ρc

/-- The cut-off second-order part. -/
def rCut (ωn ν d ε ρc : ℝ) (w : ℂ) (t : ℝ) : ℂ := rfull ωn ν d ε (DuffingMathieu.clampC ρc w) t

@[tmio M, powerlib_domain] theorem rCut_hyp {ωn ν d ε K ρc : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hK : ωn ^ 2 ≤ K) (hρc : 0 ≤ ρc) :
    0 < 2 * Real.pi / ν ∧ 0 ≤ rLip ν d K (2 * ρc) ∧
      Continuous (Function.uncurry (rCut ωn ν d ε ρc)) ∧
      (∀ x t, rCut ωn ν d ε ρc x (t + 2 * Real.pi / ν) = rCut ωn ν d ε ρc x t) ∧
      (∀ x y t, ‖rCut ωn ν d ε ρc x t - rCut ωn ν d ε ρc y t‖ ≤ rLip ν d K (2 * ρc) * ‖x - y‖) ∧
      ∀ x t, ‖rCut ωn ν d ε ρc x t‖ ≤ rBound ν d K (2 * ρc) := by
  have hK0 : 0 ≤ K := (sq_nonneg _).trans hK
  refine ⟨by positivity, by rw [rLip]; positivity, ?_, fun x t => rfull_periodic hν _ t,
    fun x y t => ?_, fun x t => norm_rfull_le hν hε hε1 hK (DuffingMathieu.norm_clampC_le hρc x) t⟩
  · have : Function.uncurry (rCut ωn ν d ε ρc) = (fun q : ℂ × ℝ => rfull ωn ν d ε q.1 q.2) ∘
        fun q : ℂ × ℝ => (DuffingMathieu.clampC ρc q.1, q.2) := by funext q; rfl
    rw [this]
    exact (continuous_rfull ωn ν d ε).comp
      (((DuffingMathieu.continuous_clampC ρc).comp continuous_fst).prodMk continuous_snd)
  · refine (norm_rfull_sub_le hν hε hε1 hK (DuffingMathieu.norm_clampC_le hρc x)
      (DuffingMathieu.norm_clampC_le hρc y) t).trans ?_
    exact mul_le_mul_of_nonneg_left (DuffingMathieu.norm_clampC_sub_le ρc x y)
      (by rw [rLip]; positivity)

/-- The derivative of the cut-off limit field in the real coordinates. -/
def limitDeriv (b d ν : ℝ) (x : ℝ²) (t : ℝ) : ℝ² →L[ℝ] ℝ² :=
  PhasePlane.complexIso.toContinuousLinearEquiv.toContinuousLinearMap.comp ((vdpDeriv b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν (PhasePlane.complexIso.symm x)
    t).comp PhasePlane.complexIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[tmio T, powerlib_foundation] private theorem clampC_eventually {ρc : ℝ} {w : ℂ} (hw : ‖w‖ < ρc) :
    ∀ᶠ z in 𝓝 w, DuffingMathieu.clampC ρc z = z := by
  filter_upwards [Metric.ball_mem_nhds w (sub_pos.mpr hw)] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  apply DuffingMathieu.clampC_of_norm_le
  have := norm_le_norm_add_norm_sub' z w
  linarith [norm_sub_rev z w]

@[tmio M, powerlib_foundation] theorem hasFDerivAt_limitCut {b d ν ρc : ℝ} {x : ℝ²}
    (hx : ‖x‖ < ρc) (t : ℝ) :
    HasFDerivAt (fun y => realField (limitCut b d ν ρc) y t) (limitDeriv b d ν x t) x := by
  apply hasFDerivAt_realField
  have hw : ‖PhasePlane.complexIso.symm x‖ < ρc := by rw [norm_complexIso_symm]; exact hx
  refine (hasFDerivAt_vdpField b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν (PhasePlane.complexIso.symm x)
    t).congr_of_eventuallyEq ?_
  filter_upwards [clampC_eventually hw] with z hz
  simp only [limitCut, DuffingMathieu.cutField, hz]

@[tmio M, powerlib_foundation] theorem norm_limitDeriv_sub_le {b d ν r : ℝ} (hν : 0 < ν)
    {x y : ℝ²} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (t : ℝ) :
    ‖limitDeriv b d ν x t - limitDeriv b d ν y t‖ ≤ ν * r * ‖x - y‖ := by
  have e : limitDeriv b d ν x t - limitDeriv b d ν y t =
      PhasePlane.complexIso.toContinuousLinearEquiv.toContinuousLinearMap.comp ((vdpDeriv b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν (PhasePlane.complexIso.symm x)
        t - vdpDeriv b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν (PhasePlane.complexIso.symm y) t).comp
        PhasePlane.complexIso.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    simp only [limitDeriv, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [e]
  refine (norm_conj_complexIso_le _).trans ?_
  have h := norm_vdpDeriv_sub_le (b := b) (k₀ := ν ^ 2 - d) (k₁ := ν ^ 2) (γ := -(ν ^ 2) / 6) hν
    (r := r) (z := PhasePlane.complexIso.symm x) (w := PhasePlane.complexIso.symm y) (by rw [norm_complexIso_symm]; exact hx)
    (by rw [norm_complexIso_symm]; exact hy) t
  rw [← map_sub, norm_complexIso_symm] at h
  refine h.trans (le_of_eq ?_)
  rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg ν)]
  field_simp; ring

@[tmio M, powerlib_foundation] theorem continuous_limitDeriv (b d ν : ℝ) (x : ℝ²) :
    Continuous (limitDeriv b d ν x) := by
  refine continuous_clm_apply.mpr fun h => ?_
  simp only [limitDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact PhasePlane.complexIso.continuous.comp ((continuous_clm_apply.mp (continuous_vdpDeriv _ _ _ _ _ _)) _)

/-- Near the averaged state the period average of the cut-off field in real coordinates is the
real averaged limit field `ampSystem`. -/
@[tmio M, powerlib_foundation] theorem fieldAverage_limitCut {b d ν ρc : ℝ} (hν : 0 < ν)
    {x : ℝ²} (hx : ‖x‖ ≤ ρc) :
    Averaging.fieldAverage (realField (limitCut b d ν ρc)) (2 * Real.pi / ν) x =
      ampSystem (b / 2) (d / (2 * ν)) (I * ((ν / 4 : ℝ) : ℂ)) 0 (-ν / 16) x := by
  rw [fieldAverage_realField (fun w => Averaging.PeriodicField.continuous_snd
    (DuffingMathieu.cutField_hyp (b := b) (k₀ := ν ^ 2 - d) (k₁ := ν ^ 2)
      (γ := -(ν ^ 2) / 6) hν (ρ := ρc) ((norm_nonneg _).trans hx)) w)]
  have hw : ‖PhasePlane.complexIso.symm x‖ ≤ ρc := by rw [norm_complexIso_symm]; exact hx
  have e : Averaging.fieldAverage (limitCut b d ν ρc) (2 * Real.pi / ν) (PhasePlane.complexIso.symm x) =
      Averaging.fieldAverage (limitField b d ν) (2 * Real.pi / ν) (PhasePlane.complexIso.symm x) := by
    simp only [Averaging.fieldAverage, limitCut, DuffingMathieu.cutField,
      DuffingMathieu.clampC_of_norm_le hw]
  rw [e, fieldAverage_limitField hν, ← Saturation.complexIso_ampField,
    LinearIsometryEquiv.apply_symm_apply]

/-- At a phase-locked state `w*` (`‖w*‖ < ρc`) the averaged cut-off field in real coordinates
vanishes and has the derivative `limitJac b d ν w*`. -/
@[tmio M, powerlib_foundation] theorem averaged_limitCut_at {b d ν ρc : ℝ} (hν : 0 < ν)
    {wstar : ℂ} (hw0 : limitAmp b d ν wstar = 0) (hρc : ‖wstar‖ < ρc) :
    Averaging.fieldAverage (realField (limitCut b d ν ρc)) (2 * Real.pi / ν) (PhasePlane.complexIso wstar) = 0 ∧
      HasFDerivAt (Averaging.fieldAverage (realField (limitCut b d ν ρc)) (2 * Real.pi / ν))
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (limitJac b d ν wstar)) (PhasePlane.complexIso wstar) := by
  have hy : ‖PhasePlane.complexIso wstar‖ < ρc := by rw [PhasePlane.complexIso.norm_map]; exact hρc
  refine ⟨?_, ?_⟩
  · rw [fieldAverage_limitCut hν hy.le, Saturation.complexIso_ampField]
    show PhasePlane.complexIso (limitAmp b d ν wstar) = 0
    rw [hw0, map_zero]
  · refine (Saturation.hasFDerivAt_ampSystem _ _ _ _ _ _).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (PhasePlane.complexIso wstar) (sub_pos.mpr hy)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    apply fieldAverage_limitCut hν
    have := norm_le_norm_add_norm_sub' x (PhasePlane.complexIso wstar)
    linarith [norm_sub_rev x (PhasePlane.complexIso wstar)]

@[tmio T, powerlib_foundation] private theorem toEuclideanCLM_inv_apply
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.det ≠ 0) (v : ℝ²) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J⁻¹ v) = v ∧
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J⁻¹
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J v) = v := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have h1 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J *
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  have h2 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J⁻¹ *
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]
  exact ⟨DFunLike.congr_fun h1 v, DFunLike.congr_fun h2 v⟩

/-- **The scaled swing model has a periodic solution near every nondegenerate phase-locked
state** (Bogoliubov's second theorem `Averaging.exists_periodic_orbit` in the real coordinates
of the cut-off scaled model). -/
@[tmio M, powerlib_domain] theorem scaled_orbit {b d ν : ℝ} (hν : 0 < ν) {wstar : ℂ}
    (hw0 : limitAmp b d ν wstar = 0) (hdet : (limitJac b d ν wstar).det ≠ 0) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ C * ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ωn : ℝ,
      ωn ^ 2 = ν ^ 2 - ε * d →
      ∃ x : ℝ → ℝ², (∀ t, HasDerivAt x (ε • realField (limitCut b d ν (‖wstar‖ + 3)) (x t) t +
          ε ^ 2 • realField (rCut ωn ν d ε (‖wstar‖ + 3)) (x t) t) t) ∧
        (∀ t, x (t + 2 * Real.pi / ν) = x t) ∧ ∀ t, ‖x t - PhasePlane.complexIso wstar‖ ≤ C * ε := by
  set ρc := ‖wstar‖ + 3 with hρc
  have hρc0 : 0 ≤ ρc := by positivity
  set T := 2 * Real.pi / ν with hT
  have hT0 : 0 < T := by positivity
  set ℓ := DuffingMathieu.lipConst b (ν ^ 2 - d) (ν ^ 2) (-(ν ^ 2) / 6) ν (2 * ρc) with hℓ
  set M := ℓ * (2 * ρc) with hM
  set K := ν ^ 2 + |d| with hK
  set ℓr := rLip ν d K (2 * ρc) with hℓr
  set Mr := rBound ν d K (2 * ρc) with hMr
  set L₂ := ν * (‖wstar‖ + 1) with hL₂
  set J := limitJac b d ν wstar with hJ
  set B := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) J⁻¹ with hB
  set r₀ := min (1 / 2) (1 / (4 * ‖B‖ * L₂ + 1)) with hr₀
  have hf := realField_hyp (DuffingMathieu.cutField_hyp (b := b) (k₀ := ν ^ 2 - d) (k₁ := ν ^ 2)
    (γ := -(ν ^ 2) / 6) hν hρc0)
  have hℓ0 : 0 ≤ ℓ := hf.2.1
  have hM0 : 0 ≤ M := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hℓr0 : 0 ≤ ℓr := by rw [hℓr, rLip]; positivity
  have hMr0 : 0 ≤ Mr := by rw [hMr, rBound]; positivity
  have hL₂0 : 0 ≤ L₂ := by positivity
  set CS := Averaging.stroboConst ℓ M Mr T with hCS
  set LS := Averaging.stroboLip ℓ ℓr L₂ M Mr T with hLS
  have hCS0 : 0 ≤ CS := by rw [hCS, Averaging.stroboConst]; positivity
  have hLS0 : 0 ≤ LS := by rw [hLS, Averaging.stroboLip]; positivity
  set C := 2 * ‖B‖ * CS / T + (M + Mr) * T with hC
  have hC0 : 0 ≤ C := by positivity
  set ε₀ := min (min 1 (1 / (2 * (M + Mr) * T + 1)))
    (min (T / (4 * ‖B‖ * LS + 1)) (min (r₀ * T / (2 * ‖B‖ * CS + 1)) (1 / (C + 1)))) with hε₀
  have hr₀0 : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hε₀0 : 0 < ε₀ := by positivity
  refine ⟨ε₀, C, hε₀0, hC0, ?_, ?_⟩
  · have h1 : ε₀ ≤ 1 / (C + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))
    calc C * ε₀ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left h1 hC0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  intro ε hε hεε₀ ωn hωn
  have hε1 : ε ≤ 1 := hεε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKω : ωn ^ 2 ≤ K := by
    rw [hωn, hK]
    have : -(ε * d) ≤ |d| := by
      have h1 : |ε * d| ≤ |d| := by
        rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_left (abs_nonneg _) hε1
      linarith [neg_abs_le (ε * d)]
    linarith
  have hr := realField_hyp (rCut_hyp (d := d) hν hε hε1 hKω hρc0)
  obtain ⟨h0, hA⟩ := averaged_limitCut_at (b := b) (d := d) (ρc := ρc) hν hw0 (by linarith)
  have hAB := fun v => (toEuclideanCLM_inv_apply hdet v).1
  have hBA := fun v => (toEuclideanCLM_inv_apply hdet v).2
  have hball : ∀ x : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ‖x‖ ≤ ‖wstar‖ + 1 := by
    intro x hx
    have := norm_le_norm_add_norm_sub' x (PhasePlane.complexIso wstar)
    rw [PhasePlane.complexIso.norm_map] at this
    linarith
  have hD : ∀ x : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ∀ t,
      HasFDerivAt (fun y => realField (limitCut b d ν ρc) y t) (limitDeriv b d ν x t) x :=
    fun x hx t => hasFDerivAt_limitCut (by linarith [hball x hx]) t
  have hDl : ∀ x y : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ‖y - PhasePlane.complexIso wstar‖ ≤ 1 → ∀ t,
      ‖limitDeriv b d ν x t - limitDeriv b d ν y t‖ ≤ L₂ * ‖x - y‖ :=
    fun x y hx hy t => norm_limitDeriv_sub_le hν (hball x hx) (hball y hy) t
  have hερ : 2 * ε * (M + Mr) * T ≤ 1 := by
    have h1 : ε ≤ 1 / (2 * (M + Mr) * T + 1) := hεε₀.trans ((min_le_left _ _).trans
      (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have e : ε * (2 * (M + Mr) * T + 1) = 2 * ε * (M + Mr) * T + ε := by ring
    linarith
  have hεL : 4 * ε * ‖B‖ * LS ≤ T := by
    have h1 : ε ≤ T / (4 * ‖B‖ * LS + 1) := hεε₀.trans ((min_le_right _ _).trans
      (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have e : ε * (4 * ‖B‖ * LS + 1) = 4 * ε * ‖B‖ * LS + ε := by ring
    linarith
  have hεC : 2 * ε * ‖B‖ * CS ≤ r₀ * T := by
    have h1 : ε ≤ r₀ * T / (2 * ‖B‖ * CS + 1) := hεε₀.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    have e : ε * (2 * ‖B‖ * CS + 1) = 2 * ε * ‖B‖ * CS + ε := by ring
    linarith
  have hr₀L : 4 * ‖B‖ * L₂ * r₀ ≤ 1 := by
    have h1 : r₀ ≤ 1 / (4 * ‖B‖ * L₂ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have e : r₀ * (4 * ‖B‖ * L₂ + 1) = 4 * ‖B‖ * L₂ * r₀ + r₀ := by ring
    linarith
  have hr₀ρ : 2 * r₀ ≤ 1 := by
    have := min_le_left (1 / 2 : ℝ) (1 / (4 * ‖B‖ * L₂ + 1))
    linarith
  obtain ⟨x, hx, hper, hbd, -⟩ := Averaging.exists_periodic_orbit hf hr one_pos hL₂0 hD hDl
    (continuous_limitDeriv b d ν _) h0 hA hAB hBA hr₀0 hr₀ρ hr₀L hε hε1 hερ hεL hεC
  exact ⟨x, hx, hper, fun t => (hbd t).trans (le_of_eq (by rw [hC]; ring))⟩

/-- A solution of the cut-off real system that stays in the disc `‖x‖ ≤ ρc` is, in complex
coordinates, a solution of the scaled limit form of the swing model. -/
@[tmio M, powerlib_domain] theorem uncut_of_real {b d ν ωn ε ρc : ℝ} {x : ℝ → ℝ²} (t : ℝ)
    (hx : HasDerivAt x (ε • realField (limitCut b d ν ρc) (x t) t +
      ε ^ 2 • realField (rCut ωn ν d ε ρc) (x t) t) t) (hxb : ‖x t‖ ≤ ρc) :
    HasDerivAt (fun t => PhasePlane.complexIso.symm (x t))
      (ε • limitField b d ν (PhasePlane.complexIso.symm (x t)) t +
        ε ^ 2 • rfull ωn ν d ε (PhasePlane.complexIso.symm (x t)) t) t := by
  have h := PhasePlane.complexIso.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hx
  have hw : ‖PhasePlane.complexIso.symm (x t)‖ ≤ ρc := by rw [norm_complexIso_symm]; exact hxb
  have hsymm (z : ℂ) :
      PhasePlane.complexIso.symm.toContinuousLinearEquiv
          (PhasePlane.complexIso z) = z := by
    exact PhasePlane.complexIso.symm_apply_apply z
  convert h using 1
  · rfl
  · rw [ContinuousLinearEquiv.coe_coe, map_add, map_smul, map_smul]
    simp only [realField, hsymm, limitCut, rCut,
      DuffingMathieu.cutField, DuffingMathieu.clampC_of_norm_le hw]

@[tmio T, powerlib_foundation] private theorem vel_period {ν : ℝ} (hν : 0 < ν) (w : ℂ) (t : ℝ) :
    vel ν w (t + 2 * Real.pi / ν) = vel ν w t := by
  have he : Complex.exp (((ν * (t + 2 * Real.pi / ν) : ℝ) : ℂ) * I) =
      Complex.exp (((ν * t : ℝ) : ℂ) * I) := by
    have h : ν * (t + 2 * Real.pi / ν) = ν * t + 2 * Real.pi := by field_simp
    rw [h, show ((ν * t + 2 * Real.pi : ℝ) : ℂ) * I = ((ν * t : ℝ) : ℂ) * I +
      2 * Real.pi * I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [vel, he]

/-- The swing solution carried by a periodic solution `x` of the cut-off real system that stays
within `C ε ≤ 1` of `PhasePlane.complexIso w*`: `δ = pos ν (√ε w) t`, `δ̇ = vel ν (√ε w) t`, `w = PhasePlane.complexIso⁻¹ x`. -/
@[tmio M, powerlib_domain] theorem swing_orbit_of_real (hp : p.Pos) {ν b d ε C : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) (hb : 2 * p.dampingRatio * natFreq p = ε * b)
    (hd : natFreq p ^ 2 = ν ^ 2 - ε * d) {wstar : ℂ} {x : ℝ → ℝ²}
    (hx : ∀ t, HasDerivAt x (ε • realField (limitCut b d ν (‖wstar‖ + 3)) (x t) t +
      ε ^ 2 • realField (rCut (natFreq p) ν d ε (‖wstar‖ + 3)) (x t) t) t)
    (hper : ∀ t, x (t + 2 * Real.pi / ν) = x t) (hbd : ∀ t, ‖x t - PhasePlane.complexIso wstar‖ ≤ C * ε)
    (hCε : C * ε ≤ 1) :
    (∀ t, HasDerivAt (fun t => pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t)
      (vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t) t) ∧
    (∀ t, HasDerivAt (fun t => vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t)
      ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel
        (pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t)
        (vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t)) t) ∧
    (∀ t, pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x (t + 2 * Real.pi / ν))) (t + 2 * Real.pi / ν) =
        pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t ∧
      vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x (t + 2 * Real.pi / ν))) (t + 2 * Real.pi / ν) =
        vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t) ∧
    ∀ t, |pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t)) t -
      √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε * √ε := by
  have hxb : ∀ t, ‖x t‖ ≤ ‖wstar‖ + 3 := by
    intro t
    have := norm_le_norm_add_norm_sub' (x t) (PhasePlane.complexIso wstar)
    rw [PhasePlane.complexIso.norm_map] at this
    linarith [hbd t]
  have hw := fun t => uncut_of_real t (hx t) (hxb t)
  have hsw := fun t => swing_of_scaled hp hν hε hb hd (w := fun t => PhasePlane.complexIso.symm (x t)) t (hw t)
  refine ⟨fun t => (hsw t).1, fun t => (hsw t).2, fun t => ?_, fun t => ?_⟩
  · rw [hper t]
    exact ⟨pos_period hν _ t, vel_period hν _ t⟩
  · have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
    have e : √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re =
        pos ν (((√ε : ℝ) : ℂ) * wstar) t := by rw [pos_ofReal_mul]; rfl
    rw [e]
    refine (abs_pos_sub_le' ν _ _ t).trans ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    have h1 : ‖PhasePlane.complexIso.symm (x t) - wstar‖ ≤ C * ε := by
      have : PhasePlane.complexIso.symm (x t) - wstar = PhasePlane.complexIso.symm (x t - PhasePlane.complexIso wstar) := by
        simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
      rw [this, norm_complexIso_symm]
      exact hbd t
    calc √ε * ‖PhasePlane.complexIso.symm (x t) - wstar‖ ≤ √ε * (C * ε) := mul_le_mul_of_nonneg_left h1 hs0
      _ = C * ε * √ε := by ring

/-- **The saturated half-frequency oscillation is a periodic solution of the swing model.**
Let `w*` be a nondegenerate phase-locked state of the averaged limit amplitude equation,
`limitAmp b d ν w* = 0` (`σ = b/2`, `Δ = d/(2ν)`, `c = jν/4`, `β = −ν/16`) with
`det (limitJac b d ν w*) ≠ 0`. There are `ε₀ > 0` and `C ≥ 0` (depending on `b, d, ν, w*` only)
such that for every depth `0 < ε ≤ ε₀` and every machine `p` in the weakly nonlinear scaling
`2ξω_n = εb`, `ω_n² = ν² − εd`, TR-110's swing model with `K_s(t) = K_s(1 + ε cos 2νt)` has a
solution `(δ, δ̇)` that is periodic with period `2π/ν` (twice the pump period) and satisfies
`|δ(t) − √ε Re(w* e^{jνt})| ≤ C ε √ε` for ALL `t` — a sustained subharmonic oscillation of the
swing model itself, not of an averaged equation (`scaled_orbit`, `swing_orbit_of_real`). -/
@[tmio M, powerlib_domain] theorem subharmonic_orbit {b d ν : ℝ} (hν : 0 < ν) {wstar : ℂ}
    (hw0 : limitAmp b d ν wstar = 0) (hdet : (limitJac b d ν wstar).det ≠ 0) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      2 * p.dampingRatio * natFreq p = ε * b → natFreq p ^ 2 = ν ^ 2 - ε * d →
      ∃ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) ∧
        (∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t) ∧
        (∀ t, δ (t + 2 * Real.pi / ν) = δ t ∧ δ' (t + 2 * Real.pi / ν) = δ' t) ∧
        ∀ t, |δ t - √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε * √ε := by
  obtain ⟨ε₀, C, hε₀, hC, hCε₀, horb⟩ := scaled_orbit hν hw0 hdet
  refine ⟨ε₀, C, hε₀, hC, fun ε hε hεε₀ p hp hb hd => ?_⟩
  obtain ⟨x, hx, hper, hbd⟩ := horb ε hε hεε₀ (natFreq p) hd
  have hCε : C * ε ≤ 1 := (mul_le_mul_of_nonneg_left hεε₀ hC).trans hCε₀
  obtain ⟨h1, h2, h3, h4⟩ := swing_orbit_of_real hp hν hε hb hd hx hper hbd hCε
  exact ⟨_, _, h1, h2, h3, h4⟩

/-! ## Stability of the subharmonic orbit in the swing model -/

@[tmio M, powerlib_foundation] private theorem vdp_pos_vel {ν : ℝ} (hν : ν ≠ 0) (z : ℂ) (t : ℝ) :
    vdp ν t (pos ν z t) (vel ν z t) = z := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have h1 : (((pos ν z t : ℝ) : ℂ) - (((vel ν z t) / ν : ℝ) : ℂ) * I) =
      z * Complex.exp (((ν * t : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp [pos]
    · simp [vel]; field_simp
  rw [vdp, h1, ← mul_assoc, mul_comm _ z, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

@[tmio M, powerlib_foundation] private theorem vdp_sub (ν t x x' y y' : ℝ) :
    vdp ν t (x - y) (x' - y') = vdp ν t x x' - vdp ν t y y' := by
  simp only [vdp]; push_cast; ring

/-- Solutions of a globally Lipschitz field exist from every initial time. -/
@[tmio T, powerlib_foundation] private theorem exists_solution_from {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {K : NNReal}
    (hc : Continuous (Function.uncurry v)) (hl : ∀ t, LipschitzWith K (v t)) (τ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x τ = x₀ ∧ ∀ t, HasDerivAt x (v t (x t)) t := by
  have hc' : Continuous (Function.uncurry fun s y => v (s + τ) y) :=
    hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  obtain ⟨y, hy0, hy⟩ := DuffingMathieu.exists_global_solution hc' (fun s => hl (s + τ)) x₀
  refine ⟨fun t => y (t - τ), by simp [hy0], fun t => ?_⟩
  have h := (hy (t - τ)).comp_sub_const t τ
  simpa [sub_add_cancel] using h

/-- The swing field `(δ, δ̇) ↦ (δ̇, accel)` is globally Lipschitz (sup norm on `ℝ × ℝ`). -/
@[tmio M, powerlib_domain] theorem swing_field_lipschitz (hp : p.Pos) (ε Ω t : ℝ) :
    LipschitzWith (Real.toNNReal (1 + (|2 * p.dampingRatio * natFreq p| +
      natFreq p ^ 2 * (1 + |ε|))))
      (fun q : ℝ × ℝ => (q.2, (frozen p (modKs p ε Ω) t).toSwing.accel q.1 q.2)) := by
  set c := |2 * p.dampingRatio * natFreq p| + natFreq p ^ 2 * (1 + |ε|) with hc
  have hc0 : 0 ≤ c := by positivity
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [Prod.dist_eq, Real.dist_eq, ParametricSaturation.accel_eq hp]
  have hd1 : |q.1 - q'.1| ≤ max |q.1 - q'.1| |q.2 - q'.2| := le_max_left _ _
  have hd2 : |q.2 - q'.2| ≤ max |q.1 - q'.1| |q.2 - q'.2| := le_max_right _ _
  have hs := Real.abs_sin_sub_sin_le q.1 q'.1
  have hcos : |1 + ε * Real.cos (Ω * t)| ≤ 1 + |ε| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    have := Real.abs_cos_le_one (Ω * t)
    nlinarith [abs_nonneg ε]
  have hacc : |-(2 * p.dampingRatio * natFreq p * q.2 +
      natFreq p ^ 2 * (1 + ε * Real.cos (Ω * t)) * Real.sin q.1) -
      -(2 * p.dampingRatio * natFreq p * q'.2 +
        natFreq p ^ 2 * (1 + ε * Real.cos (Ω * t)) * Real.sin q'.1)| ≤
      c * max |q.1 - q'.1| |q.2 - q'.2| := by
    have e : -(2 * p.dampingRatio * natFreq p * q.2 +
        natFreq p ^ 2 * (1 + ε * Real.cos (Ω * t)) * Real.sin q.1) -
        -(2 * p.dampingRatio * natFreq p * q'.2 +
          natFreq p ^ 2 * (1 + ε * Real.cos (Ω * t)) * Real.sin q'.1) =
        -(2 * p.dampingRatio * natFreq p * (q.2 - q'.2) +
          natFreq p ^ 2 * (1 + ε * Real.cos (Ω * t)) * (Real.sin q.1 - Real.sin q'.1)) := by
      ring
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 * p.dampingRatio * natFreq p),
      abs_mul (natFreq p ^ 2 * (1 + ε * Real.cos (Ω * t))), abs_mul (natFreq p ^ 2),
      abs_of_nonneg (sq_nonneg (natFreq p))]
    calc |2 * p.dampingRatio * natFreq p| * |q.2 - q'.2| +
          natFreq p ^ 2 * |1 + ε * Real.cos (Ω * t)| * |Real.sin q.1 - Real.sin q'.1|
        ≤ |2 * p.dampingRatio * natFreq p| * max |q.1 - q'.1| |q.2 - q'.2| +
            natFreq p ^ 2 * (1 + |ε|) * max |q.1 - q'.1| |q.2 - q'.2| := by
          gcongr
          exact hs.trans hd1
      _ = c * max |q.1 - q'.1| |q.2 - q'.2| := by rw [hc]; ring
  apply max_le
  · calc |q.2 - q'.2| ≤ max |q.1 - q'.1| |q.2 - q'.2| := hd2
      _ ≤ (1 + c) * max |q.1 - q'.1| |q.2 - q'.2| := by nlinarith [abs_nonneg (q.2 - q'.2)]
  · calc _ ≤ c * max |q.1 - q'.1| |q.2 - q'.2| := hacc
      _ ≤ (1 + c) * max |q.1 - q'.1| |q.2 - q'.2| := by nlinarith [abs_nonneg (q.2 - q'.2)]

/-- **Uniqueness for the swing model on an interval**: two solutions on `[τ, T₁]` with the same
angle and speed at `τ` agree on `[τ, T₁]` (the field is globally Lipschitz). -/
@[tmio M, powerlib_domain] theorem swing_unique_Icc (hp : p.Pos) {ε Ω τ T₁ : ℝ}
    {δ₁ δ₁' δ₂ δ₂' : ℝ → ℝ} (h1 : ∀ t ∈ Icc τ T₁, HasDerivAt δ₁ (δ₁' t) t)
    (h1' : ∀ t ∈ Icc τ T₁,
      HasDerivAt δ₁' ((frozen p (modKs p ε Ω) t).toSwing.accel (δ₁ t) (δ₁' t)) t)
    (h2 : ∀ t ∈ Icc τ T₁, HasDerivAt δ₂ (δ₂' t) t)
    (h2' : ∀ t ∈ Icc τ T₁,
      HasDerivAt δ₂' ((frozen p (modKs p ε Ω) t).toSwing.accel (δ₂ t) (δ₂' t)) t)
    (h0 : δ₁ τ = δ₂ τ) (h0' : δ₁' τ = δ₂' τ) : ∀ t ∈ Icc τ T₁, δ₁ t = δ₂ t ∧ δ₁' t = δ₂' t := by
  set v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q =>
    (q.2, (frozen p (modKs p ε Ω) t).toSwing.accel q.1 q.2) with hv
  have hder : ∀ (a a' : ℝ → ℝ), (∀ t ∈ Icc τ T₁, HasDerivAt a (a' t) t) →
      (∀ t ∈ Icc τ T₁,
        HasDerivAt a' ((frozen p (modKs p ε Ω) t).toSwing.accel (a t) (a' t)) t) →
      ∀ t ∈ Icc τ T₁, HasDerivAt (fun t => (a t, a' t)) (v t (a t, a' t)) t :=
    fun a a' ha ha' t ht => (ha t ht).prodMk (ha' t ht)
  intro t ht
  have hEq := ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => univ) (a := τ) (b := T₁)
    (f := fun t => (δ₁ t, δ₁' t)) (g := fun t => (δ₂ t, δ₂' t))
    (fun s _ => (swing_field_lipschitz hp ε Ω s).lipschitzOnWith)
    (fun s hs => (hder δ₁ δ₁' h1 h1' s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder δ₁ δ₁' h1 h1' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (fun s hs => (hder δ₂ δ₂' h2 h2' s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder δ₂ δ₂' h2 h2' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by simp [h0, h0']) ht
  exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

/-- **Global solutions of the swing model**: from every angle and speed at `t = 0`. -/
@[tmio M, powerlib_domain] theorem exists_swing_solution (hp : p.Pos) (ε Ω a a' : ℝ) :
    ∃ δ δ' : ℝ → ℝ, δ 0 = a ∧ δ' 0 = a' ∧ (∀ t, HasDerivAt δ (δ' t) t) ∧
      ∀ t, HasDerivAt δ' ((frozen p (modKs p ε Ω) t).toSwing.accel (δ t) (δ' t)) t := by
  have hc : Continuous (Function.uncurry fun (t : ℝ) (q : ℝ × ℝ) =>
      (q.2, (frozen p (modKs p ε Ω) t).toSwing.accel q.1 q.2)) := by
    have e : (Function.uncurry fun (t : ℝ) (q : ℝ × ℝ) =>
        (q.2, (frozen p (modKs p ε Ω) t).toSwing.accel q.1 q.2)) = fun r : ℝ × (ℝ × ℝ) =>
        (r.2.2, -(2 * p.dampingRatio * natFreq p * r.2.2 +
          natFreq p ^ 2 * (1 + ε * Real.cos (Ω * r.1)) * Real.sin r.2.1)) := by
      funext r
      simp only [Function.uncurry, ParametricSaturation.accel_eq hp]
    rw [e]
    fun_prop
  obtain ⟨q, hq0, hq⟩ := DuffingMathieu.exists_global_solution hc
    (fun t => swing_field_lipschitz hp ε Ω t) (a, a')
  refine ⟨fun t => (q t).1, fun t => (q t).2, by simp [hq0], by simp [hq0], fun t => ?_,
    fun t => ?_⟩
  · exact (hasFDerivAt_fst.comp_hasDerivAt t (hq t))
  · exact (hasFDerivAt_snd.comp_hasDerivAt t (hq t))

/-- The transfer of an attraction estimate of the cut-off real system to the swing model. -/
@[tmio M, powerlib_domain] private theorem transfer_stable (hp : p.Pos) {ν b d ε ρc K β δ₀ : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hb : 2 * p.dampingRatio * natFreq p = ε * b)
    (hd : natFreq p ^ 2 = ν ^ 2 - ε * d) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    {x₂ : ℝ → ℝ²} (hin : ∀ t, ‖x₂ t‖ + K * δ₀ ≤ ρc)
    (hex : ∀ τ (y₀ : ℝ²), ∃ x : ℝ → ℝ², x τ = y₀ ∧
      ∀ t, HasDerivAt x (ε • realField (limitCut b d ν ρc) (x t) t +
        ε ^ 2 • realField (rCut (natFreq p) ν d ε ρc) (x t) t) t)
    (hstab : ∀ x : ℝ → ℝ², (∀ t, HasDerivAt x (ε • realField (limitCut b d ν ρc) (x t) t +
      ε ^ 2 • realField (rCut (natFreq p) ν d ε ρc) (x t) t) t) → ∀ τ, ‖x τ - x₂ τ‖ ≤ δ₀ →
      ∀ t, τ ≤ t → ‖x t - x₂ t‖ ≤ K * Real.exp (-(β * ε * (t - τ))) * ‖x τ - x₂ τ‖)
    {δ δ' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t)
    (hδ' : ∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t)
    {τ : ℝ} (hτ : ‖vdp ν τ (δ τ - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ)) τ)
        (δ' τ - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ)) τ)‖ ≤ √ε * δ₀)
    {t : ℝ} (ht : τ ≤ t) :
    ‖vdp ν t (δ t - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ t)) t)
        (δ' t - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ t)) t)‖ ≤
      K * Real.exp (-(β * ε * (t - τ))) *
        ‖vdp ν τ (δ τ - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ)) τ)
          (δ' τ - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ)) τ)‖ := by
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs0' : ((√ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hdev : ∀ s, vdp ν s (δ s - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ s)) s)
      (δ' s - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ s)) s) =
      vdp ν s (δ s) (δ' s) - ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ s) := fun s => by
    rw [vdp_sub, vdp_pos_vel hν.ne']
  set w0 : ℂ := ((√ε : ℝ) : ℂ)⁻¹ * vdp ν τ (δ τ) (δ' τ) with hw0
  have hsw0 : ((√ε : ℝ) : ℂ) * w0 = vdp ν τ (δ τ) (δ' τ) := by rw [hw0]; field_simp
  obtain ⟨x, hxτ, hx⟩ := hex τ (PhasePlane.complexIso w0)
  -- the deviation of the amplitudes is the swing deviation divided by `√ε`
  have hnorm : ∀ s, ‖x s - x₂ s‖ * √ε =
      ‖((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x s) - ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ s)‖ := by
    intro s
    rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      norm_complexIso_symm, mul_comm]
  have hdevτ : vdp ν τ (δ τ - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ)) τ)
      (δ' τ - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ)) τ) =
      ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x τ) - ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ τ) := by
    rw [hdev, hxτ, LinearIsometryEquiv.symm_apply_apply, hsw0]
  have hx0 : ‖x τ - x₂ τ‖ ≤ δ₀ := by
    have h := hnorm τ
    rw [← hdevτ] at h
    have : ‖x τ - x₂ τ‖ * √ε ≤ δ₀ * √ε := by rw [h, mul_comm δ₀]; exact hτ
    exact le_of_mul_le_mul_right this hs0
  have hst := hstab x hx τ hx0
  have hbx : ∀ s, τ ≤ s → ‖x s‖ ≤ ρc := by
    intro s hs
    have h1 := hst s hs
    have h2 : Real.exp (-(β * ε * (s - τ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ β * ε * (s - τ) := by have := sub_nonneg.mpr hs; positivity
      linarith)
    have h3 : ‖x s - x₂ s‖ ≤ K * δ₀ := by
      calc ‖x s - x₂ s‖ ≤ K * Real.exp (-(β * ε * (s - τ))) * ‖x τ - x₂ τ‖ := h1
        _ ≤ K * 1 * δ₀ := by gcongr
        _ = K * δ₀ := by ring
    have := norm_le_norm_add_norm_sub' (x s) (x₂ s)
    linarith [hin s]
  -- the swing solution through the cut-off solution
  have hw := fun s (hs : τ ≤ s) => uncut_of_real s (hx s) (hbx s hs)
  have hsw := fun s (hs : τ ≤ s) =>
    swing_of_scaled hp hν hε hb hd (w := fun t => PhasePlane.complexIso.symm (x t)) s (hw s hs)
  have hpos0 : pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x τ)) τ = δ τ := by
    rw [hxτ, LinearIsometryEquiv.symm_apply_apply, hsw0, DuffingMathieu.pos_vdp]
  have hvel0 : vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x τ)) τ = δ' τ := by
    rw [hxτ, LinearIsometryEquiv.symm_apply_apply, hsw0, DuffingMathieu.vel_vdp hν.ne']
  have huniq := swing_unique_Icc hp (T₁ := t) (fun s hs => (hsw s hs.1).1)
    (fun s hs => (hsw s hs.1).2) (fun s _ => hδ s) (fun s _ => hδ' s) hpos0 hvel0 t ⟨ht, le_rfl⟩
  have hdevt : vdp ν t (δ t - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ t)) t)
      (δ' t - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ t)) t) =
      ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x t) - ((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ t) := by
    rw [hdev, ← huniq.1, ← huniq.2, vdp_pos_vel hν.ne']
  rw [hdevt, hdevτ, ← hnorm t, ← hnorm τ]
  have h := hst t ht
  calc ‖x t - x₂ t‖ * √ε ≤ K * Real.exp (-(β * ε * (t - τ))) * ‖x τ - x₂ τ‖ * √ε :=
        mul_le_mul_of_nonneg_right h hs0.le
    _ = K * Real.exp (-(β * ε * (t - τ))) * (‖x τ - x₂ τ‖ * √ε) := by ring

/-- **The subharmonic orbit of a Hurwitz phase-locked state is exponentially stable in the swing
model.** If the Jacobian `limitJac b d ν w*` of the averaged limit amplitude field at the locked
state `w*` is Hurwitz, there are `ε₀, δ₀, K, β > 0` and `C ≥ 0` such that for every
`0 < ε ≤ ε₀` and every machine in the scaling `2ξω_n = εb`, `ω_n² = ν² − εd`, the swing model has
the `2π/ν`-periodic solution `(δ_ε, δ̇_ε)` of `subharmonic_orbit`, and every solution `(δ, δ̇)` of
the swing model whose phase-plane deviation `‖vdp ν τ (δ − δ_ε) (δ̇ − δ̇_ε)‖ =
|(δ − δ_ε) − j(δ̇ − δ̇_ε)/ν|` at a time `τ` is at most `√ε δ₀` converges to it:
`‖vdp ν t (δ − δ_ε) (δ̇ − δ̇_ε)‖ ≤ K e^{−βε(t − τ)} ‖vdp ν τ (δ − δ_ε) (δ̇ − δ̇_ε)‖` for all
`t ≥ τ` (`Averaging.exp_stable_of_hurwitz` on the scaled model, `swing_unique_Icc`). -/
@[tmio M, powerlib_domain] theorem subharmonic_orbit_stable {b d ν : ℝ} (hν : 0 < ν) {wstar : ℂ}
    (hw0 : limitAmp b d ν wstar = 0) (hJ : LinearSystems.IsHurwitz (limitJac b d ν wstar)) :
    ∃ ε₀ C δ₀ K β : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ 0 < δ₀ ∧ 0 < K ∧ 0 < β ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      2 * p.dampingRatio * natFreq p = ε * b → natFreq p ^ 2 = ν ^ 2 - ε * d →
      ∃ δε δε' : ℝ → ℝ, (∀ t, HasDerivAt δε (δε' t) t) ∧
        (∀ t, HasDerivAt δε' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δε t) (δε' t)) t) ∧
        (∀ t, δε (t + 2 * Real.pi / ν) = δε t ∧ δε' (t + 2 * Real.pi / ν) = δε' t) ∧
        (∀ t, |δε t - √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε * √ε) ∧
        ∀ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) →
          (∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t) →
          ∀ τ, ‖vdp ν τ (δ τ - δε τ) (δ' τ - δε' τ)‖ ≤ √ε * δ₀ →
          ∀ t, τ ≤ t → ‖vdp ν t (δ t - δε t) (δ' t - δε' t)‖ ≤
            K * Real.exp (-(β * ε * (t - τ))) * ‖vdp ν τ (δ τ - δε τ) (δ' τ - δε' τ)‖ := by
  have hdet : (limitJac b d ν wstar).det ≠ 0 := (Criteria.isUnit_det_of_isHurwitz hJ).ne_zero
  obtain ⟨ε₁, C, hε₁, hC, hCε₁, horb⟩ := scaled_orbit hν hw0 hdet
  set ρc := ‖wstar‖ + 3 with hρc
  have hρc0 : 0 ≤ ρc := by positivity
  set K := ν ^ 2 + |d| with hKdef
  have hf := realField_hyp (DuffingMathieu.cutField_hyp (b := b) (k₀ := ν ^ 2 - d) (k₁ := ν ^ 2)
    (γ := -(ν ^ 2) / 6) hν hρc0)
  obtain ⟨-, hA⟩ := averaged_limitCut_at (b := b) (d := d) (ρc := ρc) hν hw0 (by linarith)
  have hball : ∀ x : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ‖x‖ ≤ ‖wstar‖ + 1 := by
    intro x hx
    have := norm_le_norm_add_norm_sub' x (PhasePlane.complexIso wstar)
    rw [PhasePlane.complexIso.norm_map] at this
    linarith
  have hD : ∀ x : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ∀ t,
      HasFDerivAt (fun y => realField (limitCut b d ν ρc) y t) (limitDeriv b d ν x t) x :=
    fun x hx t => hasFDerivAt_limitCut (by linarith [hball x hx]) t
  have hDl : ∀ x y : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ‖y - PhasePlane.complexIso wstar‖ ≤ 1 → ∀ t,
      ‖limitDeriv b d ν x t - limitDeriv b d ν y t‖ ≤ ν * (‖wstar‖ + 1) * ‖x - y‖ :=
    fun x y hx hy t => norm_limitDeriv_sub_le hν (hball x hx) (hball y hy) t
  obtain ⟨ε₂, δ₁, K', β, hε₂, hδ₁, hK', hβ, hstab⟩ := Averaging.exp_stable_of_hurwitz hf one_pos
    (by positivity) hD hDl (continuous_limitDeriv b d ν _) hA hJ
    (ℓr := rLip ν d K (2 * ρc)) (Mr := rBound ν d K (2 * ρc))
    (by rw [rLip]; positivity) (by rw [rBound]; positivity)
  set δ₀ := min δ₁ (1 / (K' + 1)) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ₁ (by positivity)
  set ε₀ := min (min ε₁ ε₂) (min 1 (δ₀ / (C + 1))) with hε₀
  refine ⟨ε₀, C, δ₀, K', β, by positivity, hC, hδ₀0, hK', hβ, ?_⟩
  intro ε hε hεε₀ p hp hb hd
  have hε1 : ε ≤ 1 := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₁ : ε ≤ ε₁ := hεε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₂ : ε ≤ ε₂ := hεε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCδ : C * ε ≤ δ₀ := by
    have h1 : ε ≤ δ₀ / (C + 1) := hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have e : ε * (C + 1) = C * ε + ε := by ring
    linarith
  have hKω : natFreq p ^ 2 ≤ K := by
    rw [hd, hKdef]
    have h1 : |ε * d| ≤ |d| := by
      rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_left (abs_nonneg _) hε1
    linarith [neg_abs_le (ε * d)]
  have hr := realField_hyp (rCut_hyp (d := d) hν hε hε1 hKω hρc0)
  obtain ⟨x₂, hx₂, hper, hbd⟩ := horb ε hε hεε₁ (natFreq p) hd
  have hCε : C * ε ≤ 1 := (mul_le_mul_of_nonneg_left hεε₁ hC).trans hCε₁
  obtain ⟨h1, h2, h3, h4⟩ := swing_orbit_of_real hp hν hε hb hd hx₂ hper hbd hCε
  refine ⟨_, _, h1, h2, h3, h4, fun δ δ' hδ hδ' τ hτ t ht => ?_⟩
  have hz : ∀ t, ‖x₂ t - PhasePlane.complexIso wstar‖ ≤ δ₁ := fun t =>
    (hbd t).trans (hCδ.trans (min_le_left _ _))
  have hstab' := hstab ε hε hεε₂ _ hr
  have hin : ∀ t, ‖x₂ t‖ + K' * δ₀ ≤ ρc := by
    intro t
    have h5 : K' * δ₀ ≤ 1 := by
      have : δ₀ ≤ 1 / (K' + 1) := min_le_right _ _
      calc K' * δ₀ ≤ K' * (1 / (K' + 1)) := mul_le_mul_of_nonneg_left this hK'.le
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h6 := norm_le_norm_add_norm_sub' (x₂ t) (PhasePlane.complexIso wstar)
    rw [PhasePlane.complexIso.norm_map] at h6
    have h7 := hbd t
    linarith
  have hex : ∀ τ (y₀ : ℝ²), ∃ x : ℝ → ℝ², x τ = y₀ ∧
      ∀ t, HasDerivAt x (ε • realField (limitCut b d ν ρc) (x t) t +
        ε ^ 2 • realField (rCut (natFreq p) ν d ε ρc) (x t) t) t := fun τ y₀ =>
    exists_solution_from (Averaging.full_field_continuous hf.2.2.1 hr.2.2.1 ε)
      (fun t => Averaging.field_lipschitzWith hf.2.2.2.2.1 hr.2.2.2.2.1 hf.2.1 hr.2.1 hε.le t) τ y₀
  exact transfer_stable hp hν hε hb hd hK'.le hβ.le hin hex
    (fun x hx τ hτ => hstab' x x₂ hx hx₂ hz τ (hτ.trans (min_le_left _ _))) hδ hδ' hτ ht

/-! ## Instability of the subharmonic orbit in the swing model -/

/-- The first time a continuous function reaches a level. -/
@[tmio T, powerlib_foundation] private theorem exists_first_hit {g : ℝ → ℝ} (hg : Continuous g)
    {a t c : ℝ} (hat : a ≤ t) (ha : g a < c) (ht : c ≤ g t) :
    ∃ s ∈ Icc a t, c ≤ g s ∧ ∀ u ∈ Icc a s, g u ≤ c := by
  set S := Icc a t ∩ g ⁻¹' Ici c with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hg)
  have hSne : S.Nonempty := ⟨t, ⟨hat, le_rfl⟩, ht⟩
  have hSbdd : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  have hsS : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  have hbefore : ∀ u ∈ Ico a (sInf S), g u < c := by
    intro u hu
    by_contra h
    push Not at h
    exact absurd (csInf_le hSbdd ⟨⟨hu.1, hu.2.le.trans hsS.1.2⟩, h⟩) (not_le.mpr hu.2)
  have has : a < sInf S := by
    rcases eq_or_lt_of_le hsS.1.1 with h | h
    · exfalso
      have : c ≤ g (sInf S) := hsS.2
      rw [← h] at this
      linarith
    · exact h
  have hle : g (sInf S) ≤ c := by
    have hcl : sInf S ∈ closure (Ico a (sInf S)) := by
      rw [closure_Ico has.ne]; exact ⟨has.le, le_rfl⟩
    exact (hg.continuousWithinAt (s := Ico a (sInf S))).closure_le hcl continuousWithinAt_const
      fun u hu => (hbefore u hu).le
  refine ⟨sInf S, hsS.1, hsS.2, fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu.2 with h | h
  · rw [h]; exact hle
  · exact (hbefore u ⟨hu.1, h⟩).le

/-- **The subharmonic orbit of a locked state with an unstable averaged Jacobian is unstable in
the swing model.** If the Jacobian `limitJac b d ν w*` of a nondegenerate locked state has a
characteristic root `μ` with `Re μ > 0` (e.g. the saddle branch, negative determinant), there are
`ε₀, δ₀ > 0` and `C ≥ 0` such that for every `0 < ε ≤ ε₀` and every machine in the scaling
`2ξω_n = εb`, `ω_n² = ν² − εd`, the `2π/ν`-periodic swing solution `(δ_ε, δ̇_ε)` of
`subharmonic_orbit` is unstable: for every `η > 0` some solution of the swing model starts within
`√ε η` of it in the phase-plane norm `|Δδ − jΔδ̇/ν|` and later reaches the distance `√ε δ₀`
(`Averaging.unstable_of_root` on the scaled model). -/
@[tmio M, powerlib_domain] theorem subharmonic_orbit_unstable {b d ν : ℝ} (hν : 0 < ν)
    {wstar : ℂ} (hw0 : limitAmp b d ν wstar = 0) (hdet : (limitJac b d ν wstar).det ≠ 0)
    {μ : ℂ} (hroot : (Linear.characteristicMatrix (limitJac b d ν wstar) μ).det = 0)
    (hμ : 0 < μ.re) :
    ∃ ε₀ C δ₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      2 * p.dampingRatio * natFreq p = ε * b → natFreq p ^ 2 = ν ^ 2 - ε * d →
      ∃ δε δε' : ℝ → ℝ, (∀ t, HasDerivAt δε (δε' t) t) ∧
        (∀ t, HasDerivAt δε' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δε t) (δε' t)) t) ∧
        (∀ t, δε (t + 2 * Real.pi / ν) = δε t ∧ δε' (t + 2 * Real.pi / ν) = δε' t) ∧
        (∀ t, |δε t - √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε * √ε) ∧
        ∀ η, 0 < η → ∃ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) ∧
          (∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t) ∧
          ‖vdp ν 0 (δ 0 - δε 0) (δ' 0 - δε' 0)‖ ≤ √ε * η ∧
          ∃ t, 0 ≤ t ∧ √ε * δ₀ ≤ ‖vdp ν t (δ t - δε t) (δ' t - δε' t)‖ := by
  obtain ⟨ε₁, C, hε₁, hC, hCε₁, horb⟩ := scaled_orbit hν hw0 hdet
  set ρc := ‖wstar‖ + 3 with hρc
  have hρc0 : 0 ≤ ρc := by positivity
  set K := ν ^ 2 + |d| with hKdef
  have hf := realField_hyp (DuffingMathieu.cutField_hyp (b := b) (k₀ := ν ^ 2 - d) (k₁ := ν ^ 2)
    (γ := -(ν ^ 2) / 6) hν hρc0)
  obtain ⟨-, hA⟩ := averaged_limitCut_at (b := b) (d := d) (ρc := ρc) hν hw0 (by linarith)
  have hball : ∀ x : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ‖x‖ ≤ ‖wstar‖ + 1 := by
    intro x hx
    have := norm_le_norm_add_norm_sub' x (PhasePlane.complexIso wstar)
    rw [PhasePlane.complexIso.norm_map] at this
    linarith
  have hD : ∀ x : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ∀ t,
      HasFDerivAt (fun y => realField (limitCut b d ν ρc) y t) (limitDeriv b d ν x t) x :=
    fun x hx t => hasFDerivAt_limitCut (by linarith [hball x hx]) t
  have hDl : ∀ x y : ℝ², ‖x - PhasePlane.complexIso wstar‖ ≤ 1 → ‖y - PhasePlane.complexIso wstar‖ ≤ 1 → ∀ t,
      ‖limitDeriv b d ν x t - limitDeriv b d ν y t‖ ≤ ν * (‖wstar‖ + 1) * ‖x - y‖ :=
    fun x y hx hy t => norm_limitDeriv_sub_le hν (hball x hx) (hball y hy) t
  obtain ⟨ε₂, δ₁, hε₂, hδ₁, hunst⟩ := Averaging.unstable_of_root hf one_pos (by positivity) hD hDl
    (continuous_limitDeriv b d ν _) hA hroot hμ
    (ℓr := rLip ν d K (2 * ρc)) (Mr := rBound ν d K (2 * ρc))
    (by rw [rLip]; positivity) (by rw [rBound]; positivity)
  set δ₀ := min δ₁ 1 with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ₁ one_pos
  set ε₀ := min (min ε₁ ε₂) (min 1 (δ₀ / (C + 1))) with hε₀
  refine ⟨ε₀, C, δ₀, by positivity, hC, hδ₀0, ?_⟩
  intro ε hε hεε₀ p hp hb hd
  have hε1 : ε ≤ 1 := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₁ : ε ≤ ε₁ := hεε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₂ : ε ≤ ε₂ := hεε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCδ : C * ε ≤ δ₀ := by
    have h1 : ε ≤ δ₀ / (C + 1) := hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have e : ε * (C + 1) = C * ε + ε := by ring
    linarith
  have hKω : natFreq p ^ 2 ≤ K := by
    rw [hd, hKdef]
    have h1 : |ε * d| ≤ |d| := by
      rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_left (abs_nonneg _) hε1
    linarith [neg_abs_le (ε * d)]
  have hr := realField_hyp (rCut_hyp (d := d) hν hε hε1 hKω hρc0)
  obtain ⟨x₂, hx₂, hper, hbd⟩ := horb ε hε hεε₁ (natFreq p) hd
  have hCε : C * ε ≤ 1 := (mul_le_mul_of_nonneg_left hεε₁ hC).trans hCε₁
  obtain ⟨h1, h2, h3, h4⟩ := swing_orbit_of_real hp hν hε hb hd hx₂ hper hbd hCε
  refine ⟨_, _, h1, h2, h3, h4, fun η hη => ?_⟩
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hz : ∀ t, ‖x₂ t - PhasePlane.complexIso wstar‖ ≤ δ₁ := fun t =>
    (hbd t).trans (hCδ.trans (min_le_left _ _))
  set η' := min η (δ₀ / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by positivity)
  obtain ⟨x, hx, hx0, t₀, ht₀, hesc⟩ := hunst ε hε hεε₂ _ hr x₂ hx₂ hz η' hη'0
  -- the first time the deviation reaches `δ₀`
  have hgc : Continuous fun u => ‖x u - x₂ u‖ :=
    ((continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun t => (hx₂ t).continuousAt)).norm
  obtain ⟨s, hs, hsδ, hsle⟩ := exists_first_hit hgc ht₀
    (show ‖x 0 - x₂ 0‖ < δ₀ by
      have : η' ≤ δ₀ / 2 := min_le_right _ _
      linarith)
    ((min_le_left δ₁ 1).trans hesc)
  -- up to `s` the cut-off solution carries a swing solution
  have hbx : ∀ u ∈ Icc 0 s, ‖x u‖ ≤ ρc := by
    intro u hu
    have h5 := hsle u hu
    have h6 := norm_le_norm_add_norm_sub' (x u) (x₂ u)
    have h7 := norm_le_norm_add_norm_sub' (x₂ u) (PhasePlane.complexIso wstar)
    rw [PhasePlane.complexIso.norm_map] at h7
    have h8 := hbd u
    have h9 : δ₀ ≤ 1 := min_le_right _ _
    linarith
  have hsw := fun u (hu : u ∈ Icc 0 s) =>
    swing_of_scaled hp hν hε hb hd (w := fun t => PhasePlane.complexIso.symm (x t)) u
      (uncut_of_real u (hx u) (hbx u hu))
  obtain ⟨δ, δ', hδ0, hδ0', hδ, hδ'⟩ := exists_swing_solution hp ε (2 * ν)
    (pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x 0)) 0) (vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x 0)) 0)
  have huniq := swing_unique_Icc hp (T₁ := s) (fun u hu => (hsw u hu).1)
    (fun u hu => (hsw u hu).2) (fun u _ => hδ u) (fun u _ => hδ' u) hδ0.symm hδ0'.symm
  -- the deviations in the phase-plane norm
  have hdev : ∀ u ∈ Icc 0 s, ‖vdp ν u (δ u - pos ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ u)) u)
      (δ' u - vel ν (((√ε : ℝ) : ℂ) * PhasePlane.complexIso.symm (x₂ u)) u)‖ = √ε * ‖x u - x₂ u‖ := by
    intro u hu
    rw [vdp_sub, ← (huniq u hu).1, ← (huniq u hu).2, vdp_pos_vel hν.ne', vdp_pos_vel hν.ne',
      ← mul_sub, ← map_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      norm_complexIso_symm]
  refine ⟨δ, δ', hδ, hδ', ?_, s, hs.1, ?_⟩
  · rw [hdev 0 ⟨le_rfl, hs.1⟩]
    exact mul_le_mul_of_nonneg_left (hx0.trans (min_le_left _ _)) hs0.le
  · rw [hdev s ⟨hs.1, le_rfl⟩]
    exact mul_le_mul_of_nonneg_left hsδ hs0.le

/-- **The saddle branch** (`det (limitJac b d ν w*) < 0`, the lower amplitude of
`Saturation.shift_states` in the softening case): its subharmonic orbit is unstable in the swing
model (`subharmonic_orbit_unstable` with the positive real characteristic root of
`Criteria.exists_root_re_pos_of_det`). -/
@[tmio M, powerlib_domain] theorem subharmonic_orbit_saddle {b d ν : ℝ} (hν : 0 < ν)
    {wstar : ℂ} (hw0 : limitAmp b d ν wstar = 0) (hdet : (limitJac b d ν wstar).det < 0) :
    ∃ ε₀ C δ₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p : Params, p.Pos →
      2 * p.dampingRatio * natFreq p = ε * b → natFreq p ^ 2 = ν ^ 2 - ε * d →
      ∃ δε δε' : ℝ → ℝ, (∀ t, HasDerivAt δε (δε' t) t) ∧
        (∀ t, HasDerivAt δε' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δε t) (δε' t)) t) ∧
        (∀ t, δε (t + 2 * Real.pi / ν) = δε t ∧ δε' (t + 2 * Real.pi / ν) = δε' t) ∧
        (∀ t, |δε t - √ε * (wstar * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ C * ε * √ε) ∧
        ∀ η, 0 < η → ∃ δ δ' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) ∧
          (∀ t, HasDerivAt δ' ((frozen p (modKs p ε (2 * ν)) t).toSwing.accel (δ t) (δ' t)) t) ∧
          ‖vdp ν 0 (δ 0 - δε 0) (δ' 0 - δε' 0)‖ ≤ √ε * η ∧
          ∃ t, 0 ≤ t ∧ √ε * δ₀ ≤ ‖vdp ν t (δ t - δε t) (δ' t - δε' t)‖ := by
  obtain ⟨μ, hroot, hμ⟩ := Criteria.exists_root_re_pos_of_det (limitJac b d ν wstar)
    (by simpa using hdet)
  exact subharmonic_orbit_unstable hν hw0 hdet.ne hroot hμ

end powerlib.Synchronous.SubharmonicOrbit
