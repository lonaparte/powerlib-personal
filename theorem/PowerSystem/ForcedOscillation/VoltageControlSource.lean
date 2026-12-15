import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import theorem.Attributes
import theorem.Grid.PowerFlow

/-! # A grid-forming converter whose voltage control pumps the oscillation

The droop + LPF grid-forming converter, which is exactly a virtual synchronous machine with
`M = τ_p K_R`, `D = K_R` (`GFM.DroopVSM.vsmField_eq_transport`), connected to an infinite bus `V`
through a lossless reactance `X`, with the EMF magnitude `E(t)` set by the converter's voltage
control (a modulated magnitude). The link stores `U(θ, E) = (E² + V² − 2EV cos θ)/(2X)`, and with
the active power `P = EV sin θ/X` and the reactive power at the EMF `Q_E = (E² − EV cos θ)/X`,
`dU = P dθ + Q_E d ln E`. Over a window on which the motion returns (a period of a sustained
oscillation) the active (swing) channel of the converter absorbs `∫ (P − P_ref) ω = −K_R ∫ ω²`
and the voltage control injects exactly that, `∫ Q_E Ė/E = K_R ∫ ω²`: the source of the
oscillation is the voltage control, visible only in the reactive term `Q_E d ln E` at the
converter's EMF. The infinite bus has no frequency deviation, so its dissipating energy flow is
zero.

Model boundary.
* Droop + LPF (states `θ`, `P_f`): `θ̇ = −(P_f − P_ref)/K_R`, `τ_p Ṗ_f = P(t) − P_f` with
  `P(t) = E(t) V sin θ(t)/X` (`ω_s = 0`, the frame of the infinite bus), constant `P_ref`,
  `K_R ≠ 0`, `τ_p ≠ 0`; the frequency `ω = −(P_f − P_ref)/K_R` obeys the VSM equation
  `τ_p K_R ω̇ = P_ref − P − K_R ω` (`droop_vsm`; the time-varying form of
  `GFM.DroopVSM.vsmField_eq_transport`). The energy statements are stated for the VSM form.
* Network: a lossless series reactance `X ≠ 0` to an infinite bus of constant magnitude `V` and
  frequency; the EMF magnitude `E(t)` is an arbitrary `C¹` signal with `E(t) ≠ 0` (the voltage
  control's output, not modelled); quasi-static phasors; no inner loops, current limits, PLL,
  delay or PWM.
* Trajectory statements on an arbitrary interval `[t₀, t₁]`; a sustained oscillation is a window
  on which `θ`, `ω` and `E` return.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.3 (the reading of
`ΔP_e` against `Δω`, damping torque coefficient), §4 (source location); ENTSO-E/WindEurope
Technical Group on Forced Oscillations Report (2026) (converter-driven oscillations); the
dissipating energy flow method (Chen, Min, Hu, IEEE Trans. Power Syst. 28 (2013)); the not-done
item of the wave-12 report D9 (`Network.Swing.ParametricSource`); `GFM.DroopVSM`
(`vsmField_eq_transport`, `M = τ_p K_R`, `D = K_R`).

Results.
* `linkPower`, `emfReactive`, `linkEnergy` — `P`, `Q_E`, `U`; `linkPower_eq_lineP`,
  `emfReactive_eq_lineQ` — `P` and `Q_E` are the line powers `Grid.lineP`, `Grid.lineQ` of the
  lossless branch `X`.
* `hasDerivAt_linkEnergy` — `d/dt U(θ, E) = P θ̇ + Q_E Ė/E`.
* `droop_vsm` — the droop + LPF frequency obeys the VSM equation with `M = τ_p K_R`, `D = K_R`.
* `energy_balance` — on every interval
  `[U] + (τ_p K_R/2)[ω²] − P_ref [θ] = ∫ Q_E Ė/E − K_R ∫ ω²`.
* `swing_channel_sink` — returning `ω`: `∫ (P − P_ref) ω = −K_R ∫ ω²`.
* `voltage_control_source` — returning `θ`, `ω`, `E`: `∫ Q_E Ė/E = K_R ∫ ω²`, positive when
  `K_R > 0` and `ω` is not identically zero on `[t₀, t₁]`.
* `constant_emf_no_sustained` — with a constant EMF magnitude and `K_R > 0` a returning window
  has `ω ≡ 0` on it: the oscillation needs the voltage control.

Corrections.
* TR-110 §3.3 reads `K_d = ∫ ΔP_e Δω / ∫ Δω²` at the converter: here `K_d = −K_R` exactly
  (`swing_channel_sink`), the "sustained natural oscillation" reading (`φ ≥ 90°`), and the
  active-power DEF of the converter is negative — the DEF rule names no source, although the
  converter is the source. The injection is the reactive term `∫ Q_E d ln E = K_R ∫ ω²`
  (`voltage_control_source`), which an active-power DEF does not contain; the DEF at the infinite
  bus is zero (no frequency deviation).
-/

noncomputable section
namespace powerlib.ForcedOscillation.VoltageControlSource

open Real intervalIntegral

variable (X V : ℝ)

/-- The active power `P = EV sin θ/X` through the reactance `X` to the infinite bus `V`. -/
def linkPower (E θ : ℝ) : ℝ := E * V * Real.sin θ / X

/-- The reactive power at the EMF, `Q_E = (E² − EV cos θ)/X`. -/
def emfReactive (E θ : ℝ) : ℝ := (E ^ 2 - E * V * Real.cos θ) / X

/-- The energy stored in the link, `U = (E² + V² − 2EV cos θ)/(2X)`. -/
def linkEnergy (E θ : ℝ) : ℝ := (E ^ 2 + V ^ 2 - 2 * E * V * Real.cos θ) / (2 * X)

/-- `P` is the line power `Grid.lineP` of the lossless branch `X` (`R = 0`, `L = X`, no
capacitor, at `ω = 1`). -/
@[tmio M, powerlib_domain] theorem linkPower_eq_lineP (E θ : ℝ) :
    linkPower X V E θ = Grid.lineP V ⟨0, X, 0⟩ 1 θ E := by
  rcases eq_or_ne X 0 with hX | hX
  · subst hX; simp [linkPower, Grid.lineP, Passive.SeriesRLC.reactance, Passive.SeriesRLC.absSq]
  · simp only [linkPower, Grid.lineP, Passive.SeriesRLC.reactance, Passive.SeriesRLC.absSq]
    field_simp
    ring

/-- `Q_E` is the line reactive power `Grid.lineQ` of the lossless branch `X`. -/
@[tmio M, powerlib_domain] theorem emfReactive_eq_lineQ (E θ : ℝ) :
    emfReactive X V E θ = Grid.lineQ V ⟨0, X, 0⟩ 1 θ E := by
  rcases eq_or_ne X 0 with hX | hX
  · subst hX; simp [emfReactive, Grid.lineQ, Passive.SeriesRLC.reactance, Passive.SeriesRLC.absSq]
  · simp only [emfReactive, Grid.lineQ, Passive.SeriesRLC.reactance, Passive.SeriesRLC.absSq]
    field_simp
    ring

/-- **`dU = P dθ + Q_E d ln E`.** Along differentiable `θ(t)`, `E(t)` with `E(t) ≠ 0`,
`d/dt U(E, θ) = P θ̇ + Q_E Ė/E`. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_linkEnergy {θ E : ℝ → ℝ} {θ' E' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hE : HasDerivAt E E' t) (hE0 : E t ≠ 0) :
    HasDerivAt (fun s => linkEnergy X V (E s) (θ s))
      (linkPower X V (E t) (θ t) * θ' + emfReactive X V (E t) (θ t) * (E' / E t)) t := by
  have hc := (Real.hasDerivAt_cos (θ t)).comp t hθ
  have h := (((hE.pow 2).add_const (V ^ 2)).sub
    (((hE.const_mul 2).mul_const V).mul hc)).div_const (2 * X)
  convert h using 1
  · funext s; simp [linkEnergy, Function.comp]
  · simp only [linkPower, emfReactive, Function.comp]
    field_simp
    ring

/-- **Droop + LPF is a VSM, time-varying power.** If `θ̇ = −(P_f − P_ref)/K_R` and
`τ_p Ṗ_f = P(t) − P_f`, then `ω = −(P_f − P_ref)/K_R` satisfies `ω̇ = ω'` with
`τ_p K_R ω' = P_ref − P(t) − K_R ω`: the VSM with `M = τ_p K_R`, `D = K_R`. -/
@[tmio M, powerlib_domain] theorem droop_vsm {KR τp Pref : ℝ} (hKR : KR ≠ 0) (hτ : τp ≠ 0)
    {Pf Pe : ℝ → ℝ} {t : ℝ} (hPf : HasDerivAt Pf ((Pe t - Pf t) / τp) t) :
    HasDerivAt (fun s => -(Pf s - Pref) / KR) (-((Pe t - Pf t) / τp) / KR) t ∧
      τp * KR * (-((Pe t - Pf t) / τp) / KR) = Pref - Pe t - KR * (-(Pf t - Pref) / KR) := by
  refine ⟨(hPf.sub_const Pref).neg.div_const KR, ?_⟩
  field_simp
  ring

variable {X V}

/-- **Energy balance with the voltage control.** For a VSM `θ̇ = ω`,
`τ_p K_R ω̇ = P_ref − EV sin θ/X − K_R ω` on the link with a `C¹` EMF magnitude `E(t) ≠ 0`
(continuous `Ė`, `ω`), on every interval:
`U(t₁) − U(t₀) + (τ_p K_R/2)(ω(t₁)² − ω(t₀)²) − P_ref(θ(t₁) − θ(t₀)) = ∫ Q_E Ė/E − K_R ∫ ω²`. -/
@[tmio M, powerlib_domain] theorem energy_balance {KR τp Pref : ℝ} {θ ω E E' ω' : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hvsm : ∀ t, τp * KR * ω' t = Pref - linkPower X V (E t) (θ t) - KR * ω t)
    (hE : ∀ t, HasDerivAt E (E' t) t) (hE' : Continuous E') (hE0 : ∀ t, E t ≠ 0)
    (t₀ t₁ : ℝ) :
    linkEnergy X V (E t₁) (θ t₁) - linkEnergy X V (E t₀) (θ t₀) +
        τp * KR / 2 * (ω t₁ ^ 2 - ω t₀ ^ 2) - Pref * (θ t₁ - θ t₀) =
      (∫ t in t₀..t₁, emfReactive X V (E t) (θ t) * (E' t / E t)) -
        KR * ∫ t in t₀..t₁, ω t ^ 2 := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hωc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun t => (hE t).continuousAt
  -- the total energy and its derivative
  set H : ℝ → ℝ := fun s => linkEnergy X V (E s) (θ s) + τp * KR / 2 * ω s ^ 2 - Pref * θ s
    with hH
  have hd : ∀ t, HasDerivAt H (emfReactive X V (E t) (θ t) * (E' t / E t) - KR * ω t ^ 2) t := by
    intro t
    have h1 := hasDerivAt_linkEnergy X V (hθ t) (hE t) (hE0 t)
    have h2 := ((hω t).pow 2).const_mul (τp * KR / 2)
    have h3 := (hθ t).const_mul Pref
    convert (h1.add h2).sub h3 using 1
    have := hvsm t
    simp only [Pi.pow_apply] at *
    linear_combination (-(ω t)) * this
  have hcont : Continuous fun t => emfReactive X V (E t) (θ t) * (E' t / E t) - KR * ω t ^ 2 := by
    have hQ : Continuous fun t => emfReactive X V (E t) (θ t) := by
      unfold emfReactive; fun_prop
    exact (hQ.mul (hE'.div hEc hE0)).sub (continuous_const.mul (hωc.pow 2))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable t₀ t₁)
  have hi1 : IntervalIntegrable (fun t => emfReactive X V (E t) (θ t) * (E' t / E t))
      MeasureTheory.volume t₀ t₁ := by
    have hQ : Continuous fun t => emfReactive X V (E t) (θ t) := by
      unfold emfReactive; fun_prop
    exact (hQ.mul (hE'.div hEc hE0)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => KR * ω t ^ 2) MeasureTheory.volume t₀ t₁ :=
    (continuous_const.mul (hωc.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hint
  simp only [hH] at hint
  linarith

/-- **The swing channel is a sink.** For a VSM `τ_p K_R ω̇ = P_ref − P − K_R ω` (continuous `ω̇`)
on a window with `ω(t₁) = ω(t₀)`: `∫ (P − P_ref) ω = −K_R ∫ ω²`. TR-110's damping torque
coefficient at the converter, `∫ ΔP_e Δω / ∫ Δω²`, is `−K_R`. -/
@[tmio M, powerlib_domain] theorem swing_channel_sink {KR τp Pref : ℝ} {θ ω E ω' : ℝ → ℝ}
    (hω : ∀ t, HasDerivAt ω (ω' t) t) (hω' : Continuous ω')
    (hvsm : ∀ t, τp * KR * ω' t = Pref - linkPower X V (E t) (θ t) - KR * ω t)
    {t₀ t₁ : ℝ} (hret : ω t₁ = ω t₀) :
    ∫ t in t₀..t₁, (linkPower X V (E t) (θ t) - Pref) * ω t =
      -(KR * ∫ t in t₀..t₁, ω t ^ 2) := by
  have hωc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  have hpt : ∀ t, (linkPower X V (E t) (θ t) - Pref) * ω t =
      -(τp * KR / 2 * (2 * ω t * ω' t)) - KR * ω t ^ 2 := by
    intro t; linear_combination (ω t) * hvsm t
  simp_rw [hpt]
  have hd : ∀ t, HasDerivAt (fun s => τp * KR / 2 * ω s ^ 2) (τp * KR / 2 * (2 * ω t * ω' t)) t :=
    fun t => by
      have := ((hω t).pow 2).const_mul (τp * KR / 2)
      convert this using 1; simp
  have hc1 : Continuous fun t => τp * KR / 2 * (2 * ω t * ω' t) := by fun_prop
  have hc2 : Continuous fun t => KR * ω t ^ 2 := by fun_prop
  have e1 : (∫ t in t₀..t₁, (-(τp * KR / 2 * (2 * ω t * ω' t)) - KR * ω t ^ 2)) =
      -(∫ t in t₀..t₁, τp * KR / 2 * (2 * ω t * ω' t)) - ∫ t in t₀..t₁, KR * ω t ^ 2 := by
    have hc1' : Continuous fun t => -(τp * KR / 2 * (2 * ω t * ω' t)) := hc1.neg
    rw [intervalIntegral.integral_sub (hc1'.intervalIntegrable t₀ t₁)
      (hc2.intervalIntegrable t₀ t₁), intervalIntegral.integral_neg]
  rw [e1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc1.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hret]
  ring

/-- **The voltage control is the source.** On a window on which `θ`, `ω` and `E` return
(a period of a sustained oscillation), `∫ Q_E Ė/E = K_R ∫ ω²`; if `K_R > 0` and `ω` is not
identically zero on `[t₀, t₁]` (`t₀ < t₁`), the injection is positive. -/
@[tmio M, powerlib_domain] theorem voltage_control_source {KR τp Pref : ℝ} {θ ω E E' ω' : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hvsm : ∀ t, τp * KR * ω' t = Pref - linkPower X V (E t) (θ t) - KR * ω t)
    (hE : ∀ t, HasDerivAt E (E' t) t) (hE' : Continuous E') (hE0 : ∀ t, E t ≠ 0)
    {t₀ t₁ : ℝ} (hθr : θ t₁ = θ t₀) (hωr : ω t₁ = ω t₀) (hEr : E t₁ = E t₀) :
    (∫ t in t₀..t₁, emfReactive X V (E t) (θ t) * (E' t / E t)) =
        KR * ∫ t in t₀..t₁, ω t ^ 2 ∧
      (0 < KR → t₀ < t₁ → (∃ t ∈ Set.Icc t₀ t₁, ω t ≠ 0) →
        0 < ∫ t in t₀..t₁, emfReactive X V (E t) (θ t) * (E' t / E t)) := by
  have hb := energy_balance hθ hω hvsm hE hE' hE0 t₀ t₁
  rw [hθr, hωr, hEr] at hb
  have heq : (∫ t in t₀..t₁, emfReactive X V (E t) (θ t) * (E' t / E t)) =
      KR * ∫ t in t₀..t₁, ω t ^ 2 := by linarith
  refine ⟨heq, fun hK hlt ⟨s, hs, hs0⟩ => ?_⟩
  rw [heq]
  have hωc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  exact mul_pos hK (intervalIntegral.integral_pos hlt (hωc.pow 2).continuousOn
    (fun t _ => sq_nonneg (ω t)) ⟨s, hs, by positivity⟩)

/-- **A constant EMF magnitude sustains no oscillation.** With `E ≡ E₀ ≠ 0` (no voltage control
action) and `K_R > 0`, a window `t₀ < t₁` on which `θ` and `ω` return has `ω ≡ 0` on it. -/
@[tmio M, powerlib_domain] theorem constant_emf_no_sustained {KR τp Pref E₀ : ℝ}
    {θ ω ω' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hvsm : ∀ t, τp * KR * ω' t = Pref - linkPower X V E₀ (θ t) - KR * ω t) (hE₀ : E₀ ≠ 0)
    (hK : 0 < KR) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (hθr : θ t₁ = θ t₀) (hωr : ω t₁ = ω t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, ω t = 0 := by
  by_contra h
  push Not at h
  have hpos := (voltage_control_source (E := fun _ => E₀) (E' := fun _ => 0) hθ hω hvsm
    (fun t => hasDerivAt_const t E₀) continuous_const (fun _ => hE₀) hθr hωr rfl).2 hK hlt h
  simp at hpos

end powerlib.ForcedOscillation.VoltageControlSource
