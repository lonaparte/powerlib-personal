import theorem.ParametricResonance.RecordClassifier
import theorem.PowerSystem.ForcedOscillation.SampledHalfFrequencyRule
import theorem.PowerSystem.ForcedOscillation.PumpFrequencyTolerance
import theorem.PowerSystem.ForcedOscillation.ConverterSignature
import theorem.PowerSystem.Network.Swing.ParametricSource

/-! # The record classifier on the swing, converter and network models

The procedure `ParametricResonance.RecordClassifier.classifyRecord` (verdicts natural, forced,
principal parametric, combination, undecided) applied to three engineering models of the base,
each statement a direct application of a generic soundness or completeness theorem:
* the single-machine linearized swing model of TR-110 (`Classification`): with damping a
  principal verdict certifies a time-varying synchronizing coefficient; without damping the
  natural mode at `(k + ½)Ω` is classified principal (the exceptional set of rule P½);
* the grid-following converter of `GFL.Parametric.AngleModulation` (`ConverterSignature`): its
  nominal small-signal model is never classified principal, an observed tongue mode is;
* the two-machine network with a modulated line of `Network.Swing.ParametricSource`: the exact
  period-doubled motion is classified principal and the line is the energy source.

Model boundary.
* Swing: TR-110's linearized swing equation (3-8)–(3-10), `M Δδ̈ + D Δδ̇ + K_s(t) Δδ = ΔP_m(t)`,
  with the mechanisms `Classification.Mechanism`; sustained (`2T`-periodic) angles and a
  continuous `T`-periodic `ΔP_m` for the soundness statement; the undamped case
  `K_d + K_D = 0`, `ω_n = (k + ½)Ω` for the counterexample.
* Converter: the four-state GFL model, `A₀` Hurwitz as in the base; the variational system along
  a continuous `T`-periodic trajectory with `v_dc ≠ 0`; the real multiplier `μ < 0` with real
  eigenvector is a hypothesis, as in `ConverterSignature`.
* Network: two machines, `M₁, M₂ > 0`, dampings `κω M_k`, `0 < κ < 4`, one modulated line,
  unloaded, as in `ParametricSource.twoMachine_exact`; pump period `π/ω`.
* Records are exact samples of the model signals with `N` samples per pump period; readings and
  thresholds as in the generic module. No measured record (Rules §2a).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1–§3.5;
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2 July 2026) (converter-driven
oscillations, forced oscillations as responses to periodic perturbations); the models and sources
of `Classification`, `PumpFrequencyTolerance`, `ConverterSignature` and
`Network.Swing.ParametricSource`.

Results.
* `swing_principal_sound` — swing model, `D ≠ 0`, `T`-periodic `ΔP_m`, sustained angle: a
  principal verdict with `Λ ≥ N V(w) rms_{2N}` gives a parametric mechanism with a nonconstant
  pump (`SampledHalfFrequencyRule.robust_halfFrequency_rule`).
* `swing_undamped_principal` — `K_d + K_D = 0`, `ω_n = (k + ½)Ω`: the natural angle
  `a cos((k + ½)Ωt)` solves the model and its record is classified principal
  (`PumpFrequency.forced_mimics`, `principal_complete_antiperiodic`).
* `gfl_nominal_not_principal` — a sustained response of `ẋ = A₀ x + B u` to a continuous
  `T`-periodic injection is never classified principal (`principal_sound_lti`).
* `gfl_tongue_principal` — an observed GFL tongue mode with `μ < 0` is classified principal
  (`principal_complete_mode`).
* `twoMachine_principal` — the exact two-machine motion is classified principal and the line
  injects `W > 0` per pump period (`ParametricSource.twoMachine_exact`).

Corrections.
* TR-110 §3.1 ("positive intrinsic damping and a sustained oscillation indicate a forced
  oscillation"): on records, a sustained oscillation of a damped machine classified principal is
  parametric, with a time-varying `K_s` (`swing_principal_sound`); without damping the same record
  is produced by a natural mode at `(k + ½)Ω` (`swing_undamped_principal`), so the verdict needs
  `D ≠ 0` or a second pump frequency (`PumpFrequency.locking_test`).
-/

noncomputable section
namespace powerlib.ForcedOscillation.RecordClassifier

open Complex Set Function Matrix
open powerlib.Synchronous.OscillationPhasor powerlib.Synchronous.ParametricSwing
open powerlib.ForcedOscillation.Classification (Mechanism)
open powerlib.ForcedOscillation.PumpFrequency (mixedAngle)
open powerlib.ParametricResonance.RecordClassifier
open powerlib.ParametricResonance.SampledSignature (samples)
open powerlib.ParametricResonance.RobustHalfFrequency (recordRms)
open powerlib.ParametricResonance.HalfFrequencyTolerance (tol)
open powerlib.ParametricResonance.EnergyAttribution (hillSol)
open powerlib.Signal.Leakage (winVar)
open powerlib.Periodic (monodromy transition)

variable {p : Params}

/-! ## The single-machine swing model -/

/-- **Swing model: a principal verdict is sound with damping (`Classification`, D1).** For the
linearized swing model with `D ≠ 0`, any mechanism with a continuous `T`-periodic `ΔP_m` and a
sustained (`2T`-periodic) angle, a principal verdict on the record of the angle with the threshold
`Λ ≥ N V(w) rms_{2N}` certifies a parametric mechanism with a time-varying `K_s`
(`SampledHalfFrequencyRule.robust_halfFrequency_rule`). -/
@[tmio M, powerlib_domain] theorem swing_principal_sound (hp : p.Pos) (hD : p.D ≠ 0)
    (e : Mechanism) (hPm : Continuous e.Pm) {T : ℝ} (hT : 0 < T) (hPmT : Periodic e.Pm T)
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + e.Ks p t * δ t = e.Pm t)
    (hper : Periodic δ (2 * T)) {c : Settings} {R : Record} (hN : R.N ≠ 0) {s : ℝ}
    (hR : ∀ m : ℤ, R.y m = δ (s + m * (T / R.N)))
    (hΛ : R.N * winVar c.w R.M *
      recordRms (2 * R.N) (samples (fun t => (δ t : ℂ)) s (T / R.N)) ≤ c.Λ)
    (h : classifyRecord c R = .ofStrobe .parametric) :
    ∃ pump : ℝ → ℝ, e = .parametric pump ∧ ∃ t, pump t ≠ pump 0 := by
  have hy : (fun m : ℤ => (R.y m : ℂ)) = samples (fun t => (δ t : ℂ)) s (T / R.N) :=
    funext fun m => by rw [hR]; rfl
  obtain ⟨j, -, hj⟩ := (halfLine_eq_true_iff c R).1 ((classifyRecord_table c R).1.1 h).2.1
  exact Classification.robust_halfFrequency_rule hp hD e hPm hT hPmT hδ hδ' heq hper hN s c.w
    R.M j (hΛ.trans_lt (by rw [← hy]; simpa [halfStat] using hj))

/-- **Swing model without damping: the natural mode at `(k + ½)Ω` is classified principal (D3
identifiability).** With `K_d + K_D = 0` and `ω_n = (k + ½)Ω`, the natural (constant `K_s`,
`ΔP_m = 0`) angle `a cos((k + ½)Ωt)` (`PumpFrequency.mixedAngle` with `P = 0`) solves the swing
model, and its record is classified principal parametric under the conditions of
`principal_complete_antiperiodic`. This is the exceptional set of rule P½
(`PumpFrequency.halfFrequency_const_iff`): `D ≠ 0` in `swing_principal_sound` cannot be
dropped. -/
@[tmio M, powerlib_domain] theorem swing_undamped_principal (hp : p.Pos)
    (hKd : p.Kd + p.KD = 0) {T : ℝ} (hT : 0 < T) {k : ℕ}
    (hk : natFreq p = (2 * k + 1) * Real.pi / T) {a : ℝ} (ha : a ≠ 0) {c : Settings}
    {R : Record} (hN : R.N ≠ 0) (hR : ∀ m : ℤ, R.y m = mixedAngle p T k a 0 (m * (T / R.N)))
    (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (hτ : 0 ≤ c.τ) (hΛ : R.N ^ 2 * c.Λ ^ 2 < ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    (∃ δ' δ'' : ℝ → ℝ, (∀ t, HasDerivAt (mixedAngle p T k a 0) (δ' t) t) ∧
      (∀ t, HasDerivAt δ' (δ'' t) t) ∧
      ∀ t, p.M * δ'' t + p.D * δ' t + Mechanism.natural.Ks p t * mixedAngle p T k a 0 t =
        Mechanism.natural.Pm t) ∧
    classifyRecord c R = .ofStrobe .parametric := by
  obtain ⟨-, ⟨δ', δ'', h1, h2, h3⟩, -⟩ := PumpFrequency.forced_mimics hp hKd hT hk a 0
  have hform : ∀ t, mixedAngle p T k a 0 t = a * Real.cos ((2 * k + 1) * Real.pi / T * t) :=
    fun t => by simp [mixedAngle]
  refine ⟨⟨δ', δ'', h1, h2, fun t => by
    simpa [Mechanism.Ks, Mechanism.Pm, SpecialFunctions.PeriodicWaves.cosineWave] using h3 t⟩, ?_⟩
  refine principal_complete_antiperiodic (x := mixedAngle p T k a 0) (s := 0) hT.le le_rfl
    (fun t _ => ?_) hN (fun m => by rw [hR, zero_add]) hM hw hJ ?_ hτ hΛ hj hΩ hν htol
  · rw [hform, hform, show (2 * k + 1) * Real.pi / T * (t + T) =
      ((2 * k + 1) * Real.pi / T * t + Real.pi) + k * (2 * Real.pi) by field_simp; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    ring
  · rw [hform, show (2 * (k : ℝ) + 1) * Real.pi / T * (0 + c.k * T) =
      ((c.k * (2 * k + 1) : ℕ) : ℝ) * Real.pi by push_cast; field_simp; ring,
      Real.cos_nat_mul_pi]
    exact mul_ne_zero ha (pow_ne_zero _ (by norm_num))

/-! ## A converter: the grid-following converter under a grid-angle modulation -/

/-- **GFL converter, nominal model: never principal (D10).** A sustained (`2T`-periodic)
response of the nominal small-signal model `ẋ = A₀ x + B u` (`A₀` Hurwitz) to any continuous
`T`-periodic injection is never classified principal parametric (`principal_sound_lti`; a Hurwitz
`A₀` has no eigenvalue on `i(ℤ + ½)Ω`). -/
@[tmio M, powerlib_domain] theorem gfl_nominal_not_principal
    (g : GFL.Parametric.AngleModulation.Params) (hA0 : LinearSystems.IsHurwitz g.A0) {T : ℝ}
    (hT : 0 < T) {q : ℕ} {B : Matrix (Fin 4) (Fin q) ℝ} {x : ℝ → Fin 4 → ℝ}
    {u : ℝ → Fin q → ℝ} (hu : Continuous u) (huT : Periodic u T)
    (hx : ∀ t, HasDerivAt x (g.A0 *ᵥ x t + B *ᵥ u t) t) (hper : Periodic x (2 * T))
    (C : Fin 4 → ℝ) {s : ℝ} (c : Settings) {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = C ⬝ᵥ x (s + m * (T / R.N))) :
    classifyRecord c R ≠ .ofStrobe .parametric :=
  (principal_sound_lti hT hu huT hx hper (fun _ =>
    Criteria.det_characteristicMatrix_ne_zero_of_isHurwitz hA0 (by simp)) C c hN hR).2

/-- **GFL converter, tongue mode: classified principal (D10).** Along a continuous `T`-periodic
trajectory `γ` with `v_dc ≠ 0`, a real multiplier `μ < 0` of `η̇ = J_p(γ(t)) η` with real
eigenvector `w`, observed through `C` with a nonzero stroboscopic sample, gives a record classified
principal parametric under the conditions of `principal_complete_mode`
(`ConverterSignature.gfl_tongue_signature`: no stable small-signal model explains it). -/
@[tmio M, powerlib_domain] theorem gfl_tongue_principal
    (g : GFL.Parametric.AngleModulation.Params) {γ : ℝ → Fin 4 → ℝ} (hγ : Continuous γ) {T : ℝ}
    (hγT : Periodic γ T) (hdc : ∀ t, γ t 2 ≠ 0) (hT : 0 < T) {μ : ℝ} (hμ : μ < 0)
    {w : Fin 4 → ℝ} (hw : monodromy (fun t => g.jac (γ t)) T 0 *ᵥ w = μ • w) (C : Fin 4 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) {c : Settings} {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = C ⬝ᵥ (transition (fun t => g.jac (γ t)) (s + m * (T / R.N)) 0 *ᵥ w))
    (hM : R.M = 2 * R.N) (hwin : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (h0 : C ⬝ᵥ (transition (fun t => g.jac (γ t)) (s + c.k * T) 0 *ᵥ w) ≠ 0) (hτ : 0 ≤ c.τ)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 < (1 - μ) ^ 2 * ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    classifyRecord c R = .ofStrobe .parametric :=
  principal_complete_mode (ConverterSignature.continuous_gfl_jac g hγ hdc)
    (fun t => by simp only [hγT t]) hT hμ hw C hs hN hR hM hwin hJ h0 hτ hΛ hj hΩ hν htol

/-! ## A network: two machines and a modulated line -/

/-- **Two machines and a modulated line: classified principal, line attributed (D9).** For the
exact two-machine motion of `Network.Swing.ParametricSource.twoMachine_exact` (pump period
`T = π/ω`), the record of the first machine's angle `M₂/(M₁ + M₂) · hillSol` from `t = 0` is
classified principal parametric under the conditions of `principal_complete_antiperiodic`, and
the modulated line injects the energy `W > 0` per pump period (the line is the source). -/
@[tmio M, powerlib_domain] theorem twoMachine_principal {M₁ M₂ ω κ : ℝ} (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hω : 0 < ω) (hκ0 : 0 < κ) (hκ : κ < 4) {c : Settings} {R : Record}
    (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = M₂ / (M₁ + M₂) * hillSol ω κ (m * (Real.pi / ω / R.N)))
    (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (hτ : 0 ≤ c.τ) (hΛ : R.N ^ 2 * c.Λ ^ 2 < ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    0 < κ * ω * (M₁ * M₂ / (M₁ + M₂)) * (Real.pi * (32 + 5 * κ ^ 2) * ω / 64) ∧
      classifyRecord c R = .ofStrobe .parametric := by
  obtain ⟨-, -, -, -, -, -, -, hW, -⟩ :=
    Network.Swing.ParametricSource.twoMachine_exact hM₁ hM₂ hω hκ0 hκ
  obtain ⟨-, -, -, -, -, hanti, -⟩ := ParametricResonance.EnergyAttribution.hill_exact hω hκ0.le hκ
  refine ⟨hW, principal_complete_antiperiodic
    (x := fun t => M₂ / (M₁ + M₂) * hillSol ω κ t) (s := 0) (T := Real.pi / ω) (by positivity)
    le_rfl (fun t _ => by rw [hanti t]; ring) hN (fun m => by rw [hR, zero_add]) hM hw
    hJ ?_ hτ hΛ hj hΩ hν htol⟩
  simp only [hillSol]
  rw [show ω * (0 + c.k * (Real.pi / ω)) = c.k * Real.pi by field_simp; ring, Real.cos_nat_mul_pi,
    Real.sin_nat_mul_pi]
  have : M₁ + M₂ ≠ 0 := by positivity
  simp [hM₂.ne', this]

end powerlib.ForcedOscillation.RecordClassifier
