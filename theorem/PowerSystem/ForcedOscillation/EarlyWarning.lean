import theorem.ParametricResonance.EarlyWarning
import theorem.PowerSystem.ForcedOscillation.RecordClassifier

/-! # The margin alarm on the swing, network and converter models

The monitor `ParametricResonance.EarlyWarning.monitor` (record classifier verdict and margin
warning on the stroboscopic margin `1 − |y_{k+1}/y_k|`) and the margin budget of
`ParametricResonance.EarlyWarning` on three engineering models of the base:
* the single-machine linearized swing model of TR-110 with a parametric synchronizing coefficient
  `K_s(t) = K_s(1 + pump(t))` (`Classification.Mechanism.parametric`): on a Floquet window the
  margin budget `m(2 − m) E(t₀) = D ∫ Δδ̇² − (K_s/2) ∫ pump' Δδ²`, and below the threshold the
  pump does positive work, more than `D ∫ Δδ̇² − m₀(2 − m₀) E(t₀)`;
* the two-machine network with a modulated line (`Network.Swing.ParametricSource`): the exact
  period-doubled motion has stroboscopic margin `0`, the monitor returns the principal verdict
  with a warning for every threshold `m₀ > 0`, and the line is the energy source;
* the grid-following converter (`GFL.Parametric.AngleModulation`) along a periodic trajectory: a
  record of a real Floquet mode `μ < 0` of the variational system is classified principal and
  warned iff `1 − |μ| < m₀`.

Model boundary.
* Swing: TR-110's linearized swing equation `M Δδ̈ + D Δδ̇ + K_s(t) Δδ = ΔP_m` with the mechanism
  `parametric pump` (`ΔP_m = 0`), a `C¹` pump with continuous derivative, a real Floquet window
  `Δδ(t₁) = μ Δδ(t₀)`, `Δδ̇(t₁) = μ Δδ̇(t₀)` over which the pump returns, `pump(t₁) = pump(t₀)`;
  `E(t₀) = (M/2) Δδ̇(t₀)² + (K_s(t₀)/2) Δδ(t₀)²` the energy with the synchronizing coefficient
  frozen at `t₀`.
* Network: as in `RecordClassifier.twoMachine_principal` (two machines, `0 < κ < 4`, one
  modulated line, pump period `π/ω`); the record is the exact sampled angle of the first machine.
* Converter: as in `RecordClassifier.gfl_tongue_principal` (continuous `T`-periodic trajectory
  with `v_dc ≠ 0`, real multiplier `μ < 0` with real eigenvector as a hypothesis).
* Records are exact samples of the model signals; no measured record (Rules §2a).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1 (mode meters and
damping estimation), §3.1–§3.3 (swing equation (3-8)–(3-10), energy of oscillations);
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (monitoring and alarms,
converter-driven oscillations); the models of `Classification`, `Network.Swing.ParametricSource`
and `ConverterSignature`.

Results.
* `swing_margin_budget`, `swing_warning_source` — the swing model: the scalar case of
  `ParametricResonance.EarlyWarning.margin_budget` and `warning_source` (one element
  `K_s pump`), with the pump work in the form `(K_s/2) ∫ pump' Δδ²` of a returning `C¹` pump.
* `twoMachine_monitor` — the two-machine network.
* `gfl_tongue_monitor` — the grid-following converter.

Corrections.
* A damping alarm read on the swing equation as "the machine damping `D` sets the damping of the
  mode" is incomplete under a modulated synchronizing coefficient: the margin of the critical
  multiplier is set by `D ∫ Δδ̇²` minus the pump work `(K_s/2) ∫ pump' Δδ²`
  (`swing_margin_budget`), so the margin can approach `0` with `D` fixed and positive; when it
  does, the pump does positive work (`swing_warning_source`).
* On the two-machine network the node DEF of both machines is negative
  (`ParametricSource.twoMachine_exact`) while the margin is `0` and the alarm fires
  (`twoMachine_monitor`): the alarm needs the stroboscopic margin, the attribution the branch
  quantity of the line.
-/

noncomputable section
namespace powerlib.ForcedOscillation.EarlyWarning

open Set Function Matrix
open powerlib.Synchronous.OscillationPhasor powerlib.Synchronous.ParametricSwing
open powerlib.ForcedOscillation.Classification (Mechanism)
open powerlib.ParametricResonance.Margin (margin)
open powerlib.ParametricResonance.EarlyWarning (warn warn_eq_true_iff strobeMargin Alert
  monitor monitor_geometric)
open powerlib.ParametricResonance.RecordClassifier (Record Settings classifyRecord)
open powerlib.ParametricResonance.HalfFrequencyTolerance (tol)
open powerlib.ParametricResonance.EnergyAttribution (hillSol)
open powerlib.Periodic (monodromy transition)

variable {p : Params}

/-! ## The single-machine swing model -/

/-- **The margin budget of the swing model.** For the linearized swing model with the parametric
synchronizing coefficient `K_s(t) = K_s(1 + pump(t))` (`ΔP_m = 0`), a `C¹` pump, and a real
Floquet window `Δδ(t₁) = μ Δδ(t₀)`, `Δδ̇(t₁) = μ Δδ̇(t₀)` with `pump(t₁) = pump(t₀)`:
`m(2 − m) E(t₀) = D ∫ Δδ̇² − (K_s/2) ∫ pump' Δδ²`, `m = 1 − |μ|`, with the frozen energy
`E(t₀) = (M/2) Δδ̇(t₀)² + (K_s(t₀)/2) Δδ(t₀)²` (`EnergyBalance.energy_balance_interval`). -/
@[tmio M, powerlib_domain] theorem swing_margin_budget {pump pump' : ℝ → ℝ}
    (hpump : ∀ t, HasDerivAt pump (pump' t) t) (hpump' : Continuous pump')
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + Mechanism.Ks p (.parametric pump) t * δ t =
      Mechanism.Pm (.parametric pump) t)
    {μ t₀ t₁ : ℝ} (hδ₁ : δ t₁ = μ * δ t₀) (hδ'₁ : δ' t₁ = μ * δ' t₀)
    (hpump₁ : pump t₁ = pump t₀) :
    margin μ * (2 - margin μ) *
        ParametricResonance.EnergyBalance.energy p.M (Mechanism.Ks p (.parametric pump)) δ δ' t₀ =
      p.D * (∫ t in t₀..t₁, δ' t ^ 2) - p.Ks / 2 * ∫ t in t₀..t₁, pump' t * δ t ^ 2 := by
  have hK : ∀ t, HasDerivAt (Mechanism.Ks p (.parametric pump)) (p.Ks * pump' t) t :=
    fun t => ((hpump t).const_add 1).const_mul p.Ks
  have h := ParametricResonance.EnergyBalance.energy_balance_interval (u := fun _ => 0) hδ hδ'
    hK (continuous_const.mul hpump') continuous_const (fun t => heq t) t₀ t₁
  have hE : ParametricResonance.EnergyBalance.energy p.M (Mechanism.Ks p (.parametric pump))
      δ δ' t₁ = μ ^ 2 * ParametricResonance.EnergyBalance.energy p.M
        (Mechanism.Ks p (.parametric pump)) δ δ' t₀ := by
    simp only [ParametricResonance.EnergyBalance.energy, Mechanism.Ks, hδ₁, hδ'₁, hpump₁]
    ring
  have hI : ∫ t in t₀..t₁, p.Ks * pump' t * δ t ^ 2 =
      p.Ks * ∫ t in t₀..t₁, pump' t * δ t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  simp only [zero_mul, intervalIntegral.integral_zero, hE, hI] at h
  rw [ParametricResonance.Margin.margin_ofReal]
  have hm : (1 - |μ|) * (2 - (1 - |μ|)) = 1 - μ ^ 2 := by rw [← sq_abs μ]; ring
  rw [hm]
  linear_combination -h

/-- **The pump is the source below the margin threshold.** Under the hypotheses of
`swing_margin_budget`, if `1 − |μ| < m₀ ≤ 1`, `E(t₀) > 0` and `D ∫ Δδ̇² ≥ m₀(2 − m₀) E(t₀)`, the
pump work `(K_s/2) ∫ pump' Δδ²` exceeds `D ∫ Δδ̇² − m₀(2 − m₀) E(t₀) ≥ 0` and the pump varies on
the window (`pump' ≠ 0` somewhere). -/
@[tmio M, powerlib_domain] theorem swing_warning_source {pump pump' : ℝ → ℝ}
    (hpump : ∀ t, HasDerivAt pump (pump' t) t) (hpump' : Continuous pump')
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + Mechanism.Ks p (.parametric pump) t * δ t =
      Mechanism.Pm (.parametric pump) t)
    {μ t₀ t₁ : ℝ} (hδ₁ : δ t₁ = μ * δ t₀) (hδ'₁ : δ' t₁ = μ * δ' t₀)
    (hpump₁ : pump t₁ = pump t₀) {m₀ : ℝ} (hm : margin μ < m₀) (hm₀ : m₀ ≤ 1)
    (hE : 0 < ParametricResonance.EnergyBalance.energy p.M (Mechanism.Ks p (.parametric pump))
      δ δ' t₀)
    (hdiss : m₀ * (2 - m₀) * ParametricResonance.EnergyBalance.energy p.M
      (Mechanism.Ks p (.parametric pump)) δ δ' t₀ ≤ p.D * ∫ t in t₀..t₁, δ' t ^ 2) :
    p.D * (∫ t in t₀..t₁, δ' t ^ 2) - m₀ * (2 - m₀) * ParametricResonance.EnergyBalance.energy
        p.M (Mechanism.Ks p (.parametric pump)) δ δ' t₀ <
      p.Ks / 2 * ∫ t in t₀..t₁, pump' t * δ t ^ 2 ∧
    ∃ t ∈ uIcc t₀ t₁, pump' t ≠ 0 := by
  have hB := swing_margin_budget hpump hpump' hδ hδ' heq hδ₁ hδ'₁ hpump₁
  have hmono : margin μ * (2 - margin μ) < m₀ * (2 - m₀) := by nlinarith
  have hlt : p.D * (∫ t in t₀..t₁, δ' t ^ 2) - m₀ * (2 - m₀) *
      ParametricResonance.EnergyBalance.energy p.M (Mechanism.Ks p (.parametric pump)) δ δ' t₀ <
      p.Ks / 2 * ∫ t in t₀..t₁, pump' t * δ t ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hmono hE]
  refine ⟨hlt, ?_⟩
  by_contra hc
  push Not at hc
  have hz : ∫ t in t₀..t₁, pump' t * δ t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      simp only [hc t ht, zero_mul]]
    simp
  rw [hz, mul_zero] at hlt
  linarith

/-! ## The two-machine network with a modulated line -/

/-- **Two machines and a modulated line: principal verdict, margin `0`, warning.** Under the
hypotheses of `RecordClassifier.twoMachine_principal`, the stroboscopic margin of the record is
the margin `1 − |−1| = 0` of the period-doubled motion, the monitor returns the principal verdict
with a warning for every threshold `m₀ > 0`, and the modulated line injects `W > 0` per pump
period. -/
@[tmio M, powerlib_domain] theorem twoMachine_monitor {M₁ M₂ ω κ : ℝ} (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hω : 0 < ω) (hκ0 : 0 < κ) (hκ : κ < 4) {c : Settings} {R : Record}
    (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = M₂ / (M₁ + M₂) * hillSol ω κ (m * (Real.pi / ω / R.N)))
    (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (hτ : 0 ≤ c.τ) (hΛ : R.N ^ 2 * c.Λ ^ 2 < ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) {m₀ : ℝ}
    (hm₀ : 0 < m₀) :
    strobeMargin c R = margin (-1 : ℝ) ∧ margin (-1 : ℝ) = 0 ∧
      monitor c m₀ (strobeMargin c) R = ⟨.ofStrobe .parametric, true⟩ ∧
      0 < κ * ω * (M₁ * M₂ / (M₁ + M₂)) * (Real.pi * (32 + 5 * κ ^ 2) * ω / 64) := by
  obtain ⟨hW, hcls⟩ := RecordClassifier.twoMachine_principal hM₁ hM₂ hω hκ0 hκ hN hR hM hw hJ
    hτ hΛ hj hΩ hν htol
  obtain ⟨-, -, -, -, -, hanti, -⟩ := ParametricResonance.EnergyAttribution.hill_exact hω hκ0.le hκ
  have hN' : (R.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hs : ∀ i : ℕ, R.y (i * R.N) = M₂ / (M₁ + M₂) * hillSol ω κ (i * (Real.pi / ω)) :=
    fun i => by
      rw [hR]
      congr 2
      push_cast
      field_simp
  have h1 : R.y ((c.k + 1 : ℕ) * R.N) = (-1) * R.y (c.k * R.N) := by
    rw [hs, hs, show ((c.k + 1 : ℕ) : ℝ) * (Real.pi / ω) = c.k * (Real.pi / ω) + Real.pi / ω by
      push_cast; ring, hanti]
    ring
  have h0 : R.y (c.k * R.N) ≠ 0 := by
    rw [hs]
    have : M₁ + M₂ ≠ 0 := by positivity
    simp only [hillSol]
    rw [show ω * (c.k * (Real.pi / ω)) = c.k * Real.pi by field_simp, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi]
    simp [hM₂.ne', this]
  obtain ⟨hsm, hwarn⟩ := monitor_geometric c m₀ (μ := -1) h1 h0
  have hm0 : margin (-1 : ℝ) = 0 := by rw [ParametricResonance.Margin.margin_ofReal]; norm_num
  have hwt : warn m₀ (strobeMargin c R) = true := by
    rw [warn_eq_true_iff, hsm, hm0]; exact hm₀
  refine ⟨hsm, hm0, ?_, hW⟩
  simp only [monitor, hcls, hwt]

/-! ## A converter: the grid-following converter along a periodic trajectory -/

/-- **GFL converter, tongue mode: principal verdict, exact margin.** Under the hypotheses of
`RecordClassifier.gfl_tongue_principal` (a real multiplier `μ < 0` of the variational system
along a continuous `T`-periodic trajectory with `v_dc ≠ 0`, observed through `C` with a nonzero
stroboscopic sample), the stroboscopic margin of the record is `1 − |μ|`, and the monitor
returns the principal verdict and warns iff `1 − |μ| < m₀`. -/
@[tmio M, powerlib_domain] theorem gfl_tongue_monitor
    (g : GFL.Parametric.AngleModulation.Params) {γ : ℝ → Fin 4 → ℝ} (hγ : Continuous γ) {T : ℝ}
    (hγT : Periodic γ T) (hdc : ∀ t, γ t 2 ≠ 0) (hT : 0 < T) {μ : ℝ} (hμ : μ < 0)
    {w : Fin 4 → ℝ} (hw : monodromy (fun t => g.jac (γ t)) T 0 *ᵥ w = μ • w) (C : Fin 4 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) {c : Settings} {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = C ⬝ᵥ (transition (fun t => g.jac (γ t)) (s + m * (T / R.N)) 0 *ᵥ w))
    (hM : R.M = 2 * R.N) (hwin : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (h0 : C ⬝ᵥ (transition (fun t => g.jac (γ t)) (s + c.k * T) 0 *ᵥ w) ≠ 0) (hτ : 0 ≤ c.τ)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 < (1 - μ) ^ 2 * ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) (m₀ : ℝ) :
    strobeMargin c R = margin μ ∧
      (monitor c m₀ (strobeMargin c) R).verdict = .ofStrobe .parametric ∧
      ((monitor c m₀ (strobeMargin c) R).warning = true ↔ margin μ < m₀) := by
  have hcls := RecordClassifier.gfl_tongue_principal g hγ hγT hdc hT hμ hw C hs hN hR hM hwin
    hJ h0 hτ hΛ hj hΩ hν htol
  have hN' : (R.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hA := ConverterSignature.continuous_gfl_jac g hγ hdc
  have hP : Periodic (fun t => g.jac (γ t)) T := fun t => by simp only [hγT t]
  have hs' : ∀ i : ℕ, R.y (i * R.N) =
      C ⬝ᵥ (transition (fun t => g.jac (γ t)) (s + i * T) 0 *ᵥ w) := fun i => by
    rw [hR]
    congr 4
    push_cast
    field_simp
  have h1 : R.y ((c.k + 1 : ℕ) * R.N) = μ * R.y (c.k * R.N) := by
    rw [hs', hs', show s + ((c.k + 1 : ℕ) : ℝ) * T = (s + c.k * T) + T by push_cast; ring,
      Periodic.transition_mulVec_add_period hA hP hT hw (by positivity), dotProduct_smul,
      smul_eq_mul]
  have h0' : R.y (c.k * R.N) ≠ 0 := by rw [hs']; exact h0
  obtain ⟨hsm, hwarn⟩ := monitor_geometric c m₀ h1 h0'
  exact ⟨hsm, hcls, hwarn⟩

end powerlib.ForcedOscillation.EarlyWarning
