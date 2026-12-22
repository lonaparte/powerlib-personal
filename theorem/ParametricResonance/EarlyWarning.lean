import theorem.ParametricResonance.Margin
import theorem.ParametricResonance.RecordClassifier
import theorem.ParametricResonance.EnergyAttribution

/-! # Early warning of the principal tongue: the margin alarm and its attribution

A further stage of the record classifier of `theorem/ParametricResonance/RecordClassifier.lean`:
next to the verdict `classifyRecord` the monitor raises a **margin warning** when an estimate `m̂`
of the margin `m = 1 − |μ_c|` of the critical Floquet multiplier (`Margin.margin`) is below a
threshold `m₀` (`warn`, `Alert`, `monitor`); the verdict is left unchanged (`monitor_spec`).

* Guarantees of the rule: with an estimation error `|m̂ − m| ≤ e` there is no missed warning
  when `m < m₀ − e` and no false warning when `m ≥ m₀ + e`; with a certified interval
  `L ≤ m ≤ U` the rule on `L` never misses and is false only when `m₀ ≤ m < m₀ + (U − L)`
  (`warn_of_abs_sub_le`, `warn_interval`); for a random estimate both error probabilities are
  bounded by `P(|m̂ − m| ≥ δ)` with the guard band `δ` (`warn_error_le`).
* On records: the stroboscopic ratio margin of the record (`strobeMargin`) is exact on a single
  Floquet mode (`monitor_geometric`) and within the ringdown error budget of `Ringdown` under
  bounded measurement errors (`monitor_ringdown`); the Yule–Walker margin of an ambient record of
  `K` periods has both error probabilities `≤ C(δ)/K` (`monitor_yw`).
* Precursors: along any family of systems whose flip multiplier tends to `−1` from inside, the
  margin tends to `0⁺`, the stationary mode variance and every half-frequency gain bounded below
  by `κ/m` tend to `+∞`, and the warning eventually fires for every `m₀ > 0`
  (`precursors_flip`, `tendsto_mode_variance_flip`); the lag-one autocorrelation of the mode
  coordinate is the multiplier itself (`Margin.margin_eq_lag_one`) and tends to `−1`.
* Attribution, exact: on a Floquet window `x(t₁) = μ x(t₀)` of the element model of
  `EnergyAttribution` the energy of the frozen network `Ê = ½ ẋᵀMẋ + ½ xᵀK(t₀)x` obeys the
  **margin budget** `m(2 − m) Ê(t₀) = ∫ ẋᵀDẋ − Σ_e W̃_e` with the excess work
  `W̃_e = W(p_e − p_e(t₀))` of the modulation of element `e`, zero for a constant element
  (`margin_budget`). Below the threshold some modulated element injects `W̃_e > 0`, and together
  they inject more than `∫ ẋᵀDẋ − m₀(2 − m₀) Ê(t₀)` (`warning_source`).
* Attribution, first order: in the slow flow `Ȧ = −(α₀ + iΔ)A + gĀ`, `g = Σ_e g_e`, the energy
  balance is `d|A|²/dt = −2α₀|A|² + Σ_e P_e` with the element power `P_e = 2 Re(g_e Ā²)`
  (`slowFlow_power`). On the critical mode (exponent `w − α₀`, `w² = |g|² − Δ²`)
  `P_e = 2|A|²(w Re(g_e ḡ) − Δ Im(g_e ḡ))/|g|²` (`elementPower_critical`), while weakening the
  element, `g ↦ g − s g_e`, changes the flip margin `1 − e^{(w − α₀)T}` at the rate
  `T e^{(w − α₀)T} Re(g_e ḡ)/w` (`margin_sensitivity`). At exact tuning `Δ = 0` the two agree:
  the rate is `T e^{(|g| − α₀)T} P_e/(2|A|²)`, positive iff `P_e > 0` (`tuned_sensitivity`);
  off tuning they do not (`detuned_counterexample`).

Scope.
* Generic: estimates, records and families are arbitrary; the margin of a real or complex
  multiplier; the element model `M ẍ + D ẋ + K(t) x = 0` of `EnergyAttribution` with a real
  Floquet window (no sign or definiteness hypotheses for the budget); the complex slow flow of
  `theorem/ParametricResonance/SlowFlow.lean` for the first-order statements, whose flip margin is
  that of the resonant normal form (`Margin.nf_flip_margin`); the transfer to the full `n`-state
  core (`margin = εT(α₀ − w) + O(ε²)` and the slow-flow rate of its first-order coefficient) is
  `theorem/ParametricResonance/MarginRate.lean`.
* The probability bounds are Chebyshev bounds inherited from `Estimation.YuleWalker`.
* No model family and no measured record; the swing and network instances are in
  `theorem/PowerSystem/ForcedOscillation/EarlyWarning.lean`.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023), §2.1 (ambient mode meters,
damping estimation), §3.1 and §3.3 (energy mechanism, ringdown analysis); ENTSO-E/WindEurope
Technical Group on Forced Oscillations Report (2026) (monitoring of oscillations and of the
damping of critical modes, alarms); Brockwell and Davis, *Time Series: Theory and Methods*, 2nd
ed. (1991), §8.1; Landau–Lifshitz, *Mechanics*, §27 (parametric resonance); L. Chen, Y. Min,
W. Hu, IEEE Trans. Power Syst. 28 (2013) (dissipating energy flow).

Results.
* `warn`, `warn_eq_true_iff`, `warn_of_abs_sub_le`, `warn_interval`, `warn_error_le`.
* `strobeMargin`, `ywRecordMargin`, `Alert`, `monitor`, `monitor_spec`, `monitor_geometric`,
  `monitor_ringdown`, `monitor_yw`.
* `precursors_flip`, `tendsto_mode_variance_flip`.
* `margin_budget`, `warning_source`.
* `elementPower`, `slowFlow_power`, `elementPower_critical`, `hasDerivAt_sqrt_gap` (the rate
  `Re(g' ḡ)/√(|g|² − Δ²)` of the gap along a differentiable path `g`), `sqrt_gap_hasDerivAt`
  (the rate `−Re(g_e ḡ)/w` of the weakened gap `√(|g − s g_e|² − Δ²)`), `margin_sensitivity`,
  `elementPower_div_critical`, `tuned_sensitivity`, `detuned_counterexample`.

Corrections.
* A damping alarm "warn when the estimated damping of a mode is below a threshold" (the mode-meter
  practice of TR-110 §2.1 and the monitoring recommendations of the ENTSO-E report) has a
  guarantee only with a guard band: it cannot miss when the true margin is below `m₀ − e` and it
  cannot be false when the true margin exceeds `m₀ + e`, `e` the estimation error
  (`warn_of_abs_sub_le`); between the two it may go either way. For ambient data the guard band
  enters through `P(|m̂ − m| ≥ δ) ≤ C(δ)/K` (`monitor_yw`); for a periodically pumped system the
  estimate must be the stroboscopic one, the margin `1 − |μ|` of the Floquet multiplier.
* "A constant element does no work" fails on decaying windows as it does on growing ones: a
  constant positive stiffness injects `(c/2)(1 − μ²)(βᵀx(t₀))² > 0`
  (`EnergyAttribution.work_const_floquet`). The attribution near the threshold uses the excess
  work of the modulation, which vanishes for constant elements, against the frozen-network
  energy (`margin_budget`); it needs no sign hypothesis on the parameters.
* "The element that injects energy is the one whose detuning increases the margin" holds to first
  order at exact 2:1 tuning (`tuned_sensitivity`) and fails off tuning: with `g = 1`,
  `g_e = −1/10 − i`, `Δ = 4/5` the element power on the critical mode is `37/5 > 0` while weakening
  the element lowers the margin at the rate `T e^{(3/5 − α₀)T}/6` (`detuned_counterexample`).
* The node DEF cannot attribute a parametric source (`EnergyAttribution.nodeDEF_parametric_nonpos`);
  the margin budget is stated with the branch (element) quantities.
-/

noncomputable section
namespace powerlib.ParametricResonance.EarlyWarning

open Matrix Filter MeasureTheory ProbabilityTheory Set Function Complex
open scoped Topology ENNReal
open powerlib.ParametricResonance.Margin (margin ratioMargin ywMargin)
open powerlib.ParametricResonance.RecordClassifier (Record Settings Verdict classifyRecord)
open powerlib.ParametricResonance.EnergyAttribution (stiffness energy work dissipation)

/-! ## The warning rule -/

/-- The **margin warning**: raised when the margin estimate `x` is below the threshold `m₀`. -/
def warn (m₀ x : ℝ) : Bool := decide (x < m₀)

@[tmio T, powerlib_foundation] theorem warn_eq_true_iff (m₀ x : ℝ) :
    warn m₀ x = true ↔ x < m₀ := by
  simp [warn]

/-- **Soundness and false-warning freedom with a guard band.** If the estimate is within `e` of
the margin, `|x − m| ≤ e`, the warning is raised whenever `m < m₀ − e` (no missed warning) and is
not raised whenever `m ≥ m₀ + e` (no false warning). -/
@[tmio T, powerlib_foundation] theorem warn_of_abs_sub_le {m₀ m x e : ℝ} (h : |x - m| ≤ e) :
    (m < m₀ - e → warn m₀ x = true) ∧ (m₀ + e ≤ m → warn m₀ x = false) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨fun hm => (warn_eq_true_iff m₀ x).2 (by linarith), fun hm => ?_⟩
  simp only [warn, decide_eq_false_iff_not, not_lt]
  linarith

/-- **The rule on a certified interval.** If `L ≤ m ≤ U`, the warning on the lower end `L` is
raised whenever `m < m₀` (it never misses) and is not raised once `m ≥ m₀ + (U − L)`. -/
@[tmio T, powerlib_foundation] theorem warn_interval {m₀ m L U : ℝ} (hL : L ≤ m) (hU : m ≤ U) :
    (m < m₀ → warn m₀ L = true) ∧ (m₀ + (U - L) ≤ m → warn m₀ L = false) := by
  refine ⟨fun hm => (warn_eq_true_iff m₀ L).2 (by linarith), fun hm => ?_⟩
  simp only [warn, decide_eq_false_iff_not, not_lt]
  linarith

/-- **Error probabilities of the rule.** For a random estimate `x`, with the guard band `δ`: if
`m + δ ≤ m₀` the probability of a missed warning, and if `m₀ + δ ≤ m` the probability of a false
warning, is at most `P(|x − m| ≥ δ)`. -/
@[tmio T, powerlib_foundation] theorem warn_error_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (x : Ω → ℝ) {m₀ m δ : ℝ} :
    (m + δ ≤ m₀ → P {ω | warn m₀ (x ω) = false} ≤ P {ω | δ ≤ |x ω - m|}) ∧
      (m₀ + δ ≤ m → P {ω | warn m₀ (x ω) = true} ≤ P {ω | δ ≤ |x ω - m|}) := by
  refine ⟨fun hm => measure_mono fun ω hω => ?_, fun hm => measure_mono fun ω hω => ?_⟩
  · simp only [mem_ofPred_eq, warn, decide_eq_false_iff_not, not_lt] at hω ⊢
    exact le_trans (by linarith) (le_abs_self _)
  · simp only [mem_ofPred_eq, warn_eq_true_iff] at hω ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

/-! ## The margin stage of the record classifier -/

/-- The **stroboscopic margin** of a record: the ratio margin `1 − |y_{k+1}/y_k|` of the
once-per-pump-period samples `y_j = R.y(j N)` at the period index `k` of the settings. -/
def strobeMargin (c : Settings) (R : Record) : ℝ :=
  ratioMargin (fun j : ℕ => R.y (j * R.N)) c.k

/-- The **Yule–Walker margin** of the first `K` once-per-period samples of a record. -/
def ywRecordMargin (K : ℕ) (R : Record) : ℝ := ywMargin (fun j : ℕ => R.y (j * R.N)) K

/-- The output of the monitor: the verdict of the record classifier and the margin warning. -/
structure Alert where
  /-- the verdict of `RecordClassifier.classifyRecord` -/
  verdict : Verdict
  /-- the margin warning -/
  warning : Bool

/-- The **monitor**: the record classifier followed by the margin warning with threshold `m₀`
on the margin estimate `est`. -/
def monitor (c : Settings) (m₀ : ℝ) (est : Record → ℝ) (R : Record) : Alert :=
  ⟨classifyRecord c R, warn m₀ (est R)⟩

/-- The monitor keeps the verdict of the record classifier and warns iff the estimate is below
the threshold. -/
@[tmio T, powerlib_foundation] theorem monitor_spec (c : Settings) (m₀ : ℝ) (est : Record → ℝ)
    (R : Record) :
    (monitor c m₀ est R).verdict = classifyRecord c R ∧
      ((monitor c m₀ est R).warning = true ↔ est R < m₀) :=
  ⟨rfl, warn_eq_true_iff m₀ (est R)⟩

/-- **Exactness on a single Floquet mode.** If the stroboscopic samples of the record satisfy
`y_{k+1} = μ y_k ≠ 0` at the period index `k` of the settings, the stroboscopic margin is
`1 − |μ|` and the monitor warns iff `1 − |μ| < m₀`. -/
@[tmio T, powerlib_foundation] theorem monitor_geometric (c : Settings) (m₀ : ℝ) {R : Record}
    {μ : ℝ} (h : R.y ((c.k + 1 : ℕ) * R.N) = μ * R.y (c.k * R.N)) (h0 : R.y (c.k * R.N) ≠ 0) :
    strobeMargin c R = margin μ ∧
      ((monitor c m₀ (strobeMargin c) R).warning = true ↔ margin μ < m₀) := by
  have hs : strobeMargin c R = margin μ := Margin.ratioMargin_geometric h h0
  exact ⟨hs, by rw [(monitor_spec c m₀ _ R).2, hs]⟩

open Finset in
/-- **Ringdown soundness of the monitor.** Let the once-per-period samples of the record be the
output `C ⬝ x(jT)` of a free response of a continuous `T`-periodic system plus measurement errors
`|e_j| ≤ η`, under the hypotheses of `Margin.ratioMargin_floquet_noisy` at the period index `k` of
the settings, and let `E` be its error bound. Then the warning is raised whenever
`1 − |μ_{i₀}| < m₀ − E` and is not raised whenever `1 − |μ_{i₀}| ≥ m₀ + E`. -/
@[tmio T, powerlib_foundation] theorem monitor_ringdown {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ} (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (Periodic.vecField A) (Set.Ici 0)) {C : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : Signal.StroboscopicProny.modalAmp (algebraMap ℝ ℂ ∘ C) V W
      (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) (hμ : μ i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) {e : ℕ → ℝ} {η : ℝ}
    (he : ∀ k, |e k| ≤ η) (c : Settings) (m₀ : ℝ) {R : Record}
    (hR : ∀ j : ℕ, R.y (j * R.N) = C ⬝ᵥ x (j * T) + e j)
    (hk : 2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * ρ ^ c.k + η) ≤ ‖b i₀‖ * ‖μ i₀‖ ^ c.k) :
    (margin (μ i₀) < m₀ - 2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ + ‖μ i₀‖) * ρ ^ c.k +
        (1 + ‖μ i₀‖) * η) / (‖b i₀‖ * ‖μ i₀‖ ^ c.k) →
      (monitor c m₀ (strobeMargin c) R).warning = true) ∧
    (m₀ + 2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ + ‖μ i₀‖) * ρ ^ c.k +
        (1 + ‖μ i₀‖) * η) / (‖b i₀‖ * ‖μ i₀‖ ^ c.k) ≤ margin (μ i₀) →
      (monitor c m₀ (strobeMargin c) R).warning = false) := by
  obtain ⟨-, h1⟩ := Margin.ratioMargin_floquet_noisy hA hP hT hx hWV hM hb ha hμ hρ he hk
  have hs : strobeMargin c R = ratioMargin (fun j : ℕ => C ⬝ᵥ x (j * T) + e j) c.k := by
    rw [strobeMargin]
    exact congrArg (ratioMargin · c.k) (funext hR)
  rw [← hs] at h1
  exact warn_of_abs_sub_le h1

/-- **The ambient-data monitor.** Let the once-per-period samples of the random record `R ω` be
the mode coordinate `ℓ ⬝ x_j(ω)` of a stroboscopic chain `x_{j+1} = M x_j + ξ_j`, `ℓᵀ M = μ ℓᵀ`,
under the hypotheses of `Margin.ywMargin_deviation_le`, and estimate the margin by the
Yule–Walker margin of `K > 0` periods. For the guard band `δ > 0`, if `1 − |μ| + δ ≤ m₀` the
probability of a missed warning, and if `m₀ + δ ≤ 1 − |μ|` the probability of a false warning,
is at most `C(δ)/K` with the constant of `Estimation.YuleWalker.ywEst_deviation_le`; both tend to
`0` as `K → ∞`. -/
@[tmio T, powerlib_foundation] theorem monitor_yw {X : Type*} [Fintype X] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix X X ℝ} {ℓ : X → ℝ} {μ q κ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ)
    {x ξ : ℕ → Ω → X → ℝ} (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    {ε : ℕ → Ω → ℝ} (hε : ParametricResonance.ModeMeter.modeInnov ℓ (x 0) ξ = ε)
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P)
    (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0) (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q)
    (hL4 : ∀ k, 0 < k → MemLp (fun ω => ε k ω ^ 2) 2 P)
    (hκ : ∀ k, 0 < k → variance (fun ω => ε k ω ^ 2) P ≤ κ) (hμ : |μ| < 1) (hq : 0 < q)
    (c : Settings) (m₀ : ℝ) {R : Ω → Record} (hR : ∀ ω (j : ℕ), (R ω).y (j * (R ω).N) = ℓ ⬝ᵥ x j ω)
    {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    (margin μ + δ ≤ m₀ →
      P {ω | (monitor c m₀ (ywRecordMargin K) (R ω)).warning = false} ≤
        ENNReal.ofReal ((4 * κ / q ^ 2 + 264 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / q +
          16 * (1 - μ ^ 2) ^ 2 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / (δ ^ 2 * q)) / K)) ∧
    (m₀ + δ ≤ margin μ →
      P {ω | (monitor c m₀ (ywRecordMargin K) (R ω)).warning = true} ≤
        ENNReal.ofReal ((4 * κ / q ^ 2 + 264 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / q +
          16 * (1 - μ ^ 2) ^ 2 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / (δ ^ 2 * q)) / K)) := by
  have hest : ∀ ω, ywRecordMargin K (R ω) = ywMargin (fun j => ℓ ⬝ᵥ x j ω) K := fun ω => by
    rw [ywRecordMargin]
    exact congrArg (ywMargin · K) (funext (hR ω))
  have hdev := Margin.ywMargin_deviation_le (X := X) hℓ hstep hε hm hind hL2 hmean hvar hL4 hκ
    hμ hq hK hδ
  obtain ⟨h1, h2⟩ := warn_error_le P (fun ω => ywMargin (fun j => ℓ ⬝ᵥ x j ω) K)
    (m₀ := m₀) (m := margin μ) (δ := δ)
  simp only [monitor, hest]
  exact ⟨fun hm => (h1 hm).trans hdev, fun hm => (h2 hm).trans hdev⟩

/-! ## Precursors as the flip multiplier tends to `−1` -/

/-- **The monotone precursors of the flip boundary.** Along a filter on which the real flip
multiplier `μ_i` tends to `−1` from inside: the margin tends to `0⁺`; the stationary mode variance
`q/(1 − μ_i²)` (`ModeMeter.mode_statCov`) tends to `+∞`; every gain `G_i` with `κ ≤ m_i G_i`
(the form of `Margin.margin_flip_gain` and `Margin.margin_two_state_gain`, `κ > 0` the modal
input) tends to `+∞`; and the margin warning with any threshold `m₀ > 0` is eventually raised.
The lag-one autocorrelation of the mode coordinate is `μ_i` (`Margin.margin_eq_lag_one`), which
tends to `−1`. -/
@[tmio T, powerlib_foundation] theorem precursors_flip {ι : Type*} {l : Filter ι} {μ : ι → ℝ}
    (hμ : Tendsto μ l (𝓝[>] (-1))) {q κ m₀ : ℝ} (hq : 0 < q) (hκ : 0 < κ) (hm₀ : 0 < m₀)
    {G : ι → ℝ} (hG : ∀ i, κ ≤ margin (μ i) * G i) :
    Tendsto (fun i => margin (μ i)) l (𝓝[>] 0) ∧
      Tendsto (fun i => q / (1 - μ i ^ 2)) l atTop ∧ Tendsto G l atTop ∧
      ∀ᶠ i in l, warn m₀ (margin (μ i)) = true := by
  have hμn := (tendsto_nhdsWithin_iff.1 hμ).1
  have hev : ∀ᶠ i in l, μ i ∈ Ioo (-1 : ℝ) 0 := hμ (Ioo_mem_nhdsGT (by norm_num))
  have hm0 : Tendsto (fun i => margin (μ i)) l (𝓝 0) := by
    have h : Tendsto (fun i => 1 - |μ i|) l (𝓝 (1 - |(-1 : ℝ)|)) :=
      tendsto_const_nhds.sub ((continuous_abs.tendsto _).comp hμn)
    norm_num at h
    refine h.congr fun i => ?_
    simp [Margin.margin_ofReal]
  have hpos : ∀ᶠ i in l, 0 < margin (μ i) := hev.mono fun i hi => by
    rw [Margin.margin_ofReal, abs_of_neg hi.2]; linarith [hi.1]
  have hm : Tendsto (fun i => margin (μ i)) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hm0, hpos⟩
  refine ⟨hm, (ParametricResonance.ModeMeter.tendsto_modeVariance_flip hq).comp hμ, ?_, ?_⟩
  · refine tendsto_atTop_mono' l (hpos.mono fun i hi => ?_)
      ((tendsto_inv_nhdsGT_zero.comp hm).const_mul_atTop hκ)
    simp only [Function.comp, ← div_eq_mul_inv]
    rw [div_le_iff₀ hi]
    linarith [hG i]
  · filter_upwards [hm0 (Iio_mem_nhds hm₀)] with i hi
    exact (warn_eq_true_iff _ _).2 hi

/-- **The variance precursor at system level.** For a family of stable chains
(`ρ(M_i) < 1`, `ℓ_iᵀ M_i = μ_i ℓ_iᵀ`) with projected noise bounded below, `ℓ_iᵀ Q_i ℓ_i ≥ q₀ > 0`,
whose multiplier tends to `−1` from inside, the stationary variance `ℓ_iᵀ Σ_i ℓ_i` of the mode
coordinate tends to `+∞`. -/
@[tmio T, powerlib_foundation] theorem tendsto_mode_variance_flip {X : Type*} [Fintype X]
    [DecidableEq X] {ι : Type*} {l : Filter ι} {M Q : ι → Matrix X X ℝ} {ℓ : ι → X → ℝ}
    {μ : ι → ℝ} (hM : ∀ i, spectralRadius ℂ ((M i).map (algebraMap ℝ ℂ)) < 1)
    (hℓ : ∀ i, ℓ i ᵥ* M i = μ i • ℓ i) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hq : ∀ i, q₀ ≤ ℓ i ⬝ᵥ (Q i *ᵥ ℓ i)) (hμ : Tendsto μ l (𝓝[>] (-1))) :
    Tendsto (fun i => ℓ i ⬝ᵥ (LinearAlgebra.statCov (M i) (Q i) *ᵥ ℓ i)) l atTop := by
  have hev : ∀ᶠ i in l, μ i ∈ Ioo (-1 : ℝ) 1 := hμ (Ioo_mem_nhdsGT (by norm_num))
  refine tendsto_atTop_mono' l (hev.mono fun i hi => ?_)
    ((ParametricResonance.ModeMeter.tendsto_modeVariance_flip hq₀).comp hμ)
  have hd : 0 < 1 - μ i ^ 2 := by nlinarith [hi.1, hi.2]
  show q₀ / (1 - μ i ^ 2) ≤ ℓ i ⬝ᵥ (LinearAlgebra.statCov (M i) (Q i) *ᵥ ℓ i)
  rw [ParametricResonance.ModeMeter.mode_statCov (hM i) (hℓ i)]
  exact div_le_div_of_nonneg_right (hq i) hd.le

/-! ## Attribution: the margin budget of the element model -/

section Budget

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **The margin budget.** For the element model `M ẍ + D ẋ + K(t) x = 0`,
`K(t) = K₀ + Σ_e p_e(t) b_e b_eᵀ` (`Mᵀ = M`, `K₀ᵀ = K₀`), on a real Floquet window
`x(t₁) = μ x(t₀)`, `ẋ(t₁) = μ ẋ(t₀)`, the energy of the network frozen at `t₀`,
`Ê = ½ ẋᵀMẋ + ½ xᵀK(t₀)x`, satisfies `m(2 − m) Ê(t₀) = ∫ ẋᵀDẋ − Σ_e W̃_e`, `m = 1 − |μ|`, with
the excess work `W̃_e = W(p_e − p_e(t₀))` of the modulation of element `e` (zero for an element
that is constant on the window). -/
@[tmio T, powerlib_foundation] theorem margin_budget {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M)
    (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) :
    margin μ * (2 - margin μ) * energy M (stiffness K₀ b p t₀) x v t₀ =
      dissipation D v t₀ t₁ - ∑ e, work (fun t => p e t - p e t₀) (b e) x v t₀ t₁ := by
  have hK : stiffness K₀ b p =
      stiffness (stiffness K₀ b p t₀) b (fun e t => p e t - p e t₀) := by
    funext t
    simp only [stiffness, sub_smul, Finset.sum_sub_distrib]
    abel
  have hsym : (stiffness K₀ b p t₀)ᵀ = stiffness K₀ b p t₀ := by
    ext i j
    simp only [stiffness, Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [← Matrix.transpose_apply K₀ j i, hK₀]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  have h := EnergyAttribution.sum_work_floquet (D := D) (b := b)
    (p := fun e t => p e t - p e t₀) hM hsym hx hv (fun e => (hp e).sub continuous_const)
    (fun t => by rw [← hK]; exact heq t) hx₁ hv₁
  rw [h, Margin.margin_ofReal]
  have : (1 - |μ|) * (2 - (1 - |μ|)) = 1 - μ ^ 2 := by rw [← sq_abs μ]; ring
  rw [this]
  ring

/-- **Attribution below the threshold.** Under the hypotheses of `margin_budget`, if the margin
is below the threshold, `1 − |μ| < m₀ ≤ 1`, the frozen-network energy is positive and the
dissipation over the window is at least `m₀(2 − m₀) Ê(t₀)`, then the modulated elements inject
more than `∫ ẋᵀDẋ − m₀(2 − m₀) Ê(t₀) ≥ 0` in excess work, some element injects `W̃_e > 0`, and
every such element is modulated on the window. -/
@[tmio T, powerlib_foundation] theorem warning_source {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M)
    (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) {m₀ : ℝ} (hm : margin μ < m₀)
    (hm₀ : m₀ ≤ 1) (hE : 0 < energy M (stiffness K₀ b p t₀) x v t₀)
    (hdiss : m₀ * (2 - m₀) * energy M (stiffness K₀ b p t₀) x v t₀ ≤ dissipation D v t₀ t₁) :
    dissipation D v t₀ t₁ - m₀ * (2 - m₀) * energy M (stiffness K₀ b p t₀) x v t₀ <
        ∑ e, work (fun t => p e t - p e t₀) (b e) x v t₀ t₁ ∧
      ∃ e, 0 < work (fun t => p e t - p e t₀) (b e) x v t₀ t₁ ∧
        ∃ t ∈ uIcc t₀ t₁, p e t ≠ p e t₀ := by
  have hB := margin_budget hM hK₀ hx hv hp heq hx₁ hv₁
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hmono : margin μ * (2 - margin μ) < m₀ * (2 - m₀) := by nlinarith
  have hlt : dissipation D v t₀ t₁ - m₀ * (2 - m₀) * energy M (stiffness K₀ b p t₀) x v t₀ <
      ∑ e, work (fun t => p e t - p e t₀) (b e) x v t₀ t₁ := by
    nlinarith [mul_lt_mul_of_pos_right hmono hE]
  obtain ⟨e, he⟩ : ∃ e, 0 < work (fun t => p e t - p e t₀) (b e) x v t₀ t₁ := by
    by_contra hne
    push Not at hne
    have := Finset.sum_nonpos fun e (_ : e ∈ Finset.univ) => hne e
    linarith
  refine ⟨hlt, e, he, ?_⟩
  by_contra hc
  push Not at hc
  have hz : work (fun t => p e t - p e t₀) (b e) x v t₀ t₁ = 0 := by
    rw [EnergyAttribution.work_const_floquet hx hvc (c := 0)
      (fun t ht => by rw [hc t ht, sub_self]) hx₁]
    ring
  linarith

end Budget

/-! ## Attribution to first order: the slow flow -/

/-- The **element power** `P_e = 2 Re(g_e Ā²)` of a pump contribution `g_e` on the slow-flow
amplitude `A`. -/
def elementPower (gₑ A : ℂ) : ℝ := 2 * (gₑ * (starRingEnd ℂ) A ^ 2).re

/-- **The energy balance of the slow flow by elements.** For `Ȧ = −(α₀ + iΔ)A + gĀ` with
`g = Σ_e g_e` (for instance the entry contributions of `Element.sum_contribution`),
`d|A|²/dt = 2 Re(Ā Ȧ) = −2α₀|A|² + Σ_e P_e`. -/
@[tmio T, powerlib_foundation] theorem slowFlow_power {ι : Type*} (s : Finset ι) (α₀ Δ : ℝ)
    (g : ι → ℂ) (A : ℂ) :
    2 * ((starRingEnd ℂ) A * slowFlowField α₀ Δ (∑ e ∈ s, g e) A).re =
      -2 * α₀ * ‖A‖ ^ 2 + ∑ e ∈ s, elementPower (g e) A := by
  have h1 : (starRingEnd ℂ) A * A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (starRingEnd ℂ) A * slowFlowField α₀ Δ (∑ e ∈ s, g e) A =
      -((α₀ : ℂ) + (Δ : ℂ) * I) * ((starRingEnd ℂ) A * A) +
        ∑ e ∈ s, g e * (starRingEnd ℂ) A ^ 2 := by
    rw [slowFlowField, ← Finset.sum_mul]; ring
  have h3 : (-((α₀ : ℂ) + (Δ : ℂ) * I) * ((‖A‖ ^ 2 : ℝ) : ℂ)).re = -α₀ * ‖A‖ ^ 2 := by
    rw [Complex.re_mul_ofReal]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [h2, h1, Complex.add_re, Complex.re_sum, h3, mul_add, Finset.mul_sum]
  simp only [elementPower]
  ring

/-- **The element power on the critical mode.** If `A` is a real eigen-direction of the slow
flow, `−(α₀ + iΔ)A + gĀ = (w − α₀)A` (the critical mode has `w² = |g|² − Δ²`), and `g ≠ 0`, then
`P_e = 2|A|²(w Re(g_e ḡ) − Δ Im(g_e ḡ))/|g|²` for every `g_e`. -/
@[tmio T, powerlib_foundation] theorem elementPower_critical {α₀ Δ w : ℝ} {g A : ℂ}
    (hg : g ≠ 0) (hA : slowFlowField α₀ Δ g A = ((w - α₀ : ℝ) : ℂ) * A) (gₑ : ℂ) :
    elementPower gₑ A = 2 * ‖A‖ ^ 2 *
      (w * (gₑ * (starRingEnd ℂ) g).re - Δ * (gₑ * (starRingEnd ℂ) g).im) / ‖g‖ ^ 2 := by
  have hgA : g * (starRingEnd ℂ) A = ((w : ℂ) + (Δ : ℂ) * I) * A := by
    rw [slowFlowField] at hA
    push_cast at hA
    linear_combination hA
  have hgg : g * (starRingEnd ℂ) g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hAA : A * (starRingEnd ℂ) A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : gₑ * (starRingEnd ℂ) A ^ 2 * ((‖g‖ ^ 2 : ℝ) : ℂ) =
      gₑ * (starRingEnd ℂ) g * ((w : ℂ) + (Δ : ℂ) * I) * ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hgg, ← hAA]
    linear_combination (gₑ * (starRingEnd ℂ) g * (starRingEnd ℂ) A) * hgA
  have hre := congrArg Complex.re key
  rw [Complex.re_mul_ofReal, Complex.re_mul_ofReal] at hre
  have hz : (gₑ * (starRingEnd ℂ) g * ((w : ℂ) + (Δ : ℂ) * I)).re =
      w * (gₑ * (starRingEnd ℂ) g).re - Δ * (gₑ * (starRingEnd ℂ) g).im := by
    rw [Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hz] at hre
  have hg2 : 0 < ‖g‖ ^ 2 := by positivity
  rw [elementPower, eq_div_iff hg2.ne']
  linear_combination 2 * hre

/-- **The rate of the gap along a path.** For `g` differentiable at `r` with `Δ² < |g(r)|²`,
`x ↦ √(|g(x)|² − Δ²)` has derivative `Re(g' ḡ(r))/√(|g(r)|² − Δ²)` at `r`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_sqrt_gap {Δ : ℝ} {g : ℝ → ℂ} {g' : ℂ} {r : ℝ}
    (hg : HasDerivAt g g' r) (hΔ : Δ ^ 2 < ‖g r‖ ^ 2) :
    HasDerivAt (fun x => Real.sqrt (‖g x‖ ^ 2 - Δ ^ 2))
      ((g' * (starRingEnd ℂ) (g r)).re / Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2)) r := by
  set w := Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  refine ((hg.norm_sq.sub_const (Δ ^ 2)).sqrt (by linarith)).congr_deriv ?_
  rw [Complex.inner, ← hw]
  field_simp

/-- **The rate of the weakened gap.** For `w > 0`, `w² = |g|² − Δ²`, weakening the element
`g_e`, `g ↦ g − s g_e`, moves `√(|g − s g_e|² − Δ²)` at `s = 0` at the rate `−Re(g_e ḡ)/w`
(`hasDerivAt_sqrt_gap` along `s ↦ g − s g_e`). -/
@[tmio T, powerlib_foundation] theorem sqrt_gap_hasDerivAt {Δ w : ℝ} {g gₑ : ℂ} (hw : 0 < w)
    (hw2 : w ^ 2 = ‖g‖ ^ 2 - Δ ^ 2) :
    HasDerivAt (fun s : ℝ => Real.sqrt (‖g - (s : ℂ) * gₑ‖ ^ 2 - Δ ^ 2))
      (-((gₑ * (starRingEnd ℂ) g).re / w)) 0 := by
  have hp : HasDerivAt (fun s : ℝ => g - (s : ℂ) * gₑ) (-gₑ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const gₑ).const_sub g
  have h0 : g - ((0 : ℝ) : ℂ) * gₑ = g := by simp
  have h := hasDerivAt_sqrt_gap (Δ := Δ) hp (by rw [h0]; nlinarith [pow_pos hw 2])
  rw [h0, ← hw2, Real.sqrt_sq hw.le] at h
  refine h.congr_deriv ?_
  rw [neg_mul, Complex.neg_re, neg_div]

/-- **First-order sensitivity of the flip margin to weakening an element.** Let `w > 0`,
`w² = |g|² − Δ²`. Weakening the element `g_e`, `g ↦ g − s g_e`, changes the flip margin
`1 − e^{(√(|g − s g_e|² − Δ²) − α₀)T}` of the normal form (`Margin.nf_flip_margin`) at `s = 0` at
the rate `T e^{(w − α₀)T} Re(g_e ḡ)/w` (`sqrt_gap_hasDerivAt`). -/
@[tmio T, powerlib_foundation] theorem margin_sensitivity {α₀ Δ T w : ℝ} {g gₑ : ℂ}
    (hw : 0 < w) (hw2 : w ^ 2 = ‖g‖ ^ 2 - Δ ^ 2) :
    HasDerivAt
      (fun s : ℝ => 1 - Real.exp ((Real.sqrt (‖g - (s : ℂ) * gₑ‖ ^ 2 - Δ ^ 2) - α₀) * T))
      (T * Real.exp ((w - α₀) * T) * ((gₑ * (starRingEnd ℂ) g).re / w)) 0 := by
  have hfin :=
    ((((sqrt_gap_hasDerivAt (gₑ := gₑ) hw hw2).sub_const α₀).mul_const T).exp).const_sub 1
  convert hfin using 1
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  rw [show ‖g‖ ^ 2 - Δ ^ 2 = w ^ 2 by linarith, Real.sqrt_sq hw.le]
  ring

/-- **The element power over the mode energy at exact tuning.** At `Δ = 0`, on a critical mode
`A ≠ 0` (`−α₀ A + gĀ = (|g| − α₀) A`, `g ≠ 0`): `P_e/(2|A|²) = Re(g_e ḡ)/|g|`
(`elementPower_critical`). -/
@[tmio T, powerlib_foundation] theorem elementPower_div_critical {α₀ : ℝ} {g A : ℂ} (hg : g ≠ 0)
    (hA0 : A ≠ 0) (hA : slowFlowField α₀ 0 g A = ((‖g‖ - α₀ : ℝ) : ℂ) * A) (gₑ : ℂ) :
    elementPower gₑ A / (2 * ‖A‖ ^ 2) = (gₑ * (starRingEnd ℂ) g).re / ‖g‖ := by
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hApos : 0 < ‖A‖ := norm_pos_iff.2 hA0
  rw [elementPower_critical hg hA gₑ]
  field_simp
  ring

/-- **At exact tuning the element power is the margin sensitivity.** At `Δ = 0`, on a critical
mode `A ≠ 0` (`−α₀ A + gĀ = (|g| − α₀) A`, `g ≠ 0`), weakening the element `g_e` changes the flip
margin `1 − e^{(|g − s g_e| − α₀)T}` at the rate `T e^{(|g| − α₀)T} P_e/(2|A|²)`; for `T > 0` the
margin increases to first order iff the element injects energy, `P_e > 0`. -/
@[tmio T, powerlib_foundation] theorem tuned_sensitivity {α₀ T : ℝ} (hT : 0 < T) {g gₑ A : ℂ}
    (hg : g ≠ 0) (hA0 : A ≠ 0) (hA : slowFlowField α₀ 0 g A = ((‖g‖ - α₀ : ℝ) : ℂ) * A) :
    HasDerivAt (fun s : ℝ => 1 - Real.exp ((‖g - (s : ℂ) * gₑ‖ - α₀) * T))
        (T * Real.exp ((‖g‖ - α₀) * T) * (elementPower gₑ A / (2 * ‖A‖ ^ 2))) 0 ∧
      (0 < elementPower gₑ A ↔
        0 < T * Real.exp ((‖g‖ - α₀) * T) * (elementPower gₑ A / (2 * ‖A‖ ^ 2))) := by
  have hApos : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hS := margin_sensitivity (α₀ := α₀) (Δ := 0) (T := T) (gₑ := gₑ) (norm_pos_iff.2 hg)
    (by ring)
  have hf : (fun s : ℝ => 1 - Real.exp ((Real.sqrt (‖g - (s : ℂ) * gₑ‖ ^ 2 - 0 ^ 2) - α₀) * T)) =
      fun s : ℝ => 1 - Real.exp ((‖g - (s : ℂ) * gₑ‖ - α₀) * T) := by
    funext s
    rw [show ‖g - (s : ℂ) * gₑ‖ ^ 2 - (0 : ℝ) ^ 2 = ‖g - (s : ℂ) * gₑ‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hf] at hS
  refine ⟨by rw [elementPower_div_critical hg hA0 hA]; exact hS, ?_⟩
  have hc : 0 < T * Real.exp ((‖g‖ - α₀) * T) / (2 * ‖A‖ ^ 2) := by positivity
  rw [show T * Real.exp ((‖g‖ - α₀) * T) * (elementPower gₑ A / (2 * ‖A‖ ^ 2)) =
    T * Real.exp ((‖g‖ - α₀) * T) / (2 * ‖A‖ ^ 2) * elementPower gₑ A by ring]
  exact (mul_pos_iff_of_pos_left hc).symm

/-- **Off tuning the element power does not give the sign of the margin sensitivity.** With
`g = 1`, `Δ = 4/5` (so `w = 3/5`), `g_e = −1/10 − i` and the critical mode `A = 2 − i`: the
element power is `P_e = 37/5 > 0`, but weakening the element lowers the flip margin to first
order, at the rate `T e^{(3/5 − α₀)T}/6`. -/
@[tmio T, powerlib_foundation] theorem detuned_counterexample (α₀ T : ℝ) :
    slowFlowField α₀ (4 / 5) 1 (2 - I) = ((3 / 5 - α₀ : ℝ) : ℂ) * (2 - I) ∧
      elementPower (-1 / 10 - I) (2 - I) = 37 / 5 ∧
      HasDerivAt (fun s : ℝ => 1 - Real.exp
          ((Real.sqrt (‖1 - (s : ℂ) * (-1 / 10 - I)‖ ^ 2 - (4 / 5) ^ 2) - α₀) * T))
        (-(T * Real.exp ((3 / 5 - α₀) * T)) / 6) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [slowFlowField] <;> ring
  · simp [elementPower, Complex.mul_re, sq]
    norm_num
  · have h := margin_sensitivity (α₀ := α₀) (Δ := 4 / 5) (T := T) (g := 1)
      (gₑ := -1 / 10 - I) (w := 3 / 5) (by norm_num) (by simp; norm_num)
    convert h using 1
    simp
    ring

end powerlib.ParametricResonance.EarlyWarning
