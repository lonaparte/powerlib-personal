import theorem.ParametricResonance.Ringdown
import theorem.ParametricResonance.RobustHalfFrequency
import theorem.ParametricResonance.HalfLineTest
import theorem.ParametricResonance.HalfFrequencyTolerance
import theorem.ParametricResonance.FrequencyLocking
import theorem.ParametricResonance.CombinationSignature
import theorem.ParametricResonance.MixedSignature
import theorem.LTI.StartUpForced

/-! # The record classifier: natural, forced, principal parametric, combination

TR-110 decides between two mechanisms, natural and forced, from the start-up slope and the
harmonic content of a record. This module composes the record-level tests of the library into
one procedure `classifyRecord` on a sampled record, with the verdicts `Verdict`: those of the
corrected start-up method `Ringdown.Verdict` (natural, forced, parametric — here the principal
parametric verdict: a real negative multiplier, lines locked at `(k + ½)Ω` — and undecided) and
`combination` (a complex multiplier pair, lines with `ν₁ + ν₂ ∈ Ωℤ`). Each stage is a named
definition with its own lemmas:
* `strobe` (D7): `Ringdown.classifyStrobe` on three samples one pump period apart and the TR-110
  slope reading;
* `halfStat`, `halfLine` (D1, D2): the windowed DFT at the half-integer bins `(j + ½)Ω`,
  `(2j + 1)π/N` rad/sample, against a threshold `Λ`: the leakage threshold `N V(w) rms` of
  `RobustHalfFrequency` on any window, or `Λ = √(γv/M)` of `HalfLineTest` (false alarm `e^{−γ}`
  per bin) under white Gaussian noise on the aligned rectangular window;
* `lock` (D3): the 2:1 test `HalfFrequencyTolerance.Passes` of the strongest line against the
  pump estimate, tolerance `τℓ`;
* `pairTest` (D10): two lines in the base band `(τc, Ω̂ − τc)`, the first one away from `Ω̂/2`,
  with `|ν̂₁ + ν̂₂ − Ω̂| ≤ τc`.
The procedure: a stroboscopic "parametric" is confirmed as principal parametric when `halfLine`
and `lock` pass and is `undecided` otherwise; else a passing `pairTest` gives `combination`; else
the TR-110 verdict of `strobe`.

Model boundary.
* A record (`Record`) is `N` samples per pump period (`h = T/N`), a window of `M` samples, the
  samples `y : ℤ → ℝ`, and four readings (TR-110 slope, pump frequency `Ω̂`, line frequencies
  `ν̂₁`, `ν̂₂`) delivered by estimators that are not modelled: their accuracy enters as hypotheses
  (`|Ω̂ − Ω| ≤ δ_Ω`, `|ν̂ − ν| ≤ δ_ν`, the slope equal to TR-110's `olsSlope`). Records are exact
  samples of a signal of the stated class, or exact samples plus independent `N(0, v)` noise.
  No measured record (Rules §2a).
* Classes, one per statement: LTI `ẋ = Ax + Bu`, `y = Cx + Du` with a continuous `T`-periodic
  input (sustained `2T`-periodic regime and no eigenvalue of `A` on `i(ℤ + ½)Ω`, or a bounded
  state and a line at `ν`); LTP `ẋ = A(t)x` in the Floquet class (a real multiplier with a real
  eigenvector, observed through `C`); L0: a nonlinear `ẋ = G(t, x)` near a `T`-periodic forced
  orbit whose linearization has all multipliers inside the unit circle
  (`Periodic.exp_stable_of_floquet`), observed through a Lipschitz map; scalar signals with the
  shift laws of `Ringdown` (Floquet records, forced start-ups, damped sines, rotating samples).
  Swing, converter and network instances: `theorem/PowerSystem/ForcedOscillation/
  RecordClassifier.lean`.
* The noise statements here concern the principal verdict: white Gaussian noise, periodic content
  of any shape, aligned rectangular window `M = 2LN`. The natural, forced and combination
  verdicts are stated here for exact records; the probability that sample noise changes any
  verdict of a record decided with margin is `classifyRecord_noise`
  (`theorem/ParametricResonance/RecordClassifierNoise.lean`).
* Not verdict stages: the cyclostationarity test (D4: exact second-order statistics, no
  record-level estimator in the library; it does not separate principal from combination), the
  harmonic-transfer and mode-meter estimates (D5, D6: margin estimation, not verdicts); the
  margin warning built on them is the further stage `EarlyWarning.monitor`
  (`theorem/ParametricResonance/EarlyWarning.lean`), which leaves the verdict unchanged.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.2 (start-up slope
method, verdicts natural/forced), §3.3 (ringdown analysis), §3.4–§3.5 (harmonic content of the
steady state, spectral estimation); ENTSO-E/WindEurope Technical Group on Forced Oscillations,
Report (2 July 2026) §1.1 (forced oscillation as the response to a periodic perturbation), §1.2
(resonance with harmonics), the frequency relation between an oscillation and an operating-point
periodicity; G. Floquet (1883), V. A. Yakubovich, V. M. Starzhinskii, "Linear Differential
Equations with Periodic Coefficients" (1975) (multipliers); S. M. Kay, "Fundamentals of
Statistical Signal Processing, Vol. II" (1998) §7.6 (periodogram detection); F. J. Harris, Proc.
IEEE 66 (1978) (windows); A. H. Nayfeh, D. T. Mook, "Nonlinear Oscillations" (1979) §5
(principal and combination parametric resonance).

Results.
* `Verdict`, `Record`, `Settings`; stages `halfStat`, `halfLine`, `strobe`, `lock`, `pairTest`;
  the procedure `classifyRecord`; `classifyRecord_table` — the decision table.
* Stage lemmas: `norm_wdft_le_of_bound` (`|Σ w_k y_k e^{−iθk}| ≤ (Σ|w_k|) η`);
  `halfLine_eq_true_iff`; `halfLine_sound` (D1: with `Λ ≥ N V(w) rms_N` a pass certifies a record
  that is not `N`-periodic on the window); `halfStat_periodic` (D2: aligned rectangular window,
  `N`-periodic record, every statistic `0`); `halfLine_false_of_near_periodic` (a record within
  `η` of an `N`-periodic `p` fails above `V(w) Σ_{n<N} |p_n| + (Σ|w|) η`); `halfLine_falseAlarm`
  (`P(pass) = 1 − (1 − e^{−γ})^{|J|} ≤ |J| e^{−γ}` under periodic content plus noise);
  `halfLine_detect` (`P(pass) ≥ 1 − exp(−(M/v)(|a|/2 − Λ)²)` for a line of amplitude `|a|`);
  `strobe_ne_parametric`, `strobe_eq_ofStartUp`; `lock_eq_true_iff`, `lock_sound` (a pass puts
  the true line off `Ωℤ`), `lock_complete`; `pairTest_eq_true_iff`, `pairTest_sound` (both true
  lines in `(0, Ω)`, the first `≠ Ω/2`), `pairTest_complete`.
* Soundness, principal verdict: `principal_sound_lti` (LTI, sustained, no eigenvalue on
  `i(ℤ + ½)Ω`: never); `principal_sound_window` (any system: the record is not `N`-periodic);
  `principal_sound_lock` (estimated pump: the line is off `Ωℤ` and absent from every continuous
  `T`-periodic signal); `principal_lock_lti` (every bounded LTI explanation has the eigenvalue
  `iν`); `principal_falseAlarm` (noise: probability `≤ 1 − (1 − e^{−γ})^{|J|} ≤ |J| e^{−γ}`);
  `principal_sound_orbit` (L0: near a stable forced orbit, never on late windows),
  `one_le_spectralRadius_of_principal` (sustained principal verdicts from arbitrarily close
  starts force `ρ(M) ≥ 1`).
* Soundness, other verdicts: `combination_sound` (LTI: eigenvalues at `iν₁` and `iν₂`; one real
  Floquet pair: `ν₁ ± ν₂ ∈ Ωℤ` and a non-real multiplier); `startUp_sound` (natural, forced:
  TR-110 verdicts on a non-parametric stroboscopic pattern, pair test failed);
  `floquet_negative_verdict` (a Floquet record with `q < 0` is never natural, forced or
  combination).
* Completeness: `halfLine_of_diff` (the half-line test passes when the differenced record
  carries energy `Σ_{n<N} (y_n − y_{n+N})² > 4N²Λ²`), `principal_complete` (Floquet record
  `y_{n+N} = q y_n`, `q < 0`),
  `principal_complete_antiperiodic`, `principal_complete_mode` (observed LTP mode with `μ < 0`);
  `natural_complete` (sine with `τ < sin²(ωT)`); `forced_complete`, `forced_complete_startUp`
  (TR-110's exact forced start-up); `combination_complete` (rotating samples and a base-band pair).
* Limits: `counterexample_rotation` (the undamped LTI mode at `Ω/2` is classified principal),
  `counterexample_unobserved` (an unobserved multiplier, whatever its value, never is).

Corrections.
* TR-110 §3.2 (two verdicts, natural/forced): a growing period-doubling start-up, `q < −1`,
  receives the verdict "natural" for `ε < ln |q|`; the procedure classifies its record principal
  parametric (`corrects_tr110`), and a Floquet record with `q < 0` never receives a TR-110
  verdict (`floquet_negative_verdict`).
* ENTSO-E/WindEurope (2026) §1.1–§1.2 (a forced oscillation is the response to a periodic
  perturbation, at its frequency and harmonics), sharpened on records: with pump and
  line readings within `δ_Ω`, `δ_ν` and `τℓ ≤ tol_j`, `4 tol_j < Ω`, a principal verdict puts the
  line off `Ωℤ`, so no `T`-periodic response of any system carries it (`principal_sound_lock`),
  and every bounded LTI explanation needs an undamped mode at `iν` (`principal_lock_lti`); a
  half-integer relation alone does not certify a time-varying plant (`counterexample_rotation`).
  Under white Gaussian noise the false-alarm probability of the principal verdict is at most
  `1 − (1 − e^{−γ})^{|J|}` whatever the forced content (`principal_falseAlarm`).
* "No half-frequency line, no parametric instability" is false: an unobserved negative
  multiplier leaves no trace (`counterexample_unobserved`); near a stable forced orbit the
  converse holds on late windows (`principal_sound_orbit`).
-/

noncomputable section
namespace powerlib.ParametricResonance.RecordClassifier

open Complex Filter Topology Matrix Function MeasureTheory ProbabilityTheory
open scoped NNReal
open powerlib.Signal.CrossSpectrum (wdft dft wdft_add)
open powerlib.Signal.Leakage (winVar norm_wdft_periodic_half_le)
open powerlib.ParametricResonance.RobustHalfFrequency (recordRms exists_ne_of_lt_norm_wdft)
open powerlib.ParametricResonance.SampledSignature (recordBin sum_sq_recordBin_odd)
open powerlib.ParametricResonance.HalfLineTest (dft_periodic_halfBin halfLine_multi_falseAlarm
  halfLine_line)
open powerlib.ParametricResonance.HalfFrequencyTolerance (Passes tol test_sound passes_off_lattice)
open powerlib.ParametricResonance.Ringdown (classifyStrobe classifyStrobe_eq_parametric_iff
  classifyStrobe_of_not)
open powerlib.Stochastic.LineDetection (periodogram detectProb)
open powerlib.LTI.StartUp (classify olsSlope peakToPeak)
open powerlib.LTI.FrequencyExclusion (meanVec)
open powerlib.Periodic (monodromy transition transition_mulVec_add_period)
open powerlib.Periodic.Combination (windowMean)

/-! ## Records, settings, verdicts -/

/-- Verdicts of the record classifier: a verdict of the corrected start-up method
`Ringdown.Verdict` (natural, forced, parametric — here the *principal* parametric verdict: a real
negative multiplier, lines locked at `(k + ½)Ω` — and undecided), or `combination` (a complex
multiplier pair: two lines with `ν₁ + ν₂ ∈ Ωℤ`). -/
inductive Verdict
  | ofStrobe (v : Ringdown.Verdict)
  | combination
  deriving DecidableEq

/-- A record: `N` samples per (estimated) pump period, the window length `M`, the samples `y n`
(the procedure reads `y n` for `0 ≤ n < M` and three stroboscopic samples `N` apart), and the
readings taken from it by the usual estimators. -/
structure Record where
  /-- samples per pump period, `h = T/N` -/
  N : ℕ
  /-- window length (samples) of the spectral tests -/
  M : ℕ
  /-- the samples -/
  y : ℤ → ℝ
  /-- TR-110 start-up slope read from the record -/
  slope : ℝ
  /-- pump-frequency estimate `Ω̂` -/
  Ωh : ℝ
  /-- frequency `ν̂₁` of the strongest line -/
  ν₁ : ℝ
  /-- frequency `ν̂₂` of the second line (`0` when there is none) -/
  ν₂ : ℝ

/-- Settings of the procedure. -/
structure Settings where
  /-- window of the spectral tests -/
  w : ℕ → ℂ
  /-- tested half-integer bins: bin `j` probes `(j + ½)Ω`, i.e. `(2j + 1)π/N` rad/sample -/
  J : Finset ℕ
  /-- half-line threshold -/
  Λ : ℝ
  /-- TR-110 slope margin -/
  ε : ℝ
  /-- tolerance of the stroboscopic ratio -/
  τ : ℝ
  /-- locking tolerance -/
  τℓ : ℝ
  /-- pair tolerance -/
  τc : ℝ
  /-- period index of the first stroboscopic sample -/
  k : ℕ

/-! ## The stages -/

/-- **Stage D1/D2: half-integer bin statistic.** `|Σ_{n<M} w_n y_n e^{−i(2j+1)πn/N}|`: the
windowed DFT of the record at `(j + ½)Ω`. -/
def halfStat (c : Settings) (R : Record) (j : ℕ) : ℝ :=
  ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ)) 0‖

/-- **Stage D1/D2: half-line test.** Some tested half-integer bin exceeds the threshold `Λ`. -/
def halfLine (c : Settings) (R : Record) : Bool :=
  decide (∃ j ∈ c.J, c.Λ < halfStat c R j)

/-- **Stage D7: stroboscopic test.** The corrected start-up method `Ringdown.classifyStrobe` on
the samples `kN`, `(k + 1)N`, `(k + 2)N` (one pump period apart) and the TR-110 slope. -/
def strobe (c : Settings) (R : Record) : Ringdown.Verdict :=
  classifyStrobe c.ε c.τ R.slope (R.y (c.k * R.N)) (R.y ((c.k + 1) * R.N))
    (R.y ((c.k + 2) * R.N))

open scoped Classical in
/-- **Stage D3: locking test.** The line `ν̂₁` lies within `τℓ` of `(j + ½)Ω̂` for a tested `j`
(`HalfFrequencyTolerance.Passes`). -/
def lock (c : Settings) (R : Record) : Bool :=
  decide (∃ j ∈ c.J, Passes j R.Ωh R.ν₁ c.τℓ)

/-- **Stage D10: pair test.** Two lines in the base band `(τc, Ω̂ − τc)`, the first one farther
than `τc` from `Ω̂/2`, with `|ν̂₁ + ν̂₂ − Ω̂| ≤ τc`. -/
def pairTest (c : Settings) (R : Record) : Bool :=
  decide (|R.ν₁ + R.ν₂ - R.Ωh| ≤ c.τc ∧ c.τc < R.ν₁ ∧ R.ν₁ < R.Ωh - c.τc ∧ c.τc < R.ν₂ ∧
    R.ν₂ < R.Ωh - c.τc ∧ c.τc < |R.ν₁ - R.Ωh / 2|)

/-- **The record classifier.** A stroboscopic "parametric" verdict is confirmed as principal
parametric when a half-integer line is present and locked, and is `undecided` otherwise; else a
passing pair test gives `combination`; else the TR-110 verdict of the stroboscopic stage. -/
def classifyRecord (c : Settings) (R : Record) : Verdict :=
  if strobe c R = .parametric then
    if halfLine c R = true ∧ lock c R = true then .ofStrobe .parametric
    else .ofStrobe .undecided
  else if pairTest c R = true then .combination
  else .ofStrobe (strobe c R)

/-! ## Stage lemmas -/

/-- **Deviation bound of a windowed DFT.** `|y_k| ≤ η` on the window gives
`|Σ_{k<M} w_k y_k e^{−iθk}| ≤ (Σ_{k<M} |w_k|) η`. -/
@[tmio T, powerlib_foundation] theorem norm_wdft_le_of_bound (w : ℕ → ℂ) (M : ℕ) (θ : ℝ)
    {y : ℤ → ℂ} {η : ℝ} (hy : ∀ k : ℕ, k < M → ‖y k‖ ≤ η) :
    ‖wdft w M θ y 0‖ ≤ (∑ k ∈ Finset.range M, ‖w k‖) * η := by
  unfold wdft
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have he : ‖cexp (-(θ * (((0 : ℤ) + k : ℤ) : ℂ) * I))‖ = 1 := by
    rw [show -(θ * (((0 : ℤ) + k : ℤ) : ℂ) * I) = ((-(θ * k) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, he, mul_one, zero_add]
  exact mul_le_mul_of_nonneg_left (hy k (Finset.mem_range.mp hk)) (norm_nonneg _)

@[tmio T, powerlib_foundation] theorem halfLine_eq_true_iff (c : Settings) (R : Record) :
    halfLine c R = true ↔ ∃ j ∈ c.J, c.Λ < halfStat c R j := by
  simp only [halfLine, decide_eq_true_eq]

/-- **Half-line test, soundness on any window (D1).** With the threshold
`Λ ≥ N V(w) rms_N(y)` a passing half-line test certifies that the record is not `N`-periodic on
the window: `y_{n+N} ≠ y_n` for some `n + N < M`. -/
@[tmio T, powerlib_foundation] theorem halfLine_sound {c : Settings} {R : Record} (hN : R.N ≠ 0)
    (hΛ : R.N * winVar c.w R.M * recordRms R.N (fun n => (R.y n : ℂ)) ≤ c.Λ)
    (h : halfLine c R = true) : ∃ n : ℕ, n + R.N < R.M ∧ R.y ((n : ℤ) + R.N) ≠ R.y n := by
  obtain ⟨j, -, hj⟩ := (halfLine_eq_true_iff c R).1 h
  obtain ⟨n, hn, hne⟩ := exists_ne_of_lt_norm_wdft hN (fun n => (R.y n : ℂ)) c.w R.M j
    (hΛ.trans_lt (by simpa [halfStat] using hj))
  exact ⟨n, hn, fun h' => hne (by rw [h'])⟩

/-- **Aligned rectangular window: the periodic part is invisible (D2 fold identity).** With
`w = 1/M`, `M = 2LN` and an `N`-periodic record, every half-integer statistic vanishes. -/
@[tmio T, powerlib_foundation] theorem halfStat_periodic {c : Settings} {R : Record} {L : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hp : ∀ n : ℤ, R.y (n + R.N) = R.y n) (j : ℕ) : halfStat c R j = 0 := by
  rcases Nat.eq_zero_or_pos R.N with hN | hN
  · simp [halfStat, hM, hN, wdft]
  have h := dft_periodic_halfBin (N := R.N) (L := L) (k := j) (p := fun n => (R.y n : ℂ))
    (fun n => by simp only [hp])
  have hθ : 2 * Real.pi * ((L * (2 * j + 1) : ℕ) : ℝ) / ((2 * L * R.N : ℕ) : ℝ) =
      (2 * j + 1) * Real.pi / R.N := by
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  rw [hθ, ← hM, dft, ← hw] at h
  simp [halfStat, h]

/-- **Half-line test, near a periodic record (D1 leakage).** If the record is within `η` of an
`N`-periodic sequence `p` on the window, the test fails as soon as
`Λ ≥ V(w) Σ_{n<N} |p_n| + (Σ_{n<M} |w_n|) η`, for every window, aligned or not. -/
@[tmio T, powerlib_foundation] theorem halfLine_false_of_near_periodic {c : Settings}
    {R : Record} (hN : R.N ≠ 0) {p : ℤ → ℂ} (hp : ∀ n : ℕ, p ((n : ℤ) + R.N) = p n) {η : ℝ}
    (hdev : ∀ n : ℕ, n < R.M → ‖(R.y n : ℂ) - p n‖ ≤ η)
    (hΛ : winVar c.w R.M * ∑ n ∈ Finset.range R.N, ‖p n‖ +
      (∑ n ∈ Finset.range R.M, ‖c.w n‖) * η ≤ c.Λ) : halfLine c R = false := by
  rw [← Bool.not_eq_true, halfLine_eq_true_iff]
  rintro ⟨j, -, hj⟩
  have hsplit : wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ)) 0 =
      wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) p 0 +
        wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ) - p n) 0 := by
    rw [← wdft_add]
    congr 1
    funext n
    ring
  have h1 := norm_wdft_periodic_half_le hN hp c.w R.M j
  have h2 := norm_wdft_le_of_bound c.w R.M ((2 * j + 1) * Real.pi / R.N)
    (y := fun n => (R.y n : ℂ) - p n) hdev
  push_cast at h1
  have h3 := norm_add_le (wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) p 0)
    (wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ) - p n) 0)
  rw [halfStat, hsplit] at hj
  linarith

section Noise

variable {S : Type*} {mS : MeasurableSpace S} {P : Measure S}

/-- On the aligned rectangular window the half-line test is the multi-bin periodogram test of
`HalfLineTest`: `Λ < |Y_j|` iff `γv < I_{L(2j+1)}` for `Λ = √(γv/M)`. -/
@[tmio T, powerlib_foundation] private theorem halfStat_lt_iff {c : Settings} {R : Record} {L : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ)) {j : ℕ}
    (hjN : 2 * j + 1 < R.N) {γ : ℝ} {v : ℝ≥0} (hγ : 0 ≤ γ) (hΛ : c.Λ = √(γ * v / R.M)) :
    c.Λ < halfStat c R j ↔ γ * v < periodogram R.M (L * (2 * j + 1)) R.y := by
  have hN : 0 < R.N := by omega
  have hM0 : (0 : ℝ) < R.M := by rw [hM]; positivity
  have hθ : 2 * Real.pi * ((L * (2 * j + 1) : ℕ) : ℝ) / (R.M : ℝ) =
      (2 * j + 1) * Real.pi / R.N := by
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [hM]
    push_cast
    field_simp
  rw [halfStat, hw, ← dft, periodogram, hθ, Complex.normSq_eq_norm_sq, hΛ,
    Real.sqrt_lt (by positivity) (norm_nonneg _), div_lt_iff₀ hM0]
  constructor <;> intro h <;> linarith

/-- **False alarm of the half-line test (D2).** Record `y = p + e` with an `N`-periodic `p` (any
forced or periodic content) and white Gaussian noise `e` of variance `v`, aligned rectangular
window `M = 2LN`, tested bins `J` with `2j + 1 < N`, threshold `Λ = √(γv/M)`:
`P(test passes) = 1 − (1 − e^{−γ})^{|J|} ≤ |J| e^{−γ}`. -/
@[tmio T, powerlib_foundation] theorem halfLine_falseAlarm (c : Settings) (R : Record) {L : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJ : c.J.Nonempty) (hJN : ∀ j ∈ c.J, 2 * j + 1 < R.N) {p : ℤ → ℝ}
    (hp : ∀ n, p (n + R.N) = p n) {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P) {γ : ℝ} (hγ : 0 ≤ γ)
    (hΛ : c.Λ = √(γ * v / R.M)) :
    P.real {ω | halfLine c { R with y := fun n => p n + e n ω } = true} =
        1 - (1 - Real.exp (-γ)) ^ c.J.card ∧
      P.real {ω | halfLine c { R with y := fun n => p n + e n ω } = true} ≤
        c.J.card * Real.exp (-γ) := by
  have := hJ.to_subtype
  have hset : {ω | halfLine c { R with y := fun n => p n + e n ω } = true} =
      {ω | ∃ j : c.J, γ * v < periodogram R.M (L * (2 * (j : ℕ) + 1))
        (fun n => p n + e n ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, halfLine_eq_true_iff]
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨⟨j, hj⟩, (halfStat_lt_iff (R := { R with y := fun n => p n + e n ω }) hM hL hw
        (hJN j hj) hγ hΛ).1 h⟩
    · rintro ⟨⟨j, hj⟩, h⟩
      exact ⟨j, hj, (halfStat_lt_iff (R := { R with y := fun n => p n + e n ω }) hM hL hw
        (hJN j hj) hγ hΛ).2 h⟩
  obtain ⟨-, h2, h3⟩ := halfLine_multi_falseAlarm (k := fun j : c.J => (j : ℕ)) hM hL
    Subtype.val_injective (fun j => hJN j j.2) hp hv hind hlaw hγ
  rw [hset, ← Fintype.card_coe c.J]
  exact ⟨h2, h3⟩

/-- **Detection by the half-line test (D2).** A half-integer line `Re(a e^{iθn})`,
`θ = (2j + 1)π/N`, at a tested bin `j`, on top of any `N`-periodic part and white Gaussian noise:
`P(test passes) ≥ 1 − exp(−(M/v)(|a|/2 − Λ)²)` once `Λ = √(γv/M) ≤ |a|/2`. -/
@[tmio T, powerlib_foundation] theorem halfLine_detect (c : Settings) (R : Record) {L j : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ)) (hj : j ∈ c.J)
    (hjN : 2 * j + 1 < R.N) {p : ℤ → ℝ} (hp : ∀ n, p (n + R.N) = p n) (a : ℂ)
    {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P) {γ : ℝ} (hγ : 0 ≤ γ)
    (hΛ : c.Λ = √(γ * v / R.M)) (ha : c.Λ ≤ ‖a‖ / 2) :
    1 - Real.exp (-((R.M : ℝ) / v * (‖a‖ / 2 - c.Λ) ^ 2)) ≤
      P.real {ω | halfLine c { R with y := fun n => p n +
        (a * cexp (((2 * j + 1) * Real.pi / R.N : ℝ) * (n : ℂ) * I)).re + e n ω } = true} := by
  have hM0 : 0 < R.M := by rw [hM]; have : 0 < R.N := by omega
                           positivity
  have : IsProbabilityMeasure P := (hlaw ⟨0, hM0⟩).isProbabilityMeasure
  obtain ⟨-, hD⟩ := halfLine_line (P := P) (k := j) hM hL hjN hp a hv hind hlaw γ
  rw [← hΛ] at hD
  refine (hD ha).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, halfLine_eq_true_iff] at hω ⊢
  exact ⟨j, hj, (halfStat_lt_iff (R := { R with y := fun n => p n +
    (a * cexp (((2 * j + 1) * Real.pi / R.N : ℝ) * (n : ℂ) * I)).re + e n ω }) hM hL hw hjN hγ
    hΛ).2 hω⟩

end Noise

/-- **Stroboscopic stage, periodic samples.** Equal samples one period apart are never classified
"parametric". -/
@[tmio T, powerlib_foundation] theorem strobe_ne_parametric {c : Settings} {R : Record}
    (h : R.y ((c.k + 1) * R.N) = R.y (c.k * R.N)) : strobe c R ≠ .parametric := by
  rw [strobe, Ne, classifyStrobe_eq_parametric_iff, h]
  rintro ⟨h1, -⟩
  nlinarith [mul_self_nonneg (R.y (c.k * R.N))]

/-- Below the "parametric" verdict the stroboscopic stage is the TR-110 slope test. -/
@[tmio T, powerlib_foundation] theorem strobe_eq_ofStartUp {c : Settings} {R : Record}
    (h : strobe c R ≠ .parametric) :
    strobe c R = Ringdown.Verdict.ofStartUp (classify c.ε R.slope) := by
  unfold strobe at h ⊢
  exact classifyStrobe_of_not fun hc => h ((classifyStrobe_eq_parametric_iff _ _ _ _ _ _).2 hc)

@[tmio T, powerlib_foundation] theorem lock_eq_true_iff (c : Settings) (R : Record) :
    lock c R = true ↔ ∃ j ∈ c.J, Passes j R.Ωh R.ν₁ c.τℓ := by
  simp only [lock, decide_eq_true_eq]

/-- **Locking stage, soundness (D3).** Readings within `δ_Ω`, `δ_ν` of the pump frequency `Ω` and
of a true line `ν`, and tolerances `τℓ ≤ tol_j`, `4 tol_j < Ω` at every tested bin: a passing
test puts `ν` off the integer lattice `Ωℤ`. -/
@[tmio T, powerlib_foundation] theorem lock_sound {c : Settings} {R : Record} {Ω ν δν δΩ : ℝ}
    (hΩ0 : 0 < Ω) (hΩ : |R.Ωh - Ω| ≤ δΩ) (hν : |R.ν₁ - ν| ≤ δν)
    (htol : ∀ j ∈ c.J, c.τℓ ≤ tol j δν δΩ ∧ 4 * tol j δν δΩ < Ω) (h : lock c R = true)
    (n : ℤ) : ν ≠ n * Ω := by
  obtain ⟨j, hj, hp⟩ := (lock_eq_true_iff c R).1 h
  exact passes_off_lattice hΩ0 hΩ hν (show Passes j R.Ωh R.ν₁ (tol j δν δΩ) from
    hp.trans (htol j hj).1) (htol j hj).2 n

/-- **Locking stage, completeness (D3).** A line read within `δ_ν` of `(j + ½)Ω` at a tested `j`,
with `|Ω̂ − Ω| ≤ δ_Ω` and `tol_j ≤ τℓ`, passes. -/
@[tmio T, powerlib_foundation] theorem lock_complete {c : Settings} {R : Record} {Ω δν δΩ : ℝ}
    {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ) (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν)
    (hτ : tol j δν δΩ ≤ c.τℓ) : lock c R = true :=
  (lock_eq_true_iff c R).2 ⟨j, hj, (test_sound hΩ hν).trans hτ⟩

@[tmio T, powerlib_foundation] theorem pairTest_eq_true_iff (c : Settings) (R : Record) :
    pairTest c R = true ↔ |R.ν₁ + R.ν₂ - R.Ωh| ≤ c.τc ∧ c.τc < R.ν₁ ∧ R.ν₁ < R.Ωh - c.τc ∧
      c.τc < R.ν₂ ∧ R.ν₂ < R.Ωh - c.τc ∧ c.τc < |R.ν₁ - R.Ωh / 2| := by
  simp only [pairTest, decide_eq_true_eq]

/-- **Pair stage, soundness (D10).** With readings within `δ_Ω`, `δ_ν` of `Ω`, `ν₁`, `ν₂` and
`δ_ν + δ_Ω ≤ τc`, a passing pair test puts both true lines in the open base band `(0, Ω)` and the
first one off `Ω/2`. -/
@[tmio T, powerlib_foundation] theorem pairTest_sound {c : Settings} {R : Record}
    {Ω ν₁ ν₂ δν δΩ : ℝ} (hΩ : |R.Ωh - Ω| ≤ δΩ) (hν₁ : |R.ν₁ - ν₁| ≤ δν)
    (hν₂ : |R.ν₂ - ν₂| ≤ δν) (hδ : δν + δΩ ≤ c.τc) (h : pairTest c R = true) :
    0 < ν₁ ∧ ν₁ < Ω ∧ 0 < ν₂ ∧ ν₂ < Ω ∧ ν₁ ≠ Ω / 2 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := (pairTest_eq_true_iff c R).1 h
  rw [abs_le] at hΩ hν₁ hν₂
  refine ⟨by linarith, by linarith, by linarith, by linarith, fun he => ?_⟩
  rw [lt_abs] at h5
  rcases h5 with h5 | h5 <;> linarith

/-- **Pair stage, completeness (D10).** True lines with `ν₁ + ν₂ = Ω`, read within `δ_ν`
(`|Ω̂ − Ω| ≤ δ_Ω`), pass the test with `2δ_ν + δ_Ω ≤ τc` once they lie `τc + δ_ν + δ_Ω` inside
the base band and `ν₁` lies `τc + δ_ν + δ_Ω` away from `Ω/2`. -/
@[tmio T, powerlib_foundation] theorem pairTest_complete {c : Settings} {R : Record}
    {Ω ν₁ ν₂ δν δΩ : ℝ} (hΩ : |R.Ωh - Ω| ≤ δΩ) (hν₁ : |R.ν₁ - ν₁| ≤ δν)
    (hν₂ : |R.ν₂ - ν₂| ≤ δν) (hsum : ν₁ + ν₂ = Ω) (hδ : 2 * δν + δΩ ≤ c.τc)
    (hb₁ : c.τc + δν < ν₁ ∧ ν₁ < Ω - c.τc - δν - δΩ)
    (hb₂ : c.τc + δν < ν₂ ∧ ν₂ < Ω - c.τc - δν - δΩ)
    (hmid : c.τc + δν + δΩ < |ν₁ - Ω / 2|) : pairTest c R = true := by
  rw [pairTest_eq_true_iff]
  rw [abs_le] at hΩ hν₁ hν₂
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith,
    by linarith, ?_⟩
  rw [lt_abs] at hmid ⊢
  rcases hmid with h | h
  · left; linarith
  · right; linarith

/-! ## The decision table -/

/-- **Decision table of the classifier.** Principal parametric iff the stroboscopic stage says
"parametric" and the half-line and locking tests pass; combination iff the stroboscopic stage
does not say "parametric" and the pair test passes; natural (resp. forced) iff the stroboscopic
stage says so (it is then the TR-110 verdict) and the pair test fails. -/
@[tmio T, powerlib_foundation] theorem classifyRecord_table (c : Settings) (R : Record) :
    (classifyRecord c R = .ofStrobe .parametric ↔
      strobe c R = .parametric ∧ halfLine c R = true ∧ lock c R = true) ∧
    (classifyRecord c R = .combination ↔ strobe c R ≠ .parametric ∧ pairTest c R = true) ∧
    (classifyRecord c R = .ofStrobe .natural ↔ strobe c R = .natural ∧ pairTest c R = false) ∧
    (classifyRecord c R = .ofStrobe .forced ↔ strobe c R = .forced ∧ pairTest c R = false) := by
  unfold classifyRecord
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs with h1 h2 h3 <;> simp_all

/-! ## Soundness -/

/-- Sample `aN` of a record taken with `N` samples per period from `s` is at time `s + aT`. -/
@[tmio T, powerlib_foundation] private theorem sample_time {N : ℕ} (hN : N ≠ 0) (s T : ℝ)
    (a : ℤ) : s + ((a * N : ℤ) : ℝ) * (T / N) = s + a * T := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  push_cast
  field_simp

/-- The three stroboscopic samples of a record of `f` are `f(s + kT)`, `f(s + kT + T)`,
`f(s + kT + 2T)`. -/
@[tmio T, powerlib_foundation] private theorem strobe_samples {R : Record} {f : ℝ → ℝ}
    {s T : ℝ} (hN : R.N ≠ 0) (hR : ∀ m : ℤ, R.y m = f (s + m * (T / R.N))) (k : ℕ) :
    R.y (k * R.N) = f (s + k * T) ∧ R.y ((k + 1) * R.N) = f (s + k * T + T) ∧
      R.y ((k + 2) * R.N) = f (s + k * T + 2 * T) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hR, sample_time hN] <;> push_cast <;> ring_nf

/-- A continuous `T`-periodic input has no content off the lattice `Ωℤ`, `Ω = 2π/T`
(`FrequencyLocking.periodic_line`, componentwise). -/
@[tmio T, powerlib_foundation] private theorem tendsto_meanVec_of_periodic {κ : Type*} {T : ℝ}
    (hT : 0 < T) {u : ℝ → κ → ℝ} (hu : Continuous u) (huT : Periodic u T) {ν : ℝ}
    (hν : ∀ m : ℤ, ν ≠ m * (2 * Real.pi / T)) : Tendsto (meanVec T u ν) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  by_contra hc
  obtain ⟨m, hm⟩ := FrequencyLocking.periodic_line hT ((continuous_apply i).comp hu)
    (fun t => by simp only [Function.comp_apply, huT t]) hc
  exact hν m hm

/-- **Principal verdict, soundness in the LTI class (rule P½ of `FrequencyExclusion`).** A
sustained (`2T`-periodic) response of an LTI model `ẋ = A x + B u`, driven by a continuous
`T`-periodic input, with no eigenvalue of `A` on `i(ℤ + ½)Ω`, is `T`-periodic; its record (any
linear output, any sampling start) is never classified principal parametric. -/
@[tmio T, powerlib_foundation] theorem principal_sound_lti {T : ℝ} (hT : 0 < T) {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Fin n → ℝ}
    {u : ℝ → Fin p → ℝ} (hu : Continuous u) (huT : Periodic u T)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) (hper : Periodic x (2 * T))
    (hdet : ∀ k : ℤ, (Linear.characteristicMatrix A
      ((((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I)).det ≠ 0)
    (C : Fin n → ℝ) {s : ℝ} (c : Settings) {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = C ⬝ᵥ x (s + m * (T / R.N))) :
    (∀ t, x (t + T) = x t) ∧ classifyRecord c R ≠ .ofStrobe .parametric := by
  have hTper : ∀ t, x (t + T) = x t := by
    intro t
    have h := LTI.FrequencyExclusion.halfPeriod_of_window hT (x := fun r => x (r + t))
      (u := fun r => u (r + t)) (hu.comp (continuous_id.add continuous_const))
      (fun r => by simp only; rw [add_right_comm, huT]) (fun r => (hx (r + t)).comp_add_const r t)
      (show x (2 * T + t) = x (0 + t) by rw [zero_add, add_comm, hper t]) hdet 0
      ⟨le_rfl, hT.le⟩
    simpa [add_comm] using h
  refine ⟨hTper, fun h => ?_⟩
  obtain ⟨h0, h1, -⟩ := strobe_samples (f := fun t => C ⬝ᵥ x t) hN hR c.k
  exact strobe_ne_parametric (by simp only [h0, h1, hTper]) ((classifyRecord_table c R).1.1 h).1

/-- **Principal verdict, soundness on any window (D1).** With `Λ ≥ N V(w) rms_N(y)`, a principal
verdict certifies a record that is not `N`-periodic on the window. -/
@[tmio T, powerlib_foundation] theorem principal_sound_window {c : Settings} {R : Record}
    (hN : R.N ≠ 0) (hΛ : R.N * winVar c.w R.M * recordRms R.N (fun n => (R.y n : ℂ)) ≤ c.Λ)
    (h : classifyRecord c R = .ofStrobe .parametric) :
    ∃ n : ℕ, n + R.N < R.M ∧ R.y ((n : ℤ) + R.N) ≠ R.y n :=
  halfLine_sound hN hΛ ((classifyRecord_table c R).1.1 h).2.1

/-- **Principal verdict, soundness with an estimated pump (D3).** If the readings are within
`δ_Ω` of `Ω = 2π/T` and `δ_ν` of a line `ν`, with `τℓ ≤ tol_j` and `4 tol_j < Ω` at every tested
bin, a principal verdict puts `ν` off `Ωℤ`; hence no continuous `T`-periodic signal (a forced
steady state, the mechanical-power record) has content at `ν`. -/
@[tmio T, powerlib_foundation] theorem principal_sound_lock {T : ℝ} (hT : 0 < T) {c : Settings}
    {R : Record} (h : classifyRecord c R = .ofStrobe .parametric) {ν δν δΩ : ℝ}
    (hΩ : |R.Ωh - 2 * Real.pi / T| ≤ δΩ) (hν : |R.ν₁ - ν| ≤ δν)
    (htol : ∀ j ∈ c.J, c.τℓ ≤ tol j δν δΩ ∧ 4 * tol j δν δΩ < 2 * Real.pi / T) :
    (∀ m : ℤ, ν ≠ m * (2 * Real.pi / T)) ∧
      ∀ g : ℝ → ℝ, Continuous g → Periodic g T →
        Tendsto (windowMean T (fun t => (g t : ℂ)) ν) atTop (𝓝 0) := by
  have hoff := lock_sound (div_pos (by positivity) hT) hΩ hν htol
    ((classifyRecord_table c R).1.1 h).2.2
  refine ⟨hoff, fun g hg hgT => ?_⟩
  by_contra hc
  obtain ⟨m, hm⟩ := FrequencyLocking.periodic_line hT hg hgT hc
  exact hoff m hm

/-- **Principal verdict against LTI explanations (D3 + rule N).** Under the hypotheses of
`principal_sound_lock`, if `ν` is a true line of the output `y` of a bounded LTI model
`ẋ = A x + B u`, `y = C x + D u` driven by a continuous `T`-periodic input, then `A` has the
undamped mode `iν`: a principal verdict is explained by no LTI model without an eigenvalue at
`iν` (e.g. a Hurwitz one). -/
@[tmio T, powerlib_foundation] theorem principal_lock_lti {T : ℝ} (hT : 0 < T) {c : Settings}
    {R : Record} (h : classifyRecord c R = .ofStrobe .parametric) {ν δν δΩ : ℝ}
    (hΩ : |R.Ωh - 2 * Real.pi / T| ≤ δΩ) (hν : |R.ν₁ - ν| ≤ δν)
    (htol : ∀ j ∈ c.J, c.τℓ ≤ tol j δν δΩ ∧ 4 * tol j δν δΩ < 2 * Real.pi / T)
    {ι κ o : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype o] {A : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {C : Matrix o ι ℝ} {D : Matrix o κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    {y : ℝ → o → ℝ} (hu : Continuous u) (huT : Periodic u T)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) {K : ℝ}
    (hK : ∀ t, 0 ≤ t → ‖x t‖ ≤ K) (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t)
    (hY : ¬ Tendsto (meanVec T y ν) atTop (𝓝 0)) :
    (Linear.characteristicMatrix A (ν * I)).det = 0 :=
  LTI.FrequencyExclusion.det_eq_zero_of_line hT hu.continuousOn hx hK hy
    (tendsto_meanVec_of_periodic hT hu huT (principal_sound_lock hT h hΩ hν htol).1) hY

section Noise

variable {S : Type*} {mS : MeasurableSpace S} {P : Measure S}

/-- **Principal verdict, soundness under noise (D2).** On a record `p + e` with `N`-periodic `p`
(the forced steady state of any system, in particular of an LTI model without eigenvalues on
`i(ℤ + ½)Ω`) and white Gaussian noise, with the settings of `halfLine_falseAlarm`, the probability
of a principal verdict is at most `1 − (1 − e^{−γ})^{|J|} ≤ |J| e^{−γ}`. -/
@[tmio T, powerlib_foundation] theorem principal_falseAlarm (c : Settings) (R : Record) {L : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJ : c.J.Nonempty) (hJN : ∀ j ∈ c.J, 2 * j + 1 < R.N) {p : ℤ → ℝ}
    (hp : ∀ n, p (n + R.N) = p n) {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P) {γ : ℝ} (hγ : 0 ≤ γ)
    (hΛ : c.Λ = √(γ * v / R.M)) :
    P.real {ω | classifyRecord c { R with y := fun n => p n + e n ω } = .ofStrobe .parametric} ≤
        1 - (1 - Real.exp (-γ)) ^ c.J.card ∧
      P.real {ω | classifyRecord c { R with y := fun n => p n + e n ω } =
        .ofStrobe .parametric} ≤ c.J.card * Real.exp (-γ) := by
  obtain ⟨j₀, hj₀⟩ := hJ
  have hM0 : 0 < R.M := by
    rw [hM]
    have := hJN j₀ hj₀
    have : 0 < R.N := by omega
    positivity
  have : IsProbabilityMeasure P := (hlaw ⟨0, hM0⟩).isProbabilityMeasure
  obtain ⟨h1, h2⟩ := halfLine_falseAlarm c R hM hL hw ⟨j₀, hj₀⟩ hJN hp hv hind hlaw hγ hΛ
  have hsub : {ω | classifyRecord c { R with y := fun n => p n + e n ω } =
      .ofStrobe .parametric} ⊆ {ω | halfLine c { R with y := fun n => p n + e n ω } = true} :=
    fun ω hω => ((classifyRecord_table c _).1.1 hω).2.1
  exact ⟨(measureReal_mono hsub).trans h1.le, (measureReal_mono hsub).trans h2⟩

end Noise

section Orbit

variable {X : Type*} [Fintype X] [DecidableEq X] {G : ℝ → (X → ℝ) → X → ℝ} {xs : ℝ → X → ℝ}
  {Jm : ℝ → Matrix X X ℝ} {T : ℝ}

/-- **Principal verdict, soundness near a stable forced orbit (D8, class L0).** Let `xs` be a
`T`-periodic solution of `ẋ = G(t, x)` whose linearization `J` (continuous, `T`-periodic, with a
quadratic remainder on a tube) has all multipliers inside the unit circle, observed through a
Lipschitz `obs` bounded by `B` on the orbit. For a threshold above the leakage of the orbit,
`Λ > V(w) N B`, there is `δ > 0` such that from every start within `δ` of the orbit all late
records (window start `r → ∞`) are never classified principal parametric. -/
@[tmio T, powerlib_foundation] theorem principal_sound_orbit (hT : 0 < T) (hJc : Continuous Jm)
    (hJp : Periodic Jm T)
    (hsr : spectralRadius ℂ ((monodromy Jm T 0).map (algebraMap ℝ ℂ)) < 1)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hGc : ContinuousOn (fun p : ℝ × (X → ℝ) => G p.1 p.2) {p | ‖p.2 - xs p.1‖ ≤ ρ})
    (hR : ∀ t e, ‖e‖ ≤ ρ → ‖G t (xs t + e) - G t (xs t) - Jm t *ᵥ e‖ ≤ L * ‖e‖ ^ 2)
    {obs : (X → ℝ) → ℝ} {Lo B : ℝ} (hLo : 0 ≤ Lo) (hobs : ∀ a b, |obs a - obs b| ≤ Lo * ‖a - b‖)
    (hB : ∀ t, |obs (xs t)| ≤ B) (c : Settings) {N M : ℕ} (hN : N ≠ 0)
    (hΛ : winVar c.w M * (N * B) < c.Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ), IsIntegralCurveOn x G (Set.Ici s) →
      ‖x s - xs s‖ ≤ δ → ∀ᶠ r in atTop, ∀ R : Record, R.N = N → R.M = M →
        (∀ n : ℕ, n < M → R.y n = obs (x (r + n * (T / N)))) →
          classifyRecord c R ≠ .ofStrobe .parametric := by
  obtain ⟨δ, K, β, hδ, hβ, hst⟩ :=
    powerlib.Periodic.exp_stable_of_floquet hT hJc hJp hsr hxs hρ hL hGc hR
  refine ⟨δ, hδ, fun s x hx hx0 => ?_⟩
  set d := ‖x s - xs s‖
  set W := ∑ n ∈ Finset.range M, ‖c.w n‖
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hTN : 0 ≤ T / N := div_nonneg hT.le (Nat.cast_nonneg N)
  have he : Tendsto (fun r : ℝ => Real.exp (-(β * (r - s)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact Tendsto.const_mul_atTop hβ (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  have hlim : Tendsto (fun r : ℝ => W * Lo * max K 0 * d * Real.exp (-(β * (r - s)))) atTop
      (𝓝 0) := by simpa using he.const_mul (W * Lo * max K 0 * d)
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 hΛ)), eventually_ge_atTop s]
    with r hr hrs
  rintro ⟨N', M', y, slope, Ωh, ν₁, ν₂⟩ hRN hRM hRy hprin
  simp only at hRN hRM hRy
  subst hRN hRM
  have hfalse := halfLine_false_of_near_periodic (c := c)
    (R := ⟨N', M', y, slope, Ωh, ν₁, ν₂⟩) hN
    (p := fun m : ℤ => ((obs (xs (r + m * (T / N'))) : ℝ) : ℂ))
    (η := Lo * (max K 0 * Real.exp (-(β * (r - s))) * d)) (fun n => ?_) (fun n hn => ?_) ?_
  · rw [((classifyRecord_table c _).1.1 hprin).2.1] at hfalse
    simp at hfalse
  · simp only
    rw [show r + (((n : ℤ) + N' : ℤ) : ℝ) * (T / N') = r + ((n : ℤ) : ℝ) * (T / N') + T by
      push_cast; field_simp; ring, hxsp]
  · simp only
    rw [hRy n hn, Int.cast_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hts : s ≤ r + n * (T / N') := le_add_of_le_of_nonneg hrs (by positivity)
    refine (hobs _ _).trans (mul_le_mul_of_nonneg_left ((hst s x hx hx0 _ hts).trans ?_) hLo)
    have hexp : Real.exp (-(β * (r + n * (T / N') - s))) ≤ Real.exp (-(β * (r - s))) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg n) hTN)])
    have hd : 0 ≤ d := norm_nonneg _
    calc K * Real.exp (-(β * (r + n * (T / N') - s))) * d
        ≤ max K 0 * Real.exp (-(β * (r + n * (T / N') - s))) * d := by
          gcongr; exact le_max_left _ _
      _ ≤ max K 0 * Real.exp (-(β * (r - s))) * d := by gcongr
  · have hsum : ∑ n ∈ Finset.range N', ‖((obs (xs (r + ((n : ℤ) : ℝ) * (T / N'))) : ℝ) : ℂ)‖ ≤
        N' * B := by
      refine (Finset.sum_le_sum (g := fun _ => B) fun n _ => ?_).trans (by simp)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hB _
    have hV := Signal.Leakage.winVar_nonneg c.w M'
    have : winVar c.w M' * ∑ n ∈ Finset.range N',
        ‖((obs (xs (r + ((n : ℤ) : ℝ) * (T / N'))) : ℝ) : ℂ)‖ ≤ winVar c.w M' * (N' * B) :=
      mul_le_mul_of_nonneg_left hsum hV
    nlinarith

/-- **Sustained principal verdicts near a forced orbit force `ρ(M) ≥ 1` (D8, contrapositive of
`principal_sound_orbit`).** If for every `δ > 0` some solution starting within `δ` of the forced
orbit has records classified principal parametric on arbitrarily late windows (threshold
`Λ > V(w) N B`), the orbit is not exponentially stable: its monodromy has spectral radius `≥ 1`. -/
@[tmio T, powerlib_foundation] theorem one_le_spectralRadius_of_principal (hT : 0 < T)
    (hJc : Continuous Jm) (hJp : Periodic Jm T)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hGc : ContinuousOn (fun p : ℝ × (X → ℝ) => G p.1 p.2) {p | ‖p.2 - xs p.1‖ ≤ ρ})
    (hR : ∀ t e, ‖e‖ ≤ ρ → ‖G t (xs t + e) - G t (xs t) - Jm t *ᵥ e‖ ≤ L * ‖e‖ ^ 2)
    {obs : (X → ℝ) → ℝ} {Lo B : ℝ} (hLo : 0 ≤ Lo) (hobs : ∀ a b, |obs a - obs b| ≤ Lo * ‖a - b‖)
    (hB : ∀ t, |obs (xs t)| ≤ B) (c : Settings) {N M : ℕ} (hN : N ≠ 0)
    (hΛ : winVar c.w M * (N * B) < c.Λ)
    (hall : ∀ δ : ℝ, 0 < δ → ∃ (s : ℝ) (x : ℝ → X → ℝ), IsIntegralCurveOn x G (Set.Ici s) ∧
      ‖x s - xs s‖ ≤ δ ∧ ∃ᶠ r in atTop, ∃ R : Record, R.N = N ∧ R.M = M ∧
        (∀ n : ℕ, n < M → R.y n = obs (x (r + n * (T / N)))) ∧
          classifyRecord c R = .ofStrobe .parametric) :
    1 ≤ spectralRadius ℂ ((monodromy Jm T 0).map (algebraMap ℝ ℂ)) := by
  by_contra hsr
  obtain ⟨δ, hδ, hav⟩ := principal_sound_orbit hT hJc hJp (not_le.1 hsr) hxs hxsp hρ hL hGc hR
    hLo hobs hB c hN hΛ
  obtain ⟨s, x, hx, hx0, hfr⟩ := hall δ hδ
  obtain ⟨r, ⟨R, h1, h2, h3, h4⟩, hr⟩ := (hfr.and_eventually (hav s x hx hx0)).exists
  exact hr R h1 h2 h3 h4

end Orbit

/-- **Combination verdict, soundness (D10).** If the readings are within `δ_Ω` of `Ω = 2π/T` and
`δ_ν` of two true lines `ν₁`, `ν₂` of an output `y` driven by a continuous `T`-periodic input `u`,
with `δ_ν + δ_Ω ≤ τc`, a combination verdict means: every bounded LTI explanation has undamped
modes at both `iν₁` and `iν₂`; every explanation by one real Floquet pair (`|μ| = 1`) has
`ν₁ ± ν₂ ∈ Ωℤ` and a non-real multiplier (a combination resonance, not the principal one). -/
@[tmio T, powerlib_foundation] theorem combination_sound {T : ℝ} (hT : 0 < T) {ι κ o : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype o] {c : Settings} {R : Record}
    (h : classifyRecord c R = .combination) {ν₁ ν₂ δν δΩ : ℝ}
    (hΩ : |R.Ωh - 2 * Real.pi / T| ≤ δΩ) (hν₁ : |R.ν₁ - ν₁| ≤ δν) (hν₂ : |R.ν₂ - ν₂| ≤ δν)
    (hδ : δν + δΩ ≤ c.τc) {u : ℝ → κ → ℝ} {y : ℝ → o → ℝ} (hu : Continuous u)
    (huT : Periodic u T) (hY₁ : ¬ Tendsto (meanVec T y ν₁) atTop (𝓝 0))
    (hY₂ : ¬ Tendsto (meanVec T y ν₂) atTop (𝓝 0)) :
    (∀ (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix o ι ℝ) (D : Matrix o κ ℝ)
        (x : ℝ → ι → ℝ) (K : ℝ), (∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) →
        (∀ t, 0 ≤ t → ‖x t‖ ≤ K) → (∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t) →
        (Linear.characteristicMatrix A (ν₁ * I)).det = 0 ∧
          (Linear.characteristicMatrix A (ν₂ * I)).det = 0) ∧
    (∀ (z : ℝ → o → ℂ) (μ : ℂ), ‖μ‖ = 1 → ContinuousOn z (Set.Ici 0) →
        (∀ t, 0 ≤ t → z (t + T) = μ • z t) →
        (∀ t, 0 ≤ t → ∀ j, (y t j : ℂ) = (z t j + (starRingEnd ℂ) (z t j)) / 2) →
        ((∃ m : ℤ, ν₁ - ν₂ = m * (2 * Real.pi / T)) ∨
          (∃ m : ℤ, ν₁ + ν₂ = m * (2 * Real.pi / T))) ∧ μ.im ≠ 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    pairTest_sound hΩ hν₁ hν₂ hδ ((classifyRecord_table c R).2.1.1 h).2
  have hΩ0 : 0 < 2 * Real.pi / T := div_pos (by positivity) hT
  have hoff : ∀ ν : ℝ, 0 < ν → ν < 2 * Real.pi / T → ∀ m : ℤ, ν ≠ m * (2 * Real.pi / T) := by
    intro ν hν0 hν1 m hm
    rw [hm] at hν0 hν1
    have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left hν0 hΩ0.le
    have hm1 : (m : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < (1 : ℤ) := by exact_mod_cast hm1
    omega
  obtain ⟨hA, hZ⟩ := CombinationSignature.combination_rule (ι := ι) hT hu.continuousOn
    (tendsto_meanVec_of_periodic hT hu huT (hoff ν₁ h1 h2))
    (tendsto_meanVec_of_periodic hT hu huT (hoff ν₂ h3 h4)) hY₁ hY₂
  refine ⟨hA, fun z μ hμ hz hzμ hyz => ⟨(hZ z μ hμ hz hzμ hyz).1,
    (hZ z μ hμ hz hzμ hyz).2 fun m hm => ?_⟩⟩
  have hπ : 0 < Real.pi / T := div_pos Real.pi_pos hT
  have e2 : 2 * Real.pi / T = 2 * (Real.pi / T) := by ring
  rw [e2] at h2 h5
  rw [hm] at h1 h2 h5
  have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left h1 hπ.le
  have hm1 : (m : ℝ) < 2 := by nlinarith
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < (2 : ℤ) := by exact_mod_cast hm1
  have hm' : m = 1 := by omega
  subst hm'
  exact h5 (by push_cast; ring)

/-- **Natural and forced verdicts, soundness.** They are TR-110 verdicts on records whose
stroboscopic samples are not "negative and locally constant", and whose pair test fails: natural
needs `S > ε`, forced `S < −ε`. -/
@[tmio T, powerlib_foundation] theorem startUp_sound {c : Settings} {R : Record} :
    (classifyRecord c R = .ofStrobe .natural →
      strobe c R ≠ .parametric ∧ c.ε < R.slope ∧ pairTest c R = false) ∧
    (classifyRecord c R = .ofStrobe .forced →
      strobe c R ≠ .parametric ∧ R.slope < -c.ε ∧ pairTest c R = false) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hs, hp⟩ := (classifyRecord_table c R).2.2.1.1 h
    have hne : strobe c R ≠ .parametric := by rw [hs]; decide
    refine ⟨hne, ?_, hp⟩
    have h' := (strobe_eq_ofStartUp hne).symm.trans hs
    unfold classify at h'
    split_ifs at h' with h1 h2
    · exact h1
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
  · obtain ⟨hs, hp⟩ := (classifyRecord_table c R).2.2.2.1 h
    have hne : strobe c R ≠ .parametric := by rw [hs]; decide
    refine ⟨hne, ?_, hp⟩
    have h' := (strobe_eq_ofStartUp hne).symm.trans hs
    unfold classify at h'
    split_ifs at h' with h1 h2
    · exact absurd h' (by decide)
    · exact h2
    · exact absurd h' (by decide)

/-- **A negative multiplier is never called natural, forced or combination (LTP Floquet class).**
If the stroboscopic samples are exactly geometric with ratio `q < 0` (a Floquet record,
`Ringdown.classifyStrobe_floquet`), the verdict is principal parametric or undecided. -/
@[tmio T, powerlib_foundation] theorem floquet_negative_verdict {c : Settings} {R : Record}
    {q : ℝ} (hq : q < 0) (hτ : 0 ≤ c.τ) (h1 : R.y ((c.k + 1) * R.N) = q * R.y (c.k * R.N))
    (h2 : R.y ((c.k + 2) * R.N) = q * R.y ((c.k + 1) * R.N)) (h0 : R.y (c.k * R.N) ≠ 0) :
    classifyRecord c R = .ofStrobe .parametric ∨ classifyRecord c R = .ofStrobe .undecided := by
  have hs : strobe c R = .parametric :=
    (Ringdown.classifyStrobe_geometric h1 h2 h0 hτ _ _).1.2 hq
  unfold classifyRecord
  split_ifs <;> simp_all

/-! ## Completeness -/

/-- A record of a Floquet signal `x(t + T) = q x(t)` (`t ≥ 0`) started at `s ≥ 0` satisfies
`y_{n+N} = q y_n`. -/
@[tmio T, powerlib_foundation] private theorem record_floquet {R : Record} {x : ℝ → ℝ}
    {s T q : ℝ} (hN : R.N ≠ 0) (hs : 0 ≤ s) (hT : 0 ≤ T)
    (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N))) (hx : ∀ t, 0 ≤ t → x (t + T) = q * x t)
    (n : ℕ) : R.y ((n : ℤ) + R.N) = q * R.y n := by
  have hN' : (R.N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [hR, hR, show s + (((n : ℤ) + R.N : ℤ) : ℝ) * (T / R.N) =
    s + ((n : ℤ) : ℝ) * (T / R.N) + T by push_cast; field_simp; ring]
  refine hx _ (add_nonneg hs (mul_nonneg ?_ (div_nonneg hT (Nat.cast_nonneg _))))
  exact_mod_cast Nat.zero_le n

/-- **The half-line test on the differenced record.** With the aligned rectangular window
`M = 2N`, all bins `j < N` tested and `4N²Λ² < Σ_{n<N} (y_n − y_{n+N})²`, the half-line test
passes. -/
@[tmio T, powerlib_foundation] theorem halfLine_of_diff {c : Settings} {R : Record}
    (hN : R.N ≠ 0) (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJ : ∀ j < R.N, j ∈ c.J)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 <
      ∑ n ∈ Finset.range R.N, (R.y n - R.y ((n : ℤ) + R.N)) ^ 2) :
    halfLine c R = true := by
  rw [halfLine_eq_true_iff]
  have hN' : (0 : ℝ) < R.N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsum := sum_sq_recordBin_odd hN (fun n => (R.y n : ℂ))
  have hdiff : ∀ n : ℕ, ‖(R.y n : ℂ) - (R.y ((n : ℤ) + R.N) : ℂ)‖ ^ 2 =
      (R.y n - R.y ((n : ℤ) + R.N)) ^ 2 := by
    intro n
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hdiff] at hsum
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range R.N)
    (Finset.nonempty_range_iff.2 hN)
    (f := fun _ => (∑ n ∈ Finset.range R.N, (R.y n - R.y ((n : ℤ) + R.N)) ^ 2) / (4 * R.N ^ 2))
    (g := fun k : ℕ => ‖recordBin R.N (fun n => (R.y n : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2) (by
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply le_of_eq
      field_simp)
  refine ⟨i, hJ i (Finset.mem_range.1 hi), ?_⟩
  have hstat : halfStat c R i = ‖recordBin R.N (fun n => (R.y n : ℂ)) (2 * i + 1)‖ := by
    rw [halfStat, hw, ← dft, recordBin, hM, show (2 * (i : ℝ) + 1) * Real.pi / R.N =
      Real.pi * ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / R.N by push_cast; ring]
  rw [hstat]
  rcases lt_or_ge c.Λ 0 with hneg | hnn
  · exact hneg.trans_le (norm_nonneg _)
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (lt_of_lt_of_le ?_ hle)
    rw [lt_div_iff₀ (by positivity)]
    linarith

/-- **Principal verdict, completeness on a Floquet record (D1, D3, D7).** A record with
`y_{n+N} = q y_n`, `q < 0` (the observed mode of a negative multiplier), a nonzero stroboscopic
sample, the aligned rectangular window `M = 2N` with all bins tested, a threshold below the
half-integer energy, `4N²Λ² < (1 − q)² Σ_{n<N} y_n²` (`SampledSignature.sum_sq_recordBin_odd`),
`τ ≥ 0`, and line and pump readings within the D3 tolerance: the verdict is principal parametric,
not undecided. -/
@[tmio T, powerlib_foundation] theorem principal_complete {c : Settings} {R : Record}
    (hN : R.N ≠ 0) (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJ : ∀ j < R.N, j ∈ c.J) {q : ℝ} (hq : q < 0)
    (hy : ∀ n : ℕ, R.y ((n : ℤ) + R.N) = q * R.y n) (h0 : R.y (c.k * R.N) ≠ 0) (hτ : 0 ≤ c.τ)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 < (1 - q) ^ 2 * ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    classifyRecord c R = .ofStrobe .parametric := by
  refine (classifyRecord_table c R).1.2 ⟨?_, ?_, lock_complete hj hΩ hν htol⟩
  · have e1 := hy (c.k * R.N)
    have e2 := hy ((c.k + 1) * R.N)
    push_cast at e1 e2
    rw [show (c.k : ℤ) * R.N + R.N = (c.k + 1) * R.N by ring] at e1
    rw [show ((c.k : ℤ) + 1) * R.N + R.N = (c.k + 2) * R.N by ring] at e2
    exact (Ringdown.classifyStrobe_geometric e1 e2 h0 hτ _ _).1.2 hq
  · refine halfLine_of_diff hN hM hw hJ ?_
    have hdiff : ∀ n ∈ Finset.range R.N, (R.y n - R.y ((n : ℤ) + R.N)) ^ 2 =
        (1 - q) ^ 2 * R.y n ^ 2 := fun n _ => by rw [hy n]; ring
    rw [Finset.sum_congr rfl hdiff, ← Finset.mul_sum]
    exact hΛ

/-- **Principal verdict, completeness on a `T`-antiperiodic record.** (A general `2T`-periodic
record: `PeriodDoubledRecord.principal_complete_two_periodic`.) A record of a
`T`-antiperiodic signal (`x(t + T) = −x(t)` for `t ≥ 0`: content at `(k + ½)Ω` only) from
`s ≥ 0` with `x(s + kT) ≠ 0`, `N²Λ² < Σ_{n<N} y_n²` and the window and reading conditions of
`principal_complete` is classified principal parametric. -/
@[tmio T, powerlib_foundation] theorem principal_complete_antiperiodic {c : Settings}
    {R : Record} {x : ℝ → ℝ} {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hx : ∀ t, 0 ≤ t → x (t + T) = -x t) (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N))) (hM : R.M = 2 * R.N)
    (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J) (h0 : x (s + c.k * T) ≠ 0)
    (hτ : 0 ≤ c.τ) (hΛ : R.N ^ 2 * c.Λ ^ 2 < ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    classifyRecord c R = .ofStrobe .parametric := by
  refine principal_complete hN hM hw hJ (q := -1) (by norm_num)
    (record_floquet hN hs hT hR fun t ht => by rw [hx t ht]; ring) ?_ hτ
    (by norm_num; linarith) hj hΩ hν htol
  rw [(strobe_samples hN hR c.k).1]
  exact h0

/-- **Principal verdict, completeness on an observed tongue mode (LTP Floquet class).** For
`ẋ = A(t) x` (continuous, `T`-periodic) with a real multiplier `μ < 0` and real eigenvector `w`,
the record of `C Φ(t, 0) w` from `s ≥ 0` whose stroboscopic sample is nonzero (excited and
observed mode) is classified principal parametric under the window, threshold and reading
conditions of `principal_complete`. -/
@[tmio T, powerlib_foundation] theorem principal_complete_mode {X : Type*} [Fintype X]
    [DecidableEq X] {A : ℝ → Matrix X X ℝ} {T : ℝ} (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {μ : ℝ} (hμ : μ < 0) {w : X → ℝ} (hw : monodromy A T 0 *ᵥ w = μ • w)
    (C : X → ℝ) {s : ℝ} (hs : 0 ≤ s) {c : Settings} {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = C ⬝ᵥ (transition A (s + m * (T / R.N)) 0 *ᵥ w))
    (hM : R.M = 2 * R.N) (hwin : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (h0 : C ⬝ᵥ (transition A (s + c.k * T) 0 *ᵥ w) ≠ 0) (hτ : 0 ≤ c.τ)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 < (1 - μ) ^ 2 * ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    classifyRecord c R = .ofStrobe .parametric := by
  have hx : ∀ t, 0 ≤ t → C ⬝ᵥ (transition A (t + T) 0 *ᵥ w) =
      μ * C ⬝ᵥ (transition A t 0 *ᵥ w) := fun t ht => by
    rw [transition_mulVec_add_period hA hP hT hw ht, dotProduct_smul, smul_eq_mul]
  refine principal_complete hN hM hwin hJ hμ
    (record_floquet (x := fun t => C ⬝ᵥ (transition A t 0 *ᵥ w)) hN hs hT.le hR hx) ?_ hτ hΛ
    hj hΩ hν htol
  rw [(strobe_samples (f := fun t => C ⬝ᵥ (transition A t 0 *ᵥ w)) hN hR c.k).1]
  exact h0

/-- **Natural verdict, completeness.** A record of a damped (or growing) sine
`R e^{σt} sin(ωt + φ)` with `τ < sin²(ωT)` (its frequency away from `Ω/2`), a slope reading above
`ε` and a failing pair test is classified natural. -/
@[tmio T, powerlib_foundation] theorem natural_complete {c : Settings} {R : Record}
    {x : ℝ → ℝ} {Rx σ ω φ T s : ℝ}
    (hx : ∀ t, x t = Rx * Real.exp (σ * t) * Real.sin (ω * t + φ)) (hRx : Rx ≠ 0)
    (hτ : c.τ < Real.sin (ω * T) ^ 2) (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N))) (hS : c.ε < R.slope)
    (hpair : pairTest c R = false) : classifyRecord c R = .ofStrobe .natural := by
  obtain ⟨h0, h1, h2⟩ := strobe_samples hN hR c.k
  refine (classifyRecord_table c R).2.2.1.2 ⟨?_, hpair⟩
  rw [strobe, h0, h1, h2, Ringdown.classifyStrobe_damped_sine hx hRx hτ,
    (LTI.StartUp.classify_eq_natural_iff _ _).2 hS]
  rfl

/-- **Forced verdict, completeness.** A record of a forced start-up, a `T`-periodic part plus a
geometric deviation with ratio `q ≥ 0` (`τ ≤ 1`), with a slope reading below `−ε` and a failing
pair test, is classified forced. -/
@[tmio T, powerlib_foundation] theorem forced_complete {c : Settings} {R : Record}
    {x w : ℝ → ℝ} {T q s : ℝ} (hw : Periodic w T)
    (hsh : ∀ t, x (t + T) - w (t + T) = q * (x t - w t)) (hq : 0 ≤ q) (hτ : c.τ ≤ 1)
    (hε : 0 ≤ c.ε) (hN : R.N ≠ 0) (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N)))
    (hS : R.slope < -c.ε) (hpair : pairTest c R = false) :
    classifyRecord c R = .ofStrobe .forced := by
  obtain ⟨h0, h1, h2⟩ := strobe_samples hN hR c.k
  refine (classifyRecord_table c R).2.2.2.2 ⟨?_, hpair⟩
  rw [strobe, h0, h1, h2, Ringdown.classifyStrobe_shift hw hsh hq hτ,
    (LTI.StartUp.classify_eq_forced_iff hε _).2 hS]
  rfl

/-- **Agreement with TR-110 on its forced start-up.** The exact start-up from rest of
`m ẍ + c ẋ + k x = f` under a resonant periodic forcing (`σ < 0`, period `2π/ω`), with a record
long enough for `LTI.StartUp.classify_forced_exact`, a slope reading equal to the TR-110 slope,
`τ ≤ 1` and a failing pair test, is classified forced. -/
@[tmio T, powerlib_foundation] theorem forced_complete_startUp {m cd ks σ ω : ℝ} (hω0 : 0 < ω)
    (hm : m ≠ 0) (hσ : σ = -(cd / (2 * m))) (hω : ω ^ 2 = ks / m - σ ^ 2) {A₃ φ₃ : ℝ}
    {f x v a : ℝ → ℝ}
    (hss : ∀ t, m * (-(ω ^ 2) * (A₃ * Real.sin (ω * t + φ₃))) +
        cd * (ω * (A₃ * Real.cos (ω * t + φ₃))) + ks * (A₃ * Real.sin (ω * t + φ₃)) = f t)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (heq : ∀ t, m * a t + cd * v t + ks * x t = f t) (hx0 : x 0 = 0) (hv0 : v 0 = 0)
    (hσ0 : σ < 0)
    (hpos : LTI.StartUp.periodPP x (2 * Real.pi / ω) 0 <
      LTI.StartUp.periodPP x (2 * Real.pi / ω) 1) {c : Settings} (hε : 0 ≤ c.ε)
    (hεσ : c.ε < -(σ * (2 * Real.pi / ω))) {P : ℕ} (hP : 2 ≤ P)
    (hlong : 3 * Real.log (2 * (1 - Real.exp (σ * (2 * Real.pi / ω))) * (|A₃| * (1 + |σ / ω|)) /
        (LTI.StartUp.periodPP x (2 * Real.pi / ω) 1 -
          LTI.StartUp.periodPP x (2 * Real.pi / ω) 0)) ^ 2 <
      ((P : ℝ) ^ 2 - 1) * (-(σ * (2 * Real.pi / ω)) - c.ε) ^ 2) (hτ : c.τ ≤ 1) {R : Record}
    (hN : R.N ≠ 0) {s : ℝ} (hR : ∀ m : ℤ, R.y m = x (s + m * (2 * Real.pi / ω / R.N)))
    (hS : R.slope = olsSlope (Finset.Icc 1 P) (fun i : ℕ => (i : ℝ)) (fun i : ℕ =>
      Real.log (peakToPeak x (i * (2 * Real.pi / ω)) ((i + 1) * (2 * Real.pi / ω)) -
        peakToPeak x ((i - 1) * (2 * Real.pi / ω)) (i * (2 * Real.pi / ω)))))
    (hpair : pairTest c R = false) : classifyRecord c R = .ofStrobe .forced := by
  have hcl := LTI.StartUp.classify_forced_exact hω0 hm hσ hω hss hx hv heq hx0 hv0 hσ0 hpos hε
    hεσ hP hlong
  rw [← hS] at hcl
  have hwper : Periodic (fun t => A₃ * Real.sin (ω * t + φ₃)) (2 * Real.pi / ω) := fun t => by
    simp only
    rw [show ω * (t + 2 * Real.pi / ω) + φ₃ = (ω * t + φ₃) + 2 * Real.pi by field_simp; ring,
      Real.sin_add_two_pi]
  exact forced_complete hwper (LTI.StartUp.forced_shift hω0.ne' hm hσ hω hss hx hv heq hx0 hv0)
    (Real.exp_pos _).le hτ hε hN hR ((LTI.StartUp.classify_eq_forced_iff hε _).1 hcl) hpair

/-- **Combination verdict, completeness.** Rotating stroboscopic samples `R rʲ sin(θ + jψ)`
(a complex multiplier pair `r e^{±iψ}`, `τ < sin²ψ`) and two lines with `ν₁ + ν₂ = Ω`, read within
`δ_ν` and inside the base band with the margins of `pairTest_complete`: the verdict is
combination. -/
@[tmio T, powerlib_foundation] theorem combination_complete {c : Settings} {R : Record}
    {Rr r θ ψ : ℝ} (hRr : Rr ≠ 0) (hr : r ≠ 0) (h0 : R.y (c.k * R.N) = Rr * Real.sin θ)
    (h1 : R.y ((c.k + 1) * R.N) = Rr * r * Real.sin (θ + ψ))
    (h2 : R.y ((c.k + 2) * R.N) = Rr * r ^ 2 * Real.sin (θ + 2 * ψ))
    (hτ : c.τ < Real.sin ψ ^ 2) {Ω ν₁ ν₂ δν δΩ : ℝ} (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν₁ : |R.ν₁ - ν₁| ≤ δν) (hν₂ : |R.ν₂ - ν₂| ≤ δν) (hsum : ν₁ + ν₂ = Ω)
    (hδ : 2 * δν + δΩ ≤ c.τc) (hb₁ : c.τc + δν < ν₁ ∧ ν₁ < Ω - c.τc - δν - δΩ)
    (hb₂ : c.τc + δν < ν₂ ∧ ν₂ < Ω - c.τc - δν - δΩ)
    (hmid : c.τc + δν + δΩ < |ν₁ - Ω / 2|) : classifyRecord c R = .combination := by
  refine (classifyRecord_table c R).2.1.2
    ⟨?_, pairTest_complete hΩ hν₁ hν₂ hsum hδ hb₁ hb₂ hmid⟩
  rw [strobe, Ringdown.classifyStrobe_rotating hRr hr h0 h1 h2 hτ]
  exact Ringdown.Verdict.ofStartUp_ne_parametric _

/-! ## Where completeness and soundness stop -/

/-- **Counterexample: a natural mode at `Ω/2` (no damping).** The undamped LTI rotation
`ẋ = [[0, −ν], [ν, 0]] x`, `ν = π/T = Ω/2`, has the eigenvalue `iν` and the output `cos(νt)`; its
record is classified principal parametric under the conditions of `principal_complete`. The
hypothesis "no eigenvalue on `i(ℤ + ½)Ω`" of `principal_sound_lti` cannot be dropped, and the
verdict certifies a negative multiplier relative to the pump, not a time-varying plant. -/
@[tmio T, powerlib_foundation] theorem counterexample_rotation {T : ℝ} (hT : 0 < T)
    {c : Settings} {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = Real.cos (Real.pi / T * (m * (T / R.N)))) (hM : R.M = 2 * R.N)
    (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J) (hτ : 0 ≤ c.τ)
    (hΛ : R.N ^ 2 * c.Λ ^ 2 < ∑ n ∈ Finset.range R.N, R.y n ^ 2) {Ω δν δΩ : ℝ} {j : ℕ}
    (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ) (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν)
    (htol : tol j δν δΩ ≤ c.τℓ) :
    (∀ t, HasDerivAt (fun s => ![Real.cos (Real.pi / T * s), Real.sin (Real.pi / T * s)])
      (!![0, -(Real.pi / T); Real.pi / T, 0] *ᵥ
        ![Real.cos (Real.pi / T * t), Real.sin (Real.pi / T * t)]) t) ∧
    (Linear.characteristicMatrix !![0, -(Real.pi / T); Real.pi / T, 0]
      ((Real.pi / T : ℝ) * I)).det = 0 ∧
    classifyRecord c R = .ofStrobe .parametric := by
  obtain ⟨hd, -, -, hdet, -⟩ := LTI.FrequencyExclusion.rotation_mode (div_pos Real.pi_pos hT)
  refine ⟨hd, hdet, principal_complete_antiperiodic (x := fun t => Real.cos (Real.pi / T * t))
    (s := 0) hT.le le_rfl (fun t _ => ?_) hN (fun m => by rw [hR, zero_add]) hM hw hJ ?_ hτ hΛ
    hj hΩ hν htol⟩
  · rw [show Real.pi / T * (t + T) = Real.pi / T * t + Real.pi by field_simp, Real.cos_add_pi]
  · rw [show Real.pi / T * (0 + c.k * T) = c.k * Real.pi by field_simp; ring, Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)

/-- **Counterexample: an unobserved multiplier (D7).** Whatever the multiplier `μ` of the mode
`Φ(t, 0) w` (also `μ ≤ −1`, a parametric instability), if the output `C` does not see it the
record is never classified principal parametric: completeness needs an observed mode. -/
@[tmio T, powerlib_foundation] theorem counterexample_unobserved {X : Type*} [Fintype X]
    [DecidableEq X] {A : ℝ → Matrix X X ℝ} {T : ℝ} (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {μ : ℝ} {w : X → ℝ} (hw : monodromy A T 0 *ᵥ w = μ • w) (C : X → ℝ)
    (hC : ∀ t, 0 ≤ t → C ⬝ᵥ (transition A t 0 *ᵥ w) = 0) {s : ℝ} (hs : 0 ≤ s) (c : Settings)
    {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = C ⬝ᵥ (transition A (s + m * (T / R.N)) 0 *ᵥ w)) :
    (∀ t, 0 ≤ t → transition A (t + T) 0 *ᵥ w = μ • (transition A t 0 *ᵥ w)) ∧
      classifyRecord c R ≠ .ofStrobe .parametric := by
  refine ⟨fun t ht => transition_mulVec_add_period hA hP hT hw ht, fun h => ?_⟩
  obtain ⟨h0, h1, -⟩ := strobe_samples (f := fun t => C ⬝ᵥ (transition A t 0 *ᵥ w)) hN hR c.k
  have hkT : 0 ≤ s + c.k * T := add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hT.le)
  refine strobe_ne_parametric ?_ ((classifyRecord_table c R).1.1 h).1
  rw [h0, h1, hC _ (by linarith), hC _ hkT]

/-! ## Corrections -/

/-- **TR-110 §3.2 misclassifies a parametric start-up; the procedure does not.** A growing
period-doubling start-up `x(t + T) = q x(t)`, `q < −1`, receives the TR-110 verdict "natural"
whenever `ε < ln |q|` (`Ringdown.corrects_classify_floquet`); its record is classified principal
parametric (`principal_complete`). -/
@[tmio T, powerlib_foundation] theorem corrects_tr110 {x : ℝ → ℝ} {T q : ℝ} (hT : 0 < T)
    (hq : q < -1) (hc : ContinuousOn x (Set.Icc 0 T)) (hx : ∀ t, 0 ≤ t → x (t + T) = q * x t)
    (hne : ∃ t ∈ Set.Icc 0 T, x t ≠ 0) {c : Settings} (hε : 0 ≤ c.ε)
    (hεq : c.ε < Real.log |q|) (hτ : 0 ≤ c.τ) {P : ℕ} (hP : 2 ≤ P) {s : ℝ} (hs : 0 ≤ s)
    (hxs : x (s + c.k * T) ≠ 0) {R : Record} (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N)))
    (hS : R.slope = olsSlope (Finset.Icc 1 P) (fun i : ℕ => (i : ℝ)) (fun i : ℕ =>
      Real.log (peakToPeak x (i * T) ((i + 1) * T) - peakToPeak x ((i - 1) * T) (i * T))))
    (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 < (1 - q) ^ 2 * ∑ n ∈ Finset.range R.N, R.y n ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    classify c.ε R.slope = .natural ∧ classifyRecord c R = .ofStrobe .parametric := by
  have hkT : 0 ≤ s + c.k * T := add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hT.le)
  refine ⟨?_, principal_complete hN hM hw hJ (by linarith) (record_floquet hN hs hT.le hR hx) ?_
    hτ hΛ hj hΩ hν htol⟩
  · rw [hS]
    exact (Ringdown.corrects_classify_floquet hT hq hc hx hne hε hεq hτ hP hkT hxs).1
  · rw [(strobe_samples hN hR c.k).1]
    exact hxs

end powerlib.ParametricResonance.RecordClassifier
