import theorem.ParametricResonance.ModeMeter
import theorem.ParametricResonance.Precursor
import theorem.ParametricResonance.Ringdown
import theorem.Stochastic.PeriodicCovariance

/-! # The stability margin of a Floquet multiplier and what each record statistic says about it

The **margin** of a Floquet multiplier `μ` is `m = 1 − |μ|` (`margin`): positive inside the unit
disc, zero on the boundary, and `1 − |μ|² = m (2 − m)`. Near the boundary of the principal
(half-frequency) tongue the critical multiplier is real and close to `−1`, and every classical
record statistic is a function of `m` up to explicit constants:

* stationary variance of the stroboscopic mode coordinate (`ModeMeter.mode_statCov`): with
  `q = ℓᵀ Q ℓ`, `V = q/(1 − μ²)`, so `q/(2V) ≤ m ≤ q/V`; a variance interval gives a margin
  interval (`margin_mem_of_variance`, `mode_margin_mem`); the same relation holds for the
  periodic covariance of the continuous-time periodic system at the strobe phase
  (`periodicCov_margin`);
* lag-one autocorrelation of the mode coordinate (`ModeMeter.mode_autocorr`): `m = 1 − |ρ₁|`
  exactly (`margin_eq_lag_one`);
* harmonic transfer (EMP) gain at half the pump frequency (`Precursor.emp_modal`): for every
  multiplier `m ‖W x(0)‖ ≤ ‖W g‖` (`margin_mul_modal_le`), with equality for a real flip
  multiplier `μ ∈ [−1, 0]`, which then gives `m ≥ ‖W g‖/(‖W‖ ‖x(0)‖)` from the measured gain
  (`margin_flip_gain`); the measured gain bounds the margin of a semisimple multiplier from above
  (`margin_gain_le`); a two-state system has the exact identity
  `m |1 + μ₂| ‖x(0)‖ = ‖n‖` with `μ₂ = det M/μ` the other multiplier (`margin_two_state_gain`);
* ringdown ratio of consecutive stroboscopic samples (`Ringdown.ratio_floquet`): the ratio
  margin `1 − |y_{k+1}/y_k|` (`ratioMargin`) is exact for a single mode
  (`ratioMargin_geometric`) and within the Prony/power-iteration error otherwise, also under
  bounded measurement errors (`ratioMargin_floquet`, `ratioMargin_floquet_noisy`);
* Yule–Walker estimate of the lag-one coefficient (`Estimation.YuleWalker`): the plug-in margin
  `1 − |μ̂_N|` (`ywMargin`) satisfies the same Chebyshev bound `P(|m̂ − m| ≥ δ) ≤ C(δ)/N` as
  `μ̂_N` and is consistent (`ywMargin_deviation_le`, `tendstoInMeasure_ywMargin`), for the mode
  coordinate of any stroboscopic chain whose projected innovations satisfy the moment
  hypotheses; for Gaussian innovations the bound is exponential, `3 e^{−cNδ²}`, for every `μ`
  (`MarginExponential.ywMargin_deviation_le_uniform`);
* combination: intervals `[ℓ_i, u_i] ∋ m` from several estimators combine into
  `[max ℓ_i, min u_i] ∋ m`, and the probability that the combined interval misses `m` is at most
  the sum of the individual miss probabilities (`combined_mem`, `combined_miss_le`);
* in the parameters of the resonant normal form the flip multiplier is
  `μ_c = −e^{(w − σ)T}`, `w = √(|c|² − Δ²)`, and its margin is two-sided comparable with the
  distance `δ = σ² + Δ² − |c|²` to the tongue boundary:
  `T² e^{−2σT} δ ≤ m ≤ T² δ/(1 − e^{−σT})` (`nf_flip_margin`).

Scope.
* Generic mathematics on periodic linear systems and their records: real or complex multipliers,
  real left eigenvectors of real monodromy matrices for the second-moment statements, the EMP
  responses of `theorem/Periodic/HarmonicTransfer.lean`, the stroboscopic samples
  `c ⬝ x(kT)` of a free response with a diagonalizable complexified monodromy matrix, the
  scalar AR(1) mode coordinate of `ModeMeter.modeCoord_eq_arSeq`.
* The probability bounds are those of `Estimation.YuleWalker.ywEst_deviation_le` (independent
  innovations, bounded fourth moments, Chebyshev); they are not derived from the Brownian noise.
* No model family and no measured record: every statement is quantified over arbitrary records,
  systems and noise covariances.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023), §2.1 (ambient mode
meters, damping estimation from ambient data) and §3.3 (ringdown analysis); ENTSO-E/WindEurope
Technical Group on Forced Oscillations Report (2026) (monitoring of damping and margin near the
stability limit); Brockwell and Davis, *Time Series: Theory and Methods*, 2nd ed. (1991), §8.1;
V. A. Yakubovich, V. M. Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*, Wiley (1975) (multipliers and stability margins).

Results.
* `margin`, `margin_ofReal`, `abs_margin_sub_le` (`|m(μ) − m(ν)| ≤ |μ − ν|`),
  `one_sub_norm_sq_eq` (`1 − |μ|² = m(2 − m)`), `margin_le_norm_one_add`,
  `norm_one_add_eq_margin` (`|1 + μ| = m` for `μ ∈ [−1, 0]`).
* Second moments: `margin_mem_of_variance`, `mode_margin_mem`, `margin_eq_lag_one`,
  `periodicCov_margin`.
* Half-frequency gain: `margin_mul_modal_le`, `margin_flip_gain`, `margin_gain_le`,
  `margin_two_state_gain`.
* Ringdown: `ratioMargin`, `ratioMargin_eq_margin`, `ratioMargin_geometric`,
  `ratioMargin_floquet`, `ratioMargin_floquet_noisy`.
* Yule–Walker: `ywMargin`, `abs_ywMargin_sub_le`, `ywMargin_deviation_le`,
  `tendstoInMeasure_ywMargin`.
* Combination: `combined_mem`, `combined_miss_le`.
* Normal form: `nf_flip_margin`.

Corrections.
* TR-110 §2.1 reads the damping of an electromechanical mode from an AR fit of ambient data. For
  a periodically pumped system the exact statement is stroboscopic: the lag-one coefficient of
  the once-per-period mode coordinate is the Floquet multiplier itself, so `1 − |μ̂|` estimates
  the margin with the explicit bound `P(|m̂ − m| ≥ δ) ≤ C(δ)/N` (`ywMargin_deviation_le`);
  an AR fit of the continuously sampled record has no such reading.
* TR-110 §3.3 reads the damping from successive peaks or samples of a ringdown. On a
  stroboscopic record the ratio margin has the explicit error of `ratioMargin_floquet_noisy`: a
  transient term `∝ (ρ/|μ_{i₀}|)^k`, decreasing in `k`, and a noise term `∝ η/|μ_{i₀}|^k`,
  increasing in `k` on a decaying record; the period index must balance the two.
* The half-frequency gain is a one-sided margin indicator. A small margin of a real flip
  multiplier forces a large gain (`margin_flip_gain`), and a large gain forces a small
  `|e^{iωT} − μ|`, hence a small margin, for every semisimple multiplier (`margin_gain_le`); but
  a complex pair close to the unit circle and far from `−1` (a Neimark–Sacker approach) has a
  small margin and a bounded half-frequency gain, since `|1 + μ| ≥ m` is then far from `m`.
* The cyclic (`α = Ω`) correlation of an output is not a margin observable: the margin enters
  the periodic covariance through the stroboscopic Stein equation (`periodicCov_margin`), and an
  unobservable pumped mode leaves every cyclic component of the output zero whatever its margin
  (`CyclicSignature.unobservable_pump_stationary`).
* A variance level alone does not give the margin; the projected one-period noise intensity
  `q = ℓᵀ Q ℓ` is needed, and with it the margin is known within the factor `2`
  (`margin_mem_of_variance`); the lag-one autocorrelation needs no `q` (`margin_eq_lag_one`).
-/

noncomputable section
namespace powerlib.ParametricResonance.Margin

open Matrix Filter MeasureTheory ProbabilityTheory Set Function
open powerlib.Periodic (monodromy transition)
open scoped Topology ENNReal

/-! ## The margin of a multiplier -/

/-- The **stability margin** `1 − |μ|` of a Floquet multiplier `μ`: positive iff `|μ| < 1`. -/
def margin (μ : ℂ) : ℝ := 1 - ‖μ‖

/-- The margin of a real multiplier is `1 − |μ|`. -/
@[tmio T, powerlib_foundation] theorem margin_ofReal (x : ℝ) : margin x = 1 - |x| := by
  simp [margin, Complex.norm_real]

/-- The margin is `1`-Lipschitz in the multiplier: an estimate of the multiplier with error `e`
is an estimate of the margin with error at most `e`. -/
@[tmio T, powerlib_foundation] theorem abs_margin_sub_le (μ ν : ℂ) :
    |margin μ - margin ν| ≤ ‖μ - ν‖ := by
  rw [margin, margin, show 1 - ‖μ‖ - (1 - ‖ν‖) = -(‖μ‖ - ‖ν‖) by ring, abs_neg]
  exact abs_norm_sub_norm_le μ ν

/-- `1 − |μ|² = m (2 − m)` for the margin `m = 1 − |μ|`. -/
@[tmio T, powerlib_foundation] theorem one_sub_norm_sq_eq (μ : ℂ) :
    1 - ‖μ‖ ^ 2 = margin μ * (2 - margin μ) := by
  rw [margin]; ring

/-- The distance of a multiplier to `−1` is at least its margin. -/
@[tmio T, powerlib_foundation] theorem margin_le_norm_one_add (μ : ℂ) : margin μ ≤ ‖1 + μ‖ := by
  have h := norm_sub_le (1 + μ) μ
  rw [add_sub_cancel_right, norm_one] at h
  rw [margin]; linarith

/-- For a real multiplier `μ ∈ [−1, 0]` (the flip side) the distance to `−1` is the margin. -/
@[tmio T, powerlib_foundation] theorem norm_one_add_eq_margin {x : ℝ} (h1 : -1 ≤ x)
    (h0 : x ≤ 0) : ‖1 + (x : ℂ)‖ = margin x := by
  rw [margin_ofReal, abs_of_nonpos h0, show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  ring

/-! ## Second moments: variance and lag-one autocorrelation -/

/-- **The margin from the stationary mode variance.** If `(1 − μ²) V = q` with `|μ| < 1` and
`q > 0` (the Stein relation `ModeMeter.mode_stein` of the mode coordinate: `V` its variance,
`q = ℓᵀ Q ℓ` the projected one-period noise), every variance interval `0 < V₋ ≤ V ≤ V₊` gives
the margin interval `q/(2V₊) ≤ 1 − |μ| ≤ q/V₋`; with `V₋ = V₊ = V`, `q/(2V) ≤ m ≤ q/V`. -/
@[tmio T, powerlib_foundation] theorem margin_mem_of_variance {μ q V Vlo Vhi : ℝ}
    (hμ : |μ| < 1) (hV : (1 - μ ^ 2) * V = q) (hlo : 0 < Vlo) (h1 : Vlo ≤ V)
    (h2 : V ≤ Vhi) : q / (2 * Vhi) ≤ margin μ ∧ margin μ ≤ q / Vlo := by
  rw [margin_ofReal]
  have hm : 0 < 1 - |μ| := by linarith
  have hq' : q = (1 - |μ|) * (2 - (1 - |μ|)) * V := by rw [← hV, ← sq_abs μ]; ring
  have hV0 : 0 < V := lt_of_lt_of_le hlo h1
  constructor
  · rw [div_le_iff₀ (by linarith), hq']
    nlinarith [mul_nonneg (sq_nonneg (1 - |μ|)) hV0.le, mul_le_mul_of_nonneg_left h2 hm.le]
  · rw [le_div_iff₀ hlo, hq']
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le,
      mul_nonneg (mul_nonneg hm.le (by linarith [abs_nonneg μ] : (0 : ℝ) ≤ 1 - (1 - |μ|)))
        hV0.le]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The margin interval of a stable chain from its stationary mode variance.** For
`ρ(M) < 1`, a left eigenvector `ℓ ≠ 0`, `ℓᵀ M = μ ℓᵀ`, and `q = ℓᵀ Q ℓ > 0`, every interval
`0 < V₋ ≤ ℓᵀ Σ ℓ ≤ V₊` for the stationary covariance `Σ = LinearAlgebra.statCov M Q` gives
`q/(2V₊) ≤ 1 − |μ| ≤ q/V₋`. -/
@[tmio T, powerlib_foundation] theorem mode_margin_mem {M Q : Matrix X X ℝ} {ℓ : X → ℝ}
    {μ : ℝ} (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hℓ0 : ℓ ≠ 0)
    (hℓ : ℓ ᵥ* M = μ • ℓ) (hq : 0 < ℓ ⬝ᵥ (Q *ᵥ ℓ)) {Vlo Vhi : ℝ} (hlo : 0 < Vlo)
    (h1 : Vlo ≤ ℓ ⬝ᵥ (LinearAlgebra.statCov M Q *ᵥ ℓ))
    (h2 : ℓ ⬝ᵥ (LinearAlgebra.statCov M Q *ᵥ ℓ) ≤ Vhi) :
    ℓ ⬝ᵥ (Q *ᵥ ℓ) / (2 * Vhi) ≤ margin μ ∧ margin μ ≤ ℓ ⬝ᵥ (Q *ᵥ ℓ) / Vlo := by
  have hμ := ModeMeter.abs_lt_one_of_left_eig hM hℓ0 hℓ
  have hd : 1 - μ ^ 2 ≠ 0 := by nlinarith [abs_nonneg μ, sq_abs μ]
  refine margin_mem_of_variance hμ ?_ hlo h1 h2
  rw [ModeMeter.mode_statCov hM hℓ]
  field_simp

/-- **The margin is one minus the absolute lag-one autocorrelation** of the mode coordinate, for
every second-moment matrix `S` with `ℓᵀ S ℓ ≠ 0` (`ModeMeter.mode_autocorr`). -/
@[tmio T, powerlib_foundation] theorem margin_eq_lag_one {M S : Matrix X X ℝ} {ℓ : X → ℝ}
    {μ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ) (hS : ℓ ⬝ᵥ (S *ᵥ ℓ) ≠ 0) :
    margin μ = 1 - |ℓ ⬝ᵥ ((M * S) *ᵥ ℓ) / ℓ ⬝ᵥ (S *ᵥ ℓ)| := by
  have h := ModeMeter.mode_autocorr hℓ hS 1
  rw [pow_one, pow_one] at h
  rw [h, margin_ofReal]

/-! ## The half-frequency (harmonic transfer) gain -/

section Gain

open Complex powerlib.Periodic.HarmonicTransfer
open scoped Matrix.Norms.Operator

variable {A : ℝ → Matrix X X ℝ} {T : ℝ} {m : Type*} [Fintype m]

/-- **High half-frequency modal gain forces a small margin.** Probe at half the pump frequency,
`ω T = π`. For every multiplier `μ` with left eigenvectors `W M = μ W` and every EMP response
`x`, `(1 − |μ|) ‖W x(0)‖ ≤ ‖W g‖`, `g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds` (`Precursor.emp_modal`). -/
@[tmio T, powerlib_foundation] theorem margin_mul_modal_le (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hω : ω * T = Real.pi) {μ : ℂ} {W : Matrix m X ℂ}
    (hWM : W * Linear.complexify (monodromy A T 0) = μ • W) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) :
    margin μ * ‖W *ᵥ x 0‖ ≤ ‖W *ᵥ ∫ s in (0 : ℝ)..T,
      Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s)‖ := by
  have h := Precursor.emp_modal hA hP hb hbP hWM hx hper
  rw [hω, Complex.exp_pi_mul_I] at h
  rw [← h, norm_smul, show (-1 : ℂ) - μ = -(1 + μ) by ring, norm_neg]
  exact mul_le_mul_of_nonneg_right (margin_le_norm_one_add μ) (norm_nonneg _)

/-- **A small flip margin forces a high half-frequency gain.** Under the hypotheses of
`margin_mul_modal_le` with a real multiplier `μ ∈ [−1, 0]`, the modal identity is exact,
`(1 − |μ|) ‖W x(0)‖ = ‖W g‖`, and the measured response bounds the margin from below:
`‖W g‖ ≤ (1 − |μ|) ‖W‖ ‖x(0)‖`, i.e. `‖x(0)‖ ≥ ‖W g‖/(‖W‖ (1 − |μ|))`. -/
@[tmio T, powerlib_foundation] theorem margin_flip_gain (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hω : ω * T = Real.pi) {μ : ℝ} (hμ1 : -1 ≤ μ) (hμ0 : μ ≤ 0) {W : Matrix m X ℂ}
    (hWM : W * Linear.complexify (monodromy A T 0) = (μ : ℂ) • W) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) :
    margin μ * ‖W *ᵥ x 0‖ = ‖W *ᵥ ∫ s in (0 : ℝ)..T,
      Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s)‖ ∧
    ‖W *ᵥ ∫ s in (0 : ℝ)..T,
      Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s)‖ ≤
        margin μ * (‖W‖ * ‖x 0‖) := by
  have h := Precursor.emp_modal hA hP hb hbP hWM hx hper
  rw [hω, Complex.exp_pi_mul_I] at h
  rw [← h, norm_smul, show (-1 : ℂ) - μ = -(1 + μ) by ring, norm_neg,
    ← norm_one_add_eq_margin hμ1 hμ0]
  exact ⟨rfl, mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)⟩

variable [DecidableEq m]

/-- **The measured half-frequency gain bounds the margin from above.** Under the hypotheses of
`Precursor.emp_precursor_bounds` at `ω T = π` (semisimple multiplier `μ`, spectral projector
`P = V W`, reduced resolvent `G`, `|−1 − μ| ‖G‖ ≤ 1/2`), with `r = 2 ‖G‖ ‖g − P g‖`: if the EMP
response has `‖x(0)‖ ≥ r`, then `(1 − |μ|)(‖x(0)‖ − r) ≤ ‖P g‖`. -/
@[tmio T, powerlib_foundation] theorem margin_gain_le (hA : Continuous A) (hP : Periodic A T)
    {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hω : ω * T = Real.pi) {μ : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hMV : Linear.complexify (monodromy A T 0) * V = μ • V)
    (hWM : W * Linear.complexify (monodromy A T 0) = μ • W) (hWV : W * V = 1)
    (hmult : (Linear.complexify (monodromy A T 0)).charpoly.rootMultiplicity μ = Fintype.card m)
    (hz : cexp (↑(ω * T) * I) ≠ μ)
    (hzG : ‖cexp (↑(ω * T) * I) - μ‖ *
      ‖LinearAlgebra.Semisimple.reducedResolvent (Linear.complexify (monodromy A T 0)) μ V W‖ ≤
        1 / 2)
    (hr : 2 * ‖LinearAlgebra.Semisimple.reducedResolvent
          (Linear.complexify (monodromy A T 0)) μ V W‖ *
          ‖cperiodForcing A (empInput ω b) T -
            (V * W) *ᵥ cperiodForcing A (empInput ω b) T‖ ≤
        ‖empResponse A T ω b 0‖) :
    margin μ * (‖empResponse A T ω b 0‖ -
        2 * ‖LinearAlgebra.Semisimple.reducedResolvent
          (Linear.complexify (monodromy A T 0)) μ V W‖ *
          ‖cperiodForcing A (empInput ω b) T -
            (V * W) *ᵥ cperiodForcing A (empInput ω b) T‖) ≤
      ‖(V * W) *ᵥ cperiodForcing A (empInput ω b) T‖ := by
  obtain ⟨-, -, hup⟩ := Precursor.emp_precursor_bounds hA hP hb hbP hMV hWM hWV hmult hz hzG
  have hz' : cexp (↑(ω * T) * I) = -1 := by rw [hω, Complex.exp_pi_mul_I]
  have hd : ‖cexp (↑(ω * T) * I) - μ‖ = ‖1 + μ‖ := by
    rw [hz', show (-1 : ℂ) - μ = -(1 + μ) by ring, norm_neg]
  have hpos : 0 < ‖1 + μ‖ := by
    rw [← hd, norm_pos_iff]; exact sub_ne_zero.2 hz
  rw [hd] at hup
  have h1 := mul_le_mul_of_nonneg_right (margin_le_norm_one_add μ) (sub_nonneg.2 hr)
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 hup) hpos.le).trans (le_of_eq ?_)
  field_simp

end Gain

section TwoState

open Complex

variable {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}

/-- **The exact half-frequency gain identity of a two-state system.** Under the hypotheses of
`Precursor.half_frequency_two_state` (probe at `ω T = π`), let `μ ∈ [−1, 0)` be a real
multiplier and `μ₂ = det M/μ` the other one. Then
`(1 − |μ|) |1 + μ₂| ‖x(0)‖ = ‖n‖`, `n = (M − (1 + tr M) I) g`; when `|μ₂| < 1` this gives
`‖n‖/((1 + |μ₂|) ‖x(0)‖) ≤ 1 − |μ| ≤ ‖n‖/((1 − |μ₂|) ‖x(0)‖)`. -/
@[tmio T, powerlib_foundation] theorem margin_two_state_gain (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → Fin 2 → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hω : ω * T = Real.pi) {x : ℝ → Fin 2 → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) {μ : ℝ}
    (hμ : (μ : ℂ) ∈ spectrum ℂ (Linear.complexify (monodromy A T 0))) (hμ1 : -1 ≤ μ)
    (hμ0 : μ < 0) :
    margin μ * |1 + (monodromy A T 0).det / μ| * ‖x 0‖ =
      ‖(Linear.complexify (monodromy A T 0) -
          ((1 + (monodromy A T 0).trace : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ∫ s in (0 : ℝ)..T,
          Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s)‖ := by
  have h := Precursor.half_frequency_two_state hA hP hb hbP hω hx hper
  have hd := Precursor.one_add_trace_add_det_eq (monodromy A T 0) hμ
    (by exact_mod_cast hμ0.ne)
  have hreal : 1 + (monodromy A T 0).trace + (monodromy A T 0).det =
      (1 + μ) * (1 + (monodromy A T 0).det / μ) := by exact_mod_cast hd
  rw [← h, norm_smul, Complex.norm_real, Real.norm_eq_abs, hreal, abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + μ), margin_ofReal, abs_of_neg hμ0]
  ring

end TwoState

/-! ## The ringdown ratio -/

section Ringdown

/-- The **ratio margin** `1 − |y_{k+1}/y_k|` of a stroboscopic record `y` at step `k`. -/
def ratioMargin (y : ℕ → ℝ) (k : ℕ) : ℝ := 1 - |y (k + 1) / y k|

/-- The ratio margin is the margin of the sample ratio. -/
@[tmio T, powerlib_foundation] theorem ratioMargin_eq_margin (y : ℕ → ℝ) (k : ℕ) :
    ratioMargin y k = margin ((y (k + 1) / y k : ℝ) : ℂ) := by
  rw [margin_ofReal]; rfl

/-- **Exactness on a single mode**: if `y_{k+1} = μ y_k` and `y_k ≠ 0`, the ratio margin is the
margin of `μ`. -/
@[tmio T, powerlib_foundation] theorem ratioMargin_geometric {y : ℕ → ℝ} {μ : ℝ} {k : ℕ}
    (hk : y (k + 1) = μ * y k) (h0 : y k ≠ 0) : ratioMargin y k = margin μ := by
  rw [ratioMargin, hk, mul_div_assoc, div_self h0, mul_one, margin_ofReal]

open Finset in
/-- **The ringdown margin estimate.** For a free response `x` of a continuous `T`-periodic
system with diagonalizable complexified monodromy `V diag(μ) W`, output `c`, modal amplitudes
`b`, a dominant mode `i₀` (`b_{i₀} ≠ 0`, `μ_{i₀} ≠ 0`, the others of modulus `≤ ρ`) and `k` past
the transient condition of `Ringdown.ratio_floquet`, the stroboscopic sample `c ⬝ x(kT)` is
nonzero and `|1 − |y_{k+1}/y_k| − (1 − |μ_{i₀}|)| ≤ 2 (Σ_{i ≠ i₀} |b_i|)(ρ + |μ_{i₀}|)/|b_{i₀}|
(ρ/|μ_{i₀}|)^k`, `y_j = c ⬝ x(jT)`. -/
@[tmio T, powerlib_foundation] theorem ratioMargin_floquet {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ} (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (Periodic.vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : Signal.StroboscopicProny.modalAmp (algebraMap ℝ ℂ ∘ c) V W
      (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) (hμ : μ i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) {k : ℕ}
    (hk : 2 * (∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ / ‖μ i₀‖) ^ k ≤ ‖b i₀‖) :
    c ⬝ᵥ x (k * T) ≠ 0 ∧
      |ratioMargin (fun j : ℕ => c ⬝ᵥ x (j * T)) k - margin (μ i₀)| ≤
        2 * (∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ + ‖μ i₀‖) / ‖b i₀‖ * (ρ / ‖μ i₀‖) ^ k := by
  obtain ⟨h0, h1⟩ := Ringdown.ratio_floquet hA hP hT hx hWV hM hb ha hμ hρ hk
  refine ⟨h0, ?_⟩
  rw [ratioMargin_eq_margin]
  exact (abs_margin_sub_le _ _).trans h1

open Finset in
/-- **The ringdown margin estimate under bounded measurement errors** `|e_k| ≤ η`
(`Ringdown.ratio_floquet_noisy`): with `y_j = c ⬝ x(jT) + e_j` and
`2((Σ_{i ≠ i₀} |b_i|) ρ^k + η) ≤ |b_{i₀}| |μ_{i₀}|^k`, `y_k ≠ 0` and
`|1 − |y_{k+1}/y_k| − (1 − |μ_{i₀}|)| ≤
2((Σ_{i ≠ i₀} |b_i|)(ρ + |μ_{i₀}|) ρ^k + (1 + |μ_{i₀}|) η)/(|b_{i₀}| |μ_{i₀}|^k)`. -/
@[tmio T, powerlib_foundation] theorem ratioMargin_floquet_noisy {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ} (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (Periodic.vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : Signal.StroboscopicProny.modalAmp (algebraMap ℝ ℂ ∘ c) V W
      (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) (hμ : μ i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) {e : ℕ → ℝ} {η : ℝ}
    (he : ∀ k, |e k| ≤ η) {k : ℕ}
    (hk : 2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * ρ ^ k + η) ≤ ‖b i₀‖ * ‖μ i₀‖ ^ k) :
    c ⬝ᵥ x (k * T) + e k ≠ 0 ∧
      |ratioMargin (fun j : ℕ => c ⬝ᵥ x (j * T) + e j) k - margin (μ i₀)| ≤
        2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ + ‖μ i₀‖) * ρ ^ k + (1 + ‖μ i₀‖) * η) /
          (‖b i₀‖ * ‖μ i₀‖ ^ k) := by
  obtain ⟨h0, h1⟩ := Ringdown.ratio_floquet_noisy hA hP hT hx hWV hM hb ha hμ hρ he hk
  refine ⟨h0, ?_⟩
  rw [ratioMargin_eq_margin]
  exact (abs_margin_sub_le _ _).trans h1

end Ringdown

/-! ## The Yule–Walker margin -/

section YuleWalker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The **Yule–Walker margin** `1 − |μ̂_N|` of a record `z`, `μ̂_N = Σ z_k z_{k+1}/Σ z_k²`
(`Estimation.YuleWalker.ywEst`). -/
def ywMargin (z : ℕ → ℝ) (N : ℕ) : ℝ := 1 - |Estimation.YuleWalker.ywEst z N|

/-- The error of the Yule–Walker margin is at most the error of the Yule–Walker estimate. -/
@[tmio T, powerlib_foundation] theorem abs_ywMargin_sub_le (z : ℕ → ℝ) (N : ℕ) (μ : ℝ) :
    |ywMargin z N - margin μ| ≤ |Estimation.YuleWalker.ywEst z N - μ| := by
  have h := abs_margin_sub_le (Estimation.YuleWalker.ywEst z N : ℂ) μ
  rw [margin_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

omit [DecidableEq X] in
/-- **Chebyshev bound for the Yule–Walker margin of a stroboscopic mode coordinate.** Let
`x_{k+1} = M x_k + ξ_k`, `ℓᵀ M = μ ℓᵀ` with `|μ| < 1`, and let the projected innovations
`ε = ModeMeter.modeInnov ℓ x₀ ξ` (`ε₀ = ℓ ⬝ x₀`, `ε_{k+1} = ℓ ⬝ ξ_k`) be independent, centred
for `k > 0`, of variance `q > 0` and with `Var ε_k² ≤ κ`. Then for `N > 0`, `δ > 0`,
`P(|m̂_N − m| ≥ δ) ≤ C(δ)/N` for the margin estimate `m̂_N = 1 − |μ̂_N|` of the record
`z_k = ℓ ⬝ x_k`, with the constant `C(δ)` of `Estimation.YuleWalker.ywEst_deviation_le`. -/
@[tmio T, powerlib_foundation] theorem ywMargin_deviation_le [IsProbabilityMeasure P]
    {M : Matrix X X ℝ} {ℓ : X → ℝ} {μ q κ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ)
    {x ξ : ℕ → Ω → X → ℝ} (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    {ε : ℕ → Ω → ℝ} (hε : ModeMeter.modeInnov ℓ (x 0) ξ = ε)
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P)
    (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0) (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q)
    (hL4 : ∀ k, 0 < k → MemLp (fun ω => ε k ω ^ 2) 2 P)
    (hκ : ∀ k, 0 < k → variance (fun ω => ε k ω ^ 2) P ≤ κ) (hμ : |μ| < 1) (hq : 0 < q)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | δ ≤ |ywMargin (fun k => ℓ ⬝ᵥ x k ω) N - margin μ|} ≤
      ENNReal.ofReal ((4 * κ / q ^ 2 + 264 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / q +
        16 * (1 - μ ^ 2) ^ 2 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / (δ ^ 2 * q)) / N) := by
  have hz : ∀ ω, (fun k => ℓ ⬝ᵥ x k ω) = fun k => Estimation.YuleWalker.arSeq μ ε k ω :=
    fun ω => funext fun k => by rw [ModeMeter.modeCoord_eq_arSeq hℓ hstep, hε]
  refine le_trans (measure_mono fun ω hω => ?_)
    (Estimation.YuleWalker.ywEst_deviation_le hm hind hL2 hmean hvar hL4 hκ hμ hq hN hδ)
  simp only [mem_ofPred_eq] at hω ⊢
  rw [hz ω] at hω
  exact hω.trans (abs_ywMargin_sub_le _ _ _)

omit [DecidableEq X] in
/-- **Consistency of the Yule–Walker margin**: under the hypotheses of `ywMargin_deviation_le`,
`1 − |μ̂_N| → 1 − |μ|` in probability. -/
@[tmio T, powerlib_foundation] theorem tendstoInMeasure_ywMargin [IsProbabilityMeasure P]
    {M : Matrix X X ℝ} {ℓ : X → ℝ} {μ q κ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ)
    {x ξ : ℕ → Ω → X → ℝ} (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    {ε : ℕ → Ω → ℝ} (hε : ModeMeter.modeInnov ℓ (x 0) ξ = ε)
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P)
    (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0) (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q)
    (hL4 : ∀ k, 0 < k → MemLp (fun ω => ε k ω ^ 2) 2 P)
    (hκ : ∀ k, 0 < k → variance (fun ω => ε k ω ^ 2) P ≤ κ) (hμ : |μ| < 1) (hq : 0 < q) :
    TendstoInMeasure P (fun N ω => ywMargin (fun k => ℓ ⬝ᵥ x k ω) N) atTop
      (fun _ => margin μ) := by
  have hz : ∀ ω, (fun k => ℓ ⬝ᵥ x k ω) = fun k => Estimation.YuleWalker.arSeq μ ε k ω :=
    fun ω => funext fun k => by rw [ModeMeter.modeCoord_eq_arSeq hℓ hstep, hε]
  have h := Estimation.YuleWalker.tendstoInMeasure_ywEst hm hind hL2 hmean hvar hL4 hκ hμ hq
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
    (fun _ => bot_le) (fun N => measure_mono fun ω hω => ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, hz ω]
  exact ENNReal.ofReal_le_ofReal (abs_ywMargin_sub_le _ _ _)

end YuleWalker

/-! ## Combining estimators -/

section Combined

variable {ι : Type*}

/-- **The combined margin interval.** If each estimator `i ∈ s` brackets the margin,
`ℓ_i ≤ m ≤ u_i`, then so does `[max_i ℓ_i, min_i u_i]`, which lies inside every individual
interval. -/
@[tmio T, powerlib_foundation] theorem combined_mem (s : Finset ι) (hs : s.Nonempty)
    {lo hi : ι → ℝ} {m : ℝ} (h : ∀ i ∈ s, lo i ≤ m ∧ m ≤ hi i) :
    s.sup' hs lo ≤ m ∧ m ≤ s.inf' hs hi :=
  ⟨Finset.sup'_le hs lo fun i hi' => (h i hi').1, Finset.le_inf' hs hi fun i hi' => (h i hi').2⟩

/-- **The combined guarantee.** For random intervals `[ℓ_i, u_i]`, the probability that
`[max_i ℓ_i, min_i u_i]` misses `m` is at most the sum over `i` of the probabilities that
`[ℓ_i, u_i]` misses `m`. -/
@[tmio T, powerlib_foundation] theorem combined_miss_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (s : Finset ι) (hs : s.Nonempty) (lo hi : ι → Ω → ℝ) (m : ℝ) :
    P {ω | ¬ (s.sup' hs (fun i => lo i ω) ≤ m ∧ m ≤ s.inf' hs (fun i => hi i ω))} ≤
      ∑ i ∈ s, P {ω | ¬ (lo i ω ≤ m ∧ m ≤ hi i ω)} := by
  refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le s _)
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop] at hω ⊢
  by_contra hc
  exact hω (combined_mem s hs fun i hi' => by_contra fun h => hc ⟨i, hi', h⟩)

end Combined

/-! ## The margin in the parameters of the resonant normal form -/

section NormalForm

open powerlib.ParametricResonance.NormalForm (nfMatrix)

/-- **The flip margin of the resonant normal form.** Let `σ > 0`, pump frequency `ω > 0`,
`T = 2π/ω`, detuning `Δ = ω/2 − Ω`, `Δ² ≤ |c|² < σ² + Δ²` (stable, real slow-flow eigenvalues),
`w = √(|c|² − Δ²)` (any `w ≥ 0` with `w² = |c|² − Δ²`). Then `μ_c = −e^{(w − σ)T}` is a
multiplier of the monodromy matrix `M` (the other one is `−e^{−(w + σ)T}`, of larger margin),
and its margin is comparable with the distance `δ = σ² + Δ² − |c|²` to the tongue boundary:
`T² e^{−2σT} δ ≤ 1 − |μ_c| ≤ T² δ/(1 − e^{−σT})`. The block averaging setting:
`BlockMargin.block_margin_two_sided`, `BlockMargin.averagingN_margin_expansion`,
`BlockMargin.averagingN_margin`. -/
@[tmio T, powerlib_foundation] theorem nf_flip_margin {σ : ℝ} (hσ : 0 < σ) (Ω : ℝ) {ω : ℝ}
    (hω : 0 < ω) (c : ℂ) (hc : (ω / 2 - Ω) ^ 2 ≤ ‖c‖ ^ 2)
    (hs : ‖c‖ ^ 2 < σ ^ 2 + (ω / 2 - Ω) ^ 2) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ^ 2 = ‖c‖ ^ 2 - (ω / 2 - Ω) ^ 2) {T : ℝ} (hT : T = 2 * Real.pi / ω) :
    (Linear.characteristicMatrix (monodromy (nfMatrix σ Ω ω c) T 0)
        ((-Real.exp ((w - σ) * T) : ℝ) : ℂ)).det = 0 ∧
    T ^ 2 * Real.exp (-(2 * σ * T)) * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2) ≤
      margin ((-Real.exp ((w - σ) * T) : ℝ) : ℂ) ∧
    margin ((-Real.exp ((w - σ) * T) : ℝ) : ℂ) ≤
      T ^ 2 * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2) / (1 - Real.exp (-(σ * T))) := by
  have hd := Precursor.nf_flip_distance σ Ω hω c hw
  obtain ⟨hlo, hhi⟩ := Precursor.nf_flip_distance_bounds hσ Ω hω c hc hs
  have hmono := NormalForm.monodromy_nf σ Ω hω c
  rw [← hT] at hd hlo hhi hmono
  have hT0 : 0 < T := by rw [hT]; positivity
  have hwσ : w < σ := by nlinarith
  have hdet : (monodromy (nfMatrix σ Ω ω c) T 0).det =
      Real.exp ((w - σ) * T) * Real.exp (-(w + σ) * T) := by
    rw [hmono, Matrix.det_neg, Fintype.card_fin, Periodic.det_exp_smul, trace_slowFlowMatrix,
      ← Real.exp_add]
    ring_nf
  have htr : (monodromy (nfMatrix σ Ω ω c) T 0).trace =
      -Real.exp ((w - σ) * T) - Real.exp (-(w + σ) * T) := by
    rw [hdet] at hd; linarith
  have ha1 : Real.exp ((w - σ) * T) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hb0 : 0 < Real.exp (-(w + σ) * T) := Real.exp_pos _
  have hbσ : Real.exp (-(w + σ) * T) ≤ Real.exp (-(σ * T)) := Real.exp_le_exp.2 (by nlinarith)
  have hσ1 : Real.exp (-(σ * T)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hm : margin ((-Real.exp ((w - σ) * T) : ℝ) : ℂ) = 1 - Real.exp ((w - σ) * T) := by
    rw [margin_ofReal, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [hd] at hlo hhi
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · have htrC : (((monodromy (nfMatrix σ Ω ω c) T 0).trace : ℝ) : ℂ) =
        -(Real.exp ((w - σ) * T) : ℂ) - (Real.exp (-(w + σ) * T) : ℂ) := by
      rw [htr]; push_cast; ring
    have hdetC : (((monodromy (nfMatrix σ Ω ω c) T 0).det : ℝ) : ℂ) =
        (Real.exp ((w - σ) * T) : ℂ) * (Real.exp (-(w + σ) * T) : ℂ) := by
      rw [hdet]; push_cast; ring
    have key : ∀ (N : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ),
        (Linear.characteristicMatrix N z).det = z ^ 2 - (N.trace : ℂ) * z + (N.det : ℂ) := by
      intro N z
      simp [Linear.characteristicMatrix, Matrix.det_fin_two, Matrix.trace_fin_two]
      ring
    rw [key, htrC, hdetC]
    push_cast
    ring
  · nlinarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

end NormalForm

/-! ## The periodic covariance at the strobe phase -/

section PeriodicCov

open scoped Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- **The margin in the periodic covariance of the continuous-time system.** For a continuous
`T`-periodic `A` (`T > 0`) with Schur-stable monodromy `M`, a continuous `T`-periodic noise
intensity `Q`, the periodic (pullback) covariance `P̄` of `Stochastic.PeriodicCov.periodicCov`
and a left eigenvector `ℓ ≠ 0`, `ℓᵀ M = μ ℓᵀ`: with the projected one-period noise
`q_T = ℓᵀ G ℓ > 0`, `G = ∫₀ᵀ Φ(T, s) Q(s) Φ(T, s)ᵀ ds`, and `V = ℓᵀ P̄(0) ℓ`,
`(1 − μ²) V = q_T` and `q_T/(2V) ≤ 1 − |μ| ≤ q_T/V`. -/
@[tmio T, powerlib_foundation] theorem periodicCov_margin (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : Continuous Q) (hQper : Periodic Q T)
    {ℓ : Fin n → ℝ} {μ : ℝ} (hℓ0 : ℓ ≠ 0) (hℓ : ℓ ᵥ* monodromy A T 0 = μ • ℓ)
    (hq : 0 < ℓ ⬝ᵥ ((∫ s in (0 : ℝ)..T, transition A T s * Q s * (transition A T s)ᵀ) *ᵥ ℓ)) :
    (1 - μ ^ 2) * (ℓ ⬝ᵥ (Stochastic.PeriodicCov.pullbackCov (transition A) Q 0 *ᵥ ℓ)) =
        ℓ ⬝ᵥ ((∫ s in (0 : ℝ)..T, transition A T s * Q s * (transition A T s)ᵀ) *ᵥ ℓ) ∧
      ℓ ⬝ᵥ ((∫ s in (0 : ℝ)..T, transition A T s * Q s * (transition A T s)ᵀ) *ᵥ ℓ) /
          (2 * (ℓ ⬝ᵥ (Stochastic.PeriodicCov.pullbackCov (transition A) Q 0 *ᵥ ℓ))) ≤
        margin μ ∧
      margin μ ≤
        ℓ ⬝ᵥ ((∫ s in (0 : ℝ)..T, transition A T s * Q s * (transition A T s)ᵀ) *ᵥ ℓ) /
          (ℓ ⬝ᵥ (Stochastic.PeriodicCov.pullbackCov (transition A) Q 0 *ᵥ ℓ)) := by
  obtain ⟨K, β, hβ, hK⟩ := Stochastic.PeriodicCov.exists_decay hA hP hT hρ
  obtain ⟨q, hqb⟩ := Periodic.exists_bound_of_periodic hQ hQper hT
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have hs := Stochastic.PeriodicCov.pullbackCov_strobe hA hQ hΦ hΦ0 hβ hK hqb hT.le 0
  rw [Stochastic.PeriodicCov.pullbackCov_add_period
    (Stochastic.PeriodicCov.transition_shift hA hP hT) hQper] at hs
  simp only [zero_add] at hs
  have hM : monodromy A T 0 = transition A T 0 := by rw [monodromy, zero_add]
  rw [hM] at hℓ hρ
  have hstein := ModeMeter.mode_stein hℓ hs.symm
  have hμ := ModeMeter.abs_lt_one_of_left_eig hρ hℓ0 hℓ
  have hd : 0 < 1 - μ ^ 2 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have hV : 0 < ℓ ⬝ᵥ (Stochastic.PeriodicCov.pullbackCov (transition A) Q 0 *ᵥ ℓ) := by
    rw [← hstein] at hq; exact pos_of_mul_pos_right hq hd.le
  exact ⟨hstein, margin_mem_of_variance hμ hstein hV le_rfl le_rfl⟩

end PeriodicCov

end powerlib.ParametricResonance.Margin
