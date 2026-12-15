import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.RecordClassifierNoise
import theorem.LTI.StartUpForced
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Noise models for the readings of the record classifier

`RecordClassifierNoise.classifyRecord_noise` bounds the probability that white Gaussian sample
noise changes the verdict of `RecordClassifier.classifyRecord` when the four readings of the record
(TR-110 slope, pump estimate `Ω̂`, line frequencies `ν̂₁`, `ν̂₂`) are kept at their clean values.
This module computes the readings FROM THE SAMPLES by estimators (`Readers`), gives concrete
estimators with explicit deterministic deviation bounds, and bounds the probability that the
noisy verdict differs from the clean one, readings included:
* the sampled TR-110 slope `sampledSlope`: the least-squares slope of the logarithms of the
  increments of the sampled peak-to-peak values per period (the record form of TR-110 §3.2,
  `LTI.StartUp.olsSlope` with abscissae `1, …, P`); a perturbation `|e_n| ≤ η` of the samples
  moves it by at most `(8η/a) √(12/(P² − 1))` when the clean increments are at least `a ≥ 8η`;
* the single-line frequency estimator `lineFreq`: `arccos` of the exact sinusoid recurrence
  ratio `lineCos = Σ y_{n+1}(y_n + y_{n+2}) / (2 Σ y_{n+1}²)`, divided by the sampling step; it is
  exact on every sampled sinusoid with `0 ≤ ωh ≤ π` (`lineFreq_sinusoid`), and a perturbation
  `|e_n| ≤ η` moves the ratio by at most `4Mδ(1 + |c|)/D` (`δ = 2Yη + η²`, `D` the clean
  denominator) and the frequency by at most that over `h √(1 − κ²)` when both ratios lie in
  `[−κ, κ]`;
* the verdict: on the event that all samples read by the readers are perturbed by at most `η`,
  the readings move by at most `δ_S`, `δ_Ω`, `δ_ν`; a record decided with these margins keeps its
  verdict, so `P(classifyRecord(noisy) ≠ classifyRecord(clean)) ≤ 3 e^{−η_s²/(2v)} +
  |J| e^{−Mη_h²/v} + |W| e^{−η²/(2v)}` (`classifyRecord_noise_readings`).

Model boundary.
* Record `y + e` with `e_n ~ N(0, v)`, `v ≠ 0`, independent on the window of the spectral tests
  (aligned rectangular window `M = 2LN`, tested bins `2j + 1 < N`: the setting of
  `classifyRecord_noise`); the readers read the samples on a finite index set `W` and satisfy a
  deterministic deviation bound there (any estimator: the bounds above are two instances). The
  clean record is arbitrary; the bound is nontrivial when it is decided with the stated margins.
* The accuracy of the clean readings themselves (bias of the estimator against the true pump or
  line frequency, e.g. a second line or a harmonic in the record of `lineFreq`) is the content of
  the hypotheses `|Ω̂ − Ω| ≤ δ_Ω`, `|ν̂ − ν| ≤ δ_ν` of `RecordClassifier`, not of this module; only
  the effect of the sample noise on the readings is bounded here. The union bound over `W` is
  crude (it ignores the averaging of the estimators).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.2 (start-up slope
method: least-squares slope of the log peak-to-peak increments), §3.4–§3.5 (frequency estimation
from noisy measurements); ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026)
(estimation of oscillation frequencies from records); S. M. Kay, "Fundamentals of Statistical
Signal Processing, Vol. I" (1993) §13 (frequency estimation), P. Stoica, R. Moses, "Spectral
Analysis of Signals" (2005) §4 (line-spectra recurrences).

Results.
* `abs_sup'_add_sub_le`, `abs_samplePP_add_sub_le`, `abs_log_sub_log_le`, `olsSlope_add`,
  `abs_sampledSlope_add_sub_le` — the sampled slope and its deviation bound.
* `lineCos_sinusoid`, `lineFreq_sinusoid` (exactness), `abs_lineCos_add_sub_le`,
  `abs_arccos_sub_le`, `abs_lineFreq_add_sub_le` — the frequency estimator and its deviation bound.
* `prob_exists_abs_gt_le` (`P(∃ n ∈ W, |e_n| > η) ≤ |W| e^{−η²/(2v)}`),
  `prob_reading_dev_le` — the probability that a reader moves by more than its deviation bound.
* `classify_eq_of_abs_sub_le`, `lock_eq_of_readings`, `pairTest_eq_of_readings` — the
  reading-based stages keep their verdicts within the margins.
* `classifyRecord_noise_readings` — the verdict of a record whose readings are computed from the
  noisy samples.

Corrections.
* `RecordClassifierNoise` (readings unmodelled, "their sensitivity to noise is not bounded"):
  with the sampled TR-110 slope and the recurrence frequency estimator, or any reader with a
  deterministic deviation bound, the noise sensitivity of the readings and of the whole verdict is
  bounded by `classifyRecord_noise_readings`.
-/

noncomputable section

namespace powerlib.ParametricResonance.RecordClassifier

open MeasureTheory ProbabilityTheory
open scoped NNReal
open powerlib.LTI.StartUp (olsSlope classify spread_Icc olsSlope_sq_le)
open powerlib.ParametricResonance.Ringdown (strobeSlack classifyStrobe classifyStrobe_add_eq
  classifyStrobe_eq_parametric_iff classifyStrobe_of_not)
open powerlib.ParametricResonance.HalfFrequencyTolerance (Passes tol)
open powerlib.Stochastic.LineDetection (prob_abs_gt_le)

/-! ## The sampled TR-110 slope -/

/-- The sample indices `iN, …, (i + 1)N` of period `i` form a nonempty set. -/
@[tmio T, powerlib_foundation] private theorem period_nonempty (N i : ℕ) :
    (Finset.Icc (i * N) ((i + 1) * N)).Nonempty :=
  Finset.nonempty_Icc.2 (Nat.mul_le_mul_right N (Nat.le_succ i))

/-- **Sampled peak-to-peak value of period `i`**: the largest minus the smallest of the samples
`y_{iN}, …, y_{(i+1)N}`. -/
def samplePP (N : ℕ) (y : ℤ → ℝ) (i : ℕ) : ℝ :=
  (Finset.Icc (i * N) ((i + 1) * N)).sup' (period_nonempty N i) (fun n : ℕ => y n) -
    (Finset.Icc (i * N) ((i + 1) * N)).inf' (period_nonempty N i) (fun n : ℕ => y n)

/-- **Sampled TR-110 slope**: the least-squares slope, over the periods `i = 1, …, P`, of
`ln(X_i − X_{i−1})` with the sampled peak-to-peak values `X_i` (TR-110 §3.2 on samples). -/
def sampledSlope (N P : ℕ) (y : ℤ → ℝ) : ℝ :=
  olsSlope (Finset.Icc 1 P) (fun i : ℕ => (i : ℝ))
    (fun i : ℕ => Real.log (samplePP N y i - samplePP N y (i - 1)))

/-- A perturbation bounded by `η` moves a finite maximum by at most `η`. -/
@[tmio T, powerlib_foundation] theorem abs_sup'_add_sub_le {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (f g : ι → ℝ) {η : ℝ} (hg : ∀ i ∈ s, |g i| ≤ η) :
    |s.sup' hs (fun i => f i + g i) - s.sup' hs f| ≤ η := by
  rw [abs_le]
  constructor
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hs f
    have h1 := Finset.le_sup' (fun i => f i + g i) hi
    have h2 := (abs_le.1 (hg i hi)).1
    linarith
  · have : s.sup' hs (fun i => f i + g i) ≤ s.sup' hs f + η := by
      refine Finset.sup'_le hs _ fun i hi => ?_
      have := Finset.le_sup' f hi
      have := (abs_le.1 (hg i hi)).2
      linarith
    linarith

/-- A perturbation bounded by `η` moves a sampled peak-to-peak value by at most `2η`. -/
@[tmio T, powerlib_foundation] theorem abs_samplePP_add_sub_le (N : ℕ) (y e : ℤ → ℝ) (i : ℕ)
    {η : ℝ} (he : ∀ n : ℕ, n ≤ (i + 1) * N → |e n| ≤ η) :
    |samplePP N (fun n => y n + e n) i - samplePP N y i| ≤ 2 * η := by
  have hs := period_nonempty N i
  have hg : ∀ n ∈ Finset.Icc (i * N) ((i + 1) * N), |e n| ≤ η :=
    fun n hn => he n (Finset.mem_Icc.1 hn).2
  have h1 := abs_sup'_add_sub_le hs (fun n : ℕ => y n) (fun n : ℕ => e n) hg
  have h2 : |(Finset.Icc (i * N) ((i + 1) * N)).inf' hs (fun n : ℕ => y n + e n) -
      (Finset.Icc (i * N) ((i + 1) * N)).inf' hs (fun n : ℕ => y n)| ≤ η := by
    rw [abs_le]
    constructor
    · have : (Finset.Icc (i * N) ((i + 1) * N)).inf' hs (fun n : ℕ => y n) - η ≤
          (Finset.Icc (i * N) ((i + 1) * N)).inf' hs (fun n : ℕ => y n + e n) := by
        refine Finset.le_inf' hs _ fun n hn => ?_
        have := Finset.inf'_le (fun n : ℕ => y n) hn
        have := (abs_le.1 (hg n hn)).1
        linarith
      linarith
    · obtain ⟨n, hn, hfn⟩ := Finset.exists_mem_eq_inf' hs (fun n : ℕ => y n)
      have := Finset.inf'_le (fun n : ℕ => y n + e n) hn
      have := (abs_le.1 (hg n hn)).2
      linarith
  rw [samplePP, samplePP]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `|ln x − ln y| ≤ |x − y|/a` for `x, y ≥ a > 0`. -/
@[tmio T, powerlib_foundation] theorem abs_log_sub_log_le {x y a : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (hy : a ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / a := by
  have hx0 : 0 < x := ha.trans_le hx
  have hy0 : 0 < y := ha.trans_le hy
  have key : ∀ {u w : ℝ}, 0 < u → a ≤ w → Real.log u - Real.log w ≤ |u - w| / a := by
    intro u w hu hw
    have hw0 : 0 < w := ha.trans_le hw
    rw [← Real.log_div hu.ne' hw0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu hw0)).trans ?_
    rw [div_sub_one hw0.ne']
    calc (u - w) / w ≤ |u - w| / w := div_le_div_of_nonneg_right (le_abs_self _) hw0.le
      _ ≤ |u - w| / a := div_le_div_of_nonneg_left (abs_nonneg _) ha hw
  rw [abs_le]
  constructor
  · have := key hy0 hx
    rw [abs_sub_comm] at this
    linarith
  · exact key hx0 hy

/-- The least-squares slope is additive in the data. -/
@[tmio T, powerlib_foundation] theorem olsSlope_add {ι : Type*} (s : Finset ι) (u z η : ι → ℝ) :
    olsSlope s u (fun i => z i + η i) = olsSlope s u z + olsSlope s u η := by
  rw [olsSlope, olsSlope, olsSlope, ← add_div, Finset.expect_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Deviation of the sampled TR-110 slope.** Clean increments `X_i − X_{i−1} ≥ a` for
`i = 1, …, P` (`P ≥ 2`), a perturbation `|e_n| ≤ η` of the samples `0, …, (P + 1)N` with
`8η ≤ a`: the sampled slope moves by at most `(8η/a) √(12/(P² − 1))`. -/
@[tmio T, powerlib_foundation] theorem abs_sampledSlope_add_sub_le {N P : ℕ} (hP : 2 ≤ P)
    {y e : ℤ → ℝ} {a η : ℝ} (ha : 0 < a) (hinc : ∀ i ∈ Finset.Icc 1 P,
      a ≤ samplePP N y i - samplePP N y (i - 1))
    (he : ∀ n : ℕ, n ≤ (P + 1) * N → |e n| ≤ η) (hηa : 8 * η ≤ a) :
    |sampledSlope N P (fun n => y n + e n) - sampledSlope N P y| ≤
      8 * η / a * √(12 / ((P : ℝ) ^ 2 - 1)) := by
  set z : ℕ → ℝ := fun i => Real.log (samplePP N y i - samplePP N y (i - 1))
  set z' : ℕ → ℝ := fun i =>
    Real.log (samplePP N (fun n => y n + e n) i - samplePP N (fun n => y n + e n) (i - 1))
  have hη : 0 ≤ η := (abs_nonneg _).trans (he 0 (Nat.zero_le _))
  have hdz : ∀ i ∈ Finset.Icc 1 P, -(8 * η / a) ≤ z' i - z i ∧ z' i - z i ≤ 8 * η / a := by
    intro i hi
    have hiP := (Finset.mem_Icc.1 hi).2
    have he1 : ∀ n : ℕ, n ≤ (i + 1) * N → |e n| ≤ η := fun n hn =>
      he n (hn.trans (Nat.mul_le_mul_right N (by omega)))
    have he0 : ∀ n : ℕ, n ≤ (i - 1 + 1) * N → |e n| ≤ η := fun n hn =>
      he n (hn.trans (Nat.mul_le_mul_right N (by omega)))
    have h1 := abs_le.1 (abs_samplePP_add_sub_le N y e i he1)
    have h0 := abs_le.1 (abs_samplePP_add_sub_le N y e (i - 1) he0)
    have hc := hinc i hi
    have hd : |(samplePP N (fun n => y n + e n) i - samplePP N (fun n => y n + e n) (i - 1)) -
        (samplePP N y i - samplePP N y (i - 1))| ≤ 4 * η := by
      rw [abs_le]; constructor <;> linarith
    have hlog := abs_log_sub_log_le (a := a / 2) (by positivity)
      (show a / 2 ≤ samplePP N (fun n => y n + e n) i -
        samplePP N (fun n => y n + e n) (i - 1) by linarith [(abs_le.1 hd).1])
      (show a / 2 ≤ samplePP N y i - samplePP N y (i - 1) by linarith)
    have : |z' i - z i| ≤ 8 * η / a := by
      refine hlog.trans ?_
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith
    exact abs_le.1 this
  have hsplit : sampledSlope N P (fun n => y n + e n) =
      sampledSlope N P y +
        olsSlope (Finset.Icc 1 P) (fun i : ℕ => (i : ℝ)) (fun i => z' i - z i) := by
    rw [sampledSlope, sampledSlope, ← olsSlope_add]
    congr 1
    funext i
    simp only [z, z']
    ring
  have hV := spread_Icc P
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hVpos : 0 < (P : ℝ) * ((P : ℝ) ^ 2 - 1) / 12 := by
    have : 0 < (P : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hsq := olsSlope_sq_le (s := Finset.Icc 1 P) (u := fun i : ℕ => (i : ℝ))
    (η := fun i => z' i - z i) hdz (by rw [hV]; exact hVpos)
  rw [hV, Nat.card_Icc, Nat.add_sub_cancel] at hsq
  rw [hsplit, add_sub_cancel_left]
  have hP1 : 0 < (P : ℝ) ^ 2 - 1 := by nlinarith
  have hbound : (P : ℝ) * ((8 * η / a - -(8 * η / a)) / 2) ^ 2 / ((P : ℝ) * ((P : ℝ) ^ 2 - 1) / 12)
      = (8 * η / a) ^ 2 * (12 / ((P : ℝ) ^ 2 - 1)) := by
    field_simp
    ring
  rw [hbound] at hsq
  rw [← Real.sqrt_sq_eq_abs]
  calc √(olsSlope (Finset.Icc 1 P) (fun i : ℕ => (i : ℝ)) (fun i => z' i - z i) ^ 2)
      ≤ √((8 * η / a) ^ 2 * (12 / ((P : ℝ) ^ 2 - 1))) := Real.sqrt_le_sqrt hsq
    _ = 8 * η / a * √(12 / ((P : ℝ) ^ 2 - 1)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-! ## The single-line frequency estimator -/

/-- **Recurrence ratio of a single line**: `Σ_{n<M} y_{n+1}(y_n + y_{n+2}) / (2 Σ_{n<M} y_{n+1}²)`;
a sampled sinusoid `A cos(θn + φ)` satisfies `y_n + y_{n+2} = 2 cos θ · y_{n+1}`. -/
def lineCos (M : ℕ) (y : ℤ → ℝ) : ℝ :=
  (∑ n ∈ Finset.range M, y (n + 1) * (y n + y (n + 2))) /
    (2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2)

/-- **Single-line frequency estimator** (rad/s, sampling step `h`): `arccos(lineCos M y)/h`. -/
def lineFreq (h : ℝ) (M : ℕ) (y : ℤ → ℝ) : ℝ := Real.arccos (lineCos M y) / h

/-- **Exactness of the recurrence ratio** on every sampled sinusoid with nonzero energy. -/
@[tmio T, powerlib_foundation] theorem lineCos_sinusoid {M : ℕ} {y : ℤ → ℝ} {A θ φ : ℝ}
    (hy : ∀ n : ℤ, y n = A * Real.cos (θ * n + φ))
    (hD : ∑ n ∈ Finset.range M, y (n + 1) ^ 2 ≠ 0) : lineCos M y = Real.cos θ := by
  have hrec : ∀ n : ℕ, y (n + 1) * (y n + y (n + 2)) = 2 * Real.cos θ * y (n + 1) ^ 2 := by
    intro n
    rw [hy n, hy (n + 1), hy (n + 2)]
    have e1 : θ * ((n : ℤ) : ℝ) + φ = (θ * (((n : ℤ) + 1 : ℤ) : ℝ) + φ) - θ := by push_cast; ring
    have e2 : θ * (((n : ℤ) + 2 : ℤ) : ℝ) + φ = (θ * (((n : ℤ) + 1 : ℤ) : ℝ) + φ) + θ := by
      push_cast; ring
    rw [e1, e2]
    generalize θ * (((n : ℤ) + 1 : ℤ) : ℝ) + φ = x
    rw [Real.cos_sub, Real.cos_add]
    ring
  rw [lineCos, Finset.sum_congr rfl fun n _ => hrec n, ← Finset.mul_sum]
  field_simp

/-- **Exactness of the frequency estimator.** Samples `y_n = A cos(ωhn + φ)` with `h > 0`,
`0 ≤ ωh ≤ π` and nonzero energy: `lineFreq h M y = ω`. -/
@[tmio T, powerlib_foundation] theorem lineFreq_sinusoid {M : ℕ} {y : ℤ → ℝ} {A ω h φ : ℝ}
    (hh : 0 < h) (h0 : 0 ≤ ω * h) (hπ : ω * h ≤ Real.pi)
    (hy : ∀ n : ℤ, y n = A * Real.cos (ω * h * n + φ))
    (hD : ∑ n ∈ Finset.range M, y (n + 1) ^ 2 ≠ 0) : lineFreq h M y = ω := by
  rw [lineFreq, lineCos_sinusoid hy hD, Real.arccos_cos h0 hπ]
  field_simp

/-- **Deviation of the recurrence ratio.** Clean samples `|y_n| ≤ Y` and perturbations
`|e_n| ≤ η` for `n ≤ M + 1`, `δ = 2Yη + η²`, clean denominator `D = 2 Σ y_{n+1}² > 0` with
`4Mδ ≤ D`: `|lineCos(y + e) − lineCos(y)| ≤ 4Mδ(1 + |lineCos y|)/D`. -/
@[tmio T, powerlib_foundation] theorem abs_lineCos_add_sub_le {M : ℕ} {y e : ℤ → ℝ} {Y η : ℝ}
    (hy : ∀ n : ℕ, n ≤ M + 1 → |y n| ≤ Y) (he : ∀ n : ℕ, n ≤ M + 1 → |e n| ≤ η)
    (hD : 0 < 2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2)
    (hδ : 4 * M * (2 * Y * η + η ^ 2) ≤ 2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) :
    |lineCos M (fun n => y n + e n) - lineCos M y| ≤
      4 * M * (2 * Y * η + η ^ 2) * (1 + |lineCos M y|) /
        (2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) := by
  set δ := 2 * Y * η + η ^ 2 with hδdef
  set D := 2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2 with hDdef
  set D' := 2 * ∑ n ∈ Finset.range M, (y (n + 1) + e (n + 1)) ^ 2 with hD'def
  set A := ∑ n ∈ Finset.range M, y (n + 1) * (y n + y (n + 2)) with hAdef
  set A' := ∑ n ∈ Finset.range M, (y (n + 1) + e (n + 1)) * ((y n + e n) + (y (n + 2) + e (n + 2)))
    with hA'def
  have hη : 0 ≤ η := (abs_nonneg _).trans (he 0 (Nat.zero_le _))
  have hY : 0 ≤ Y := (abs_nonneg _).trans (hy 0 (Nat.zero_le _))
  have amul : ∀ {a b U V : ℝ}, |a| ≤ U → |b| ≤ V → |a * b| ≤ U * V := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hterm : ∀ n ∈ Finset.range M,
      |(y (n + 1) + e (n + 1)) * ((y n + e n) + (y (n + 2) + e (n + 2))) -
        y (n + 1) * (y n + y (n + 2))| ≤ 2 * δ ∧
      |2 * (y (n + 1) + e (n + 1)) ^ 2 - 2 * y (n + 1) ^ 2| ≤ 2 * δ := by
    intro n hn
    have hn' := Finset.mem_range.1 hn
    have y0 := hy n (by omega)
    have y1 : |y ((n + 1 : ℕ) : ℤ)| ≤ Y := hy (n + 1) (by omega)
    have y2 : |y ((n + 2 : ℕ) : ℤ)| ≤ Y := hy (n + 2) (by omega)
    have e0 := he n (by omega)
    have e1 : |e ((n + 1 : ℕ) : ℤ)| ≤ η := he (n + 1) (by omega)
    have e2 : |e ((n + 2 : ℕ) : ℤ)| ≤ η := he (n + 2) (by omega)
    push_cast at y1 y2 e1 e2
    have b1 := abs_le.1 (amul e1 y0)
    have b2 := abs_le.1 (amul e1 y2)
    have b3 := abs_le.1 (amul y1 e0)
    have b4 := abs_le.1 (amul y1 e2)
    have b5 := abs_le.1 (amul e1 e0)
    have b6 := abs_le.1 (amul e1 e2)
    have b7 := abs_le.1 (amul y1 e1)
    have b8 := abs_le.1 (amul e1 e1)
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  have hsum : ∀ (f g : ℕ → ℝ), (∀ n ∈ Finset.range M, |f n - g n| ≤ 2 * δ) →
      |∑ n ∈ Finset.range M, f n - ∑ n ∈ Finset.range M, g n| ≤ M * (2 * δ) := by
    intro f g hfg
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hfg).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hA : |A' - A| ≤ M * (2 * δ) := hsum _ _ fun n hn => (hterm n hn).1
  have hDD : |D' - D| ≤ M * (2 * δ) := by
    rw [hD'def, hDdef, Finset.mul_sum, Finset.mul_sum]
    exact hsum _ _ fun n hn => (hterm n hn).2
  have hD'pos : D / 2 ≤ D' := by
    have := (abs_le.1 hDD).1
    have : (M : ℝ) * (2 * δ) ≤ D / 2 := by linarith
    linarith
  have hD'0 : 0 < D' := by linarith
  have hc : lineCos M y = A / D := rfl
  have hc' : lineCos M (fun n => y n + e n) = A' / D' := by
    simp only [lineCos, hA'def, hD'def]
  rw [hc', hc]
  have key : A' / D' - A / D = ((A' - A) - (A / D) * (D' - D)) / D' := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hD'0, div_le_div_iff₀ hD'0 hD]
  have h1 : |(A' - A) - (A / D) * (D' - D)| ≤ M * (2 * δ) * (1 + |A / D|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hDD (abs_nonneg (A / D))
    nlinarith
  have hM0 : 0 ≤ (M : ℝ) * (2 * δ) * (1 + |A / D|) := by positivity
  calc |(A' - A) - (A / D) * (D' - D)| * D ≤ M * (2 * δ) * (1 + |A / D|) * D :=
        mul_le_mul_of_nonneg_right h1 hD.le
    _ ≤ 4 * M * δ * (1 + |A / D|) * D' := by nlinarith

/-- **`arccos` is Lipschitz away from `±1`**: `|arccos a − arccos b| ≤ |a − b|/√(1 − κ²)` for
`|a|, |b| ≤ κ < 1`. -/
@[tmio T, powerlib_foundation] theorem abs_arccos_sub_le {a b κ : ℝ} (hκ : κ < 1) (ha : |a| ≤ κ)
    (hb : |b| ≤ κ) : |Real.arccos a - Real.arccos b| ≤ |a - b| / √(1 - κ ^ 2) := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans ha
  have hpos : 0 < 1 - κ ^ 2 := by nlinarith
  have hs : ∀ x ∈ Set.Icc (-κ) κ, HasDerivWithinAt Real.arccos (-(1 / √(1 - x ^ 2)))
      (Set.Icc (-κ) κ) x := by
    intro x hx
    exact (Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Icc (-κ) κ, ‖-(1 / √(1 - x ^ 2))‖ ≤ 1 / √(1 - κ ^ 2) := by
    intro x hx
    have hx2 : x ^ 2 ≤ κ ^ 2 := sq_le_sq' hx.1 hx.2
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hpos) (Real.sqrt_le_sqrt (by linarith))
  have h := (convex_Icc (-κ) κ).norm_image_sub_le_of_norm_hasDerivWithin_le hs hbd
    (abs_le.1 hb) (abs_le.1 ha)
  simp only [Real.norm_eq_abs] at h
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  exact h

/-- **Deviation of the frequency estimator.** Under the hypotheses of `abs_lineCos_add_sub_le`,
with `B = 4Mδ(1 + |c|)/D` the bound there and `|c| + B ≤ κ < 1` (`c = lineCos M y`), step `h > 0`:
`|lineFreq h M (y + e) − lineFreq h M y| ≤ B / (h √(1 − κ²))`. -/
@[tmio T, powerlib_foundation] theorem abs_lineFreq_add_sub_le {M : ℕ} {y e : ℤ → ℝ}
    {Y η h κ : ℝ} (hh : 0 < h) (hy : ∀ n : ℕ, n ≤ M + 1 → |y n| ≤ Y)
    (he : ∀ n : ℕ, n ≤ M + 1 → |e n| ≤ η) (hD : 0 < 2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2)
    (hδ : 4 * M * (2 * Y * η + η ^ 2) ≤ 2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) (hκ : κ < 1)
    (hcκ : |lineCos M y| + 4 * M * (2 * Y * η + η ^ 2) * (1 + |lineCos M y|) /
      (2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) ≤ κ) :
    |lineFreq h M (fun n => y n + e n) - lineFreq h M y| ≤
      4 * M * (2 * Y * η + η ^ 2) * (1 + |lineCos M y|) /
        (2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) / (h * √(1 - κ ^ 2)) := by
  have hc := abs_lineCos_add_sub_le hy he hD hδ
  have hc' : |lineCos M (fun n => y n + e n)| ≤ κ := by
    have := abs_sub_abs_le_abs_sub (lineCos M (fun n => y n + e n)) (lineCos M y)
    linarith
  have hcy : |lineCos M y| ≤ κ := by
    have : 0 ≤ 4 * M * (2 * Y * η + η ^ 2) * (1 + |lineCos M y|) /
        (2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) := (abs_nonneg _).trans hc
    linarith
  have ha := abs_arccos_sub_le hκ hc' hcy
  rw [lineFreq, lineFreq, ← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have hsq : 0 < √(1 - κ ^ 2) := Real.sqrt_pos.2 (by
    have : 0 ≤ κ := (abs_nonneg _).trans hcy
    nlinarith)
  calc |Real.arccos (lineCos M fun n => y n + e n) - Real.arccos (lineCos M y)|
      ≤ |lineCos M (fun n => y n + e n) - lineCos M y| / √(1 - κ ^ 2) := ha
    _ ≤ 4 * M * (2 * Y * η + η ^ 2) * (1 + |lineCos M y|) /
        (2 * ∑ n ∈ Finset.range M, y (n + 1) ^ 2) / √(1 - κ ^ 2) :=
        div_le_div_of_nonneg_right hc hsq.le
    _ = _ := by field_simp

/-! ## Readings computed from the samples -/

/-- **Readers**: the estimators that compute the four readings of a record from its samples. -/
structure Readers where
  /-- TR-110 slope reader (e.g. `sampledSlope N P`) -/
  slope : (ℤ → ℝ) → ℝ
  /-- pump-frequency reader -/
  Ωh : (ℤ → ℝ) → ℝ
  /-- reader of the strongest line (e.g. `lineFreq h M'` on a sub-record) -/
  ν₁ : (ℤ → ℝ) → ℝ
  /-- reader of the second line -/
  ν₂ : (ℤ → ℝ) → ℝ

/-- The record of the samples `y` with the readings computed by `rd`. -/
def Readers.read (rd : Readers) (N M : ℕ) (y : ℤ → ℝ) : Record :=
  ⟨N, M, y, rd.slope y, rd.Ωh y, rd.ν₁ y, rd.ν₂ y⟩

/-- **Slack of the pair test**: the smallest distance of the six quantities compared by
`pairTest` to their thresholds. -/
def pairSlack (τc Ωh ν₁ ν₂ : ℝ) : ℝ :=
  min |(|ν₁ + ν₂ - Ωh|) - τc| (min |ν₁ - τc| (min |ν₁ - (Ωh - τc)|
    (min |ν₂ - τc| (min |ν₂ - (Ωh - τc)| |(|ν₁ - Ωh / 2|) - τc|))))

/-- A quantity that moves by at most `δ` and is farther than `δ` from a threshold stays on its
side. -/
@[tmio T, powerlib_foundation] private theorem side_of_margin {x x' t δ : ℝ} (h : |x' - x| ≤ δ)
    (hm : δ < |x - t|) : (x' ≤ t ↔ x ≤ t) ∧ (x' < t ↔ x < t) := by
  have h1 := abs_le.1 h
  rcases le_or_gt x t with hx | hx
  · rw [abs_of_nonpos (by linarith)] at hm
    exact ⟨⟨fun _ => hx, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · rw [abs_of_pos (by linarith)] at hm
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
      ⟨fun h' => by linarith, fun h' => by linarith⟩⟩

/-- **TR-110 verdict within the slope margin**: `|S' − S| ≤ δ < |S ∓ ε|` gives
`classify ε S' = classify ε S`. -/
@[tmio T, powerlib_foundation] theorem classify_eq_of_abs_sub_le {ε S S' δ : ℝ}
    (h : |S' - S| ≤ δ) (h1 : δ < |S - ε|) (h2 : δ < |S + ε|) : classify ε S' = classify ε S := by
  have a1 := (side_of_margin h h1).1
  have a2 := (side_of_margin h (show δ < |S - -ε| by rwa [sub_neg_eq_add])).2
  unfold classify
  have b1 : (ε < S' ↔ ε < S) := by rw [← not_le, ← not_le, a1]
  simp only [b1, a2]

/-- **Locking stage within the reading margins**: readings `|Ω̂' − Ω̂| ≤ δ_Ω`, `|ν̂₁' − ν̂₁| ≤ δ_ν`
and every tested offset farther than `tol j δ_ν δ_Ω` from `τℓ`: the lock verdict is unchanged. -/
@[tmio T, powerlib_foundation] theorem lock_eq_of_readings {c : Settings} {R R' : Record}
    {δν δΩ : ℝ} (hΩ : |R'.Ωh - R.Ωh| ≤ δΩ) (hν : |R'.ν₁ - R.ν₁| ≤ δν)
    (hm : ∀ j ∈ c.J, tol j δν δΩ < |(|R.ν₁ - (j + 1 / 2) * R.Ωh|) - c.τℓ|) :
    lock c R' = lock c R := by
  have hj : ∀ j ∈ c.J, (Passes j R'.Ωh R'.ν₁ c.τℓ ↔ Passes j R.Ωh R.ν₁ c.τℓ) := by
    intro j hj
    have hk : (0 : ℝ) ≤ j + 1 / 2 := by positivity
    have hoff : |(|R'.ν₁ - (j + 1 / 2) * R'.Ωh|) - (|R.ν₁ - (j + 1 / 2) * R.Ωh|)| ≤
        tol j δν δΩ := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      have e : R'.ν₁ - (j + 1 / 2) * R'.Ωh - (R.ν₁ - (j + 1 / 2) * R.Ωh) =
          (R'.ν₁ - R.ν₁) - (j + 1 / 2) * (R'.Ωh - R.Ωh) := by ring
      rw [e, tol]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hk]
      have := mul_le_mul_of_nonneg_left hΩ hk
      linarith
    exact (side_of_margin hoff (hm j hj)).1
  unfold lock
  exact decide_eq_decide.2 ⟨fun ⟨j, hj', h⟩ => ⟨j, hj', (hj j hj').1 h⟩,
    fun ⟨j, hj', h⟩ => ⟨j, hj', (hj j hj').2 h⟩⟩

/-- **Pair stage within the reading margins**: readings within `δ_Ω`, `δ_ν` and
`2δ_ν + δ_Ω < pairSlack`: the pair verdict is unchanged. -/
@[tmio T, powerlib_foundation] theorem pairTest_eq_of_readings {c : Settings} {R R' : Record}
    {δν δΩ : ℝ} (hΩ : |R'.Ωh - R.Ωh| ≤ δΩ) (hν₁ : |R'.ν₁ - R.ν₁| ≤ δν)
    (hν₂ : |R'.ν₂ - R.ν₂| ≤ δν) (hm : 2 * δν + δΩ < pairSlack c.τc R.Ωh R.ν₁ R.ν₂) :
    pairTest c R' = pairTest c R := by
  have hδν : 0 ≤ δν := (abs_nonneg _).trans hν₁
  have hδΩ : 0 ≤ δΩ := (abs_nonneg _).trans hΩ
  have a1 := abs_le.1 hΩ
  have a2 := abs_le.1 hν₁
  have a3 := abs_le.1 hν₂
  simp only [pairSlack, lt_min_iff] at hm
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  have mv : ∀ {x x' : ℝ} (d : ℝ), -d ≤ x' - x → x' - x ≤ d → d ≤ 2 * δν + δΩ →
      |x' - x| ≤ 2 * δν + δΩ := fun d h1 h2 h3 => abs_le.2 ⟨by linarith, by linarith⟩
  have s1 := (side_of_margin (x := |R.ν₁ + R.ν₂ - R.Ωh|) (x' := |R'.ν₁ + R'.ν₂ - R'.Ωh|)
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (mv (2 * δν + δΩ)
      (by linarith) (by linarith) le_rfl)) m1).1
  have s2 := (side_of_margin (x := R.ν₁) (x' := R'.ν₁) (mv δν (by linarith) (by linarith)
    (by linarith)) m2).2
  have s3 := (side_of_margin (x := R.ν₁ - (R.Ωh - c.τc)) (x' := R'.ν₁ - (R'.Ωh - c.τc)) (t := 0)
    (mv (δν + δΩ) (by linarith) (by linarith) (by linarith)) (by rwa [sub_zero])).2
  have s4 := (side_of_margin (x := R.ν₂) (x' := R'.ν₂) (mv δν (by linarith) (by linarith)
    (by linarith)) m4).2
  have s5 := (side_of_margin (x := R.ν₂ - (R.Ωh - c.τc)) (x' := R'.ν₂ - (R'.Ωh - c.τc)) (t := 0)
    (mv (δν + δΩ) (by linarith) (by linarith) (by linarith)) (by rwa [sub_zero])).2
  have s6 := (side_of_margin (x := |R.ν₁ - R.Ωh / 2|) (x' := |R'.ν₁ - R'.Ωh / 2|)
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (mv (δν + δΩ / 2)
      (by linarith) (by linarith) (by linarith))) m6).2
  have t2 : c.τc < R'.ν₁ ↔ c.τc < R.ν₁ := by rw [← not_le, ← not_le, (side_of_margin
    (x := R.ν₁) (x' := R'.ν₁) (mv δν (by linarith) (by linarith) (by linarith)) m2).1]
  have t4 : c.τc < R'.ν₂ ↔ c.τc < R.ν₂ := by rw [← not_le, ← not_le, (side_of_margin
    (x := R.ν₂) (x' := R'.ν₂) (mv δν (by linarith) (by linarith) (by linarith)) m4).1]
  have t6 : c.τc < |R'.ν₁ - R'.Ωh / 2| ↔ c.τc < |R.ν₁ - R.Ωh / 2| := by
    rw [← not_le, ← not_le, (side_of_margin (x := |R.ν₁ - R.Ωh / 2|)
      (x' := |R'.ν₁ - R'.Ωh / 2|) ((abs_abs_sub_abs_le_abs_sub _ _).trans (mv (δν + δΩ / 2)
        (by linarith) (by linarith) (by linarith))) m6).1]
  have t3 : R'.ν₁ < R'.Ωh - c.τc ↔ R.ν₁ < R.Ωh - c.τc := by
    rw [← sub_neg, ← sub_neg (a := R.ν₁)]; exact s3
  have t5 : R'.ν₂ < R'.Ωh - c.τc ↔ R.ν₂ < R.Ωh - c.τc := by
    rw [← sub_neg, ← sub_neg (a := R.ν₂)]; exact s5
  unfold pairTest
  exact decide_eq_decide.2 (by rw [s1, t2, t3, t4, t5, t6])

/-- **The verdict of the procedure from the stage verdicts.** If the stroboscopic stage on the
samples of `R'` with the slope of `R` agrees with that of `R`, and the slope verdict, the
half-line and lock stages (where the stroboscopic verdict is "parametric") and the pair stage
(where it is not) agree, then `classifyRecord c R' = classifyRecord c R`. -/
@[tmio T, powerlib_foundation] theorem classifyRecord_eq_of_readings {c : Settings}
    {R R' : Record} (hs : strobe c { R' with slope := R.slope } = strobe c R)
    (hS : strobe c R ≠ .parametric → classify c.ε R'.slope = classify c.ε R.slope)
    (hh : strobe c R = .parametric → halfLine c R' = halfLine c R)
    (hl : strobe c R = .parametric → lock c R' = lock c R)
    (hp : strobe c R ≠ .parametric → pairTest c R' = pairTest c R) :
    classifyRecord c R' = classifyRecord c R := by
  have hs' : strobe c R' = strobe c R := by
    by_cases ht : R'.y ((c.k + 1) * R'.N) * R'.y (c.k * R'.N) < 0 ∧
        |R'.y ((c.k + 1) * R'.N) ^ 2 - R'.y (c.k * R'.N) * R'.y ((c.k + 2) * R'.N)| ≤
          c.τ * R'.y ((c.k + 1) * R'.N) ^ 2
    · have h1 : strobe c R' = .parametric := by
        rw [strobe, classifyStrobe_eq_parametric_iff]; exact ht
      have h2 : strobe c { R' with slope := R.slope } = .parametric := by
        rw [strobe, classifyStrobe_eq_parametric_iff]; exact ht
      rw [h1, ← hs, h2]
    · have h1 : strobe c R' = Ringdown.Verdict.ofStartUp (classify c.ε R'.slope) :=
        classifyStrobe_of_not ht
      have h2 : strobe c { R' with slope := R.slope } =
          Ringdown.Verdict.ofStartUp (classify c.ε R.slope) := classifyStrobe_of_not ht
      have hne : strobe c R ≠ .parametric := by
        rw [← hs, h2]; exact Ringdown.Verdict.ofStartUp_ne_parametric _
      rw [h1, hS hne, ← h2, hs]
  unfold classifyRecord
  rw [hs']
  by_cases h : strobe c R = .parametric
  · simp only [h, ↓reduceIte, hh h, hl h]
  · simp only [h, ↓reduceIte, hp h]

section Noise

variable {S : Type*} {mS : MeasurableSpace S} {P : Measure S}

/-- **Union bound for the largest sample error**: `e_n ~ N(0, v)` for `n ∈ W`:
`P(∃ n ∈ W, |e_n| > η) ≤ |W| e^{−η²/(2v)}`. -/
@[tmio T, powerlib_foundation] theorem prob_exists_abs_gt_le {ι : Type*} {e : ι → S → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (W : Finset ι) (hlaw : ∀ n ∈ W, HasLaw (e n) (gaussianReal 0 v) P)
    {η : ℝ} (hη : 0 ≤ η) :
    P.real {ω | ∃ n ∈ W, η < |e n ω|} ≤ W.card * Real.exp (-(η ^ 2 / (2 * v))) := by
  have hset : {ω | ∃ n ∈ W, η < |e n ω|} = ⋃ n ∈ W, {ω | η < |e n ω|} := by
    ext ω; simp
  rw [hset]
  refine (measureReal_biUnion_finset_le W _).trans ?_
  refine (Finset.sum_le_sum fun n hn => prob_abs_gt_le hv (hlaw n hn) hη).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **Noise deviation of a reader.** A reader `F` that moves by at most `δ` under every
perturbation bounded by `η` on `W` (a deterministic deviation bound, e.g.
`abs_sampledSlope_add_sub_le`, `abs_lineFreq_add_sub_le`), samples `y + e` with `e_n ~ N(0, v)`:
`P(|F(y + e) − F(y)| > δ) ≤ |W| e^{−η²/(2v)}`. -/
@[tmio T, powerlib_foundation] theorem prob_reading_dev_le [IsFiniteMeasure P]
    {F : (ℤ → ℝ) → ℝ} {y : ℤ → ℝ}
    {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (W : Finset ℤ)
    (hlaw : ∀ n ∈ W, HasLaw (e n) (gaussianReal 0 v) P) {η δ : ℝ} (hη : 0 ≤ η)
    (hF : ∀ f : ℤ → ℝ, (∀ n ∈ W, |f n| ≤ η) → |F (fun n => y n + f n) - F y| ≤ δ) :
    P.real {ω | δ < |F (fun n => y n + e n ω) - F y|} ≤
      W.card * Real.exp (-(η ^ 2 / (2 * v))) := by
  refine (measureReal_mono fun ω hω => ?_).trans (prob_exists_abs_gt_le hv W hlaw hη)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  exact absurd (hF (fun n => e n ω) hc) (not_le.2 hω)

/-- **Noise bound for the record classifier, readings computed from the samples.** Record
`y + e`, `e_n ~ N(0, v)` for every `n`, independent on the window (aligned rectangular window
`M = 2LN`, tested bins `2j + 1 < N`); the readings are computed by readers `rd` that read the
samples on `W` and move by at most `δ_S` (slope), `δ_Ω` (pump), `δ_ν` (lines) under perturbations
bounded by `η` on `W`. If the clean record is decided with margin — stroboscopic samples bounded
by `Y` with `2Yη_s + η_s² < strobeSlack`; when the clean stroboscopic verdict is "parametric",
every tested half-integer statistic farther than `η_h` from `Λ` and every tested locking offset
farther than `tol j δ_ν δ_Ω` from `τℓ`; otherwise the slope farther than `δ_S` from `±ε` and
`2δ_ν + δ_Ω < pairSlack` — then
`P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤ 3 e^{−η_s²/(2v)} + |J| e^{−Mη_h²/v} +
|W| e^{−η²/(2v)}`. -/
@[tmio T, powerlib_foundation] theorem classifyRecord_noise_readings (c : Settings) (rd : Readers)
    {N M L : ℕ} (y : ℤ → ℝ) (hM : M = 2 * L * N) (hL : 0 < L)
    (hw : c.w = fun _ => (1 / M : ℂ)) (hJN : ∀ j ∈ c.J, 2 * j + 1 < N) {e : ℤ → S → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin M => e j) P)
    (hlaw : ∀ n : ℤ, HasLaw (e n) (gaussianReal 0 v) P) (W : Finset ℤ) {η δS δΩ δν : ℝ}
    (hη : 0 ≤ η)
    (hrS : ∀ f : ℤ → ℝ, (∀ n ∈ W, |f n| ≤ η) → |rd.slope (fun n => y n + f n) - rd.slope y| ≤ δS)
    (hrΩ : ∀ f : ℤ → ℝ, (∀ n ∈ W, |f n| ≤ η) → |rd.Ωh (fun n => y n + f n) - rd.Ωh y| ≤ δΩ)
    (hr₁ : ∀ f : ℤ → ℝ, (∀ n ∈ W, |f n| ≤ η) → |rd.ν₁ (fun n => y n + f n) - rd.ν₁ y| ≤ δν)
    (hr₂ : ∀ f : ℤ → ℝ, (∀ n ∈ W, |f n| ≤ η) → |rd.ν₂ (fun n => y n + f n) - rd.ν₂ y| ≤ δν)
    {Y ηs ηh : ℝ} (hηs : 0 ≤ ηs) (hηh : 0 ≤ ηh) (hY₀ : |y (c.k * N)| ≤ Y)
    (hY₁ : |y ((c.k + 1) * N)| ≤ Y) (hY₂ : |y ((c.k + 2) * N)| ≤ Y)
    (hms : 2 * Y * ηs + ηs ^ 2 < strobeSlack c.τ (y (c.k * N)) (y ((c.k + 1) * N))
      (y ((c.k + 2) * N)))
    (hmh : strobe c (rd.read N M y) = .parametric →
      ∀ j ∈ c.J, ηh < |halfStat c (rd.read N M y) j - c.Λ|)
    (hml : strobe c (rd.read N M y) = .parametric →
      ∀ j ∈ c.J, tol j δν δΩ < |(|rd.ν₁ y - (j + 1 / 2) * rd.Ωh y|) - c.τℓ|)
    (hmS : strobe c (rd.read N M y) ≠ .parametric →
      δS < |rd.slope y - c.ε| ∧ δS < |rd.slope y + c.ε|)
    (hmp : strobe c (rd.read N M y) ≠ .parametric →
      2 * δν + δΩ < pairSlack c.τc (rd.Ωh y) (rd.ν₁ y) (rd.ν₂ y)) :
    P.real {ω | classifyRecord c (rd.read N M (fun n => y n + e n ω)) ≠
        classifyRecord c (rd.read N M y)} ≤
      3 * Real.exp (-(ηs ^ 2 / (2 * v))) + c.J.card * Real.exp (-(M * ηh ^ 2 / v)) +
        W.card * Real.exp (-(η ^ 2 / (2 * v))) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  set R := rd.read N M y with hRdef
  set A := {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R}
  set B := {ω | strobe c R = .parametric ∧
    halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R}
  set C := {ω | ∃ n ∈ W, η < |e n ω|}
  have hA : P.real A ≤ 3 * Real.exp (-(ηs ^ 2 / (2 * v))) :=
    strobe_noise c R hv hlaw hηs hY₀ hY₁ hY₂ hms
  have hB : P.real B ≤ c.J.card * Real.exp (-(M * ηh ^ 2 / v)) := by
    by_cases hpar : strobe c R = .parametric
    · refine (measureReal_mono fun ω hω => hω.2).trans ?_
      exact halfLine_noise c R hM hL hw hJN hv hind (fun j => hlaw j) hηh (hmh hpar)
    · have : B = ∅ := by
        ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hpar
      rw [this, measureReal_empty]
      positivity
  have hC : P.real C ≤ W.card * Real.exp (-(η ^ 2 / (2 * v))) :=
    prob_exists_abs_gt_le hv W (fun n _ => hlaw n) hη
  have hsub : {ω | classifyRecord c (rd.read N M (fun n => y n + e n ω)) ≠ classifyRecord c R} ⊆
      A ∪ B ∪ C := by
    intro ω hω
    by_contra hc
    simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_and, not_exists,
      not_lt] at hc
    obtain ⟨⟨hsA, hsB⟩, hsC⟩ := hc
    have hf : ∀ n ∈ W, |e n ω| ≤ η := fun n hn => hsC n hn
    apply hω
    refine classifyRecord_eq_of_readings (R := R) hsA ?_ ?_ ?_ ?_
    · intro hne
      obtain ⟨h1, h2⟩ := hmS hne
      exact classify_eq_of_abs_sub_le (hrS _ hf) h1 h2
    · exact fun hpar => hsB hpar
    · intro hpar
      exact lock_eq_of_readings (hrΩ _ hf) (hr₁ _ hf) (hml hpar)
    · intro hne
      exact pairTest_eq_of_readings (hrΩ _ hf) (hr₁ _ hf) (hr₂ _ hf) (hmp hne)
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have := measureReal_union_le (μ := P) A B
  linarith

end Noise

end powerlib.ParametricResonance.RecordClassifier
