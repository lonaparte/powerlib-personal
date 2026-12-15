import dependencies.Mathlib
import theorem.Attributes
import theorem.Signal.CrossSpectrum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Detection of a spectral line in white Gaussian noise

Error probabilities of the periodogram (energy) test for a spectral line in a sampled record
`y_k = x_k + w_k`, `k = 0, …, M − 1`: deterministic part `x`, white Gaussian noise
`w_k ~ N(0, v)` i.i.d. The bin value is the scaled single-bin DFT `Y_m = dft M (2πm/M) y 0` of
`theorem/Signal/CrossSpectrum.lean` and the periodogram is `I_m(y) = M|Y_m|²` (`periodogram`,
`= |Σ_k y_k e^{−2πimk/M}|²/M`). The noise bins are independent circular Gaussians, the noise
periodogram is `v · Exp(1)`, sums of bins are Erlang, and the detection probability is the
Rician (Marcum `Q₁`) tail `detectProb`, increasing in the line amplitude and tending to `1` with
the record length; the energy detector is the likelihood-ratio test for unknown phase (monotone
likelihood ratio), and an exact CFAR ratio test covers unknown `v` (its detection power and
consistency: `theorem/Stochastic/CFARDetection.lean`).

Scope.
* Noise: `M` independent `N(0, v)` samples (`iIndepFun`, `HasLaw … (gaussianReal 0 v)`) on an
  arbitrary probability space; bins `0 < m < M/2` of the real record (the real-valued bins `0`
  and `M/2` have a `χ²₁` law and are excluded; a negative-frequency bin is the conjugate of a
  positive one and carries no new information). `v ≠ 0` wherever a law is used. Arbitrary
  windows and probes off the Fourier grid (leakage, non-circular noise statistic):
  `theorem/Stochastic/WindowedDetection.lean`.
* The deterministic part `x` is arbitrary: H0 is `Y_m(x) = 0` at the tested bins, H1 any `Y_m(x)`
  (exact `P_D` through `|Y_m(x)|`). Thresholds are `γv` (known variance); `cfar_falseAlarm` is the
  exact test for unknown `v`.
* Optimality is the monotone-likelihood-ratio statement for one bin with known amplitude and
  uniform phase; the resulting Neyman–Pearson optimality of the energy test (most powerful at
  its level among all tests of the bin) is `theorem/Stochastic/LineDetectionOptimality.lean`.
* Generic mathematics: no model family, no measured record. The subharmonic (half-integer bin)
  specialisation is `theorem/ParametricResonance/HalfLineTest.lean`. The chi-square Chernoff
  bound `Stochastic.GaussianLDP.gaussLaw_sq_ge_le` is an inequality; here the exact law is used.

Source: S. M. Kay, *Fundamentals of Statistical Signal Processing, Vol. II: Detection Theory*
(1998), §2.2 (chi-square and Rician laws), §7.6 (sinusoid detection, unknown phase, `I₀`
likelihood ratio, Marcum `Q₁`), §9.4 (CFAR); P. Stoica, R. Moses, *Spectral Analysis of Signals*
(2005), §2.4 (periodogram statistics); spectral detection of forced and parametric oscillations
with false-alarm control: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3 and
the ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (detection from
measured records). Mathlib: `HasGaussianLaw.iIndepFun_of_covariance_eq_zero`, `gammaMeasure`,
`integral_fun_norm_addHaar`, `measurePreserving_finTwoArrow`.

Results.
* `dft_noise_bins` — the noise bins `0 < m_j < M/2` (distinct) are independent and
  `(Re W_j, Im W_j) ~ N(0, v/(2M)) ⊗ N(0, v/(2M))`; built on `hasLaw_sum_mul`,
  `iIndepFun_sum_mul` (orthogonal projections of white noise) and the DFT-row orthogonality
  `sum_cos_mul_cos`, `sum_sin_mul_sin`, `sum_cos_mul_sin`.
* `map_pi_gaussianReal_sum_sq`, `hasLaw_sum_sq` — chi-square law
  `Σ_{i<n} X_i² ~ Gamma(n/2, 1/(2s))`;
  `map_prod_gaussianReal_sq_add_sq` — `n = 2`; `gammaMeasure_real_Ioi` — Erlang tail
  `P(G > x) = e^{−rx} Σ_{j<n} (rx)^j/j!`.
* `hasLaw_normSq_dft_noise`, `hasLaw_sum_normSq_dft_noise` — `|W|² ~ Exp(M/v)` (`I_m/v ~ Exp(1)`),
  `Σ_j |W_j|² ~ Gamma(|J|, M/v)`.
* `periodogram_falseAlarm` — single bin, H0: `P(I_m(y) > γv) = e^{−γ}`;
  `sum_periodogram_falseAlarm` — `P(Σ_j I_{m_j} > γv) = e^{−γ} Σ_{i<|J|} γ^i/i!`;
  `max_periodogram_falseAlarm` — `P(max_j I_{m_j} > γv) = 1 − (1 − e^{−γ})^{|J|}`;
  `max_periodogram_falseAlarm_le` — union bound `|J| e^{−γ}`.
* `hasLaw_rotate`, `prob_normSq_add_gt` — rotation invariance: `P(|c + Z|² > t)` depends on `|c|`
  only; `detectProb s t a = P((a + X)² + Y² > t)`.
* `periodogram_detectProb` — exact single-bin `P_D = detectProb (v/(2M)) (γv/M) |Y_m(x)|`;
  `detectProb_zero` (`= e^{−t/(2s)}`), `detectProb_mono` (increasing in `a ≥ 0`),
  `detectProb_ge` (`≥ 1 − e^{−(a − √t)²/(2s)}`), `tendsto_detectProb_atTop` (`→ 1` as `M → ∞`);
  `max_periodogram_detect_ge`, `sum_periodogram_detect_ge` — multi-bin detection bounds.
* `phaseAvgLR_eq`, `phaseAvgLR_lt_iff` — `Λ(z) = e^{−A²/(2s)} (1/2π)∫₀^{2π} cosh((A|z|/s) cos ϑ)`
  (`= e^{−A²/(2s)} I₀(A|z|/s)`), strictly increasing in `|z|²`: monotone likelihood ratio.
* `prob_mul_lt_of_gamma`, `cfar_falseAlarm` — unknown `v`: test bin against `L` reference bins,
  `P(c Σ_r I_{m_r}(y) < L · I_{m₀}(y)) = (1 + c/L)^{−L}` (the `F(2, 2L)` tail), free of `v`.

Corrections.
* A multi-bin test "over `(k + ½)Ω`, `|k| ≤ K`" on a real record has only `K + 1` independent
  bins (`k = 0, …, K`, below Nyquist): the bin at `−(k + ½)Ω` is the conjugate of the bin at
  `(k + ½)Ω`. The exact sum law is `Gamma(K + 1)`, not `Gamma(2K + 1)`; counting `2K + 1` bins
  in the union bound is conservative but double counts.
* "`P_D` increasing in the SNR": `detectProb s t a` is increasing in `a ≥ 0` for fixed `s, t`
  (`detectProb_mono`); for the normalised test (`s = v/(2M)`, `t = γv/M`) this is monotonicity in
  the SNR `Ma²/v` at fixed `γ` (`P_D` depends on `(a, s, t)` only through `a/√s` and `t/s`).
  In the record length the proved statement is the limit `tendsto_detectProb_atTop`.
-/

noncomputable section
namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal ENNReal
open powerlib.Signal.CrossSpectrum (dft)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## Linear functionals of white Gaussian noise -/

/-- A linear image of white Gaussian noise is jointly Gaussian. -/
@[tmio T, powerlib_foundation] private theorem hasGaussianLaw_linear {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {w : ι → Ω → ℝ} {v : ℝ≥0} (hind : iIndepFun w P)
    (hlaw : ∀ n, HasLaw (w n) (gaussianReal 0 v) P) (L : (ι → ℝ) →ₗ[ℝ] F) :
    HasGaussianLaw (fun ω => L (fun n => w n ω)) P :=
  (hind.hasGaussianLaw (fun n => (hlaw n).hasGaussianLaw)).map_fun
    (LinearMap.toContinuousLinearMap L)

/-- **Covariance of two linear functionals of white noise**: for independent `w_n ~ N(0, v)`,
`Cov(Σ aₙwₙ, Σ bₙwₙ) = v Σ aₙbₙ`. -/
@[tmio T, powerlib_foundation] theorem covariance_sum_mul [IsProbabilityMeasure P] {ι : Type*}
    [Fintype ι] {w : ι → Ω → ℝ} {v : ℝ≥0} (hind : iIndepFun w P)
    (hlaw : ∀ n, HasLaw (w n) (gaussianReal 0 v) P) (a b : ι → ℝ) :
    cov[fun ω => ∑ n, a n * w n ω, fun ω => ∑ n, b n * w n ω; P] = v * ∑ n, a n * b n := by
  have hm : ∀ n, MemLp (w n) 2 P := fun n => (hlaw n).hasGaussianLaw.memLp_two
  rw [covariance_fun_sum_fun_sum (fun n => (hm n).const_mul _) (fun n => (hm n).const_mul _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hlaw n).aemeasurable, (hlaw n).variance_eq, variance_id_gaussianReal]
    ring
  · intro m _ hmn
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind.indepFun (Ne.symm hmn)).covariance_eq_zero (hm n) (hm m)]
    ring
  · simp

/-- The coefficient map `x ↦ (Σ aₖₙ xₙ)ₖ`. -/
private def coeffMap {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun x k := ∑ n, a k n * x n
  map_add' x y := by funext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun n _ => by ring

/-- **Law of a linear functional of white noise**: `Σ aₙwₙ ~ N(0, v Σ aₙ²)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_sum_mul {ι : Type*} [Fintype ι] {w : ι → Ω → ℝ}
    {v : ℝ≥0} (hind : iIndepFun w P) (hlaw : ∀ n, HasLaw (w n) (gaussianReal 0 v) P)
    (a : ι → ℝ) :
    HasLaw (fun ω => ∑ n, a n * w n ω) (gaussianReal 0 (v * (∑ n, a n ^ 2).toNNReal)) P := by
  have hG : HasGaussianLaw (fun ω => ∑ n, a n * w n ω) P := by
    have := (hasGaussianLaw_linear hind hlaw (coeffMap (fun (_ : Unit) => a))).eval ()
    simpa [coeffMap] using this
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  congr 1
  · rw [integral_finsetSum _ fun n _ => ((hlaw n).hasGaussianLaw.integrable).const_mul _]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [integral_const_mul, (hlaw n).integral_eq, integral_id_gaussianReal, mul_zero]
  · rw [← covariance_self hG.aemeasurable, covariance_sum_mul hind hlaw a a]
    ext
    simp [Real.toNNReal_mul, sq]

/-- **Orthogonal projections of white Gaussian noise are independent**: if the coefficient
vectors `aₖ` are pairwise orthogonal, the variables `Xₖ = Σₙ aₖₙ wₙ` are independent (and
`Xₖ ~ N(0, v‖aₖ‖²)` by `hasLaw_sum_mul`). -/
@[tmio T, powerlib_foundation] theorem iIndepFun_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι → Ω → ℝ} {v : ℝ≥0} (hind : iIndepFun w P)
    (hlaw : ∀ n, HasLaw (w n) (gaussianReal 0 v) P) (a : κ → ι → ℝ)
    (horth : ∀ k l, k ≠ l → ∑ n, a k n * a l n = 0) :
    iIndepFun (fun k ω => ∑ n, a k n * w n ω) P := by
  have hG := hasGaussianLaw_linear hind hlaw (coeffMap a)
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero (by simpa [coeffMap] using hG)
    fun k l hkl => ?_
  rw [covariance_sum_mul hind hlaw, horth k l hkl, mul_zero]

/-! ## Orthogonality of the DFT rows -/

@[tmio T, powerlib_foundation] private theorem sum_exp_eq_zero {M : ℕ} (j : ℤ)
    (hj : ¬ (M : ℤ) ∣ j) : ∑ k ∈ range M, cexp (2 * Real.pi * I * j * k / M) = 0 := by
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · subst h0; simp
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set q := cexp (2 * Real.pi * I * j / M)
  have hq : q ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    apply hj
    refine ⟨n, ?_⟩
    rw [div_eq_iff hM] at hn
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : (j : ℂ) = M * n := mul_left_cancel₀ h2 (by linear_combination hn)
    exact_mod_cast this
  have hqM : q ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * I * j / M) = j * (2 * Real.pi * I) := by field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hterm : ∀ k : ℕ, cexp (2 * Real.pi * I * j * k / M) = q ^ k := by
    intro k; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  rw [geom_sum_eq hq, hqM, sub_self, zero_div]

@[tmio T, powerlib_foundation] private theorem exp_arg_eq (M : ℕ) (j : ℤ) (k : ℕ) :
    (2 * Real.pi * I * j * k / M : ℂ) = ((2 * Real.pi * j * k / M : ℝ) : ℂ) * I := by
  push_cast; ring

/-- `Σ_{k<M} cos(2πjk/M) = 0` unless `M ∣ j`. -/
@[tmio T, powerlib_foundation] theorem sum_cos_eq_zero {M : ℕ} (j : ℤ) (hj : ¬ (M : ℤ) ∣ j) :
    ∑ k ∈ range M, Real.cos (2 * Real.pi * j * k / M) = 0 := by
  have h := congrArg Complex.re (sum_exp_eq_zero j hj)
  simp only [Complex.re_sum, Complex.zero_re, exp_arg_eq, Complex.exp_ofReal_mul_I_re] at h
  exact h

/-- `Σ_{k<M} sin(2πjk/M) = 0` for every integer `j`. -/
@[tmio T, powerlib_foundation] theorem sum_sin_eq_zero (M : ℕ) (j : ℤ) :
    ∑ k ∈ range M, Real.sin (2 * Real.pi * j * k / M) = 0 := by
  by_cases hj : (M : ℤ) ∣ j
  · obtain ⟨n, rfl⟩ := hj
    refine sum_eq_zero fun k _ => ?_
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp
    · have hM : (M : ℝ) ≠ 0 := by positivity
      rw [show 2 * Real.pi * ((M * n : ℤ) : ℝ) * k / M = ((2 * (n * k) : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp]
      exact Real.sin_int_mul_pi _
  · have h := congrArg Complex.im (sum_exp_eq_zero j hj)
    simp only [Complex.im_sum, Complex.zero_im, exp_arg_eq, Complex.exp_ofReal_mul_I_im] at h
    exact h

@[tmio T, powerlib_foundation] private theorem not_dvd_of_abs_lt {M : ℕ} {j : ℤ} (h0 : j ≠ 0)
    (hlt : |j| < M) : ¬ (M : ℤ) ∣ j := fun h => h0 (Int.eq_zero_of_abs_lt_dvd h hlt)

/-- **Orthogonality of the cosine rows**: for `0 < m, m'` with `2m, 2m' < M`,
`Σ_{k<M} cos(2πmk/M) cos(2πm'k/M) = M/2` if `m = m'` and `0` otherwise. -/
@[tmio T, powerlib_foundation] theorem sum_cos_mul_cos {M m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h2m : 2 * m < M) (h2m' : 2 * m' < M) :
    ∑ k ∈ range M, Real.cos (2 * Real.pi * m * k / M) * Real.cos (2 * Real.pi * m' * k / M) =
      if m = m' then (M : ℝ) / 2 else 0 := by
  have hterm : ∀ k : ℕ, Real.cos (2 * Real.pi * m * k / M) * Real.cos (2 * Real.pi * m' * k / M) =
      (Real.cos (2 * Real.pi * ((m - m' : ℤ) : ℝ) * k / M) +
        Real.cos (2 * Real.pi * ((m + m' : ℤ) : ℝ) * k / M)) / 2 := by
    intro k
    have h1 := Real.cos_sub (2 * Real.pi * m * k / M) (2 * Real.pi * m' * k / M)
    have h2 := Real.cos_add (2 * Real.pi * m * k / M) (2 * Real.pi * m' * k / M)
    push_cast
    rw [show 2 * Real.pi * ((m : ℝ) - m') * k / M =
      2 * Real.pi * m * k / M - 2 * Real.pi * m' * k / M by ring,
      show 2 * Real.pi * ((m : ℝ) + m') * k / M =
      2 * Real.pi * m * k / M + 2 * Real.pi * m' * k / M by ring, h1, h2]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_cos_eq_zero (M := M) (m + m' : ℤ) (not_dvd_of_abs_lt (by omega) (by
      rw [abs_of_pos (by omega)]; omega)), add_zero]
  split_ifs with h
  · subst h; simp
  · rw [sum_cos_eq_zero (M := M) (m - m' : ℤ) (not_dvd_of_abs_lt (by omega) (by
      rw [abs_lt]; constructor <;> omega)), zero_div]

/-- **Orthogonality of the sine rows**: for `0 < m, m'` with `2m, 2m' < M`,
`Σ_{k<M} sin(2πmk/M) sin(2πm'k/M) = M/2` if `m = m'` and `0` otherwise. -/
@[tmio T, powerlib_foundation] theorem sum_sin_mul_sin {M m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h2m : 2 * m < M) (h2m' : 2 * m' < M) :
    ∑ k ∈ range M, Real.sin (2 * Real.pi * m * k / M) * Real.sin (2 * Real.pi * m' * k / M) =
      if m = m' then (M : ℝ) / 2 else 0 := by
  have hterm : ∀ k : ℕ, Real.sin (2 * Real.pi * m * k / M) * Real.sin (2 * Real.pi * m' * k / M) =
      (Real.cos (2 * Real.pi * ((m - m' : ℤ) : ℝ) * k / M) -
        Real.cos (2 * Real.pi * ((m + m' : ℤ) : ℝ) * k / M)) / 2 := by
    intro k
    have h1 := Real.cos_sub (2 * Real.pi * m * k / M) (2 * Real.pi * m' * k / M)
    have h2 := Real.cos_add (2 * Real.pi * m * k / M) (2 * Real.pi * m' * k / M)
    push_cast
    rw [show 2 * Real.pi * ((m : ℝ) - m') * k / M =
      2 * Real.pi * m * k / M - 2 * Real.pi * m' * k / M by ring,
      show 2 * Real.pi * ((m : ℝ) + m') * k / M =
      2 * Real.pi * m * k / M + 2 * Real.pi * m' * k / M by ring, h1, h2]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_cos_eq_zero (M := M) (m + m' : ℤ) (not_dvd_of_abs_lt (by omega) (by
      rw [abs_of_pos (by omega)]; omega)), sub_zero]
  split_ifs with h
  · subst h; simp
  · rw [sum_cos_eq_zero (M := M) (m - m' : ℤ) (not_dvd_of_abs_lt (by omega) (by
      rw [abs_lt]; constructor <;> omega)), zero_div]

/-- **The cosine and sine rows are orthogonal**: `Σ_{k<M} cos(2πmk/M) sin(2πm'k/M) = 0` for all
integers `m, m'`. -/
@[tmio T, powerlib_foundation] theorem sum_cos_mul_sin (M : ℕ) (m m' : ℤ) :
    ∑ k ∈ range M, Real.cos (2 * Real.pi * m * k / M) * Real.sin (2 * Real.pi * m' * k / M) =
      0 := by
  have hterm : ∀ k : ℕ, Real.cos (2 * Real.pi * m * k / M) * Real.sin (2 * Real.pi * m' * k / M) =
      (Real.sin (2 * Real.pi * ((m + m' : ℤ) : ℝ) * k / M) -
        Real.sin (2 * Real.pi * ((m - m' : ℤ) : ℝ) * k / M)) / 2 := by
    intro k
    have h1 := Real.sin_add (2 * Real.pi * m * k / M) (2 * Real.pi * m' * k / M)
    have h2 := Real.sin_sub (2 * Real.pi * m * k / M) (2 * Real.pi * m' * k / M)
    push_cast
    rw [show 2 * Real.pi * ((m : ℝ) + m') * k / M =
      2 * Real.pi * m * k / M + 2 * Real.pi * m' * k / M by ring,
      show 2 * Real.pi * ((m : ℝ) - m') * k / M =
      2 * Real.pi * m * k / M - 2 * Real.pi * m' * k / M by ring, h1, h2]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_sin_eq_zero, sum_sin_eq_zero, sub_zero, zero_div]

/-! ## The DFT bins of white Gaussian noise -/

/-- Real part of the scaled DFT (`CrossSpectrum.dft`) of a real record over `0, …, M − 1`. -/
@[tmio T, powerlib_foundation] theorem dft_re (M : ℕ) (θ : ℝ) (r : ℤ → ℝ) :
    (dft M θ (fun k => (r k : ℂ)) 0).re = ∑ k : Fin M, Real.cos (θ * k) / M * r k := by
  simp only [dft, Signal.CrossSpectrum.wdft, mul_assoc (1 / (M : ℂ)), ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => Real.cos (θ * k) / M * r k)]
  rw [show (1 / M : ℂ) = ((1 / M : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -((θ : ℂ) * ((0 + k : ℤ) : ℂ) * I) = ((-(θ * k) : ℝ) : ℂ) * I by push_cast; ring,
    zero_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

/-- Imaginary part of the scaled DFT of a real record. -/
@[tmio T, powerlib_foundation] theorem dft_im (M : ℕ) (θ : ℝ) (r : ℤ → ℝ) :
    (dft M θ (fun k => (r k : ℂ)) 0).im = ∑ k : Fin M, -Real.sin (θ * k) / M * r k := by
  simp only [dft, Signal.CrossSpectrum.wdft, mul_assoc (1 / (M : ℂ)), ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => -Real.sin (θ * k) / M * r k)]
  rw [show (1 / M : ℂ) = ((1 / M : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul,
    Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -((θ : ℂ) * ((0 + k : ℤ) : ℂ) * I) = ((-(θ * k) : ℝ) : ℂ) * I by push_cast; ring,
    zero_add, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- The coefficient vectors of the real (`false`) and imaginary (`true`) part of bin `m`. -/
private def binCoeff (M m : ℕ) (b : Bool) (k : Fin M) : ℝ :=
  if b then -Real.sin (2 * Real.pi * m / M * k) / M else Real.cos (2 * Real.pi * m / M * k) / M

@[tmio T, powerlib_foundation] private theorem sum_binCoeff {M m m' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') (h2m : 2 * m < M) (h2m' : 2 * m' < M) (b b' : Bool) :
    ∑ k : Fin M, binCoeff M m b k * binCoeff M m' b' k =
      if m = m' ∧ b = b' then 1 / (2 * (M : ℝ)) else 0 := by
  have hM : (M : ℝ) ≠ 0 := by
    have : 0 < M := by omega
    positivity
  have e : ∀ (f g : ℝ → ℝ) (c c' : ℝ),
      ∑ k : Fin M, c * f (2 * Real.pi * m / M * k) / M * (c' * g (2 * Real.pi * m' / M * k) / M) =
        c * c' / M ^ 2 * ∑ k ∈ range M, f (2 * Real.pi * m * k / M) *
          g (2 * Real.pi * m' * k / M) := by
    intro f g c c'
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => c * f (2 * Real.pi * m / M * k) / M *
      (c' * g (2 * Real.pi * m' / M * k) / M)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * Real.pi * m / M * k = 2 * Real.pi * m * k / M by ring,
      show 2 * Real.pi * m' / M * k = 2 * Real.pi * m' * k / M by ring]
    field_simp
  have hcs := sum_cos_mul_sin M m m'
  have hsc := sum_cos_mul_sin M m' m
  push_cast at hcs hsc
  have hsc' : ∑ k ∈ range M, Real.sin (2 * Real.pi * m * k / M) *
      Real.cos (2 * Real.pi * m' * k / M) = 0 := by
    rw [← hsc]; exact Finset.sum_congr rfl fun k _ => by ring
  cases b <;> cases b'
  · have h1 := e Real.cos Real.cos 1 1
    simp only [one_mul] at h1
    simp only [binCoeff, Bool.false_eq_true, ↓reduceIte, and_true]
    rw [h1, sum_cos_mul_cos hm hm' h2m h2m']
    split_ifs
    · field_simp
    · simp
  · have h1 := e Real.cos Real.sin 1 (-1)
    simp only [binCoeff, Bool.false_eq_true, ↓reduceIte, and_false]
    simp only [one_mul, neg_one_mul] at h1
    rw [h1, hcs, mul_zero]
  · have h1 := e Real.sin Real.cos (-1) 1
    simp only [binCoeff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_false]
    simp only [neg_one_mul, one_mul] at h1
    rw [h1, hsc', mul_zero]
  · have h1 := e Real.sin Real.sin 1 1
    simp only [binCoeff, ↓reduceIte, and_true]
    simp only [one_mul, mul_one] at h1
    rw [show ∑ k : Fin M, -Real.sin (2 * Real.pi * m / M * k) / M *
        (-Real.sin (2 * Real.pi * m' / M * k) / M) = ∑ k : Fin M, Real.sin
          (2 * Real.pi * m / M * k) / M * (Real.sin (2 * Real.pi * m' / M * k) / M) from
      Finset.sum_congr rfl fun k _ => by ring, h1, sum_sin_mul_sin hm hm' h2m h2m']
    split_ifs
    · field_simp
    · simp

/-- **The DFT bins of white Gaussian noise.** Let `w₀, …, w_{M−1}` be independent `N(0, v)` and
let distinct bins `m_j` satisfy `0 < m_j < M/2`. The scaled DFT values
`W_j = dft M (2πm_j/M) w 0 = (1/M) Σ_{k<M} w_k e^{−2πi m_j k/M}` are independent, and each is a
circular complex Gaussian: `Re W_j`, `Im W_j` are independent `N(0, v/(2M))`, i.e.
`E|W_j|² = v/M`. -/
@[tmio T, powerlib_foundation] theorem dft_noise_bins {M : ℕ} {J : Type*} [Fintype J]
    {m : J → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j) (hlt : ∀ j, 2 * m j < M)
    {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) :
    iIndepFun (fun j ω => dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0) P ∧
      ∀ j, HasLaw (fun ω => ((dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0).re,
          (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0).im))
        ((gaussianReal 0 (v / (2 * M))).prod (gaussianReal 0 (v / (2 * M)))) P := by
  set W : Fin M → Ω → ℝ := fun k => w k with hW
  set X : J → Bool → Ω → ℝ := fun j b ω => ∑ k, binCoeff M (m j) b k * W k ω with hX
  have hre : ∀ j ω, (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0).re = X j false ω := by
    intro j ω; rw [dft_re]; rfl
  have him : ∀ j ω, (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0).im = X j true ω := by
    intro j ω; rw [dft_im]; rfl
  have hG : HasGaussianLaw (fun ω j b => X j b ω) P := by
    exact hasGaussianLaw_linear hind hlaw
      (LinearMap.pi fun j => coeffMap (fun b => binCoeff M (m j) b))
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  constructor
  · have hI : iIndepFun (fun j ω b => X j b ω) P := by
      refine hG.iIndepFun_of_covariance_eval fun j j' hjj' b b' => ?_
      simp only [hX]
      rw [covariance_sum_mul hind hlaw, sum_binCoeff (hpos j) (hpos j') (hlt j) (hlt j'),
        ite_eq_right (fun h => hjj' (hm h.1)), mul_zero]
    have hg : Measurable fun u : Bool → ℝ => (u false : ℂ) + (u true : ℂ) * I := by fun_prop
    have := hI.comp (fun _ u => (u false : ℂ) + (u true : ℂ) * I) (fun _ => hg)
    convert this using 2 with j
    funext ω
    apply Complex.ext <;> simp [hre, him]
  · intro j
    have hIb : iIndepFun (fun b ω => X j b ω) P :=
      iIndepFun_sum_mul hind hlaw (binCoeff M (m j)) fun b b' hbb' => by
        rw [sum_binCoeff (hpos j) (hpos j) (hlt j) (hlt j), ite_eq_right (fun h => hbb' h.2)]
    have hvar : ∀ b, v * (∑ k, binCoeff M (m j) b k ^ 2).toNNReal = v / (2 * M) := by
      intro b
      have h := sum_binCoeff (hpos j) (hpos j) (hlt j) (hlt j) b b
      simp only [and_self, ↓reduceIte] at h
      simp_rw [sq, h]
      ext
      simp [div_eq_mul_inv]
    have hlb : ∀ b, HasLaw (X j b) (gaussianReal 0 (v / (2 * M))) P := by
      intro b
      have := hasLaw_sum_mul hind hlaw (binCoeff M (m j) b)
      rw [hvar b] at this
      exact this
    have hpair := (hIb.indepFun (show false ≠ true by decide)).hasLaw_prod (hlb false) (hlb true)
    convert hpair using 2 with ω
    simp [hre, him]


/-! ## The chi-square law -/

@[tmio T, powerlib_foundation] private theorem pi_gaussianReal_eq {ι : Type*} [Fintype ι]
    {s : ℝ≥0} (hs : s ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 s) =
      volume.withDensity (fun x => ∏ i, gaussianPDF 0 s (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => gaussianReal 0 s) fun S hS => ?_
  symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),
    ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have hind : ∀ x : ι → ℝ, (Set.univ.pi S).indicator (fun x => ∏ i, gaussianPDF 0 s (x i)) x =
      ENNReal.ofReal (∏ i, (S i).indicator (gaussianPDFReal 0 s) (x i)) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Set.indicator_nonneg
      (fun y _ => gaussianPDFReal_nonneg 0 s y) _)]
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i)), gaussianPDF]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Set.indicator_of_notMem hi, ENNReal.ofReal_zero])).symm
  have hint : ∀ i, Integrable ((S i).indicator (gaussianPDFReal 0 s)) volume :=
    fun i => (integrable_gaussianPDFReal 0 s).indicator (hS i)
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [volume_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [gaussianReal_apply 0 hs, ← lintegral_indicator (hS i),
        ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ fun y =>
          Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 s y) _)]
      congr 1; funext y
      by_cases hy : y ∈ S i
      · simp [Set.indicator_of_mem hy, gaussianPDF]
      · simp [Set.indicator_of_notMem hy]
    · exact fun i _ => integral_nonneg fun y =>
        Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 s y) _
  · rw [volume_pi]; exact Integrable.fintype_prod hint
  · exact ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 s y) _

@[tmio T, powerlib_foundation] private theorem pi_gauss_real {ι : Type*} [Fintype ι] {s : ℝ≥0}
    (hs : s ≠ 0) (t : ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 s)).real {x | ∑ i, x i ^ 2 ≤ t} =
      ∫ x : ι → ℝ, (if ∑ i, x i ^ 2 ≤ t then (√(2 * Real.pi * s))⁻¹ ^ Fintype.card ι *
        Real.exp (-(∑ i, x i ^ 2) / (2 * s)) else 0) := by
  have hA : MeasurableSet {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [pi_gaussianReal_eq hs, measureReal_def, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by
      split_ifs <;> positivity) (by
      refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite hA (by fun_prop) measurable_const)]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}
  · rw [Set.indicator_of_mem hx]
    simp only [Set.mem_ofPred_eq] at hx
    simp only [hx, ↓reduceIte, gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 s _)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    rw [← Real.exp_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_ofPred_eq] at hx
    simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]

@[tmio T, powerlib_foundation] private theorem integral_pi_radial {ι : Type*} [Fintype ι]
    [Nonempty ι] (F : ℝ → ℝ) :
    ∫ x : ι → ℝ, F (∑ i, x i ^ 2) = Fintype.card ι *
      (volume : Measure (EuclideanSpace ℝ ι)).real (Metric.ball 0 1) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (Fintype.card ι - 1) * F (r ^ 2) := by
  have h1 := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).symm).integral_comp'
    (fun y : EuclideanSpace ℝ ι => F (‖y‖ ^ 2))
  have h2 : ∀ x : ι → ℝ, ‖(MeasurableEquiv.toLp 2 (ι → ℝ)).symm.symm x‖ ^ 2 = ∑ i, x i ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [h2] at h1
  rw [h1, integral_fun_norm_addHaar volume (fun r => F (r ^ 2)), finrank_euclideanSpace,
    nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

@[tmio T, powerlib_foundation] private theorem chi_const {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    n * (√Real.pi ^ n / Real.Gamma (n / 2 + 1)) * (√(2 * Real.pi * s))⁻¹ ^ n =
      2 * (1 / (2 * s)) ^ ((n : ℝ) / 2) / Real.Gamma (n / 2) := by
  have hn2 : (n : ℝ) / 2 ≠ 0 := by positivity
  have hG : Real.Gamma (n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.Gamma_add_one hn2]
  have hp : (√Real.pi) ^ n * (√(2 * Real.pi * s))⁻¹ ^ n = (1 / (2 * s)) ^ ((n : ℝ) / 2) := by
    rw [← mul_pow, show √Real.pi * (√(2 * Real.pi * s))⁻¹ = √(1 / (2 * s)) by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul Real.pi_pos.le]; congr 1; field_simp,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [show (n : ℝ) * (√Real.pi ^ n / ((n / 2) * Real.Gamma (n / 2))) * (√(2 * Real.pi * s))⁻¹ ^ n
    = 2 * ((√Real.pi) ^ n * (√(2 * Real.pi * s))⁻¹ ^ n) / Real.Gamma (n / 2) by
      field_simp, hp]

@[tmio T, powerlib_foundation] private theorem rpow_aux {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    |(2 : ℝ)| * r ^ ((2 : ℝ) - 1) * (r ^ (2 : ℝ)) ^ ((n : ℝ) / 2 - 1) = 2 * r ^ (n - 1) := by
  calc |(2 : ℝ)| * r ^ ((2 : ℝ) - 1) * (r ^ (2 : ℝ)) ^ ((n : ℝ) / 2 - 1)
      = 2 * (r ^ (1 : ℝ) * r ^ (2 * ((n : ℝ) / 2 - 1))) := by
        rw [abs_two, ← Real.rpow_mul hr.le]; norm_num; ring
    _ = 2 * r ^ ((1 : ℝ) + 2 * ((n : ℝ) / 2 - 1)) := by rw [Real.rpow_add hr]
    _ = 2 * r ^ (((n - 1 : ℕ)) : ℝ) := by congr 2; rw [Nat.cast_sub hn]; push_cast; ring
    _ = 2 * r ^ (n - 1) := by rw [Real.rpow_natCast]

/-- **Chi-square law (product form).** Under the product of `n` copies of `N(0, s)`, `s ≠ 0`, the
squared norm `Σ xᵢ²` has the gamma law of shape `n/2` and rate `1/(2s)` (`s χ²ₙ`). -/
@[tmio T, powerlib_foundation] theorem map_pi_gaussianReal_sum_sq {ι : Type*} [Fintype ι]
    [Nonempty ι] {s : ℝ≥0} (hs : s ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 s).map (fun x => ∑ i, x i ^ 2) =
      gammaMeasure ((Fintype.card ι : ℝ) / 2) (1 / (2 * (s : ℝ))) := by
  set n := Fintype.card ι with hn_def
  have hn : 0 < n := Fintype.card_pos
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hb : (0 : ℝ) < 1 / (2 * (s : ℝ)) := by positivity
  have hq : Measurable (fun x : ι → ℝ => ∑ i, x i ^ 2) := by fun_prop
  have := isProbabilityMeasure_gammaMeasure ha hb
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, map_measureReal_apply hq measurableSet_Iic,
    ← cdf_eq_real, cdf_gammaMeasure_eq_integral ha hb]
  have hpre : (fun x : ι → ℝ => ∑ i, x i ^ 2) ⁻¹' Set.Iic t = {x | ∑ i, x i ^ 2 ≤ t} := rfl
  rw [hpre, pi_gauss_real hs t]
  set c : ℝ := (√(2 * Real.pi * s))⁻¹ ^ n with hc
  set F : ℝ → ℝ := fun u => if u ≤ t then c * Real.exp (-u / (2 * s)) else 0 with hF
  have hV : (volume : Measure (EuclideanSpace ℝ ι)).real (Metric.ball 0 1) =
      √Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [show (∫ x : ι → ℝ, (if ∑ i, x i ^ 2 ≤ t then c * Real.exp (-(∑ i, x i ^ 2) / (2 * s))
      else 0)) = ∫ x : ι → ℝ, F (∑ i, x i ^ 2) from rfl, integral_pi_radial F, hV,
    ← integral_const_mul]
  -- gamma side
  set G : ℝ → ℝ := (Set.Iic t).indicator (gammaPDFReal ((n : ℝ) / 2) (1 / (2 * (s : ℝ)))) with hG
  have h1 : ∫ x in Set.Iic t, gammaPDFReal ((n : ℝ) / 2) (1 / (2 * (s : ℝ))) x =
      ∫ x in Set.Ioi 0, G x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt.mpr h.le)]
      by_cases hxt : x ∈ Set.Iic t
      · rw [Set.indicator_of_mem hxt, gammaPDFReal, ite_eq_right (not_le.mpr h)]
      · rw [Set.indicator_of_notMem hxt]
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from h)]
  rw [h1, ← integral_comp_rpow_Ioi G two_ne_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have hr2 : (0 : ℝ) ≤ r ^ (2 : ℝ) := by positivity
  have key := rpow_aux hn hr
  have hk := chi_const hn hs'
  have hE : Real.exp (-(1 / (2 * (s : ℝ)) * r ^ (2 : ℝ))) = Real.exp (-r ^ 2 / (2 * s)) := by
    rw [Real.rpow_two]; congr 1; field_simp
  simp only [hG, hF, smul_eq_mul, ← hn_def]
  by_cases hrt : r ^ 2 ≤ t
  · have hrt' : r ^ (2 : ℝ) ∈ Set.Iic t := by rw [Real.rpow_two]; exact hrt
    rw [Set.indicator_of_mem hrt', gammaPDFReal]
    simp only [hrt, hr2, ↓reduceIte]
    rw [hE]
    linear_combination (r ^ (n - 1) * Real.exp (-r ^ 2 / (2 * s))) * hk -
      ((1 / (2 * (s : ℝ))) ^ ((n : ℝ) / 2) / Real.Gamma (n / 2) *
        Real.exp (-r ^ 2 / (2 * s))) * key
  · have hrt' : r ^ (2 : ℝ) ∉ Set.Iic t := by rw [Real.rpow_two]; exact hrt
    rw [Set.indicator_of_notMem hrt']
    simp only [hrt, ↓reduceIte]
    ring

/-- **Chi-square law.** If `X₁, …, Xₙ` are independent `N(0, s)`, `s ≠ 0`, then `Σ Xᵢ²` has
the gamma law of shape `n/2` and rate `1/(2s)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_sum_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {s : ℝ≥0} (hs : s ≠ 0)
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 s) P) :
    HasLaw (fun ω => ∑ i, X i ω ^ 2)
      (gammaMeasure ((Fintype.card ι : ℝ) / 2) (1 / (2 * (s : ℝ)))) P := by
  have hv := hind.hasLaw_pi hlaw
  have hq : Measurable (fun x : ι → ℝ => ∑ i, x i ^ 2) := by fun_prop
  have := (hasLaw_map (P := Measure.pi fun _ : ι => gaussianReal 0 s) hq.aemeasurable).comp hv
  rw [map_pi_gaussianReal_sum_sq hs] at this
  exact this

/-! ## The Erlang tail -/

@[tmio T, powerlib_foundation] private theorem hasDerivAt_gammaTail (K : ℕ) (r y : ℝ) :
    HasDerivAt (fun y => -(Real.exp (-(r * y)) * ∑ j ∈ range (K + 1), (r * y) ^ j / j.factorial))
      (r ^ (K + 1) * y ^ K * Real.exp (-(r * y)) / K.factorial) y := by
  have hlin : HasDerivAt (fun y => -(r * y)) (-r) y := by
    have := ((hasDerivAt_id y).const_mul r).neg
    convert this using 1
    · funext x; simp
    · simp
  have hexp : HasDerivAt (fun y => Real.exp (-(r * y))) (Real.exp (-(r * y)) * -r) y := hlin.exp
  induction K with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, pow_one]
    convert hexp.neg using 1; ring
  | succ K ih =>
    have hpow : HasDerivAt (fun y => (r * y) ^ (K + 1) / ((K + 1).factorial : ℝ))
        (((K + 1 : ℕ) : ℝ) * (r * y) ^ K * r / ((K + 1).factorial : ℝ)) y := by
      have := (((hasDerivAt_id y).const_mul r).pow (K + 1)).div_const ((K + 1).factorial : ℝ)
      convert this using 1
      · funext x; simp [Pi.pow_apply]
      · simp
    have := ih.sub (hexp.mul hpow)
    convert this using 1
    · funext y; simp only [Pi.sub_apply, Pi.mul_apply]; rw [sum_range_succ]; ring
    · rw [Nat.factorial_succ]; push_cast
      field_simp
      ring

/-- **Gamma tail for integer shape** (Erlang law): for `n ≥ 1`, rate `r > 0` and `x ≥ 0`,
`P(G > x) = e^{−rx} Σ_{j<n} (rx)^j / j!`. -/
@[tmio T, powerlib_foundation] theorem gammaMeasure_real_Ioi {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (gammaMeasure n r).real (Set.Ioi x) =
      Real.exp (-(r * x)) * ∑ j ∈ range n, (r * x) ^ j / j.factorial := by
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have := isProbabilityMeasure_gammaMeasure ha hr
  set g : ℝ → ℝ := fun y => r ^ (K + 1) * y ^ K * Real.exp (-(r * y)) / K.factorial with hg
  have hint : ∫ y in Set.Iic x, gammaPDFReal ((K + 1 : ℕ) : ℝ) r y = ∫ y in (0 : ℝ)..x, g y := by
    rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with y hy
    by_cases hyx : y ≤ x
    · rw [Set.indicator_of_mem (show y ∈ Set.Iic x from hyx)]
      rcases lt_or_gt_of_ne hy with h | h
      · rw [Set.indicator_of_notMem
          (show y ∉ Set.Ioc 0 x from fun h' => absurd h'.1 (not_lt.mpr h.le)),
          gammaPDFReal, ite_eq_right (not_le.mpr h)]
      · rw [Set.indicator_of_mem (show y ∈ Set.Ioc 0 x from ⟨h, hyx⟩), gammaPDFReal,
          ite_eq_left h.le, hg]
        simp only
        rw [show ((K + 1 : ℕ) : ℝ) - 1 = (K : ℕ) by push_cast; ring, Real.rpow_natCast,
          show ((K + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
          show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
        ring
    · rw [Set.indicator_of_notMem (show y ∉ Set.Iic x from hyx),
        Set.indicator_of_notMem (show y ∉ Set.Ioc 0 x from fun h' => hyx h'.2)]
  have hftc : ∫ y in (0 : ℝ)..x, g y =
      (-(Real.exp (-(r * x)) * ∑ j ∈ range (K + 1), (r * x) ^ j / j.factorial)) -
        (-(Real.exp (-(r * 0)) * ∑ j ∈ range (K + 1), (r * 0) ^ j / j.factorial)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_gammaTail K r y) ?_
    exact (by fun_prop : Continuous g).intervalIntegrable _ _
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_gammaMeasure_eq_integral ha hr, hint, hftc]
  rw [sum_range_succ' (fun j => (r * 0) ^ j / (j.factorial : ℝ))]
  simp

/-! ## The periodogram of white Gaussian noise -/

/-- The real (`false`) and imaginary (`true`) parts of the noise bins form one white family. -/
@[tmio T, powerlib_foundation] private theorem dft_noise_reIm {M : ℕ} {J : Type*} [Fintype J]
    {m : J → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j) (hlt : ∀ j, 2 * m j < M)
    {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) :
    iIndepFun (fun p : J × Bool => fun ω => ∑ k : Fin M, binCoeff M (m p.1) p.2 k * w k ω) P ∧
      ∀ p : J × Bool, HasLaw (fun ω => ∑ k : Fin M, binCoeff M (m p.1) p.2 k * w k ω)
        (gaussianReal 0 (v / (2 * M))) P := by
  have horth : ∀ p q : J × Bool, p ≠ q →
      ∑ k : Fin M, binCoeff M (m p.1) p.2 k * binCoeff M (m q.1) q.2 k = 0 := by
    intro p q hpq
    rw [sum_binCoeff (hpos _) (hpos _) (hlt _) (hlt _), ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hpq (Prod.ext (hm h1) h2)
  refine ⟨iIndepFun_sum_mul hind hlaw (fun p : J × Bool => binCoeff M (m p.1) p.2) horth,
    fun p => ?_⟩
  · have h := sum_binCoeff (hpos p.1) (hpos p.1) (hlt p.1) (hlt p.1) p.2 p.2
    simp only [and_self, ↓reduceIte] at h
    have hvar : v * (∑ k, binCoeff M (m p.1) p.2 k ^ 2).toNNReal = v / (2 * M) := by
      simp_rw [sq, h]
      ext
      simp [div_eq_mul_inv]
    have := hasLaw_sum_mul hind hlaw (binCoeff M (m p.1) p.2)
    rw [hvar] at this
    exact this

/-- **Circular Gaussian energy.** Under `N(0, s) ⊗ N(0, s)`, `s ≠ 0`, the squared modulus
`p₁² + p₂²` is exponential with rate `1/(2s)`. -/
@[tmio T, powerlib_foundation] theorem map_prod_gaussianReal_sq_add_sq {s : ℝ≥0} (hs : s ≠ 0) :
    ((gaussianReal 0 s).prod (gaussianReal 0 s)).map (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) =
      gammaMeasure 1 (1 / (2 * (s : ℝ))) := by
  rw [← (measurePreserving_finTwoArrow (gaussianReal 0 s)).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have : (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ∘ MeasurableEquiv.finTwoArrow =
      fun x : Fin 2 → ℝ => ∑ i, x i ^ 2 := by
    funext x; simp [Fin.sum_univ_two]
  rw [this, map_pi_gaussianReal_sum_sq hs]
  norm_num

/-- **Energy of the noise bins (Erlang law).** For white Gaussian noise `w_k ~ N(0, v)`, `v ≠ 0`,
and distinct bins `0 < m_j < M/2`, the bin energy `Σ_j |W_j|²` (`W_j` the scaled DFT at `m_j`) has
the gamma law of shape `|J|` and rate `M/v`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_sum_normSq_dft_noise {M : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] {m : J → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j)
    (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) :
    HasLaw (fun ω => ∑ j, normSq (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0))
      (gammaMeasure (Fintype.card J) (M / v)) P := by
  obtain ⟨hI, hL⟩ := dft_noise_reIm hm hpos hlt hind hlaw
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hM0 : 0 < M := by have := hlt j₀; omega
  have hs : v / (2 * (M : ℝ≥0)) ≠ 0 := by
    have : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
    exact div_ne_zero hv (mul_ne_zero two_ne_zero this)
  have h := hasLaw_sum_sq hs hI hL
  have hcard : ((Fintype.card (J × Bool) : ℕ) : ℝ) / 2 = Fintype.card J := by
    simp [Fintype.card_prod, Fintype.card_bool]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hrate : 1 / (2 * ((v / (2 * (M : ℝ≥0)) : ℝ≥0) : ℝ)) = M / v := by
    push_cast
    field_simp
  rw [hcard, hrate] at h
  have hre : ∀ j ω, ∑ k : Fin M, binCoeff M (m j) false k * w k ω =
      (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0).re := by
    intro j ω; rw [dft_re]; rfl
  have him : ∀ j ω, ∑ k : Fin M, binCoeff M (m j) true k * w k ω =
      (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0).im := by
    intro j ω; rw [dft_im]; rfl
  convert h using 2 with ω
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, hre, him, normSq_apply]
  ring

/-- **The periodogram of noise is exponential.** Each noise bin `W` at `0 < m < M/2` has
`|W|² ~ Exp(M/v)`, i.e. `I_m = M|W|²/v ~ Exp(1)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_normSq_dft_noise {M m : ℕ} (hm : 0 < m)
    (h2m : 2 * m < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) :
    HasLaw (fun ω => normSq (dft M (2 * Real.pi * m / M) (fun k => (w k ω : ℂ)) 0))
      (gammaMeasure 1 (M / v)) P := by
  have h := hasLaw_sum_normSq_dft_noise (J := Unit) (m := fun _ => m)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hm) (fun _ => h2m) hv hind hlaw
  simpa using h

/-- The periodogram of a real record `y` at bin `m` of the window `0, …, M − 1`:
`I_m(y) = M |Y_m|² = |Σ_{k<M} y_k e^{−2πimk/M}|² / M`, `Y_m = dft M (2πm/M) y 0` the scaled
DFT. For white noise of variance `v` it has mean `v` at `0 < m < M/2`. -/
def periodogram (M m : ℕ) (y : ℤ → ℝ) : ℝ :=
  M * normSq (dft M (2 * Real.pi * m / M) (fun k => (y k : ℂ)) 0)

/-- Linearity of the bin value in the record: `Y_m(x + w) = Y_m(x) + Y_m(w)`. -/
@[tmio T, powerlib_foundation] theorem dft_ofReal_add (M : ℕ) (θ : ℝ) (x y : ℤ → ℝ) :
    dft M θ (fun k => ((x k + y k : ℝ) : ℂ)) 0 =
      dft M θ (fun k => (x k : ℂ)) 0 + dft M θ (fun k => (y k : ℂ)) 0 := by
  rw [← powerlib.Signal.CrossSpectrum.dft_add]; simp only [Complex.ofReal_add]

/-- **Exact false-alarm probability of the energy (sum) test.** Record `y_k = x_k + w_k` with white
Gaussian noise `w_k ~ N(0, v)`, `v ≠ 0`, and a deterministic part `x` whose DFT vanishes at every
tested bin `m_j` (H0, `0 < m_j < M/2` distinct). For `γ ≥ 0`:
`P(Σ_j I_{m_j}(y) > γ v) = e^{−γ} Σ_{i<|J|} γ^i / i!`. -/
@[tmio T, powerlib_foundation] theorem sum_periodogram_falseAlarm {M : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] {m : J → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j)
    (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ℤ → ℝ}
    (hx : ∀ j, dft M (2 * Real.pi * m j / M) (fun k => (x k : ℂ)) 0 = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | γ * v < ∑ j, periodogram M (m j) (fun k => x k + w k ω)} =
      Real.exp (-γ) * ∑ i ∈ range (Fintype.card J), γ ^ i / i.factorial := by
  have h := hasLaw_sum_normSq_dft_noise hm hpos hlt hv hind hlaw
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hM : (0 : ℝ) < M := by have := hlt j₀; exact_mod_cast (show 0 < M by omega)
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hset : {ω | γ * v < ∑ j, periodogram M (m j) (fun k => x k + w k ω)} =
      {ω | (∑ j, normSq (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0)) ∈
        Set.Ioi (γ * v / M)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, periodogram, dft_ofReal_add, hx, zero_add,
      ← Finset.mul_sum]
    rw [div_lt_iff₀' hM]
  rw [hset, h.measureReal_eq (p := (· ∈ Set.Ioi (γ * v / M))) measurableSet_Ioi,
    show {y : ℝ | y ∈ Set.Ioi (γ * v / M)} = Set.Ioi (γ * v / M) from rfl,
    gammaMeasure_real_Ioi Fintype.card_pos (by positivity) (by positivity)]
  have : (M : ℝ) / v * (γ * v / M) = γ := by field_simp
  rw [this]

/-- **Exact false-alarm probability of the max test.** Same setting as
`sum_periodogram_falseAlarm`: `P(∃ j, I_{m_j}(y) > γ v) = 1 − (1 − e^{−γ})^{|J|}`. -/
@[tmio T, powerlib_foundation] theorem max_periodogram_falseAlarm {M : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] {m : J → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j)
    (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ℤ → ℝ}
    (hx : ∀ j, dft M (2 * Real.pi * m j / M) (fun k => (x k : ℂ)) 0 = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | ∃ j, γ * v < periodogram M (m j) (fun k => x k + w k ω)} =
      1 - (1 - Real.exp (-γ)) ^ Fintype.card J := by
  set B : J → Ω → ℝ := fun j ω => normSq (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0)
    with hB
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hM0 : 0 < M := by have := hlt j₀; omega
  have hP : IsProbabilityMeasure P := (hlaw ⟨0, hM0⟩).isProbabilityMeasure
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  set c := γ * v / M with hc
  have hc0 : 0 ≤ c := by positivity
  have hB1 : ∀ j, HasLaw (B j) (gammaMeasure 1 (M / v)) P := fun j =>
    hasLaw_normSq_dft_noise (hpos j) (hlt j) hv hind hlaw
  have hIB : iIndepFun B P :=
    (dft_noise_bins hm hpos hlt hind hlaw).1.comp (fun _ z => normSq z)
      (fun _ => Complex.continuous_normSq.measurable)
  have hset : {ω | ∃ j, γ * v < periodogram M (m j) (fun k => x k + w k ω)} =
      (⋂ j, B j ⁻¹' Set.Iic c)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Iic, not_forall, not_le, periodogram, dft_ofReal_add, hx, zero_add, hB, hc]
    refine exists_congr fun j => ?_
    rw [div_lt_iff₀' hMr]
  have hnull : NullMeasurableSet (⋂ j, B j ⁻¹' Set.Iic c) P :=
    NullMeasurableSet.iInter fun j => (hB1 j).aemeasurable.nullMeasurable measurableSet_Iic
  have hj : ∀ j, (P (B j ⁻¹' Set.Iic c)).toReal = 1 - Real.exp (-γ) := by
    intro j
    have := isProbabilityMeasure_gammaMeasure (a := 1) one_pos (div_pos hMr hv')
    have ht := gammaMeasure_real_Ioi (n := 1) one_pos (div_pos hMr hv') hc0
    rw [Nat.cast_one] at ht
    rw [← measureReal_def, show B j ⁻¹' Set.Iic c = {ω | B j ω ∈ Set.Iic c} from rfl,
      (hB1 j).measureReal_eq (p := (· ∈ Set.Iic c)) measurableSet_Iic,
      show {y : ℝ | y ∈ Set.Iic c} = Set.Iic c from rfl, ← Set.compl_Ioi,
      probReal_compl_eq_one_sub measurableSet_Ioi, ht]
    have : (M : ℝ) / v * c = γ := by rw [hc]; field_simp
    simp [this]
  rw [hset, probReal_compl_eq_one_sub₀ hnull, measureReal_def,
    hIB.meas_iInter (fun j => ⟨Set.Iic c, measurableSet_Iic, rfl⟩), ENNReal.toReal_prod]
  simp only [hj, Finset.prod_const, Finset.card_univ]

/-- **Union bound for the max test**: `P(∃ j, I_{m_j}(y) > γ v) ≤ |J| e^{−γ}` under H0. -/
@[tmio T, powerlib_foundation] theorem max_periodogram_falseAlarm_le {M : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] {m : J → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j)
    (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ℤ → ℝ}
    (hx : ∀ j, dft M (2 * Real.pi * m j / M) (fun k => (x k : ℂ)) 0 = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | ∃ j, γ * v < periodogram M (m j) (fun k => x k + w k ω)} ≤
      Fintype.card J * Real.exp (-γ) := by
  rw [max_periodogram_falseAlarm hm hpos hlt hv hind hlaw hx hγ]
  have h1 : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have := one_add_mul_le_pow (a := -Real.exp (-γ)) (by linarith [Real.exp_pos (-γ)])
    (Fintype.card J)
  rw [← sub_eq_add_neg] at this
  linarith


/-! ## Detection probability of the energy detector -/

/-- **Rotation invariance of the circular Gaussian law.** If `(X, Y) ~ N(0, s) ⊗ N(0, s)` and
`a² + b² = 1`, then `(aX + bY, −bX + aY) ~ N(0, s) ⊗ N(0, s)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_rotate {X Y : Ω → ℝ} {s : ℝ≥0}
    (h : HasLaw (fun ω => (X ω, Y ω)) ((gaussianReal 0 s).prod (gaussianReal 0 s)) P)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    HasLaw (fun ω => (a * X ω + b * Y ω, -b * X ω + a * Y ω))
      ((gaussianReal 0 s).prod (gaussianReal 0 s)) P := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX : HasLaw X (gaussianReal 0 s) P :=
    (⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩ :
      HasLaw Prod.fst (gaussianReal 0 s) ((gaussianReal 0 s).prod (gaussianReal 0 s))).comp h
  have hY : HasLaw Y (gaussianReal 0 s) P :=
    (⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩ :
      HasLaw Prod.snd (gaussianReal 0 s) ((gaussianReal 0 s).prod (gaussianReal 0 s))).comp h
  have hXY : IndepFun X Y P := (indepFun_iff_hasLaw_prodMk_prod hX hY).mpr h
  have hG : HasGaussianLaw (fun ω => (X ω, Y ω)) P :=
    IndepFun.hasGaussianLaw hX.hasGaussianLaw hY.hasGaussianLaw hXY
  set W : Bool → Ω → ℝ := fun b => if b then Y else X with hW
  have hWlaw : ∀ b, HasLaw (W b) (gaussianReal 0 s) P := by
    intro b; cases b
    · exact hX
    · exact hY
  have hcov : cov[X, Y; P] = 0 :=
    hXY.covariance_eq_zero hX.hasGaussianLaw.memLp_two hY.hasGaussianLaw.memLp_two
  have hWind : iIndepFun W P := by
    let L : ℝ × ℝ →L[ℝ] (Bool → ℝ) :=
      ContinuousLinearMap.pi fun b => if b then ContinuousLinearMap.snd ℝ ℝ ℝ
        else ContinuousLinearMap.fst ℝ ℝ ℝ
    have hGW : HasGaussianLaw (fun ω b => W b ω) P := by
      have := hG.map_fun L
      convert this using 2 with ω
      funext b
      cases b <;> simp [L, hW]
    refine hGW.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    cases i <;> cases j
    · exact absurd rfl hij
    · simpa [hW] using hcov
    · simpa [hW, covariance_comm] using hcov
    · exact absurd rfl hij
  set c : Bool → Bool → ℝ := fun k n => if k then (if n then a else -b) else (if n then b else a)
    with hc
  have horth : ∀ k l, k ≠ l → ∑ n, c k n * c l n = 0 := by
    intro k l hkl
    cases k <;> cases l <;> simp [hc] at hkl ⊢ <;> ring
  have hnorm : ∀ k, (s : ℝ≥0) * (∑ n, c k n ^ 2).toNNReal = s := by
    intro k
    have : ∑ n, c k n ^ 2 = 1 := by
      cases k <;> simp [hc] <;> linarith
    rw [this]; simp
  have hI := iIndepFun_sum_mul hWind hWlaw c horth
  have hL : ∀ k, HasLaw (fun ω => ∑ n, c k n * W n ω) (gaussianReal 0 s) P := by
    intro k
    have := hasLaw_sum_mul hWind hWlaw (c k)
    rwa [hnorm k] at this
  have hpair := (hI.indepFun (show false ≠ true by decide)).hasLaw_prod (hL false) (hL true)
  convert hpair using 2 with ω
  simp [hc, hW]
  constructor <;> ring

/-- The detection probability of the energy detector: for a line of bin amplitude `a` in
circular Gaussian noise of per-component variance `s` and energy threshold `t`,
`P_D(s, t, a) = P((a + X)² + Y² > t)`, `X, Y` i.i.d. `N(0, s)` (the Marcum function
`Q₁(a/√s, √(t/s))`; the law of `(a + X)² + Y²` is the noncentral, Rician-energy law). -/
def detectProb (s : ℝ≥0) (t a : ℝ) : ℝ :=
  ((gaussianReal 0 s).prod (gaussianReal 0 s)).real {p | t < (a + p.1) ^ 2 + p.2 ^ 2}

/-- **The energy of a line plus circular noise depends on the line only through `|c|`**:
if `(X, Y) ~ N(0, s) ⊗ N(0, s)` then `P(|c + (X + iY)|² > t) = P_D(s, t, |c|)`. -/
@[tmio T, powerlib_foundation] theorem prob_normSq_add_gt {X Y : Ω → ℝ} {s : ℝ≥0}
    (h : HasLaw (fun ω => (X ω, Y ω)) ((gaussianReal 0 s).prod (gaussianReal 0 s)) P)
    (c : ℂ) (t : ℝ) :
    P.real {ω | t < normSq (c + ⟨X ω, Y ω⟩)} = detectProb s t ‖c‖ := by
  obtain ⟨a, b, hab, hca, hcb⟩ : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ c.re = ‖c‖ * a ∧
      c.im = ‖c‖ * b := by
    by_cases hc : c = 0
    · exact ⟨1, 0, by norm_num, by simp [hc], by simp [hc]⟩
    · have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      refine ⟨c.re / ‖c‖, c.im / ‖c‖, ?_, by field_simp, by field_simp⟩
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hn),
        ← Complex.normSq_eq_norm_sq, normSq_apply]
      ring
  have hrot := hasLaw_rotate h hab
  have hset : {ω | t < normSq (c + ⟨X ω, Y ω⟩)} =
      {ω | (fun p : ℝ × ℝ => t < (‖c‖ + p.1) ^ 2 + p.2 ^ 2)
        (a * X ω + b * Y ω, -b * X ω + a * Y ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, normSq_apply, Complex.add_re, Complex.add_im, hca, hcb]
    have e : (‖c‖ * a + X ω) * (‖c‖ * a + X ω) + (‖c‖ * b + Y ω) * (‖c‖ * b + Y ω) =
        (‖c‖ + (a * X ω + b * Y ω)) ^ 2 + (-b * X ω + a * Y ω) ^ 2 := by
      linear_combination (‖c‖ ^ 2 - X ω ^ 2 - Y ω ^ 2) * hab
    rw [e]
  rw [hset, hrot.measureReal_eq (p := fun p : ℝ × ℝ => t < (‖c‖ + p.1) ^ 2 + p.2 ^ 2)
    (measurableSet_lt measurable_const (by fun_prop))]
  rfl

/-- **No line: exponential false-alarm law.** `P_D(s, t, 0) = e^{−t/(2s)}` for `t ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem detectProb_zero {s : ℝ≥0} (hs : s ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    detectProb s t 0 = Real.exp (-(t / (2 * s))) := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  have hr : (0 : ℝ) < 1 / (2 * (s : ℝ)) := by positivity
  have hq : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  have hset : {p : ℝ × ℝ | t < (0 + p.1) ^ 2 + p.2 ^ 2} =
      (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ⁻¹' Set.Ioi t := by
    ext p; simp
  have ht' := gammaMeasure_real_Ioi (n := 1) one_pos hr ht
  rw [Nat.cast_one] at ht'
  rw [detectProb, hset, ← map_measureReal_apply hq measurableSet_Ioi,
    map_prod_gaussianReal_sq_add_sq hs, ht']
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  congr 1; field_simp

/-- `P_D ≤ 1` (a probability). -/
@[tmio T, powerlib_foundation] theorem detectProb_le_one (s : ℝ≥0)
    (t a : ℝ) : detectProb s t a ≤ 1 := measureReal_le_one

/-- The Gaussian mass of an interval through the density. -/
@[tmio T, powerlib_foundation] private theorem gaussianReal_real_Icc {s : ℝ≥0} (hs : s ≠ 0)
    {l u : ℝ} (hlu : l ≤ u) :
    (gaussianReal 0 s).real (Set.Icc l u) = ∫ x in l..u, gaussianPDFReal 0 s x := by
  rw [intervalIntegral.integral_of_le hlu, ← integral_Icc_eq_integral_Ioc, measureReal_def,
    gaussianReal_apply 0 hs]
  simp only [gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 s).integrableOn
    (ae_of_all _ fun x => gaussianPDFReal_nonneg 0 s x),
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 s x)]

/-- **One-dimensional Anderson inequality.** For `d ≤ c ≤ 0` and `h ≥ 0`, the centred Gaussian
gives the window `[c − h, c + h]` at least the mass of `[d − h, d + h]`. -/
@[tmio T, powerlib_foundation] private theorem gaussianReal_real_Icc_mono {s : ℝ≥0} (hs : s ≠ 0)
    {c d h : ℝ} (hdc : d ≤ c)
    (hc : c ≤ 0) (hh : 0 ≤ h) :
    (gaussianReal 0 s).real (Set.Icc (d - h) (d + h)) ≤
      (gaussianReal 0 s).real (Set.Icc (c - h) (c + h)) := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  set f := gaussianPDFReal 0 s with hf
  have hfc : Continuous f := by rw [hf]; unfold gaussianPDFReal; fun_prop
  have hI : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y => hfc.intervalIntegrable x y
  rw [gaussianReal_real_Icc hs (by linarith), gaussianReal_real_Icc hs (by linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI (d - h) (c - h)) (hI (c - h) (d + h)),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (c - h) (d + h)) (hI (d + h) (c + h))]
  have e1 : ∫ x in d - h..c - h, f x = ∫ x in d..c, f (x - h) :=
    (intervalIntegral.integral_comp_sub_right f h).symm
  have e2 : ∫ x in d + h..c + h, f x = ∫ x in d..c, f (x + h) :=
    (intervalIntegral.integral_comp_add_right f h).symm
  rw [e1, e2]
  have : ∫ x in d..c, f (x - h) ≤ ∫ x in d..c, f (x + h) := by
    refine intervalIntegral.integral_mono_on hdc
      ((hfc.comp (by fun_prop : Continuous fun x : ℝ => x - h)).intervalIntegrable _ _)
      ((hfc.comp (by fun_prop : Continuous fun x : ℝ => x + h)).intervalIntegrable _ _)
      fun x hx => ?_
    have hx0 : x ≤ 0 := hx.2.trans hc
    simp only [hf, gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : (x + h) ^ 2 ≤ (x - h) ^ 2 := by nlinarith
    have h2 : 0 < 2 * (s : ℝ) := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact (div_le_div_iff_of_pos_right h2).mpr h1
  linarith

/-- The `x`-slice comparison: `N(0, s){x : (b + x)² ≤ u} ≤ N(0, s){x : (a + x)² ≤ u}`
for `0 ≤ a ≤ b`. -/
@[tmio T, powerlib_foundation] private theorem gaussianReal_sq_le_mono {s : ℝ≥0} (hs : s ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (u : ℝ) :
    gaussianReal 0 s {x | (b + x) ^ 2 ≤ u} ≤ gaussianReal 0 s {x | (a + x) ^ 2 ≤ u} := by
  rcases lt_or_ge u 0 with hu | hu
  · have : {x : ℝ | (b + x) ^ 2 ≤ u} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg (b + x)]
    rw [this, measure_empty]; exact bot_le
  · have hset : ∀ c : ℝ, {x : ℝ | (c + x) ^ 2 ≤ u} = Set.Icc (-c - √u) (-c + √u) := by
      intro c; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      rw [Real.sq_le hu]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset a, hset b, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def]
    exact gaussianReal_real_Icc_mono hs (by linarith) (by linarith) (Real.sqrt_nonneg u)

/-- **`P_D` is increasing in the line amplitude** (hence in the SNR `a²/(2s)`). -/
@[tmio T, powerlib_foundation] theorem detectProb_mono {s : ℝ≥0} (hs : s ≠ 0) (t : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    detectProb s t a ≤ detectProb s t b := by
  set ν := gaussianReal 0 s
  have hC : ∀ c : ℝ, {p : ℝ × ℝ | t < (c + p.1) ^ 2 + p.2 ^ 2} =
      {p : ℝ × ℝ | (c + p.1) ^ 2 + p.2 ^ 2 ≤ t}ᶜ := by
    intro c; ext p; simp
  have hm : ∀ c : ℝ, MeasurableSet {p : ℝ × ℝ | (c + p.1) ^ 2 + p.2 ^ 2 ≤ t} :=
    fun c => measurableSet_le (by fun_prop) measurable_const
  have hle : (ν.prod ν) {p : ℝ × ℝ | (b + p.1) ^ 2 + p.2 ^ 2 ≤ t} ≤
      (ν.prod ν) {p : ℝ × ℝ | (a + p.1) ^ 2 + p.2 ^ 2 ≤ t} := by
    rw [Measure.prod_apply_symm (hm b), Measure.prod_apply_symm (hm a)]
    refine lintegral_mono fun y => ?_
    have e : ∀ c : ℝ, (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | (c + p.1) ^ 2 + p.2 ^ 2 ≤ t} =
        {x | (c + x) ^ 2 ≤ t - y ^ 2} := by
      intro c; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor <;>
        intro h <;> linarith
    rw [e a, e b]
    exact gaussianReal_sq_le_mono hs ha hab _
  rw [detectProb, detectProb, hC a, hC b, probReal_compl_eq_one_sub (hm a),
    probReal_compl_eq_one_sub (hm b)]
  have := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hle
  rw [← measureReal_def, ← measureReal_def] at this
  linarith

/-- Gaussian lower-tail (Chernoff) bound: `N(0, s)(−∞, −δ] ≤ e^{−δ²/(2s)}` for `δ ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem gaussianReal_real_Iic_neg_le {s : ℝ≥0} (hs : s ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal 0 s).real (Set.Iic (-δ)) ≤ Real.exp (-(δ ^ 2 / (2 * s))) := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 s) (X := id) (t := -(δ / s)) (-δ)
    (by have : 0 ≤ δ / s := by positivity
        linarith) (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal] at h
  have e : Real.exp (- -(δ / s) * -δ) * Real.exp (0 * -(δ / s) + s * (-(δ / s)) ^ 2 / 2) =
      Real.exp (-(δ ^ 2 / (2 * s))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e] at h
  exact h

/-- **Closed lower bound for `P_D`** (Gaussian tail): for `a ≥ √t`,
`P_D(s, t, a) ≥ 1 − e^{−(a − √t)²/(2s)}`. -/
@[tmio T, powerlib_foundation] theorem detectProb_ge {s : ℝ≥0} (hs : s ≠ 0) {t a : ℝ}
    (ha : √t ≤ a) :
    1 - Real.exp (-((a - √t) ^ 2 / (2 * s))) ≤ detectProb s t a := by
  set ν := gaussianReal 0 s
  have hm : MeasurableSet {p : ℝ × ℝ | (a + p.1) ^ 2 + p.2 ^ 2 ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have hsub : {p : ℝ × ℝ | (a + p.1) ^ 2 + p.2 ^ 2 ≤ t} ⊆ Set.Iic (-(a - √t)) ×ˢ Set.univ := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true]
    have h1 : (a + p.1) ^ 2 ≤ t := by nlinarith [sq_nonneg p.2]
    have h2 : |a + p.1| ≤ √t := Real.abs_le_sqrt h1
    have h3 := le_abs_self (a + p.1)
    linarith
  have hle : (ν.prod ν).real {p : ℝ × ℝ | (a + p.1) ^ 2 + p.2 ^ 2 ≤ t} ≤
      ν.real (Set.Iic (-(a - √t))) := by
    refine (measureReal_mono hsub).trans_eq ?_
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hC : {p : ℝ × ℝ | t < (a + p.1) ^ 2 + p.2 ^ 2} =
      {p : ℝ × ℝ | (a + p.1) ^ 2 + p.2 ^ 2 ≤ t}ᶜ := by
    ext p; simp
  rw [detectProb, hC, probReal_compl_eq_one_sub hm]
  have := gaussianReal_real_Iic_neg_le hs (show 0 ≤ a - √t by linarith)
  linarith

/-- **Consistency: `P_D → 1` as the record grows.** For a fixed line amplitude `a > 0` at the bin,
noise variance `v ≠ 0` and normalised threshold `γ`, the detection probability of the single-bin
test on `M` samples, `P_D(v/(2M), γv/M, a)`, tends to `1` as `M → ∞`. -/
@[tmio T, powerlib_foundation] theorem tendsto_detectProb_atTop {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun M : ℕ => detectProb (v / (2 * M)) (γ * v / M) a) Filter.atTop
      (nhds 1) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hsq : Filter.Tendsto (fun M : ℕ => √(γ * v / M)) Filter.atTop (nhds 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (γ * v)).sqrt
    simpa using this
  have hr : Filter.Tendsto (fun M : ℕ => (a - √(γ * v / M)) ^ 2) Filter.atTop (nhds (a ^ 2)) := by
    have := (tendsto_const_nhds (x := a)).sub hsq
    simpa using this.pow 2
  have hlin : Filter.Tendsto (fun M : ℕ => (M : ℝ) / v) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hv' tendsto_natCast_atTop_atTop
  have hprod := hlin.atTop_mul_pos (by positivity) hr
  have hlow : Filter.Tendsto (fun M : ℕ => 1 - Real.exp (-((M : ℝ) / v * (a - √(γ * v / M)) ^ 2)))
      Filter.atTop (nhds 1) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hprod)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun M => detectProb_le_one _ _ _)
  have hev : ∀ᶠ M : ℕ in Filter.atTop, √(γ * v / M) ≤ a :=
    (hsq.eventually (gt_mem_nhds ha)).mono fun M h => h.le
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with M hM hM1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hs : v / (2 * (M : ℝ≥0)) ≠ 0 := by
    have : (M : ℝ≥0) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    exact div_ne_zero hv (mul_ne_zero two_ne_zero this)
  have h := detectProb_ge hs hM
  have e : (a - √(γ * v / M)) ^ 2 / (2 * ((v / (2 * (M : ℝ≥0)) : ℝ≥0) : ℝ)) =
      (M : ℝ) / v * (a - √(γ * v / M)) ^ 2 := by
    push_cast; field_simp
  rw [e] at h
  exact h

/-- **Single-bin test: exact detection probability.** Record `y_k = x_k + w_k` with white
Gaussian noise `w_k ~ N(0, v)` and a deterministic part `x`; bin `0 < m < M/2` with line content
`c = Y_m(x)` (scaled DFT). For every threshold `γ`: `P(I_m(y) > γv) = P_D(v/(2M), γv/M, |c|)`. -/
@[tmio T, powerlib_foundation] theorem periodogram_detectProb {M m : ℕ} (hm : 0 < m)
    (h2m : 2 * m < M) {w : ℤ → Ω → ℝ}
    {v : ℝ≥0} (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) (x : ℤ → ℝ) (γ : ℝ) :
    P.real {ω | γ * v < periodogram M m (fun k => x k + w k ω)} =
      detectProb (v / (2 * M)) (γ * v / M)
        ‖dft M (2 * Real.pi * m / M) (fun k => (x k : ℂ)) 0‖ := by
  have hpair := (dft_noise_bins (J := Unit) (m := fun _ => m)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hm) (fun _ => h2m) hind hlaw).2 ()
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [← prob_normSq_add_gt hpair]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, periodogram, dft_ofReal_add, Complex.eta]
  rw [div_lt_iff₀' hM]

/-- **Single-bin test: exact false-alarm probability.** If the deterministic part has no content
at the bin (`Y_m(x) = 0`, H0), then `P(I_m(y) > γv) = e^{−γ}` for `γ ≥ 0` and `v ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem periodogram_falseAlarm {M m : ℕ} (hm : 0 < m)
    (h2m : 2 * m < M) {w : ℤ → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ℤ → ℝ}
    (hx : dft M (2 * Real.pi * m / M) (fun k => (x k : ℂ)) 0 = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | γ * v < periodogram M m (fun k => x k + w k ω)} = Real.exp (-γ) := by
  have hM0 : 0 < M := by omega
  have hM : (0 : ℝ) < M := by exact_mod_cast hM0
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hs : v / (2 * (M : ℝ≥0)) ≠ 0 := by
    have : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
    exact div_ne_zero hv (mul_ne_zero two_ne_zero this)
  rw [periodogram_detectProb hm h2m hind hlaw, hx, norm_zero, detectProb_zero hs (by positivity)]
  congr 1
  push_cast
  field_simp

/-- **Detection bound for the max test**:
`P(∃ j, I_{m_j}(y) > γv) ≥ P_D(v/(2M), γv/M, |Y_{m_j}(x)|)` for every tested bin `j`. -/
@[tmio T, powerlib_foundation] theorem max_periodogram_detect_ge {M : ℕ} {J : Type*} {m : J → ℕ}
    (hpos : ∀ j, 0 < m j)
    (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) (x : ℤ → ℝ) (γ : ℝ) (j : J) :
    detectProb (v / (2 * M)) (γ * v / M) ‖dft M (2 * Real.pi * m j / M) (fun k => (x k : ℂ)) 0‖ ≤
      P.real {ω | ∃ j, γ * v < periodogram M (m j) (fun k => x k + w k ω)} := by
  have hP : IsProbabilityMeasure P := (hlaw ⟨0, by have := hlt j; omega⟩).isProbabilityMeasure
  rw [← periodogram_detectProb (hpos j) (hlt j) hind hlaw]
  exact measureReal_mono fun ω hω => ⟨j, hω⟩

/-- **Detection bound for the sum test**: `P(Σ_j I_{m_j}(y) > γv) ≥ P_D(v/(2M), γv/M,
|Y_{m_j}(x)|)` for every tested bin `j`. -/
@[tmio T, powerlib_foundation] theorem sum_periodogram_detect_ge {M : ℕ} {J : Type*} [Fintype J]
    {m : J → ℕ}
    (hpos : ∀ j, 0 < m j) (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) (x : ℤ → ℝ) (γ : ℝ) (j : J) :
    detectProb (v / (2 * M)) (γ * v / M) ‖dft M (2 * Real.pi * m j / M) (fun k => (x k : ℂ)) 0‖ ≤
      P.real {ω | γ * v < ∑ j, periodogram M (m j) (fun k => x k + w k ω)} := by
  have hP : IsProbabilityMeasure P := (hlaw ⟨0, by have := hlt j; omega⟩).isProbabilityMeasure
  rw [← periodogram_detectProb (hpos j) (hlt j) hind hlaw]
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans_le (Finset.single_le_sum (f := fun j => periodogram M (m j)
    (fun k => x k + w k ω)) (fun i _ => ?_) (Finset.mem_univ j))
  unfold periodogram
  exact mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _)

/-! ## Monotone likelihood ratio -/

/-- The phase-averaged likelihood ratio of a bin observation `z = (z₁, z₂)` (real and imaginary
part) for a line of known bin amplitude `A` and unknown phase uniform on `[0, 2π)` against noise
alone, in circular Gaussian noise of per-component variance `s` (`φ_s` the `N(0, s)` density):
`Λ(z) = (1/2π) ∫₀^{2π} φ_s(z₁ − A cos ϑ) φ_s(z₂ − A sin ϑ) dϑ / (φ_s(z₁) φ_s(z₂))`. -/
def phaseAvgLR (s : ℝ≥0) (A : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ ϑ in (0 : ℝ)..2 * Real.pi, gaussianPDFReal 0 s (z.1 - A * Real.cos ϑ) *
    gaussianPDFReal 0 s (z.2 - A * Real.sin ϑ)) /
      (2 * Real.pi * (gaussianPDFReal 0 s z.1 * gaussianPDFReal 0 s z.2))

/-- `∫₀^{2π} e^{x cos ϑ} dϑ = ∫₀^{2π} cosh(x cos ϑ) dϑ`. -/
@[tmio T, powerlib_foundation] private theorem integral_exp_cos_eq_cosh (x : ℝ) :
    ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (x * Real.cos ϑ) =
      ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.cosh (x * Real.cos ϑ) := by
  have hper : Function.Periodic (fun ϑ => Real.exp (x * Real.cos ϑ)) (2 * Real.pi) := by
    intro ϑ; simp [Real.cos_add_two_pi]
  have hshift : ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (x * Real.cos (ϑ + Real.pi)) =
      ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (x * Real.cos ϑ) := by
    rw [intervalIntegral.integral_comp_add_right (fun ϑ => Real.exp (x * Real.cos ϑ)),
      zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring,
      hper.intervalIntegral_add_eq Real.pi 0, zero_add]
  have hneg : ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (-(x * Real.cos ϑ)) =
      ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (x * Real.cos ϑ) := by
    rw [← hshift]
    congr 1; funext ϑ; rw [Real.cos_add_pi]; ring_nf
  have hc : Continuous fun ϑ => Real.exp (x * Real.cos ϑ) := by fun_prop
  have hc' : Continuous fun ϑ => Real.exp (-(x * Real.cos ϑ)) := by fun_prop
  simp_rw [Real.cosh_eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _), hneg]
  ring

/-- Rotation: `∫₀^{2π} e^{k(z₁ cos ϑ + z₂ sin ϑ)} dϑ = ∫₀^{2π} e^{k|z| cos ϑ} dϑ`. -/
@[tmio T, powerlib_foundation] private theorem integral_exp_rotate (k z₁ z₂ : ℝ) :
    ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (k * (z₁ * Real.cos ϑ + z₂ * Real.sin ϑ)) =
      ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.exp (k * √(z₁ ^ 2 + z₂ ^ 2) * Real.cos ϑ) := by
  set z : ℂ := ⟨z₁, z₂⟩
  set α := Complex.arg z
  have hr : ‖z‖ = √(z₁ ^ 2 + z₂ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  have h1 : z₁ = ‖z‖ * Real.cos α := (Complex.norm_mul_cos_arg z).symm
  have h2 : z₂ = ‖z‖ * Real.sin α := (Complex.norm_mul_sin_arg z).symm
  set g : ℝ → ℝ := fun ϑ => Real.exp (k * ‖z‖ * Real.cos ϑ) with hg
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro ϑ; simp [hg, Real.cos_add_two_pi]
  have e : ∀ ϑ, Real.exp (k * (z₁ * Real.cos ϑ + z₂ * Real.sin ϑ)) = g (ϑ - α) := by
    intro ϑ
    simp only [hg, Real.cos_sub]
    rw [h1, h2]
    congr 1; ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right g α, zero_sub,
    show 2 * Real.pi - α = -α + 2 * Real.pi by ring, hper.intervalIntegral_add_eq (-α) 0,
    zero_add]
  simp only [hg, hr]

/-- `r ↦ ∫₀^{2π} cosh(k r cos ϑ) dϑ` is strictly increasing on `r ≥ 0` for `k ≠ 0`. -/
@[tmio T, powerlib_foundation] private theorem integral_cosh_strictMono {k r r' : ℝ} (hk : k ≠ 0)
    (hr : 0 ≤ r) (hrr : r < r') :
    ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.cosh (k * r * Real.cos ϑ) <
      ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.cosh (k * r' * Real.cos ϑ) := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) (by fun_prop) (by fun_prop) (fun ϑ _ => ?_) ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
  · rw [Real.cosh_le_cosh]
    simp only [abs_mul]
    rw [abs_of_nonneg hr, abs_of_nonneg (hr.trans hrr.le)]
    gcongr
  · rw [Real.cos_zero, mul_one, mul_one, Real.cosh_lt_cosh, abs_mul, abs_mul,
      abs_of_nonneg hr, abs_of_nonneg (hr.trans hrr.le)]
    exact mul_lt_mul_of_pos_left hrr (abs_pos.mpr hk)

/-- **The phase-averaged likelihood ratio in closed form**:
`Λ(z) = e^{−A²/(2s)} (1/2π) ∫₀^{2π} cosh((A|z|/s) cos ϑ) dϑ` (`= e^{−A²/(2s)} I₀(A|z|/s)`). -/
@[tmio T, powerlib_foundation] theorem phaseAvgLR_eq {s : ℝ≥0} (hs : s ≠ 0) (A : ℝ) (z : ℝ × ℝ) :
    phaseAvgLR s A z = Real.exp (-(A ^ 2 / (2 * s))) / (2 * Real.pi) *
      ∫ ϑ in (0 : ℝ)..2 * Real.pi, Real.cosh (A / s * √(z.1 ^ 2 + z.2 ^ 2) * Real.cos ϑ) := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  set D := gaussianPDFReal 0 s z.1 * gaussianPDFReal 0 s z.2 with hD
  have hD0 : 0 < D := mul_pos (gaussianPDFReal_pos 0 s z.1 hs) (gaussianPDFReal_pos 0 s z.2 hs)
  have e : ∀ ϑ, gaussianPDFReal 0 s (z.1 - A * Real.cos ϑ) *
      gaussianPDFReal 0 s (z.2 - A * Real.sin ϑ) = D * Real.exp (-(A ^ 2 / (2 * s))) *
        Real.exp (A / s * (z.1 * Real.cos ϑ + z.2 * Real.sin ϑ)) := by
    intro ϑ
    simp only [hD, gaussianPDFReal, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq ϑ
    have key : -(z.1 - A * Real.cos ϑ) ^ 2 / (2 * s) + -(z.2 - A * Real.sin ϑ) ^ 2 / (2 * s) =
        -z.1 ^ 2 / (2 * s) + -z.2 ^ 2 / (2 * s) + -(A ^ 2 / (2 * s)) +
          A / s * (z.1 * Real.cos ϑ + z.2 * Real.sin ϑ) := by
      field_simp
      linear_combination (-A ^ 2) * hcs
    set C := (√(2 * Real.pi * s))⁻¹
    calc C * Real.exp (-(z.1 - A * Real.cos ϑ) ^ 2 / (2 * s)) *
          (C * Real.exp (-(z.2 - A * Real.sin ϑ) ^ 2 / (2 * s)))
        = C * C * Real.exp (-(z.1 - A * Real.cos ϑ) ^ 2 / (2 * s) +
            -(z.2 - A * Real.sin ϑ) ^ 2 / (2 * s)) := by rw [Real.exp_add]; ring
      _ = _ := by rw [key]; simp only [Real.exp_add]; ring
  rw [phaseAvgLR]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_rotate, integral_exp_cos_eq_cosh, ← hD]
  field_simp

/-- **Monotone likelihood ratio.** For a line of known bin amplitude `A ≠ 0` and unknown uniform
phase in circular Gaussian noise (`s ≠ 0`), the phase-averaged likelihood ratio is a strictly
increasing function of the bin energy: `Λ(z) < Λ(z') ↔ |z|² < |z'|²`. Hence every likelihood-ratio
test `Λ > κ` is an energy (periodogram) test. -/
@[tmio T, powerlib_foundation] theorem phaseAvgLR_lt_iff {s : ℝ≥0} (hs : s ≠ 0) {A : ℝ}
    (hA : A ≠ 0) (z z' : ℝ × ℝ) :
    phaseAvgLR s A z < phaseAvgLR s A z' ↔ z.1 ^ 2 + z.2 ^ 2 < z'.1 ^ 2 + z'.2 ^ 2 := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  have hk : A / s ≠ 0 := div_ne_zero hA hs'.ne'
  have hc : 0 < Real.exp (-(A ^ 2 / (2 * s))) / (2 * Real.pi) := by positivity
  have hmono : ∀ u u' : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 < u'.1 ^ 2 + u'.2 ^ 2 →
      phaseAvgLR s A u < phaseAvgLR s A u' := by
    intro u u' h
    rw [phaseAvgLR_eq hs, phaseAvgLR_eq hs]
    exact mul_lt_mul_of_pos_left (integral_cosh_strictMono hk (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt (by positivity) h)) hc
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.mp h').lt_or_eq with h'' | h''
    · exact lt_asymm h (hmono _ _ h'')
    · rw [phaseAvgLR_eq hs, phaseAvgLR_eq hs, h''] at h
      exact lt_irrefl _ h
  · exact hmono z z'

/-! ## Unknown noise variance: the CFAR ratio test -/

/-- **Ratio of independent gamma energies.** If `E ~ Exp(b)` (`Gamma(1, b)`) and
`G ~ Gamma(α, b)` are independent, then `P(E > tG) = (1 + t)^{−α}` for `t ≥ 0`; the law does not
depend on the common rate `b` (the `F(2, 2α)` tail of `E/(G/α)`). -/
@[tmio T, powerlib_foundation] theorem prob_mul_lt_of_gamma {E G : Ω → ℝ} {α b : ℝ} (hα : 0 < α)
    (hb : 0 < b)
    (hE : HasLaw E (gammaMeasure 1 b) P) (hG : HasLaw G (gammaMeasure α b) P)
    (hEG : IndepFun E G P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t * G ω < E ω} = (1 + t) ^ (-α) := by
  have := isProbabilityMeasure_gammaMeasure one_pos hb
  have := isProbabilityMeasure_gammaMeasure hα hb
  have hP : IsProbabilityMeasure P := hE.isProbabilityMeasure
  have hpair := hEG.hasLaw_prod hE hG
  have hS : MeasurableSet {p : ℝ × ℝ | t * p.2 < p.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [hpair.measureReal_eq (p := fun p : ℝ × ℝ => t * p.2 < p.1) hS, measureReal_def,
    Measure.prod_apply_symm hS]
  -- the slice measures
  set h : ℝ → ℝ := fun g => gammaPDFReal α b g * Real.exp (-(b * t * g)) with hh
  have hslice : ∀ g : ℝ, gammaPDF α b g * gammaMeasure 1 b ((fun x => (x, g)) ⁻¹'
      {p : ℝ × ℝ | t * p.2 < p.1}) = ENNReal.ofReal (h g) := by
    intro g
    rcases lt_or_ge g 0 with hg | hg
    · rw [gammaPDF_of_neg hg, zero_mul, hh]
      simp only [gammaPDFReal, ite_eq_right (not_le.mpr hg), zero_mul, ENNReal.ofReal_zero]
    · have hpre : (fun x => (x, g)) ⁻¹' {p : ℝ × ℝ | t * p.2 < p.1} = Set.Ioi (t * g) := by
        ext x; simp
      have htail := gammaMeasure_real_Ioi (n := 1) one_pos hb (show 0 ≤ t * g by positivity)
      rw [Nat.cast_one] at htail
      simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one] at htail
      rw [hpre, ← ofReal_measureReal, htail, gammaPDF, ← ENNReal.ofReal_mul
        (gammaPDFReal_nonneg hα hb g), hh, show b * (t * g) = b * t * g by ring]
  have hmeas : Measurable (gammaPDF α b) := (measurable_gammaPDFReal α b).ennreal_ofReal
  rw [show gammaMeasure α b = volume.withDensity (gammaPDF α b) from rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  simp_rw [hslice]
  have hpdf : Integrable (gammaPDFReal α b) := by
    refine ⟨(measurable_gammaPDFReal α b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg hα hb))]
    have := lintegral_gammaPDF_eq_one hα hb
    simp only [gammaPDF] at this
    rw [this]; exact ENNReal.one_lt_top
  have hh0 : ∀ g, 0 ≤ h g := fun g => mul_nonneg (gammaPDFReal_nonneg hα hb g) (Real.exp_pos _).le
  have hhi : Integrable h := by
    refine hpdf.mono (by rw [hh]; fun_prop) (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hh0 g), Real.norm_of_nonneg (gammaPDFReal_nonneg hα hb g)]
    rcases lt_or_ge g 0 with hg | hg
    · simp [hh, gammaPDFReal, ite_eq_right (not_le.mpr hg)]
    · rw [hh]
      exact mul_le_of_le_one_right (gammaPDFReal_nonneg hα hb g)
        (Real.exp_le_one_iff.mpr (by have : 0 ≤ b * t * g := by positivity
                                     linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal hhi (ae_of_all _ hh0),
    ENNReal.toReal_ofReal (integral_nonneg hh0)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0) (fun g hg => by
      simp only [Set.mem_Ici, not_le] at hg
      simp [hh, gammaPDFReal, ite_eq_right (not_le.mpr hg)]),
    integral_Ici_eq_integral_Ioi]
  have hr : 0 < b * (1 + t) := by positivity
  have e : ∀ g ∈ Set.Ioi (0 : ℝ), h g = b ^ α / Real.Gamma α *
      (g ^ (α - 1) * Real.exp (-(b * (1 + t) * g))) := by
    intro g hg
    have hg' : 0 ≤ g := le_of_lt hg
    simp only [hh, gammaPDFReal, ite_eq_left hg']
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [Real.div_rpow zero_le_one hr.le, Real.one_rpow, Real.mul_rpow hb.le (by positivity),
    Real.rpow_neg (by positivity)]
  field_simp

/-- **CFAR ratio test for unknown noise variance: exact false-alarm probability.** Test bin
`m none` and `L = |R| ≥ 1` reference bins `m (some r)`, all distinct in `(0, M/2)`; record
`y = x + w`, `x` without content at any of these bins (H0), white Gaussian noise of unknown
variance `v ≠ 0`. Comparing the test periodogram with the mean reference periodogram,
`P(c Σ_r I_{m_r}(y) < L · I_{m₀}(y)) = (1 + c/L)^{−L}` for every `c ≥ 0`, whatever `v`. -/
@[tmio T, powerlib_foundation] theorem cfar_falseAlarm {M : ℕ} {R : Type*} [Fintype R]
    [Nonempty R] {m : Option R → ℕ}
    (hm : Function.Injective m) (hpos : ∀ j, 0 < m j) (hlt : ∀ j, 2 * m j < M)
    {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ℤ → ℝ}
    (hx : ∀ j, dft M (2 * Real.pi * m j / M) (fun k => (x k : ℂ)) 0 = 0) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | c * ∑ r, periodogram M (m (some r)) (fun k => x k + w k ω) <
        Fintype.card R * periodogram M (m none) (fun k => x k + w k ω)} =
      (1 + c / Fintype.card R) ^ (-(Fintype.card R : ℝ)) := by
  set B : Option R → Ω → ℝ := fun j ω =>
    normSq (dft M (2 * Real.pi * m j / M) (fun k => (w k ω : ℂ)) 0) with hB
  have hM0 : 0 < M := by have := hlt none; omega
  have hM : (0 : ℝ) < M := by exact_mod_cast hM0
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hL : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hE : HasLaw (B none) (gammaMeasure 1 (M / v)) P :=
    hasLaw_normSq_dft_noise (hpos none) (hlt none) hv hind hlaw
  have hG : HasLaw (fun ω => ∑ r, B (some r) ω) (gammaMeasure (Fintype.card R) (M / v)) P :=
    hasLaw_sum_normSq_dft_noise (m := fun r => m (some r)) (hm.comp (Option.some_injective R))
      (fun r => hpos _) (fun r => hlt _) hv hind hlaw
  have hIB : iIndepFun B P :=
    (dft_noise_bins hm hpos hlt hind hlaw).1.comp (fun _ z => normSq z)
      (fun _ => Complex.continuous_normSq.measurable)
  have hBm : ∀ j, AEMeasurable (B j) P := fun j =>
    (hasLaw_normSq_dft_noise (hpos j) (hlt j) hv hind hlaw).aemeasurable
  have hEG : IndepFun (∑ j ∈ Finset.univ.map (Function.Embedding.some), B j) (B none) P :=
    hIB.indepFun_finsetSum_of_notMem₀ hBm (by simp)
  have hsum : (∑ j ∈ Finset.univ.map (Function.Embedding.some), B j) =
      fun ω => ∑ r, B (some r) ω := by
    funext ω; rw [Finset.sum_apply, Finset.sum_map]; rfl
  rw [hsum] at hEG
  have hset : {ω | c * ∑ r, periodogram M (m (some r)) (fun k => x k + w k ω) <
      Fintype.card R * periodogram M (m none) (fun k => x k + w k ω)} =
      {ω | c / Fintype.card R * (∑ r, B (some r) ω) < B none ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, periodogram, dft_ofReal_add, hx, zero_add, hB,
      ← Finset.mul_sum]
    rw [mul_left_comm c, mul_left_comm (Fintype.card R : ℝ), mul_lt_mul_iff_of_pos_left hM,
      div_mul_eq_mul_div, div_lt_iff₀' hL]
  rw [hset, prob_mul_lt_of_gamma (by exact_mod_cast hL) (div_pos hM hv') hE hG hEG.symm
    (by positivity)]

end powerlib.Stochastic.LineDetection
