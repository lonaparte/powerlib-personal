import theorem.Stochastic.Cyclostationary
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-! # Estimating a cyclic correlation from one finite record

The cyclic correlation `R^α` of a cyclostationary record is defined by a limit of cyclic means
of exact statistics (`theorem/Stochastic/Cyclostationary.lean`). A detector sees one finite
record: from samples `Z_m(ω)` (for instance the lag products `x(t_m + τ) x(t_m)` of one
realization) it forms `R̂_K = (1/K) Σ_{m<K} Z_m e^{−iαm}` (`Cyclo.cyclicMeanSeq` applied to the
record). This module bounds its error: if the products are square integrable and have short
memory (covariance row sums `Σ_{n<K} |Cov(Z_m, Z_n)| ≤ S`), every weighted record sum with weights
`|c_m| ≤ 1` has variance `≤ K S` (`variance_weighted_le`), and Chebyshev's inequality on the real
and imaginary parts gives `P(‖R̂_K − R̄_K‖ ≥ η) ≤ 4S/(Kη²)` around the mean
`R̄_K = (1/K) Σ E Z_m e^{−iαm}` (`cyclicEst_dev_le`). With the deterministic bias
`‖R̄_K − R^α‖ ≤ b` this is an error bound for the limit (`cyclicEst_error_le`), and a threshold
test on `‖R̂_K‖` is a classifier stage with explicit false-alarm and miss probabilities
(`cyclicEst_test`).

Scope.
* Real samples `Z_m` on an arbitrary probability space, square integrable; record length
  `K ≥ 1`; any cyclic frequency `α` (radians per sample). The short-memory constant `S` is a
  hypothesis here; for the lag products of a centred Gaussian process with exponentially decaying
  covariance, in particular of the state of a stable linear (periodic) SDE from rest or in the
  periodic regime, it is derived from Gaussian fourth moments
  (`Stochastic.Isserlis.covariance_mul_mul`) in `theorem/Stochastic/CyclicEstimatorGaussian.lean`
  (`rowSum_cov_lagProduct_le`, `lagRecord_shortMemory`, `cyclicEst_test_lagRecord`).
* Chebyshev-type (second-moment) bounds, rate `1/K`; no exponential (Chernoff) bound.
* Generic mathematics; no model family, no measured record.

Source: W. A. Gardner, *Cyclostationarity in Communications and Signal Processing*, IEEE Press
(1994) (consistency of cyclic correlation estimators); H. L. Hurd, A. Miamee, *Periodically
Correlated Random Sequences*, Wiley (2007); ambient-data detection in IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §3.6 and the ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026). Mathlib: `ProbabilityTheory.variance_fun_sum'`,
`ProbabilityTheory.meas_ge_le_variance_div_sq`.

Results.
* `variance_weighted_le` — `Var(Σ_{m<K} c_m Z_m) ≤ K S` for `|c_m| ≤ 1`.
* `cyclicEst_dev_le` — `P(‖R̂_K − R̄_K‖ ≥ η) ≤ 4S/(Kη²)`.
* `cyclicEst_error_le` — `‖R̄_K − R‖ ≤ b` gives `P(‖R̂_K − R‖ ≥ b + η) ≤ 4S/(Kη²)`.
* `cyclicEst_test` — false-alarm probability `≤ 4S/(K(γ − b)²)` when `‖R̄_K‖ ≤ b < γ`, miss
  probability `≤ 4S/(Kη²)` when `‖R̄_K‖ ≥ γ + η`.
-/

noncomputable section
namespace powerlib.Stochastic.CyclicEstimator

open MeasureTheory ProbabilityTheory Complex Finset
open powerlib.Stochastic.Cyclo

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → ℝ}

/-- **Variance of a weighted record sum under short memory.** If every sample is square
integrable and the covariance row sums are bounded, `Σ_{n<K} |Cov(Z_m, Z_n)| ≤ S` for `m < K`,
then for weights `|c_m| ≤ 1`: `Var(Σ_{m<K} c_m Z_m) ≤ K S`. -/
@[tmio T, powerlib_foundation] theorem variance_weighted_le (hZ : ∀ m, MemLp (Z m) 2 μ)
    {K : ℕ} {S : ℝ} (hS : ∀ m < K, ∑ n ∈ range K, |cov[Z m, Z n; μ]| ≤ S) {c : ℕ → ℝ}
    (hc : ∀ m, |c m| ≤ 1) :
    Var[fun ω => ∑ m ∈ range K, c m * Z m ω; μ] ≤ K * S := by
  rw [variance_fun_sum' fun m _ => (hZ m).const_mul (c m)]
  have hrow : ∀ m ∈ range K, ∑ n ∈ range K, cov[fun ω => c m * Z m ω, fun ω => c n * Z n ω; μ]
      ≤ S := fun m hm => by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hS m (mem_range.1 hm))
    rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := hc m
    have h2 := hc n
    have h3 := abs_nonneg (cov[Z m, Z n; μ])
    calc |c m| * |c n| * |cov[Z m, Z n; μ]| ≤ 1 * 1 * |cov[Z m, Z n; μ]| := by gcongr
      _ = _ := by ring
  calc ∑ m ∈ range K, ∑ n ∈ range K, cov[fun ω => c m * Z m ω, fun ω => c n * Z n ω; μ]
      ≤ ∑ _m ∈ range K, S := Finset.sum_le_sum hrow
    _ = K * S := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The estimator over the record: `R̂_K = (1/K) Σ_{m<K} Z_m e^{−iαm}`, its real and imaginary
parts. -/
@[tmio T, powerlib_foundation] private theorem cyclicMeanSeq_re_im (a : ℕ → ℝ) (α : ℝ) (K : ℕ) :
    cyclicMeanSeq a α K = ((K : ℝ)⁻¹ * ∑ m ∈ range K, Real.cos (α * m) * a m : ℝ) -
      ((K : ℝ)⁻¹ * ∑ m ∈ range K, Real.sin (α * m) * a m : ℝ) * I := by
  unfold cyclicMeanSeq
  push_cast
  rw [mul_assoc ((K : ℂ)⁻¹) _ I, ← mul_sub]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show -((α : ℂ) * m * I) = (-((α : ℂ) * m)) * I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  ring

/-- **Error bound of the record estimator of a cyclic correlation.** Let the record products
`Z_m` (for instance `x(t_m + τ) x(t_m)` on a sampled record) be square integrable with covariance
row sums `≤ S` (short memory). Then the estimator `R̂_K = cyclicMeanSeq (Z · ω) α K` deviates
from its mean `R̄_K = cyclicMeanSeq (E Z) α K` by `η > 0` or more with probability at most
`4S/(Kη²)` (Chebyshev on the real and imaginary parts). -/
@[tmio T, powerlib_foundation] theorem cyclicEst_dev_le (hZ : ∀ m, MemLp (Z m) 2 μ) {K : ℕ}
    (hK : 0 < K) {S : ℝ} (hS : ∀ m < K, ∑ n ∈ range K, |cov[Z m, Z n; μ]| ≤ S) (α : ℝ)
    {η : ℝ} (hη : 0 < η) :
    μ {ω | η ≤ ‖cyclicMeanSeq (fun m => Z m ω) α K - cyclicMeanSeq (fun m => μ[Z m]) α K‖} ≤
      ENNReal.ofReal (4 * S / (K * η ^ 2)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set X : Ω → ℝ := fun ω => (K : ℝ)⁻¹ * ∑ m ∈ range K, Real.cos (α * m) * Z m ω with hX
  set Y : Ω → ℝ := fun ω => (K : ℝ)⁻¹ * ∑ m ∈ range K, Real.sin (α * m) * Z m ω with hY
  have hint : ∀ m, Integrable (Z m) μ := fun m => (hZ m).integrable one_le_two
  have hXm : MemLp X 2 μ := (memLp_finsetSum _ fun m _ => (hZ m).const_mul _).const_mul _
  have hYm : MemLp Y 2 μ := (memLp_finsetSum _ fun m _ => (hZ m).const_mul _).const_mul _
  have hEX : μ[X] = (K : ℝ)⁻¹ * ∑ m ∈ range K, Real.cos (α * m) * μ[Z m] := by
    rw [hX, integral_const_mul, integral_finsetSum _ fun m _ => (hint m).const_mul _]
    simp only [integral_const_mul]
  have hEY : μ[Y] = (K : ℝ)⁻¹ * ∑ m ∈ range K, Real.sin (α * m) * μ[Z m] := by
    rw [hY, integral_const_mul, integral_finsetSum _ fun m _ => (hint m).const_mul _]
    simp only [integral_const_mul]
  have hVX : Var[X; μ] ≤ S / K := by
    have h := variance_weighted_le hZ hS (c := fun m => Real.cos (α * m))
      (fun m => Real.abs_cos_le_one _)
    rw [hX, variance_const_mul, inv_pow]
    calc ((K : ℝ) ^ 2)⁻¹ * Var[fun ω => ∑ m ∈ range K, Real.cos (α * m) * Z m ω; μ]
        ≤ ((K : ℝ) ^ 2)⁻¹ * (K * S) := by gcongr
      _ = S / K := by field_simp
  have hVY : Var[Y; μ] ≤ S / K := by
    have h := variance_weighted_le hZ hS (c := fun m => Real.sin (α * m))
      (fun m => Real.abs_sin_le_one _)
    rw [hY, variance_const_mul, inv_pow]
    calc ((K : ℝ) ^ 2)⁻¹ * Var[fun ω => ∑ m ∈ range K, Real.sin (α * m) * Z m ω; μ]
        ≤ ((K : ℝ) ^ 2)⁻¹ * (K * S) := by gcongr
      _ = S / K := by field_simp
  have hc : 0 < η / Real.sqrt 2 := by positivity
  have hsub : {ω | η ≤ ‖cyclicMeanSeq (fun m => Z m ω) α K -
      cyclicMeanSeq (fun m => μ[Z m]) α K‖} ⊆
      {ω | η / Real.sqrt 2 ≤ |X ω - μ[X]|} ∪ {ω | η / Real.sqrt 2 ≤ |Y ω - μ[Y]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rw [cyclicMeanSeq_re_im, cyclicMeanSeq_re_im] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have e : ((K : ℝ)⁻¹ * ∑ m ∈ range K, Real.cos (α * m) * Z m ω : ℝ) -
        ((K : ℝ)⁻¹ * ∑ m ∈ range K, Real.sin (α * m) * Z m ω : ℝ) * I -
        (((K : ℝ)⁻¹ * ∑ m ∈ range K, Real.cos (α * m) * μ[Z m] : ℝ) -
        ((K : ℝ)⁻¹ * ∑ m ∈ range K, Real.sin (α * m) * μ[Z m] : ℝ) * I) =
        ((X ω - μ[X] : ℝ) : ℂ) - ((Y ω - μ[Y] : ℝ) : ℂ) * I := by
      rw [hEX, hEY, hX, hY]; push_cast; ring
    rw [e] at hω
    have hn : ‖((X ω - μ[X] : ℝ) : ℂ) - ((Y ω - μ[Y] : ℝ) : ℂ) * I‖ ^ 2 =
        (X ω - μ[X]) ^ 2 + (Y ω - μ[Y]) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h2 : (η / Real.sqrt 2) ^ 2 = η ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hx : (X ω - μ[X]) ^ 2 < η ^ 2 / 2 := by
      rw [← h2, ← sq_abs]; exact pow_lt_pow_left₀ hnot.1 (abs_nonneg _) two_ne_zero
    have hy : (Y ω - μ[Y]) ^ 2 < η ^ 2 / 2 := by
      rw [← h2, ← sq_abs]; exact pow_lt_pow_left₀ hnot.2 (abs_nonneg _) two_ne_zero
    have : η ^ 2 ≤ ‖((X ω - μ[X] : ℝ) : ℂ) - ((Y ω - μ[Y] : ℝ) : ℂ) * I‖ ^ 2 :=
      pow_le_pow_left₀ hη.le hω 2
    linarith
  have h2 : (η / Real.sqrt 2) ^ 2 = η ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hb : ∀ V : ℝ, V ≤ S / K → V / (η / Real.sqrt 2) ^ 2 ≤ 2 * S / (K * η ^ 2) :=
    fun V hV => by
      rw [h2]
      calc V / (η ^ 2 / 2) = 2 * V / η ^ 2 := by field_simp
        _ ≤ 2 * (S / K) / η ^ 2 := by gcongr
        _ = 2 * S / (K * η ^ 2) := by field_simp
  calc _ ≤ μ ({ω | η / Real.sqrt 2 ≤ |X ω - μ[X]|} ∪ {ω | η / Real.sqrt 2 ≤ |Y ω - μ[Y]|}) :=
        measure_mono hsub
    _ ≤ μ {ω | η / Real.sqrt 2 ≤ |X ω - μ[X]|} + μ {ω | η / Real.sqrt 2 ≤ |Y ω - μ[Y]|} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Var[X; μ] / (η / Real.sqrt 2) ^ 2) +
        ENNReal.ofReal (Var[Y; μ] / (η / Real.sqrt 2) ^ 2) :=
        add_le_add (meas_ge_le_variance_div_sq hXm hc) (meas_ge_le_variance_div_sq hYm hc)
    _ ≤ ENNReal.ofReal (2 * S / (K * η ^ 2)) + ENNReal.ofReal (2 * S / (K * η ^ 2)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (hb _ hVX)) (ENNReal.ofReal_le_ofReal (hb _ hVY))
    _ = ENNReal.ofReal (4 * S / (K * η ^ 2)) := by
        have hS0 : 0 ≤ 2 * S / (K * η ^ 2) :=
          le_trans (div_nonneg (variance_nonneg _ _) (by positivity)) (hb _ hVX)
        rw [← ENNReal.ofReal_add hS0 hS0]
        congr 1
        ring

/-- **Estimating the limit.** If the mean cyclic mean of the record is within `b` of the cyclic
correlation `R` (`‖R̄_K − R‖ ≤ b`, the deterministic bias; it tends to `0` by the limit theorems
of `Stochastic.Cyclo` and `Stochastic.PeriodicSDE`), then
`P(‖R̂_K − R‖ ≥ b + η) ≤ 4S/(Kη²)`. -/
@[tmio T, powerlib_foundation] theorem cyclicEst_error_le (hZ : ∀ m, MemLp (Z m) 2 μ)
    {K : ℕ} (hK : 0 < K) {S : ℝ} (hS : ∀ m < K, ∑ n ∈ range K, |cov[Z m, Z n; μ]| ≤ S)
    (α : ℝ) {R : ℂ} {b η : ℝ} (hη : 0 < η)
    (hb : ‖cyclicMeanSeq (fun m => μ[Z m]) α K - R‖ ≤ b) :
    μ {ω | b + η ≤ ‖cyclicMeanSeq (fun m => Z m ω) α K - R‖} ≤
      ENNReal.ofReal (4 * S / (K * η ^ 2)) := by
  refine le_trans (measure_mono fun ω hω => ?_) (cyclicEst_dev_le hZ hK hS α hη)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h := norm_sub_le (cyclicMeanSeq (fun m => Z m ω) α K -
    cyclicMeanSeq (fun m => μ[Z m]) α K) (R - cyclicMeanSeq (fun m => μ[Z m]) α K)
  rw [sub_sub_sub_cancel_right, norm_sub_rev R] at h
  linarith

/-- **A cyclic-correlation test stage with error probabilities.** Declare a nonzero cyclic
component at `α` when `‖R̂_K‖ ≥ γ`.
* False alarm: if `‖R̄_K‖ ≤ b < γ` (for instance an LTI record, whose cyclic correlation at
  `α ≠ 0` is `0`: `Stochastic.PeriodicSDE.tendsto_cyclicMean_sdeSol`), the test fires with
  probability `≤ 4S/(K(γ − b)²)`.
* Miss: if `‖R̄_K‖ ≥ γ + η`, `η > 0`, it stays silent with probability `≤ 4S/(Kη²)`. -/
@[tmio T, powerlib_foundation] theorem cyclicEst_test (hZ : ∀ m, MemLp (Z m) 2 μ) {K : ℕ}
    (hK : 0 < K) {S : ℝ} (hS : ∀ m < K, ∑ n ∈ range K, |cov[Z m, Z n; μ]| ≤ S) (α γ : ℝ) :
    (∀ b, b < γ → ‖cyclicMeanSeq (fun m => μ[Z m]) α K‖ ≤ b →
      μ {ω | γ ≤ ‖cyclicMeanSeq (fun m => Z m ω) α K‖} ≤
        ENNReal.ofReal (4 * S / (K * (γ - b) ^ 2))) ∧
    (∀ η, 0 < η → γ + η ≤ ‖cyclicMeanSeq (fun m => μ[Z m]) α K‖ →
      μ {ω | ‖cyclicMeanSeq (fun m => Z m ω) α K‖ < γ} ≤
        ENNReal.ofReal (4 * S / (K * η ^ 2))) := by
  refine ⟨fun b hbγ hb => ?_, fun η hη hγ => ?_⟩
  · refine le_trans (measure_mono fun ω hω => ?_) (cyclicEst_dev_le hZ hK hS α
      (sub_pos.2 hbγ))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := norm_sub_norm_le (cyclicMeanSeq (fun m => Z m ω) α K)
      (cyclicMeanSeq (fun m => μ[Z m]) α K)
    linarith
  · refine le_trans (measure_mono fun ω hω => ?_) (cyclicEst_dev_le hZ hK hS α hη)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := norm_sub_norm_le (cyclicMeanSeq (fun m => μ[Z m]) α K)
      (cyclicMeanSeq (fun m => Z m ω) α K)
    rw [norm_sub_rev] at this
    linarith

end CyclicEstimator
end powerlib.Stochastic
