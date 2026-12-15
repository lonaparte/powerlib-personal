import theorem.Attributes
import theorem.Stochastic.CFARInvariance
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.ComplexMGF

/-! # Exact laws of the CFAR statistic and its uniformly most powerful invariant test

`Stochastic.CFARInvariance.cfar_ump_invariant` proves that the CFAR threshold test `1{T > t₀}`,
`T = ‖y₀‖²/‖y₁‖²`, is most powerful among scale- and rotation-invariant tests once the law of
`T` has densities with a monotone likelihood ratio. This module derives those densities for
Gaussian observations and discharges the hypotheses:
* **noncentral chi-square law**: for `Z` standard Gaussian on an `n`-dimensional Euclidean space,
  `‖m + σZ‖²` has the Poisson mixture of gamma laws
  `ncGamma (n/2) (1/(2σ²)) (‖m‖²/(2σ²)) = Σ_k e^{−δ}δ^k/k! · Gamma(n/2 + k, 1/(2σ²))`
  (central case `m = 0`: `Gamma(n/2, 1/(2σ²))`, i.e. `σ²χ²ₙ`); proved by the moment generating
  function, `E e^{t‖m + σZ‖²} = (1 − 2σ²t)^{−n/2} e^{t‖m‖²/(1 − 2σ²t)}` for `2σ²t < 1`, and
  uniqueness of a law with a moment generating function on a half-line `(−∞, r)` (analytic
  continuation of the complex MGF to the imaginary axis);
* **beta-prime law** of the ratio of independent `Gamma(a, r)` and `Gamma(b, r)` variables, density
  `Γ(a + b)/(Γ(a)Γ(b)) u^{a−1}(1 + u)^{−(a+b)}` (`F(2a, 2b)` up to the factor `b/a`);
* **noncentral `F` law** of `T` with `p = dim E₀`, `q = dim E₁`: density
  `g_δ(u) = betaPrimePDFReal (p/2) (q/2) u · cfarLR (p/2) (q/2) δ u`, `δ = ‖m‖²/(2σ²)`, where the
  likelihood ratio `cfarLR δ u = Σ_k e^{−δ}δ^k/k! · c_k (u/(1 + u))^k` (`c_k > 0`) equals `1` for
  `δ = 0` and is strictly increasing on `[0, ∞)` for `δ > 0`;
* **UMP invariance without hypotheses**: for Gaussian noise of any level `σ ≠ 0` and any signal
  `m`, every measurable scale- and rotation-invariant test `0 ≤ φ ≤ 1` whose size under `m = 0`
  is at most that of `1{T > t₀}` (`t₀ ≥ 0`) has power at most that of `1{T > t₀}` under `m`.

Scope.
* Observation `(y₀, y₁) ∈ E₀ × E₁`, finite-dimensional nontrivial real inner product spaces with
  their Borel σ-algebras (`E₀ = ℝ²` the test bin, `E₁ = ℝ^{2L}` the reference bins in the
  periodogram setting of `LineDetection.cfar_falseAlarm`); `y₀ ~ N(m, σ²I)` and `y₁ ~ N(0, σ²I)`
  independent (`cfarGaussLaw σ m`, Mathlib's `stdGaussian`); the null law is `m = 0`, at the same
  (unknown) noise level `σ` (by invariance the size of an invariant test does not depend on `σ`).
* Thresholds `t₀ ≥ 0` (for `t₀ < 0` the test rejects always). The densities are with respect to
  Lebesgue measure on `ℝ`; `cfarLR` is defined by its series.
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: E. L. Lehmann, J. P. Romano, "Testing Statistical Hypotheses", 3rd ed. (2005) §3.4
(monotone likelihood ratio), §6.4 (UMP invariant `F` test), §7.1 (noncentral `F` and `χ²`
laws); N. L. Johnson, S. Kotz, N. Balakrishnan, "Continuous Univariate Distributions", Vol. 2,
2nd ed. (1995) ch. 29–30 (noncentral `χ²` as a Poisson mixture of gamma laws, noncentral `F`);
S. M. Kay, "Fundamentals of Statistical Signal Processing, Vol. II" (1998) §2.2, §9.4 (CFAR
detection); IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 and ENTSO-E/
WindEurope Technical Group on Forced Oscillations, Report (2026) (detection of oscillations
from ambient records). Mathlib: `stdGaussian`, `gammaMeasure`, `complexMGF`,
`analyticOnNhd_complexMGF`, `Measure.ext_of_charFun`.

Results.
* `ext_of_lintegral_exp_eq` — two finite laws on `ℝ` with equal finite `E e^{tX}` for all `t < r`
  (`r > 0`) are equal.
* `lintegral_exp_mul_gammaMeasure`, `lintegral_exp_mul_ncGamma`, `isProbabilityMeasure_ncGamma`,
  `ncGamma_zero` — moment generating functions of the gamma and noncentral gamma laws.
* `lintegral_exp_mul_sq_gaussianReal`, `lintegral_exp_mul_normSq_stdGaussian`,
  `map_normSq_stdGaussian` — the noncentral chi-square law of `‖m + σZ‖²`.
* `map_div_prod_gammaMeasure` — the beta-prime law of a ratio of independent gamma variables;
  `betaPrimePDFReal_add_nat` — `g_{a+k,b}(u) = g_{a,b}(u) c_k (u/(1 + u))^k`.
* `map_div_prod_ncGamma` — the noncentral `F` (Poisson mixture of beta-prime) law; `cfarLR_zero`,
  `strictMonoOn_cfarLR` — its likelihood ratio and its strict monotonicity.
* `map_cfarRatio_cfarGaussLaw`, `cfarGaussLaw_snd_eq_zero` — the law of `T` under Gaussian
  observations; `cfar_ump_invariant_gaussian` — the hypothesis-free UMP-invariant theorem.

Corrections.
* `CFARInvariance` ("not formalised: the densities of `T` … and the monotonicity of their ratio
  … these are the hypotheses `hmap₀`, `hmap₁`, `hreg` of `cfar_ump_invariant`"): the densities
  and the monotone likelihood ratio hold for every dimension of the two blocks, and the
  hypotheses are discharged here. The ratio there,
  `e^{−λa²} Σ_k (λa²)^k Γ(L + k + 1)/(k!² Γ(L + 1)) (t/(1 + t))^k`, is the case `p = 2`,
  `q = 2L` of `cfarLR` (`c_k = Γ(L + 1 + k)/(k! Γ(L + 1))`).
-/

noncomputable section

namespace powerlib.Stochastic.CFARLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **A law on `ℝ` is determined by its moment generating function on a half-line.** If two
finite measures on `ℝ` have equal and finite `∫ e^{tx}` for every `t < r`, `r > 0`, they are equal
(the complex moment generating functions are analytic on `Re z < r` and agree on the real
points, hence on the imaginary axis: the characteristic functions agree). -/
@[tmio T, powerlib_foundation]
theorem ext_of_lintegral_exp_eq {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    {r : ℝ} (hr : 0 < r)
    (h : ∀ t < r, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ')
    (hfin : ∀ t < r, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ ≠ ∞) : μ = μ' := by
  have hint : ∀ {ν : Measure ℝ}, (∀ t < r, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν ≠ ∞) →
      ∀ t < r, Integrable (fun x => Real.exp (t * x)) ν := fun {ν} hν t ht => by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    exact (hν t ht).lt_top
  have hfin' : ∀ t < r, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ' ≠ ∞ := fun t ht =>
    (h t ht) ▸ hfin t ht
  have hI : ∀ {ν : Measure ℝ}, (∀ t < r, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν ≠ ∞) →
      {z : ℂ | z.re < r} ⊆ {z : ℂ | z.re ∈ interior (integrableExpSet id ν)} :=
    fun {ν} hν z hz => interior_maximal (fun t ht => hint hν t ht) isOpen_Iio hz
  have hA := (analyticOnNhd_complexMGF (X := id) (μ := μ)).mono (hI hfin)
  have hA' := (analyticOnNhd_complexMGF (X := id) (μ := μ')).mono (hI hfin')
  have hmgf : ∀ t < r, complexMGF id μ t = complexMGF id μ' t := fun t ht => by
    rw [complexMGF_ofReal, complexMGF_ofReal, mgf, mgf]
    congr 1
    simp only [id]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
        (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
        (by fun_prop), h t ht]
  have heq : EqOn (complexMGF id μ) (complexMGF id μ') {z : ℂ | z.re < r} := by
    refine hA.eqOn_of_preconnected_of_frequently_eq hA' ((convex_Iio r).linear_preimage
    Complex.reLm).isPreconnected
      (z₀ := 0) (by simp [hr]) ?_
    have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF id μ x = complexMGF id μ' x := by
      have : ∀ᶠ (x : ℝ) in 𝓝[≠] 0, x < r :=
        nhdsWithin_le_nhds (Iio_mem_nhds hr)
      exact (this.mono fun x hx => hmgf x hx).frequently
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ xs n, ?_, fun n ↦ hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
    · simpa using hx_tendsto.2
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simp [hr])

/-- **Moment generating function of the gamma law**: `E e^{tX} = (r/(r − t))^a` for
`X ~ Gamma(a, r)`, `t < r`. -/
@[tmio T, powerlib_foundation]
theorem lintegral_exp_mul_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gammaMeasure a r =
      ENNReal.ofReal ((r / (r - t)) ^ a) := by
  have hrt : 0 < r - t := by linarith
  have hpt : ∀ x, gammaPDF a r x * ENNReal.ofReal (Real.exp (t * x)) =
      ENNReal.ofReal ((r / (r - t)) ^ a) * gammaPDF a (r - t) x := fun x => by
    rw [gammaPDF, gammaPDF, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hr hrt).le _)]
    congr 1
    simp only [gammaPDFReal]
    split_ifs
    · rw [Real.div_rpow hr.le hrt.le]
      have h1 : 0 < (r - t) ^ a := Real.rpow_pos_of_pos hrt a
      field_simp
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · simp
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (gammaPDF a r) from (measurable_gammaPDFReal a r).ennreal_ofReal)
    (by fun_prop)]
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_const_mul _
    (show Measurable (gammaPDF a (r - t)) from (measurable_gammaPDFReal _ _).ennreal_ofReal),
    lintegral_gammaPDF_eq_one ha hrt, mul_one]

/-- The Poisson weights `e^{−δ} δ^k/k!`. -/
def poissonWeight (δ : ℝ) (k : ℕ) : ℝ := Real.exp (-δ) * δ ^ k / k.factorial

@[tmio T, powerlib_foundation]
private theorem poissonWeight_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) : 0 ≤ poissonWeight δ k := by
  unfold poissonWeight; positivity

@[tmio T, powerlib_foundation] private theorem hasSum_poissonWeight_mul_pow (δ s : ℝ) :
    HasSum (fun k => poissonWeight δ k * s ^ k) (Real.exp (δ * (s - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (δ * s)).mul_left (Real.exp (-δ))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -δ + δ * s = δ * (s - 1) by ring] at h
  convert h using 1
  funext k; unfold poissonWeight; rw [mul_pow]; ring

/-- The **noncentral gamma law**, the Poisson mixture `Σ_k e^{−δ} δ^k/k! · Gamma(a + k, r)`
(`a = n/2`, `r = 1/(2s)`, `δ = ‖m‖²/(2s)`: the law of `‖m + Z‖²`, `Z ~ N(0, s I_n)`, the
`s`-scaled noncentral `χ²ₙ` with noncentrality `‖m‖²/s`). -/
def ncGamma (a r δ : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (poissonWeight δ k) • gammaMeasure (a + k) r

/-- **Moment generating function of the noncentral gamma law**: `(r/(r − t))^a e^{δt/(r − t)}`
for `t < r`. -/
@[tmio T, powerlib_foundation]
theorem lintegral_exp_mul_ncGamma {a r δ t : ℝ} (ha : 0 < a) (hr : 0 < r) (hδ : 0 ≤ δ)
    (ht : t < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ncGamma a r δ =
      ENNReal.ofReal ((r / (r - t)) ^ a * Real.exp (δ * t / (r - t))) := by
  have hrt : 0 < r - t := by linarith
  set s := r / (r - t) with hs
  have hs0 : 0 < s := div_pos hr hrt
  rw [ncGamma, lintegral_sum_measure]
  simp only [lintegral_smul_measure]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (poissonWeight δ k) •
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gammaMeasure (a + k) r =
      ENNReal.ofReal (s ^ a * (poissonWeight δ k * s ^ k)) := fun k => by
    rw [lintegral_exp_mul_gammaMeasure (by positivity) hr ht, smul_eq_mul,
      ← ENNReal.ofReal_mul (poissonWeight_nonneg hδ k), Real.rpow_add hs0, Real.rpow_natCast]
    congr 1; ring
  simp only [hterm]
  have hsum := (hasSum_poissonWeight_mul_pow δ s).mul_left (s ^ a)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
      have := poissonWeight_nonneg hδ k; positivity) hsum.summable, hsum.tsum_eq]
  congr 2
  rw [hs]; field_simp; congr 1; ring

/-- The noncentral gamma law is a probability measure (`a, r > 0`, `δ ≥ 0`). -/
@[tmio T, powerlib_foundation]
theorem isProbabilityMeasure_ncGamma {a r δ : ℝ} (ha : 0 < a) (hr : 0 < r) (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (ncGamma a r δ) := by
  constructor
  have := lintegral_exp_mul_ncGamma (t := 0) ha hr hδ hr
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul, sub_zero,
    div_self hr.ne', Real.one_rpow, mul_zero, zero_div, mul_one] at this
  exact this


/-- **One noncentral square**: `E e^{t(c + σY)²} = (1 − 2σ²t)^{−1/2} e^{tc²/(1 − 2σ²t)}` for
`Y ~ N(0, 1)` and `2σ²t < 1`. -/
@[tmio T, powerlib_foundation]
theorem lintegral_exp_mul_sq_gaussianReal (c σ : ℝ) {t : ℝ} (ht : 2 * σ ^ 2 * t < 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (t * (c + σ * y) ^ 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((1 / (1 - 2 * σ ^ 2 * t)) ^ (1 / 2 : ℝ) *
        Real.exp (t * c ^ 2 / (1 - 2 * σ ^ 2 * t))) := by
  have hw : 0 < 1 - 2 * σ ^ 2 * t := by linarith
  have hw' : 1 - 2 * σ ^ 2 * t ≠ 0 := hw.ne'
  set b := (1 - 2 * σ ^ 2 * t) / 2 with hb_def
  have hb : 0 < b := by positivity
  set y₀ := 2 * t * σ * c / (1 - 2 * σ ^ 2 * t) with hy₀
  set K := (√(2 * Real.pi))⁻¹ * Real.exp (t * c ^ 2 / (1 - 2 * σ ^ 2 * t)) with hK
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hpt : ∀ y, gaussianPDF 0 1 y * ENNReal.ofReal (Real.exp (t * (c + σ * y) ^ 2)) =
      ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-b * (y - y₀) ^ 2)) := fun y => by
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [gaussianPDFReal, hK, NNReal.coe_one, mul_one, mul_assoc, mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    rw [hb_def, hy₀]
    generalize hw2 : 1 - 2 * σ ^ 2 * t = w at hw' ⊢
    field_simp
    subst hw2
    ring
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (Real.exp (-b * y ^ 2))) y₀,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_gaussian,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hK, hb_def, ← Real.sqrt_eq_rpow,
    show Real.pi / ((1 - 2 * σ ^ 2 * t) / 2) = (2 * Real.pi) * (1 / (1 - 2 * σ ^ 2 * t)) by
      field_simp,
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Real.pi by positivity) (1 / (1 - 2 * σ ^ 2 * t)),
    show ∀ a b c : ℝ, a⁻¹ * b * (a * c) = (a⁻¹ * a) * (c * b) from fun a b c => by ring,
    inv_mul_cancel₀ h2, one_mul]


@[tmio T, powerlib_foundation]
private theorem integrable_of_lintegral_ofReal_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞) : Integrable f μ :=
  ⟨hf, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]; exact h.lt_top⟩

section Norm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moment generating function of `‖m + σZ‖²`**, `Z` standard Gaussian on an `n`-dimensional
space: `(1/(1 − 2σ²t))^{n/2} e^{t‖m‖²/(1 − 2σ²t)}` for `2σ²t < 1` (product over an orthonormal
basis of the one-dimensional formula). -/
@[tmio T, powerlib_foundation]
theorem lintegral_exp_mul_normSq_stdGaussian (m : E) (σ : ℝ) {t : ℝ} (ht : 2 * σ ^ 2 * t < 1) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * ‖m + σ • z‖ ^ 2)) ∂stdGaussian E =
      ENNReal.ofReal ((1 / (1 - 2 * σ ^ 2 * t)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (t * ‖m‖ ^ 2 / (1 - 2 * σ ^ 2 * t))) := by
  rw [stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  set b := stdOrthonormalBasis ℝ E
  set w := 1 - 2 * σ ^ 2 * t with hw_def
  have hw : 0 < w := by linarith
  set f : Fin (Module.finrank ℝ E) → ℝ → ℝ :=
    fun i y => Real.exp (t * (inner ℝ (b i) m + σ * y) ^ 2) with hf
  have hnorm : ∀ x : Fin (Module.finrank ℝ E) → ℝ,
      ‖m + σ • ∑ i, x i • b i‖ ^ 2 = ∑ i, (inner ℝ (b i) m + σ * x i) ^ 2 := fun x => by
    rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, inner_add_right, inner_smul_right,
      b.orthonormal.inner_right_fintype]
  have h1 : ∀ i, ∫⁻ y, ENNReal.ofReal (f i y) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((1 / w) ^ (1 / 2 : ℝ) * Real.exp (t * inner ℝ (b i) m ^ 2 / w)) :=
    fun i => lintegral_exp_mul_sq_gaussianReal _ σ ht
  have hint : ∀ i, Integrable (f i) (gaussianReal 0 1) := fun i =>
    integrable_of_lintegral_ofReal_ne_top (by fun_prop) (fun _ => (Real.exp_pos _).le)
      (by rw [h1 i]; exact ENNReal.ofReal_ne_top)
  have hint' : ∀ i, ∫ y, f i y ∂gaussianReal 0 1 =
      (1 / w) ^ (1 / 2 : ℝ) * Real.exp (t * inner ℝ (b i) m ^ 2 / w) := fun i => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hint i).1, h1 i, ENNReal.toReal_ofReal (by positivity)]
  have hpt : ∀ x : Fin (Module.finrank ℝ E) → ℝ,
      ENNReal.ofReal (Real.exp (t * ‖m + σ • ∑ i, x i • b i‖ ^ 2)) =
      ENNReal.ofReal (∏ i, f i (x i)) := fun x => by
    rw [hnorm, Finset.mul_sum, Real.exp_sum]
  simp only [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
      (ae_of_all _ fun _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod]
  simp only [hint']
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_sum,
    ← b.sum_sq_norm_inner_right m]
  congr 2
  · ring
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]

/-- **Noncentral chi-square law.** For `Z` standard Gaussian on an `n`-dimensional Euclidean
space (`n ≥ 1`), `σ ≠ 0` and any mean `m`, `‖m + σZ‖²` has the Poisson mixture of gamma laws
`ncGamma (n/2) (1/(2σ²)) (‖m‖²/(2σ²))` (for `m = 0` the gamma law `σ² χ²ₙ`). -/
@[tmio T, powerlib_foundation]
theorem map_normSq_stdGaussian [Nontrivial E] (m : E) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussian E).map (fun z => ‖m + σ • z‖ ^ 2) =
      ncGamma ((Module.finrank ℝ E : ℝ) / 2) (1 / (2 * σ ^ 2)) (‖m‖ ^ 2 / (2 * σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hr : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hp : 0 < (Module.finrank ℝ E : ℝ) / 2 := by
    have := Module.finrank_pos (R := ℝ) (M := E); positivity
  have := isProbabilityMeasure_ncGamma hp hr (δ := ‖m‖ ^ 2 / (2 * σ ^ 2)) (by positivity)
  have hmeas : Measurable fun z : E => ‖m + σ • z‖ ^ 2 := by fun_prop
  have key : ∀ t < 1 / (2 * σ ^ 2), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x))
      ∂(stdGaussian E).map (fun z => ‖m + σ • z‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ncGamma ((Module.finrank ℝ E : ℝ) / 2)
        (1 / (2 * σ ^ 2)) (‖m‖ ^ 2 / (2 * σ ^ 2)) := fun t ht => by
    have ht' : 2 * σ ^ 2 * t < 1 := by
      rw [lt_div_iff₀ (by positivity)] at ht; linarith
    rw [lintegral_map (by fun_prop) hmeas, lintegral_exp_mul_normSq_stdGaussian m σ ht',
      lintegral_exp_mul_ncGamma hp hr (by positivity) ht]
    have hw : 0 < 1 - 2 * σ ^ 2 * t := by linarith
    congr 3
    · field_simp
    · field_simp
  refine ext_of_lintegral_exp_eq hr key fun t ht => ?_
  rw [key t ht, lintegral_exp_mul_ncGamma hp hr (by positivity) ht]
  exact ENNReal.ofReal_ne_top

end Norm


def betaPrimePDFReal (a b u : ℝ) : ℝ :=
  if 0 < u then Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) * u ^ (a - 1) *
    (1 + u) ^ (-(a + b)) else 0

@[tmio T, powerlib_foundation]
private theorem betaPrimePDFReal_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    0 ≤ betaPrimePDFReal a b u := by
  unfold betaPrimePDFReal
  split_ifs with hu
  · have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos (add_pos ha hb)
    have : 0 < 1 + u := by linarith
    positivity
  · exact le_rfl

@[tmio T, powerlib_foundation]
private theorem measurable_betaPrimePDFReal (a b : ℝ) : Measurable (betaPrimePDFReal a b) := by
  unfold betaPrimePDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- **Ratio of independent gamma variables (beta-prime law).** For `X ~ Gamma(a, r)` and
`Y ~ Gamma(b, r)` independent, `X/Y` has the density `betaPrimePDFReal a b`
(`Γ(a + b)/(Γ(a)Γ(b)) u^{a−1}(1 + u)^{−(a+b)}` on `u > 0`), whatever the common rate `r`. -/
@[tmio T, powerlib_foundation]
theorem map_div_prod_gammaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun p => p.1 / p.2) =
      volume.withDensity (fun u => ENNReal.ofReal (betaPrimePDFReal a b u)) := by
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hGab := Real.Gamma_pos_of_pos (add_pos ha hb)
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hr
  have mA : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have mB : Measurable (gammaPDF b r) := (measurable_gammaPDFReal b r).ennreal_ofReal
  -- change of variables `x = y u`
  have cov : ∀ {g : ℝ → ℝ≥0∞}, Measurable g → ∀ {y : ℝ}, y ≠ 0 →
      ∫⁻ x, g x = ENNReal.ofReal |y| * ∫⁻ u, g (y * u) := fun {g} hg {y} hy => by
    conv_lhs => rw [← Real.smul_map_volume_mul_left hy]
    rw [lintegral_smul_measure, lintegral_map hg (measurable_const_mul y), smul_eq_mul]
  -- the inner integral in `y`
  have inner : ∀ u : ℝ, u ≠ 0 → ∫⁻ y, gammaPDF b r y * ENNReal.ofReal y * gammaPDF a r (y * u) =
      ENNReal.ofReal (betaPrimePDFReal a b u) := fun u hu0 => by
    rcases lt_or_gt_of_ne hu0 with hu | hu
    · have : ∀ y, gammaPDF b r y * ENNReal.ofReal y * gammaPDF a r (y * u) = 0 := fun y => by
        rcases lt_or_ge y 0 with hy | hy
        · rw [gammaPDF_of_neg hy]; simp
        · rcases hy.lt_or_eq with hy | hy
          · rw [gammaPDF_of_neg (mul_neg_of_pos_of_neg hy hu)]; simp
          · rw [← hy]; simp
      simp only [this, lintegral_zero, betaPrimePDFReal, not_lt.2 hu.le, ↓reduceIte,
        ENNReal.ofReal_zero]
    · set R := r * (1 + u) with hR
      have hR0 : 0 < R := by positivity
      set C := Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) * u ^ (a - 1) *
        (1 + u) ^ (-(a + b)) with hC
      have hpt : ∀ y, y ≠ 0 → gammaPDF b r y * ENNReal.ofReal y * gammaPDF a r (y * u) =
          ENNReal.ofReal C * gammaPDF (a + b) R y := fun y hy0 => by
        rcases lt_or_gt_of_ne hy0 with hy | hy
        · rw [gammaPDF_of_neg hy, gammaPDF_of_neg hy]; simp
        · have hC0 : 0 ≤ C := by rw [hC]; positivity
          rw [gammaPDF, gammaPDF, gammaPDF, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hb hr _),
            ← ENNReal.ofReal_mul (mul_nonneg (gammaPDFReal_nonneg hb hr _) hy.le),
            ← ENNReal.ofReal_mul hC0]
          congr 1
          simp only [gammaPDFReal, hy.le, (mul_pos hy hu).le, ↓reduceIte, hC, hR]
          have er : r ^ b * r ^ a = r ^ (a + b) := by rw [← Real.rpow_add hr, add_comm]
          have ey : y ^ (b - 1) * y * (y * u) ^ (a - 1) = y ^ (a + b - 1) * u ^ (a - 1) := by
            rw [Real.mul_rpow hy.le hu.le, Real.rpow_sub_one hy.ne', Real.rpow_sub_one hy.ne',
              Real.rpow_sub_one hy.ne', Real.rpow_add hy]
            field_simp
          have ex : Real.exp (-(r * y)) * Real.exp (-(r * (y * u))) =
              Real.exp (-(r * (1 + u) * y)) := by rw [← Real.exp_add]; congr 1; ring
          have h1 : 0 < (1 + u) ^ (a + b) := Real.rpow_pos_of_pos (by positivity) _
          calc _ = (r ^ b * r ^ a) * (y ^ (b - 1) * y * (y * u) ^ (a - 1)) *
                (Real.exp (-(r * y)) * Real.exp (-(r * (y * u)))) /
                (Real.Gamma b * Real.Gamma a) := by ring
            _ = r ^ (a + b) * (y ^ (a + b - 1) * u ^ (a - 1)) * Real.exp (-(r * (1 + u) * y)) /
                (Real.Gamma b * Real.Gamma a) := by rw [er, ey, ex]
            _ = _ := by
                rw [Real.mul_rpow hr.le (by positivity : (0 : ℝ) ≤ 1 + u),
                  Real.rpow_neg (by positivity)]
                field_simp
      rw [lintegral_congr_ae ((Measure.ae_ne volume 0).mono fun y hy => hpt y hy),
        lintegral_const_mul _ (show Measurable (gammaPDF (a + b) R) from
          (measurable_gammaPDFReal _ _).ennreal_ofReal),
        lintegral_gammaPDF_eq_one (add_pos ha hb) hR0, mul_one, betaPrimePDFReal]
      simp only [hu, ↓reduceIte, hC]
  have mF : Measurable (Function.uncurry fun (y u : ℝ) =>
      gammaPDF b r y * ENNReal.ofReal y * gammaPDF a r (y * u)) := by
    refine ((mB.comp measurable_fst).mul (measurable_fst.ennreal_ofReal)).mul
      (mA.comp (measurable_fst.mul measurable_snd))
  ext s hs
  have hslice : ∀ y : ℝ, y ≠ 0 → gammaPDF b r y *
      gammaMeasure a r ((fun x => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 / p.2) ⁻¹' s)) =
      ∫⁻ u in s, gammaPDF b r y * ENNReal.ofReal y * gammaPDF a r (y * u) := fun y hy0 => by
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · rw [gammaPDF_of_neg hy]; simp
    have hS : MeasurableSet ((fun x : ℝ => x / y) ⁻¹' s) := (measurable_div_const y) hs
    rw [show (fun x => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 / p.2) ⁻¹' s) =
        (fun x : ℝ => x / y) ⁻¹' s from rfl, gammaMeasure, withDensity_apply _ hS,
      ← lintegral_indicator hS, cov (mA.indicator hS) hy0, abs_of_pos hy]
    have : ∀ u, ((fun x : ℝ => x / y) ⁻¹' s).indicator (gammaPDF a r) (y * u) =
        s.indicator (fun u => gammaPDF a r (y * u)) u := fun u => by
      by_cases h : u ∈ s <;> simp [Set.indicator, h, mul_div_cancel_left₀ u hy.ne']
    simp only [this]
    rw [lintegral_indicator hs, ← lintegral_const_mul _ (show Measurable fun u =>
      gammaPDF a r (y * u) from mA.comp (measurable_const_mul y)), ← lintegral_const_mul _
      (show Measurable fun u => ENNReal.ofReal y * gammaPDF a r (y * u) from
        measurable_const.mul (mA.comp (measurable_const_mul y)))]
    refine lintegral_congr fun u => ?_
    simp only [mul_assoc]
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs,
    Measure.prod_apply_symm ((show Measurable (fun p : ℝ × ℝ => p.1 / p.2) by fun_prop) hs), show
    gammaMeasure b r = volume.withDensity (gammaPDF b r) from rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ mB
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae ((Measure.ae_ne volume 0).mono fun y hy => hslice y hy),
    lintegral_lintegral_swap mF.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu
  exact inner u hu


/-- The central case: `ncGamma a r 0` is the gamma law `Gamma(a, r)`. -/
@[tmio T, powerlib_foundation]
theorem ncGamma_zero (a r : ℝ) : ncGamma a r 0 = gammaMeasure a r := by
  ext s hs
  rw [ncGamma, Measure.sum_apply _ hs, tsum_eq_single 0 fun k hk => by
    simp [poissonWeight, zero_pow hk]]
  simp [poissonWeight]

/-- `Γ(a + b + k) Γ(a)/(Γ(a + k) Γ(a + b))`, the ratio of the beta-prime constants. -/
def lrCoeff (a b : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (a + b + k) * Real.Gamma a / (Real.Gamma (a + k) * Real.Gamma (a + b))

@[tmio T, powerlib_foundation]
private theorem lrCoeff_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    lrCoeff a b (k + 1) = lrCoeff a b k * ((a + b + k) / (a + k)) := by
  have h1 : 0 < a + k := by positivity
  have h2 : 0 < a + b + k := by positivity
  have g1 := Real.Gamma_pos_of_pos h1
  have g2 := Real.Gamma_pos_of_pos (add_pos ha hb)
  simp only [lrCoeff, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h1.ne',
    Real.Gamma_add_one h2.ne']
  field_simp

@[tmio T, powerlib_foundation]
private theorem lrCoeff_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) : 0 < lrCoeff a b k := by
  have := Real.Gamma_pos_of_pos (show 0 < a + b + k by positivity)
  have := Real.Gamma_pos_of_pos (show 0 < a + k by positivity)
  have := Real.Gamma_pos_of_pos ha
  have := Real.Gamma_pos_of_pos (add_pos ha hb)
  unfold lrCoeff; positivity

@[tmio T, powerlib_foundation]
private theorem lrCoeff_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    lrCoeff a b k ≤ (1 + b / a) ^ k := by
  induction k with
  | zero =>
    have h1 := Real.Gamma_pos_of_pos ha
    have h2 := Real.Gamma_pos_of_pos (add_pos ha hb)
    simp only [lrCoeff, Nat.cast_zero, add_zero, pow_zero]
    rw [mul_comm (Real.Gamma (a + b)), div_self (by positivity)]
  | succ k ih =>
    rw [lrCoeff_succ ha hb, pow_succ]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [show (0 : ℝ) ≤ k by positivity]

/-- Shifting the first shape by `k` multiplies the beta-prime density by
`lrCoeff a b k · (u/(1 + u))^k`. -/
@[tmio T, powerlib_foundation]
theorem betaPrimePDFReal_add_nat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) (u : ℝ) :
    betaPrimePDFReal (a + k) b u =
      betaPrimePDFReal a b u * (lrCoeff a b k * (u / (1 + u)) ^ k) := by
  unfold betaPrimePDFReal
  split_ifs with hu
  · have h1 : 0 < 1 + u := by linarith
    have g1 := Real.Gamma_pos_of_pos (show 0 < a + k by positivity)
    have g2 := Real.Gamma_pos_of_pos ha
    have g3 := Real.Gamma_pos_of_pos hb
    have g4 := Real.Gamma_pos_of_pos (add_pos ha hb)
    rw [lrCoeff, div_pow, ← Real.rpow_natCast u, ← Real.rpow_natCast (1 + u),
      show a + k + b = a + b + k by ring, show a + k - 1 = (a - 1) + k by ring,
      Real.rpow_add hu, show -(a + b + k) = -(a + b) + -(k : ℝ) by ring, Real.rpow_add h1,
      Real.rpow_neg h1.le (k : ℝ)]
    have := Real.rpow_pos_of_pos h1 (k : ℝ)
    field_simp
  · simp

/-- The likelihood ratio of the CFAR statistic, `Σ_k e^{−δ}δ^k/k! · c_k (u/(1 + u))^k`. -/
def cfarLR (a b δ u : ℝ) : ℝ := ∑' k : ℕ, poissonWeight δ k * (lrCoeff a b k * (u / (1 + u)) ^ k)

@[tmio T, powerlib_foundation]
private theorem summable_cfarLR {a b δ u : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    Summable fun k : ℕ => poissonWeight δ k * (lrCoeff a b k * (u / (1 + u)) ^ k) := by
  have hρ0 : 0 ≤ u / (1 + u) := by positivity
  have hρ1 : u / (1 + u) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (hasSum_poissonWeight_mul_pow δ (1 + b / a)).summable
  · have := poissonWeight_nonneg hδ k; have := (lrCoeff_pos ha hb k).le; positivity
  · refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hδ k)
    calc lrCoeff a b k * (u / (1 + u)) ^ k ≤ (1 + b / a) ^ k * 1 :=
          mul_le_mul (lrCoeff_le ha hb k) (pow_le_one₀ hρ0 hρ1) (by positivity) (by positivity)
      _ = (1 + b / a) ^ k := mul_one _

/-- Without signal the likelihood ratio is `1`. -/
@[tmio T, powerlib_foundation]
theorem cfarLR_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) : cfarLR a b 0 u = 1 := by
  rw [cfarLR, tsum_eq_single 0 fun k hk => by simp [poissonWeight, zero_pow hk]]
  have h1 := Real.Gamma_pos_of_pos ha
  have h2 := Real.Gamma_pos_of_pos (add_pos ha hb)
  simp only [poissonWeight, lrCoeff, Nat.cast_zero, add_zero, pow_zero, neg_zero,
    Real.exp_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_mul]
  rw [mul_comm (Real.Gamma (a + b)), div_self (by positivity)]

/-- **Monotone likelihood ratio.** For `δ > 0` the likelihood ratio `cfarLR a b δ` of the
noncentral against the central `F` density is strictly increasing on `[0, ∞)`. -/
@[tmio T, powerlib_foundation]
theorem strictMonoOn_cfarLR {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    StrictMonoOn (cfarLR a b δ) (Ici 0) := by
  intro u hu v hv huv
  have hu : (0 : ℝ) ≤ u := hu
  have hv : (0 : ℝ) ≤ v := hv
  have hρ : u / (1 + u) < v / (1 + v) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hρ0 : 0 ≤ u / (1 + u) := by positivity
  refine Summable.tsum_lt_tsum (i := 1) (fun k => ?_) ?_ (summable_cfarLR ha hb hδ.le hu)
    (summable_cfarLR ha hb hδ.le hv)
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (lrCoeff_pos ha hb k).le)
      (poissonWeight_nonneg hδ.le k)
    exact pow_le_pow_left₀ hρ0 hρ.le k
  · have hw : 0 < poissonWeight δ 1 := by unfold poissonWeight; positivity
    simp only [pow_one]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hρ (lrCoeff_pos ha hb 1)) hw

/-- The density of the CFAR statistic: `betaPrimePDFReal a b u · cfarLR a b δ u`. -/
def cfarPDFReal (a b δ u : ℝ) : ℝ := betaPrimePDFReal a b u * cfarLR a b δ u

/-- **Noncentral `F` law.** For `X ~ ncGamma a r δ` and `Y ~ Gamma(b, r)` independent, `X/Y` has the
density `cfarPDFReal a b δ = betaPrimePDFReal a b · cfarLR a b δ`, whatever `r`. -/
@[tmio T, powerlib_foundation]
theorem map_div_prod_ncGamma {a b r δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hδ : 0 ≤ δ) :
    ((ncGamma a r δ).prod (gammaMeasure b r)).map (fun p => p.1 / p.2) =
      volume.withDensity (fun u => ENNReal.ofReal (cfarPDFReal a b δ u)) := by
  have := isProbabilityMeasure_gammaMeasure hb hr
  have hmd : Measurable fun p : ℝ × ℝ => p.1 / p.2 := by fun_prop
  rw [ncGamma, Measure.prod_sum_left, Measure.map_sum hmd.aemeasurable]
  simp only [Measure.prod_smul_left, Measure.map_smul _ hmd.aemeasurable]
  have hk : ∀ k : ℕ, Measure.map (fun p : ℝ × ℝ => p.1 / p.2)
      ((gammaMeasure (a + k) r).prod (gammaMeasure b r)) =
      volume.withDensity (fun u => ENNReal.ofReal (betaPrimePDFReal (a + k) b u)) := fun k =>
    map_div_prod_gammaMeasure (by positivity) hb hr
  simp only [hk]
  simp only [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rw [← withDensity_tsum fun k => (measurable_betaPrimePDFReal _ _).ennreal_ofReal.const_smul _]
  congr 1
  funext u
  rw [ENNReal.tsum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (poissonWeight_nonneg hδ _),
    betaPrimePDFReal_add_nat ha hb]
  rcases le_or_gt u 0 with hu | hu
  · simp [cfarPDFReal, betaPrimePDFReal, not_lt.2 hu]
  have hs := summable_cfarLR ha hb hδ hu.le
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (poissonWeight_nonneg hδ k)
      (mul_nonneg (betaPrimePDFReal_nonneg ha hb u) (mul_nonneg (lrCoeff_pos ha hb k).le
        (by positivity))))
    ((hs.mul_left (betaPrimePDFReal a b u)).congr fun k => by ring)]
  congr 1
  rw [cfarPDFReal, cfarLR, ← tsum_mul_left]
  congr 1; funext k; ring


@[tmio T, powerlib_foundation]
private theorem betaPrimePDFReal_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    0 < betaPrimePDFReal a b u := by
  have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb
  have := Real.Gamma_pos_of_pos (add_pos ha hb)
  have : 0 < 1 + u := by linarith
  simp only [betaPrimePDFReal, hu, ↓reduceIte]
  positivity

@[tmio T, powerlib_foundation]
private theorem cfarLR_nonneg {a b δ u : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    0 ≤ cfarLR a b δ u :=
  tsum_nonneg fun k => mul_nonneg (poissonWeight_nonneg hδ k)
    (mul_nonneg (lrCoeff_pos ha hb k).le (by positivity))

@[tmio T, powerlib_foundation]
private theorem cfarPDFReal_nonneg {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (u : ℝ) :
    0 ≤ cfarPDFReal a b δ u := by
  rcases le_or_gt u 0 with hu | hu
  · simp [cfarPDFReal, betaPrimePDFReal, not_lt.2 hu]
  · exact mul_nonneg (betaPrimePDFReal_nonneg ha hb u) (cfarLR_nonneg ha hb hδ hu.le)

@[tmio T, powerlib_foundation]
private theorem measurable_cfarPDFReal (a b δ : ℝ) : Measurable (cfarPDFReal a b δ) :=
  (measurable_betaPrimePDFReal a b).mul (Measurable.tsum fun k => by fun_prop)

section CFAR
open powerlib.Stochastic.NeymanPearson

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]

/-- The Gaussian CFAR observation: test block `y₀ ~ N(m, σ² I)` and independent reference block
`y₁ ~ N(0, σ² I)` (`m = 0`: no signal). -/
def cfarGaussLaw (σ : ℝ) (m : E₀) : Measure (E₀ × E₁) :=
  ((stdGaussian E₀).map (fun z => m + σ • z)).prod ((stdGaussian E₁).map (fun z => σ • z))

/-- **Law of the CFAR statistic `T = ‖y₀‖²/‖y₁‖²`** for Gaussian observations: the density is
`cfarPDFReal (p/2) (q/2) (‖m‖²/(2σ²))` (`p = dim E₀`, `q = dim E₁`; central `F` for `m = 0`). -/
@[tmio T, powerlib_foundation]
theorem map_cfarRatio_cfarGaussLaw [Nontrivial E₀] [Nontrivial E₁] {σ : ℝ} (hσ : σ ≠ 0) (m : E₀) :
    (cfarGaussLaw σ m : Measure (E₀ × E₁)).map cfarRatio =
      volume.withDensity (fun u => ENNReal.ofReal (cfarPDFReal
        ((Module.finrank ℝ E₀ : ℝ) / 2) ((Module.finrank ℝ E₁ : ℝ) / 2)
        (‖m‖ ^ 2 / (2 * σ ^ 2)) u)) := by
  have hr : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hq : 0 < (Module.finrank ℝ E₁ : ℝ) / 2 := by
    have := Module.finrank_pos (R := ℝ) (M := E₁); positivity
  have hp : 0 < (Module.finrank ℝ E₀ : ℝ) / 2 := by
    have := Module.finrank_pos (R := ℝ) (M := E₀); positivity
  have h1 : Measurable fun z : E₀ => m + σ • z := by fun_prop
  have h2 : Measurable fun z : E₁ => σ • z := by fun_prop
  have hn : Measurable fun z : E₀ => ‖z‖ ^ 2 := by fun_prop
  have hn' : Measurable fun z : E₁ => ‖z‖ ^ 2 := by fun_prop
  have e : (cfarRatio : E₀ × E₁ → ℝ) =
      (fun p : ℝ × ℝ => p.1 / p.2) ∘ Prod.map (fun z : E₀ => ‖z‖ ^ 2) (fun z : E₁ => ‖z‖ ^ 2) :=
    rfl
  rw [cfarGaussLaw, e, ← Measure.map_map (by fun_prop) (hn.prodMap hn'),
    ← Measure.map_prod_map _ _ hn hn', Measure.map_map hn h1, Measure.map_map hn' h2]
  have e1 : (fun z : E₀ => ‖z‖ ^ 2) ∘ (fun z => m + σ • z) = fun z => ‖m + σ • z‖ ^ 2 := rfl
  have e2 : (fun z : E₁ => ‖z‖ ^ 2) ∘ (fun z => σ • z) = fun z => ‖(0 : E₁) + σ • z‖ ^ 2 := by
    funext z; simp
  rw [e1, e2, map_normSq_stdGaussian m hσ, map_normSq_stdGaussian 0 hσ, norm_zero,
    show (0 : ℝ) ^ 2 / (2 * σ ^ 2) = 0 by simp, ncGamma_zero,
    map_div_prod_ncGamma hp hq hr (by positivity)]

omit [BorelSpace E₀] in
/-- The reference block of the Gaussian CFAR observation vanishes with probability `0`. -/
@[tmio T, powerlib_foundation]
theorem cfarGaussLaw_snd_eq_zero [Nontrivial E₁] {σ : ℝ} (hσ : σ ≠ 0) (m : E₀) :
    (cfarGaussLaw σ m : Measure (E₀ × E₁)) {y | y.2 = 0} = 0 := by
  have hq : 0 < (Module.finrank ℝ E₁ : ℝ) / 2 := by
    have := Module.finrank_pos (R := ℝ) (M := E₁); positivity
  have h2 : Measurable fun z : E₁ => σ • z := by fun_prop
  have hn' : Measurable fun z : E₁ => ‖z‖ ^ 2 := by fun_prop
  rw [show {y : E₀ × E₁ | y.2 = 0} = univ ×ˢ {0} by ext; simp, cfarGaussLaw, Measure.prod_prod]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := (fun z : E₁ => ‖z‖ ^ 2) ⁻¹' {0})
    (fun z hz => by simp_all) ?_)
  rw [← Measure.map_apply hn' (measurableSet_singleton 0), Measure.map_map hn' h2]
  have e2 : (fun z : E₁ => ‖z‖ ^ 2) ∘ (fun z => σ • z) = fun z => ‖(0 : E₁) + σ • z‖ ^ 2 := by
    funext z; simp
  rw [e2, map_normSq_stdGaussian 0 hσ, norm_zero, show (0 : ℝ) ^ 2 / (2 * σ ^ 2) = 0 by simp,
    ncGamma_zero]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- **The CFAR test is uniformly most powerful among invariant tests (Gaussian noise).** For
Gaussian observations `cfarGaussLaw σ m` (noise level `σ ≠ 0` unknown, signal `m` arbitrary) and a
threshold `t₀ ≥ 0`: every measurable test `0 ≤ φ ≤ 1` invariant under common scaling and separate
rotations of the two blocks, whose size under `m = 0` is at most that of `1{T > t₀}`, has power at
most that of `1{T > t₀}` under `m`. The density and monotone-likelihood-ratio hypotheses of
`CFARInvariance.cfar_ump_invariant` are discharged by `map_cfarRatio_cfarGaussLaw` and
`strictMonoOn_cfarLR`. -/
@[tmio T, powerlib_foundation]
theorem cfar_ump_invariant_gaussian [Nontrivial E₀] [Nontrivial E₁] {σ : ℝ} (hσ : σ ≠ 0)
    (m : E₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {φ : E₀ × E₁ → ℝ} (hφm : Measurable φ) (hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hscale : ∀ c : ℝ, 0 < c → ∀ y : E₀ × E₁, φ (c • y.1, c • y.2) = φ y)
    (hrot : ∀ (U₀ : E₀ ≃ₗᵢ[ℝ] E₀) (U₁ : E₁ ≃ₗᵢ[ℝ] E₁) (y : E₀ × E₁),
      φ (U₀ y.1, U₁ y.2) = φ y)
    (hsize : ∫ y, φ y ∂(cfarGaussLaw σ 0 : Measure (E₀ × E₁)) ≤
      (cfarGaussLaw σ 0 : Measure (E₀ × E₁)).real {y | t₀ < cfarRatio y}) :
    ∫ y, φ y ∂(cfarGaussLaw σ m : Measure (E₀ × E₁)) ≤
      (cfarGaussLaw σ m : Measure (E₀ × E₁)).real {y | t₀ < cfarRatio y} := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact hsize
  set a := (Module.finrank ℝ E₀ : ℝ) / 2
  set b := (Module.finrank ℝ E₁ : ℝ) / 2
  set δ := ‖m‖ ^ 2 / (2 * σ ^ 2) with hδ_def
  have hb : 0 < b := by have := Module.finrank_pos (R := ℝ) (M := E₁); positivity
  have ha : 0 < a := by have := Module.finrank_pos (R := ℝ) (M := E₀); positivity
  have hδ : 0 < δ := by have := norm_pos_iff.2 hm; positivity
  have hmap₀ := map_cfarRatio_cfarGaussLaw (E₁ := E₁) hσ (0 : E₀)
  rw [norm_zero, show (0 : ℝ) ^ 2 / (2 * σ ^ 2) = 0 by simp] at hmap₀
  have hmap₁ := map_cfarRatio_cfarGaussLaw (E₁ := E₁) hσ m
  have hint : ∀ {μ : Measure (E₀ × E₁)} [IsProbabilityMeasure μ] {d : ℝ}, 0 ≤ d →
      μ.map cfarRatio = volume.withDensity (fun u => ENNReal.ofReal (cfarPDFReal a b d u)) →
      Integrable (cfarPDFReal a b d) := fun {μ} _ {d} hd hmap => by
    refine integrable_of_lintegral_ofReal_ne_top (measurable_cfarPDFReal a b d).aestronglyMeasurable
      (cfarPDFReal_nonneg ha hb hd) ?_
    have := congrArg (fun ν : Measure ℝ => ν univ) hmap
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [← this, Measure.map_apply measurable_cfarRatio MeasurableSet.univ]
    exact measure_ne_top _ _
  have : IsProbabilityMeasure (cfarGaussLaw σ (0 : E₀) : Measure (E₀ × E₁)) := by
    unfold cfarGaussLaw; infer_instance
  have : IsProbabilityMeasure (cfarGaussLaw σ m : Measure (E₀ × E₁)) := by
    unfold cfarGaussLaw; infer_instance
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E₀)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : E₁)
  refine cfar_ump_invariant (cfarGaussLaw_snd_eq_zero hσ 0) (cfarGaussLaw_snd_eq_zero hσ m)
    (measurable_cfarPDFReal a b 0) (measurable_cfarPDFReal a b δ)
    (cfarPDFReal_nonneg ha hb le_rfl) (cfarPDFReal_nonneg ha hb hδ.le)
    (hint le_rfl hmap₀) (hint hδ.le hmap₁) hmap₀ hmap₁ (c := cfarLR a b δ t₀)
    (cfarLR_nonneg ha hb hδ.le ht₀) ?_ (norm_smul_inv_norm (𝕜 := ℝ) hv₀) (norm_smul_inv_norm (𝕜 :=
    ℝ) hv₁)
    hφm hφ hscale hrot hsize
  ext t
  simp only [mem_ofPred_eq, cfarPDFReal, cfarLR_zero ha hb, mul_one]
  rcases le_or_gt t 0 with ht | ht
  · simp only [betaPrimePDFReal, not_lt.2 ht, ↓reduceIte, mul_zero, zero_mul, lt_irrefl,
      iff_false, not_lt]
    linarith
  · rw [mul_comm (cfarLR a b δ t₀), mul_lt_mul_iff_of_pos_left (betaPrimePDFReal_pos ha hb ht)]
    exact (strictMonoOn_cfarLR ha hb hδ).lt_iff_lt ht₀ ht.le |>.symm

end CFAR

end powerlib.Stochastic.CFARLaws
