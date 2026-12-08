import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.LargeDeviations
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Exponential (Chernoff) bounds for the Gaussian energy sums of the Yule–Walker estimate

The Chebyshev bound `C/N` of `Estimation.YuleWalker.ywEst_deviation_le` holds for any innovation
law with four moments. For Gaussian innovations the energy sum `Σ_{k<N} e_k²` that normalizes the
Yule–Walker (and margin) estimates concentrates exponentially: both tails of `χ²_N` decay like
`e^{−N I(δ)}` with the Cramér rates `I(δ) = (δ − log(1 + δ))/2` (upper) and
`−(δ + log(1 − δ))/2` (lower) of `χ²₁`.

Scope.
* Independent `e_k` with law `N(0, q)`, `q > 0` (stated through `P.map (e k) = gaussianReal 0 q`).
* Only the innovation energy sum is bounded. The Yule–Walker numerator `Σ z_k e_{k+1}` and the
  denominator `Σ z_k²` of a correlated AR(1) record are Gaussian quadratic forms with
  non-diagonal matrices; their exponential (Hanson–Wright) bounds, and hence a bound
  `P(|μ̂_N − μ| ≥ δ) ≤ C e^{−cNδ²}` for `μ ≠ 0`, are **not** proved here: they need the
  moment generating function of a general Gaussian quadratic form (a determinant formula over a
  diagonalization) or a decoupling argument, neither available in Mathlib.
* Generic mathematics; no model.

Source: the Chernoff/Cramér bound (`Stochastic.LDP.chernoff_iid`); the `χ²₁` moment generating
function `(1 − 2tq)^{-1/2}` (Johnson, Kotz and Balakrishnan, *Continuous Univariate
Distributions*, vol. 1, ch. 18); Laurent and Massart, Ann. Statist. 28 (2000), Lemma 1, for the
sharper quadratic forms of these rates; the ambient mode-meter estimates of IEEE PES TR-110
"Forced Oscillations in Power Systems" (2023) §2.1.

Results.
* `integral_exp_mul_sq_gaussianReal` — `E e^{tX²} = 1/√(1 − 2tq)` for `X ~ N(0, q)`, `2tq < 1`.
* `measure_sum_sq_ge_le` — `P(Σ e_k² ≥ (1 + δ) N q) ≤ exp(−N (δ − log(1 + δ))/2)`, `δ > 0`.
* `measure_sum_sq_le_le` — `P(Σ e_k² ≤ (1 − δ) N q) ≤ exp(N (δ + log(1 − δ))/2)`, `0 < δ < 1`.
-/

noncomputable section
namespace powerlib.Estimation.YuleWalker

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal

/-- **Moment generating function of the square of a centred Gaussian** (the `χ²₁` law):
`E e^{t X²} = 1/√(1 − 2tq)` for `X ~ N(0, q)`, `q > 0`, `t < 1/(2q)`. -/
@[tmio T, powerlib_foundation] theorem integral_exp_mul_sq_gaussianReal {q : ℝ≥0} (hq : q ≠ 0)
    {t : ℝ} (ht : 2 * t * q < 1) :
    ∫ x, exp (t * x ^ 2) ∂gaussianReal 0 q = 1 / √(1 - 2 * t * q) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  set b : ℝ := (1 - 2 * t * q) / (2 * q) with hb
  have hb0 : 0 < b := by rw [hb]; apply div_pos <;> linarith
  rw [integral_gaussianReal_eq_integral_smul hq]
  have e : ∀ x : ℝ, gaussianPDFReal 0 q x • exp (t * x ^ 2) =
      (√(2 * π * q))⁻¹ * exp (-b * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add]
    congr 2
    rw [hb]
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian]
  have h1 : π / b = 2 * π * q / (1 - 2 * t * q) := by
    rw [hb]; field_simp
  have hpos : 0 < 1 - 2 * t * q := by linarith
  rw [h1, Real.sqrt_div (by positivity)]
  have hs : √(2 * π * q) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- `exp(t X²)` is integrable under `N(0, q)` for `2tq < 1`. -/
@[tmio T, powerlib_foundation] private theorem integrable_exp_mul_sq_gaussianReal {q : ℝ≥0}
    (hq : q ≠ 0) {t : ℝ} (ht : 2 * t * q < 1) :
    Integrable (fun x => exp (t * x ^ 2)) (gaussianReal 0 q) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_mul_sq_gaussianReal hq ht]
  have : 0 < √(1 - 2 * t * q) := Real.sqrt_pos.2 (by linarith)
  positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {e : ℕ → Ω → ℝ} {q : ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- The moment generating function of `c e_k²` for `e_k ~ N(0, q)`, `2cq < 1`. -/
@[tmio T, powerlib_foundation] private theorem mgf_sq_of_law (hm : ∀ k, Measurable (e k))
    (hlaw : ∀ k, P.map (e k) = gaussianReal 0 q) (hq : q ≠ 0) {c : ℝ} (hc : 2 * c * q < 1)
    (k : ℕ) :
    mgf (fun ω => c * e k ω ^ 2) P 1 = 1 / √(1 - 2 * c * q) ∧
      Integrable (fun ω => exp (1 * (c * e k ω ^ 2))) P := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => exp (c * x ^ 2)) (P.map (e k)) :=
    (by fun_prop : Continuous fun x : ℝ => exp (c * x ^ 2)).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simp only [mgf, one_mul]
    rw [← integral_map (hm k).aemeasurable hmeas, hlaw k]
    exact integral_exp_mul_sq_gaussianReal hq hc
  · simp only [one_mul]
    have h := integrable_exp_mul_sq_gaussianReal hq hc
    rw [← hlaw k] at h
    exact (integrable_map_measure hmeas (hm k).aemeasurable).1 h

/-- **Chernoff bound for the upper tail of a Gaussian energy sum** (`χ²_N`): for independent
`e_k ~ N(0, q)`, `q > 0`, and `δ > 0`,
`P(Σ_{k<N} e_k² ≥ (1 + δ) N q) ≤ exp(−N (δ − log(1 + δ))/2)`. -/
@[tmio T, powerlib_foundation] theorem measure_sum_sq_ge_le (hm : ∀ k, Measurable (e k))
    (hind : iIndepFun e P) (hlaw : ∀ k, P.map (e k) = gaussianReal 0 q) (hq : q ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    P.real {ω | (1 + δ) * N * q ≤ ∑ k ∈ Finset.range N, e k ω ^ 2} ≤
      exp (-(N * (δ - log (1 + δ)) / 2)) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  set c : ℝ := δ / (2 * q * (1 + δ)) with hcdef
  have hc : 2 * c * q < 1 := by
    rw [hcdef, show 2 * (δ / (2 * q * (1 + δ))) * q = δ / (1 + δ) by field_simp]
    rw [div_lt_one (by linarith)]; linarith
  have hind' : iIndepFun (fun k ω => c * e k ω ^ 2) P :=
    hind.comp (fun _ x => c * x ^ 2) fun _ => by fun_prop
  have h := Stochastic.LDP.chernoff_iid hind' (fun k => by fun_prop) zero_le_one
    (a := c * ((1 + δ) * q)) (fun k => (mgf_sq_of_law hm hlaw hq hc k).1)
    (fun k => (mgf_sq_of_law hm hlaw hq hc k).2) N
  have hset : {ω | (1 + δ) * N * q ≤ ∑ k ∈ Finset.range N, e k ω ^ 2} =
      {ω | N * (c * ((1 + δ) * q)) ≤ ∑ k ∈ Finset.range N, c * e k ω ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Finset.mul_sum]
    have hc0 : 0 < c := by rw [hcdef]; positivity
    constructor
    · intro h; nlinarith
    · intro h
      have : c * ((1 + δ) * N * q) ≤ c * ∑ k ∈ Finset.range N, e k ω ^ 2 := by linarith
      exact le_of_mul_le_mul_left this hc0
  rw [hset]
  refine h.trans (le_of_eq ?_)
  have e1 : c * ((1 + δ) * q) = δ / 2 := by rw [hcdef]; field_simp
  have e2 : 1 - 2 * c * q = 1 / (1 + δ) := by rw [hcdef]; field_simp; ring
  rw [e1, e2]
  have hs : 1 / √(1 / (1 + δ)) = exp (log (1 + δ) / 2) := by
    rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ 1 + δ), Real.sqrt_one, one_div_one_div,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    ring_nf
  rw [hs, neg_mul, one_mul, ← exp_add, ← exp_nat_mul]
  congr 1
  ring

/-- **Chernoff bound for the lower tail of a Gaussian energy sum** (`χ²_N`): for independent
`e_k ~ N(0, q)`, `q > 0`, and `0 < δ < 1`,
`P(Σ_{k<N} e_k² ≤ (1 − δ) N q) ≤ exp(N (δ + log(1 − δ))/2)` (the exponent is negative). -/
@[tmio T, powerlib_foundation] theorem measure_sum_sq_le_le (hm : ∀ k, Measurable (e k))
    (hind : iIndepFun e P) (hlaw : ∀ k, P.map (e k) = gaussianReal 0 q) (hq : q ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (N : ℕ) :
    P.real {ω | ∑ k ∈ Finset.range N, e k ω ^ 2 ≤ (1 - δ) * N * q} ≤
      exp (N * (δ + log (1 - δ)) / 2) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  set c : ℝ := -(δ / (2 * q * (1 - δ))) with hcdef
  have hd : 0 < 1 - δ := by linarith
  have hc : 2 * c * q < 1 := by
    have : 0 ≤ δ / (2 * q * (1 - δ)) := by positivity
    nlinarith
  have hind' : iIndepFun (fun k ω => c * e k ω ^ 2) P :=
    hind.comp (fun _ x => c * x ^ 2) fun _ => by fun_prop
  have h := Stochastic.LDP.chernoff_iid hind' (fun k => by fun_prop) zero_le_one
    (a := c * ((1 - δ) * q)) (fun k => (mgf_sq_of_law hm hlaw hq hc k).1)
    (fun k => (mgf_sq_of_law hm hlaw hq hc k).2) N
  have hset : {ω | ∑ k ∈ Finset.range N, e k ω ^ 2 ≤ (1 - δ) * N * q} =
      {ω | N * (c * ((1 - δ) * q)) ≤ ∑ k ∈ Finset.range N, c * e k ω ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Finset.mul_sum]
    have hc0 : c < 0 := by
      rw [hcdef]; have : 0 < δ / (2 * q * (1 - δ)) := by positivity
      linarith
    constructor
    · intro h; nlinarith
    · intro h
      have : c * ∑ k ∈ Finset.range N, e k ω ^ 2 ≥ c * ((1 - δ) * N * q) := by linarith
      by_contra hne
      push Not at hne
      nlinarith
  rw [hset]
  refine h.trans (le_of_eq ?_)
  have e1 : c * ((1 - δ) * q) = -(δ / 2) := by rw [hcdef]; field_simp
  have e2 : 1 - 2 * c * q = 1 / (1 - δ) := by rw [hcdef]; field_simp; ring
  rw [e1, e2]
  have hs : 1 / √(1 / (1 - δ)) = exp (log (1 - δ) / 2) := by
    rw [Real.sqrt_div' _ hd.le, Real.sqrt_one, one_div_one_div,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd]
    ring_nf
  rw [hs, neg_mul, one_mul, neg_neg, ← exp_add, ← exp_nat_mul]
  congr 1
  ring

end powerlib.Estimation.YuleWalker
