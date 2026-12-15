import dependencies.Mathlib
import theorem.Attributes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The Neyman–Pearson lemma for densities

The likelihood-ratio test `1{f₁ > c f₀}` is most powerful at its size among all randomized tests
`0 ≤ φ ≤ 1`, for densities `f₀`, `f₁` of the null and the alternative with respect to a common
measure; a threshold test `1{T > t}` whose rejection region is a likelihood-ratio region (a
monotone likelihood ratio in `T`) inherits the optimality. The Gaussian shift is such a case.

Scope.
* Arbitrary measure space `(α, ν)`, real integrable densities `f₀`, `f₁` (not required to be
  normalized or nonnegative), threshold `c ≥ 0`, measurable likelihood-ratio region; size and
  power are `∫ φ f₀` and `∫ φ f₁`. Mathlib has no Neyman–Pearson lemma.
* Only the sufficiency half (the likelihood-ratio test is most powerful) is proved here; the
  randomization on `{f₁ = c f₀}`, exact size for every level `α` (the threshold as a quantile of
  the likelihood ratio, `exists_most_powerful_level`), and the necessity half (every most
  powerful test is of this form a.e.) are `theorem/Stochastic/NeymanPearsonNecessity.lean`.
* Generic mathematics; no model.

Source: J. Neyman, E. S. Pearson, Phil. Trans. R. Soc. A 231 (1933); E. L. Lehmann, J. P. Romano,
*Testing Statistical Hypotheses*, 3rd ed. (2005), Thm. 3.2.1 (NP lemma) and §3.4 (monotone
likelihood ratio); S. M. Kay, *Fundamentals of Statistical Signal Processing, Vol. II* (1998),
§3.3; detection of oscillations from records as in IEEE PES TR-110 "Forced Oscillations in Power
Systems" (2023) §3.

Results.
* `lrTest` — the likelihood-ratio test `1{f₁ > c f₀}`.
* `integral_mul_le_lrTest` — **the Neyman–Pearson lemma**.
* `integral_mul_le_threshold` — threshold tests on a statistic with a monotone likelihood ratio
  are most powerful at their level.
* `setOf_lt_eq_lrRegion_gaussian` — `N(0, v)` against `N(a, v)`, `a > 0`: `{x > t}` is a
  likelihood-ratio region.
-/

noncomputable section
namespace powerlib.Stochastic.NeymanPearson

open MeasureTheory Set

variable {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}

/-- The likelihood-ratio test `1{f₁ > c f₀}` as a `{0, 1}`-valued function. -/
def lrTest (f₀ f₁ : α → ℝ) (c : ℝ) : α → ℝ :=
  {x | c * f₀ x < f₁ x}.indicator 1

@[tmio T, powerlib_foundation] private theorem lrTest_mem (f₀ f₁ : α → ℝ) (c : ℝ) (x : α) :
    lrTest f₀ f₁ c x = 0 ∨ lrTest f₀ f₁ c x = 1 := by
  unfold lrTest
  by_cases h : c * f₀ x < f₁ x
  · right; simp [indicator_of_mem (show x ∈ {x | c * f₀ x < f₁ x} from h)]
  · left; simp [indicator_of_notMem (show x ∉ {x | c * f₀ x < f₁ x} from h)]

/-- The key pointwise inequality: `(φ* − φ)(f₁ − c f₀) ≥ 0` for every test `0 ≤ φ ≤ 1`. -/
@[tmio T, powerlib_foundation] private theorem lrTest_pointwise (f₀ f₁ : α → ℝ) (c : ℝ)
    {φ : α → ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : α) :
    0 ≤ (lrTest f₀ f₁ c x - φ x) * (f₁ x - c * f₀ x) := by
  unfold lrTest
  by_cases h : c * f₀ x < f₁ x
  · rw [indicator_of_mem (show x ∈ {x | c * f₀ x < f₁ x} from h), Pi.one_apply]
    exact mul_nonneg (by linarith [(hφ x).2]) (by linarith)
  · rw [indicator_of_notMem (show x ∉ {x | c * f₀ x < f₁ x} from h)]
    push Not at h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ x).1]) (by linarith)

/-- **The Neyman–Pearson lemma.** Let `f₀`, `f₁` be integrable densities (with respect to a
common measure `ν`) of the null and the alternative, `c ≥ 0`, and `φ* = 1{f₁ > c f₀}` the
likelihood-ratio test. Every (randomized) test `0 ≤ φ ≤ 1` whose size does not exceed that of
`φ*`, `∫ φ f₀ ≤ ∫ φ* f₀`, has at most the power of `φ*`: `∫ φ f₁ ≤ ∫ φ* f₁`. -/
@[tmio T, powerlib_foundation] theorem integral_mul_le_lrTest {f₀ f₁ : α → ℝ} {c : ℝ}
    (hset : MeasurableSet {x | c * f₀ x < f₁ x}) (hf₀ : Integrable f₀ ν)
    (hf₁ : Integrable f₁ ν) (hc : 0 ≤ c) {φ : α → ℝ}
    (hφm : AEStronglyMeasurable φ ν) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsize : ∫ x, φ x * f₀ x ∂ν ≤ ∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν) :
    ∫ x, φ x * f₁ x ∂ν ≤ ∫ x, lrTest f₀ f₁ c x * f₁ x ∂ν := by
  have hTm : AEStronglyMeasurable (lrTest f₀ f₁ c) ν :=
    ((measurable_const : Measurable (1 : α → ℝ)).indicator hset).aestronglyMeasurable
  have hTb : ∀ x, ‖lrTest f₀ f₁ c x‖ ≤ 1 := fun x => by
    rcases lrTest_mem f₀ f₁ c x with h | h <;> simp [h]
  have hφb : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hφ x).1, (hφ x).2]
  have iT₀ : Integrable (fun x => lrTest f₀ f₁ c x * f₀ x) ν :=
    hf₀.bdd_mul hTm (Filter.Eventually.of_forall hTb)
  have iT₁ : Integrable (fun x => lrTest f₀ f₁ c x * f₁ x) ν :=
    hf₁.bdd_mul hTm (Filter.Eventually.of_forall hTb)
  have iφ₀ : Integrable (fun x => φ x * f₀ x) ν :=
    hf₀.bdd_mul hφm (Filter.Eventually.of_forall hφb)
  have iφ₁ : Integrable (fun x => φ x * f₁ x) ν :=
    hf₁.bdd_mul hφm (Filter.Eventually.of_forall hφb)
  have hpos : 0 ≤ ∫ x, (lrTest f₀ f₁ c x - φ x) * (f₁ x - c * f₀ x) ∂ν :=
    integral_nonneg fun x => lrTest_pointwise f₀ f₁ c hφ x
  have hexp : ∫ x, (lrTest f₀ f₁ c x - φ x) * (f₁ x - c * f₀ x) ∂ν =
      ((∫ x, lrTest f₀ f₁ c x * f₁ x ∂ν) - ∫ x, φ x * f₁ x ∂ν) -
        c * ((∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν) - ∫ x, φ x * f₀ x ∂ν) := by
    have e : (fun x => (lrTest f₀ f₁ c x - φ x) * (f₁ x - c * f₀ x)) = fun x =>
        (lrTest f₀ f₁ c x * f₁ x - φ x * f₁ x) -
          c * (lrTest f₀ f₁ c x * f₀ x - φ x * f₀ x) := funext fun x => by ring
    have i1 : Integrable (fun x => lrTest f₀ f₁ c x * f₁ x - φ x * f₁ x) ν := iT₁.sub iφ₁
    have i0 : Integrable (fun x => c * (lrTest f₀ f₁ c x * f₀ x - φ x * f₀ x)) ν :=
      (iT₀.sub iφ₀).const_mul c
    rw [e, integral_sub i1 i0, integral_const_mul,
      integral_sub iT₁ iφ₁, integral_sub iT₀ iφ₀]
  rw [hexp] at hpos
  have : 0 ≤ c * ((∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν) - ∫ x, φ x * f₀ x ∂ν) :=
    mul_nonneg hc (by linarith)
  linarith

/-- **Most powerful threshold tests under a monotone likelihood ratio.** If the rejection region
`{T > t}` of a statistic `T` is a likelihood-ratio region `{f₁ > c f₀}` (`c ≥ 0`; e.g. the
likelihood ratio is an increasing function of `T`), then the threshold test `1{T > t}` is most
powerful at its level: every test `0 ≤ φ ≤ 1` with `∫ φ f₀ ≤ ∫_{T > t} f₀` has
`∫ φ f₁ ≤ ∫_{T > t} f₁`. -/
@[tmio T, powerlib_foundation] theorem integral_mul_le_threshold {f₀ f₁ : α → ℝ}
    (hf₀ : Integrable f₀ ν) (hf₁ : Integrable f₁ ν) {c : ℝ} (hc : 0 ≤ c) {T : α → ℝ}
    (hT : Measurable T) {t : ℝ} (hreg : {x | t < T x} = {x | c * f₀ x < f₁ x}) {φ : α → ℝ}
    (hφm : AEStronglyMeasurable φ ν) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsize : ∫ x, φ x * f₀ x ∂ν ≤ ∫ x in {x | t < T x}, f₀ x ∂ν) :
    ∫ x, φ x * f₁ x ∂ν ≤ ∫ x in {x | t < T x}, f₁ x ∂ν := by
  have hset : MeasurableSet {x | c * f₀ x < f₁ x} := hreg ▸ measurableSet_lt measurable_const hT
  have hind : ∀ f : α → ℝ, ∫ x in {x | t < T x}, f x ∂ν = ∫ x, lrTest f₀ f₁ c x * f x ∂ν := by
    intro f
    rw [hreg, ← integral_indicator hset]
    congr 1
    funext x
    unfold lrTest
    by_cases h : c * f₀ x < f₁ x
    · simp [indicator_of_mem (show x ∈ {x | c * f₀ x < f₁ x} from h)]
    · simp [indicator_of_notMem (show x ∉ {x | c * f₀ x < f₁ x} from h)]
  rw [hind] at hsize ⊢
  exact integral_mul_le_lrTest hset hf₀ hf₁ hc hφm hφ hsize

/-- **The Gaussian shift has a monotone likelihood ratio**: for `N(0, v)` against `N(a, v)`,
`a > 0`, `v > 0`, the region `{x > t}` is the likelihood-ratio region
`{f_a > c f_0}` with `c = exp((2at − a²)/(2v))`. With `integral_mul_le_threshold`, the
threshold test `1{x > t}` on a matched-filter statistic is most powerful at its level. -/
@[tmio T, powerlib_foundation] theorem setOf_lt_eq_lrRegion_gaussian {a : ℝ} (ha : 0 < a)
    {v : NNReal} (hv : v ≠ 0) (t : ℝ) :
    {x : ℝ | t < x} = {x | Real.exp ((2 * a * t - a ^ 2) / (2 * v)) *
      ProbabilityTheory.gaussianPDFReal 0 v x < ProbabilityTheory.gaussianPDFReal a v x} := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  ext x
  simp only [mem_ofPred_eq, ProbabilityTheory.gaussianPDFReal, sub_zero]
  have hK : 0 < (√(2 * Real.pi * v))⁻¹ := by positivity
  rw [mul_left_comm, mul_lt_mul_iff_right₀ hK, ← Real.exp_add, Real.exp_lt_exp]
  have e : (2 * a * t - a ^ 2) / (2 * v) + -x ^ 2 / (2 * v) =
      (2 * a * t - a ^ 2 - x ^ 2) / (2 * v) := by ring
  rw [e, div_lt_div_iff_of_pos_right (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end powerlib.Stochastic.NeymanPearson
