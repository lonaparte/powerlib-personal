import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.NeymanPearson

/-! # Neyman–Pearson: randomization on the boundary, exact size, necessity

`Stochastic.NeymanPearson.integral_mul_le_lrTest` is the sufficiency half of the
Neyman–Pearson lemma for the non-randomized likelihood-ratio test `1{f₁ > c f₀}`. This module
completes it:
* randomization on the boundary: every test `φ* = 1{f₁ > c f₀} + γ 1{f₁ = c f₀}` with a
  measurable `0 ≤ γ ≤ 1` is most powerful at its size (`integral_mul_le_npTest`);
* exact size: for a level `α` between the sizes of `1{f₁ > c f₀}` and `1{f₁ ≥ c f₀}` a constant
  randomization `γ ∈ [0, 1]` gives size exactly `α` (`exists_npTest_size_eq`);
* necessity: a test `0 ≤ φ ≤ 1` with size at most that of `φ*` and power at least that of `φ*`
  coincides with `φ*` almost everywhere off the boundary `{f₁ = c f₀}`, and for `c > 0` it has
  the same size (`ae_eq_npTest_of_most_powerful`): most powerful tests are likelihood-ratio
  tests.

Scope.
* Real integrable densities `f₀`, `f₁` with respect to an arbitrary measure `ν`, threshold
  `c ≥ 0`; measurable likelihood-ratio regions; randomized tests `0 ≤ φ ≤ 1`.
* every level `0 < α ≤ ∫ f₀` is attained exactly: the threshold is the quantile of the
  likelihood ratio under `f₀` (`exists_lr_threshold`, for measurable `f₀, f₁ ≥ 0`), hence a most
  powerful test of exact size `α` exists (`exists_most_powerful_level`).
* Not done here: the UMP-invariant optimality of the unknown-variance CFAR test
  (`LineDetection.cfar_falseAlarm`): the invariance reduction to the maximal invariant is
  `CFARInvariance.cfar_ump_invariant`; the density of the `F` statistic under the alternative
  (non-central) is not in the library; several bins with product densities are the case `α = Π_j α_j` of this lemma (the
  most powerful test thresholds `Π_j f₁ⱼ/f₀ⱼ`, for the line problem `Σ_j log I₀(A|z_j|/s)`, not
  the energy sum).
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: J. Neyman, E. S. Pearson, Phil. Trans. R. Soc. A 231 (1933); E. L. Lehmann, J. P. Romano,
"Testing Statistical Hypotheses", 3rd ed. (2005) §3.2 (Theorem 3.2.1 (i)–(iii)); S. M. Kay,
"Fundamentals of Statistical Signal Processing, Vol. II" (1998) §3.3; IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §3 and ENTSO-E/WindEurope Technical Group on Forced
Oscillations, Report (2026) (false-alarm controlled detection of oscillations).

Results.
* `npTest` — the randomized likelihood-ratio test.
* `integral_mul_le_npTest` — most powerful at its size (sufficiency, randomized boundary).
* `integral_npTest_const` (size linear in `γ`), `exists_npTest_size_eq` — exact size.
* `ae_eq_npTest_of_most_powerful` — necessity.
* `integral_lrTest_mul`, `exists_lr_threshold` (**the threshold for a prescribed level**),
  `exists_npTest_size_eq_level`, `exists_most_powerful_level` — existence of the most powerful
  test of exact size for every level.

Corrections.
* `NeymanPearson`, `LineDetectionOptimality` (sufficiency only): the necessity half holds — every
  most powerful test of the bin observation agrees almost everywhere with the likelihood-ratio
  (energy) test off the boundary.
-/

noncomputable section

namespace powerlib.Stochastic.NeymanPearson

open MeasureTheory Set Filter Topology

variable {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}

/-- **Randomized likelihood-ratio test**: `1{f₁ > c f₀} + γ 1{f₁ = c f₀}`. -/
def npTest (f₀ f₁ : α → ℝ) (c : ℝ) (γ : α → ℝ) : α → ℝ := fun x =>
  lrTest f₀ f₁ c x + γ x * {x | f₁ x = c * f₀ x}.indicator 1 x

@[tmio T, powerlib_foundation] private theorem npTest_eq (f₀ f₁ : α → ℝ) (c : ℝ) (γ : α → ℝ)
    (x : α) : npTest f₀ f₁ c γ x =
      if c * f₀ x < f₁ x then 1 else if f₁ x = c * f₀ x then γ x else 0 := by
  unfold npTest lrTest
  by_cases h : c * f₀ x < f₁ x
  · have h' : ¬ f₁ x = c * f₀ x := fun h' => by rw [h'] at h; exact lt_irrefl _ h
    simp [Set.indicator, h, h']
  · by_cases h' : f₁ x = c * f₀ x
    · simp [Set.indicator, h']
    · simp [Set.indicator, h, h']

@[tmio T, powerlib_foundation] private theorem npTest_bounds {f₀ f₁ : α → ℝ} {c : ℝ}
    {γ : α → ℝ} (hγ : ∀ x, 0 ≤ γ x ∧ γ x ≤ 1) (x : α) :
    0 ≤ npTest f₀ f₁ c γ x ∧ npTest f₀ f₁ c γ x ≤ 1 := by
  rw [npTest_eq]
  split_ifs
  · norm_num
  · exact hγ x
  · norm_num

@[tmio T, powerlib_foundation] private theorem npTest_pointwise (f₀ f₁ : α → ℝ) (c : ℝ)
    (γ : α → ℝ) {φ : α → ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : α) :
    0 ≤ (npTest f₀ f₁ c γ x - φ x) * (f₁ x - c * f₀ x) := by
  rw [npTest_eq]
  split_ifs with h h'
  · exact mul_nonneg (by linarith [(hφ x).2]) (by linarith)
  · rw [h', sub_self, mul_zero]
  · have : f₁ x < c * f₀ x := lt_of_le_of_ne (not_lt.1 h) h'
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ x).1]) (by linarith)

@[tmio T, powerlib_foundation] private theorem measurable_npTest {f₀ f₁ : α → ℝ} {c : ℝ}
    {γ : α → ℝ} (hset : MeasurableSet {x | c * f₀ x < f₁ x})
    (heq : MeasurableSet {x | f₁ x = c * f₀ x}) (hγ : Measurable γ) :
    Measurable (npTest f₀ f₁ c γ) :=
  (((measurable_const : Measurable (1 : α → ℝ)).indicator hset)).add
    (hγ.mul ((measurable_const : Measurable (1 : α → ℝ)).indicator heq))

/-- The integral identity behind the lemma:
`∫ (φ* − φ)(f₁ − c f₀) = (∫ φ* f₁ − ∫ φ f₁) − c (∫ φ* f₀ − ∫ φ f₀)`, with the integrability
of the four products. -/
@[tmio T, powerlib_foundation] private theorem integral_np_identity {f₀ f₁ φ ψ : α → ℝ} {c : ℝ}
    (hf₀ : Integrable f₀ ν) (hf₁ : Integrable f₁ ν) (hψm : AEStronglyMeasurable ψ ν)
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hφm : AEStronglyMeasurable φ ν) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    Integrable (fun x => (ψ x - φ x) * (f₁ x - c * f₀ x)) ν ∧
    ∫ x, (ψ x - φ x) * (f₁ x - c * f₀ x) ∂ν =
      ((∫ x, ψ x * f₁ x ∂ν) - ∫ x, φ x * f₁ x ∂ν) -
        c * ((∫ x, ψ x * f₀ x ∂ν) - ∫ x, φ x * f₀ x ∂ν) := by
  have iT₀ : Integrable (fun x => ψ x * f₀ x) ν :=
    hf₀.bdd_mul hψm (Filter.Eventually.of_forall hψ)
  have iT₁ : Integrable (fun x => ψ x * f₁ x) ν :=
    hf₁.bdd_mul hψm (Filter.Eventually.of_forall hψ)
  have iφ₀ : Integrable (fun x => φ x * f₀ x) ν :=
    hf₀.bdd_mul hφm (Filter.Eventually.of_forall hφ)
  have iφ₁ : Integrable (fun x => φ x * f₁ x) ν :=
    hf₁.bdd_mul hφm (Filter.Eventually.of_forall hφ)
  have e : (fun x => (ψ x - φ x) * (f₁ x - c * f₀ x)) = fun x =>
      (ψ x * f₁ x - φ x * f₁ x) - c * (ψ x * f₀ x - φ x * f₀ x) := funext fun x => by ring
  have i1 : Integrable (fun x => ψ x * f₁ x - φ x * f₁ x) ν := iT₁.sub iφ₁
  have i0 : Integrable (fun x => c * (ψ x * f₀ x - φ x * f₀ x)) ν := (iT₀.sub iφ₀).const_mul c
  refine ⟨e ▸ i1.sub i0, ?_⟩
  rw [e, integral_sub i1 i0, integral_const_mul, integral_sub iT₁ iφ₁, integral_sub iT₀ iφ₀]

/-- **Neyman–Pearson, randomized boundary.** Integrable densities `f₀`, `f₁`, `c ≥ 0`,
measurable likelihood-ratio regions, a measurable randomization `0 ≤ γ ≤ 1`: every test
`0 ≤ φ ≤ 1` with `∫ φ f₀ ≤ ∫ φ* f₀` has `∫ φ f₁ ≤ ∫ φ* f₁`, `φ* = npTest f₀ f₁ c γ`. -/
@[tmio T, powerlib_foundation] theorem integral_mul_le_npTest {f₀ f₁ : α → ℝ} {c : ℝ}
    {γ : α → ℝ} (hset : MeasurableSet {x | c * f₀ x < f₁ x})
    (heq : MeasurableSet {x | f₁ x = c * f₀ x}) (hγm : Measurable γ)
    (hγ : ∀ x, 0 ≤ γ x ∧ γ x ≤ 1) (hf₀ : Integrable f₀ ν) (hf₁ : Integrable f₁ ν) (hc : 0 ≤ c)
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ ν) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsize : ∫ x, φ x * f₀ x ∂ν ≤ ∫ x, npTest f₀ f₁ c γ x * f₀ x ∂ν) :
    ∫ x, φ x * f₁ x ∂ν ≤ ∫ x, npTest f₀ f₁ c γ x * f₁ x ∂ν := by
  have hb : ∀ {ψ : α → ℝ}, (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) → ∀ x, ‖ψ x‖ ≤ 1 := fun h x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h x).1, (h x).2]
  obtain ⟨-, hid⟩ := integral_np_identity (c := c) hf₀ hf₁
    (measurable_npTest hset heq hγm).aestronglyMeasurable (hb (npTest_bounds hγ)) hφm (hb hφ)
  have hpos : 0 ≤ ∫ x, (npTest f₀ f₁ c γ x - φ x) * (f₁ x - c * f₀ x) ∂ν :=
    integral_nonneg fun x => npTest_pointwise f₀ f₁ c γ hφ x
  rw [hid] at hpos
  have : 0 ≤ c * ((∫ x, npTest f₀ f₁ c γ x * f₀ x ∂ν) - ∫ x, φ x * f₀ x ∂ν) :=
    mul_nonneg hc (by linarith)
  linarith

/-- **Size of a constant randomization**: `∫ φ*_γ f₀ = ∫ 1{f₁ > c f₀} f₀ + γ ∫_{f₁ = c f₀} f₀`. -/
@[tmio T, powerlib_foundation] theorem integral_npTest_const {f₀ f₁ : α → ℝ} {c : ℝ}
    (hset : MeasurableSet {x | c * f₀ x < f₁ x}) (heq : MeasurableSet {x | f₁ x = c * f₀ x})
    (hf₀ : Integrable f₀ ν) (γ : ℝ) :
    ∫ x, npTest f₀ f₁ c (fun _ => γ) x * f₀ x ∂ν =
      ∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν + γ * ∫ x in {x | f₁ x = c * f₀ x}, f₀ x ∂ν := by
  have hTm : AEStronglyMeasurable (lrTest f₀ f₁ c) ν :=
    ((measurable_const : Measurable (1 : α → ℝ)).indicator hset).aestronglyMeasurable
  have hTb : ∀ x, ‖lrTest f₀ f₁ c x‖ ≤ 1 := fun x => by
    unfold lrTest
    by_cases h : c * f₀ x < f₁ x
    · simp [indicator_of_mem (show x ∈ {x | c * f₀ x < f₁ x} from h)]
    · simp [indicator_of_notMem (show x ∉ {x | c * f₀ x < f₁ x} from h)]
  have i1 : Integrable (fun x => lrTest f₀ f₁ c x * f₀ x) ν :=
    hf₀.bdd_mul hTm (Filter.Eventually.of_forall hTb)
  have i2 : Integrable (fun x => γ * ({x | f₁ x = c * f₀ x}.indicator f₀ x)) ν :=
    (hf₀.indicator heq).const_mul γ
  have e : (fun x => npTest f₀ f₁ c (fun _ => γ) x * f₀ x) = fun x =>
      lrTest f₀ f₁ c x * f₀ x + γ * ({x | f₁ x = c * f₀ x}.indicator f₀ x) := by
    funext x
    unfold npTest
    by_cases h : f₁ x = c * f₀ x
    · simp [indicator_of_mem (show x ∈ {x | f₁ x = c * f₀ x} from h)]; ring
    · simp [indicator_of_notMem (show x ∉ {x | f₁ x = c * f₀ x} from h)]
  rw [e, integral_add i1 i2, integral_const_mul, integral_indicator heq]

/-- **Exact size by randomization.** For every level `α` between the size of `1{f₁ > c f₀}` and
that of `1{f₁ ≥ c f₀}` there is a constant `γ ∈ [0, 1]` with `∫ φ*_γ f₀ = α`. -/
@[tmio T, powerlib_foundation] theorem exists_npTest_size_eq {f₀ f₁ : α → ℝ} {c : ℝ}
    (hset : MeasurableSet {x | c * f₀ x < f₁ x}) (heq : MeasurableSet {x | f₁ x = c * f₀ x})
    (hf₀ : Integrable f₀ ν) {a : ℝ} (ha₁ : ∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν ≤ a)
    (ha₂ : a ≤ ∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν + ∫ x in {x | f₁ x = c * f₀ x}, f₀ x ∂ν) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ ∫ x, npTest f₀ f₁ c (fun _ => γ) x * f₀ x ∂ν = a := by
  set s := ∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν
  set b := ∫ x in {x | f₁ x = c * f₀ x}, f₀ x ∂ν
  rcases (show (0 : ℝ) ≤ b by linarith).eq_or_lt with hb | hb
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rw [integral_npTest_const hset heq hf₀, zero_mul, add_zero]
    rw [← hb, add_zero] at ha₂
    linarith
  · refine ⟨(a - s) / b, div_nonneg (by linarith) hb.le, (div_le_one hb).2 (by linarith), ?_⟩
    rw [integral_npTest_const hset heq hf₀, div_mul_cancel₀ _ hb.ne']
    ring

/-- **Neyman–Pearson, necessity.** Under the hypotheses of `integral_mul_le_npTest`, a test
`0 ≤ φ ≤ 1` with size `∫ φ f₀ ≤ ∫ φ* f₀` and power `∫ φ f₁ ≥ ∫ φ* f₁` (a most powerful test at
the size of `φ*`) agrees with `φ*` almost everywhere off the boundary `{f₁ = c f₀}`, and
`c (∫ φ* f₀ − ∫ φ f₀) = 0` (for `c > 0` it exhausts the size). -/
@[tmio T, powerlib_foundation] theorem ae_eq_npTest_of_most_powerful {f₀ f₁ : α → ℝ} {c : ℝ}
    {γ : α → ℝ} (hset : MeasurableSet {x | c * f₀ x < f₁ x})
    (heq : MeasurableSet {x | f₁ x = c * f₀ x}) (hγm : Measurable γ)
    (hγ : ∀ x, 0 ≤ γ x ∧ γ x ≤ 1) (hf₀ : Integrable f₀ ν) (hf₁ : Integrable f₁ ν) (hc : 0 ≤ c)
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ ν) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsize : ∫ x, φ x * f₀ x ∂ν ≤ ∫ x, npTest f₀ f₁ c γ x * f₀ x ∂ν)
    (hpow : ∫ x, npTest f₀ f₁ c γ x * f₁ x ∂ν ≤ ∫ x, φ x * f₁ x ∂ν) :
    (∀ᵐ x ∂ν, f₁ x ≠ c * f₀ x → φ x = npTest f₀ f₁ c γ x) ∧
      c * ((∫ x, npTest f₀ f₁ c γ x * f₀ x ∂ν) - ∫ x, φ x * f₀ x ∂ν) = 0 := by
  have hb : ∀ {ψ : α → ℝ}, (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) → ∀ x, ‖ψ x‖ ≤ 1 := fun h x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h x).1, (h x).2]
  obtain ⟨hint, hid⟩ := integral_np_identity (c := c) hf₀ hf₁
    (measurable_npTest hset heq hγm).aestronglyMeasurable (hb (npTest_bounds hγ)) hφm (hb hφ)
  have hpos : ∀ x, 0 ≤ (npTest f₀ f₁ c γ x - φ x) * (f₁ x - c * f₀ x) :=
    fun x => npTest_pointwise f₀ f₁ c γ hφ x
  have hcs : 0 ≤ c * ((∫ x, npTest f₀ f₁ c γ x * f₀ x ∂ν) - ∫ x, φ x * f₀ x ∂ν) :=
    mul_nonneg hc (by linarith)
  have hI0 : 0 ≤ ∫ x, (npTest f₀ f₁ c γ x - φ x) * (f₁ x - c * f₀ x) ∂ν :=
    integral_nonneg fun x => hpos x
  have hzero : ∫ x, (npTest f₀ f₁ c γ x - φ x) * (f₁ x - c * f₀ x) ∂ν = 0 := by
    rw [hid] at hI0 ⊢; linarith
  refine ⟨?_, by rw [hid] at hzero; linarith⟩
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => hpos x) hint).1 hzero
  filter_upwards [hae] with x hx hne
  have := mul_eq_zero.1 hx
  rcases this with h | h
  · linarith
  · exact absurd (by linarith) hne


/-! ## Every level is attained: the threshold as a quantile of the likelihood ratio -/

/-- The size of `1{f₁ > c f₀}` is the `f₀`-mass of the region: `∫ 1{f₁ > c f₀} f₀ =
∫_{f₁ > c f₀} f₀`. -/
@[tmio T, powerlib_foundation] theorem integral_lrTest_mul (f₀ f₁ : α → ℝ) (c : ℝ)
    (hset : MeasurableSet {x | c * f₀ x < f₁ x}) :
    ∫ x, lrTest f₀ f₁ c x * f₀ x ∂ν = ∫ x in {x | c * f₀ x < f₁ x}, f₀ x ∂ν := by
  rw [← integral_indicator hset]
  congr 1; funext x
  unfold lrTest
  by_cases h : c * f₀ x < f₁ x
  · simp [indicator_of_mem (show x ∈ {x | c * f₀ x < f₁ x} from h)]
  · simp [indicator_of_notMem (show x ∉ {x | c * f₀ x < f₁ x} from h)]

/-- **Existence of the threshold (quantile of the likelihood ratio under `H₀`).** Measurable
densities `f₀, f₁ ≥ 0`, `f₀` integrable, a level `0 < a ≤ ∫ f₀`: there is `c ≥ 0` with
`∫_{f₁ > c f₀} f₀ ≤ a ≤ ∫_{f₁ ≥ c f₀} f₀`, namely `c = inf {c ≥ 0 : ∫_{f₁ > c f₀} f₀ ≤ a}` (the
size is antitone and right-continuous in `c`, tends to `0`, and its left limit is the mass of
`{f₁ ≥ c f₀}`). -/
@[tmio T, powerlib_foundation] theorem exists_lr_threshold {f₀ f₁ : α → ℝ} (hf₀m : Measurable f₀)
    (hf₁m : Measurable f₁) (hf₀ : Integrable f₀ ν) (h0 : ∀ x, 0 ≤ f₀ x) (h1 : ∀ x, 0 ≤ f₁ x)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ ∫ x, f₀ x ∂ν) :
    ∃ c, 0 ≤ c ∧ ∫ x in {x | c * f₀ x < f₁ x}, f₀ x ∂ν ≤ a ∧
      a ≤ ∫ x in {x | c * f₀ x ≤ f₁ x}, f₀ x ∂ν := by
  set S : ℝ → Set α := fun c => {x | c * f₀ x < f₁ x}
  set G : ℝ → ℝ := fun c => ∫ x in S c, f₀ x ∂ν
  have hSm : ∀ c, MeasurableSet (S c) := fun c => measurableSet_lt (by fun_prop) hf₁m
  have hS_anti : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → S d ⊆ S c := fun {c d} hc hcd x hx => by
    simp only [S, mem_ofPred_eq] at hx ⊢
    nlinarith [h0 x]
  have hG_anti : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → G d ≤ G c := fun hc hcd =>
    setIntegral_mono_set hf₀.integrableOn (Eventually.of_forall h0)
      (Eventually.of_forall (hS_anti hc hcd))
  -- G n → 0
  have hGn : Tendsto (fun n : ℕ => G n) atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ => S n) := fun m n hmn =>
      hS_anti (Nat.cast_nonneg m) (by exact_mod_cast hmn)
    have := tendsto_setIntegral_of_antitone (μ := ν) (f := f₀) (s := fun n : ℕ => S n)
      (fun n => hSm n) hanti ⟨0, hf₀.integrableOn⟩
    have hz : ∫ x in ⋂ n : ℕ, S n, f₀ x ∂ν = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      simp only [mem_iInter, S, mem_ofPred_eq] at hx
      by_contra hne
      have hpos : 0 < f₀ x := lt_of_le_of_ne (h0 x) (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (f₁ x / f₀ x)
      have := hx n
      rw [div_lt_iff₀ hpos] at hn
      linarith
    rw [hz] at this
    exact this
  set A : Set ℝ := {c | 0 ≤ c ∧ G c ≤ a}
  obtain ⟨n₀, hn₀⟩ := (hGn.eventually (gt_mem_nhds ha)).exists
  have hAne : A.Nonempty := ⟨(n₀ : ℝ), ⟨Nat.cast_nonneg _, hn₀.le⟩⟩
  have hAbdd : BddBelow A := ⟨0, fun c hc => hc.1⟩
  set c := sInf A
  have hc0 : 0 ≤ c := le_csInf hAne fun c hc => hc.1
  -- (i) right-continuity: G c ≤ a
  have hGc : G c ≤ a := by
    set d : ℕ → ℝ := fun k => c + 1 / (k + 1)
    have hd : ∀ k, G (d k) ≤ a := fun k => by
      obtain ⟨b, hbA, hb⟩ := (csInf_lt_iff hAbdd hAne).1
        (show c < d k by simp only [d]; linarith [show (0 : ℝ) < 1 / (k + 1) by positivity])
      exact (hG_anti hbA.1 hb.le).trans hbA.2
    have hmono : Monotone (fun k => S (d k)) := fun m n hmn => hS_anti (by positivity)
      (by simp only [d]; gcongr)
    have hU : (⋃ k, S (d k)) = S c := by
      ext x
      simp only [mem_iUnion, S, mem_ofPred_eq, d]
      constructor
      · rintro ⟨k, hk⟩
        have : 0 ≤ 1 / ((k : ℝ) + 1) * f₀ x := by have := h0 x; positivity
        nlinarith
      · intro hx
        rcases (h0 x).eq_or_lt with h | h
        · exact ⟨0, by rw [← h] at hx ⊢; simpa using hx⟩
        · obtain ⟨k, hk⟩ := exists_nat_gt (f₀ x / (f₁ x - c * f₀ x))
          refine ⟨k, ?_⟩
          have hδ : 0 < f₁ x - c * f₀ x := by linarith
          rw [div_lt_iff₀ hδ] at hk
          have : 1 / ((k : ℝ) + 1) * f₀ x < f₁ x - c * f₀ x := by
            rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
            nlinarith
          linarith [show (c + 1 / ((k : ℝ) + 1)) * f₀ x = c * f₀ x + 1 / ((k : ℝ) + 1) * f₀ x by
            ring]
    have := tendsto_setIntegral_of_monotone (μ := ν) (f := f₀) (fun k => hSm (d k)) hmono
      hf₀.integrableOn
    rw [hU] at this
    exact le_of_tendsto' this hd
  refine ⟨c, hc0, hGc, ?_⟩
  have hTm : MeasurableSet {x | c * f₀ x ≤ f₁ x} := measurableSet_le (by fun_prop) hf₁m
  rcases hc0.eq_or_lt with hc | hc
  · have : {x | c * f₀ x ≤ f₁ x} = univ := by
      ext x; simp only [← hc, zero_mul, mem_ofPred_eq, mem_univ, iff_true]; exact h1 x
    rw [this, Measure.restrict_univ]
    exact ha1
  -- (ii) left limit
  set e : ℕ → ℝ := fun k => c - c / (k + 2)
  have he0 : ∀ k, 0 ≤ e k := fun k => by
    simp only [e]
    have : c / ((k : ℝ) + 2) ≤ c :=
      div_le_self hc.le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    linarith
  have hea : ∀ k, a ≤ G (e k) := fun k => by
    by_contra hlt
    push Not at hlt
    have hmem : e k ∈ A := ⟨he0 k, hlt.le⟩
    have := csInf_le hAbdd hmem
    simp only [e] at this
    have : 0 < c / ((k : ℝ) + 2) := by positivity
    linarith
  have hanti : Antitone (fun k => S (e k)) := fun m n hmn => hS_anti (he0 m)
    (by simp only [e]; gcongr)
  have hI := tendsto_setIntegral_of_antitone (μ := ν) (f := f₀) (s := fun k => S (e k))
    (fun k => hSm (e k)) hanti ⟨0, hf₀.integrableOn⟩
  have hsub : (⋂ k, S (e k)) ⊆ {x | c * f₀ x ≤ f₁ x} := by
    intro x hx
    simp only [mem_iInter, S, e, mem_ofPred_eq] at hx ⊢
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (c * f₀ x / (c * f₀ x - f₁ x))
    have hδ : 0 < c * f₀ x - f₁ x := by linarith
    rw [div_lt_iff₀ hδ] at hk
    have := hx k
    have h2 : c / ((k : ℝ) + 2) * f₀ x * ((k : ℝ) + 2) = c * f₀ x := by field_simp
    nlinarith [h0 x]
  calc a ≤ ∫ x in ⋂ k, S (e k), f₀ x ∂ν := ge_of_tendsto' hI hea
    _ ≤ _ := setIntegral_mono_set hf₀.integrableOn (Eventually.of_forall h0)
        (Eventually.of_forall hsub)

/-- **Exact size for every level.** Under the hypotheses of `exists_lr_threshold`, there are a
threshold `c ≥ 0` and a constant randomization `γ ∈ [0, 1]` such that the randomized
likelihood-ratio test `φ* = 1{f₁ > c f₀} + γ 1{f₁ = c f₀}` has size exactly `a`. -/
@[tmio T, powerlib_foundation] theorem exists_npTest_size_eq_level {f₀ f₁ : α → ℝ}
    (hf₀m : Measurable f₀) (hf₁m : Measurable f₁) (hf₀ : Integrable f₀ ν) (h0 : ∀ x, 0 ≤ f₀ x)
    (h1 : ∀ x, 0 ≤ f₁ x) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ ∫ x, f₀ x ∂ν) :
    ∃ c γ : ℝ, 0 ≤ c ∧ 0 ≤ γ ∧ γ ≤ 1 ∧
      ∫ x, npTest f₀ f₁ c (fun _ => γ) x * f₀ x ∂ν = a := by
  obtain ⟨c, hc, hlo, hhi⟩ := exists_lr_threshold hf₀m hf₁m hf₀ h0 h1 ha ha1
  have hset : MeasurableSet {x | c * f₀ x < f₁ x} := measurableSet_lt (by fun_prop) hf₁m
  have heq : MeasurableSet {x | f₁ x = c * f₀ x} := measurableSet_eq_fun hf₁m (by fun_prop)
  have hU : {x | c * f₀ x ≤ f₁ x} = {x | c * f₀ x < f₁ x} ∪ {x | f₁ x = c * f₀ x} := by
    ext x; simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.symm.le
  have hdisj : Disjoint {x | c * f₀ x < f₁ x} {x | f₁ x = c * f₀ x} := by
    rw [Set.disjoint_left]; intro x hx hx'
    simp only [mem_ofPred_eq] at hx hx'
    rw [hx'] at hx; exact lt_irrefl _ hx
  rw [hU, setIntegral_union hdisj heq hf₀.integrableOn hf₀.integrableOn] at hhi
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_npTest_size_eq (a := a) hset heq hf₀
    (by rw [integral_lrTest_mul f₀ f₁ c hset]; exact hlo)
    (by rw [integral_lrTest_mul f₀ f₁ c hset]; exact hhi)
  exact ⟨c, γ, hc, hγ0, hγ1, hγ⟩

/-- **Neyman–Pearson, existence.** For every level `0 < a ≤ ∫ f₀` (in particular every
`a ∈ (0, 1]` for a probability density `f₀`) there is a most powerful test of exact size `a`: a
randomized likelihood-ratio test `φ*` of size `a` whose power `∫ φ* f₁` is at least that of every
test `0 ≤ φ ≤ 1` with `∫ φ f₀ ≤ a`. -/
@[tmio T, powerlib_foundation] theorem exists_most_powerful_level {f₀ f₁ : α → ℝ}
    (hf₀m : Measurable f₀) (hf₁m : Measurable f₁) (hf₀ : Integrable f₀ ν) (hf₁ : Integrable f₁ ν)
    (h0 : ∀ x, 0 ≤ f₀ x) (h1 : ∀ x, 0 ≤ f₁ x) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ ∫ x, f₀ x ∂ν) :
    ∃ c γ : ℝ, 0 ≤ c ∧ 0 ≤ γ ∧ γ ≤ 1 ∧
      ∫ x, npTest f₀ f₁ c (fun _ => γ) x * f₀ x ∂ν = a ∧
      ∀ φ : α → ℝ, AEStronglyMeasurable φ ν → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
        ∫ x, φ x * f₀ x ∂ν ≤ a →
          ∫ x, φ x * f₁ x ∂ν ≤ ∫ x, npTest f₀ f₁ c (fun _ => γ) x * f₁ x ∂ν := by
  obtain ⟨c, γ, hc, hγ0, hγ1, hsize⟩ := exists_npTest_size_eq_level hf₀m hf₁m hf₀ h0 h1 ha ha1
  refine ⟨c, γ, hc, hγ0, hγ1, hsize, fun φ hφm hφ hφa => ?_⟩
  exact integral_mul_le_npTest (measurableSet_lt (by fun_prop) hf₁m)
    (measurableSet_eq_fun hf₁m (by fun_prop)) measurable_const (fun _ => ⟨hγ0, hγ1⟩) hf₀ hf₁ hc
    hφm hφ (hsize ▸ hφa)


end powerlib.Stochastic.NeymanPearson
