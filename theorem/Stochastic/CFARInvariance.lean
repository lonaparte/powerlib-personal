import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.NeymanPearson

/-! # Invariance reduction of the unknown-variance CFAR test

`LineDetection.cfar_falseAlarm` gives the exact false-alarm law of the CFAR ratio test
`T = |Y₀|²/Σ_r |Y_r|²` (test bin against reference bins, noise level unknown), and
`CFARDetection` its power. This module proves the invariance half of its optimality:
* `T` is invariant under a common scaling of all bins (the unknown noise level) and under
  separate rotations of the test block and of the reference block (unknown phase, the
  reference bins exchangeable), and it is a **maximal invariant**: every invariant test is a
  function of `T`;
* hence, as soon as the law of `T` has a monotone likelihood ratio, the threshold test
  `1{T > t₀}` is **uniformly most powerful among invariant tests** at its size (the
  Neyman–Pearson lemma `integral_mul_le_threshold` applied to the law of `T`).

Scope.
* Observation `(y₀, y₁)` in a product of two real inner product spaces (`E₀ = ℝ²` the test bin,
  `E₁ = ℝ^{2L}` the reference bins), Borel; arbitrary laws `μ₀`, `μ₁` with
  `μ(y₁ = 0) = 0`; the law of `T` given by densities w.r.t. an arbitrary measure on `ℝ`;
  measurable randomized tests `0 ≤ φ ≤ 1`.
* The densities of `T` and the monotonicity of their ratio are the hypotheses `hmap₀`, `hmap₁`,
  `hreg` of `cfar_ump_invariant`. For Gaussian observations they are derived in
  `theorem/Stochastic/CFARLaws.lean` (central and noncentral `F` laws, the likelihood ratio
  `g₁(t)/g₀(t) = e^{−λa²} Σ_k (λa²)^k Γ(L + k + 1)/(k!² Γ(L + 1)) (t/(1 + t))^k` for `E₀ = ℝ²`,
  `E₁ = ℝ^{2L}`, strictly increasing in `t`), and the theorem holds without these hypotheses
  (`CFARLaws.cfar_ump_invariant_gaussian`).
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: E. L. Lehmann, J. P. Romano, "Testing Statistical Hypotheses", 3rd ed. (2005) §6.2–§6.3
(maximal invariants, UMP invariant tests), §6.4 (the `F` test); S. M. Kay, "Fundamentals of
Statistical Signal Processing, Vol. II" (1998) §9.4 (CFAR detection); H. M. Finn, R. S. Johnson,
RCA Review 29 (1968); IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 and
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026) (detection of
oscillations from ambient records).

Results.
* `cfarRatio`, `cfarRatio_invariant`, `eq_of_cfarRatio_eq` — the maximal invariant.
* `measurable_cfarRatio`, `integral_comp_cfarRatio`, `cfar_ump_invariant` — UMP-invariance of the
  CFAR test under a monotone likelihood ratio of `T`.

Corrections.
* `NeymanPearsonNecessity` ("the UMP-invariant optimality of the unknown-variance CFAR test
  needs the invariance reduction"): the invariance reduction holds; the non-central `F`
  density of the maximal invariant is `CFARLaws.map_cfarRatio_cfarGaussLaw`.
-/

noncomputable section

namespace powerlib.Stochastic.NeymanPearson

open MeasureTheory Set
open scoped ENNReal

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]

/-- The CFAR statistic of a test block `y₀` (the test bin, `E₀ = ℝ²`) and a reference block
`y₁` (the reference bins, `E₁ = ℝ^{2L}`): `T = ‖y₀‖²/‖y₁‖²`. -/
def cfarRatio (y : E₀ × E₁) : ℝ := ‖y.1‖ ^ 2 / ‖y.2‖ ^ 2

/-- **The CFAR statistic is invariant** under a common scaling `c ≠ 0` and separate rotations
(linear isometries) of the two blocks. -/
@[tmio T, powerlib_foundation] theorem cfarRatio_invariant (y : E₀ × E₁) {c : ℝ} (hc : c ≠ 0)
    (U₀ : E₀ ≃ₗᵢ[ℝ] E₀) (U₁ : E₁ ≃ₗᵢ[ℝ] E₁) :
    cfarRatio (c • U₀ y.1, c • U₁ y.2) = cfarRatio y := by
  simp only [cfarRatio, norm_smul, LinearIsometryEquiv.norm_map, mul_pow]
  have : ‖c‖ ^ 2 ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ this]

/-- **The CFAR statistic is a maximal invariant.** A function `φ` invariant under common scaling
`c > 0` and separate isometries of the two blocks takes the same value at any two observations
with nonzero reference block and the same ratio `T`: invariant tests are functions of `T`
(the isometries are reflections, `Submodule.reflection_sub`). -/
@[tmio T, powerlib_foundation] theorem eq_of_cfarRatio_eq {β : Type*} {φ : E₀ × E₁ → β}
    (hscale : ∀ c : ℝ, 0 < c → ∀ y : E₀ × E₁, φ (c • y.1, c • y.2) = φ y)
    (hrot : ∀ (U₀ : E₀ ≃ₗᵢ[ℝ] E₀) (U₁ : E₁ ≃ₗᵢ[ℝ] E₁) (y : E₀ × E₁),
      φ (U₀ y.1, U₁ y.2) = φ y)
    {y y' : E₀ × E₁} (hy : y.2 ≠ 0) (hy' : y'.2 ≠ 0) (h : cfarRatio y = cfarRatio y') :
    φ y = φ y' := by
  have h2 : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have h2' : 0 < ‖y'.2‖ := norm_pos_iff.2 hy'
  set c := ‖y'.2‖ / ‖y.2‖ with hc
  have hc0 : 0 < c := div_pos h2' h2
  have n1 : ‖c • y.1‖ = ‖y'.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hc]
    simp only [cfarRatio] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have : (‖y.1‖ * ‖y'.2‖) ^ 2 = (‖y'.1‖ * ‖y.2‖) ^ 2 := by rw [mul_pow, mul_pow]; linarith
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 this
    field_simp
    linarith
  have n2 : ‖c • y.2‖ = ‖y'.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hc]; field_simp
  rw [← hscale c hc0 y]
  have := hrot (Submodule.reflection (ℝ ∙ (c • y.1 - y'.1))ᗮ)
    (Submodule.reflection (ℝ ∙ (c • y.2 - y'.2))ᗮ)
    (c • y.1, c • y.2)
  simp only [Submodule.reflection_sub n1, Submodule.reflection_sub n2] at this
  rw [← this]

section Measure
variable [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace E₁] [BorelSpace E₁]

omit [InnerProductSpace ℝ E₀] [InnerProductSpace ℝ E₁] in
/-- `T` is measurable. -/
@[tmio T, powerlib_foundation] theorem measurable_cfarRatio :
    Measurable (cfarRatio : E₀ × E₁ → ℝ) := by
  unfold cfarRatio; fun_prop

omit [InnerProductSpace ℝ E₀] [InnerProductSpace ℝ E₁] in
/-- Expectations of functions of `T` through its density: if the law of `T` under `μ` is
`g ν`, then `∫ f(T) dμ = ∫ f g dν`. -/
@[tmio T, powerlib_foundation] theorem integral_comp_cfarRatio {μ : Measure (E₀ × E₁)}
    {ν : Measure ℝ} {g : ℝ → ℝ} (hgm : Measurable g) (hgp : ∀ t, 0 ≤ g t)
    (hmap : μ.map cfarRatio = ν.withDensity (fun t => ENNReal.ofReal (g t)))
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (cfarRatio y) ∂μ = ∫ t, f t * g t ∂ν := by
  rw [← integral_map measurable_cfarRatio.aemeasurable hf.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (hgp t), smul_eq_mul, mul_comm]

/-- **The CFAR test is uniformly most powerful among scale- and rotation-invariant tests**, given
the monotone likelihood ratio of the maximal invariant. Laws `μ₀` (noise only, any noise level)
and `μ₁` (alternative) of the observation `(y₀, y₁)` with null reference block of measure `0`;
the law of `T` has densities `g₀`, `g₁` w.r.t. `ν`, and the threshold region `{T > t₀}` is the
likelihood-ratio region `{g₁ > c g₀}` (`c ≥ 0`). Then every measurable invariant test
`0 ≤ φ ≤ 1` with size at most that of `1{T > t₀}` has power at most that of `1{T > t₀}`. The
hypotheses `hmap₀`, `hmap₁`, `hreg` (the densities of the central and non-central `F` statistic
and their monotone ratio) are discharged for Gaussian observations in
`CFARLaws.cfar_ump_invariant_gaussian`. -/
@[tmio T, powerlib_foundation] theorem cfar_ump_invariant {μ₀ μ₁ : Measure (E₀ × E₁)}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hn₀ : μ₀ {y | y.2 = 0} = 0)
    (hn₁ : μ₁ {y | y.2 = 0} = 0)
    {ν : Measure ℝ} {g₀ g₁ : ℝ → ℝ} (hg₀m : Measurable g₀) (hg₁m : Measurable g₁)
    (hg₀p : ∀ t, 0 ≤ g₀ t) (hg₁p : ∀ t, 0 ≤ g₁ t) (hg₀i : Integrable g₀ ν)
    (hg₁i : Integrable g₁ ν)
    (hmap₀ : μ₀.map cfarRatio = ν.withDensity (fun t => ENNReal.ofReal (g₀ t)))
    (hmap₁ : μ₁.map cfarRatio = ν.withDensity (fun t => ENNReal.ofReal (g₁ t)))
    {c t₀ : ℝ} (hc : 0 ≤ c) (hreg : {t | t₀ < t} = {t | c * g₀ t < g₁ t})
    {e₀ : E₀} {e₁ : E₁} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    {φ : E₀ × E₁ → ℝ} (hφm : Measurable φ) (hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hscale : ∀ c : ℝ, 0 < c → ∀ y : E₀ × E₁, φ (c • y.1, c • y.2) = φ y)
    (hrot : ∀ (U₀ : E₀ ≃ₗᵢ[ℝ] E₀) (U₁ : E₁ ≃ₗᵢ[ℝ] E₁) (y : E₀ × E₁),
      φ (U₀ y.1, U₁ y.2) = φ y)
    (hsize : ∫ y, φ y ∂μ₀ ≤ μ₀.real {y | t₀ < cfarRatio y}) :
    ∫ y, φ y ∂μ₁ ≤ μ₁.real {y | t₀ < cfarRatio y} := by
  set ψ : ℝ → ℝ := fun t => φ (√t • e₀, e₁)
  have hψm : Measurable ψ := hφm.comp (by fun_prop)
  have he₁0 : e₁ ≠ 0 := by rintro rfl; simp at he₁
  have hφψ : ∀ y : E₀ × E₁, y.2 ≠ 0 → φ y = ψ (cfarRatio y) := fun y hy => by
    refine eq_of_cfarRatio_eq hscale hrot hy (y' := (√(cfarRatio y) • e₀, e₁)) he₁0 ?_
    have hr : 0 ≤ cfarRatio y := by unfold cfarRatio; positivity
    show cfarRatio y = ‖√(cfarRatio y) • e₀‖ ^ 2 / ‖e₁‖ ^ 2
    rw [norm_smul, he₀, he₁, mul_one, one_pow, div_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hr]
  have hae : ∀ {μ : Measure (E₀ × E₁)}, μ {y | y.2 = 0} = 0 →
      (fun y => φ y) =ᵐ[μ] fun y => ψ (cfarRatio y) := fun {μ} hn => by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hn
    by_contra h
    exact hy (hφψ y h)
  have hS : ∀ {μ : Measure (E₀ × E₁)} {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      μ.map cfarRatio = ν.withDensity (fun t => ENNReal.ofReal (g t)) → IsFiniteMeasure μ →
      μ.real {y | t₀ < cfarRatio y} = ∫ t in {t | t₀ < t}, g t ∂ν := fun {μ g} hgm hgp hmap _ => by
    have hm : MeasurableSet {t : ℝ | t₀ < t} := measurableSet_lt measurable_const measurable_id
    have h1 := integral_comp_cfarRatio hgm hgp hmap
      (f := {t : ℝ | t₀ < t}.indicator 1) (measurable_one.indicator hm)
    rw [← integral_indicator hm]
    have e1 : ∫ y, ({t : ℝ | t₀ < t}.indicator 1) (cfarRatio y) ∂μ =
        μ.real {y | t₀ < cfarRatio y} := by
      rw [show {y | t₀ < cfarRatio y} = cfarRatio ⁻¹' {t | t₀ < t} from rfl,
        ← integral_indicator_one ((measurable_cfarRatio) (hm))]
      rfl
    rw [← e1, h1]
    congr 1; funext t
    by_cases ht : t₀ < t
    · simp [ht]
    · simp [ht]
  have hP : ∀ {μ : Measure (E₀ × E₁)} {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      μ.map cfarRatio = ν.withDensity (fun t => ENNReal.ofReal (g t)) →
      μ {y | y.2 = 0} = 0 → ∫ y, φ y ∂μ = ∫ t, ψ t * g t ∂ν := fun {μ g} hgm hgp hmap hn => by
    rw [integral_congr_ae (hae hn), integral_comp_cfarRatio hgm hgp hmap hψm]
  rw [hP hg₀m hg₀p hmap₀ hn₀, hS hg₀m hg₀p hmap₀ inferInstance] at hsize
  rw [hP hg₁m hg₁p hmap₁ hn₁, hS hg₁m hg₁p hmap₁ inferInstance]
  exact integral_mul_le_threshold hg₀i hg₁i hc measurable_id hreg hψm.aestronglyMeasurable
    (fun t => hφ _) hsize

end Measure


end powerlib.Stochastic.NeymanPearson
