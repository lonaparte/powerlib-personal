import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.WienerIntegral
import theorem.Stochastic.ItoIntegral
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Topology.MetricSpace.Sequences

/-! # Gaussian laws are closed under almost-sure limits; Wiener integrals are Gaussian

Almost-sure limits of Gaussian random variables are Gaussian (with no moment hypothesis: the
characteristic functions force the parameters to converge), in one and in finitely many
dimensions; consequently almost-sure limits of finite linear combinations of a Gaussian process
are jointly Gaussian with it. The pathwise Wiener integral of a `C¹` integrand is such a limit
(Riemann sums of the path), so Wiener integrals of a Gaussian path are jointly Gaussian.

Scope.
* Real random variables and random vectors with values in a Borel normed space; Gaussian laws
  are Mathlib's `HasGaussianLaw` / `IsGaussian` (degenerate laws included) and Gaussian
  processes Mathlib's `IsGaussianProcess` (all finite-dimensional laws Gaussian).
* Convergence is almost sure. Convergence in `L²` or in probability reduces to it along a
  subsequence and is not stated separately.
* Generic mathematics; no model.

Source: the closure of Gaussian laws under limits (Kallenberg, *Foundations of Modern
Probability*, Lemma 13.1 / the Gaussian Hilbert space of Janson, *Gaussian Hilbert Spaces*,
Thm. 1.3) via Lévy's characteristic-function argument; the pathwise Wiener integral of
`theorem/Stochastic/WienerIntegral.lean` and the Riemann sums of
`theorem/Stochastic/ItoIntegral.lean`, for the ambient noise of IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §2.1 and §3.6.1, eq. (3-33).

Results.
* `exists_map_eq_gaussianReal_of_tendsto` — an a.s. limit of real Gaussians is `N(m, v)`.
* `hasGaussianLaw_of_tendsto` — the same for random vectors.
* `hasLaw_gaussianReal_of_tendsto` — with converging parameters `m_n → m`, `v_n → v` the real
  limit law is `N(m, v)`.
* `hasGaussianLaw_of_mem_span` — finitely many elements of the span of a Gaussian process are
  jointly Gaussian; `isGaussianProcess_of_tendsto_span` — a.s. limits of such elements form a
  Gaussian process; `hasGaussianLaw_of_tendsto_span` — the one-variable case.
* `tendsto_wienerIntegral_riemann` — `∫₀ᵗ g dp` is the limit of
  `p(t) g(t) − p(0) g(0) − Σ_{i<m} (t/m) p(it/m) g'(it/m)`.
* `exists_tendsto_span_wienerIntegral` — `Σ_j ∫₀ᵗ g_j dD_j` is an everywhere limit of elements
  of any submodule containing the values of the paths `D_j`.
-/

noncomputable section
namespace powerlib.Stochastic.Wiener

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The characteristic function of the law of a real random variable,
`φ_Y(t) = E e^{i t Y}`. -/
@[tmio T, powerlib_foundation] private theorem charFun_map_real {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (t : ℝ) :
    charFun (P.map Y) t = ∫ ω, cexp (t * Y ω * I) ∂P := by
  rw [charFun_apply_real, integral_map hY]
  exact (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).aestronglyMeasurable

/-- Almost-sure convergence implies pointwise convergence of the characteristic functions. -/
@[tmio T, powerlib_foundation] private theorem tendsto_charFun_map [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) (t : ℝ) :
    Tendsto (fun n => charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map Z) t)) := by
  simp_rw [charFun_map_real (hY _), charFun_map_real hZ]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · exact ((by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).measurable.comp_aemeasurable
      (hY n)).aestronglyMeasurable
  · rw [show (t : ℂ) * Y n ω * I = ((t * Y n ω : ℝ) : ℂ) * I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  · filter_upwards [hlim] with ω hω
    exact ((by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).tendsto _).comp hω

/-- **Closure of the real Gaussian laws under almost-sure limits.** If `Y_n → Z` almost surely
and every `Y_n` is Gaussian (possibly degenerate), then `Z` is Gaussian: `law(Z) = N(m, v)` for
some `m` and `v ≥ 0`. No moment hypothesis is needed: the parameters of `Y_n` are forced to
converge by the convergence of the characteristic functions. -/
@[tmio T, powerlib_foundation] theorem exists_map_eq_gaussianReal_of_tendsto
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hY : ∀ n, HasGaussianLaw (Y n) P)
    (hZ : AEMeasurable Z P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    ∃ (m : ℝ) (v : ℝ≥0), P.map Z = gaussianReal m v := by
  set φ := charFun (P.map Z) with hφ
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  set m : ℕ → ℝ := fun n => P[Y n] with hm
  set v : ℕ → ℝ := fun n => (Var[Y n; P].toNNReal : ℝ) with hv
  have hv0 : ∀ n, 0 ≤ v n := fun n => NNReal.coe_nonneg _
  -- the characteristic functions of the `Y_n`
  have hcf : ∀ (n : ℕ) (t : ℝ), charFun (P.map (Y n)) t = cexp (t * m n * I - v n * t ^ 2 / 2) := by
    intro n t
    rw [(hY n).map_eq_gaussianReal, charFun_gaussianReal]
  have hconv : ∀ t : ℝ,
      Tendsto (fun n => cexp (t * m n * I - v n * t ^ 2 / 2)) atTop (𝓝 (φ t)) := by
    intro t
    have := tendsto_charFun_map (fun n => (hY n).aemeasurable) hZ hlim t
    simpa only [hcf] using this
  have hφc : Continuous φ := continuous_charFun
  have hφ0 : φ 0 = 1 := by simp [hφ, charFun_zero]
  -- step 1: the variances converge
  have hnorm : ∀ (n : ℕ) (t : ℝ),
      ‖cexp (t * m n * I - v n * t ^ 2 / 2)‖ = Real.exp (-(v n * t ^ 2 / 2)) := by
    intro n t
    rw [Complex.norm_exp]
    congr 1
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      mul_one, div_re, pow_two, re_ofNat, im_ofNat]
    simp
    ring
  obtain ⟨t₀, ht₀, ht₀0⟩ : ∃ t₀ : ℝ, 1 / 2 < ‖φ t₀‖ ∧ t₀ ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < ‖φ t‖ := by
      have := (hφc.norm.tendsto 0)
      rw [hφ0, norm_one] at this
      exact this.eventually (lt_mem_nhds (by norm_num))
    exact ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
  have hlog : Tendsto (fun n => -(v n * t₀ ^ 2 / 2)) atTop (𝓝 (Real.log ‖φ t₀‖)) := by
    have h := ((continuous_norm.tendsto _).comp (hconv t₀)).log (by linarith : ‖φ t₀‖ ≠ 0)
    simpa only [Function.comp_def, hnorm, Real.log_exp] using h
  set V : ℝ := -2 * Real.log ‖φ t₀‖ / t₀ ^ 2 with hVdef
  have hV : Tendsto v atTop (𝓝 V) := by
    have h := hlog.mul_const (-2 / t₀ ^ 2)
    have ht2 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht₀0
    convert h using 2
    · field_simp
    · rw [hVdef]; ring
  have hV0 : 0 ≤ V := ge_of_tendsto' hV hv0
  -- step 2: the phases converge to a continuous `ψ` with `ψ 0 = 1`
  set ψ : ℝ → ℂ := fun t => φ t * cexp (V * t ^ 2 / 2) with hψdef
  have hψ : ∀ t : ℝ, Tendsto (fun n => cexp (t * m n * I)) atTop (𝓝 (ψ t)) := by
    intro t
    have hc : Tendsto (fun n => cexp (v n * t ^ 2 / 2)) atTop (𝓝 (cexp (V * t ^ 2 / 2))) :=
      ((by fun_prop : Continuous fun y : ℝ => cexp (y * t ^ 2 / 2)).tendsto V).comp hV
    refine ((hconv t).mul hc).congr fun n => ?_
    rw [← Complex.exp_add]
    ring_nf
  have hψc : Continuous ψ := hφc.mul (by fun_prop)
  have hψ0 : ψ 0 = 1 := by simp [hψdef, hφ0]
  obtain ⟨δ, hδ, hδψ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → ‖ψ t - 1‖ < 1 / 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hψc.continuousAt (1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h (x := t) (by rwa [Real.dist_eq, sub_zero])
    rwa [dist_eq_norm, hψ0] at this
  set d : ℝ := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hψI : ‖∫ t in (0 : ℝ)..d, ψ t‖ ≥ d / 2 := by
    have hsplit : (∫ t in (0 : ℝ)..d, ψ t) = d + ∫ t in (0 : ℝ)..d, (ψ t - 1) := by
      rw [intervalIntegral.integral_sub (hψc.intervalIntegrable _ _) intervalIntegrable_const]
      simp
    have hle : ‖∫ t in (0 : ℝ)..d, (ψ t - 1)‖ ≤ 1 / 2 * |d - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => (hδψ t ?_).le
      rw [uIoc_of_le hd0.le] at ht
      rw [abs_of_pos ht.1]
      linarith [ht.2]
    rw [sub_zero, abs_of_pos hd0] at hle
    rw [hsplit]
    have := norm_sub_norm_le ((d : ℂ)) (-(∫ t in (0 : ℝ)..d, (ψ t - 1)))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0] at this
    linarith
  have hint : Tendsto (fun n => ∫ t in (0 : ℝ)..d, cexp (t * m n * I)) atTop
      (𝓝 (∫ t in (0 : ℝ)..d, ψ t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun n => (by fun_prop : Continuous fun t : ℝ =>
        cexp (t * m n * I)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun t _ => hψ t)
    rw [show (t : ℂ) * m n * I = ((t * m n : ℝ) : ℂ) * I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hbdd : ∀ᶠ n in atTop, m n ∈ Metric.closedBall (0 : ℝ) (8 / d) := by
    filter_upwards [(hint.norm).eventually (lt_mem_nhds (by linarith : d / 4 < _))] with n hn
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    by_cases hm0 : m n = 0
    · rw [hm0, abs_zero]; positivity
    have hc : ((m n : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) I_ne_zero
    have he : (∫ t in (0 : ℝ)..d, cexp (t * m n * I)) =
        (cexp ((m n : ℂ) * I * (d : ℝ)) - cexp ((m n : ℂ) * I * ((0 : ℝ) : ℂ))) /
          ((m n : ℂ) * I) := by
      rw [← integral_exp_mul_complex hc]
      congr 1
      funext t
      congr 1
      ring
    have hle : ‖∫ t in (0 : ℝ)..d, cexp (t * m n * I)‖ ≤ 2 / |m n| := by
      rw [he, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [show (m n : ℂ) * I * d = ((m n * d : ℝ) : ℂ) * I by push_cast; ring,
        show (m n : ℂ) * I * ((0 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) * I by simp,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hpos : 0 < |m n| := abs_pos.2 hm0
    have : d / 4 < 2 / |m n| := hn.trans_le hle
    rw [lt_div_iff₀ hpos] at this
    rw [le_div_iff₀ hd0]
    linarith
  -- step 3: a convergent subsequence of the means identifies `ψ`
  obtain ⟨a, -, σ, hσ, hma⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hbdd.frequently
  have hψa : ∀ t : ℝ, ψ t = cexp (t * a * I) := by
    intro t
    refine tendsto_nhds_unique ((hψ t).comp hσ.tendsto_atTop) ?_
    exact ((by fun_prop : Continuous fun y : ℝ => cexp (t * y * I)).tendsto a).comp hma
  refine ⟨a, V.toNNReal, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_gaussianReal, Real.coe_toNNReal _ hV0]
  have h1 : φ t = ψ t * cexp (-(V * t ^ 2 / 2)) := by
    rw [hψdef]
    simp only
    rw [mul_assoc, ← Complex.exp_add]
    simp
  change φ t = _
  rw [h1, hψa, ← Complex.exp_add]
  ring_nf

/-- **Identified Gaussian limits.** If `Y_n → Z` almost surely, `law(Y_n) = N(m_n, v_n)`,
`m_n → m` and `v_n → v`, then `law(Z) = N(m, v)` (the characteristic functions converge). -/
@[tmio T, powerlib_foundation] theorem hasLaw_gaussianReal_of_tendsto [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {m₀ : ℝ} {v₀ : ℝ≥0}
    (hY : ∀ n, HasLaw (Y n) (gaussianReal (m n) (v n)) P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    HasLaw Z (gaussianReal m₀ v₀) P := by
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  refine ⟨hZ, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have h := tendsto_charFun_map (fun n => (hY n).aemeasurable) hZ hlim t
  simp only [fun n => (hY n).map_eq, charFun_gaussianReal] at h
  rw [charFun_gaussianReal]
  refine tendsto_nhds_unique h ?_
  have hv' : Tendsto (fun n => ((v n : ℝ) : ℂ)) atTop (𝓝 ((v₀ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp hv)
  have hm' : Tendsto (fun n => ((m n : ℝ) : ℂ)) atTop (𝓝 ((m₀ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hm
  exact (Complex.continuous_exp.tendsto _).comp
    (((hm'.const_mul (t : ℂ)).mul_const I).sub ((hv'.mul_const ((t : ℂ) ^ 2)).div_const 2))

/-- **Closure of Gaussian laws under almost-sure limits** (vector form): if `X_n → Z` almost
surely in a finite-dimensional (more generally Borel, normed) space and every `X_n` has a
Gaussian law, then `Z` has a Gaussian law. -/
@[tmio T, powerlib_foundation] theorem hasGaussianLaw_of_tendsto [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Z : Ω → E} (hX : ∀ n, HasGaussianLaw (X n) P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) : HasGaussianLaw Z P := by
  refine ⟨hZ, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hZ]
  refine exists_map_eq_gaussianReal_of_tendsto (Y := fun n => L ∘ X n) (fun n => (hX n).map L)
    (L.continuous.measurable.comp_aemeasurable hZ) ?_
  filter_upwards [hlim] with ω hω
  exact (L.continuous.tendsto _).comp hω

/-- Finitely many elements of the linear span of a Gaussian process are jointly Gaussian. -/
@[tmio T, powerlib_foundation] theorem hasGaussianLaw_of_mem_span {S ι : Type*} [Fintype ι]
    {G : S → Ω → ℝ} (hG : IsGaussianProcess G P) {g : ι → Ω → ℝ}
    (hg : ∀ i, g i ∈ Submodule.span ℝ (Set.range G)) :
    HasGaussianLaw (fun ω i => g i ω) P := by
  classical
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hg i)
  set J : Finset S := Finset.univ.biUnion fun i => (c i).support with hJ
  have hsub : ∀ i, (c i).support ⊆ J := fun i =>
    Finset.subset_biUnion_of_mem (fun i => (c i).support) (Finset.mem_univ i)
  set L : (J → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of fun i (s : J) => c i s))
  have hL : (fun ω i => g i ω) = fun ω => L (J.restrict (G · ω)) := by
    funext ω i
    rw [← hc i]
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Finset.restrict, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_coe_sort J (fun s => c i s * G s ω)]
    exact Finset.sum_subset (hsub i) fun s _ hs => by
      rw [Finsupp.notMem_support_iff.1 hs, zero_mul]
  rw [hL]
  exact (hG.hasGaussianLaw J).map_fun L

/-- **Gaussian processes from limits of linear combinations.** Let `G` be a Gaussian process and
let every `Y_t` be an almost-sure limit of elements of the linear span of `{G_s}`. Then `Y` is a
Gaussian process (all its finite-dimensional laws are Gaussian). Applied to `Y = G ⊕ Y'` it
gives that the extended family is jointly Gaussian with `G`. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_of_tendsto_span {S T : Type*}
    {G : S → Ω → ℝ} (hG : IsGaussianProcess G P) {Y : T → Ω → ℝ}
    (hY : ∀ t, AEMeasurable (Y t) P)
    (happrox : ∀ t, ∃ f : ℕ → Ω → ℝ, (∀ n, f n ∈ Submodule.span ℝ (Set.range G)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (Y t ω))) :
    IsGaussianProcess Y P := by
  have := hG.isProbabilityMeasure
  choose f hf hlim using happrox
  refine ⟨fun I => ?_⟩
  refine hasGaussianLaw_of_tendsto (X := fun n ω (t : I) => f t n ω)
    (fun n => hasGaussianLaw_of_mem_span hG fun t => hf t n)
    (AEMeasurable.of_eval fun t => hY t) ?_
  have hall : ∀ᵐ ω ∂P, ∀ t : I, Tendsto (fun n => f t n ω) atTop (𝓝 (Y t ω)) :=
    ae_all_iff.2 fun t => hlim t
  filter_upwards [hall] with ω hω
  exact tendsto_pi_nhds.2 fun t => hω t

/-- A single almost-sure limit of elements of the linear span of a Gaussian process is
Gaussian. -/
@[tmio T, powerlib_foundation] theorem hasGaussianLaw_of_tendsto_span {S : Type*}
    {G : S → Ω → ℝ} (hG : IsGaussianProcess G P) {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {f : ℕ → Ω → ℝ} (hf : ∀ n, f n ∈ Submodule.span ℝ (Set.range G))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (Y ω))) : HasGaussianLaw Y P :=
  (isGaussianProcess_of_tendsto_span hG (Y := fun _ : Unit => Y) (fun _ => hY)
    fun _ => ⟨f, hf, hlim⟩).hasGaussianLaw_eval ()

/-! ## Wiener integrals of deterministic integrands as limits of Riemann sums -/

/-- **Riemann approximation of the pathwise Wiener integral**: for a `C¹` scalar integrand `g`
and a continuous path `p`, `∫₀ᵗ g dp` is the limit of
`p(t) g(t) − p(0) g(0) − Σ_{i<m} (t/m) p(i t/m) g'(i t/m)`, a finite linear combination of
values of the path. -/
@[tmio T, powerlib_foundation] theorem tendsto_wienerIntegral_riemann {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {p : ℝ → ℝ} (hp : Continuous p) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => p t * g t - p 0 * g 0 -
      ∑ i ∈ Finset.range m, t / m * (p (i * (t / m)) * deriv g (i * (t / m)))) atTop
      (𝓝 (wienerIntegral g p t)) := by
  have hc : Continuous fun u => p u * deriv g u := hp.mul (hg.continuous_deriv le_rfl)
  have h := (Ito.tendsto_riemann_sum hc ht).const_sub (p t * g t - p 0 * g 0)
  simpa only [wienerIntegral, smul_eq_mul] using h

/-- **Wiener integrals are limits in the span of the path values.** For `C¹` kernels `g_j`,
processes `D_j` with continuous paths whose values `D_j(u)` all lie in a submodule `S` of
`Ω → ℝ`, and `t ≥ 0`, there are `f_n ∈ S` (Riemann sums, `tendsto_wienerIntegral_riemann`) with
`f_n(ω) → Σ_j ∫₀ᵗ g_j dD_j(ω)` for every `ω`. -/
@[tmio T, powerlib_foundation] theorem exists_tendsto_span_wienerIntegral {ι : Type*}
    [Fintype ι] {S : Submodule ℝ (Ω → ℝ)} {g : ι → ℝ → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j))
    {D : ι → ℝ → Ω → ℝ} (hc : ∀ j ω, Continuous fun u => D j u ω) (hS : ∀ j u, D j u ∈ S)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ f : ℕ → Ω → ℝ, (∀ n, f n ∈ S) ∧ ∀ ω, Tendsto (fun n => f n ω) atTop
      (𝓝 (∑ j, wienerIntegral (g j) (fun u => D j u ω) t)) := by
  refine ⟨fun n => ∑ j, (g j t • D j t - g j 0 • D j 0 - ∑ r ∈ Finset.range n,
    (t / n * deriv (g j) (r * (t / n))) • D j (r * (t / n))), fun n => ?_, fun ω => ?_⟩
  · exact Submodule.sum_mem _ fun j _ => Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (hS _ _)) (Submodule.smul_mem _ _ (hS _ _)))
      (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hS _ _))
  · simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (tendsto_wienerIntegral_riemann (hg j) (hc j ω) ht).congr fun n => ?_
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun r _ => by ring

end powerlib.Stochastic.Wiener
