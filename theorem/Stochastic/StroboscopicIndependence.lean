import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.StroboscopicChain
import theorem.Stochastic.WienerGaussian

/-! # The stroboscopic innovations of a periodic linear SDE are independent Gaussian vectors

The innovations `ξ_k = Σ_j ∫₀ᵀ Φ(T, s) b_j dW_j(kT + s)` of the stroboscopic chain
`x_{k+1} = M x_k + ξ_k` (`theorem/Stochastic/StroboscopicChain.lean`) are jointly Gaussian with
the initial state, and, for centred noise with Brownian second moments and an initial state
uncorrelated with the noise, the initial state and the innovations `x₀, ξ_0, ξ_1, …` are
mutually independent; every `ξ_k` is a Gaussian vector with mean `0` and covariance `Q`
(`stroboCov`). So the sampled chain is an exact Gaussian vector autoregression with i.i.d.
innovations.

Scope.
* The setting of `theorem/Stochastic/StroboscopicChain.lean`: `A` continuous, noise channels
  `W : ι → ℝ → Ω → ℝ` with continuous paths and measurable marginals.
* Gaussianity is a hypothesis on the noise, not derived from a construction of Brownian motion:
  the initial state and the noise values form a Gaussian process (`noiseFamily x₀ W`). It holds
  for independent pre-Brownian (or Gaussian) channels and a Gaussian or deterministic initial
  state independent of them (`theorem/Stochastic/GaussianNoiseFamily.lean`,
  `iIndepFun_initInnov_preBrownian`).
* Route: each innovation component is an everywhere limit of Riemann sums, finite linear
  combinations of noise values (`exists_tendsto_span_stroboNoise`); almost-sure limits of the
  linear span of a Gaussian process are jointly Gaussian
  (`theorem/Stochastic/WienerGaussian.lean`); jointly Gaussian, pairwise uncorrelated blocks are
  independent (Mathlib `IsGaussianProcess.iIndepFun_of_covariance_eq_zero`), and the
  correlations vanish by `integral_mul_stroboNoise`, `integral_stroboNoise_mul_of_ne`. No π–λ
  argument on increment σ-algebras is needed.
* Generic mathematics; no model.

Source: exact discretization of linear SDEs (Åström, *Introduction to Stochastic Control
Theory*, ch. 3, the sampled innovations are white Gaussian); the ambient excitation of IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §2.1, eqs. (2-12), (2-14).

Corrections.
* Closes the gap stated in the header of `theorem/Stochastic/StroboscopicChain.lean` ("not shown
  to be independent or Gaussian"): under joint Gaussianity they are independent `N(0, Q)`.

Results.
* `initInnov` (`x₀, ξ_0, ξ_1, …`), `noiseFamily` (`x₀` and the noise values as one family).
* `exists_tendsto_span_stroboNoise` — Riemann-sum approximation of each innovation component.
* `isGaussianProcess_initInnov` — `x₀` and all innovations are jointly Gaussian.
* `hasGaussianLaw_stroboNoise` — each `ξ_k` is a Gaussian vector.
* `iIndepFun_initInnov` — `x₀, ξ_0, ξ_1, …` are mutually independent;
  `iIndepFun_stroboNoise` — the innovations are mutually independent.
-/

noncomputable section
namespace powerlib.Stochastic.Strobo

open MeasureTheory ProbabilityTheory Set Matrix Filter Finset
open scoped Topology
open powerlib.Periodic (transition monodromy)
open powerlib.Stochastic.Wiener (wienerIntegral)

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
variable {A : ℝ → Matrix X X ℝ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The initial state followed by the innovations: `η_0 = x₀`, `η_{k+1} = ξ_k`. -/
def initInnov (x₀ : Ω → X → ℝ) (ξ : ℕ → Ω → X → ℝ) : ℕ → Ω → X → ℝ
  | 0 => x₀
  | k + 1 => ξ k

/-- The joint noise family of the initial state and the noise paths,
`G = (x₀_i)_{i ∈ X} ⊕ (W_j(u))_{(j, u) ∈ ι × ℝ}`. -/
def noiseFamily (x₀ : Ω → X → ℝ) (W : ι → ℝ → Ω → ℝ) : X ⊕ (ι × ℝ) → Ω → ℝ :=
  Sum.elim (fun i ω => x₀ ω i) fun p ω => W p.1 p.2 ω

omit [Fintype X] [DecidableEq X] [Fintype ι] in
@[tmio T, powerlib_foundation] private theorem mem_span_noise (x₀ : Ω → X → ℝ)
    (W : ι → ℝ → Ω → ℝ) (j : ι) (a u : ℝ) :
    (fun ω => W j (a + u) ω - W j a ω) ∈
      Submodule.span ℝ (Set.range (noiseFamily x₀ W)) := by
  have h1 : (fun ω => W j (a + u) ω) ∈ Submodule.span ℝ (Set.range (noiseFamily x₀ W)) :=
    Submodule.subset_span ⟨Sum.inr (j, a + u), rfl⟩
  have h2 : (fun ω => W j a ω) ∈ Submodule.span ℝ (Set.range (noiseFamily x₀ W)) :=
    Submodule.subset_span ⟨Sum.inr (j, a), rfl⟩
  exact Submodule.sub_mem _ h1 h2

/-- **Every innovation component is a pointwise limit of finite linear combinations of noise
values** (Riemann sums of the Wiener integrals over the period). -/
@[tmio T, powerlib_foundation] theorem exists_tendsto_span_stroboNoise (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) {W : ι → ℝ → Ω → ℝ}
    (hc : ∀ j ω, Continuous fun u => W j u ω) (x₀ : Ω → X → ℝ) (k : ℕ) (i : X) :
    ∃ f : ℕ → Ω → ℝ, (∀ n, f n ∈ Submodule.span ℝ (Set.range (noiseFamily x₀ W))) ∧
      ∀ ω, Tendsto (fun n => f n ω) atTop
        (𝓝 (stroboNoise A B T (fun j u => W j u ω) k i)) := by
  set g : ι → ℝ → ℝ := fun j s => (transition A T s * B) i j with hg
  set D : ι → ℝ → Ω → ℝ := fun j u ω => W j (k * T + u) ω - W j (k * T) ω with hD
  refine ⟨fun n => ∑ j, (g j T • D j T - g j 0 • D j 0 - ∑ r ∈ range n,
    (T / n * deriv (g j) (r * (T / n))) • D j (r * (T / n))), fun n => ?_, fun ω => ?_⟩
  · refine Submodule.sum_mem _ fun j _ => Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (mem_span_noise x₀ W j _ _))
      (Submodule.smul_mem _ _ (mem_span_noise x₀ W j _ _))) (Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (mem_span_noise x₀ W j _ _))
  · rw [stroboNoise_apply hA B T (fun j => hc j ω) k i]
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine tendsto_finsetSum _ fun j _ => ?_
    have hcont : Continuous fun u => W j (k * T + u) ω - W j (k * T) ω :=
      ((hc j ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have h := Wiener.tendsto_wienerIntegral_riemann
      (contDiff_transition_right_mul_apply hA T B i j) hcont hT
    refine h.congr fun n => ?_
    simp only [hD, hg]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun r _ => by ring

/-- **The initial state and the innovations are jointly Gaussian.** If the initial state and the
noise values form a Gaussian process (`noiseFamily`; e.g. a Gaussian `x₀` independent of
Brownian channels), then the family `(x₀, ξ_0, ξ_1, …)` of all their components is a Gaussian
process. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_initInnov (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) {W : ι → ℝ → Ω → ℝ}
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    {x₀ : Ω → X → ℝ} (hG : IsGaussianProcess (noiseFamily x₀ W) P) :
    IsGaussianProcess (fun (p : (_ : ℕ) × X) ω =>
      initInnov x₀ (fun k ω => stroboNoise A B T (fun j u => W j u ω) k) p.1 ω p.2) P := by
  refine Wiener.isGaussianProcess_of_tendsto_span hG (fun p => ?_) (fun p => ?_)
  · rcases p with ⟨_ | k, i⟩
    · exact hG.aemeasurable (Sum.inl i)
    · exact (measurable_stroboNoise hA B T hc hm k i).aemeasurable
  · rcases p with ⟨_ | k, i⟩
    · exact ⟨fun _ => noiseFamily x₀ W (Sum.inl i), fun _ => Submodule.subset_span ⟨_, rfl⟩,
        Eventually.of_forall fun ω => tendsto_const_nhds⟩
    · obtain ⟨f, hf, hlim⟩ := exists_tendsto_span_stroboNoise hA B hT hc x₀ k i
      exact ⟨f, hf, Eventually.of_forall hlim⟩

/-- **Each innovation is a Gaussian vector** (its mean is `0` and its covariance is
`stroboCov`, by `integral_stroboNoise` and `integral_stroboNoise_mul_self`). -/
@[tmio T, powerlib_foundation] theorem hasGaussianLaw_stroboNoise (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) {W : ι → ℝ → Ω → ℝ}
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    {x₀ : Ω → X → ℝ} (hG : IsGaussianProcess (noiseFamily x₀ W) P) (k : ℕ) :
    HasGaussianLaw (fun ω => stroboNoise A B T (fun j u => W j u ω) k) P := by
  have := hG.isProbabilityMeasure
  choose f hf hlim using exists_tendsto_span_stroboNoise hA B hT hc x₀ k
  refine Wiener.hasGaussianLaw_of_tendsto (X := fun n ω i => f i n ω)
    (fun n => Wiener.hasGaussianLaw_of_mem_span hG fun i => hf i n)
    (Measurable.of_eval fun i => measurable_stroboNoise hA B T hc hm k i).aemeasurable
    (Eventually.of_forall fun ω => tendsto_pi_nhds.2 fun i => hlim i ω)

/-- **Independence of the stroboscopic innovations.** Let the initial state and the noise
values be jointly Gaussian (`noiseFamily x₀ W` a Gaussian process), the noise centred with
Brownian second moments `E[W_j(u) W_l(v)] = (Q_w)_{jl} min(u, v)` and continuous paths, and the
initial state uncorrelated with the noise. Then `x₀, ξ_0, ξ_1, …` are mutually independent
random vectors: the innovations are independent Gaussian vectors `N(0, Q)` (`stroboCov`),
independent of the initial state. -/
@[tmio T, powerlib_foundation] theorem iIndepFun_initInnov (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) {W : ι → ℝ → Ω → ℝ} {Qw : Matrix ι ι ℝ}
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hmean : ∀ j u, 0 ≤ u → ∫ ω, W j u ω ∂P = 0)
    {x₀ : Ω → X → ℝ} (hG : IsGaussianProcess (noiseFamily x₀ W) P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x₀ ω i * W j u ω ∂P = 0) :
    iIndepFun (initInnov x₀ fun k ω => stroboNoise A B T (fun j u => W j u ω) k) P := by
  have := hG.isProbabilityMeasure
  set ξ : ℕ → Ω → X → ℝ := fun k ω => stroboNoise A B T (fun j u => W j u ω) k with hξ
  have hL2 : ∀ j u, MemLp (W j u) 2 P := fun j u =>
    (hG.hasGaussianLaw_eval (Sum.inr (j, u))).memLp_two
  have hx0 : ∀ i, MemLp (fun ω => x₀ ω i) 2 P := fun i =>
    (hG.hasGaussianLaw_eval (Sum.inl i)).memLp_two
  have hmem : ∀ t s, MemLp (fun ω => initInnov x₀ ξ t ω s) 2 P := by
    rintro (_ | k) s
    · exact hx0 s
    · exact memLp_stroboNoise hA B hT hc hm hL2 hQ k s
  have hcent : ∀ k s, ∫ ω, initInnov x₀ ξ (k + 1) ω s ∂P = 0 := fun k s =>
    integral_stroboNoise hA B hT hc hm hL2 hQ hmean k s
  have horth : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ s₁ s₂,
      ∫ ω, initInnov x₀ ξ t₁ ω s₁ * initInnov x₀ ξ t₂ ω s₂ ∂P = 0 := by
    rintro (_ | k) (_ | m) h s₁ s₂
    · exact absurd rfl h
    · exact integral_mul_stroboNoise hA B hT hc hm hL2 hQ (hx0 s₁) (hx0W s₁) m s₂
    · rw [← integral_mul_stroboNoise hA B hT hc hm hL2 hQ (hx0 s₂) (hx0W s₂) k s₁]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    · exact integral_stroboNoise_mul_of_ne hA B hT hc hm hL2 hQ
        (fun hkm => h (by rw [hkm])) s₁ s₂
  have hmeanprod : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ s₁ s₂,
      (∫ ω, initInnov x₀ ξ t₁ ω s₁ ∂P) * ∫ ω, initInnov x₀ ξ t₂ ω s₂ ∂P = 0 := by
    rintro (_ | k) (_ | m) h s₁ s₂
    · exact absurd rfl h
    · rw [hcent, mul_zero]
    · rw [hcent, zero_mul]
    · rw [hcent, zero_mul]
  have h := (isGaussianProcess_initInnov hA B hT hc hm hG).iIndepFun_of_covariance_eq_zero
    (X := fun t s ω => initInnov x₀ ξ t ω s)
    (fun t s => (hmem t s).aestronglyMeasurable.aemeasurable) fun t₁ t₂ h s₁ s₂ => by
      rw [covariance_eq_sub (hmem t₁ s₁) (hmem t₂ s₂)]
      simp only [Pi.mul_apply]
      rw [horth t₁ t₂ h s₁ s₂, hmeanprod t₁ t₂ h s₁ s₂, sub_zero]
  exact h

/-- **The innovations are i.i.d.-type independent Gaussian vectors**: `ξ_0, ξ_1, …` are mutually
independent (hypotheses of `iIndepFun_initInnov`). -/
@[tmio T, powerlib_foundation] theorem iIndepFun_stroboNoise (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) {W : ι → ℝ → Ω → ℝ} {Qw : Matrix ι ι ℝ}
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hmean : ∀ j u, 0 ≤ u → ∫ ω, W j u ω ∂P = 0)
    {x₀ : Ω → X → ℝ} (hG : IsGaussianProcess (noiseFamily x₀ W) P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x₀ ω i * W j u ω ∂P = 0) :
    iIndepFun (fun k ω => stroboNoise A B T (fun j u => W j u ω) k) P :=
  (iIndepFun_initInnov hA B hT hc hm hQ hmean hG hx0W).precomp Nat.succ_injective

end Strobo
end powerlib.Stochastic
