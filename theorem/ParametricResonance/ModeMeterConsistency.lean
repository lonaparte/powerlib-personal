import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.ModeMeter
import theorem.Stochastic.StroboscopicIndependence

/-! # The Floquet mode meter on a periodic linear SDE: consistency and the mode variance

The stroboscopic mode meter of `theorem/ParametricResonance/ModeMeter.lean` composed with the
statistics of the stroboscopic chain: for ambient data of a periodic linear SDE, the
Yule–Walker estimate of the lag-one coefficient of the mode coordinate `z_k = ℓ ⬝ x(kT)` is a
consistent estimator of the Floquet multiplier `μ` (one theorem, from the SDE to the estimate),
and the mode variance `E z_k²` converges to `ℓᵀ Q ℓ / (1 − μ²)`.

Scope.
* The periodic linear SDE of `theorem/Stochastic/StroboscopicChain.lean` (pathwise integral
  form, `A` continuous and `T`-periodic, constant `B`, continuous noise paths with Brownian second
  moments `E[W_j(u) W_l(v)] = (Q_w)_{jl} min(u, v)`), a real left eigenvector `ℓᵀ M = μ ℓᵀ` of
  the monodromy matrix `M = Φ(T, 0)`.
* `tendsto_stroboscopic_mode_variance` uses second moments only and assumes `ρ(M) < 1`.
* `tendstoInMeasure_ywEst_stroboscopic` assumes that the initial state and the noise are jointly
  Gaussian (`Stochastic.Strobo.noiseFamily` a Gaussian process: e.g. a Gaussian or deterministic
  initial state independent of Gaussian noise channels), the noise centred, the initial state
  uncorrelated with it, `|μ| < 1` and `ℓᵀ Q ℓ > 0`. It needs no stability of the other
  multipliers. A non-Gaussian initial state is not covered (the independence of `x₀` from the
  innovations is derived from joint Gaussianity and zero correlation).
* Generic mathematics; no model.

Source: the ambient mode-meter setting of IEEE PES TR-110 "Forced Oscillations in Power
Systems" (2023) §2.1, eqs. (2-12), (2-14), and of the ENTSO-E/WindEurope TG on Forced
Oscillations Report (2026); Brockwell and Davis, *Time Series: Theory and Methods*, §8.1
(Yule–Walker estimation of an AR(1)).

Results.
* `tendsto_stroboscopic_mode_variance` — `E[(ℓ ⬝ x(kT))²] → ℓᵀ Q ℓ / (1 − μ²)` for `ρ(M) < 1`.
* `tendstoInMeasure_ywEst_stroboscopic` — **the Yule–Walker mode meter is consistent on the
  SDE**: `μ̂_N → μ` in probability, the mode innovations being i.i.d. `N(0, ℓᵀ Q ℓ)` and
  independent of the initial mode value.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModeMeter

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
open powerlib.Periodic (monodromy)
open powerlib.Stochastic.Strobo (stroboNoise stroboCov crossMoment noiseFamily initInnov)
open powerlib.Estimation.YuleWalker (arSeq ywEst)

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {A : ℝ → Matrix X X ℝ} {T : ℝ} {W : ι → ℝ → Ω → ℝ} {Qw : Matrix ι ι ℝ}
  {x : ℝ → Ω → X → ℝ}

/-- **The stroboscopic mode variance converges to `ℓᵀQℓ/(1 − μ²)`.** Let `x` solve the
`T`-periodic linear SDE `dx = A(t) x dt + B dW` pathwise, with Brownian-type noise and a
square-integrable initial state uncorrelated with the noise (hypotheses of
`Stochastic.Strobo.stroboscopic_moment_succ`), let `ρ(M) < 1` for the monodromy matrix
`M = Φ(T, 0)` and `ℓᵀ M = μ ℓᵀ`. Then `E[(ℓ ⬝ x(kT))²] → ℓᵀ Q ℓ / (1 − μ²)` with the one-period
noise covariance `Q` (`stroboCov`), from every admissible initial state. -/
@[tmio T, powerlib_foundation] theorem tendsto_stroboscopic_mode_variance (hA : Continuous A)
    (hP : Function.Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hM : spectralRadius ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) {ℓ : X → ℝ} {μ : ℝ}
    (hℓ : ℓ ᵥ* monodromy A T 0 = μ • ℓ) :
    Tendsto (fun k : ℕ => ∫ ω, (ℓ ⬝ᵥ x (k * T) ω) ^ 2 ∂P) atTop
      (𝓝 (ℓ ⬝ᵥ (stroboCov A B Qw T *ᵥ ℓ) / (1 - μ ^ 2))) := by
  have hmem := Stochastic.Strobo.memLp_stroboscopic (Qw := Qw) hA hP hT B hc hm hL2 hQ hxc hsol
    hx0 hx0W
  have e : ∀ k : ℕ, ∫ ω, (ℓ ⬝ᵥ x (k * T) ω) ^ 2 ∂P =
      ℓ ⬝ᵥ (crossMoment P (fun ω => x (k * T) ω) (fun ω => x (k * T) ω) *ᵥ ℓ) := fun k => by
    simp_rw [sq]
    exact integral_dot_mul_dot (hmem k) (hmem k) ℓ ℓ
  simp_rw [e]
  rw [← mode_statCov hM hℓ]
  have hcont : Continuous fun S : Matrix X X ℝ => ℓ ⬝ᵥ (S *ᵥ ℓ) := by fun_prop
  exact (hcont.tendsto _).comp
    (Stochastic.Strobo.tendsto_stroboscopic_moment hA hP hT B hM hc hm hL2 hQ hxc hsol hx0 hx0W)

/-- **Consistency of the stroboscopic Yule–Walker mode meter on the SDE.** Let `x` solve the
`T`-periodic linear SDE `dx = A(t) x dt + B dW` pathwise along continuous noise paths, with the
initial state and the noise jointly Gaussian (`noiseFamily (x 0) W` a Gaussian process), the
noise centred with Brownian second moments `E[W_j(u) W_l(v)] = (Q_w)_{jl} min(u, v)`, and the
initial state measurable and uncorrelated with the noise. Let `ℓᵀ M = μ ℓᵀ` for the monodromy
matrix `M = Φ(T, 0)` with `|μ| < 1` and `ℓᵀ Q ℓ > 0` (`Q = stroboCov`). Then the Yule–Walker
estimate from the first `N` stroboscopic mode samples `z_k = ℓ ⬝ x(kT)`,
`μ̂_N = Σ_{k<N} z_k z_{k+1} / Σ_{k<N} z_k²`, converges in probability to the Floquet multiplier
`μ`. The other multipliers of `M` are arbitrary (no stability of `M` is assumed). -/
@[tmio T, powerlib_foundation] theorem tendstoInMeasure_ywEst_stroboscopic (hA : Continuous A)
    (hP : Function.Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hmean : ∀ j u, 0 ≤ u → ∫ ω, W j u ω ∂P = 0)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0m : ∀ i, Measurable fun ω => x 0 ω i)
    (hG : IsGaussianProcess (noiseFamily (x 0) W) P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) {ℓ : X → ℝ} {μ : ℝ}
    (hℓ : ℓ ᵥ* monodromy A T 0 = μ • ℓ) (hμ : |μ| < 1)
    (hq : 0 < ℓ ⬝ᵥ (stroboCov A B Qw T *ᵥ ℓ)) :
    TendstoInMeasure P (fun N ω => ywEst (fun k => ℓ ⬝ᵥ x (k * T) ω) N) atTop
      (fun _ => μ) := by
  set q := ℓ ⬝ᵥ (stroboCov A B Qw T *ᵥ ℓ) with hqdef
  set ξ : ℕ → Ω → X → ℝ := fun k ω => stroboNoise A B T (fun j u => W j u ω) k with hξ
  have hL2 : ∀ j u, MemLp (W j u) 2 P := fun j u =>
    (hG.hasGaussianLaw_eval (Sum.inr (j, u))).memLp_two
  have hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P := fun i =>
    (hG.hasGaussianLaw_eval (Sum.inl i)).memLp_two
  -- the mode coordinate is the AR(1) sequence driven by `ε = modeInnov ℓ x₀ ξ`
  have hstep : ∀ (k : ℕ) ω, x ((k + 1 : ℕ) * T) ω = monodromy A T 0 *ᵥ x (k * T) ω + ξ k ω := by
    intro k ω
    rw [Nat.cast_succ]
    exact Stochastic.Strobo.stroboscopic_step hA hP hT B (fun j => hc j ω) (hxc ω) (hsol ω) k
  have hz : ∀ (k : ℕ) ω, ℓ ⬝ᵥ x (k * T) ω = arSeq μ (modeInnov ℓ (x 0) ξ) k ω := by
    intro k ω
    have h := modeCoord_eq_arSeq hℓ (x := fun (k : ℕ) ω => x (k * T) ω) hstep k ω
    have h0 : (fun ω => x (((0 : ℕ) : ℝ) * T) ω) = x 0 := by funext ω; simp
    rw [h0] at h
    exact h
  simp_rw [hz]
  set ε := modeInnov ℓ (x 0) ξ with hε
  -- the dot product as a continuous linear form
  set L : (X → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ ℓ) with hL
  have hLapp : ∀ v, L v = ℓ ⬝ᵥ v := fun v => rfl
  have hε_eq : ∀ k, ε k = fun ω => L (initInnov (x 0) ξ k ω) := by
    rintro (_ | k) <;> rfl
  have hmeasη : ∀ k, Measurable (initInnov (x 0) ξ k) := by
    rintro (_ | k)
    · exact Measurable.of_eval hx0m
    · exact Measurable.of_eval fun i =>
        Stochastic.Strobo.measurable_stroboNoise hA B T hc hm k i
  have hmeas : ∀ k, Measurable (ε k) := fun k => by
    rw [hε_eq]; exact L.continuous.measurable.comp (hmeasη k)
  have hind : iIndepFun ε P := by
    have h := (Stochastic.Strobo.iIndepFun_initInnov hA B hT.le hc hm hQ hmean hG hx0W).comp
      (fun _ v => L v) fun _ => L.continuous.measurable
    convert h using 1
    funext k
    exact hε_eq k
  have hmemη : ∀ k i, MemLp (fun ω => initInnov (x 0) ξ k ω i) 2 P := by
    rintro (_ | k) i
    · exact hx0 i
    · exact Stochastic.Strobo.memLp_stroboNoise hA B hT.le hc hm hL2 hQ k i
  have hmemε : ∀ k, MemLp (ε k) 2 P := fun k => by
    rw [hε_eq]
    simp only [hLapp, dotProduct]
    exact memLp_finsetSum _ fun i _ => (hmemη k i).const_mul (ℓ i)
  have hmeanε : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0 := by
    rintro (_ | k) hk
    · exact absurd hk (lt_irrefl 0)
    show ∫ ω, ℓ ⬝ᵥ ξ k ω ∂P = 0
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => ((Stochastic.Strobo.memLp_stroboNoise hA B hT.le hc hm hL2
      hQ k i).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, Stochastic.Strobo.integral_stroboNoise hA B hT.le hc hm hL2 hQ hmean,
      mul_zero]
  have hvarε : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q := by
    rintro (_ | k) hk
    · exact absurd hk (lt_irrefl 0)
    show ∫ ω, (ℓ ⬝ᵥ ξ k ω) ^ 2 ∂P = q
    simp_rw [sq]
    rw [integral_dot_mul_dot (x := ξ k) (y := ξ k) (hmemη (k + 1)) (hmemη (k + 1)) ℓ ℓ]
    congr 2
    funext i l
    exact Stochastic.Strobo.integral_stroboNoise_mul_self hA B hT.le hc hm hL2 hQ k i l
  -- the innovations of the mode are Gaussian `N(0, q)`
  have hlaw : ∀ k, 0 < k → P.map (ε k) = gaussianReal 0 q.toNNReal := by
    rintro (_ | k) hk
    · exact absurd hk (lt_irrefl 0)
    have hgl : HasGaussianLaw (ε (k + 1)) P := by
      rw [hε_eq]
      exact (Stochastic.Strobo.hasGaussianLaw_stroboNoise hA B hT.le hc hm hG k).map_fun L
    rw [hgl.map_eq_gaussianReal, hmeanε _ hk,
      variance_of_integral_eq_zero (hmeas _).aemeasurable (hmeanε _ hk), hvarε _ hk]
  set κ := Var[fun y : ℝ => y ^ 2; gaussianReal 0 q.toNNReal] with hκ
  have hκε : ∀ k, 0 < k → variance (fun ω => ε k ω ^ 2) P ≤ κ := fun k hk => by
    rw [hκ, ← hlaw k hk, variance_map (by fun_prop) (hmeas k).aemeasurable]
    rfl
  have hL4 : ∀ k, 0 < k → MemLp (fun ω => ε k ω ^ 2) 2 P := fun k hk => by
    have h4 : MemLp (ε k) 4 P := by
      have hgl : HasGaussianLaw (ε k) P := by
        refine ⟨(hmeas k).aemeasurable, ?_⟩
        rw [hlaw k hk]
        infer_instance
      exact hgl.memLp (by norm_num)
    have h := h4.norm_rpow_div 2
    have e : (4 : ENNReal) / 2 = 2 := by
      rw [ENNReal.div_eq_inv_mul]
      rw [show (4 : ENNReal) = 2 * 2 by norm_num, ← mul_assoc, ENNReal.inv_mul_cancel
        (by norm_num) (by norm_num), one_mul]
    rw [e] at h
    refine h.congr_norm ((hmeas k).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp
  exact Estimation.YuleWalker.tendstoInMeasure_ywEst hmeas hind hmemε hmeanε hvarε hL4 hκε hμ hq

end powerlib.ParametricResonance.ModeMeter
