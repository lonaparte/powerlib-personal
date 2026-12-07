import theorem.Stochastic.PeriodicCovariance
import theorem.Stochastic.LinearSDE
import theorem.Stochastic.Cyclostationary

/-! # Periodically varying linear SDEs: the response is cyclostationary

The additive-noise system `dx = A(t) x dt + B dw` with a time-varying state matrix, solved path by
path with a fundamental matrix `Φ` of `ẋ = A(t) x` and the pathwise Wiener integral:
`x_i(t) = (Φ(t, 0) x₀)_i + Σ_k ∫₀ᵗ (Φ(t, s) B)_{ik} dw_k(s)` (`ltvSol`). For noise with
`E[w_k(u) w_l(v)] = Q_{kl} min(u, v)` (Brownian motion with intensity `Q`, or any process with
these moments) its mean is `Φ(t, 0) x₀` and, for `0 ≤ s ≤ t`,
`Cov(x_i(t), x_j(s)) = (Φ(t, s) P(s))_{ij}` with the variation-of-constants covariance
`P = ltvCov Φ (B Q Bᵀ) 0 0`. Under an exponential bound on `Φ` the lag-`τ` autocovariance
approaches `R_{ij}(t + τ, t) = (Φ(t + τ, t) P̄(t))_{ij}` (`autoCov`, `P̄` the pullback covariance
of `theorem/Stochastic/PeriodicCovariance.lean`) at the rate `e^{−β(τ + 2s)}`. For a `T`-periodic
`A` with Schur-stable monodromy, `R` is continuous and `T`-periodic — the response is
cyclostationary — and the cyclic means of the actual autocovariance converge to the Fourier
coefficients of `R` at `α = 2πk/T` and to `0` off this grid. For a constant Hurwitz `A` (the LTI
solution `LinearSDE.sdeSol`) every cyclic mean at `α ≠ 0` tends to `0`: a cyclic component at a
nonzero frequency is a certificate of time variation.

Scope.
* State `Fin n → ℝ`, noise index `ι` finite, deterministic initial state `x₀`; the solution
  starts at time `0` (the periodic regime is reached in the limit `s → ∞`, not assumed).
* Noise: continuous paths, measurable square-integrable marginals, centred, with covariance
  `Q · min(u, v)` for `u, v ≥ 0` (the hypotheses of `LinearSDE`); Brownian noise is the case
  `Stochastic.Wiener.integral_mul_brownian`.
* Fundamental matrix: abstract (`∂ₜΦ = A Φ`, `Φ(s, s) = 1`, continuous `A`), or
  `Periodic.transition A` for continuous `T`-periodic `A`; Frobenius norm.
* Statistics of the state entries; an output `y = C x` has covariances `C (·) Cᵀ`
  (`LinearSDE.covariance_measurement`), to which the same cyclic theory applies entrywise.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1, eq. (2-1) (noise-driven
state-space model) and §3.6 (ambient-data methods); ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026) (ambient records of wind-farm oscillations); W. A. Gardner,
*Cyclostationarity in Communications and Signal Processing*, IEEE Press (1994) (a linear
periodically time-varying system driven by white noise has a cyclostationary output); S.
Bittanti, P. Colaneri, *Periodic Systems: Filtering and Control*, Springer (2009).

Results.
* `hasDerivAt_fund_snd` — `∂ₛΦ(t, s) = −Φ(t, s) A(s)`.
* `ltvSol`, `integral_ltvSol`, `covariance_ltvSol`, `covariance_ltvSol_of_le` — mean and
  covariance of the pathwise solution.
* `autoCov`, `continuous_fund_diag`, `continuous_autoCov`, `autoCov_periodic`.
* `abs_covariance_ltvSol_sub_le` — `|Cov(x_i(s + τ), x_j(s)) − R_{ij}(s + τ, s)|
  ≤ K³ ‖P̄(0)‖ e^{−β(τ + 2s)}`.
* `tendsto_cyclicMean_ltvSol`, `cyclostationary_ltvSol` — cyclic means of the actual lag-`τ`
  autocovariance: Fourier coefficients of `R` on the harmonic grid, `0` off it.
* `tendsto_cyclicMean_sdeSol` — LTI: limit `(e^{τA} Σ∞)_{ij}` at `α = 0`, `0` at every `α ≠ 0`.

Corrections.
* "The output of a stable LTP system driven by white noise is cyclostationary with period `T`":
  periodicity of `R(t + τ, t)` in `t` holds for the periodic regime; the response from a fixed
  initial state is only asymptotically cyclostationary (`abs_covariance_ltvSol_sub_le`), which
  leaves every cyclic mean limit unchanged. Being cyclostationary with period `T` does not mean
  having a nonzero cyclic component: `R` may be constant in `t` for a time-varying `A`
  (`ParametricResonance.CyclicSignature.unobservable_pump_stationary`).
-/

noncomputable section
namespace powerlib.Stochastic.PeriodicSDE

open MeasureTheory ProbabilityTheory Set Filter Matrix Function powerlib.LinearAlgebra
open powerlib.Stochastic.Wiener powerlib.Stochastic.PeriodicCov
open scoped Topology Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}

/-! ## The fundamental matrix in its second argument -/

/-- **Backward derivative of a fundamental matrix**: `∂_s Φ(t, s) = −Φ(t, s) A(s)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_fund_snd (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (t r : ℝ) : HasDerivAt (fun z => Φ t z) (-(Φ t r * A r)) r := by
  have h1 : HasDerivAt (fun z => Φ r z) (-A r) r := by
    refine hasDerivAt_iff_tendsto_slope.2 ?_
    have hc : Tendsto (fun z => Φ r z) (𝓝[≠] r) (𝓝 1) := by
      have := (fund_continuous_snd hA hΦ hΦ0 r).tendsto r
      rw [hΦ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hs := hasDerivAt_iff_tendsto_slope.1 (hΦ r r)
    rw [hΦ0, Matrix.mul_one] at hs
    have hlim := (hc.mul hs).neg
    rw [Matrix.one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp only [slope_def_module, hΦ0]
    rw [Matrix.mul_smul, Matrix.mul_sub, fund_mul_inv hA hΦ hΦ0 r z, Matrix.mul_one, ← smul_neg,
      neg_sub]
  have h2 := h1.const_mul (Φ t r)
  have e : (fun z => Φ t z) = fun z => Φ t r * Φ r z :=
    funext fun z => (fund_cocycle hA hΦ hΦ0 t r z).symm
  rw [e, ← Matrix.mul_neg]
  exact h2

omit [Fintype ι] in
/-- The entries of `s ↦ Φ(t, s) B` are `C¹`. -/
@[tmio T, powerlib_foundation] private theorem contDiff_fund_entry (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (B : Matrix (Fin n) ι ℝ) (t : ℝ) (k : ι) (i : Fin n) :
    ContDiff ℝ 1 (fun s => (Φ t s * B) i k) := by
  have hd : ∀ s, HasDerivAt (fun s => (Φ t s * B) i k) (-(Φ t s * A s * B) i k) s := by
    intro s
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => (M * B) i k
        map_add' := fun M N => by simp [Matrix.add_mul]
        map_smul' := fun c M => by simp }
    have := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_fund_snd hA hΦ hΦ0 t s)
    convert! this using 1
    change -(Φ t s * A s * B) i k = ((-(Φ t s * A s)) * B) i k
    rw [Matrix.neg_mul, Matrix.neg_apply]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hd s).differentiableAt, ?_⟩
  have hderiv : deriv (fun s => (Φ t s * B) i k) = fun s => -(Φ t s * A s * B) i k :=
    funext fun s => (hd s).deriv
  rw [hderiv]
  exact ((((fund_continuous_snd hA hΦ hΦ0 t).matrix_mul hA).matrix_mul
    (continuous_const (y := B))).matrix_elem i k).neg

/-! ## The pathwise solution -/

/-- **Pathwise solution** of `dx = A(t) x dt + B dw` from `x(0) = x₀`, written with a fundamental
matrix `Φ` of `ẋ = A(t) x` and pathwise Wiener integrals:
`x_i(t) = (Φ(t, 0) x₀)_i + Σ_k ∫₀ᵗ (Φ(t, s) B)_{ik} dw_k(s)`. -/
def ltvSol (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ)
    (w : ι → ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => (Φ t 0 *ᵥ x₀) i + ∑ k, wienerIntegral (fun r => (Φ t r * B) i k) (w k) t

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ι → ℝ → Ω → ℝ}

/-- **Mean**: `E x(t) = Φ(t, 0) x₀` for centred noise. -/
@[tmio T, powerlib_foundation] theorem integral_ltvSol (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ∫ ω, ltvSol Φ B x₀ (fun k u => W k u ω) t i ∂P = (Φ t 0 *ᵥ x₀) i := by
  have hint : ∀ k, Integrable (fun ω => wienerIntegral (fun r => (Φ t r * B) i k)
      (fun u => W k u ω) t) P := fun k =>
    (memLp_wienerIntegral (hc k) (hm k) (hL2 k) ht (sqMoment_le hQ k t) _
      (contDiff_fund_entry hA hΦ hΦ0 B t k i)).integrable one_le_two
  simp only [ltvSol]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => hint k),
    integral_finsetSum _ fun k _ => hint k]
  simp only [integral_const, probReal_univ, one_smul]
  rw [Finset.sum_eq_zero fun k _ => integral_wienerIntegral (hc k) (hm k) (hL2 k) ht
    (sqMoment_le hQ k t) (hmean k) (contDiff_fund_entry hA hΦ hΦ0 B t k i), add_zero]

/-- **Covariance** of the pathwise solution: for `t, s ≥ 0`,
`Cov(x_i(t), x_j(s)) = ∫₀^{min(t,s)} (Φ(t, r) B Q Bᵀ Φ(s, r)ᵀ)_{ij} dr`. -/
@[tmio T, powerlib_foundation] theorem covariance_ltvSol (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (i j : Fin n) :
    cov[fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) t i,
      fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) s j; P] =
      ∫ r in (0 : ℝ)..min t s, (Φ t r * B * Q * Bᵀ * (Φ s r)ᵀ) i j := by
  have hI : ∀ {τ : ℝ}, 0 ≤ τ → ∀ (m : Fin n) k, MemLp (fun ω => wienerIntegral
      (fun r => (Φ τ r * B) m k) (fun u => W k u ω) τ) 2 P := fun hτ m k =>
    memLp_wienerIntegral (hc k) (hm k) (hL2 k) hτ (sqMoment_le hQ k _) _
      (contDiff_fund_entry hA hΦ hΦ0 B _ k m)
  simp only [ltvSol]
  rw [covariance_const_add_left ((memLp_finsetSum _ fun k _ => hI ht i k).integrable one_le_two),
    covariance_const_add_right ((memLp_finsetSum _ fun k _ => hI hs j k).integrable one_le_two),
    covariance_fun_sum_fun_sum (hI ht i) (hI hs j)]
  simp_rw [covariance_wienerIntegral hc hm hL2 hQ hmean (contDiff_fund_entry hA hΦ hΦ0 B t _ i)
    (contDiff_fund_entry hA hΦ hΦ0 B s _ j) _ _ ht hs]
  have hcont : ∀ (τ : ℝ) (m : Fin n) (k : ι), Continuous fun r => (Φ τ r * B) m k :=
    fun τ m k => (contDiff_fund_entry hA hΦ hΦ0 B τ k m).continuous
  have hint : ∀ k l, IntervalIntegrable (fun r => (Φ t r * B) i k * (Φ s r * B) j l) volume 0
      (min t s) := fun k l => ((hcont t i k).mul (hcont s j l)).intervalIntegrable _ _
  simp_rw [← intervalIntegral.integral_const_mul]
  have hsum : ∀ k, ∑ l, ∫ r in (0 : ℝ)..min t s, Q k l * ((Φ t r * B) i k * (Φ s r * B) j l) =
      ∫ r in (0 : ℝ)..min t s, ∑ l, Q k l * ((Φ t r * B) i k * (Φ s r * B) j l) := fun k =>
    (intervalIntegral.integral_finsetSum fun l _ => (hint k l).const_mul (Q k l)).symm
  simp_rw [hsum]
  have hint2 : ∀ k ∈ (Finset.univ : Finset ι), IntervalIntegrable (fun r => ∑ l, Q k l *
      ((Φ t r * B) i k * (Φ s r * B) j l)) volume 0 (min t s) :=
    fun k _ => (continuous_finsetSum _ fun l _ => continuous_const.mul
      ((hcont t i k).mul (hcont s j l))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hint2]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have e2 : Φ t r * B * Q * Bᵀ * (Φ s r)ᵀ = Φ t r * B * Q * (Φ s r * B)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e2]
  set F := Φ t r * B
  set G := Φ s r * B
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring


/-- **Covariance in variation-of-constants form.** For `0 ≤ s ≤ t`,
`Cov(x_i(t), x_j(s)) = (Φ(t, s) P(s))_{ij}` with `P(s) = ∫₀ˢ Φ(s, r) B Q Bᵀ Φ(s, r)ᵀ dr`
(`LinearAlgebra.ltvCov` from `P(0) = 0`), the solution of `Ṗ = A P + P Aᵀ + B Q Bᵀ`. -/
@[tmio T, powerlib_foundation] theorem covariance_ltvSol_of_le (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i j : Fin n) :
    cov[fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) t i,
      fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) s j; P] =
      (Φ t s * ltvCov Φ (fun _ => B * Q * Bᵀ) 0 0 s) i j := by
  rw [covariance_ltvSol hA hΦ hΦ0 B x₀ hc hm hL2 hQ hmean (hs.trans hst) hs i j,
    min_eq_right hst]
  have hcont : Continuous fun r => Φ s r * (B * Q * Bᵀ) * (Φ s r)ᵀ :=
    ((fund_continuous_snd hA hΦ hΦ0 s).matrix_mul continuous_const).matrix_mul
      (fund_continuous_snd hA hΦ hΦ0 s).matrix_transpose
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (Φ t s * M) i j
      map_add' := fun M N => by simp [Matrix.mul_add]
      map_smul' := fun c M => by simp }
  have hL : L (∫ r in (0 : ℝ)..s, Φ s r * (B * Q * Bᵀ) * (Φ s r)ᵀ) =
      ∫ r in (0 : ℝ)..s, L (Φ s r * (B * Q * Bᵀ) * (Φ s r)ᵀ) :=
    (L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 s)).symm
  have e : ltvCov Φ (fun _ => B * Q * Bᵀ) 0 0 s =
      ∫ r in (0 : ℝ)..s, Φ s r * (B * Q * Bᵀ) * (Φ s r)ᵀ := by
    simp only [ltvCov, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  rw [e]
  change _ = L _
  rw [hL]
  refine intervalIntegral.integral_congr fun r _ => ?_
  change _ = (Φ t s * (Φ s r * (B * Q * Bᵀ) * (Φ s r)ᵀ)) i j
  rw [← fund_cocycle hA hΦ hΦ0 t s r]
  simp only [Matrix.mul_assoc]

end Moments

/-! ## Approach to the periodic autocovariance -/

/-- The lag-`τ` autocovariance entry of the pullback covariance,
`R_{ij}(t + τ, t) = (Φ(t + τ, t) P̄(t))_{ij}` with `P̄ = pullbackCov Φ (fun _ => K)`. -/
def autoCov (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (i j : Fin n) (t : ℝ) : ℝ :=
  (Φ (t + τ) t * pullbackCov Φ (fun _ => K) t) i j

/-- `t ↦ Φ(t + τ, t)` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_fund_diag (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (τ : ℝ) : Continuous fun t => Φ (t + τ) t := by
  have h0 : Continuous fun t => Φ t 0 :=
    continuous_iff_continuousAt.2 fun t => (hΦ t 0).continuousAt
  have e : (fun t => Φ (t + τ) t) = fun t => Φ (t + τ) 0 * Φ 0 t :=
    funext fun t => (fund_cocycle hA hΦ hΦ0 (t + τ) 0 t).symm
  rw [e]
  exact (h0.comp (continuous_id.add continuous_const)).matrix_mul
    (fund_continuous_snd hA hΦ hΦ0 0)

/-- The periodic autocovariance is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_autoCov (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (Kc : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (i j : Fin n) : Continuous (autoCov Φ Kc τ i j) := by
  have hP : Continuous (pullbackCov Φ (fun _ => Kc)) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
      t).continuousAt
  exact ((continuous_fund_diag hA hΦ hΦ0 τ).matrix_mul hP).matrix_elem i j

/-- The periodic autocovariance is `T`-periodic for a `T`-periodic fundamental matrix. -/
@[tmio T, powerlib_foundation] theorem autoCov_periodic {T : ℝ}
    (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s) (Kc : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (i j : Fin n) : Periodic (autoCov Φ Kc τ i j) T := fun t => by
  simp only [autoCov]
  rw [autoCov_add_period hper (Q := fun _ => Kc) (fun _ => rfl) hτ t]

/-- Entry bound behind `abs_covariance_ltvSol_sub_le`. -/
@[tmio T, powerlib_foundation] private theorem abs_entry_sub_le (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (Kc : Matrix (Fin n) (Fin n) ℝ) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (i j : Fin n) :
    |(Φ (s + τ) s * ltvCov Φ (fun _ => Kc) 0 0 s) i j - autoCov Φ Kc τ i j s| ≤
      K ^ 3 * ‖pullbackCov Φ (fun _ => Kc) 0‖ * Real.exp (-(β * (τ + 2 * s))) := by
  have hK0 : 0 ≤ K := by
    have h := hK s s le_rfl
    rw [hΦ0, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have h2 := (norm_ltvCov_sub_pullbackCov_le hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖)
    (fun _ => le_rfl) 0 hs).2
  rw [zero_sub, norm_neg, sub_zero] at h2
  have h1 := hK s (s + τ) (by linarith)
  rw [add_sub_cancel_left] at h1
  rw [autoCov, ← Matrix.sub_apply, ← Matrix.mul_sub]
  refine (Lyapunov.abs_entry_le_norm _ i j).trans ((norm_mul_le _ _).trans ?_)
  calc ‖Φ (s + τ) s‖ * ‖ltvCov Φ (fun _ => Kc) 0 0 s - pullbackCov Φ (fun _ => Kc) s‖
      ≤ (K * Real.exp (-(β * τ))) * (K ^ 2 * Real.exp (-(2 * β * s)) *
          ‖pullbackCov Φ (fun _ => Kc) 0‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [show -(β * (τ + 2 * s)) = -(β * τ) + -(2 * β * s) by ring, Real.exp_add]
        ring

/-- `C e^{−β(τ + 2s)} → 0` as `s → ∞`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_exp_bound (C : ℝ) {β : ℝ} (hβ : 0 < β)
    (τ : ℝ) : Tendsto (fun s => C * Real.exp (-(β * (τ + 2 * s)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => -(β * (τ + 2 * s))) atTop atBot := by
    have h2 : Tendsto (fun s : ℝ => 2 * β * s) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine (tendsto_atBot_add_const_left _ (-(β * τ)) (tendsto_neg_atTop_atBot.comp h2)).congr
      fun s => ?_
    simp only [Function.comp_apply]
    ring
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

section Moments2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ι → ℝ → Ω → ℝ}

/-- **Exponential approach to the periodic autocovariance.** Under the decay
`‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, for `s, τ ≥ 0` the solution started from a deterministic `x₀` at
time `0` satisfies
`|Cov(x_i(s + τ), x_j(s)) − (Φ(s + τ, s) P̄(s))_{ij}| ≤ K³ ‖P̄(0)‖ e^{−β(τ + 2s)}`
with `P̄ = pullbackCov Φ (fun _ => B Q Bᵀ)`. -/
@[tmio T, powerlib_foundation] theorem abs_covariance_ltvSol_sub_le (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (i j : Fin n) :
    |cov[fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) (s + τ) i,
      fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) s j; P] - autoCov Φ (B * Q * Bᵀ) τ i j s| ≤
      K ^ 3 * ‖pullbackCov Φ (fun _ => B * Q * Bᵀ) 0‖ * Real.exp (-(β * (τ + 2 * s))) := by
  rw [covariance_ltvSol_of_le hA hΦ hΦ0 B x₀ hc hm hL2 hQ hmean hs (by linarith) i j]
  exact abs_entry_sub_le hA hΦ hΦ0 hβ hK _ hs hτ i j

/-- **Cyclic means of the response covariance.** Under the decay hypothesis, if the fundamental
matrix is `T`-periodic (`Φ(t + T, s + T) = Φ(t, s)`), the cyclic means of the lag-`τ`
autocovariance of the solution from a deterministic state converge for every frequency `α`: at a
harmonic `α = 2πk/T` to the Fourier coefficient `ĉ_k` of the periodic autocovariance
`R_{ij}(t + τ, t)`, at every other `α` to `0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_ltvSol (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    {T : ℝ} (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {τ : ℝ} (hτ : 0 ≤ τ) (i j : Fin n) :
    (∀ k : ℤ, Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol Φ B x₀
        (fun k u => W k u ω) (s + τ) i, fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) s j; P])
        (2 * Real.pi * k / T)) atTop
        (𝓝 (SpecialFunctions.PeriodicWaves.coeff hT (autoCov Φ (B * Q * Bᵀ) τ i j) k))) ∧
    ∀ α : ℝ, (∀ k : ℤ, α ≠ 2 * Real.pi * k / T) →
      Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol Φ B x₀ (fun k u => W k u ω)
        (s + τ) i, fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) s j; P]) α) atTop (𝓝 0) := by
  set R := autoCov Φ (B * Q * Bᵀ) τ i j
  set g : ℝ → ℝ := fun s => (Φ (s + τ) s * ltvCov Φ (fun _ => B * Q * Bᵀ) 0 0 s) i j with hg
  have hRc : Continuous R := continuous_autoCov hA hΦ hΦ0 hβ hK _ τ i j
  have hRp : Periodic R T := autoCov_periodic hper _ hτ i j
  have hgc : Continuous g := by
    have hL : Continuous (ltvCov Φ (fun _ => B * Q * Bᵀ) 0 0) := continuous_iff_continuousAt.2
      fun t => (hasDerivAt_ltvCov hA continuous_const hΦ hΦ0 0 0 t).continuousAt
    exact ((continuous_fund_diag hA hΦ hΦ0 τ).matrix_mul hL).matrix_elem i j
  have hgR : Tendsto (fun s => g s - R s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_exp_bound (K ^ 3 * ‖pullbackCov Φ (fun _ => B * Q * Bᵀ) 0‖) hβ τ)
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [Real.norm_eq_abs]
    exact abs_entry_sub_le hA hΦ hΦ0 hβ hK _ hs hτ i j
  have hcg : ∀ α : ℝ, ∀ L : ℝ, 0 ≤ L → Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol Φ B x₀
      (fun k u => W k u ω) (s + τ) i, fun ω => ltvSol Φ B x₀ (fun k u => W k u ω) s j; P]) α L =
      Cyclo.cyclicMean g α L := fun α L hL =>
    Cyclo.cyclicMean_congr (fun s hs =>
      covariance_ltvSol_of_le hA hΦ hΦ0 B x₀ hc hm hL2 hQ hmean hs (by linarith) i j) α hL
  refine ⟨fun k => ?_, fun α hα => ?_⟩
  · refine (Cyclo.tendsto_cyclicMean_of_tendsto_sub hgc hRc hgR
      (Cyclo.tendsto_cyclicMean_harmonic hT hRc hRp k)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with L hL
    exact (hcg _ L hL).symm
  · refine (Cyclo.tendsto_cyclicMean_of_tendsto_sub hgc hRc hgR
      (Cyclo.tendsto_cyclicMean_off hT hRc hRp hα)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with L hL
    exact (hcg _ L hL).symm

end Moments2

/-! ## Floquet systems -/

section Floquet

variable {T : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ι → ℝ → Ω → ℝ}

/-- **The response of a stable periodically varying system is cyclostationary.** For continuous
`T`-periodic `A` with Schur-stable monodromy matrix, `Φ = Periodic.transition A`, noise with
covariance `Q · min(u, v)` and any deterministic initial state: the lag-`τ` autocovariance of
the periodic regime `R_{ij}(t + τ, t) = (Φ(t + τ, t) P̄(t))_{ij}` is continuous and `T`-periodic,
the actual autocovariance `Cov(x_i(s + τ), x_j(s))` approaches it exponentially, and its cyclic
means converge to the Fourier coefficients of `R` at `α = 2πk/T` and to `0` off this grid. -/
@[tmio T, powerlib_foundation] theorem cyclostationary_ltvSol (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {τ : ℝ} (hτ : 0 ≤ τ) (i j : Fin n) :
    Continuous (autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j) ∧
    Periodic (autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j) T ∧
    Tendsto (fun s => cov[fun ω => ltvSol (Periodic.transition A) B x₀ (fun k u => W k u ω)
      (s + τ) i, fun ω => ltvSol (Periodic.transition A) B x₀ (fun k u => W k u ω) s j; P] -
      autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j s) atTop (𝓝 0) ∧
    (∀ k : ℤ, Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol (Periodic.transition A) B
        x₀ (fun k u => W k u ω) (s + τ) i, fun ω => ltvSol (Periodic.transition A) B x₀
        (fun k u => W k u ω) s j; P]) (2 * Real.pi * k / T)) atTop
        (𝓝 (SpecialFunctions.PeriodicWaves.coeff hT
          (autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j) k))) ∧
    ∀ α : ℝ, (∀ k : ℤ, α ≠ 2 * Real.pi * k / T) →
      Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol (Periodic.transition A) B x₀
        (fun k u => W k u ω) (s + τ) i, fun ω => ltvSol (Periodic.transition A) B x₀
        (fun k u => W k u ω) s j; P]) α) atTop (𝓝 0) := by
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have hper := transition_shift hA hP hT
  obtain ⟨h4, h5⟩ := tendsto_cyclicMean_ltvSol hA hΦ hΦ0 hβ hK hT hper B x₀ hc hm hL2 hQ hmean
    hτ i j
  refine ⟨continuous_autoCov hA hΦ hΦ0 hβ hK _ τ i j, autoCov_periodic hper _ hτ i j, ?_, h4, h5⟩
  refine squeeze_zero_norm' ?_ (tendsto_exp_bound
    (K ^ 3 * ‖pullbackCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) 0‖) hβ τ)
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Real.norm_eq_abs]
  exact abs_covariance_ltvSol_sub_le hA hΦ hΦ0 hβ hK B x₀ hc hm hL2 hQ hmean hs hτ i j

end Floquet


/-! ## Time-invariant systems: no cyclic components -/

section LTI

open NormedSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ι → ℝ → Ω → ℝ}

/-- **A stable LTI response has no cyclic component.** For constant Hurwitz `A` and `Σ∞` solving
`A Σ∞ + Σ∞ Aᵀ + B Q Bᵀ = 0`, the solution of `dx = (A x + f(t)) dt + B dw`
(`LinearSDE.sdeSol`) from a deterministic state and with a deterministic input `f` has, for every
lag `τ ≥ 0`, cyclic means of `Cov(x_i(s + τ), x_j(s))` converging to `(e^{τA} Σ∞)_{ij}` at
`α = 0` and to `0` at every `α ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_sdeSol {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : LinearSystems.IsHurwitz A) (f : ℝ → EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) ι ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {Pinf : Matrix (Fin n) (Fin n) ℝ}
    (hP : Lyapunov.SolvesCovLyapunov A Pinf (B * Q * Bᵀ)) {τ : ℝ} (hτ : 0 ≤ τ) (i j : Fin n)
    (α : ℝ) :
    Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => LinearSDE.sdeSol A f B x₀
      (fun k u => W k u ω) (s + τ) i, fun ω => LinearSDE.sdeSol A f B x₀ (fun k u => W k u ω) s j;
      P]) α) atTop (𝓝 (if α = 0 then (((exp (τ • A) * Pinf) i j : ℝ) : ℂ) else 0)) := by
  set g : ℝ → ℝ := fun s => (exp (τ • A) * LinearSDE.gramian A (B * Q * Bᵀ) s) i j with hg
  have hgi : Continuous fun u : ℝ => exp (u • A) * (B * Q * Bᵀ) * exp (u • Aᵀ) :=
    continuous_iff_continuousAt.2 fun u => (((hasDerivAt_exp_smul_const A u).mul_const _).mul
      (hasDerivAt_exp_smul_const Aᵀ u)).continuousAt
  have hgc : Continuous g := by
    have h : Continuous (LinearSDE.gramian A (B * Q * Bᵀ)) :=
      intervalIntegral.continuous_primitive (fun a b => hgi.intervalIntegrable a b) 0
    exact (continuous_const.matrix_mul h).matrix_elem i j
  have hcg : ∀ s, 0 ≤ s → cov[fun ω => LinearSDE.sdeSol A f B x₀ (fun k u => W k u ω) (s + τ) i,
      fun ω => LinearSDE.sdeSol A f B x₀ (fun k u => W k u ω) s j; P] = g s := fun s hs => by
    rw [LinearSDE.covariance_sdeSol_of_le A f B x₀ hc hm hL2 hQ hmean hs (by linarith) i j,
      add_sub_cancel_left]
  have hlim : Tendsto g atTop (𝓝 ((exp (τ • A) * Pinf) i j)) := by
    refine (LinearSDE.tendsto_covariance_sdeSol hA f B x₀ hc hm hL2 hQ hmean hP hτ i j).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact hcg s hs
  refine (Cyclo.tendsto_cyclicMean_of_tendsto hgc hlim α).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with L hL
  exact (Cyclo.cyclicMean_congr hcg α hL).symm

end LTI

end powerlib.Stochastic.PeriodicSDE
