import theorem.LinearAlgebra.LyapunovODE
import theorem.Periodic.Floquet

/-! # The periodic covariance of a periodically varying linear system

For `dx = A(t) x dt + B dw` the covariance obeys `Ṗ = A P + P Aᵀ + Q(t)` (`Q = B Q_w Bᵀ`), whose
solutions are the variation-of-constants covariances `LinearAlgebra.ltvCov`. This module builds
the covariance of the periodic regime as the pullback integral
`P̄(t) = ∫_{−∞}^t Φ(t, s) Q(s) Φ(t, s)ᵀ ds` (`pullbackCov`) for a fundamental matrix with an
exponential bound `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, and proves: `P̄` is bounded, solves the Lyapunov
differential equation, is the only bounded solution, attracts every other solution at the rate
`e^{−2β(t − t₀)}`, is positive semidefinite for `Q ⪰ 0`, is `T`-periodic when `Φ` and `Q` are,
satisfies the Stein equation `P̄(t₀ + T) = M P̄(t₀) Mᵀ + G` of the stroboscopic chain, and has a
`T`-periodic lag-`τ` autocovariance `Φ(t + τ, t) P̄(t)`. For a time-invariant `Φ` and constant
`Q`, `P̄` is constant and solves the algebraic Lyapunov equation. For a continuous `T`-periodic
`A` with Schur-stable monodromy (`Periodic.transition`, `Periodic.monodromy`) the exponential
bound holds, so `P̄` is the unique periodic solution (`periodicCov`) and attracts all solutions
(`periodicCov_attracts`).

Scope.
* Real `n × n` matrices (`Fin n`), Frobenius norm (`Matrix.Norms.Frobenius`) in the covariance
  part, `L∞` operator norm in the Floquet entry bound (section `Entry`).
* An abstract fundamental matrix `Φ` of `ẋ = A(t) x` (`∂ₜΦ(t, s) = A(t) Φ(t, s)`, `Φ(s, s) = 1`)
  with an exponential bound; continuous bounded `Q`. The Floquet section instantiates
  `Φ = Periodic.transition A` for continuous `T`-periodic `A` with spectral radius of the
  complexified monodromy `< 1`.
* Deterministic matrix analysis; the stochastic meaning (covariances of a pathwise Wiener-integral
  solution) is in `theorem/Stochastic/PeriodicSDE.lean`. The stroboscopic VAR(1) chain itself is
  not described here.

Source: S. Bittanti, P. Colaneri, *Periodic Systems: Filtering and Control*, Springer (2009)
(periodic Lyapunov differential equations, the periodic solution as a pullback integral); E. A.
Coddington, N. Levinson, *Theory of Ordinary Differential Equations* (1955), Ch. 3 (Floquet); the
noise-driven state-space model of IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023)
§2.1, eq. (2-1), with a periodically varying state matrix; ENTSO-E/WindEurope Technical Group on
Forced Oscillations Report (2026) on ambient (noise-driven) records.

Results.
* `exists_entry_decay`, `transition_shift`, `exists_decay` — Floquet entry and Frobenius bounds
  `≤ K e^{−β(t − s)}` and shift invariance `Φ(t + T, s + T) = Φ(t, s)`; `norm_le_of_abs_entry_le`.
* `pullbackCov` with `norm_pullbackCov_le` (`‖P̄‖ ≤ K² q/(2β)`), `pullbackCov_eq_ltvCov`,
  `hasDerivAt_pullbackCov` (`Ṗ̄ = A P̄ + P̄ Aᵀ + Q`).
* `norm_ltvCov_sub_pullbackCov_le` — `ltvCov(P₀)(t) − P̄(t) = Φ(t, t₀)(P₀ − P̄(t₀))Φ(t, t₀)ᵀ`,
  norm `≤ K² e^{−2β(t − t₀)} ‖P₀ − P̄(t₀)‖`.
* `eq_pullbackCov_of_bounded`, `eq_pullbackCov_of_periodic` — uniqueness among bounded and among
  periodic solutions.
* `pullbackCov_add_period`, `pullbackCov_posSemidef`, `pullbackCov_strobe` (Stein equation),
  `autoCov_add_period` (`R(t + T + τ, t + T) = R(t + τ, t)`), `pullbackCov_const` (LTI).
* `periodicCov_solution`, `periodicCov`, `periodicCov_attracts` — the Floquet case: `T`-periodic,
  continuous, unique periodic solution (any continuous periodic intensity), positive semidefinite
  (for `Q ⪰ 0`), exponential attraction of every solution.

Corrections.
* "The covariance `P(t)` of the solution is `T`-periodic": only the pullback (periodic-regime)
  covariance is; the covariance of a solution started at a finite time is `ltvCov`, which
  approaches `P̄` at the rate `e^{−2β(t − t₀)}` (`norm_ltvCov_sub_pullbackCov_le`).
-/

noncomputable section
namespace powerlib.Stochastic.PeriodicCov

open Matrix Filter Set MeasureTheory Function powerlib.LinearAlgebra
open scoped Topology

variable {n : ℕ}

/-! ## Entry bounds from the Floquet criterion (operator norm) -/

section Entry

open scoped Matrix.Norms.Operator

variable {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- For a continuous `T`-periodic `A` with Schur-stable monodromy matrix the entries of the
transition matrix decay uniformly: `|Φ(t, s)_{ij}| ≤ K e^{−β(t − s)}` for `s ≤ t`
(`Periodic.uniformlyExponentiallyStable_of_spectralRadius_lt_one`). -/
@[tmio T, powerlib_foundation] theorem exists_entry_decay (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1) :
    ∃ K β : ℝ, 0 < β ∧ ∀ s t, s ≤ t → ∀ i j,
      |Periodic.transition A t s i j| ≤ K * Real.exp (-(β * (t - s))) := by
  obtain ⟨K, β, hβ, hK⟩ :=
    Periodic.uniformlyExponentiallyStable_of_spectralRadius_lt_one hA hP hT hρ
  exact ⟨K, β, hβ, fun s t hst i j => (LTI.abs_entry_le_norm _ i j).trans (hK s t hst)⟩

/-- The transition matrix of a `T`-periodic `A` is invariant under the shift by a period. -/
@[tmio T, powerlib_foundation] theorem transition_shift (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) (s t : ℝ) (hst : s ≤ t) :
    Periodic.transition A (t + T) (s + T) = Periodic.transition A t s := by
  obtain ⟨M, hM⟩ := Periodic.exists_bound_of_periodic hA hP hT
  exact Periodic.transition_add_period hA hM hP hst

end Entry

open scoped Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

/-- The **pullback covariance** `P̄(t) = ∫_{−∞}^t Φ(t, s) Q(s) Φ(t, s)ᵀ ds` of the covariance flow
`Ṗ = A P + P Aᵀ + Q`: the covariance at time `t` of the solution started in the infinite past. -/
def pullbackCov (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in Iic t, Φ t s * Q s * (Φ t s)ᵀ

/-- Congruence `M ↦ C M Cᵀ` as a continuous linear map. -/
private def congrL (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => C * M * Cᵀ
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by simp }

@[tmio T, powerlib_foundation] private theorem congrL_apply (C M : Matrix (Fin n) (Fin n) ℝ) :
    congrL C M = C * M * Cᵀ := rfl

section Abstract

variable {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
  {K β q : ℝ}

/-- `‖C M Cᵀ‖ ≤ ‖C‖² ‖M‖` (Frobenius norm). -/
@[tmio T, powerlib_foundation] private theorem norm_congr_le (C M : Matrix (Fin n) (Fin n) ℝ) :
    ‖C * M * Cᵀ‖ ≤ ‖C‖ ^ 2 * ‖M‖ := by
  calc ‖C * M * Cᵀ‖ ≤ ‖C * M‖ * ‖Cᵀ‖ := frobenius_norm_mul _ _
    _ ≤ ‖C‖ * ‖M‖ * ‖C‖ := by
        rw [frobenius_norm_transpose]
        exact mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
    _ = ‖C‖ ^ 2 * ‖M‖ := by ring

/-- The integrand is bounded by `K² q e^{−2βt} e^{2βs}` for `s ≤ t`. -/
@[tmio T, powerlib_foundation] private theorem norm_integrand_le
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    {s t : ℝ} (hst : s ≤ t) :
    ‖Φ t s * Q s * (Φ t s)ᵀ‖ ≤ K ^ 2 * q * Real.exp (-(2 * β * t)) * Real.exp (2 * β * s) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hK t t le_rfl).trans (by simp))
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hq 0)
  have h1 : ‖Φ t s‖ ^ 2 ≤ (K * Real.exp (-(β * (t - s)))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hK s t hst) 2
  calc ‖Φ t s * Q s * (Φ t s)ᵀ‖ ≤ ‖Φ t s‖ ^ 2 * ‖Q s‖ := norm_congr_le _ _
    _ ≤ (K * Real.exp (-(β * (t - s)))) ^ 2 * q :=
        mul_le_mul h1 (hq s) (norm_nonneg _) (by positivity)
    _ = K ^ 2 * q * Real.exp (-(2 * β * t)) * Real.exp (2 * β * s) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf

@[tmio T, powerlib_foundation] private theorem integrableOn_integrand (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    (t : ℝ) : IntegrableOn (fun s => Φ t s * Q s * (Φ t s)ᵀ) (Iic t) := by
  have hg : IntegrableOn (fun s => K ^ 2 * q * Real.exp (-(2 * β * t)) * Real.exp (2 * β * s))
      (Iic t) := (integrableOn_exp_mul_Iic (by positivity) t).const_mul _
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  refine hg.mono' (continuous_fund_mul_mul_transpose hA hQ hΦ hΦ0 t).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs =>
    norm_integrand_le hK hq hs)

/-- The pullback covariance is bounded: `‖P̄(t)‖ ≤ K² q / (2β)`. -/
@[tmio T, powerlib_foundation] theorem norm_pullbackCov_le (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    (t : ℝ) : ‖pullbackCov Φ Q t‖ ≤ K ^ 2 * q / (2 * β) := by
  have hg : IntegrableOn (fun s => K ^ 2 * q * Real.exp (-(2 * β * t)) * Real.exp (2 * β * s))
      (Iic t) := (integrableOn_exp_mul_Iic (by positivity) t).const_mul _
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Iic).2
    (Eventually.of_forall fun s hs => norm_integrand_le hK hq hs))).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Iic (by positivity), mul_div_assoc', mul_assoc,
    ← Real.exp_add]
  simp

/-- **Semigroup form.** For `t₀ ≤ t`, `P̄(t) = Φ(t, t₀) P̄(t₀) Φ(t, t₀)ᵀ +
∫_{t₀}^t Φ(t, s) Q(s) Φ(t, s)ᵀ ds`: the pullback covariance is the variation-of-constants
covariance (`LinearAlgebra.ltvCov`) started at `t₀` from `P̄(t₀)`. -/
@[tmio T, powerlib_foundation] theorem pullbackCov_eq_ltvCov (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    {t₀ t : ℝ} (ht : t₀ ≤ t) :
    pullbackCov Φ Q t = ltvCov Φ Q (pullbackCov Φ Q t₀) t₀ t := by
  have hint := integrableOn_integrand hA hQ hΦ hΦ0 hβ hK hq t
  have hint₀ := integrableOn_integrand hA hQ hΦ hΦ0 hβ hK hq t₀
  rw [pullbackCov, ← Iic_union_Ioc_eq_Iic ht,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint.mono_set (Iic_subset_Iic.2 ht)) (hint.mono_set Ioc_subset_Iic_self),
    ltvCov, intervalIntegral.integral_of_le ht]
  congr 1
  have e : ∀ s, Φ t s * Q s * (Φ t s)ᵀ = congrL (Φ t t₀) (Φ t₀ s * Q s * (Φ t₀ s)ᵀ) := by
    intro s
    rw [congrL_apply, ← fund_cocycle hA hΦ hΦ0 t t₀ s, transpose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  exact (congrL (Φ t t₀)).integral_comp_comm hint₀

/-- **The pullback covariance solves the covariance equation** `Ṗ = A P + P Aᵀ + Q` at every
time. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_pullbackCov (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    (t : ℝ) :
    HasDerivAt (pullbackCov Φ Q)
      (A t * pullbackCov Φ Q t + pullbackCov Φ Q t * (A t)ᵀ + Q t) t := by
  have h := hasDerivAt_ltvCov hA hQ hΦ hΦ0 (pullbackCov Φ Q (t - 1)) (t - 1) t
  have heq : ∀ z, t - 1 ≤ z → pullbackCov Φ Q z = ltvCov Φ Q (pullbackCov Φ Q (t - 1)) (t - 1) z :=
    fun z hz => pullbackCov_eq_ltvCov hA hQ hΦ hΦ0 hβ hK hq hz
  rw [← heq t (by linarith)] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t - 1 < t by linarith)] with z hz
  exact heq z (le_of_lt hz)

/-- **Every covariance converges exponentially to the pullback covariance.** For `t₀ ≤ t` and
every initial covariance `P₀`,
`ltvCov(P₀)(t) − P̄(t) = Φ(t, t₀) (P₀ − P̄(t₀)) Φ(t, t₀)ᵀ`, so
`‖ltvCov(P₀)(t) − P̄(t)‖ ≤ K² e^{−2β(t − t₀)} ‖P₀ − P̄(t₀)‖`. -/
@[tmio T, powerlib_foundation] theorem norm_ltvCov_sub_pullbackCov_le (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ltvCov Φ Q P₀ t₀ t - pullbackCov Φ Q t =
        Φ t t₀ * (P₀ - pullbackCov Φ Q t₀) * (Φ t t₀)ᵀ ∧
      ‖ltvCov Φ Q P₀ t₀ t - pullbackCov Φ Q t‖ ≤
        K ^ 2 * Real.exp (-(2 * β * (t - t₀))) * ‖P₀ - pullbackCov Φ Q t₀‖ := by
  have e : ltvCov Φ Q P₀ t₀ t - pullbackCov Φ Q t =
      Φ t t₀ * (P₀ - pullbackCov Φ Q t₀) * (Φ t t₀)ᵀ := by
    rw [pullbackCov_eq_ltvCov hA hQ hΦ hΦ0 hβ hK hq ht, ltvCov, ltvCov, Matrix.mul_sub,
      Matrix.sub_mul]
    abel
  refine ⟨e, ?_⟩
  rw [e]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hK t t le_rfl).trans (by simp))
  have h1 : ‖Φ t t₀‖ ^ 2 ≤ (K * Real.exp (-(β * (t - t₀)))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hK t₀ t ht) 2
  refine (norm_congr_le _ _).trans ?_
  calc ‖Φ t t₀‖ ^ 2 * ‖P₀ - pullbackCov Φ Q t₀‖
      ≤ (K * Real.exp (-(β * (t - t₀)))) ^ 2 * ‖P₀ - pullbackCov Φ Q t₀‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = K ^ 2 * Real.exp (-(2 * β * (t - t₀))) * ‖P₀ - pullbackCov Φ Q t₀‖ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf

/-- **Uniqueness among bounded solutions.** A solution of `Ṗ = A P + P Aᵀ + Q` on all of `ℝ`
that is bounded is the pullback covariance. -/
@[tmio T, powerlib_foundation] theorem eq_pullbackCov_of_bounded (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t, HasDerivAt P (A t * P t + P t * (A t)ᵀ + Q t) t)
    {C : ℝ} (hC : ∀ t, ‖P t‖ ≤ C) : P = pullbackCov Φ Q := by
  funext t
  set D : ℝ := C + K ^ 2 * q / (2 * β) with hD
  have hbound : ∀ u : ℝ, 0 ≤ u →
      ‖P t - pullbackCov Φ Q t‖ ≤ K ^ 2 * Real.exp (-(2 * β * u)) * D := by
    intro u hu
    have hPu : P = ltvCov Φ Q (P (t - u)) (t - u) := ltvCov_unique hA hQ hΦ hΦ0 hP rfl
    have h := (norm_ltvCov_sub_pullbackCov_le hA hQ hΦ hΦ0 hβ hK hq (P (t - u))
      (show t - u ≤ t by linarith)).2
    rw [← hPu, show t - (t - u) = u by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (norm_sub_le _ _).trans (add_le_add (hC _)
      (norm_pullbackCov_le hβ hK hq _))
  have hlim : Tendsto (fun u : ℝ => K ^ 2 * Real.exp (-(2 * β * u)) * D) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.exp (-(2 * β * u))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using (h1.const_mul (K ^ 2)).mul_const D
  have h0 : ‖P t - pullbackCov Φ Q t‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun u hu => hbound u hu⟩)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **Periodicity.** If the system is `T`-periodic (`Φ(t + T, s + T) = Φ(t, s)` for `s ≤ t`,
`Q(s + T) = Q(s)`), the pullback covariance is `T`-periodic. -/
@[tmio T, powerlib_foundation] theorem pullbackCov_add_period {T : ℝ}
    (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s) (hQper : Periodic Q T) (t : ℝ) :
    pullbackCov Φ Q (t + T) = pullbackCov Φ Q t := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) T).setIntegral_preimage_emb
    (measurableEmbedding_addRight T) (fun s => Φ (t + T) s * Q s * (Φ (t + T) s)ᵀ) (Iic (t + T))
  rw [preimage_add_const_Iic, add_sub_cancel_right] at hmp
  rw [pullbackCov, ← hmp, pullbackCov]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
  simp only [hper s t hs, hQper s]

/-- **Uniqueness among periodic solutions.** A `T`-periodic solution (`T > 0`) of
`Ṗ = A P + P Aᵀ + Q` is the pullback covariance. -/
@[tmio T, powerlib_foundation] theorem eq_pullbackCov_of_periodic (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t, HasDerivAt P (A t * P t + P t * (A t)ᵀ + Q t) t)
    {T : ℝ} (hT : 0 < T) (hPper : Periodic P T) : P = pullbackCov Φ Q := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hPper.isBounded_of_continuous hT.ne' hPc)
  exact eq_pullbackCov_of_bounded hA hQ hΦ hΦ0 hβ hK hq hP (C := C)
    fun t => hC _ (mem_range_self t)

/-- **Semidefiniteness.** For `Q(s) ⪰ 0` the pullback covariance is positive semidefinite. -/
@[tmio T, powerlib_foundation] theorem pullbackCov_posSemidef (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    (hQp : ∀ s, (Q s).PosSemidef) (t : ℝ) : (pullbackCov Φ Q t).PosSemidef := by
  have hint := integrableOn_integrand hA hQ hΦ hΦ0 hβ hK hq t
  have hpsd : ∀ s, (Φ t s * Q s * (Φ t s)ᵀ).PosSemidef := fun s =>
    posSemidef_congr (hQp s) (Φ t s)
  let Tr : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := transpose
        map_add' := transpose_add
        map_smul' := fun c M => transpose_smul c M }
  have hsymm : (pullbackCov Φ Q t)ᵀ = pullbackCov Φ Q t := by
    have := Tr.integral_comp_comm hint
    refine this.symm.trans (setIntegral_congr_fun measurableSet_Iic fun s _ => ?_)
    exact (hpsd s).isHermitian.isSymm
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x => ?_
  let Lx : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => x ⬝ᵥ (M *ᵥ x)
      map_add' := fun M N => by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M => by simp [smul_mulVec, dotProduct_smul] }
  simp only [star_trivial]
  change 0 ≤ Lx (pullbackCov Φ Q t)
  have hc : Lx (pullbackCov Φ Q t) = ∫ s in Iic t, Lx (Φ t s * Q s * (Φ t s)ᵀ) :=
    (Lx.integral_comp_comm hint).symm
  rw [hc]
  refine setIntegral_nonneg measurableSet_Iic fun s _ => ?_
  have := (hpsd s).dotProduct_mulVec_nonneg x
  simp only [star_trivial] at this
  exact this

/-- **Stroboscopic (discrete Lyapunov) form.** Over one step `[t₀, t₀ + T]`:
`P̄(t₀ + T) = M P̄(t₀) Mᵀ + G` with `M = Φ(t₀ + T, t₀)` and the one-step noise covariance
`G = ∫_{t₀}^{t₀+T} Φ(t₀ + T, s) Q(s) Φ(t₀ + T, s)ᵀ ds`; for a `T`-periodic system
`P̄(t₀) = M P̄(t₀) Mᵀ + G` — the Stein equation of the stroboscopic chain at phase `t₀`. -/
@[tmio T, powerlib_foundation] theorem pullbackCov_strobe (hA : Continuous A)
    (hQ : Continuous Q) (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s)))) (hq : ∀ s, ‖Q s‖ ≤ q)
    {T : ℝ} (hT : 0 ≤ T) (t₀ : ℝ) :
    pullbackCov Φ Q (t₀ + T) = Φ (t₀ + T) t₀ * pullbackCov Φ Q t₀ * (Φ (t₀ + T) t₀)ᵀ +
      ∫ s in t₀..(t₀ + T), Φ (t₀ + T) s * Q s * (Φ (t₀ + T) s)ᵀ := by
  rw [pullbackCov_eq_ltvCov hA hQ hΦ hΦ0 hβ hK hq (show t₀ ≤ t₀ + T by linarith), ltvCov]

/-- **The autocovariance is periodic in time.** For a `T`-periodic system the lag-`τ`
autocovariance `R(t + τ, t) = Φ(t + τ, t) P̄(t)` (`τ ≥ 0`) satisfies `R(t + T + τ, t + T) =
R(t + τ, t)`. -/
@[tmio T, powerlib_foundation] theorem autoCov_add_period {T : ℝ}
    (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s) (hQper : Periodic Q T) {τ : ℝ}
    (hτ : 0 ≤ τ) (t : ℝ) :
    Φ (t + T + τ) (t + T) * pullbackCov Φ Q (t + T) = Φ (t + τ) t * pullbackCov Φ Q t := by
  rw [pullbackCov_add_period hper hQper, show t + T + τ = t + τ + T by ring,
    hper t (t + τ) (by linarith)]

/-- **Time-invariant systems have a constant pullback covariance**: if `Φ(t + c, s + c) = Φ(t, s)`
for every shift `c` (`s ≤ t`) and `Q` is constant, `P̄` is constant and solves the algebraic
equation `A P̄ + P̄ Aᵀ + Q = 0` at every time. -/
@[tmio T, powerlib_foundation] theorem pullbackCov_const (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t)
    (hΦ0 : ∀ s, Φ s s = 1) (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hinv : ∀ c s t, s ≤ t → Φ (t + c) (s + c) = Φ t s) (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) :
    pullbackCov Φ (fun _ => Q₀) t = pullbackCov Φ (fun _ => Q₀) 0 ∧
      A t * pullbackCov Φ (fun _ => Q₀) t + pullbackCov Φ (fun _ => Q₀) t * (A t)ᵀ + Q₀ = 0 := by
  have hc : ∀ s, pullbackCov Φ (fun _ => Q₀) s = pullbackCov Φ (fun _ => Q₀) 0 := fun s => by
    have := pullbackCov_add_period (hinv s) (Q := fun _ => Q₀) (fun _ => rfl) 0
    rwa [zero_add] at this
  refine ⟨hc t, ?_⟩
  have hd := hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Q₀‖)
    (fun _ => le_rfl) t
  have hfun : pullbackCov Φ (fun _ => Q₀) = fun _ => pullbackCov Φ (fun _ => Q₀) 0 := funext hc
  rw [hfun] at hd
  have := hd.unique (hasDerivAt_const t _)
  rw [← hc t] at this
  exact this

end Abstract

/-! ## Periodic systems with a Schur-stable monodromy matrix -/

section Floquet

variable {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- The Frobenius norm is at most `n` times a common bound of the entries. -/
@[tmio T, powerlib_foundation] theorem norm_le_of_abs_entry_le {M : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, |M i j| ≤ c) : ‖M‖ ≤ n * c := by
  rw [frobenius_norm_def]
  have hle : ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) ≤ ((n : ℝ) * c) ^ (2 : ℝ) := by
    calc ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) ≤ ∑ _i : Fin n, ∑ _j : Fin n, c ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact Real.rpow_le_rpow (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i j)
            (by norm_num)
      _ = ((n : ℝ) * c) ^ (2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.mul_rpow (Nat.cast_nonneg n) hc]
          norm_num
          ring
  calc (∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (((n : ℝ) * c) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
    _ = n * c := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num

/-- **Uniform exponential decay in the Frobenius norm** for a continuous `T`-periodic `A` with
Schur-stable monodromy matrix: `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, `s ≤ t`. -/
@[tmio T, powerlib_foundation] theorem exists_decay (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1) :
    ∃ K β : ℝ, 0 < β ∧ ∀ s t, s ≤ t →
      ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))) := by
  obtain ⟨K, β, hβ, hK⟩ := exists_entry_decay hA hP hT hρ
  refine ⟨n * max K 0, β, hβ, fun s t hst => ?_⟩
  have h := norm_le_of_abs_entry_le (M := Periodic.transition A t s)
    (c := max K 0 * Real.exp (-(β * (t - s)))) (by positivity) fun i j =>
      (hK s t hst i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rwa [← mul_assoc] at h

/-- **The periodic covariance, without a sign condition on the intensity.** For a continuous
`T`-periodic `A` (`T > 0`) with Schur-stable monodromy and a continuous `T`-periodic intensity
`Q` (not necessarily positive semidefinite), the pullback covariance
`P̄(t) = ∫_{−∞}^t Φ(t, s) Q(s) Φ(t, s)ᵀ ds` is `T`-periodic, continuous, solves
`Ṗ = A P + P Aᵀ + Q`, and is its only periodic solution. -/
@[tmio T, powerlib_foundation] theorem periodicCov_solution (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : Continuous Q) (hQper : Periodic Q T) :
    Periodic (pullbackCov (Periodic.transition A) Q) T ∧
    Continuous (pullbackCov (Periodic.transition A) Q) ∧
    (∀ t, HasDerivAt (pullbackCov (Periodic.transition A) Q)
      (A t * pullbackCov (Periodic.transition A) Q t +
        pullbackCov (Periodic.transition A) Q t * (A t)ᵀ + Q t) t) ∧
    ∀ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, HasDerivAt P (A t * P t + P t * (A t)ᵀ + Q t) t) → Periodic P T →
        P = pullbackCov (Periodic.transition A) Q := by
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  obtain ⟨q, hq⟩ := Periodic.exists_bound_of_periodic hQ hQper hT
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have hd := hasDerivAt_pullbackCov hA hQ hΦ hΦ0 hβ hK hq
  exact ⟨fun t => pullbackCov_add_period (transition_shift hA hP hT) hQper t,
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt, hd, fun P hPd hPper =>
      eq_pullbackCov_of_periodic hA hQ hΦ hΦ0 hβ hK hq hPd hT hPper⟩

/-- **The periodic covariance of a Floquet-stable system.** For a continuous `T`-periodic `A`
(`T > 0`) with Schur-stable monodromy and a continuous `T`-periodic noise intensity
`Q(s) ⪰ 0` (for instance `B Bᵀ`), the pullback covariance
`P̄(t) = ∫_{−∞}^t Φ(t, s) Q(s) Φ(t, s)ᵀ ds` is `T`-periodic, positive semidefinite, solves
`Ṗ = A P + P Aᵀ + Q`, and is its only periodic solution (`periodicCov_solution` and
`pullbackCov_posSemidef`). -/
@[tmio T, powerlib_foundation] theorem periodicCov (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : Continuous Q) (hQper : Periodic Q T)
    (hQp : ∀ s, (Q s).PosSemidef) :
    Periodic (pullbackCov (Periodic.transition A) Q) T ∧
    (∀ t, (pullbackCov (Periodic.transition A) Q t).PosSemidef) ∧
    (∀ t, HasDerivAt (pullbackCov (Periodic.transition A) Q)
      (A t * pullbackCov (Periodic.transition A) Q t +
        pullbackCov (Periodic.transition A) Q t * (A t)ᵀ + Q t) t) ∧
    ∀ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, HasDerivAt P (A t * P t + P t * (A t)ᵀ + Q t) t) → Periodic P T →
        P = pullbackCov (Periodic.transition A) Q := by
  obtain ⟨hper, -, hd, huniq⟩ := periodicCov_solution hA hP hT hρ hQ hQper
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  obtain ⟨q, hq⟩ := Periodic.exists_bound_of_periodic hQ hQper hT
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  exact ⟨hper, pullbackCov_posSemidef hA hQ hΦ hΦ0 hβ hK hq hQp, hd, huniq⟩

/-- **Every covariance converges exponentially to the periodic one.** Under the hypotheses of
`periodicCov` there are `K, β > 0` such that every solution `P` of `Ṗ = A P + P Aᵀ + Q` (any
initial covariance at any time `t₀`) satisfies
`‖P(t) − P̄(t)‖ ≤ K e^{−2β(t − t₀)} ‖P(t₀) − P̄(t₀)‖` for `t ≥ t₀`. -/
@[tmio T, powerlib_foundation] theorem periodicCov_attracts (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : Continuous Q) (hQper : Periodic Q T) :
    ∃ K β : ℝ, 0 < β ∧ ∀ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, HasDerivAt P (A t * P t + P t * (A t)ᵀ + Q t) t) → ∀ t₀ t, t₀ ≤ t →
        ‖P t - pullbackCov (Periodic.transition A) Q t‖ ≤
          K * Real.exp (-(2 * β * (t - t₀))) *
            ‖P t₀ - pullbackCov (Periodic.transition A) Q t₀‖ := by
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  obtain ⟨q, hq⟩ := Periodic.exists_bound_of_periodic hQ hQper hT
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  refine ⟨K ^ 2, β, hβ, fun P hPd t₀ t ht => ?_⟩
  have hPu := ltvCov_unique hA hQ hΦ hΦ0 hPd (t₀ := t₀) rfl
  have h := (norm_ltvCov_sub_pullbackCov_le hA hQ hΦ hΦ0 hβ hK hq (P t₀) ht).2
  rwa [← hPu] at h

end Floquet

end powerlib.Stochastic.PeriodicCov
