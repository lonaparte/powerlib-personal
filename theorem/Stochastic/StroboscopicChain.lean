import dependencies.Mathlib
import dependencies.LeanForControl
import theorem.Attributes
import theorem.Periodic.Transition
import theorem.Stochastic.WienerIntegral
import theorem.LinearAlgebra.DiscreteLyapunov

/-! # The stroboscopic chain of a periodic linear SDE

Sampling the solution of `dx = A(t) x dt + B dW` (`A` continuous and `T`-periodic) once per
period gives exactly a linear chain `x_{k+1} = M x_k + ξ_k` with the monodromy matrix
`M = Φ(T, 0)` and the innovation `ξ_k = Σ_j ∫₀ᵀ Φ(T, s) b_j dW_j(kT + s)` (a Wiener integral of
the noise kernel over the `k`-th period). For noise with Brownian second moments the innovations
are centred, uncorrelated with each other and with the initial state, and have the same second
moment `Q = ∫₀ᵀ Φ(T, s) B Q_w Bᵀ Φ(T, s)ᵀ ds` in every period; the sampled second moments obey
`P_{k+1} = M P_k Mᵀ + Q`, have lag moments `E[x_{k+j} x_kᵀ] = Mʲ P_k`, and for `ρ(M) < 1`
converge to the solution `Σ = Σ_j Mʲ Q (Mʲ)ᵀ` of the discrete Lyapunov equation.

Scope.
* States `x : ℝ → X → ℝ` (finite index type `X`), noise channels `ι`, constant input matrix
  `B`; `A` continuous and `T`-periodic, `T > 0`. The SDE is read pathwise in integral form,
  `x(t) = x(0) + ∫₀ᵗ A x + B (w(t) − w(0))` for `t ≥ 0`, along continuous noise paths, with `x`
  continuous on `[0, ∞)` (as in `theorem/Stochastic/LinearSDE.lean`, which is the
  time-invariant case). `stroboscopic_step` is pathwise and uses no probability.
* Moments: a process `W : ι → ℝ → Ω → ℝ` on a probability space with continuous paths,
  measurable and square-integrable marginals and `E[W_j(u) W_l(v)] = (Q_w)_{jl} min(u, v)` for
  `u, v ≥ 0` (independent Brownian motions: `Q_w = 1`, `Wiener.integral_mul_brownian`). Only
  second-moment properties are proved: the innovations are uncorrelated with identical second
  moments, not shown to be independent or Gaussian (Mathlib has no closure of Gaussian laws
  under the limits behind the pathwise integral, and the independence of increments over
  disjoint periods is not derived from `IsPreBrownian` here).
* The chain theorems (`crossMoment_chain_*`) are generic: any square-integrable chain
  `x_{k+1} = M x_k + ξ_k` with mutually uncorrelated innovations, uncorrelated with `x₀`.
* Generic mathematics; no model.

Source: exact discretization of linear SDEs (Åström, *Introduction to Stochastic Control
Theory*, ch. 3; Brockwell and Davis, *Time Series: Theory and Methods*, §11.3, for the vector
autoregression and its stationary covariance); the ambient (stochastic) excitation of IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §2.1, eqs. (2-12), (2-14), and §3.6.1,
eq. (3-33); the ambient mode-meter setting of the ENTSO-E/WindEurope TG on Forced Oscillations
Report (2026). The Peano–Baker state-transition matrix of LeanForControl
(`theorem/Periodic/Transition.lean`) and the pathwise Wiener integral of
`theorem/Stochastic/WienerIntegral.lean`.

Corrections.
* A stationary covariance exists only inside the stability region: for `ρ(M) ≥ 1` the Stein
  equation can still have a solution (numerically, inside a Mathieu tongue with multiplier
  `μ ≈ −1.053`), but it is not positive semidefinite and is not a covariance; the convergence
  `tendsto_stroboscopic_moment` needs `ρ(M) < 1`.

Results.
* `hasDerivAt_transition_right` — the adjoint equation `∂_s Φ(t, s) = −Φ(t, s) A(s)`;
  `continuous_transition_right`, `hasDerivAt_transition_right_mulVec`,
  `contDiff_transition_right_mulVec`, `contDiff_transition_right_mul_apply` (the noise kernel is
  `C¹`).
* `stroboNoise` (`ξ_k`), `wienerIntegral_kernel`, `stroboNoise_eq` (closed form),
  `stroboscopic_step` — **exact sampling** `x((k + 1)T) = M x(kT) + ξ_k`.
* `stroboCov` (`Q`), `stroboNoise_apply`, `measurable_stroboNoise`, `memLp_stroboNoise`,
  `integral_mul_stroboNoise` (orthogonal to anything uncorrelated with the noise),
  `integral_stroboNoise` (centred), `integral_stroboNoise_mul_self` (`E[ξ_k ξ_kᵀ] = Q`),
  `integral_stroboNoise_mul_of_ne` (`E[ξ_k ξ_mᵀ] = 0`, `k ≠ m`).
* `crossMoment` (`E[x yᵀ]`), `crossMoment_add_left`, `crossMoment_add_right`,
  `crossMoment_mulVec_left`, `crossMoment_mulVec_right`; `memLp_chain`,
  `crossMoment_chain_innov`, `crossMoment_chain_succ` (`P_{k+1} = M P_k Mᵀ + Q`),
  `crossMoment_chain_lag` (`E[x_{k+j} x_kᵀ] = Mʲ P_k`), `crossMoment_chain_eq_steinIter`,
  `tendsto_crossMoment_chain` (`P_k → Σ` for `ρ(M) < 1`), `crossMoment_chain_stationary`.
* `memLp_stroboscopic`, `stroboscopic_moment_succ`, `stroboscopic_moment_lag`,
  `tendsto_stroboscopic_moment` — the same for the sampled SDE, with `M = Φ(T, 0)` and
  `Q = stroboCov`.
-/

noncomputable section
namespace powerlib.Stochastic.Strobo

open MeasureTheory ProbabilityTheory Set Matrix Function Filter
open scoped Topology Matrix.Norms.Operator
open powerlib.Periodic (transition monodromy)
open powerlib.Stochastic.Wiener (wienerIntegral)

variable {X ι : Type*} [Fintype X] [DecidableEq X]
variable {A : ℝ → Matrix X X ℝ}

/-! ## The state-transition matrix in its second argument -/

/-- `Φ(t, z) = Φ(z, t)⁻¹`, written with `Ring.inverse`. -/
@[tmio T, powerlib_foundation] private theorem transition_eq_ringInverse (hA : Continuous A)
    (t z : ℝ) :
    IsUnit (transition A z t) ∧ transition A t z = Ring.inverse (transition A z t) := by
  obtain ⟨N, hN⟩ := (isCompact_uIcc : IsCompact (uIcc t z)).exists_bound_of_continuousOn
    hA.continuousOn
  obtain ⟨hu, h⟩ := LinearSystems.stateTransitionMatrix_inv hA (t := z) (τ := t) hN
  rw [Matrix.nonsing_inv_eq_ringInverse] at h
  exact ⟨hu, h.symm⟩

/-- **The adjoint equation**: `∂_s Φ(t, s) = −Φ(t, s) A(s)` at every `s`, for continuous `A`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_transition_right (hA : Continuous A)
    (t s : ℝ) :
    HasDerivAt (fun z => transition A t z) (-(transition A t s * A s)) s := by
  obtain ⟨hu, hs⟩ := transition_eq_ringInverse hA t s
  have hfun : (fun z => transition A t z) = fun z => Ring.inverse (transition A z t) :=
    funext fun z => (transition_eq_ringInverse hA t z).2
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt s
    (Dynamics.stm_hasDerivAt hA s t)
  have hinv : ((hu.unit⁻¹ : (Matrix X X ℝ)ˣ) : Matrix X X ℝ) = transition A t s := by
    rw [hs, ← Ring.inverse_unit hu.unit, IsUnit.unit_spec]
  have hmul : transition A s t * transition A t s = 1 := by
    rw [hs]; exact Ring.mul_inverse_cancel _ hu
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv]
  show -(transition A t s * (A s * transition A s t) * transition A t s) = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- `s ↦ Φ(t, s)` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_transition_right (hA : Continuous A) (t : ℝ) :
    Continuous fun z => transition A t z :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_transition_right hA t s).continuousAt

/-- `∂_s (Φ(t, s) v) = −Φ(t, s) A(s) v`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_transition_right_mulVec (hA : Continuous A)
    (t : ℝ) (v : X → ℝ) (s : ℝ) :
    HasDerivAt (fun z => transition A t z *ᵥ v) (-((transition A t s * A s) *ᵥ v)) s := by
  set L : Matrix X X ℝ →L[ℝ] (X → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip v) with hL
  have hL_apply : ∀ N : Matrix X X ℝ, L N = N *ᵥ v := fun N => rfl
  have h := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_transition_right hA t s)
  convert h using 1
  · funext q
    exact (hL_apply _).symm
  · exact (Matrix.neg_mulVec _ _).symm

/-- The noise kernel `s ↦ Φ(t, s) v` is `C¹`. -/
@[tmio T, powerlib_foundation] theorem contDiff_transition_right_mulVec (hA : Continuous A)
    (t : ℝ) (v : X → ℝ) : ContDiff ℝ 1 fun z => transition A t z *ᵥ v := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_transition_right_mulVec hA t v s).differentiableAt, ?_⟩
  have hd : deriv (fun z => transition A t z *ᵥ v) = fun s => -((transition A t s * A s) *ᵥ v) :=
    funext fun s => (hasDerivAt_transition_right_mulVec hA t v s).deriv
  rw [hd]
  exact (((continuous_transition_right hA t).matrix_mul hA).matrix_mulVec continuous_const).neg

/-- The entries `s ↦ (Φ(t, s) B)_{ij}` of the noise kernel are `C¹`. -/
@[tmio T, powerlib_foundation] theorem contDiff_transition_right_mul_apply (hA : Continuous A)
    (t : ℝ) (B : Matrix X ι ℝ) (i : X) (j : ι) :
    ContDiff ℝ 1 fun z => (transition A t z * B) i j := by
  have h := contDiff_pi.1 (contDiff_transition_right_mulVec hA t (Bᵀ j)) i
  have e : (fun z => (transition A t z * B) i j) = fun z => (transition A t z *ᵥ Bᵀ j) i :=
    funext fun z => by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]
  exact h

/-! ## The pathwise stroboscopic step -/

section Pathwise

variable [Fintype ι]

/-- **The stroboscopic innovation** of the `k`-th period,
`ξ_k = Σ_j ∫₀ᵀ Φ(T, s) b_j dw_j(kT + s)`: the pathwise Wiener integral of the noise kernel
`s ↦ Φ(T, s) b_j` (`b_j = Bᵀ j` the `j`-th column of `B`) against the `j`-th noise path over the
`k`-th period `[kT, (k + 1)T]`. -/
def stroboNoise (A : ℝ → Matrix X X ℝ) (B : Matrix X ι ℝ) (T : ℝ) (w : ι → ℝ → ℝ) (k : ℕ) :
    X → ℝ :=
  ∑ j, wienerIntegral (fun s => transition A T s *ᵥ Bᵀ j) (fun s => w j (k * T + s)) T

omit [DecidableEq X] in
/-- `Σ_j r_j N b_j = (N B) r`. -/
@[tmio T, powerlib_foundation] private theorem sum_smul_mulVec_col (N : Matrix X X ℝ)
    (B : Matrix X ι ℝ) (r : ι → ℝ) : ∑ j, r j • (N *ᵥ Bᵀ j) = (N * B) *ᵥ r := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The Wiener integral of the noise kernel against a path `p`:
`∫₀ᵀ Φ(T, s) v dp(s) = p(T) v − p(0) Φ(T, 0) v + ∫₀ᵀ p(s) Φ(T, s) A(s) v ds`. -/
@[tmio T, powerlib_foundation] theorem wienerIntegral_kernel (hA : Continuous A) (T : ℝ)
    (v : X → ℝ) (p : ℝ → ℝ) :
    wienerIntegral (fun s => transition A T s *ᵥ v) p T =
      p T • v - p 0 • (transition A T 0 *ᵥ v) +
        ∫ s in (0 : ℝ)..T, p s • ((transition A T s * A s) *ᵥ v) := by
  have hd : deriv (fun z => transition A T z *ᵥ v) =
      fun s => -((transition A T s * A s) *ᵥ v) :=
    funext fun s => (hasDerivAt_transition_right_mulVec hA T v s).deriv
  simp only [wienerIntegral, hd, smul_neg, intervalIntegral.integral_neg,
    LinearSystems.stateTransitionMatrix_self, Matrix.one_mulVec, sub_neg_eq_add]

/-- **Closed form of the innovation**: `ξ_k = B w(kT + T) − Φ(T, 0) B w(kT)
+ ∫₀ᵀ Φ(T, s) A(s) B w(kT + s) ds`, with `w(t) = (w_j(t))_j`. -/
@[tmio T, powerlib_foundation] theorem stroboNoise_eq (hA : Continuous A) (B : Matrix X ι ℝ)
    (T : ℝ) {w : ι → ℝ → ℝ} (hw : ∀ j, Continuous (w j)) (k : ℕ) :
    stroboNoise A B T w k =
      B *ᵥ (fun j => w j (k * T + T)) - (transition A T 0 * B) *ᵥ (fun j => w j (k * T)) +
        ∫ s in (0 : ℝ)..T, (transition A T s * A s * B) *ᵥ fun j => w j (k * T + s) := by
  unfold stroboNoise
  simp only [wienerIntegral_kernel hA, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← intervalIntegral.integral_finsetSum]
  · congr 1
    · congr 1
      · have h := sum_smul_mulVec_col 1 B fun j => w j (k * T + T)
        simpa only [Matrix.one_mulVec, Matrix.one_mul] using h
      · exact sum_smul_mulVec_col _ B _
    · congr 1
      funext s
      exact sum_smul_mulVec_col _ B _
  · intro j _
    exact (((hw j).comp (continuous_const.add continuous_id)).smul
      (((continuous_transition_right hA T).matrix_mul hA).matrix_mulVec
        continuous_const)).intervalIntegrable _ _

/-- **The stroboscopic step: exact sampling of a periodic linear SDE.** Let `A` be continuous and
`T`-periodic (`T > 0`), and let `x` be continuous on `[0, ∞)` and solve the integral form of
`dx = A(t) x dt + B dw` along continuous noise paths `w_j`,
`x(t) = x(0) + ∫₀ᵗ A(s) x(s) ds + B (w(t) − w(0))` for `t ≥ 0`. Then for every `k`,
`x((k + 1)T) = M x(kT) + ξ_k` with the monodromy matrix `M = Φ(T, 0)` and the stroboscopic
innovation `ξ_k = Σ_j ∫₀ᵀ Φ(T, s) b_j dw_j(kT + s)` (`stroboNoise`). Pathwise: no probability. -/
@[tmio T, powerlib_foundation] theorem stroboscopic_step {T : ℝ} (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ) {w : ι → ℝ → ℝ}
    (hw : ∀ j, Continuous (w j)) {x : ℝ → X → ℝ} (hx : ContinuousOn x (Ici 0))
    (hsol : ∀ t, 0 ≤ t →
      x t = x 0 + (∫ s in (0 : ℝ)..t, A s *ᵥ x s) + B *ᵥ fun j => w j t - w j 0) (k : ℕ) :
    x ((k + 1) * T) = monodromy A T 0 *ᵥ x (k * T) + stroboNoise A B T w k := by
  obtain ⟨MA, hMA⟩ := Periodic.exists_bound_of_periodic hA hP hT
  have ha : (0 : ℝ) ≤ k * T := by positivity
  have hc : ((k : ℝ) + 1) * T = k * T + T := by ring
  rw [hc]
  have hwv : Continuous fun t (j : ι) => w j t := continuous_pi fun j => hw j
  -- `y(t) = x(t) − B w(t)` is differentiable on `(0, ∞)` with `y' = A x`
  have hAx : ContinuousOn (fun s => A s *ᵥ x s) (Ici 0) :=
    (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.continuousOn.prodMk hx)
  have hy : ∀ t, 0 < t →
      HasDerivAt (fun t => x t - B *ᵥ fun j => w j t) (A t *ᵥ x t) t := by
    intro t ht
    have hint : IntervalIntegrable (fun s => A s *ᵥ x s) volume 0 t :=
      (hAx.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hI := intervalIntegral.integral_hasDerivAt_right hint
      ((hAx.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hAx.continuousAt (Ici_mem_nhds ht))
    have heq : (fun s => (x 0 - B *ᵥ fun j => w j 0) + ∫ r in (0 : ℝ)..s, A r *ᵥ x r) =ᶠ[𝓝 t]
        fun s => x s - B *ᵥ fun j => w j s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have e : (fun j => w j s - w j 0) = (fun j => w j s) - fun j => w j 0 := rfl
      rw [hsol s (le_of_lt hs), e, Matrix.mulVec_sub]
      abel
    exact (hI.const_add _).congr_of_eventuallyEq heq.symm
  -- `F(s) = Φ(c, s) y(s)` has `F'(s) = Φ(c, s) A(s) B w(s)`, `c = kT + T`
  have hF : ∀ s, 0 < s →
      HasDerivAt (fun z => transition A (k * T + T) z *ᵥ (x z - B *ᵥ fun j => w j z))
        ((transition A (k * T + T) s * A s * B) *ᵥ fun j => w j s) s := by
    intro s hs
    let Lb : Matrix X X ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun N => LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)
          map_add' := fun M N => ContinuousLinearMap.ext fun v => Matrix.add_mulVec M N v
          map_smul' := fun r M => ContinuousLinearMap.ext fun v => Matrix.smul_mulVec r M v }
    have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := Lb)
      (fun _ => hasDerivAt_transition_right hA (k * T + T) s) (fun _ => hy s hs)
    refine h.congr_deriv ?_
    show transition A (k * T + T) s *ᵥ (A s *ᵥ x s) +
      (-(transition A (k * T + T) s * A s)) *ᵥ (x s - B *ᵥ fun j => w j s) = _
    rw [Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  have hyc : ContinuousOn (fun z => x z - B *ᵥ fun j => w j z) (Ici 0) :=
    hx.sub (continuous_const.matrix_mulVec hwv).continuousOn
  have hFc : ContinuousOn (fun z => transition A (k * T + T) z *ᵥ (x z - B *ᵥ fun j => w j z))
      (Icc (k * T) (k * T + T)) :=
    (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      ((continuous_transition_right hA _).continuousOn.prodMk
        (hyc.mono fun z hz => le_trans ha hz.1))
  have hint : IntervalIntegrable
      (fun s => (transition A (k * T + T) s * A s * B) *ᵥ fun j => w j s) volume
      (k * T) (k * T + T) :=
    ((((continuous_transition_right hA _).matrix_mul hA).matrix_mul
      continuous_const).matrix_mulVec hwv).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith : (k : ℝ) * T ≤ k * T + T) hFc (fun s hs => hF s (lt_of_le_of_lt ha hs.1)) hint
  simp only [LinearSystems.stateTransitionMatrix_self, Matrix.one_mulVec] at hFTC
  -- periodicity: `Φ(kT + T, kT) = Φ(T, 0)` and the shift of the integral to `[0, T]`
  have hMon : transition A (k * T + T) (k * T) = transition A T 0 := by
    have h := Periodic.transition_add_period hA hMA (hP.nat_mul k) (s := 0) (t := T) hT.le
    rw [zero_add, add_comm T] at h
    exact h
  have hM0 : monodromy A T 0 = transition A T 0 := by rw [Periodic.monodromy, zero_add]
  have hsub : (∫ s in (k * T)..(k * T + T),
        (transition A (k * T + T) s * A s * B) *ᵥ fun j => w j s) =
      ∫ s in (0 : ℝ)..T, (transition A T s * A s * B) *ᵥ fun j => w j (k * T + s) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun s => (transition A (k * T + T) s * A s * B) *ᵥ fun j => w j s) (a := 0) (b := T)
      ((k : ℝ) * T)
    rw [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT.le] at hs
    have h1 : transition A (k * T + T) (k * T + s) = transition A T s := by
      have h' := Periodic.transition_add_period hA hMA (hP.nat_mul k) (s := s) (t := T) hs.2
      rw [add_comm T, add_comm s] at h'
      exact h'
    have h2 : A (k * T + s) = A s := by rw [add_comm]; exact (hP.nat_mul k) s
    simp only [h1, h2]
  rw [stroboNoise_eq hA B T hw k, hM0]
  rw [hsub, hMon] at hFTC
  rw [hFTC, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
  abel

end Pathwise

/-! ## Second moments of the innovations -/

section Moments

variable [Fintype ι]

/-- **The one-period noise covariance** `Q = ∫₀ᵀ Φ(T, s) B Q_w Bᵀ Φ(T, s)ᵀ ds` (entrywise), for
noise paths with second moments `E[W_j(u) W_l(v)] = (Q_w)_{jl} min(u, v)`. -/
def stroboCov (A : ℝ → Matrix X X ℝ) (B : Matrix X ι ℝ) (Qw : Matrix ι ι ℝ) (T : ℝ) :
    Matrix X X ℝ :=
  fun i l => ∫ s in (0 : ℝ)..T, (transition A T s * B * Qw * (transition A T s * B)ᵀ) i l

/-- Components of the innovation as scalar Wiener integrals of the noise increments over the
period: `(ξ_k)_i = Σ_j ∫₀ᵀ (Φ(T, s) B)_{ij} dŵ_j(s)`, `ŵ_j(s) = w_j(kT + s) − w_j(kT)`. -/
@[tmio T, powerlib_foundation] theorem stroboNoise_apply (hA : Continuous A) (B : Matrix X ι ℝ)
    (T : ℝ) {w : ι → ℝ → ℝ} (hw : ∀ j, Continuous (w j)) (k : ℕ) (i : X) :
    stroboNoise A B T w k i = ∑ j, wienerIntegral (fun s => (transition A T s * B) i j)
      (fun u => w j (k * T + u) - w j (k * T)) T := by
  unfold stroboNoise
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg := contDiff_transition_right_mulVec hA T (Bᵀ j)
  have hcont : Continuous fun u => w j (k * T + u) - w j (k * T) :=
    ((hw j).comp (continuous_const.add continuous_id)).sub continuous_const
  have e1 : (fun s => (transition A T s * B) i j) =
      fun s => (ContinuousLinearMap.proj i : (X → ℝ) →L[ℝ] ℝ) (transition A T s *ᵥ Bᵀ j) :=
    funext fun s => by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have e2 : (fun u => w j (k * T + u)) =
      fun u => (w j (k * T + u) - w j (k * T)) + w j (k * T) :=
    funext fun u => by ring
  rw [e1, Wiener.wienerIntegral_map _ hg hcont,
    ← Wiener.wienerIntegral_add_const hg hcont (w j (k * T)), ← e2]
  rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → ℝ → Ω → ℝ}
  {Qw : Matrix ι ι ℝ}

omit [Fintype ι] in
/-- `E[(W_j(p) − W_j(q))(W_l(r) − W_l(t))] = (Q_w)_{jl} (p∧r − p∧t − q∧r + q∧t)`. -/
@[tmio T, powerlib_foundation] private theorem integral_incr_mul_incr
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (j l : ι) {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∫ ω, (W j p ω - W j q ω) * (W l r ω - W l t ω) ∂P =
      Qw j l * (min p r - min p t - min q r + min q t) := by
  have e : ∀ ω, (W j p ω - W j q ω) * (W l r ω - W l t ω) =
      (W j p ω * W l r ω - W j p ω * W l t ω) - (W j q ω * W l r ω - W j q ω * W l t ω) :=
    fun ω => by ring
  simp_rw [e]
  have i1 : Integrable (fun ω => W j p ω * W l r ω) P := (hL2 j p).integrable_mul (hL2 l r)
  have i2 : Integrable (fun ω => W j p ω * W l t ω) P := (hL2 j p).integrable_mul (hL2 l t)
  have i3 : Integrable (fun ω => W j q ω * W l r ω) P := (hL2 j q).integrable_mul (hL2 l r)
  have i4 : Integrable (fun ω => W j q ω * W l t ω) P := (hL2 j q).integrable_mul (hL2 l t)
  have i12 : Integrable (fun ω => W j p ω * W l r ω - W j p ω * W l t ω) P := i1.sub i2
  have i34 : Integrable (fun ω => W j q ω * W l r ω - W j q ω * W l t ω) P := i3.sub i4
  rw [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4,
    hQ j l p r hp hr, hQ j l p t hp ht, hQ j l q r hq hr, hQ j l q t hq ht]
  ring

omit [Fintype ι] in
/-- The increments over a period after `a ≥ 0` have the same second moments:
`E[ŵ_j(u) ŵ_l(v)] = (Q_w)_{jl} min(u, v)`. -/
@[tmio T, powerlib_foundation] private theorem integral_shift_mul_shift
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    {a : ℝ} (ha : 0 ≤ a) (j l : ι) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ ω, (W j (a + u) ω - W j a ω) * (W l (a + v) ω - W l a ω) ∂P = Qw j l * min u v := by
  rw [integral_incr_mul_incr hL2 hQ j l (by linarith) ha (by linarith) ha, min_add_add_left,
    min_eq_right (by linarith : a ≤ a + u), min_eq_left (by linarith : a ≤ a + v), min_self]
  ring

omit [Fintype ι] in
/-- Increments over disjoint periods are uncorrelated. -/
@[tmio T, powerlib_foundation] private theorem integral_shift_mul_shift_of_le
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a + d ≤ b) (j l : ι) {u v : ℝ} (hu : u ∈ Icc 0 d)
    (hv : 0 ≤ v) :
    ∫ ω, (W j (a + u) ω - W j a ω) * (W l (b + v) ω - W l b ω) ∂P = 0 := by
  rw [integral_incr_mul_incr hL2 hQ j l (by linarith [hu.1]) ha (by linarith [hu.1, hu.2])
      (by linarith [hu.1, hu.2]),
    min_eq_left (by linarith [hu.2] : a + u ≤ b + v), min_eq_left (by linarith [hu.2] : a + u ≤ b),
    min_eq_left (by linarith [hu.1, hu.2] : a ≤ b + v),
    min_eq_left (by linarith [hu.1, hu.2] : a ≤ b)]
  ring

omit [Fintype ι] in
/-- Pathwise Wiener integrals of two processes whose values on `[0, t]` and `[0, s]` are
uncorrelated are uncorrelated. -/
@[tmio T, powerlib_foundation] private theorem integral_wienerIntegral_mul_eq_zero
    [IsProbabilityMeasure P] {U V : ℝ → Ω → ℝ} (hcU : ∀ ω, Continuous fun u => U u ω)
    (hmU : ∀ u, Measurable (U u)) (hL2U : ∀ u, MemLp (U u) 2 P)
    (hcV : ∀ ω, Continuous fun u => V u ω) (hmV : ∀ u, Measurable (V u))
    (hL2V : ∀ u, MemLp (V u) 2 P) {t s CU CV : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hbdU : ∀ u ∈ Ioc 0 t, ∫ ω, U u ω ^ 2 ∂P ≤ CU) (hbdV : ∀ u ∈ Ioc 0 s, ∫ ω, V u ω ^ 2 ∂P ≤ CV)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h0 : ∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 s, ∫ ω, U u ω * V v ω ∂P = 0) :
    ∫ ω, wienerIntegral f (fun u => U u ω) t * wienerIntegral g (fun v => V v ω) s ∂P = 0 := by
  have hY := Wiener.memLp_wienerIntegral hcU hmU hL2U ht hbdU f hf
  rw [Wiener.integral_mul_wienerIntegral hcV hmV hL2V hs hbdV hg hY]
  have hpath : ∀ v ∈ uIcc 0 s,
      (fun v => ∫ ω, wienerIntegral f (fun u => U u ω) t * V v ω ∂P) v = (fun _ => (0 : ℝ)) v := by
    intro v hv
    rw [uIcc_of_le hs] at hv
    have e : ∫ ω, wienerIntegral f (fun u => U u ω) t * V v ω ∂P =
        ∫ ω, V v ω * wienerIntegral f (fun u => U u ω) t ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    have hpath' : ∀ u ∈ uIcc 0 t,
        (fun u => ∫ ω, V v ω * U u ω ∂P) u = (fun _ => (0 : ℝ)) u := by
      intro u hu
      rw [uIcc_of_le ht] at hu
      show ∫ ω, V v ω * U u ω ∂P = 0
      rw [← h0 u hu v hv]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    show ∫ ω, wienerIntegral f (fun u => U u ω) t * V v ω ∂P = 0
    rw [e, Wiener.integral_mul_wienerIntegral hcU hmU hL2U ht hbdU hf (hL2V v),
      Wiener.wienerIntegral_congr f hpath']
    simp [wienerIntegral]
  rw [Wiener.wienerIntegral_congr g hpath]
  simp [wienerIntegral]

variable [IsProbabilityMeasure P]

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- The increments `ŵ_j(u) = W_j(a + u) − W_j(a)` inherit continuity, measurability and square
integrability. -/
@[tmio T, powerlib_foundation] private theorem shift_regular
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P) (a : ℝ) :
    (∀ j ω, Continuous fun u => W j (a + u) ω - W j a ω) ∧
      (∀ j u, Measurable fun ω => W j (a + u) ω - W j a ω) ∧
      (∀ j u, MemLp (fun ω => W j (a + u) ω - W j a ω) 2 P) :=
  ⟨fun j ω => ((hc j ω).comp (continuous_const.add continuous_id)).sub continuous_const,
    fun j _ => (hm j _).sub (hm j _), fun j _ => (hL2 j _).sub (hL2 j _)⟩

/-- The components of the innovations are square integrable. -/
@[tmio T, powerlib_foundation] theorem memLp_stroboNoise (hA : Continuous A) (B : Matrix X ι ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hc : ∀ j ω, Continuous fun u => W j u ω)
    (hm : ∀ j u, Measurable (W j u)) (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (k : ℕ) (i : X) :
    MemLp (fun ω => stroboNoise A B T (fun j u => W j u ω) k i) 2 P := by
  have ha : (0 : ℝ) ≤ k * T := by positivity
  obtain ⟨hcS, hmS, hL2S⟩ := shift_regular hc hm hL2 (k * T)
  have e : (fun ω => stroboNoise A B T (fun j u => W j u ω) k i) = fun ω =>
      ∑ j, wienerIntegral (fun s => (transition A T s * B) i j)
        (fun u => W j (k * T + u) ω - W j (k * T) ω) T :=
    funext fun ω => stroboNoise_apply hA B T (fun j => hc j ω) k i
  rw [e]
  exact memLp_finsetSum _ fun j _ =>
    Wiener.memLp_wienerIntegral (W := fun u ω => W j (k * T + u) ω - W j (k * T) ω) (hcS j)
      (hmS j) (hL2S j) hT
      (Wiener.sqMoment_le (W := fun j u ω => W j (k * T + u) ω - W j (k * T) ω)
        (integral_shift_mul_shift hL2 hQ ha) j T) _
      (contDiff_transition_right_mul_apply hA T B i j)

omit [IsProbabilityMeasure P] in
/-- The components of the innovations are measurable. -/
@[tmio T, powerlib_foundation] theorem measurable_stroboNoise (hA : Continuous A)
    (B : Matrix X ι ℝ) (T : ℝ) (hc : ∀ j ω, Continuous fun u => W j u ω)
    (hm : ∀ j u, Measurable (W j u)) (k : ℕ) (i : X) :
    Measurable fun ω => stroboNoise A B T (fun j u => W j u ω) k i := by
  have e : (fun ω => stroboNoise A B T (fun j u => W j u ω) k i) = fun ω =>
      ∑ j, wienerIntegral (fun s => (transition A T s * B) i j)
        (fun u => W j (k * T + u) ω - W j (k * T) ω) T :=
    funext fun ω => stroboNoise_apply hA B T (fun j => hc j ω) k i
  rw [e]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Wiener.measurable_wienerIntegral (W := fun u ω => W j (k * T + u) ω - W j (k * T) ω)
    (fun ω => ((hc j ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    (fun u => (hm j _).sub (hm j _)) (contDiff_transition_right_mul_apply hA T B i j) T

/-- **Innovations are orthogonal to the past of the noise**: if `Y` is square integrable and
uncorrelated with every `W_j(u)`, `u ≥ 0` (e.g. an initial state independent of centred noise),
then `E[Y (ξ_k)_i] = 0`. -/
@[tmio T, powerlib_foundation] theorem integral_mul_stroboNoise (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) (hc : ∀ j ω, Continuous fun u => W j u ω)
    (hm : ∀ j u, Measurable (W j u)) (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hYW : ∀ j u, 0 ≤ u → ∫ ω, Y ω * W j u ω ∂P = 0)
    (k : ℕ) (i : X) :
    ∫ ω, Y ω * stroboNoise A B T (fun j u => W j u ω) k i ∂P = 0 := by
  have ha : (0 : ℝ) ≤ k * T := by positivity
  obtain ⟨hcS, hmS, hL2S⟩ := shift_regular hc hm hL2 (k * T)
  have hmem : ∀ j, MemLp (fun ω => wienerIntegral (fun s => (transition A T s * B) i j)
      (fun u => W j (k * T + u) ω - W j (k * T) ω) T) 2 P := fun j =>
    Wiener.memLp_wienerIntegral (W := fun u ω => W j (k * T + u) ω - W j (k * T) ω) (hcS j)
      (hmS j) (hL2S j) hT
      (Wiener.sqMoment_le (W := fun j u ω => W j (k * T + u) ω - W j (k * T) ω)
        (integral_shift_mul_shift hL2 hQ ha) j T) _
      (contDiff_transition_right_mul_apply hA T B i j)
  have e : (fun ω => Y ω * stroboNoise A B T (fun j u => W j u ω) k i) = fun ω =>
      ∑ j, Y ω * wienerIntegral (fun s => (transition A T s * B) i j)
        (fun u => W j (k * T + u) ω - W j (k * T) ω) T :=
    funext fun ω => by rw [stroboNoise_apply hA B T (fun j => hc j ω) k i, Finset.mul_sum]
  rw [e, integral_finsetSum _ fun j _ => ?_]
  swap
  · exact hY.integrable_mul (hmem j)
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Wiener.integral_mul_wienerIntegral (W := fun u ω => W j (k * T + u) ω - W j (k * T) ω)
    (hcS j) (hmS j) (hL2S j) hT
    (Wiener.sqMoment_le (W := fun j u ω => W j (k * T + u) ω - W j (k * T) ω)
      (integral_shift_mul_shift hL2 hQ ha) j T) (contDiff_transition_right_mul_apply hA T B i j) hY]
  have hpath : ∀ u ∈ uIcc 0 T,
      (fun u => ∫ ω, Y ω * (W j (k * T + u) ω - W j (k * T) ω) ∂P) u = (fun _ => (0 : ℝ)) u := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    show ∫ ω, Y ω * (W j (k * T + u) ω - W j (k * T) ω) ∂P = 0
    have i1 : Integrable (fun ω => Y ω * W j (k * T + u) ω) P := hY.integrable_mul (hL2 j _)
    have i2 : Integrable (fun ω => Y ω * W j (k * T) ω) P := hY.integrable_mul (hL2 j _)
    simp_rw [mul_sub]
    rw [integral_sub i1 i2, hYW j _ (by linarith [hu.1]), hYW j _ ha, sub_zero]
  rw [Wiener.wienerIntegral_congr _ hpath]
  simp [wienerIntegral]

/-- **The innovations are centred** for centred noise. -/
@[tmio T, powerlib_foundation] theorem integral_stroboNoise (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) (hc : ∀ j ω, Continuous fun u => W j u ω)
    (hm : ∀ j u, Measurable (W j u)) (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hmean : ∀ j u, 0 ≤ u → ∫ ω, W j u ω ∂P = 0) (k : ℕ) (i : X) :
    ∫ ω, stroboNoise A B T (fun j u => W j u ω) k i ∂P = 0 := by
  have h := integral_mul_stroboNoise hA B hT hc hm hL2 hQ (memLp_const (1 : ℝ))
    (fun j u hu => by simpa using hmean j u hu) k i
  simpa using h

/-- **Covariance of one innovation**: `E[(ξ_k)_i (ξ_k)_l] = Q_il` with
`Q = ∫₀ᵀ Φ(T, s) B Q_w Bᵀ Φ(T, s)ᵀ ds` (`stroboCov`), the same for every period `k`
(Wiener isometry on the increments of the `k`-th period). -/
@[tmio T, powerlib_foundation] theorem integral_stroboNoise_mul_self (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) (hc : ∀ j ω, Continuous fun u => W j u ω)
    (hm : ∀ j u, Measurable (W j u)) (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (k : ℕ) (i l : X) :
    ∫ ω, stroboNoise A B T (fun j u => W j u ω) k i *
      stroboNoise A B T (fun j u => W j u ω) k l ∂P = stroboCov A B Qw T i l := by
  have ha : (0 : ℝ) ≤ k * T := by positivity
  obtain ⟨hcS, hmS, hL2S⟩ := shift_regular hc hm hL2 (k * T)
  have hQS := integral_shift_mul_shift hL2 hQ ha
  have hG : ∀ i j, ContDiff ℝ 1 fun s => (transition A T s * B) i j :=
    contDiff_transition_right_mul_apply hA T B
  have hmem : ∀ i j, MemLp (fun ω => wienerIntegral (fun s => (transition A T s * B) i j)
      (fun u => W j (k * T + u) ω - W j (k * T) ω) T) 2 P := fun i j =>
    Wiener.memLp_wienerIntegral (W := fun u ω => W j (k * T + u) ω - W j (k * T) ω) (hcS j)
      (hmS j) (hL2S j) hT
      (Wiener.sqMoment_le (W := fun j u ω => W j (k * T + u) ω - W j (k * T) ω) hQS j T) _
      (hG i j)
  have e : (fun ω => stroboNoise A B T (fun j u => W j u ω) k i *
      stroboNoise A B T (fun j u => W j u ω) k l) = fun ω =>
      ∑ j, ∑ j', wienerIntegral (fun s => (transition A T s * B) i j)
        (fun u => W j (k * T + u) ω - W j (k * T) ω) T *
        wienerIntegral (fun s => (transition A T s * B) l j')
        (fun u => W j' (k * T + u) ω - W j' (k * T) ω) T :=
    funext fun ω => by
      rw [stroboNoise_apply hA B T (fun j => hc j ω) k i,
        stroboNoise_apply hA B T (fun j => hc j ω) k l, Finset.sum_mul_sum]
  rw [e, integral_finsetSum _ fun j _ => ?_]
  swap
  · exact integrable_finsetSum _ fun j' _ => (hmem i j).integrable_mul (hmem l j')
  have hR : stroboCov A B Qw T i l = ∑ j, ∑ j', Qw j j' *
      ∫ s in (0 : ℝ)..T, (transition A T s * B) i j * (transition A T s * B) l j' := by
    unfold stroboCov
    have e2 : ∀ s, (transition A T s * B * Qw * (transition A T s * B)ᵀ) i l =
        ∑ j, ∑ j', Qw j j' * ((transition A T s * B) i j * (transition A T s * B) l j') := by
      intro s
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply (M := transition A T s * B) (N := Qw), Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [e2]
    rw [intervalIntegral.integral_finsetSum fun j _ => ?_]
    swap
    · exact (continuous_finsetSum _ fun j' _ => continuous_const.mul
        ((hG i j).continuous.mul (hG l j').continuous)).intervalIntegrable _ _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j' _ => ?_]
    swap
    · exact (continuous_const.mul
        ((hG i j).continuous.mul (hG l j').continuous)).intervalIntegrable _ _
    exact Finset.sum_congr rfl fun j' _ => intervalIntegral.integral_const_mul _ _
  rw [hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ => ?_]
  swap
  · exact (hmem i j).integrable_mul (hmem l j')
  refine Finset.sum_congr rfl fun j' _ => ?_
  have h := Wiener.integral_wienerIntegral_mul
    (W := fun j u ω => W j (k * T + u) ω - W j (k * T) ω) hcS hmS hL2S hQS (hG i j) (hG l j')
    j j' hT hT
  rw [min_self] at h
  exact h

/-- **Innovations of different periods are uncorrelated**: `E[(ξ_k)_i (ξ_m)_l] = 0` for
`k ≠ m` (increments over disjoint periods are uncorrelated). -/
@[tmio T, powerlib_foundation] theorem integral_stroboNoise_mul_of_ne (hA : Continuous A)
    (B : Matrix X ι ℝ) {T : ℝ} (hT : 0 ≤ T) (hc : ∀ j ω, Continuous fun u => W j u ω)
    (hm : ∀ j u, Measurable (W j u)) (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    {k m : ℕ} (hkm : k ≠ m) (i l : X) :
    ∫ ω, stroboNoise A B T (fun j u => W j u ω) k i *
      stroboNoise A B T (fun j u => W j u ω) m l ∂P = 0 := by
  -- the case `k < m`; the other follows by symmetry
  have key : ∀ k m : ℕ, k < m → ∀ i l : X, ∫ ω, stroboNoise A B T (fun j u => W j u ω) k i *
      stroboNoise A B T (fun j u => W j u ω) m l ∂P = 0 := by
    intro k m hkm i l
    have ha : (0 : ℝ) ≤ k * T := by positivity
    have hb : (0 : ℝ) ≤ m * T := by positivity
    have hab : (k : ℝ) * T + T ≤ m * T := by
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
      nlinarith
    obtain ⟨hcS, hmS, hL2S⟩ := shift_regular hc hm hL2 (k * T)
    obtain ⟨hcS', hmS', hL2S'⟩ := shift_regular hc hm hL2 (m * T)
    have hG : ∀ i j, ContDiff ℝ 1 fun s => (transition A T s * B) i j :=
      contDiff_transition_right_mul_apply hA T B
    have hmem : ∀ (a : ℝ), 0 ≤ a → ∀ i j, MemLp (fun ω => wienerIntegral
        (fun s => (transition A T s * B) i j) (fun u => W j (a + u) ω - W j a ω) T) 2 P :=
      fun a ha i j =>
        Wiener.memLp_wienerIntegral (W := fun u ω => W j (a + u) ω - W j a ω)
          ((shift_regular hc hm hL2 a).1 j) ((shift_regular hc hm hL2 a).2.1 j)
          ((shift_regular hc hm hL2 a).2.2 j) hT
          (Wiener.sqMoment_le (W := fun j u ω => W j (a + u) ω - W j a ω)
            (integral_shift_mul_shift hL2 hQ ha) j T) _ (hG i j)
    have e : (fun ω => stroboNoise A B T (fun j u => W j u ω) k i *
        stroboNoise A B T (fun j u => W j u ω) m l) = fun ω =>
        ∑ j, ∑ j', wienerIntegral (fun s => (transition A T s * B) i j)
          (fun u => W j (k * T + u) ω - W j (k * T) ω) T *
          wienerIntegral (fun s => (transition A T s * B) l j')
          (fun u => W j' (m * T + u) ω - W j' (m * T) ω) T :=
      funext fun ω => by
        rw [stroboNoise_apply hA B T (fun j => hc j ω) k i,
          stroboNoise_apply hA B T (fun j => hc j ω) m l, Finset.sum_mul_sum]
    rw [e, integral_finsetSum _ fun j _ => ?_]
    swap
    · exact integrable_finsetSum _ fun j' _ => (hmem _ ha i j).integrable_mul (hmem _ hb l j')
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_finsetSum _ fun j' _ => ?_]
    swap
    · exact (hmem _ ha i j).integrable_mul (hmem _ hb l j')
    refine Finset.sum_eq_zero fun j' _ => ?_
    exact integral_wienerIntegral_mul_eq_zero (U := fun u ω => W j (k * T + u) ω - W j (k * T) ω)
      (V := fun u ω => W j' (m * T + u) ω - W j' (m * T) ω) (hcS j) (hmS j) (hL2S j) (hcS' j')
      (hmS' j') (hL2S' j') hT hT
      (Wiener.sqMoment_le (W := fun j u ω => W j (k * T + u) ω - W j (k * T) ω)
        (integral_shift_mul_shift hL2 hQ ha) j T)
      (Wiener.sqMoment_le (W := fun j u ω => W j (m * T + u) ω - W j (m * T) ω)
        (integral_shift_mul_shift hL2 hQ hb) j' T) (hG i j) (hG l j')
      fun u hu v hv => integral_shift_mul_shift_of_le hL2 hQ ha hab j j' hu hv.1
  rcases lt_or_gt_of_ne hkm with h | h
  · exact key k m h i l
  · rw [← key m k h l i]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

end Moments

/-! ## Second moments of a linear chain with uncorrelated innovations -/

section Chain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The (uncentred) cross-moment matrix `E[x yᵀ]` of two random vectors, `(i, l) ↦ E[x_i y_l]`;
`crossMoment P x x` is the second-moment matrix of `x` (its covariance when `x` is centred). -/
def crossMoment (P : Measure Ω) (x y : Ω → X → ℝ) : Matrix X X ℝ :=
  fun i l => ∫ ω, x ω i * y ω l ∂P

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem integral_sum_mul {f : X → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ r, MemLp (f r) 2 P) (hg : MemLp g 2 P) (c : X → ℝ) :
    ∫ ω, (∑ r, c r * f r ω) * g ω ∂P = ∑ r, c r * ∫ ω, f r ω * g ω ∂P := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun r _ => ?_]
  · exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _
  · exact ((hf r).integrable_mul hg).const_mul (c r)

omit [Fintype X] [DecidableEq X] in
/-- Additivity in the first argument. -/
@[tmio T, powerlib_foundation] theorem crossMoment_add_left {u u' v : Ω → X → ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hu' : ∀ i, MemLp (fun ω => u' ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω => v ω i) 2 P) :
    crossMoment P (fun ω => u ω + u' ω) v = crossMoment P u v + crossMoment P u' v := by
  funext i l
  simp only [crossMoment, Pi.add_apply, add_mul]
  exact integral_add ((hu i).integrable_mul (hv l)) ((hu' i).integrable_mul (hv l))

omit [Fintype X] [DecidableEq X] in
/-- Additivity in the second argument. -/
@[tmio T, powerlib_foundation] theorem crossMoment_add_right {u v v' : Ω → X → ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hv : ∀ i, MemLp (fun ω => v ω i) 2 P)
    (hv' : ∀ i, MemLp (fun ω => v' ω i) 2 P) :
    crossMoment P u (fun ω => v ω + v' ω) = crossMoment P u v + crossMoment P u v' := by
  funext i l
  simp only [crossMoment, Pi.add_apply, mul_add]
  exact integral_add ((hu i).integrable_mul (hv l)) ((hu i).integrable_mul (hv' l))

omit [DecidableEq X] in
/-- `E[(M u) vᵀ] = M E[u vᵀ]`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_mulVec_left (M : Matrix X X ℝ)
    {u v : Ω → X → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω => v ω i) 2 P) :
    crossMoment P (fun ω => M *ᵥ u ω) v = M * crossMoment P u v := by
  funext i l
  simp only [crossMoment, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact integral_sum_mul hu (hv l) (M i)

omit [DecidableEq X] in
/-- `E[u (N v)ᵀ] = E[u vᵀ] Nᵀ`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_mulVec_right (N : Matrix X X ℝ)
    {u v : Ω → X → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω => v ω i) 2 P) :
    crossMoment P u (fun ω => N *ᵥ v ω) = crossMoment P u v * Nᵀ := by
  funext i l
  simp only [crossMoment, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have h := integral_sum_mul hv (hu i) (N l)
  have e1 : ∫ ω, u ω i * ∑ r, N l r * v ω r ∂P = ∫ ω, (∑ r, N l r * v ω r) * u ω i ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  rw [e1, h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

variable {M Q : Matrix X X ℝ} {x ξ : ℕ → Ω → X → ℝ}

omit [DecidableEq X] in
/-- The states of the chain are square integrable. -/
@[tmio T, powerlib_foundation] theorem memLp_chain
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P) :
    ∀ k i, MemLp (fun ω => x k ω i) 2 P := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    intro i
    have e : (fun ω => x (k + 1) ω i) = fun ω => ∑ r, M i r * x k ω r + ξ k ω i :=
      funext fun ω => by rw [hstep]; simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact (memLp_finsetSum _ fun r _ => (ih r).const_mul (M i r)).add (hξ k i)

omit [DecidableEq X] in
/-- **The state is uncorrelated with the current and future innovations**:
`E[x_k ξ_mᵀ] = 0` for `k ≤ m`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_chain_innov
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0) :
    ∀ k m, k ≤ m → crossMoment P (x k) (ξ m) = 0 := by
  have hx := memLp_chain hstep hx0 hξ
  intro k
  induction k with
  | zero => exact fun m _ => h0 m
  | succ k ih =>
    intro m hkm
    have e : x (k + 1) = fun ω => M *ᵥ x k ω + ξ k ω := funext fun ω => hstep k ω
    have hMx : ∀ i, MemLp (fun ω => (M *ᵥ x k ω) i) 2 P := by
      intro i
      have e' : (fun ω => (M *ᵥ x k ω) i) = fun ω => ∑ r, M i r * x k ω r :=
        funext fun ω => by simp [Matrix.mulVec, dotProduct]
      rw [e']
      exact memLp_finsetSum _ fun r _ => (hx k r).const_mul (M i r)
    rw [e, crossMoment_add_left hMx (hξ k) (hξ m), crossMoment_mulVec_left M (hx k) (hξ m),
      ih m (by omega), hξξ k m (by omega), Matrix.mul_zero, add_zero]

omit [DecidableEq X] in
/-- **Second-moment recursion of a linear chain** `x_{k+1} = M x_k + ξ_k` with square-integrable
innovations that are uncorrelated with each other and with `x₀`, of second moment `Q`:
`P_{k+1} = M P_k Mᵀ + Q` for `P_k = E[x_k x_kᵀ]`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_chain_succ
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0)
    (hQ : ∀ k, crossMoment P (ξ k) (ξ k) = Q) (k : ℕ) :
    crossMoment P (x (k + 1)) (x (k + 1)) = M * crossMoment P (x k) (x k) * Mᵀ + Q := by
  have hx := memLp_chain hstep hx0 hξ
  have horth := crossMoment_chain_innov hstep hx0 hξ h0 hξξ
  have e : x (k + 1) = fun ω => M *ᵥ x k ω + ξ k ω := funext fun ω => hstep k ω
  have hMx : ∀ i, MemLp (fun ω => (M *ᵥ x k ω) i) 2 P := by
    intro i
    have e' : (fun ω => (M *ᵥ x k ω) i) = fun ω => ∑ r, M i r * x k ω r :=
      funext fun ω => by simp [Matrix.mulVec, dotProduct]
    rw [e']
    exact memLp_finsetSum _ fun r _ => (hx k r).const_mul (M i r)
  have hsum : ∀ i, MemLp (fun ω => (M *ᵥ x k ω + ξ k ω) i) 2 P := fun i => (hMx i).add (hξ k i)
  -- `E[ξ_k x_kᵀ] = (E[x_k ξ_kᵀ])ᵀ = 0`
  have hξx : crossMoment P (ξ k) (x k) = 0 := by
    have h := horth k k le_rfl
    funext i l
    have := congrFun (congrFun h l) i
    simp only [crossMoment, Matrix.zero_apply] at this ⊢
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  rw [e, crossMoment_add_left hMx (hξ k) hsum, crossMoment_add_right hMx hMx (hξ k),
    crossMoment_add_right (hξ k) hMx (hξ k), crossMoment_mulVec_left M (hx k) hMx,
    crossMoment_mulVec_right M (hx k) (hx k), crossMoment_mulVec_left M (hx k) (hξ k),
    crossMoment_mulVec_right M (hξ k) (hx k), horth k k le_rfl, hξx, hQ k]
  simp [Matrix.mul_assoc]

/-- **Lagged moments**: `E[x_{k+j} x_kᵀ] = Mʲ E[x_k x_kᵀ]`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_chain_lag
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0) (k j : ℕ) :
    crossMoment P (x (k + j)) (x k) = M ^ j * crossMoment P (x k) (x k) := by
  have hx := memLp_chain hstep hx0 hξ
  have horth := crossMoment_chain_innov hstep hx0 hξ h0 hξξ
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x (k + (j + 1)) = fun ω => M *ᵥ x (k + j) ω + ξ (k + j) ω :=
      funext fun ω => hstep (k + j) ω
    have hMx : ∀ i, MemLp (fun ω => (M *ᵥ x (k + j) ω) i) 2 P := by
      intro i
      have e' : (fun ω => (M *ᵥ x (k + j) ω) i) = fun ω => ∑ r, M i r * x (k + j) ω r :=
        funext fun ω => by simp [Matrix.mulVec, dotProduct]
      rw [e']
      exact memLp_finsetSum _ fun r _ => (hx (k + j) r).const_mul (M i r)
    have hξx : crossMoment P (ξ (k + j)) (x k) = 0 := by
      have h := horth k (k + j) (by omega)
      funext i l
      have := congrFun (congrFun h l) i
      simp only [crossMoment, Matrix.zero_apply] at this ⊢
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    rw [e, crossMoment_add_left hMx (hξ (k + j)) (hx k),
      crossMoment_mulVec_left M (hx (k + j)) (hx k), ih, hξx, add_zero, pow_succ',
      Matrix.mul_assoc]

/-- The second moments solve the Stein recursion: `E[x_k x_kᵀ] = steinIter M Q P₀ k`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_chain_eq_steinIter
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0)
    (hQ : ∀ k, crossMoment P (ξ k) (ξ k) = Q) (k : ℕ) :
    crossMoment P (x k) (x k) = LinearAlgebra.steinIter M Q (crossMoment P (x 0) (x 0)) k :=
  LinearAlgebra.eq_steinIter (P := fun k => crossMoment P (x k) (x k))
    (crossMoment_chain_succ hstep hx0 hξ h0 hξξ hQ) k

/-- **Convergence to the stationary second moment**: for `ρ(M) < 1`,
`E[x_k x_kᵀ] → Σ = Σ_j Mʲ Q (Mʲ)ᵀ` (`LinearAlgebra.statCov`), from every initial law. -/
@[tmio T, powerlib_foundation] theorem tendsto_crossMoment_chain
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1)
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0)
    (hQ : ∀ k, crossMoment P (ξ k) (ξ k) = Q) :
    Tendsto (fun k => crossMoment P (x k) (x k)) atTop (𝓝 (LinearAlgebra.statCov M Q)) := by
  have e : (fun k => crossMoment P (x k) (x k)) =
      LinearAlgebra.steinIter M Q (crossMoment P (x 0) (x 0)) :=
    funext (crossMoment_chain_eq_steinIter hstep hx0 hξ h0 hξξ hQ)
  rw [e]
  exact LinearAlgebra.tendsto_steinIter hM Q _

/-- **Stationarity**: started from `E[x₀ x₀ᵀ] = Σ`, the chain keeps `E[x_k x_kᵀ] = Σ`. -/
@[tmio T, powerlib_foundation] theorem crossMoment_chain_stationary
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1)
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0)
    (hQ : ∀ k, crossMoment P (ξ k) (ξ k) = Q)
    (hstat : crossMoment P (x 0) (x 0) = LinearAlgebra.statCov M Q) (k : ℕ) :
    crossMoment P (x k) (x k) = LinearAlgebra.statCov M Q := by
  induction k with
  | zero => exact hstat
  | succ k ih =>
    rw [crossMoment_chain_succ hstep hx0 hξ h0 hξξ hQ k, ih]
    exact LinearAlgebra.statCov_stein hM Q

end Chain

/-! ## The stroboscopic chain of a periodic linear SDE -/

section Stroboscopic

variable [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ι → ℝ → Ω → ℝ} {Qw : Matrix ι ι ℝ} {T : ℝ}
  {x : ℝ → Ω → X → ℝ}

/-- The hypotheses of the generic chain theorems, for the stroboscopic samples
`x_k = x(kT)` and the innovations `ξ_k` of a periodic linear SDE. -/
@[tmio T, powerlib_foundation] private theorem strobo_chain_hyps (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) :
    (∀ (k : ℕ) ω, x ((k + 1 : ℕ) * T) ω =
      monodromy A T 0 *ᵥ x (k * T) ω + stroboNoise A B T (fun j u => W j u ω) k) ∧
    (∀ i, MemLp (fun ω => x ((0 : ℕ) * T) ω i) 2 P) ∧
    (∀ k i, MemLp (fun ω => stroboNoise A B T (fun j u => W j u ω) k i) 2 P) ∧
    (∀ m, crossMoment P (fun ω => x ((0 : ℕ) * T) ω)
      (fun ω => stroboNoise A B T (fun j u => W j u ω) m) = 0) ∧
    (∀ k m, k ≠ m → crossMoment P (fun ω => stroboNoise A B T (fun j u => W j u ω) k)
      (fun ω => stroboNoise A B T (fun j u => W j u ω) m) = 0) ∧
    (∀ k, crossMoment P (fun ω => stroboNoise A B T (fun j u => W j u ω) k)
      (fun ω => stroboNoise A B T (fun j u => W j u ω) k) = stroboCov A B Qw T) := by
  refine ⟨fun k ω => ?_, fun i => ?_, memLp_stroboNoise hA B hT.le hc hm hL2 hQ,
    fun m => ?_, fun k m hkm => ?_, fun k => ?_⟩
  · rw [Nat.cast_succ]
    exact stroboscopic_step hA hP hT B (fun j => hc j ω) (hxc ω) (hsol ω) k
  · simpa only [Nat.cast_zero, zero_mul] using hx0 i
  · funext i l
    simp only [crossMoment, Nat.cast_zero, zero_mul, Matrix.zero_apply]
    exact integral_mul_stroboNoise hA B hT.le hc hm hL2 hQ (hx0 i) (hx0W i) m l
  · funext i l
    exact integral_stroboNoise_mul_of_ne hA B hT.le hc hm hL2 hQ hkm i l
  · funext i l
    exact integral_stroboNoise_mul_self hA B hT.le hc hm hL2 hQ k i l

/-- The stroboscopic samples `x(kT)` of the solution are square integrable (hypotheses of
`stroboscopic_moment_succ`). -/
@[tmio T, powerlib_foundation] theorem memLp_stroboscopic (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) (k : ℕ) (i : X) :
    MemLp (fun ω => x (k * T) ω i) 2 P := by
  obtain ⟨h1, h2, h3, -, -, -⟩ :=
    strobo_chain_hyps (Qw := Qw) hA hP hT B hc hm hL2 hQ hxc hsol hx0 hx0W
  exact memLp_chain (x := fun (k : ℕ) ω => x (k * T) ω) h1 h2 h3 k i

/-- **Second moments of the stroboscopic chain.** Let `x` solve the periodic linear SDE
`dx = A(t) x dt + B dW` pathwise (`stroboscopic_step`) along noise processes `W_j` with
continuous paths and Brownian second moments `E[W_j(u) W_l(v)] = (Q_w)_{jl} min(u, v)`, from a
square-integrable initial state uncorrelated with the noise. Then the sampled second moments
`P_k = E[x(kT) x(kT)ᵀ]` obey `P_{k+1} = M P_k Mᵀ + Q` with the monodromy matrix `M = Φ(T, 0)`
and the one-period noise covariance `Q` (`stroboCov`). -/
@[tmio T, powerlib_foundation] theorem stroboscopic_moment_succ (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) (k : ℕ) :
    crossMoment P (fun ω => x ((k + 1 : ℕ) * T) ω) (fun ω => x ((k + 1 : ℕ) * T) ω) =
      monodromy A T 0 * crossMoment P (fun ω => x (k * T) ω) (fun ω => x (k * T) ω) *
        (monodromy A T 0)ᵀ + stroboCov A B Qw T := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    strobo_chain_hyps hA hP hT B hc hm hL2 hQ hxc hsol hx0 hx0W
  exact crossMoment_chain_succ (x := fun (k : ℕ) ω => x (k * T) ω) h1 h2 h3 h4 h5 h6 k

/-- **Lagged moments of the stroboscopic chain**: `E[x((k + j)T) x(kT)ᵀ] = Mʲ E[x(kT) x(kT)ᵀ]`
(hypotheses of `stroboscopic_moment_succ`). -/
@[tmio T, powerlib_foundation] theorem stroboscopic_moment_lag (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) (k j : ℕ) :
    crossMoment P (fun ω => x ((k + j : ℕ) * T) ω) (fun ω => x (k * T) ω) =
      monodromy A T 0 ^ j * crossMoment P (fun ω => x (k * T) ω) (fun ω => x (k * T) ω) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    strobo_chain_hyps (Qw := Qw) hA hP hT B hc hm hL2 hQ hxc hsol hx0 hx0W
  exact crossMoment_chain_lag (x := fun (k : ℕ) ω => x (k * T) ω) h1 h2 h3 h4 h5 k j

/-- **The stationary covariance of the stroboscopic chain.** Under the hypotheses of
`stroboscopic_moment_succ` and `ρ(M) < 1` (all Floquet multipliers inside the unit circle), the
sampled second moments converge, from every admissible initial state, to the solution
`Σ = Σ_j Mʲ Q (Mʲ)ᵀ` of the discrete Lyapunov equation `Σ = M Σ Mᵀ + Q`
(`LinearAlgebra.statCov`). -/
@[tmio T, powerlib_foundation] theorem tendsto_stroboscopic_moment (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) (B : Matrix X ι ℝ)
    (hM : spectralRadius ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) :
    Tendsto (fun k : ℕ => crossMoment P (fun ω => x (k * T) ω) (fun ω => x (k * T) ω)) atTop
      (𝓝 (LinearAlgebra.statCov (monodromy A T 0) (stroboCov A B Qw T))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    strobo_chain_hyps hA hP hT B hc hm hL2 hQ hxc hsol hx0 hx0W
  exact tendsto_crossMoment_chain (x := fun (k : ℕ) ω => x (k * T) ω) hM h1 h2 h3 h4 h5 h6

end Stroboscopic

end Strobo
end powerlib.Stochastic
