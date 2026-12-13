import theorem.Stochastic.PeriodicSDE

/-! # The cyclic signature of a pumped oscillator in ambient data

With only ambient (noise-driven) records and no visible pump, a periodically varying system is
told from a time-invariant one by second-order statistics: a nonzero cyclic component of an
autocovariance at a nonzero frequency certifies time variation
(`Stochastic.PeriodicSDE.tendsto_cyclicMean_sdeSol`: an LTI response has none). This module
gives the converse under explicit conditions, the counterexamples that bound it, and the sampled
version.

Detection. For the pumped oscillator `ẍ + d ẋ + k(t) x = noise`, state matrix
`A(t) = [[0, 1], [−k(t), −d]]` (`pumpedA`), noise in the speed equation only
(`B Q Bᵀ = diag(0, σ²)`, `σ ≠ 0`) and Schur-stable monodromy: if the pump `k` is continuous,
`T`-periodic and not constant, then the angle variance `P̄₁₁(t)` of the periodic regime is not
constant (`d ≠ 0`), and neither is the speed variance `P̄₂₂(t)` when `k` never vanishes; hence
some harmonic `m ≠ 0` carries a nonzero Fourier coefficient, and the cyclic mean at `α = 2πm/T`
of the actual variance `Var x₁(s)` (resp. `Var x₂(s)`) from any deterministic initial state
converges to it (`cyclic_signature_angle`, `cyclic_signature_speed`). The proof is exact, not
perturbative: a constant `P₁₁` forces `ṗ₁₁ = p₁₂ + p₂₁ = 0`, hence `p₂₂ = k p₁₁`, and the
periodic solution of `ṗ₂₂ = −2d p₂₂ + σ²` is `σ²/(2d)`, so `k = σ²/(2d p₁₁)` is constant; a
constant `P₂₂` makes `k (p₁₂ + p₂₁)` constant, Rolle's theorem on the periodic `p₁₁` makes it `0`,
and the same chain follows. To first order in the pump depth (`k = k₀(1 + ε cos Ωt)`,
`T = 2π/Ω`) the `Ω`-component of the angle variance is `ε a/2 + O(ε²)` with
`a = −2s(iΩ + 2d)/(4dk₀ − 3dΩ² + iΩ(4k₀ + 2d² − Ω²))`, `s = σ²/(2d)`; this expansion is proved in
`CyclicFirstOrder.angleVar_first_harmonic` (uniform in small `ε`:
`CyclicFirstOrder.angleVar_first_harmonic_uniform`).

Counterexamples. A time-varying `A` need not leave a visible signature:
* pump on an unobservable part, `A(t) = [[−a, 0], [c(t), −b(t)]]`, output `y = x₁`: the periodic
  lag-`τ` autocovariance of `y` is `e^{−aτ} (B Q Bᵀ)₁₁/(2a)` at every time, so every cyclic
  component at `α ≠ 0` vanishes (`unobservable_pump`, `unobservable_pump_stationary`);
* rotating frame `A(t) = −a I + b(t) J` with isotropic noise: the zero-lag covariance is the
  constant `(σ²/(2a)) I`, so variance-based (zero-lag) tests see nothing
  (`rotA_const_solution`, `rotation_zeroLag_stationary`); its lag-`τ` autocovariance
  `e^{−aτ}(σ²/(2a)) cos ∫_t^{t+τ} b` does vary with `t` (`CyclicFirstOrder.rotation_lag_autoCov`).
The test "cyclic component `≠ 0` ⇒ time-varying" is therefore sound, and complete only under
conditions such as those of the detection theorems.

Sampling. Within-period sampling `t_m = t₀ + m T/N` keeps the cyclic structure: the discrete
cyclic means of the sampled autocovariance converge to the discrete Fourier sums of `R` over one
period (`tendsto_cyclicMeanSeq_sampled`). Stroboscopic sampling (`N = 1`) removes it: the sampled
sequence is asymptotically wide-sense stationary with lag-`τ` covariance `R(t₀ + τ, t₀)` and no
cyclic component (`tendsto_cyclicMeanSeq_strobe`); its covariance obeys the Stein
equation `Stochastic.PeriodicCov.pullbackCov_strobe` of the stroboscopic VAR(1) chain.

Scope.
* Linear models only; `T > 0`; Schur-stable monodromy (spectral radius of the complexified
  `Periodic.monodromy` `< 1`) where a periodic regime is used; deterministic initial state; noise
  as in `theorem/Stochastic/PeriodicSDE.lean`; exact second-order statistics (expectations), not
  their estimates from one finite record.
* Generic mathematics of the second-order damped oscillator and of two-state triangular and
  rotating systems; no engineering model is imported.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1, eq. (2-1) and §3.6
(ambient-data methods); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026)
(separating forced, natural and parametric oscillations in records); W. A. Gardner,
*Cyclostationarity in Communications and Signal Processing*, IEEE Press (1994); H. L. Hurd,
A. Miamee, *Periodically Correlated Random Sequences*, Wiley (2007) (sampled version); S.
Bittanti, P. Colaneri, *Periodic Systems: Filtering and Control*, Springer (2009).

Results.
* `eq_zero_of_periodic` — a periodic solution of `u̇ = −c u` (`c ≠ 0`) vanishes.
* `pump_const_of_p11_const`, `pump_const_of_p22_const` (scalar entry equations),
  `pump_const_of_angleVar_const`, `pump_const_of_speedVar_const` (matrix form).
* `cyclic_signature_angle`, `cyclic_signature_speed` — the detection theorems.
* `autoCov_lag_zero` — at lag `0` the autocovariance is the pullback covariance.
* `transition_triA`, `unobservable_pump`, `unobservable_pump_stationary` — the unobservable pump.
* `rotA_const_solution`, `rotation_zeroLag_stationary` — the rotating frame (`continuous_rotA`:
  its coefficient is continuous).
* `tendsto_cyclicMeanSeq_sampled`, `tendsto_cyclicMeanSeq_strobe` — sampled statistics.

Corrections.
* "A time-varying `A` gives a cyclostationary output with nonzero cyclic components": false in
  general — `unobservable_pump_stationary` (output exactly stationary in the periodic regime) and
  `rotation_zeroLag_stationary` (zero-lag statistics constant). The detection direction holds
  under the conditions of `cyclic_signature_angle` / `cyclic_signature_speed`.
* "`R^{±Ω}(0) ≠ 0` for `ε ≠ 0`": what is proved for every pump depth is a nonzero component at
  some harmonic `m ≠ 0`; the first harmonic itself is `ε a/2 + O(ε²)` uniformly for small `ε`
  (`CyclicFirstOrder.angleVar_first_harmonic_uniform`), hence nonzero for small `ε ≠ 0` when
  `a ≠ 0`; it is not proved nonzero for all `ε`.
* Stroboscopic (once-per-period) sampling cannot reveal a parametric pump through cyclic
  statistics (`tendsto_cyclicMeanSeq_strobe`); within-period sampling (`N ≥ 2`) is necessary.
-/

noncomputable section
namespace powerlib.ParametricResonance.CyclicSignature

open MeasureTheory ProbabilityTheory Set Filter Matrix Function powerlib.LinearAlgebra
open powerlib.Stochastic powerlib.Stochastic.PeriodicCov powerlib.Stochastic.PeriodicSDE
open scoped Topology Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

/-! ## Scalar facts -/

/-- `u̇ = −c u` keeps `u(t) e^{ct}` constant. -/
@[tmio T, powerlib_foundation] private theorem mul_exp_eq {u : ℝ → ℝ} {c : ℝ}
    (hu : ∀ t, HasDerivAt u (-(c * u t)) t) (t s : ℝ) :
    u t * Real.exp (c * t) = u s * Real.exp (c * s) := by
  have hd : ∀ t, HasDerivAt (fun t => u t * Real.exp (c * t)) 0 t := by
    intro t
    have h1 := (hu t).mul (((hasDerivAt_id' t).const_mul c).exp)
    convert h1 using 1
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-- **A periodic solution of `u̇ = −c u` vanishes** for `c ≠ 0` and a period `T ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem eq_zero_of_periodic {u : ℝ → ℝ} {c T : ℝ} (hc : c ≠ 0)
    (hT : T ≠ 0) (hu : ∀ t, HasDerivAt u (-(c * u t)) t) (hper : Periodic u T) (t : ℝ) :
    u t = 0 := by
  have h0 : u 0 = 0 := by
    have hT' := mul_exp_eq hu T 0
    rw [hper.eq, mul_zero, Real.exp_zero, mul_one] at hT'
    have hne : Real.exp (c * T) ≠ 1 := fun h =>
      mul_ne_zero hc hT (Real.exp_eq_one_iff _ |>.1 h)
    have h2 : u 0 * (Real.exp (c * T) - 1) = 0 := by rw [mul_sub, hT', mul_one, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hne
  have h1 := mul_exp_eq hu t 0
  rw [h0, zero_mul] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact h
  · exact absurd h (Real.exp_pos _).ne'

/-! ## The pumped oscillator: constant variances force a constant pump -/

section Detection

variable {k : ℝ → ℝ} {d σ T : ℝ}

/-- The pumped damped oscillator `ẍ + d ẋ + k(t) x = noise` in state form,
`A(t) = [[0, 1], [−k(t), −d]]`. -/
def pumpedA (k : ℝ → ℝ) (d : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -k t, -d]

/-- Entries of a differentiable matrix function. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_entry {m : ℕ}
    {P : ℝ → Matrix (Fin m) (Fin m) ℝ} {P' : Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (h : HasDerivAt P P' t) (i j : Fin m) : HasDerivAt (fun t => P t i j) (P' i j) t := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact L.hasFDerivAt.comp_hasDerivAt t h

/-- **Scalar form, angle variance.** Let `p₁₁, e, p₂₂` satisfy the entry equations of
`Ṗ = A P + P Aᵀ + diag(0, σ²)` for `A = [[0, 1], [−k, −d]]` (`e = p₁₂ + p₂₁`):
`ṗ₁₁ = e`, `ė = 2p₂₂ − 2k p₁₁ − d e`, `ṗ₂₂ = −k e − 2d p₂₂ + σ²`. If `p₂₂` is `T`-periodic
(`T ≠ 0`), `d ≠ 0`, `σ ≠ 0` and `p₁₁` is constant, then `k` is constant. -/
@[tmio T, powerlib_foundation] theorem pump_const_of_p11_const {p11 e p22 : ℝ → ℝ} (hd : d ≠ 0)
    (hσ : σ ≠ 0) (hT : T ≠ 0) (h11 : ∀ t, HasDerivAt p11 (e t) t)
    (he : ∀ t, HasDerivAt e (2 * p22 t - 2 * k t * p11 t - d * e t) t)
    (h22 : ∀ t, HasDerivAt p22 (-(k t * e t) - 2 * d * p22 t + σ ^ 2) t)
    (hper : Periodic p22 T) (hc : ∀ t, p11 t = p11 0) (t : ℝ) : k t = k 0 := by
  have hp11 : p11 = fun _ => p11 0 := funext hc
  have he0 : ∀ t, e t = 0 := fun t => by
    have h := h11 t
    rw [hp11] at h
    exact h.unique (hasDerivAt_const t _)
  have hee : e = fun _ => 0 := funext he0
  have h22k : ∀ t, p22 t = k t * p11 0 := fun t => by
    have h := he t
    rw [hee] at h
    have := (hasDerivAt_const t (0 : ℝ)).unique h
    rw [hc t] at this
    linarith
  set u : ℝ → ℝ := fun t => p22 t - σ ^ 2 / (2 * d) with hu
  have hud : ∀ t, HasDerivAt u (-(2 * d * u t)) t := fun t => by
    have h := (h22 t).sub_const (σ ^ 2 / (2 * d))
    convert h using 1
    rw [he0 t, hu]
    field_simp
    ring
  have hu0 : ∀ t, p22 t = σ ^ 2 / (2 * d) := fun t => by
    have := eq_zero_of_periodic (mul_ne_zero two_ne_zero hd) hT hud
      (fun t => by simp only [hu, hper t]) t
    simp only [hu] at this
    linarith
  have hs : σ ^ 2 / (2 * d) ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hd)
  have h1 : ∀ t, k t * p11 0 = σ ^ 2 / (2 * d) := fun t => by rw [← h22k, hu0]
  have hp : p11 0 ≠ 0 := fun h => hs (by rw [← h1 0, h, mul_zero])
  have := h1 t
  rw [← h1 0] at this
  exact mul_right_cancel₀ hp this

/-- **Scalar form, speed variance.** Same entry equations; if `p₁₁` is `T`-periodic (`T > 0`),
`σ ≠ 0`, `k` never vanishes and `p₂₂` is constant, then `k` is constant (any damping `d`). -/
@[tmio T, powerlib_foundation] theorem pump_const_of_p22_const {p11 e p22 : ℝ → ℝ}
    (hσ : σ ≠ 0) (hT : 0 < T) (hk0 : ∀ t, k t ≠ 0) (h11 : ∀ t, HasDerivAt p11 (e t) t)
    (he : ∀ t, HasDerivAt e (2 * p22 t - 2 * k t * p11 t - d * e t) t)
    (h22 : ∀ t, HasDerivAt p22 (-(k t * e t) - 2 * d * p22 t + σ ^ 2) t)
    (hper : Periodic p11 T) (hc : ∀ t, p22 t = p22 0) (t : ℝ) : k t = k 0 := by
  have hp22 : p22 = fun _ => p22 0 := funext hc
  have hke : ∀ t, k t * e t = σ ^ 2 - 2 * d * p22 0 := fun t => by
    have h := h22 t
    rw [hp22] at h
    have := (hasDerivAt_const t (p22 0)).unique h
    linarith
  obtain ⟨t₀, -, ht₀⟩ := exists_hasDerivAt_eq_zero hT
    (fun x _ => (h11 x).continuousAt.continuousWithinAt) (by rw [hper.eq]) fun x _ => h11 x
  have hκ : σ ^ 2 - 2 * d * p22 0 = 0 := by rw [← hke t₀, ht₀, mul_zero]
  have he0 : ∀ t, e t = 0 := fun t => by
    have := hke t
    rw [hκ] at this
    exact (mul_eq_zero.1 this).resolve_left (hk0 t)
  have hc11 : ∀ t, p11 t = p11 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (h11 t).differentiableAt)
      (fun t => by rw [(h11 t).deriv, he0 t]) t 0
  have hee : e = fun _ => 0 := funext he0
  have hkp : ∀ t, p22 0 = k t * p11 0 := fun t => by
    have h := he t
    rw [hee] at h
    have := (hasDerivAt_const t (0 : ℝ)).unique h
    rw [hc11 t, hc t] at this
    linarith
  have hs : p22 0 ≠ 0 := fun h => by
    rw [h, mul_zero, sub_zero] at hκ
    exact hσ (pow_eq_zero_iff two_ne_zero |>.1 hκ)
  have hp : p11 0 ≠ 0 := fun h => hs (by rw [hkp 0, h, mul_zero])
  have := hkp t
  rw [hkp 0] at this
  exact (mul_right_cancel₀ hp this).symm

/-- The entry equations of `Ṗ = A P + P Aᵀ + diag(0, σ²)` for the pumped oscillator. -/
@[tmio T, powerlib_foundation] private theorem entry_odes {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hPd : ∀ t, HasDerivAt P (pumpedA k d t * P t + P t * (pumpedA k d t)ᵀ + !![0, 0; 0, σ ^ 2]) t)
    (t : ℝ) :
    HasDerivAt (fun t => P t 0 0) (P t 0 1 + P t 1 0) t ∧
    HasDerivAt (fun t => P t 0 1 + P t 1 0)
      (2 * P t 1 1 - 2 * k t * P t 0 0 - d * (P t 0 1 + P t 1 0)) t ∧
    HasDerivAt (fun t => P t 1 1) (-(k t * (P t 0 1 + P t 1 0)) - 2 * d * P t 1 1 + σ ^ 2) t := by
  refine ⟨?_, ?_, ?_⟩
  · convert hasDerivAt_entry (hPd t) 0 0 using 1
    simp [pumpedA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring
  · convert (hasDerivAt_entry (hPd t) 0 1).add (hasDerivAt_entry (hPd t) 1 0) using 1
    simp [pumpedA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring
  · convert hasDerivAt_entry (hPd t) 1 1 using 1
    simp [pumpedA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring

/-- **Detection theorem, angle variance.** If a `T`-periodic solution `P` (`T ≠ 0`) of
`Ṗ = A P + P Aᵀ + diag(0, σ²)`, `A(t) = [[0, 1], [−k(t), −d]]`, `d ≠ 0`, `σ ≠ 0`, has a constant
`(1, 1)` entry, then the pump `k` is constant. -/
@[tmio T, powerlib_foundation] theorem pump_const_of_angleVar_const (hd : d ≠ 0) (hσ : σ ≠ 0)
    (hT : T ≠ 0) {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hPd : ∀ t, HasDerivAt P (pumpedA k d t * P t + P t * (pumpedA k d t)ᵀ + !![0, 0; 0, σ ^ 2]) t)
    (hper : Periodic P T) (hc : ∀ t, P t 0 0 = P 0 0 0) (t : ℝ) : k t = k 0 :=
  pump_const_of_p11_const hd hσ hT (fun t => (entry_odes hPd t).1) (fun t => (entry_odes hPd t).2.1)
    (fun t => (entry_odes hPd t).2.2) (fun t => by simp only [hper t]) hc t

/-- **Detection theorem, speed variance.** Same setting with `T > 0`, any damping `d`, and a
pump that never vanishes: a constant `(2, 2)` entry forces a constant pump. -/
@[tmio T, powerlib_foundation] theorem pump_const_of_speedVar_const (hσ : σ ≠ 0) (hT : 0 < T)
    (hk0 : ∀ t, k t ≠ 0) {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hPd : ∀ t, HasDerivAt P (pumpedA k d t * P t + P t * (pumpedA k d t)ᵀ + !![0, 0; 0, σ ^ 2]) t)
    (hper : Periodic P T) (hc : ∀ t, P t 1 1 = P 0 1 1) (t : ℝ) : k t = k 0 :=
  pump_const_of_p22_const hσ hT hk0 (fun t => (entry_odes hPd t).1)
    (fun t => (entry_odes hPd t).2.1) (fun t => (entry_odes hPd t).2.2)
    (fun t => by simp only [hper t]) hc t

@[tmio T, powerlib_foundation] private theorem continuous_pumpedA (hk : Continuous k) :
    Continuous (pumpedA k d) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [pumpedA] <;> fun_prop

@[tmio T, powerlib_foundation] private theorem periodic_pumpedA (hkT : Periodic k T) :
    Periodic (pumpedA k d) T := fun t => by simp only [pumpedA, hkT t]

end Detection

/-! ## Periodic regime of a stable periodic system (common facts) -/

section Regime

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- For continuous `T`-periodic `A` with Schur-stable monodromy and a constant intensity `K₀`, the
pullback covariance is `T`-periodic, continuous and solves `Ṗ = A P + P Aᵀ + K₀`. -/
@[tmio T, powerlib_foundation] private theorem regime (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (K₀ : Matrix (Fin n) (Fin n) ℝ) :
    Periodic (pullbackCov (Periodic.transition A) (fun _ => K₀)) T ∧
    Continuous (pullbackCov (Periodic.transition A) (fun _ => K₀)) ∧
    ∀ t, HasDerivAt (pullbackCov (Periodic.transition A) (fun _ => K₀))
      (A t * pullbackCov (Periodic.transition A) (fun _ => K₀) t +
        pullbackCov (Periodic.transition A) (fun _ => K₀) t * (A t)ᵀ + K₀) t := by
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have hd := hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖K₀‖)
    (fun _ => le_rfl)
  exact ⟨fun t => pullbackCov_add_period (transition_shift hA hP hT) (fun _ => rfl) t,
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt, hd⟩

/-- At lag `0` the periodic autocovariance is the pullback covariance itself. -/
@[tmio T, powerlib_foundation] theorem autoCov_lag_zero (K₀ : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    autoCov (Periodic.transition A) K₀ 0 i j =
      fun t => pullbackCov (Periodic.transition A) (fun _ => K₀) t i j := funext fun t => by
  simp [autoCov, LinearSystems.stateTransitionMatrix_self]

/-- A constant periodic autocovariance has vanishing cyclic components: if the cyclic means of
`c` converge to the Fourier coefficients of a continuous `T`-periodic constant `R` on the
harmonic grid and to `0` off it, all cyclic means at `α ≠ 0` tend to `0`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_cyclicMean_of_const (hT : 0 < T)
    {R c : ℝ → ℝ} (hRc : Continuous R) (hRp : Periodic R T) (hconst : ∀ t, R t = R 0)
    (h4 : ∀ m : ℤ, Tendsto (Cyclo.cyclicMean c (2 * Real.pi * m / T)) atTop
      (𝓝 (SpecialFunctions.PeriodicWaves.coeff hT R m)))
    (h5 : ∀ α : ℝ, (∀ m : ℤ, α ≠ 2 * Real.pi * m / T) →
      Tendsto (Cyclo.cyclicMean c α) atTop (𝓝 0)) (α : ℝ) (hα : α ≠ 0) :
    Tendsto (Cyclo.cyclicMean c α) atTop (𝓝 0) := by
  by_cases hg : ∃ m : ℤ, α = 2 * Real.pi * m / T
  · obtain ⟨m, rfl⟩ := hg
    have h2 := Cyclo.tendsto_cyclicMean_harmonic hT hRc hRp m
    have h3 := (Cyclo.const_iff_tendsto_cyclicMean hT hRc hRp).1 hconst _ hα
    rw [← tendsto_nhds_unique h2 h3]
    exact h4 m
  · push Not at hg
    exact h5 α hg

end Regime

/-! ## The cyclic signature of the pumped oscillator -/

section Signature

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ι → ℝ → Ω → ℝ} {k : ℝ → ℝ} {d σ T : ℝ}

/-- **Detection theorem (angle).** Pumped oscillator `dx = A(t) x dt + B dw`,
`A(t) = [[0, 1], [−k(t), −d]]`, with `k` continuous, `T`-periodic and not constant, `d ≠ 0`,
Schur-stable monodromy, and noise entering the second (speed) equation only:
`B Q Bᵀ = diag(0, σ²)`, `σ ≠ 0`. Then the angle variance of the periodic regime has a nonzero
Fourier coefficient at some harmonic `m ≠ 0`, and the cyclic mean at `α = 2πm/T` of the actual
angle variance `Var x₁(s)` (from any deterministic initial state) converges to it. -/
@[tmio T, powerlib_foundation] theorem cyclic_signature_angle (hk : Continuous k)
    (hkT : Periodic k T) (hT : 0 < T) (hd : d ≠ 0) (hσ : σ ≠ 0) (hne : ∃ t, k t ≠ k 0)
    (hρ : spectralRadius ℂ ((Periodic.monodromy (pumpedA k d) T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin 2) ι ℝ) (x₀ : Fin 2 → ℝ) (hc : ∀ l ω, Continuous fun u => W l u ω)
    (hm : ∀ l u, Measurable (W l u)) (hL2 : ∀ l u, MemLp (W l u) 2 μ) {Q : Matrix ι ι ℝ}
    (hQ : ∀ l l' u v, 0 ≤ u → 0 ≤ v → ∫ ω, W l u ω * W l' v ω ∂μ = Q l l' * min u v)
    (hmean : ∀ l u, 0 ≤ u → ∫ ω, W l u ω ∂μ = 0) (hBQ : B * Q * Bᵀ = !![0, 0; 0, σ ^ 2]) :
    ∃ m : ℤ, m ≠ 0 ∧
      SpecialFunctions.PeriodicWaves.coeff hT (fun t => pullbackCov
        (Periodic.transition (pumpedA k d)) (fun _ => B * Q * Bᵀ) t 0 0) m ≠ 0 ∧
      Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol (Periodic.transition (pumpedA k d))
        B x₀ (fun l u => W l u ω) s 0, fun ω => ltvSol (Periodic.transition (pumpedA k d)) B x₀
        (fun l u => W l u ω) s 0; μ]) (2 * Real.pi * m / T)) atTop
        (𝓝 (SpecialFunctions.PeriodicWaves.coeff hT (fun t => pullbackCov
          (Periodic.transition (pumpedA k d)) (fun _ => B * Q * Bᵀ) t 0 0) m)) := by
  have hA := continuous_pumpedA (d := d) hk
  have hP := periodic_pumpedA (d := d) hkT
  obtain ⟨hPper, hPc, hPd⟩ := regime hA hP hT hρ (B * Q * Bᵀ)
  set Pb := pullbackCov (Periodic.transition (pumpedA k d)) (fun _ => B * Q * Bᵀ) with hPb
  have hne' : ∃ t, Pb t 0 0 ≠ Pb 0 0 0 := by
    by_contra h
    push Not at h
    obtain ⟨t, ht⟩ := hne
    exact ht (pump_const_of_angleVar_const hd hσ hT.ne' (P := Pb)
      (fun t => by rw [← hBQ]; exact hPd t) hPper h t)
  obtain ⟨m, hm0, hcoef, -⟩ := Cyclo.exists_cyclic_ne_zero hT (hPc.matrix_elem 0 0)
    (fun t => by simp only [hPper t]) hne'
  refine ⟨m, hm0, hcoef, ?_⟩
  have h := (cyclostationary_ltvSol hA hP hT hρ B x₀ hc hm hL2 hQ hmean le_rfl 0 0).2.2.2.1 m
  rw [autoCov_lag_zero] at h
  simpa only [add_zero] using h

/-- **Detection theorem (speed).** Same setting with a pump that never vanishes and any damping
`d`: the speed variance `Var x₂` of the periodic regime has a nonzero Fourier coefficient at some
harmonic `m ≠ 0`, and the cyclic mean at `α = 2πm/T` of the actual `Var x₂(s)` converges to it. -/
@[tmio T, powerlib_foundation] theorem cyclic_signature_speed (hk : Continuous k)
    (hkT : Periodic k T) (hT : 0 < T) (hk0 : ∀ t, k t ≠ 0) (hσ : σ ≠ 0) (hne : ∃ t, k t ≠ k 0)
    (hρ : spectralRadius ℂ ((Periodic.monodromy (pumpedA k d) T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin 2) ι ℝ) (x₀ : Fin 2 → ℝ) (hc : ∀ l ω, Continuous fun u => W l u ω)
    (hm : ∀ l u, Measurable (W l u)) (hL2 : ∀ l u, MemLp (W l u) 2 μ) {Q : Matrix ι ι ℝ}
    (hQ : ∀ l l' u v, 0 ≤ u → 0 ≤ v → ∫ ω, W l u ω * W l' v ω ∂μ = Q l l' * min u v)
    (hmean : ∀ l u, 0 ≤ u → ∫ ω, W l u ω ∂μ = 0) (hBQ : B * Q * Bᵀ = !![0, 0; 0, σ ^ 2]) :
    ∃ m : ℤ, m ≠ 0 ∧
      SpecialFunctions.PeriodicWaves.coeff hT (fun t => pullbackCov
        (Periodic.transition (pumpedA k d)) (fun _ => B * Q * Bᵀ) t 1 1) m ≠ 0 ∧
      Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol (Periodic.transition (pumpedA k d))
        B x₀ (fun l u => W l u ω) s 1, fun ω => ltvSol (Periodic.transition (pumpedA k d)) B x₀
        (fun l u => W l u ω) s 1; μ]) (2 * Real.pi * m / T)) atTop
        (𝓝 (SpecialFunctions.PeriodicWaves.coeff hT (fun t => pullbackCov
          (Periodic.transition (pumpedA k d)) (fun _ => B * Q * Bᵀ) t 1 1) m)) := by
  have hA := continuous_pumpedA (d := d) hk
  have hP := periodic_pumpedA (d := d) hkT
  obtain ⟨hPper, hPc, hPd⟩ := regime hA hP hT hρ (B * Q * Bᵀ)
  set Pb := pullbackCov (Periodic.transition (pumpedA k d)) (fun _ => B * Q * Bᵀ) with hPb
  have hne' : ∃ t, Pb t 1 1 ≠ Pb 0 1 1 := by
    by_contra h
    push Not at h
    obtain ⟨t, ht⟩ := hne
    exact ht (pump_const_of_speedVar_const hσ hT hk0 (P := Pb)
      (fun t => by rw [← hBQ]; exact hPd t) hPper h t)
  obtain ⟨m, hm0, hcoef, -⟩ := Cyclo.exists_cyclic_ne_zero hT (hPc.matrix_elem 1 1)
    (fun t => by simp only [hPper t]) hne'
  refine ⟨m, hm0, hcoef, ?_⟩
  have h := (cyclostationary_ltvSol hA hP hT hρ B x₀ hc hm hL2 hQ hmean le_rfl 1 1).2.2.2.1 m
  rw [autoCov_lag_zero] at h
  simpa only [add_zero] using h

end Signature

/-! ## Counterexamples: a time-varying `A` with no visible cyclic component -/

section Counterexamples

/-- Triangular pump on an unobservable part, `A(t) = [[−a, 0], [c(t), −b(t)]]`: the first state is
not influenced by the second. -/
def triA (a : ℝ) (b c : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-a, 0; c t, -b t]

/-- Rotating frame, `A(t) = −a I + b(t) J` with `J = [[0, −1], [1, 0]]`. -/
def rotA (a : ℝ) (b : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-a, -b t; b t, -a]

variable {a T : ℝ} {b c : ℝ → ℝ}

@[tmio T, powerlib_foundation] private theorem continuous_triA (hb : Continuous b)
    (hc : Continuous c) : Continuous (triA a b c) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [triA] <;> fun_prop

@[tmio T, powerlib_foundation] private theorem periodic_triA (hbT : Periodic b T)
    (hcT : Periodic c T) : Periodic (triA a b c) T := fun t => by
  simp only [triA, hbT t, hcT t]

/-- The rotating-frame coefficient `t ↦ −a I + b(t) J` is continuous when `b` is. -/
@[tmio T, powerlib_foundation] theorem continuous_rotA (hb : Continuous b) :
    Continuous (rotA a b) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [rotA] <;> fun_prop

@[tmio T, powerlib_foundation] private theorem periodic_rotA (hbT : Periodic b T) :
    Periodic (rotA a b) T := fun t => by simp only [rotA, hbT t]

/-- First row of the transition matrix of the triangular system:
`Φ(t, s)₁₁ = e^{−a(t − s)}`, `Φ(t, s)₁₂ = 0`. -/
@[tmio T, powerlib_foundation] theorem transition_triA (hb : Continuous b) (hc : Continuous c)
    (t s : ℝ) :
    Periodic.transition (triA a b c) t s 0 0 = Real.exp (-(a * (t - s))) ∧
      Periodic.transition (triA a b c) t s 0 1 = 0 := by
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin 2) (continuous_triA (a := a) hb hc)
  have hΦ0 : ∀ s, Periodic.transition (triA a b c) s s = 1 :=
    LinearSystems.stateTransitionMatrix_self
  have hrow : ∀ j : Fin 2, ∀ z, HasDerivAt (fun z => Periodic.transition (triA a b c) z s 0 j)
      (-(a * Periodic.transition (triA a b c) z s 0 j)) z := fun j z => by
    convert hasDerivAt_entry (hΦ z s) 0 j using 1
    simp [triA, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := mul_exp_eq (hrow 0) t s
  have h1 := mul_exp_eq (hrow 1) t s
  rw [hΦ0] at h0 h1
  simp only [Matrix.one_apply_eq, one_mul, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    zero_mul] at h0 h1
  refine ⟨?_, (mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne'⟩
  rw [eq_div_iff (Real.exp_pos _).ne' |>.2 h0, ← Real.exp_sub]
  congr 1
  ring

/-- **A pump on an unobservable part leaves the output stationary** (deterministic core). For
`A(t) = [[−a, 0], [c(t), −b(t)]]` (`a ≠ 0`, `b, c` continuous), a constant intensity `K₀` and any
`T`-periodic solution `P` (`T ≠ 0`) of `Ṗ = A P + P Aᵀ + K₀`: `P(t)₁₁ = K₀₁₁/(2a)` and
`(Φ(t + τ, t) P(t))₁₁ = e^{−aτ} K₀₁₁/(2a)` for all `t, τ`, whatever `b` and `c`. -/
@[tmio T, powerlib_foundation] theorem unobservable_pump (ha : a ≠ 0) (hb : Continuous b)
    (hc : Continuous c) (hT : T ≠ 0) (K₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hPd : ∀ t, HasDerivAt P (triA a b c t * P t + P t * (triA a b c t)ᵀ + K₀) t)
    (hper : Periodic P T) (t τ : ℝ) :
    P t 0 0 = K₀ 0 0 / (2 * a) ∧
      (Periodic.transition (triA a b c) (t + τ) t * P t) 0 0 =
        Real.exp (-(a * τ)) * (K₀ 0 0 / (2 * a)) := by
  set u : ℝ → ℝ := fun t => P t 0 0 - K₀ 0 0 / (2 * a) with hu
  have hud : ∀ t, HasDerivAt u (-(2 * a * u t)) t := fun t => by
    have h := (hasDerivAt_entry (hPd t) 0 0).sub_const (K₀ 0 0 / (2 * a))
    convert h using 1
    simp only [hu, triA, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply]
    simp
    field_simp
    ring
  have hP00 : ∀ t, P t 0 0 = K₀ 0 0 / (2 * a) := fun t => by
    have := eq_zero_of_periodic (mul_ne_zero two_ne_zero ha) hT hud
      (fun t => by simp only [hu, hper t]) t
    simp only [hu] at this
    linarith
  refine ⟨hP00 t, ?_⟩
  obtain ⟨h0, h1⟩ := transition_triA (a := a) hb hc (t + τ) t
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, zero_mul, add_zero, hP00 t,
    add_sub_cancel_left]

/-- **The rotating-frame system has a constant zero-lag covariance** (deterministic core). For
`A(t) = −a I + b(t) J` (`a ≠ 0`) and isotropic intensity `σ² I`, the constant
`P = (σ²/(2a)) I` solves `Ṗ = A P + P Aᵀ + σ² I` for every `b`. -/
@[tmio T, powerlib_foundation] theorem rotA_const_solution (ha : a ≠ 0) (σ t : ℝ) :
    HasDerivAt (fun _ : ℝ => (σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (rotA a b t * ((σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (rotA a b t)ᵀ +
        σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t := by
  have h0 : rotA a b t * ((σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      ((σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (rotA a b t)ᵀ +
      σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [rotA] <;>
      field_simp <;> ring
  rw [h0]
  exact hasDerivAt_const t _

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ι → ℝ → Ω → ℝ}

/-- **Counterexample: a time-varying system with a stationary output.** For
`A(t) = [[−a, 0], [c(t), −b(t)]]` (`a ≠ 0`; `b, c` continuous and `T`-periodic, arbitrary — `A`
is time-varying as soon as `b` or `c` is) with Schur-stable monodromy and any noise, the periodic
lag-`τ` autocovariance of the output `y = x₁` is `e^{−aτ} (B Q Bᵀ)₁₁/(2a)` at every time, and
every cyclic mean at `α ≠ 0` of the actual `Cov(x₁(s + τ), x₁(s))` tends to `0`. -/
@[tmio T, powerlib_foundation] theorem unobservable_pump_stationary (ha : a ≠ 0)
    (hb : Continuous b) (hc : Continuous c) (hbT : Periodic b T) (hcT : Periodic c T)
    (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy (triA a b c) T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin 2) ι ℝ) (x₀ : Fin 2 → ℝ) (hcW : ∀ l ω, Continuous fun u => W l u ω)
    (hm : ∀ l u, Measurable (W l u)) (hL2 : ∀ l u, MemLp (W l u) 2 μ) {Q : Matrix ι ι ℝ}
    (hQ : ∀ l l' u v, 0 ≤ u → 0 ≤ v → ∫ ω, W l u ω * W l' v ω ∂μ = Q l l' * min u v)
    (hmean : ∀ l u, 0 ≤ u → ∫ ω, W l u ω ∂μ = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ t, autoCov (Periodic.transition (triA a b c)) (B * Q * Bᵀ) τ 0 0 t =
      Real.exp (-(a * τ)) * ((B * Q * Bᵀ) 0 0 / (2 * a))) ∧
    ∀ α : ℝ, α ≠ 0 → Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol
      (Periodic.transition (triA a b c)) B x₀ (fun l u => W l u ω) (s + τ) 0, fun ω => ltvSol
      (Periodic.transition (triA a b c)) B x₀ (fun l u => W l u ω) s 0; μ]) α) atTop (𝓝 0) := by
  have hA := continuous_triA (a := a) hb hc
  have hP := periodic_triA (a := a) hbT hcT
  obtain ⟨hPper, -, hPd⟩ := regime hA hP hT hρ (B * Q * Bᵀ)
  have hR : ∀ t, autoCov (Periodic.transition (triA a b c)) (B * Q * Bᵀ) τ 0 0 t =
      Real.exp (-(a * τ)) * ((B * Q * Bᵀ) 0 0 / (2 * a)) := fun t =>
    (unobservable_pump ha hb hc hT.ne' (B * Q * Bᵀ) hPd hPper t τ).2
  obtain ⟨hRc, hRp, -, h4, h5⟩ :=
    cyclostationary_ltvSol hA hP hT hρ B x₀ hcW hm hL2 hQ hmean hτ 0 0
  exact ⟨hR, tendsto_cyclicMean_of_const hT hRc hRp (fun t => by rw [hR, hR]) h4 h5⟩

/-- **Counterexample to completeness of the zero-lag test.** For `A(t) = −a I + b(t) J`
(`a ≠ 0`, `b` continuous `T`-periodic) with Schur-stable monodromy and isotropic noise
`B Q Bᵀ = σ² I`, the covariance of the periodic regime is the constant `(σ²/(2a)) I`, and every
cyclic mean at `α ≠ 0` of every actual zero-lag covariance `Cov(x_i(s), x_j(s))` tends to `0`:
zero-lag (variance) statistics do not see the time variation of `A`. -/
@[tmio T, powerlib_foundation] theorem rotation_zeroLag_stationary (ha : a ≠ 0)
    (hb : Continuous b) (hbT : Periodic b T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy (rotA a b) T 0).map (algebraMap ℝ ℂ)) < 1)
    {σ : ℝ} (B : Matrix (Fin 2) ι ℝ) (x₀ : Fin 2 → ℝ) (hcW : ∀ l ω, Continuous fun u => W l u ω)
    (hm : ∀ l u, Measurable (W l u)) (hL2 : ∀ l u, MemLp (W l u) 2 μ) {Q : Matrix ι ι ℝ}
    (hQ : ∀ l l' u v, 0 ≤ u → 0 ≤ v → ∫ ω, W l u ω * W l' v ω ∂μ = Q l l' * min u v)
    (hmean : ∀ l u, 0 ≤ u → ∫ ω, W l u ω ∂μ = 0)
    (hBQ : B * Q * Bᵀ = σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (∀ t, pullbackCov (Periodic.transition (rotA a b)) (fun _ => B * Q * Bᵀ) t =
      (σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ i j : Fin 2, ∀ α : ℝ, α ≠ 0 → Tendsto (Cyclo.cyclicMean (fun s => cov[fun ω => ltvSol
      (Periodic.transition (rotA a b)) B x₀ (fun l u => W l u ω) s i, fun ω => ltvSol
      (Periodic.transition (rotA a b)) B x₀ (fun l u => W l u ω) s j; μ]) α) atTop (𝓝 0) := by
  have hA := continuous_rotA (a := a) hb
  have hP := periodic_rotA (a := a) hbT
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin 2) hA
  have hΦ0 : ∀ s, Periodic.transition (rotA a b) s s = 1 :=
    LinearSystems.stateTransitionMatrix_self
  have hconst : (fun _ : ℝ => (σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      pullbackCov (Periodic.transition (rotA a b)) (fun _ => B * Q * Bᵀ) :=
    eq_pullbackCov_of_periodic hA continuous_const hΦ hΦ0 hβ hK (q := ‖B * Q * Bᵀ‖)
      (fun _ => le_rfl) (fun t => by rw [hBQ]; exact rotA_const_solution ha σ t) hT
      (fun _ => rfl)
  have hPb : ∀ t, pullbackCov (Periodic.transition (rotA a b)) (fun _ => B * Q * Bᵀ) t =
      (σ ^ 2 / (2 * a)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t => (congrFun hconst t).symm
  refine ⟨hPb, fun i j α hα => ?_⟩
  obtain ⟨hRc, hRp, -, h4, h5⟩ :=
    cyclostationary_ltvSol hA hP hT hρ B x₀ hcW hm hL2 hQ hmean le_rfl i j
  have h := tendsto_cyclicMean_of_const hT hRc hRp (fun t => by
    rw [autoCov_lag_zero]; simp only [hPb]) h4 h5 α hα
  simpa only [add_zero] using h

end Counterexamples

/-! ## Sampled covariances -/

section Sampling

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ} {ι : Type*} [Fintype ι]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ι → ℝ → Ω → ℝ}

/-- **Within-period sampling.** Sample the lag-`τ` autocovariance of the response of a stable
`T`-periodic system at `t_m = t₀ + m T/N` (`N ≥ 1` samples per period). For every normalized
frequency `α`, the discrete cyclic means `(1/K) Σ_{m<K} e^{−iαm} Cov(x_i(t_m + τ), x_j(t_m))`
converge to `(1/N) Σ_{m<N} e^{−iαm} R_{ij}(t_m + τ, t_m)` if `e^{−iαN} = 1` and to `0`
otherwise (`R` the periodic autocovariance, `autoCov`). -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMeanSeq_sampled (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ l ω, Continuous fun u => W l u ω)
    (hm : ∀ l u, Measurable (W l u)) (hL2 : ∀ l u, MemLp (W l u) 2 μ) {Q : Matrix ι ι ℝ}
    (hQ : ∀ l l' u v, 0 ≤ u → 0 ≤ v → ∫ ω, W l u ω * W l' v ω ∂μ = Q l l' * min u v)
    (hmean : ∀ l u, 0 ≤ u → ∫ ω, W l u ω ∂μ = 0) {τ : ℝ} (hτ : 0 ≤ τ) (i j : Fin n) {N : ℕ}
    (hN : 0 < N) (t₀ α : ℝ) :
    Tendsto (Cyclo.cyclicMeanSeq (fun m => cov[fun ω => ltvSol (Periodic.transition A) B x₀
      (fun l u => W l u ω) (t₀ + m * (T / N) + τ) i, fun ω => ltvSol (Periodic.transition A) B
      x₀ (fun l u => W l u ω) (t₀ + m * (T / N)) j; μ]) α) atTop
      (𝓝 (if Complex.exp (-(α * N * Complex.I)) = 1 then (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
        Complex.exp (-(α * m * Complex.I)) *
          autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j (t₀ + m * (T / N)) else 0)) := by
  obtain ⟨-, hRp, h3, -, -⟩ := cyclostationary_ltvSol hA hP hT hρ B x₀ hc hm hL2 hQ hmean hτ i j
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hper : ∀ m : ℕ, autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j
      (t₀ + ((m + N : ℕ) : ℝ) * (T / N)) =
      autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j (t₀ + (m : ℝ) * (T / N)) := fun m => by
    have e : t₀ + ((m + N : ℕ) : ℝ) * (T / N) = t₀ + (m : ℝ) * (T / N) + T := by
      push_cast
      field_simp
      ring
    rw [e, hRp]
  refine Cyclo.tendsto_cyclicMeanSeq_of_tendsto_sub ?_
    (Cyclo.tendsto_cyclicMeanSeq_periodic hN hper α)
  have ht : Tendsto (fun m : ℕ => t₀ + (m : ℝ) * (T / N)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hT (Nat.cast_pos.2 hN)))
  exact h3.comp ht

/-- **Stroboscopic sampling hides the cyclic signature.** Sampling once per period,
`t_m = t₀ + m T`, the discrete cyclic means of `Cov(x_i(t_m + τ), x_j(t_m))` converge to
`R_{ij}(t₀ + τ, t₀)` when `e^{−iα} = 1` and to `0` otherwise, for every system covered by
`tendsto_cyclicMeanSeq_sampled`: the stroboscopic sequence is asymptotically wide-sense
stationary and carries no cyclic component, whatever the time variation of `A` within a
period. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMeanSeq_strobe (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (hc : ∀ l ω, Continuous fun u => W l u ω)
    (hm : ∀ l u, Measurable (W l u)) (hL2 : ∀ l u, MemLp (W l u) 2 μ) {Q : Matrix ι ι ℝ}
    (hQ : ∀ l l' u v, 0 ≤ u → 0 ≤ v → ∫ ω, W l u ω * W l' v ω ∂μ = Q l l' * min u v)
    (hmean : ∀ l u, 0 ≤ u → ∫ ω, W l u ω ∂μ = 0) {τ : ℝ} (hτ : 0 ≤ τ) (i j : Fin n)
    (t₀ α : ℝ) :
    Tendsto (Cyclo.cyclicMeanSeq (fun m => cov[fun ω => ltvSol (Periodic.transition A) B x₀
      (fun l u => W l u ω) (t₀ + m * T + τ) i, fun ω => ltvSol (Periodic.transition A) B
      x₀ (fun l u => W l u ω) (t₀ + m * T) j; μ]) α) atTop
      (𝓝 (if Complex.exp (-(α * Complex.I)) = 1 then
        (autoCov (Periodic.transition A) (B * Q * Bᵀ) τ i j t₀ : ℂ) else 0)) := by
  have h := tendsto_cyclicMeanSeq_sampled hA hP hT hρ B x₀ hc hm hL2 hQ hmean hτ i j
    one_pos t₀ α
  simpa using h

end Sampling

end powerlib.ParametricResonance.CyclicSignature
