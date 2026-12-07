import dependencies.Mathlib
import theorem.Attributes
import theorem.LTI.Discrete
import theorem.LinearAlgebra.DiscreteLyapunov
import theorem.Stochastic.StroboscopicChain
import theorem.Estimation.YuleWalker

/-! # The Floquet mode meter: stroboscopic statistics of ambient data near the boundary

Ambient (noise-driven) data of a periodic system, sampled once per pump period, form the linear
chain `x_{k+1} = M x_k + ξ_k` of `theorem/Stochastic/StroboscopicChain.lean`. Projected on a left
eigenvector `ℓᵀ M = μ ℓᵀ` of the monodromy matrix, the chain is an exact scalar AR(1)
`z_{k+1} = μ z_k + ℓ ⬝ ξ_k`, whatever the other multipliers: the multiplier is the lag-one
regression coefficient of the stroboscopic mode coordinate, its stationary variance is
`ℓᵀ Q ℓ / (1 − μ²)` and its lag-`j` autocorrelation is `μʲ`. Near the flip boundary
(`μ → −1`, period doubling, the principal parametric tongue) the variance blows up like the
inverse distance of the multiplier to the unit circle and the lag-one autocorrelation tends to
`−1`; near a fold (`μ → 1`) it tends to `+1`; for a complex pair (Neimark–Sacker) the Hermitian
autocovariance rotates by `arg μ` per period and the variance is `ℓᵀ Q ℓ̄ / (1 − |μ|²)`. The
Yule–Walker estimator of `μ` from the stroboscopic samples is the consistent estimator of
`theorem/Estimation/YuleWalker.lean` (`modeCoord_eq_arSeq`).

Scope.
* Real square matrices `M, Q, S` over a finite index type `X`; real left eigenvectors
  (`ℓ ᵥ* M = μ • ℓ`) or complex ones of the complexification (`ℓ ᵥ* M.map (algebraMap ℝ ℂ)`).
  `ρ(M) < 1` is the spectral radius of the complexification, as in
  `theorem/LinearAlgebra/DiscreteLyapunov.lean`.
* The probabilistic statements are second-moment statements; the consistency of the
  estimator for the SDE needs independent projected innovations with bounded fourth moments
  (hypotheses of `Estimation.YuleWalker.tendstoInMeasure_ywEst`), which are not derived from
  the Brownian noise here.
* Scalar outputs `y = c ⬝ x`: the stationary autocovariance `E[y_{k+j} y_k] = c Mʲ Σ c` is the
  output of the free chain from the state `Σ c` (`stroboscopic_moment_lag`), so the ringdown
  (Prony) analysis of free responses applies verbatim to it; that analysis is not repeated here.
* Generic mathematics on periodic linear systems; no model family, no measured record.

Source: the ambient mode meter (Yule–Walker/AR identification of electromechanical modes from
ambient data) of IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1 (ambient
excitation, eqs. (2-12)–(2-14)) and the ENTSO-E/WindEurope TG on Forced Oscillations Report
(2026) (mode meters and their use near the stability limit); the AR(1) moments and the
Yule–Walker estimate (Brockwell and Davis, *Time Series: Theory and Methods*, 2nd ed., ch. 3,
§8.1); the Floquet multipliers of `theorem/Periodic/Transition.lean`.

Corrections and sharpenings.
* For a periodic system the exact AR reading holds on the stroboscopic samples: the mode
  coordinate is an AR(1) with coefficient equal to the Floquet multiplier `μ`, with no
  stationarity of the full chain and no stability of the other multipliers needed
  (`modeCoord_eq_arSeq`, `stroboscopic_mode_lag`). The sign of the lag-one autocorrelation
  separates the flip (period-doubling, `μ < 0`) from the fold (`μ > 0`) approach
  (`mode_lag_one_neg_iff`); the variance grows like `1/(2σT)` in the decay rate `σ` of the
  mode (`modeVariance_rate_bounds`).

Results.
* `vecMul_pow_of_left_eig`, `mode_step` (`ℓ ⬝ (M v + w) = μ ℓ ⬝ v + ℓ ⬝ w`), `mode_conj`,
  `mode_lag` (`ℓᵀ Mʲ S ℓ = μʲ ℓᵀ S ℓ`), `mode_stein` (`(1 − μ²) ℓᵀ S ℓ = ℓᵀ Q ℓ`),
  `abs_lt_one_of_left_eig`, `mode_statCov` (`ℓᵀ Σ ℓ = ℓᵀ Q ℓ / (1 − μ²)`), `mode_statCov_lag`,
  `mode_autocorr` (lag-`j` autocorrelation `μʲ`).
* Complex pair: `vecMul_pow_of_left_eig_complex`, `mode_stein_complex`
  (`(1 − |μ|²) ℓᵀ S ℓ̄ = ℓᵀ Q ℓ̄`), `mode_lag_complex`, `norm_lt_one_of_left_eig_complex`,
  `mode_statCov_complex`.
* Boundary signatures: `mode_lag_one_neg_iff` (flip versus fold), `modeVariance_bounds`
  (`q/(2(1 − |μ|)) ≤ q/(1 − μ²) ≤ q/(1 − |μ|)`), `modeVariance_rate_bounds`
  (`|μ| = e^{−σT}`: `q/(2σT) ≤ q/(1 − μ²) ≤ q/(2σT) + q`), `tendsto_modeVariance_flip`,
  `tendsto_modeVariance_fold`.
* `integral_dot_mul_dot` (`E[(ℓ ⬝ x)(ℓ' ⬝ y)] = ℓᵀ E[x yᵀ] ℓ'`), `modeInnov`,
  `modeCoord_eq_arSeq` (the mode coordinate is `YuleWalker.arSeq μ`),
  `stroboscopic_mode_lag` (`E[z_{k+j} z_k] = μʲ E[z_k²]` for the sampled SDE).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModeMeter

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## A real multiplier: the mode coordinate and its second moments -/

section Real

variable {M S Q : Matrix X X ℝ} {ℓ : X → ℝ} {μ : ℝ}

/-- `ℓᵀ M = μ ℓᵀ` ⇒ `ℓᵀ Mʲ = μʲ ℓᵀ`. -/
@[tmio T, powerlib_foundation] theorem vecMul_pow_of_left_eig (hℓ : ℓ ᵥ* M = μ • ℓ) (j : ℕ) :
    ℓ ᵥ* M ^ j = μ ^ j • ℓ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hℓ, smul_smul, pow_succ]

omit [DecidableEq X] in
/-- **The mode coordinate is a scalar AR(1)**: for a left eigenvector `ℓᵀ M = μ ℓᵀ`,
`ℓ ⬝ (M v + w) = μ (ℓ ⬝ v) + ℓ ⬝ w`. -/
@[tmio T, powerlib_foundation] theorem mode_step (hℓ : ℓ ᵥ* M = μ • ℓ) (v w : X → ℝ) :
    ℓ ⬝ᵥ (M *ᵥ v + w) = μ * (ℓ ⬝ᵥ v) + ℓ ⬝ᵥ w := by
  rw [dotProduct_add, Matrix.dotProduct_mulVec, hℓ, smul_dotProduct, smul_eq_mul]

omit [DecidableEq X] in
/-- `ℓᵀ (M S Mᵀ) ℓ = μ² ℓᵀ S ℓ`. -/
@[tmio T, powerlib_foundation] theorem mode_conj (hℓ : ℓ ᵥ* M = μ • ℓ) (S : Matrix X X ℝ) :
    ℓ ⬝ᵥ ((M * S * Mᵀ) *ᵥ ℓ) = μ ^ 2 * (ℓ ⬝ᵥ (S *ᵥ ℓ)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, hℓ,
    Matrix.dotProduct_mulVec, hℓ, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `ℓᵀ Mʲ S ℓ = μʲ ℓᵀ S ℓ`. -/
@[tmio T, powerlib_foundation] theorem mode_lag (hℓ : ℓ ᵥ* M = μ • ℓ) (S : Matrix X X ℝ)
    (j : ℕ) : ℓ ⬝ᵥ ((M ^ j * S) *ᵥ ℓ) = μ ^ j * (ℓ ⬝ᵥ (S *ᵥ ℓ)) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_pow_of_left_eig hℓ,
    smul_dotProduct, smul_eq_mul]

omit [DecidableEq X] in
/-- **The mode variance from the Stein equation**: if `M S Mᵀ + Q = S` and `ℓᵀ M = μ ℓᵀ`, then
`(1 − μ²) ℓᵀ S ℓ = ℓᵀ Q ℓ`. -/
@[tmio T, powerlib_foundation] theorem mode_stein (hℓ : ℓ ᵥ* M = μ • ℓ)
    (hS : M * S * Mᵀ + Q = S) : (1 - μ ^ 2) * (ℓ ⬝ᵥ (S *ᵥ ℓ)) = ℓ ⬝ᵥ (Q *ᵥ ℓ) := by
  have h := congrArg (fun N => ℓ ⬝ᵥ (N *ᵥ ℓ)) hS
  simp only [Matrix.add_mulVec, dotProduct_add, mode_conj hℓ] at h
  linarith

/-- A real left eigenvalue of a matrix with `ρ(M) < 1` lies in `(−1, 1)`. -/
@[tmio T, powerlib_foundation] theorem abs_lt_one_of_left_eig
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hℓ0 : ℓ ≠ 0)
    (hℓ : ℓ ᵥ* M = μ • ℓ) : |μ| < 1 := by
  have hMt : spectralRadius ℂ ((Mᵀ).map (algebraMap ℝ ℂ)) < 1 := by
    rw [Matrix.transpose_map, Matrix.spectralRadius_transpose]; exact hM
  set v : X → ℂ := fun i => (ℓ i : ℂ) with hv
  have hv0 : v ≠ 0 := by
    intro h
    apply hℓ0
    funext i
    have := congrFun h i
    simpa [hv] using this
  have hMv : (Mᵀ).map (algebraMap ℝ ℂ) *ᵥ v = (μ : ℂ) • v := by
    funext i
    have h := congrFun hℓ i
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, hv,
      Pi.smul_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [← Complex.ofReal_mul, ← h]
    push_cast
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have h := (LTI.spectralRadius_lt_one_iff_eig _).1 hMt (μ : ℂ) v hv0 hMv
  simpa [Complex.norm_real] using h

/-- **The stationary mode variance**: for `ρ(M) < 1` and `ℓᵀ M = μ ℓᵀ`,
`ℓᵀ Σ ℓ = ℓᵀ Q ℓ / (1 − μ²)` with `Σ = Σ_j Mʲ Q (Mʲ)ᵀ` (`LinearAlgebra.statCov`). -/
@[tmio T, powerlib_foundation] theorem mode_statCov
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hℓ : ℓ ᵥ* M = μ • ℓ)
    (Q : Matrix X X ℝ) :
    ℓ ⬝ᵥ (LinearAlgebra.statCov M Q *ᵥ ℓ) = ℓ ⬝ᵥ (Q *ᵥ ℓ) / (1 - μ ^ 2) := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; simp
  have hμ := abs_lt_one_of_left_eig hM hℓ0 hℓ
  have hd : 1 - μ ^ 2 ≠ 0 := by nlinarith [abs_nonneg μ, sq_abs μ]
  rw [eq_div_iff hd, mul_comm]
  exact mode_stein hℓ (LinearAlgebra.statCov_stein hM Q)

/-- **The stationary mode autocovariance**: `ℓᵀ Mʲ Σ ℓ = μʲ ℓᵀ Q ℓ / (1 − μ²)`; the lag-`j`
autocorrelation of the mode coordinate is `μʲ`. -/
@[tmio T, powerlib_foundation] theorem mode_statCov_lag
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hℓ : ℓ ᵥ* M = μ • ℓ)
    (Q : Matrix X X ℝ) (j : ℕ) :
    ℓ ⬝ᵥ ((M ^ j * LinearAlgebra.statCov M Q) *ᵥ ℓ) = μ ^ j * (ℓ ⬝ᵥ (Q *ᵥ ℓ) / (1 - μ ^ 2)) := by
  rw [mode_lag hℓ, mode_statCov hM hℓ]

/-- **The autocorrelation of the mode coordinate is a pure power of the multiplier**: for every
second-moment matrix `S` with `ℓᵀ S ℓ ≠ 0`, `ℓᵀ Mʲ S ℓ / ℓᵀ S ℓ = μʲ`; in particular the
lag-one autocorrelation is `μ` itself. -/
@[tmio T, powerlib_foundation] theorem mode_autocorr (hℓ : ℓ ᵥ* M = μ • ℓ) {S : Matrix X X ℝ}
    (hS : ℓ ⬝ᵥ (S *ᵥ ℓ) ≠ 0) (j : ℕ) :
    ℓ ⬝ᵥ ((M ^ j * S) *ᵥ ℓ) / ℓ ⬝ᵥ (S *ᵥ ℓ) = μ ^ j := by
  rw [mode_lag hℓ, mul_div_assoc, div_self hS, mul_one]

end Real

/-! ## A complex pair: the Neimark–Sacker reading -/

section Complex

variable {M S Q : Matrix X X ℝ} {ℓ : X → ℂ} {μ : ℂ}

omit [Fintype X] [DecidableEq X] in
/-- The conjugate transpose of a real matrix read in `ℂ` is its transpose. -/
@[tmio T, powerlib_foundation] private theorem conjTranspose_map_ofReal (N : Matrix X X ℝ) :
    (N.map (algebraMap ℝ ℂ))ᴴ = (N.map (algebraMap ℝ ℂ))ᵀ := by
  ext i l
  simp [Matrix.conjTranspose_apply]

omit [DecidableEq X] in
/-- For a real `M` and a complex left eigenvector `ℓᵀ M = μ ℓᵀ`: `Mᵀ ℓ̄ = μ̄ ℓ̄`. -/
@[tmio T, powerlib_foundation] private theorem transpose_mulVec_star
    (hℓ : ℓ ᵥ* M.map (algebraMap ℝ ℂ) = μ • ℓ) :
    (M.map (algebraMap ℝ ℂ))ᵀ *ᵥ star ℓ = star μ • star ℓ := by
  rw [← conjTranspose_map_ofReal, ← Matrix.star_vecMul, hℓ, star_smul]

/-- `ℓᵀ Mʲ = μʲ ℓᵀ` (complex left eigenvector of a real matrix). -/
@[tmio T, powerlib_foundation] theorem vecMul_pow_of_left_eig_complex
    (hℓ : ℓ ᵥ* M.map (algebraMap ℝ ℂ) = μ • ℓ) (j : ℕ) :
    ℓ ᵥ* (M.map (algebraMap ℝ ℂ)) ^ j = μ ^ j • ℓ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hℓ, smul_smul, pow_succ]

/-- **The Hermitian mode variance from the Stein equation**: if `M S Mᵀ + Q = S` (real) and
`ℓᵀ M = μ ℓᵀ` with `μ ∈ ℂ`, then `(1 − |μ|²) ℓᵀ S ℓ̄ = ℓᵀ Q ℓ̄`. -/
@[tmio T, powerlib_foundation] theorem mode_stein_complex
    (hℓ : ℓ ᵥ* M.map (algebraMap ℝ ℂ) = μ • ℓ) (hS : M * S * Mᵀ + Q = S) :
    (1 - (‖μ‖ ^ 2 : ℝ)) * (ℓ ⬝ᵥ (S.map (algebraMap ℝ ℂ) *ᵥ star ℓ)) =
      ℓ ⬝ᵥ (Q.map (algebraMap ℝ ℂ) *ᵥ star ℓ) := by
  have hmap : (M.map (algebraMap ℝ ℂ)) * S.map (algebraMap ℝ ℂ) * (M.map (algebraMap ℝ ℂ))ᵀ +
      Q.map (algebraMap ℝ ℂ) = S.map (algebraMap ℝ ℂ) := by
    have h := congrArg (algebraMap ℝ ℂ).mapMatrix hS
    rw [map_add, map_mul, map_mul] at h
    simpa only [RingHom.mapMatrix_apply, Matrix.transpose_map] using h
  have h := congrArg (fun N => ℓ ⬝ᵥ (N *ᵥ star ℓ)) hmap
  simp only [Matrix.add_mulVec, dotProduct_add] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_mulVec_star hℓ,
    Matrix.dotProduct_mulVec, hℓ, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  push_cast at h ⊢
  linear_combination -h

/-- `ℓᵀ Mʲ S ℓ̄ = μʲ ℓᵀ S ℓ̄`: the lag-`j` Hermitian autocovariance of a complex mode rotates
by `arg μ` and contracts by `|μ|` per period. -/
@[tmio T, powerlib_foundation] theorem mode_lag_complex
    (hℓ : ℓ ᵥ* M.map (algebraMap ℝ ℂ) = μ • ℓ) (S : Matrix X X ℝ) (j : ℕ) :
    ℓ ⬝ᵥ (((M.map (algebraMap ℝ ℂ)) ^ j * S.map (algebraMap ℝ ℂ)) *ᵥ star ℓ) =
      μ ^ j * (ℓ ⬝ᵥ (S.map (algebraMap ℝ ℂ) *ᵥ star ℓ)) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_pow_of_left_eig_complex hℓ,
    smul_dotProduct, smul_eq_mul]

/-- A complex left eigenvalue of a real matrix with `ρ(M) < 1` lies in the open unit disk. -/
@[tmio T, powerlib_foundation] theorem norm_lt_one_of_left_eig_complex
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hℓ0 : ℓ ≠ 0)
    (hℓ : ℓ ᵥ* M.map (algebraMap ℝ ℂ) = μ • ℓ) : ‖μ‖ < 1 := by
  have hMt : spectralRadius ℂ ((M.map (algebraMap ℝ ℂ))ᵀ) < 1 := by
    rw [Matrix.spectralRadius_transpose]; exact hM
  refine (LTI.spectralRadius_lt_one_iff_eig _).1 hMt μ ℓ hℓ0 ?_
  rw [Matrix.mulVec_transpose, hℓ]

/-- **The stationary Hermitian mode variance**: for `ρ(M) < 1`, `ℓᵀ M = μ ℓᵀ` (`μ ∈ ℂ`),
`ℓᵀ Σ ℓ̄ = ℓᵀ Q ℓ̄ / (1 − |μ|²)`. -/
@[tmio T, powerlib_foundation] theorem mode_statCov_complex
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1)
    (hℓ : ℓ ᵥ* M.map (algebraMap ℝ ℂ) = μ • ℓ) (Q : Matrix X X ℝ) :
    ℓ ⬝ᵥ ((LinearAlgebra.statCov M Q).map (algebraMap ℝ ℂ) *ᵥ star ℓ) =
      ℓ ⬝ᵥ (Q.map (algebraMap ℝ ℂ) *ᵥ star ℓ) / (1 - (‖μ‖ ^ 2 : ℝ)) := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; simp
  have hμ := norm_lt_one_of_left_eig_complex hM hℓ0 hℓ
  have hd : (1 - (‖μ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (1 - ‖μ‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg μ]
    exact_mod_cast this
  rw [eq_div_iff hd, mul_comm]
  exact mode_stein_complex hℓ (LinearAlgebra.statCov_stein hM Q)

end Complex

/-! ## Signatures near the stability boundary -/

section Boundary

/-- **Flip versus fold**: with a positive mode variance `ℓᵀ S ℓ > 0`, the lag-one moment
`ℓᵀ M S ℓ` of the mode coordinate is negative exactly for a negative multiplier (period
doubling; flip boundary `μ → −1`), and positive exactly for a positive one (fold, `μ → 1`). -/
@[tmio T, powerlib_foundation] theorem mode_lag_one_neg_iff {M S : Matrix X X ℝ} {ℓ : X → ℝ}
    {μ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ) (hS : 0 < ℓ ⬝ᵥ (S *ᵥ ℓ)) :
    ℓ ⬝ᵥ ((M * S) *ᵥ ℓ) < 0 ↔ μ < 0 := by
  have h := mode_lag hℓ S 1
  rw [pow_one, pow_one] at h
  rw [h]
  constructor
  · intro h1; by_contra h2; nlinarith [not_lt.1 h2]
  · intro h1; nlinarith

/-- **Inverse-distance law**: for `|μ| < 1` and `q ≥ 0`,
`q / (2 (1 − |μ|)) ≤ q / (1 − μ²) ≤ q / (1 − |μ|)`: the stationary variance of a mode is the
injected variance divided by (up to a factor two) the distance `1 − |μ|` of its multiplier to
the unit circle. -/
@[tmio T, powerlib_foundation] theorem modeVariance_bounds {μ q : ℝ} (hμ : |μ| < 1)
    (hq : 0 ≤ q) :
    q / (2 * (1 - |μ|)) ≤ q / (1 - μ ^ 2) ∧ q / (1 - μ ^ 2) ≤ q / (1 - |μ|) := by
  have hd : 0 < 1 - |μ| := by linarith
  have h2 : 1 - μ ^ 2 = (1 - |μ|) * (1 + |μ|) := by rw [← sq_abs μ]; ring
  have hp : 0 < 1 - μ ^ 2 := by rw [h2]; positivity
  constructor
  · apply div_le_div_of_nonneg_left hq hp
    rw [h2]; nlinarith [abs_nonneg μ]
  · apply div_le_div_of_nonneg_left hq hd
    rw [h2]; nlinarith [abs_nonneg μ]

/-- **Critical slowing down in the Floquet exponent**: for a multiplier of modulus
`|μ| = e^{−σT}` (`σT > 0`: decay rate `σ` of the mode times the period `T`),
`q/(2σT) ≤ q/(1 − μ²) ≤ q/(2σT) + q`; the stationary mode variance grows like `1/(2σT)` as the
mode approaches the boundary (`σ → 0⁺`). -/
@[tmio T, powerlib_foundation] theorem modeVariance_rate_bounds {μ q σ T : ℝ} (hq : 0 ≤ q)
    (hσT : 0 < σ * T) (hμ : |μ| = Real.exp (-(σ * T))) :
    q / (2 * (σ * T)) ≤ q / (1 - μ ^ 2) ∧ q / (1 - μ ^ 2) ≤ q / (2 * (σ * T)) + q := by
  have hx : 0 < 2 * (σ * T) := by positivity
  have hμ2 : μ ^ 2 = Real.exp (-(2 * (σ * T))) := by
    rw [← sq_abs, hμ, sq, ← Real.exp_add]; ring_nf
  have he : Real.exp (-(2 * (σ * T))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : 0 < 1 - Real.exp (-(2 * (σ * T))) := by linarith
  have h1 : 1 - Real.exp (-(2 * (σ * T))) ≤ 2 * (σ * T) := by
    have := Real.add_one_le_exp (-(2 * (σ * T))); linarith
  have hex : Real.exp (-(2 * (σ * T))) * Real.exp (2 * (σ * T)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : 2 * (σ * T) ≤ (1 - Real.exp (-(2 * (σ * T)))) * (2 * (σ * T) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (σ * T)))
      (Real.exp_pos (-(2 * (σ * T)))).le]
  rw [hμ2]
  constructor
  · exact div_le_div_of_nonneg_left hq hd h1
  · rw [div_le_iff₀ hd]
    have e : (q / (2 * (σ * T)) + q) * (1 - Real.exp (-(2 * (σ * T)))) =
        q * ((1 - Real.exp (-(2 * (σ * T)))) * (2 * (σ * T) + 1)) / (2 * (σ * T)) := by
      generalize 2 * (σ * T) = y at hx ⊢
      have hy : y ≠ 0 := hx.ne'
      field_simp
      ring
    rw [e, le_div_iff₀ hx]
    exact mul_le_mul_of_nonneg_left h2 hq

/-- **Variance blow-up at the flip boundary**: as a real multiplier approaches `−1` from inside
the unit disk, the stationary mode variance `q / (1 − μ²)` tends to `+∞` (`q > 0`). -/
@[tmio T, powerlib_foundation] theorem tendsto_modeVariance_flip {q : ℝ} (hq : 0 < q) :
    Tendsto (fun μ : ℝ => q / (1 - μ ^ 2)) (𝓝[>] (-1)) atTop := by
  have hc : Tendsto (fun μ : ℝ => 1 - μ ^ 2) (𝓝[>] (-1)) (𝓝 0) := by
    have : Tendsto (fun μ : ℝ => 1 - μ ^ 2) (𝓝 (-1)) (𝓝 (1 - (-1) ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).tendsto _
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ μ in 𝓝[>] (-1 : ℝ), 1 - μ ^ 2 ∈ Ioi 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with μ hμ
    simp only [mem_Ioi]
    nlinarith [hμ.1, hμ.2]
  have h := (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hc, hpos⟩)).const_mul_atTop hq
  refine h.congr fun μ => ?_
  simp [div_eq_mul_inv]

/-- **Variance blow-up at the fold boundary**: the same as `μ → 1` from inside. -/
@[tmio T, powerlib_foundation] theorem tendsto_modeVariance_fold {q : ℝ} (hq : 0 < q) :
    Tendsto (fun μ : ℝ => q / (1 - μ ^ 2)) (𝓝[<] 1) atTop := by
  have hc : Tendsto (fun μ : ℝ => 1 - μ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun μ : ℝ => 1 - μ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).tendsto _
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ μ in 𝓝[<] (1 : ℝ), 1 - μ ^ 2 ∈ Ioi 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with μ hμ
    simp only [mem_Ioi]
    nlinarith [hμ.1, hμ.2]
  have h := (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hc, hpos⟩)).const_mul_atTop hq
  refine h.congr fun μ => ?_
  simp [div_eq_mul_inv]

end Boundary

/-! ## The mode meter on stroboscopic samples -/

section Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

omit [DecidableEq X] in
/-- `E[(ℓ ⬝ x)(ℓ' ⬝ y)] = ℓᵀ E[x yᵀ] ℓ'` for square-integrable random vectors. -/
@[tmio T, powerlib_foundation] theorem integral_dot_mul_dot {x y : Ω → X → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hy : ∀ i, MemLp (fun ω => y ω i) 2 P)
    (ℓ ℓ' : X → ℝ) :
    ∫ ω, (ℓ ⬝ᵥ x ω) * (ℓ' ⬝ᵥ y ω) ∂P = ℓ ⬝ᵥ (Stochastic.Strobo.crossMoment P x y *ᵥ ℓ') := by
  have hL : ∀ ω, (ℓ ⬝ᵥ x ω) * (ℓ' ⬝ᵥ y ω) =
      ∑ i, ∑ l, (ℓ i * ℓ' l) * (x ω i * y ω l) := fun ω => by
    simp only [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hR : ℓ ⬝ᵥ (Stochastic.Strobo.crossMoment P x y *ᵥ ℓ') =
      ∑ i, ∑ l, (ℓ i * ℓ' l) * ∫ ω, x ω i * y ω l ∂P := by
    simp only [dotProduct, Matrix.mulVec, Stochastic.Strobo.crossMoment, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hL]
  rw [hR, integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun l _ => ?_]
    · exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    · exact ((hx i).integrable_mul (hy l)).const_mul _
  · exact integrable_finsetSum _ fun l _ => ((hx i).integrable_mul (hy l)).const_mul _

/-- The innovations of the mode coordinate `z_k = ℓ ⬝ x_k`: `ε₀ = ℓ ⬝ x₀`, `ε_{k+1} = ℓ ⬝ ξ_k`. -/
def modeInnov (ℓ : X → ℝ) (x₀ : Ω → X → ℝ) (ξ : ℕ → Ω → X → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω => ℓ ⬝ᵥ x₀ ω
  | k + 1 => fun ω => ℓ ⬝ᵥ ξ k ω

omit [DecidableEq X] in
/-- **The mode coordinate of a linear chain is exactly a scalar AR(1)**: if
`x_{k+1} = M x_k + ξ_k` and `ℓᵀ M = μ ℓᵀ`, then `ℓ ⬝ x_k` is the AR(1) sequence
`Estimation.YuleWalker.arSeq μ ε` driven by `ε = modeInnov ℓ x₀ ξ`, whatever the other
multipliers of `M`. -/
@[tmio T, powerlib_foundation] theorem modeCoord_eq_arSeq {M : Matrix X X ℝ} {ℓ : X → ℝ}
    {μ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ) {x ξ : ℕ → Ω → X → ℝ}
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω) (k : ℕ) (ω : Ω) :
    ℓ ⬝ᵥ x k ω = Estimation.YuleWalker.arSeq μ (modeInnov ℓ (x 0) ξ) k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hstep, mode_step hℓ, ih, Estimation.YuleWalker.arSeq_succ]
    rfl

/-- **The stroboscopic mode meter, exact lag law.** Let `x` solve the `T`-periodic linear SDE
`dx = A(t) x dt + B dW` pathwise, with Brownian-type noise and a square-integrable initial state
uncorrelated with the noise (hypotheses of `Stochastic.Strobo.stroboscopic_moment_succ`), and let
`ℓᵀ M = μ ℓᵀ` for the monodromy matrix `M = Φ(T, 0)`. Then the mode coordinate
`z_k = ℓ ⬝ x(kT)` satisfies `E[z_{k+j} z_k] = μʲ E[z_k²]` for every `k` and lag `j`; no
stationarity and no stability of the other multipliers is needed. -/
@[tmio T, powerlib_foundation] theorem stroboscopic_mode_lag {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure P] {A : ℝ → Matrix X X ℝ} {T : ℝ} {W : ι → ℝ → Ω → ℝ}
    {Qw : Matrix ι ι ℝ} {x : ℝ → Ω → X → ℝ} (hA : Continuous A) (hP : Function.Periodic A T)
    (hT : 0 < T) (B : Matrix X ι ℝ)
    (hc : ∀ j ω, Continuous fun u => W j u ω) (hm : ∀ j u, Measurable (W j u))
    (hL2 : ∀ j u, MemLp (W j u) 2 P)
    (hQ : ∀ j l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W j u ω * W l v ω ∂P = Qw j l * min u v)
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω =
      x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) + B *ᵥ fun j => W j t ω - W j 0 ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P)
    (hx0W : ∀ i j u, 0 ≤ u → ∫ ω, x 0 ω i * W j u ω ∂P = 0) {ℓ : X → ℝ} {μ : ℝ}
    (hℓ : ℓ ᵥ* Periodic.monodromy A T 0 = μ • ℓ) (k j : ℕ) :
    ∫ ω, (ℓ ⬝ᵥ x ((k + j : ℕ) * T) ω) * (ℓ ⬝ᵥ x (k * T) ω) ∂P =
      μ ^ j * ∫ ω, (ℓ ⬝ᵥ x (k * T) ω) * (ℓ ⬝ᵥ x (k * T) ω) ∂P := by
  have hmem := Stochastic.Strobo.memLp_stroboscopic hA hP hT B hc hm hL2 hQ hxc hsol hx0 hx0W
  rw [integral_dot_mul_dot (hmem (k + j)) (hmem k), integral_dot_mul_dot (hmem k) (hmem k),
    Stochastic.Strobo.stroboscopic_moment_lag hA hP hT B hc hm hL2 hQ hxc hsol hx0 hx0W k j,
    mode_lag hℓ]

end Stochastic

end ModeMeter
end powerlib.ParametricResonance
