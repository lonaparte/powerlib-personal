import dependencies.Mathlib
import dependencies.LeanForControl
import theorem.Attributes
import theorem.LTI.Discrete
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-! # The discrete Lyapunov (Stein) equation `Σ = M Σ Mᵀ + Q` and its series solution

The second moments of a linear recursion `x_{k+1} = M x_k + w_k` with uncorrelated centred
innovations of covariance `Q` obey `P_{k+1} = M P_k Mᵀ + Q`. This module solves that matrix
recursion: `P_k = Mᵏ P₀ (Mᵏ)ᵀ + Σ_{j<k} Mʲ Q (Mʲ)ᵀ`, and for a spectral radius `ρ(M) < 1` the
series `Σ = Σ_j Mʲ Q (Mʲ)ᵀ` converges, solves the discrete Lyapunov (Stein) equation
`Σ = M Σ Mᵀ + Q`, is its only solution, attracts every iterate `P_k`, and is positive
semidefinite for `Q ⪰ 0`. The stationary lag-`j` second moment of the recursion is `Mʲ Σ`.

Scope.
* Real square matrices over a finite index type `X`; `ρ(M) < 1` is the spectral radius of the
  complexification, `spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1` (for `X = Fin n` this is
  `LTI.SchurStable M`, `LTI.schurStable_iff_spectralRadius_lt_one`). Convergence of matrix
  sequences and series is in the product topology (all norms agree); the proofs bound the powers
  in the `L∞` operator norm (`Matrix.Norms.Operator`) through `LTI.exists_pow_norm_lt_one` and
  `LTI.exists_pow_norm_le_exp`, for `M` and for `Mᵀ` (`Matrix.spectralRadius_transpose`).
* Deterministic linear algebra; that `P_k` is the covariance of a random recursion is proved
  where the recursion is (`theorem/Stochastic/StroboscopicChain.lean`).
* Generic mathematics; no model.

Source: the stationary covariance of a stable vector autoregression (e.g. Brockwell and Davis,
*Time Series: Theory and Methods*, 2nd ed., §11.3; Anderson and Moore, *Optimal Filtering*,
§4.4: `P = F P Fᵀ + G Q Gᵀ`, `P = Σ_j Fʲ G Q Gᵀ (Fʲ)ᵀ` for `|λ_i(F)| < 1`); the discrete
prediction law `Φ P Φᵀ + Q` of `theorem/Estimation/KalmanPredict.lean`.

Results.
* `steinIter` (`P_k = Mᵏ P₀ (Mᵏ)ᵀ + Σ_{j<k} Mʲ Q (Mʲ)ᵀ`), `steinIter_zero`, `steinIter_succ`
  (`P_{k+1} = M P_k Mᵀ + Q`), `eq_steinIter` (every solution of the recursion is `steinIter`).
* `summable_stein`, `statCov` (`Σ = Σ_j Mʲ Q (Mʲ)ᵀ`), `statCov_stein` (`M Σ Mᵀ + Q = Σ`).
* `tendsto_steinIter` — `P_k → Σ` from every `P₀`; `stein_unique` — every solution of
  `S = M S Mᵀ + Q` is `Σ`.
* `statCov_posSemidef` — `Q ⪰ 0` ⇒ `Σ ⪰ 0`.
-/

noncomputable section
namespace powerlib.LinearAlgebra

open Matrix Filter
open scoped Topology Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The solution of `P_{k+1} = M P_k Mᵀ + Q` from `P₀`:
`P_k = Mᵏ P₀ (Mᵏ)ᵀ + Σ_{j<k} Mʲ Q (Mʲ)ᵀ`. -/
def steinIter (M Q P₀ : Matrix X X ℝ) (k : ℕ) : Matrix X X ℝ :=
  M ^ k * P₀ * (M ^ k)ᵀ + ∑ j ∈ Finset.range k, M ^ j * Q * (M ^ j)ᵀ

@[tmio T, powerlib_foundation] theorem steinIter_zero (M Q P₀ : Matrix X X ℝ) :
    steinIter M Q P₀ 0 = P₀ := by
  simp [steinIter]

/-- `P_{k+1} = M P_k Mᵀ + Q`. -/
@[tmio T, powerlib_foundation] theorem steinIter_succ (M Q P₀ : Matrix X X ℝ) (k : ℕ) :
    steinIter M Q P₀ (k + 1) = M * steinIter M Q P₀ k * Mᵀ + Q := by
  have hpow : ∀ (A : Matrix X X ℝ) (j : ℕ),
      M ^ (j + 1) * A * (M ^ (j + 1))ᵀ = M * (M ^ j * A * (M ^ j)ᵀ) * Mᵀ := by
    intro A j
    rw [pow_succ', transpose_mul]
    simp only [Matrix.mul_assoc]
  simp only [steinIter, Finset.sum_range_succ', hpow, Matrix.mul_add, Matrix.add_mul,
    Finset.mul_sum, Finset.sum_mul, pow_zero, Matrix.one_mul, transpose_one, Matrix.mul_one]
  abel

/-- Every solution of `P_{k+1} = M P_k Mᵀ + Q` is `steinIter M Q (P 0)`. -/
@[tmio T, powerlib_foundation] theorem eq_steinIter {M Q : Matrix X X ℝ} {P : ℕ → Matrix X X ℝ}
    (hP : ∀ k, P (k + 1) = M * P k * Mᵀ + Q) (k : ℕ) : P k = steinIter M Q (P 0) k := by
  induction k with
  | zero => rw [steinIter_zero]
  | succ k ih => rw [hP k, ih, steinIter_succ]

/-- Geometric bounds on the powers of `M` and `Mᵀ` for `ρ(M) < 1`. -/
@[tmio T, powerlib_foundation] private theorem exists_pow_bounds {M : Matrix X X ℝ}
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ j : ℕ, ‖M ^ j‖ ≤ C * r ^ j ∧ ‖(M ^ j)ᵀ‖ ≤ C * r ^ j := by
  have hMt : spectralRadius ℂ ((Mᵀ).map (algebraMap ℝ ℂ)) < 1 := by
    rw [Matrix.transpose_map, Matrix.spectralRadius_transpose]; exact hM
  obtain ⟨m₁, hm₁, hl₁⟩ := LTI.exists_pow_norm_lt_one M hM
  obtain ⟨m₂, hm₂, hl₂⟩ := LTI.exists_pow_norm_lt_one Mᵀ hMt
  obtain ⟨C₁, γ₁, hC₁, hγ₁, hb₁⟩ := LTI.exists_pow_norm_le_exp hm₁ hl₁
  obtain ⟨C₂, γ₂, hC₂, hγ₂, hb₂⟩ := LTI.exists_pow_norm_le_exp hm₂ hl₂
  set γ := min γ₁ γ₂ with hγ
  have hγpos : 0 < γ := lt_min hγ₁ hγ₂
  refine ⟨max C₁ C₂, Real.exp (-γ), le_max_of_le_left hC₁, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), fun j => ⟨?_, ?_⟩⟩
  · calc ‖M ^ j‖ ≤ C₁ * Real.exp (-(γ₁ * j)) := hb₁ j
      _ ≤ max C₁ C₂ * Real.exp (-γ) ^ j := by
        rw [← Real.exp_nat_mul]
        gcongr
        · exact le_max_left _ _
        · have : γ ≤ γ₁ := min_le_left _ _
          nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · rw [Matrix.transpose_pow]
    calc ‖Mᵀ ^ j‖ ≤ C₂ * Real.exp (-(γ₂ * j)) := hb₂ j
      _ ≤ max C₁ C₂ * Real.exp (-γ) ^ j := by
        rw [← Real.exp_nat_mul]
        gcongr
        · exact le_max_right _ _
        · have : γ ≤ γ₂ := min_le_right _ _
          nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- `‖Mʲ A (Mʲ)ᵀ‖ ≤ C² ‖A‖ r^{2j}`. -/
@[tmio T, powerlib_foundation] private theorem norm_conj_pow_le {M A : Matrix X X ℝ} {C r : ℝ}
    (hb : ∀ j : ℕ, ‖M ^ j‖ ≤ C * r ^ j ∧ ‖(M ^ j)ᵀ‖ ≤ C * r ^ j) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (j : ℕ) : ‖M ^ j * A * (M ^ j)ᵀ‖ ≤ C ^ 2 * ‖A‖ * (r ^ 2) ^ j := by
  calc ‖M ^ j * A * (M ^ j)ᵀ‖ ≤ ‖M ^ j‖ * ‖A‖ * ‖(M ^ j)ᵀ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (C * r ^ j) * ‖A‖ * (C * r ^ j) := by
        gcongr
        · exact (hb j).1
        · exact (hb j).2
    _ = C ^ 2 * ‖A‖ * (r ^ 2) ^ j := by ring

/-- For `ρ(M) < 1` the series `Σ_j Mʲ Q (Mʲ)ᵀ` converges. -/
@[tmio T, powerlib_foundation] theorem summable_stein {M : Matrix X X ℝ}
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (Q : Matrix X X ℝ) :
    Summable fun j : ℕ => M ^ j * Q * (M ^ j)ᵀ := by
  obtain ⟨C, r, hC, hr, hr1, hb⟩ := exists_pow_bounds hM
  refine Summable.of_norm_bounded (g := fun j : ℕ => C ^ 2 * ‖Q‖ * (r ^ 2) ^ j) ?_
    (norm_conj_pow_le hb hC hr)
  exact (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _

/-- The stationary covariance `Σ = Σ_j Mʲ Q (Mʲ)ᵀ`. -/
def statCov (M Q : Matrix X X ℝ) : Matrix X X ℝ := ∑' j : ℕ, M ^ j * Q * (M ^ j)ᵀ

/-- **The discrete Lyapunov (Stein) equation**: for `ρ(M) < 1`, `M Σ Mᵀ + Q = Σ`. -/
@[tmio T, powerlib_foundation] theorem statCov_stein {M : Matrix X X ℝ}
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (Q : Matrix X X ℝ) :
    M * statCov M Q * Mᵀ + Q = statCov M Q := by
  have hs := summable_stein hM Q
  have hpow : ∀ j : ℕ, M ^ (j + 1) * Q * (M ^ (j + 1))ᵀ = M * (M ^ j * Q * (M ^ j)ᵀ) * Mᵀ := by
    intro j
    rw [pow_succ', transpose_mul]
    simp only [Matrix.mul_assoc]
  have h : statCov M Q = Q + M * statCov M Q * Mᵀ := by
    have h := hs.tsum_eq_zero_add
    simp only [pow_zero, Matrix.one_mul, transpose_one, Matrix.mul_one, hpow] at h
    rw [(hs.mul_left M).tsum_mul_right, hs.tsum_mul_left] at h
    exact h
  rw [add_comm]
  exact h.symm

/-- For `ρ(M) < 1` every iterate `P_k` converges to `Σ`, whatever `P₀`. -/
@[tmio T, powerlib_foundation] theorem tendsto_steinIter {M : Matrix X X ℝ}
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (Q P₀ : Matrix X X ℝ) :
    Tendsto (steinIter M Q P₀) atTop (𝓝 (statCov M Q)) := by
  obtain ⟨C, r, hC, hr, hr1, hb⟩ := exists_pow_bounds hM
  have h0 : Tendsto (fun k : ℕ => M ^ k * P₀ * (M ^ k)ᵀ) atTop (𝓝 0) := by
    have hg : Tendsto (fun k : ℕ => C ^ 2 * ‖P₀‖ * (r ^ 2) ^ k) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith :
        r ^ 2 < 1)).const_mul (C ^ 2 * ‖P₀‖)
      simpa using this
    exact squeeze_zero_norm (norm_conj_pow_le hb hC hr) hg
  have h1 := (summable_stein hM Q).hasSum.tendsto_sum_nat
  have h := h0.add h1
  rw [zero_add] at h
  exact h

/-- **Uniqueness**: for `ρ(M) < 1`, every solution of `S = M S Mᵀ + Q` is `Σ`. -/
@[tmio T, powerlib_foundation] theorem stein_unique {M Q S : Matrix X X ℝ}
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hS : M * S * Mᵀ + Q = S) :
    S = statCov M Q := by
  have hconst : ∀ k, steinIter M Q S k = S := by
    intro k
    induction k with
    | zero => exact steinIter_zero M Q S
    | succ k ih => rw [steinIter_succ, ih, hS]
  have hfun : steinIter M Q S = fun _ => S := funext hconst
  have h := tendsto_steinIter hM Q S
  rw [hfun] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- For `ρ(M) < 1` and `Q ⪰ 0`, the stationary covariance is positive semidefinite (a limit of
the positive semidefinite iterates from `P₀ = 0`). -/
@[tmio T, powerlib_foundation] theorem statCov_posSemidef {M Q : Matrix X X ℝ}
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (hQ : Q.PosSemidef) :
    (statCov M Q).PosSemidef := by
  have hterm : ∀ j : ℕ, (M ^ j * Q * (M ^ j)ᵀ).PosSemidef := fun j => by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.mul_mul_conjTranspose_same (M ^ j)
  have hiter : ∀ k, (steinIter M Q 0 k).PosSemidef := by
    intro k
    simp only [steinIter, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    induction k with
    | zero => simpa using Matrix.PosSemidef.zero
    | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (hterm k)
  exact Matrix.posSemidef_is_closed.mem_of_tendsto (tendsto_steinIter hM Q 0)
    (Eventually.of_forall hiter)

end powerlib.LinearAlgebra
