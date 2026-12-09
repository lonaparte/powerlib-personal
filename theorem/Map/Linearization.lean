import theorem.LTI.Discrete
import theorem.Map.Basic
import theorem.Port.Defs
import theorem.Linear.Plant

/-! # Linearization of maps

The first theorems of the map semantics: a map whose Jacobian at a fixed point is Schur stable is
locally exponentially stable there. Only differentiability at the fixed point is needed. The
instability side (one Jacobian eigenvalue outside the closed unit disk) is
`theorem/Map/LinearReading.lean` (`unstable_of_eigenvalue`, `unstable_of_inverse_schurStable`).

Scope. Maps `F : ℝⁿ → ℝⁿ` differentiable at a fixed point; Schur stability of a real matrix as in
`theorem/LTI/Discrete.lean`; operator norms on `ℝⁿ = EuclideanSpace ℝ (Fin n)`; no model.

Source: the map semantics (`theorem/Map/Defs.lean`); work-sync `theory/T-numerical-integration.md`
§2.7 (the discrete recursion `x_{k+1} = R(hA) x_k`).

Results.
* `pow_bound_toEuclideanCLM`, `exists_pow_norm_toEuclideanCLM_lt_one`: Schur stability of `A`
  gives `‖A^k‖ ≤ C ρ^k` as operators on `ℝⁿ` (`LTI.SchurStable.exists_pow_bound`), hence a power
  of norm below one.
* `locallyExponentiallyStable_of_pow_norm_lt_one`: a map differentiable at a fixed point whose
  derivative has a contractive power is locally exponentially stable (abstract form; the
  contraction of one block of steps is spread over the steps by `LTI.exp_neg_pow_div_le`).
* `locallyExponentiallyStable_of_schurStable` (main): `HasFDerivAt F A x`, `F x = x`, `A` Schur
  ⇒ `Map.LocallyExponentiallyStable F x`; for the zero-input map of a discrete system this is
  the sentence `(Sentence.flow .locallyExponentiallyStable).holds (Behaviour.discrete s)`, by
  definition.
* `globallyExponentiallyStable_of_schurStable`: the linear map of a Schur matrix is globally
  exponentially stable at the origin.
* `eventually_norm_sub_ge`: near a fixed point a map differentiable there is bounded below by its
  derivative minus `ε`. -/

noncomputable section

namespace powerlib.Map

open Filter Topology Matrix

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

open scoped Matrix.Norms.Operator in
/-- Schur stability gives a geometric bound on the operator norms of the powers (the matrix bound
`LTI.SchurStable.exists_pow_bound` read through the coordinate equivalence of `ℝⁿ`). -/
@[tmio T, powerlib_foundation] theorem pow_bound_toEuclideanCLM {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : LTI.SchurStable A) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖Linear.op A ^ k‖ ≤ C * ρ ^ k := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := hA.exists_pow_bound
  let e₁ : ℝⁿ →L[ℝ] (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ : ℝⁿ →L[ℝ] (Fin n → ℝ))
  let e₂ : (Fin n → ℝ) →L[ℝ] ℝⁿ :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ)
  refine ⟨‖e₂‖ * C * ‖e₁‖, ρ, by positivity, hρ0, hρ1, fun k => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw : (Linear.op A ^ k) w = e₂ ((A ^ k) *ᵥ e₁ w) := by
    rw [Linear.op, ← map_pow]
    rfl
  calc ‖(Linear.op A ^ k) w‖ = ‖e₂ ((A ^ k) *ᵥ e₁ w)‖ := by rw [hw]
    _ ≤ ‖e₂‖ * (‖A ^ k‖ * ‖e₁ w‖) :=
        (e₂.le_opNorm _).trans (by gcongr; exact Matrix.linfty_opNorm_mulVec _ _)
    _ ≤ ‖e₂‖ * (C * ρ ^ k * (‖e₁‖ * ‖w‖)) := by gcongr; exacts [hb k, e₁.le_opNorm w]
    _ = ‖e₂‖ * C * ‖e₁‖ * ρ ^ k * ‖w‖ := by ring

/-- Schur stability gives a power of operator norm below one. -/
@[tmio T, powerlib_foundation] theorem exists_pow_norm_toEuclideanCLM_lt_one
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : LTI.SchurStable A) :
    ∃ m : ℕ, 0 < m ∧ ‖Linear.op A ^ m‖ < 1 := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hb⟩ := pow_bound_toEuclideanCLM hA
  have hlim : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  obtain ⟨m, hm1, hm0⟩ :=
    ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop 0)).exists
  exact ⟨m, hm0, (hb m).trans_lt hm1⟩

/-- Near a fixed point, a map differentiable there is bounded by its derivative plus `ε`. -/
@[tmio T, powerlib_foundation] theorem eventually_norm_sub_le {G : ℝⁿ → ℝⁿ} {L : ℝⁿ →L[ℝ] ℝⁿ}
    {x : ℝⁿ} (hG : HasFDerivAt G L x) (hx : G x = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖G y - x‖ ≤ (‖L‖ + ε) * ‖y - x‖ := by
  filter_upwards [hG.isLittleO.def hε] with y hy
  rw [hx] at hy
  calc ‖G y - x‖ = ‖(G y - x - L (y - x)) + L (y - x)‖ := by congr 1; abel
    _ ≤ ‖G y - x - L (y - x)‖ + ‖L (y - x)‖ := norm_add_le _ _
    _ ≤ ε * ‖y - x‖ + ‖L‖ * ‖y - x‖ := add_le_add hy (L.le_opNorm _)
    _ = (‖L‖ + ε) * ‖y - x‖ := by ring

/-- A map differentiable at a fixed point, whose derivative has a power of norm below one, is
locally exponentially stable there. -/
@[tmio T, powerlib_foundation] theorem locallyExponentiallyStable_of_pow_norm_lt_one {F : ℝⁿ → ℝⁿ}
    {L : ℝⁿ →L[ℝ] ℝⁿ} {x : ℝⁿ} (hF : HasFDerivAt F L x) (hx : F x = x) {m : ℕ} (hm : 0 < m)
    (hL : ‖L ^ m‖ < 1) : LocallyExponentiallyStable F x := by
  set q : ℝ := (‖L ^ m‖ + 1) / 2 with hq
  have hq0 : 0 < q := by have := norm_nonneg (L ^ m); rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  set K : ℝ := 1 + ∑ j ∈ Finset.range m, (‖L ^ j‖ + 1) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ j ∈ Finset.range m, (‖L ^ j‖ + 1) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  -- one block of `m` steps contracts by `q` near `x`
  have hcon : ∀ᶠ y in 𝓝 x, ‖F^[m] y - x‖ ≤ q * ‖y - x‖ := by
    have hε : 0 < (1 - ‖L ^ m‖) / 2 := by linarith
    filter_upwards [eventually_norm_sub_le (hF.iterate hx m) (Function.iterate_fixed hx m) hε]
      with y hy
    calc ‖F^[m] y - x‖ ≤ (‖L ^ m‖ + (1 - ‖L ^ m‖) / 2) * ‖y - x‖ := hy
      _ = q * ‖y - x‖ := by rw [hq]; ring
  -- fewer than `m` steps grow by at most `K` near `x`
  have hbd : ∀ᶠ y in 𝓝 x, ∀ j : Fin m, ‖F^[j] y - x‖ ≤ K * ‖y - x‖ := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [eventually_norm_sub_le (hF.iterate hx j) (Function.iterate_fixed hx j)
      one_pos] with y hy
    refine hy.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : ‖L ^ (j : ℕ)‖ + 1 ≤ ∑ i ∈ Finset.range m, (‖L ^ i‖ + 1) :=
      Finset.single_le_sum (f := fun i => ‖L ^ i‖ + 1) (fun i _ => by positivity)
        (Finset.mem_range.mpr j.isLt)
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hcon.and hbd)
  -- `q = e^{−γ}`; a block of `m` steps contracts by `e^{−γ}`, one step by `e^{−γ/m}`
  set γ : ℝ := -Real.log q with hγ
  have hγ0 : 0 < γ := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hqγ : Real.exp (-γ) = q := by rw [hγ, neg_neg, Real.exp_log hq0]
  refine ⟨r, K * Real.exp γ, Real.exp (-(γ / m)), hr,
    one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_exp hγ0.le), (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hγ0 (Nat.cast_pos.mpr hm))),
    fun y hy k => ?_⟩
  -- the orbit at multiples of `m`
  have hmul : ∀ i : ℕ, ‖F^[m * i] y - x‖ ≤ q ^ i * ‖y - x‖ ∧ dist (F^[m * i] y) x < r := by
    intro i
    induction i with
    | zero => simpa [dist_eq_norm] using hy
    | succ i ih =>
      have hstep := (hball ih.2).1
      have hle : ‖F^[m * (i + 1)] y - x‖ ≤ q ^ (i + 1) * ‖y - x‖ := by
        rw [show m * (i + 1) = m + m * i by ring, Function.iterate_add_apply]
        calc ‖F^[m] (F^[m * i] y) - x‖ ≤ q * ‖F^[m * i] y - x‖ := hstep
          _ ≤ q * (q ^ i * ‖y - x‖) := by gcongr; exact ih.1
          _ = q ^ (i + 1) * ‖y - x‖ := by ring
      refine ⟨hle, ?_⟩
      rw [dist_eq_norm]
      calc ‖F^[m * (i + 1)] y - x‖ ≤ q ^ (i + 1) * ‖y - x‖ := hle
        _ ≤ 1 * ‖y - x‖ := by gcongr; exact pow_le_one₀ hq0.le hq1.le
        _ < r := by simpa [dist_eq_norm] using hy
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < m ∧ k = j + m * i :=
    ⟨k / m, k % m, Nat.mod_lt k hm, (Nat.mod_add_div k m).symm⟩
  have h1 : ‖F^[j + m * i] y - x‖ ≤ K * (q ^ i * ‖y - x‖) := by
    rw [Function.iterate_add_apply]
    calc ‖F^[j] (F^[m * i] y) - x‖ ≤ K * ‖F^[m * i] y - x‖ := (hball (hmul i).2).2 ⟨j, hj⟩
      _ ≤ K * (q ^ i * ‖y - x‖) := by gcongr; exact (hmul i).1
  have h2 : q ^ i ≤ Real.exp γ * Real.exp (-(γ / m)) ^ (j + m * i) := by
    have := LTI.exp_neg_pow_div_le hγ0.le hm (j + m * i)
    rwa [hqγ, Nat.add_mul_div_left j i hm, Nat.div_eq_of_lt hj, zero_add] at this
  calc ‖F^[j + m * i] y - x‖ ≤ K * (q ^ i * ‖y - x‖) := h1
    _ ≤ K * (Real.exp γ * Real.exp (-(γ / m)) ^ (j + m * i) * ‖y - x‖) := by gcongr
    _ = K * Real.exp γ * Real.exp (-(γ / m)) ^ (j + m * i) * ‖y - x‖ := by ring

/-- **Linearization of maps.** A map with a fixed point `x`, differentiable at `x` with a Schur
stable Jacobian matrix `A`, is locally exponentially stable at `x`. -/
@[tmio T, powerlib_foundation] theorem locallyExponentiallyStable_of_schurStable {F : ℝⁿ → ℝⁿ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : ℝⁿ} (hF : HasFDerivAt F (Linear.op A) x) (hx : F x = x)
    (hA : LTI.SchurStable A) : LocallyExponentiallyStable F x := by
  obtain ⟨m, hm, hlt⟩ := exists_pow_norm_toEuclideanCLM_lt_one hA
  exact locallyExponentiallyStable_of_pow_norm_lt_one hF hx hm hlt

/-- The linear map of a Schur matrix is globally exponentially stable at the origin. -/
@[tmio T, powerlib_foundation] theorem globallyExponentiallyStable_of_schurStable
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : LTI.SchurStable A) :
    GloballyExponentiallyStable (Linear.op A) 0 := by
  obtain ⟨C, ρ, -, hρ0, hρ1, hb⟩ := pow_bound_toEuclideanCLM hA
  refine ⟨map_zero _, -Real.log ρ, neg_pos.mpr (Real.log_neg hρ0 hρ1), C, fun y k => ?_⟩
  rw [sub_zero, sub_zero, ← FunLike.coe_pow_eq_iterate, neg_neg, mul_comm (Real.log ρ),
    Real.exp_nat_mul, Real.exp_log hρ0]
  calc ‖(Linear.op A ^ k) y‖ ≤ ‖Linear.op A ^ k‖ * ‖y‖ := (Linear.op A ^ k).le_opNorm y
    _ ≤ C * ρ ^ k * ‖y‖ := by gcongr; exact hb k

/-! ## A lower bound near a fixed point -/

/-- Near a fixed point, a map differentiable there is bounded below by its derivative minus `ε`. -/
@[tmio T, powerlib_foundation] theorem eventually_norm_sub_ge {G : ℝⁿ → ℝⁿ} {L : ℝⁿ →L[ℝ] ℝⁿ}
    {x : ℝⁿ} (hG : HasFDerivAt G L x) (hx : G x = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖L (y - x)‖ - ε * ‖y - x‖ ≤ ‖G y - x‖ := by
  filter_upwards [hG.isLittleO.def hε] with y hy
  rw [hx] at hy
  have : ‖L (y - x)‖ ≤ ‖G y - x‖ + ‖G y - x - L (y - x)‖ := by
    calc ‖L (y - x)‖ = ‖(G y - x) - (G y - x - L (y - x))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

end powerlib.Map
