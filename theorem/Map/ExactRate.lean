import theorem.LTI.PowerBounded
import theorem.LinearAlgebra.EigenIndex

/-! # Maps at the rate of their linear part: attained exactly when the linear part is power bounded

Let `F` fix `p` with a quadratic Taylor remainder, `F(p + e) = p + D e + R(e)`,
`‖R(e)‖ ≤ c ‖e‖²` for `‖e‖ ≤ r`. If every eigenvalue of `D` lies inside the disk of radius
`ρ < 1`, the iterates converge at every rate `q > ρ`; at the rate `ρ` itself,
`‖Fᵏ(ξ) − p‖ ≤ C ρᵏ ‖ξ − p‖` near `p`, they converge **exactly when `D` is power bounded at
`ρ`**, `‖Dᵏ‖ ≤ M ρᵏ`, i.e. when the eigenvalues of modulus `ρ` are semisimple
(`theorem/LTI/PowerBounded.lean`).

* **Sufficiency** (`norm_iterate_sub_le_of_norm_pow_le`): variation of constants,
  `Fᵏ(ξ) − p = Dᵏ e₀ + Σ_{j<k} D^{k−1−j} R(e_j)` (`iterate_sub_eq_add_sum`), and induction on
  `k`: if `‖e_j‖ ≤ 2M ρʲ ‖e₀‖` for `j < k` then
  `‖e_k‖ ≤ M ρᵏ ‖e₀‖ + 4cM³ ‖e₀‖² Σ_{j<k} ρ^{k−1−j} ρ^{2j} ≤ M ρᵏ ‖e₀‖ (1 + 4cM² ‖e₀‖/(ρ(1 − ρ)))`.
  For `2Mδ ≤ r` and `4cM²δ ≤ ρ(1 − ρ)` every `ξ` with `‖ξ − p‖ ≤ δ` has
  `‖Fᵏ(ξ) − p‖ ≤ 2M ρᵏ ‖ξ − p‖`: the remainders are summed against the linear rate, and the
  quadratic order makes the sum of `ρ^{k−1−j} ρ^{2j}` comparable with `ρᵏ` (the sum diverges
  relative to `ρᵏ` only when `ρ ≥ 1`).
* **Necessity** (`norm_pow_le_of_norm_iterate_le`): the iterate `Fᵏ` has the derivative `Dᵏ` at
  `p` (Mathlib `HasFDerivAt.iterate`), and a bound `‖Fᵏ(ξ) − p‖ ≤ C ρᵏ ‖ξ − p‖` on a ball bounds
  the derivative (Mathlib `HasFDerivAt.le_of_lip'`): `‖Dᵏ‖ ≤ C ρᵏ`.
* **The criterion** (`exists_norm_iterate_le_iff`, `exists_norm_iterate_le_iff_spectrum`).
* At `ρ = 0` the criterion fails: `F(x) = x²` on `ℝ` has `D = 0`, power bounded at `0`, but no
  iterate reaches `0` in finite time (`not_exists_norm_iterate_le_zero`).

Scope.
* Maps of `Fin n → ℝ` with the sup norm, matrices with the `L∞` operator norm. The remainder bound
  `‖F ξ − p − D (ξ − p)‖ ≤ c ‖ξ − p‖²` on the closed ball of radius `r` (it holds for `F` of
  class `C²`, or differentiable with Lipschitz derivative, near `p`); it forces `F p = p` and the
  derivative `D` at `p`. Only `0 < ρ < 1` is treated. A remainder that is only `o(‖ξ − p‖)` (`F`
  of class `C¹`) is in general not enough for the rate `ρ` itself (for `F(x) = ρ x (1 +
  1/log(1/|x|))` near `0` the iterates grow like `ρᵏ k^{1/log(1/ρ)}`; this `C¹` map attains
  every rate `q > ρ` but not `ρ`: `theorem/Map/ExactRateCounterexample.lean`) and is not
  treated; the rates `q > ρ` then still follow (`AndronovWittRate.exists_contraction_of_spectrum`).
* The constants are explicit: the radius `δ` and the gain `2M`.
* Generic mathematics; no model family.

Source: variation of constants for maps (the discrete Grönwall argument of, e.g., Hartman,
*Ordinary Differential Equations*, Ch. IX, and the discrete Perron theorem: exponential stability
of a fixed point at the exact rate of its linearization); the open item of
`theorem/Periodic/AndronovWittRate.lean` (Scope: the rate `−log ρ/T` is not decided).

Results.
* `eq_pow_mulVec_add_sum`, `iterate_sub_eq_add_sum` — variation of constants.
* `norm_iterate_sub_le_of_norm_pow_le` — sufficiency, with explicit `δ` and gain `2M`.
* `iterate_sub_iterate_eq_add_sum`, `norm_iterate_sub_iterate_le_of_norm_pow_le` — the two-point
  forms: for `F p = p` and a two-point remainder `‖F ξ − F ξ' − D (ξ − ξ')‖ ≤ c s ‖ξ − ξ'‖`, the
  differences contract, `‖Fᵏ ξ − Fᵏ ξ'‖ ≤ 2M ρᵏ ‖ξ − ξ'‖`.
* `norm_pow_le_of_norm_iterate_le` — necessity, through the derivative `Dᵏ` of `Fᵏ`.
* `hasFDerivAt_of_norm_sub_le_sq` — a quadratic remainder gives the derivative.
* **The theorem** `exists_norm_iterate_le_iff` (with `‖Dᵏ‖ ≤ M ρᵏ`),
  `exists_norm_iterate_le_iff_spectrum` (with the eigenvalues of `D`).
* `not_exists_norm_iterate_le_zero` — the criterion fails at `ρ = 0`.

Corrections.
None: the rate of the linear part, which `theorem/Periodic/AndronovWittRate.lean` leaves open.
-/

noncomputable section
namespace powerlib.Map

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- **Variation of constants for a linear recursion.** If `u_{j+1} = D u_j + r_j` for every `j`,
then `u_k = Dᵏ u_0 + Σ_{j<k} D^{k−1−j} r_j`. -/
@[tmio T, powerlib_foundation] theorem eq_pow_mulVec_add_sum (D : Matrix (Fin n) (Fin n) ℝ)
    {u r : ℕ → Fin n → ℝ} (h : ∀ j, u (j + 1) = D *ᵥ u j + r j) (k : ℕ) :
    u k = D ^ k *ᵥ u 0 + ∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ r j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h k, ih, Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
      add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    have := Finset.mem_range.1 hj
    omega

/-- **Variation of constants for a map.** For every `F`, `p`, `D`,
`Fᵏ(ξ) − p = Dᵏ (ξ − p) + Σ_{j<k} D^{k−1−j} (F(Fʲ ξ) − p − D (Fʲ ξ − p))`. -/
@[tmio T, powerlib_foundation] theorem iterate_sub_eq_add_sum (F : (Fin n → ℝ) → Fin n → ℝ)
    (p : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (k : ℕ) :
    F^[k] ξ - p = D ^ k *ᵥ (ξ - p) + ∑ j ∈ Finset.range k,
      D ^ (k - 1 - j) *ᵥ (F (F^[j] ξ) - p - D *ᵥ (F^[j] ξ - p)) :=
  eq_pow_mulVec_add_sum D (u := fun j => F^[j] ξ - p)
    (fun j => by simp only [Function.iterate_succ_apply']; abel) k

/-- **Decay at the rate `ρ` of a power-bounded linear part.** Let `F` have the quadratic
remainder `‖F ξ − p − D (ξ − p)‖ ≤ c ‖ξ − p‖²` on `‖ξ − p‖ ≤ r`, and let `‖Dᵏ‖ ≤ M ρᵏ` for all
`k`, `0 < ρ < 1`, `M ≥ 0`. If `2Mδ ≤ r` and `4cM²δ ≤ ρ (1 − ρ)`, every `ξ` with `‖ξ − p‖ ≤ δ`
satisfies `‖Fᵏ ξ − p‖ ≤ 2M ρᵏ ‖ξ − p‖` for all `k`. -/
@[tmio T, powerlib_foundation] theorem norm_iterate_sub_le_of_norm_pow_le
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    {r c M ρ δ : ℝ} (hc : 0 ≤ c)
    (hrem : ∀ ξ, ‖ξ - p‖ ≤ r → ‖F ξ - p - D *ᵥ (ξ - p)‖ ≤ c * ‖ξ - p‖ ^ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hM : 0 ≤ M) (hpow : ∀ k : ℕ, ‖D ^ k‖ ≤ M * ρ ^ k)
    (hδr : 2 * M * δ ≤ r) (hδc : 4 * c * M ^ 2 * δ ≤ ρ * (1 - ρ)) {ξ : Fin n → ℝ}
    (hξ : ‖ξ - p‖ ≤ δ) (k : ℕ) : ‖F^[k] ξ - p‖ ≤ 2 * M * ρ ^ k * ‖ξ - p‖ := by
  set d := ‖ξ - p‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  -- the remainders along the orbit
  have hR : ∀ j ∈ Finset.range k, ‖F (F^[j] ξ) - p - D *ᵥ (F^[j] ξ - p)‖ ≤
      c * (2 * M * ρ ^ j * d) ^ 2 := fun j hj => by
    have hjk := ih j (Finset.mem_range.1 hj)
    have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hball : ‖F^[j] ξ - p‖ ≤ r := by
      refine hjk.trans (le_trans ?_ hδr)
      have : 2 * M * ρ ^ j ≤ 2 * M := by nlinarith
      nlinarith
    refine (hrem _ hball).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact pow_le_pow_left₀ (norm_nonneg _) hjk 2
  -- the geometric sum
  set S := ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (ρ ^ j) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hρS : ρ * S ≤ ρ ^ k / (1 - ρ) := by
    have e : ρ * S = ρ ^ k * ∑ j ∈ Finset.range k, ρ ^ j := by
      rw [hS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [← pow_mul, ← mul_assoc, ← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le k)
    rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
    exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg hρ0.le j)
      (summable_geometric_of_lt_one hρ0.le hρ1)
  have hsum : ‖∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
      (F (F^[j] ξ) - p - D *ᵥ (F^[j] ξ - p))‖ ≤ 4 * c * M ^ 3 * d ^ 2 * S := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    calc ‖D ^ (k - 1 - j)‖ * ‖F (F^[j] ξ) - p - D *ᵥ (F^[j] ξ - p)‖
        ≤ (M * ρ ^ (k - 1 - j)) * (c * (2 * M * ρ ^ j * d) ^ 2) :=
          mul_le_mul (hpow _) (hR j hj) (norm_nonneg _) (by positivity)
      _ = 4 * c * M ^ 3 * d ^ 2 * (ρ ^ (k - 1 - j) * (ρ ^ j) ^ 2) := by ring
  -- the nonlinear part is at most the linear part
  have hnl : 4 * c * M ^ 3 * d ^ 2 * S ≤ M * ρ ^ k * d := by
    have hpos : 0 < ρ * (1 - ρ) := mul_pos hρ0 h1ρ
    have h1 : (1 - ρ) * (ρ * S) ≤ ρ ^ k := by
      have := mul_le_mul_of_nonneg_left hρS h1ρ.le
      rwa [mul_div_cancel₀ _ h1ρ.ne'] at this
    have h2 : 4 * c * M ^ 2 * d ≤ ρ * (1 - ρ) := (mul_le_mul_of_nonneg_left hξ
      (by positivity)).trans hδc
    have h3 : (4 * c * M ^ 3 * d ^ 2 * S) * (ρ * (1 - ρ)) ≤ (M * ρ ^ k * d) * (ρ * (1 - ρ)) := by
      calc (4 * c * M ^ 3 * d ^ 2 * S) * (ρ * (1 - ρ))
          = (4 * c * M ^ 3 * d ^ 2) * ((1 - ρ) * (ρ * S)) := by ring
        _ ≤ (4 * c * M ^ 3 * d ^ 2) * ρ ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * c * M ^ 2 * d) * (M * ρ ^ k * d) := by ring
        _ ≤ (ρ * (1 - ρ)) * (M * ρ ^ k * d) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (M * ρ ^ k * d) * (ρ * (1 - ρ)) := by ring
    exact le_of_mul_le_mul_right h3 hpos
  rw [iterate_sub_eq_add_sum F p D ξ k]
  calc ‖D ^ k *ᵥ (ξ - p) + ∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
        (F (F^[j] ξ) - p - D *ᵥ (F^[j] ξ - p))‖
      ≤ ‖D ^ k *ᵥ (ξ - p)‖ + ‖∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
        (F (F^[j] ξ) - p - D *ᵥ (F^[j] ξ - p))‖ := norm_add_le _ _
    _ ≤ M * ρ ^ k * d + M * ρ ^ k * d := by
        refine add_le_add ((Matrix.linfty_opNorm_mulVec _ _).trans ?_) (hsum.trans hnl)
        exact mul_le_mul_of_nonneg_right (hpow k) hd0
    _ = 2 * M * ρ ^ k * d := by ring

/-- **Variation of constants for the differences of a map.** For every `F`, `D`,
`Fᵏ(ξ) − Fᵏ(ξ') = Dᵏ (ξ − ξ') + Σ_{j<k} D^{k−1−j} (F(Fʲ ξ) − F(Fʲ ξ') − D (Fʲ ξ − Fʲ ξ'))`. -/
@[tmio T, powerlib_foundation] theorem iterate_sub_iterate_eq_add_sum
    (F : (Fin n → ℝ) → Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (ξ ξ' : Fin n → ℝ) (k : ℕ) :
    F^[k] ξ - F^[k] ξ' = D ^ k *ᵥ (ξ - ξ') + ∑ j ∈ Finset.range k,
      D ^ (k - 1 - j) *ᵥ (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')) :=
  eq_pow_mulVec_add_sum D (u := fun j => F^[j] ξ - F^[j] ξ')
    (fun j => by simp only [Function.iterate_succ_apply']; abel) k

/-- **Contraction of differences at the rate `ρ` of a power-bounded linear part.** Let `F(p) = p`
and let `F` have the two-point remainder `‖F ξ − F ξ' − D (ξ − ξ')‖ ≤ c s ‖ξ − ξ'‖` for
`‖ξ − p‖, ‖ξ' − p‖ ≤ s ≤ r`, and let `‖Dᵏ‖ ≤ M ρᵏ` for all `k`, `0 < ρ < 1`, `M ≥ 0`. If
`2Mδ ≤ r` and `4cM²δ ≤ ρ (1 − ρ)`, any `ξ, ξ'` with `‖ξ − p‖, ‖ξ' − p‖ ≤ δ` satisfy
`‖Fᵏ ξ − Fᵏ ξ'‖ ≤ 2M ρᵏ ‖ξ − ξ'‖` for all `k` (the two-point form of
`Map.norm_iterate_sub_le_of_norm_pow_le`). -/
@[tmio T, powerlib_foundation] theorem norm_iterate_sub_iterate_le_of_norm_pow_le
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    {r c M ρ δ : ℝ} (hc : 0 ≤ c) (hFp : F p = p)
    (hrem : ∀ ξ ξ' s, ‖ξ - p‖ ≤ s → ‖ξ' - p‖ ≤ s → s ≤ r →
      ‖F ξ - F ξ' - D *ᵥ (ξ - ξ')‖ ≤ c * s * ‖ξ - ξ'‖)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hM : 0 ≤ M) (hpow : ∀ k : ℕ, ‖D ^ k‖ ≤ M * ρ ^ k)
    (hδr : 2 * M * δ ≤ r) (hδc : 4 * c * M ^ 2 * δ ≤ ρ * (1 - ρ)) {ξ ξ' : Fin n → ℝ}
    (hξ : ‖ξ - p‖ ≤ δ) (hξ' : ‖ξ' - p‖ ≤ δ) (k : ℕ) :
    ‖F^[k] ξ - F^[k] ξ'‖ ≤ 2 * M * ρ ^ k * ‖ξ - ξ'‖ := by
  have hrem₁ : ∀ ζ, ‖ζ - p‖ ≤ r → ‖F ζ - p - D *ᵥ (ζ - p)‖ ≤ c * ‖ζ - p‖ ^ 2 := fun ζ hζ => by
    have h := hrem ζ p ‖ζ - p‖ le_rfl (by simp) hζ
    rw [hFp] at h
    exact h.trans_eq (by ring)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hξ
  have horb : ∀ ζ, ‖ζ - p‖ ≤ δ → ∀ j : ℕ, ‖F^[j] ζ - p‖ ≤ 2 * M * ρ ^ j * δ := fun ζ hζ j =>
    (norm_iterate_sub_le_of_norm_pow_le hc hrem₁ hρ0 hρ1 hM hpow hδr hδc hζ j).trans
      (mul_le_mul_of_nonneg_left hζ (by positivity))
  set d := ‖ξ - ξ'‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hR : ∀ j ∈ Finset.range k,
      ‖F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')‖ ≤
        c * (2 * M * ρ ^ j * δ) * (2 * M * ρ ^ j * d) := fun j hj => by
    have hjk := ih j (Finset.mem_range.1 hj)
    have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hs : 2 * M * ρ ^ j * δ ≤ r := by
      refine le_trans ?_ hδr
      have : 2 * M * ρ ^ j ≤ 2 * M := by nlinarith
      nlinarith
    refine (hrem _ _ _ (horb ξ hξ j) (horb ξ' hξ' j) hs).trans ?_
    exact mul_le_mul_of_nonneg_left hjk (mul_nonneg hc (by positivity))
  set S := ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (ρ ^ j) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hρS : ρ * S ≤ ρ ^ k / (1 - ρ) := by
    have e : ρ * S = ρ ^ k * ∑ j ∈ Finset.range k, ρ ^ j := by
      rw [hS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [← pow_mul, ← mul_assoc, ← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le k)
    rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
    exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg hρ0.le j)
      (summable_geometric_of_lt_one hρ0.le hρ1)
  have hsum : ‖∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
      (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ'))‖ ≤
        4 * c * M ^ 3 * δ * d * S := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    calc ‖D ^ (k - 1 - j)‖ * ‖F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')‖
        ≤ (M * ρ ^ (k - 1 - j)) * (c * (2 * M * ρ ^ j * δ) * (2 * M * ρ ^ j * d)) :=
          mul_le_mul (hpow _) (hR j hj) (norm_nonneg _) (by positivity)
      _ = 4 * c * M ^ 3 * δ * d * (ρ ^ (k - 1 - j) * (ρ ^ j) ^ 2) := by ring
  have hnl : 4 * c * M ^ 3 * δ * d * S ≤ M * ρ ^ k * d := by
    have hpos : 0 < ρ * (1 - ρ) := mul_pos hρ0 h1ρ
    have h1 : (1 - ρ) * (ρ * S) ≤ ρ ^ k := by
      have := mul_le_mul_of_nonneg_left hρS h1ρ.le
      rwa [mul_div_cancel₀ _ h1ρ.ne'] at this
    have h3 : (4 * c * M ^ 3 * δ * d * S) * (ρ * (1 - ρ)) ≤
        (M * ρ ^ k * d) * (ρ * (1 - ρ)) := by
      calc (4 * c * M ^ 3 * δ * d * S) * (ρ * (1 - ρ))
          = (4 * c * M ^ 3 * δ * d) * ((1 - ρ) * (ρ * S)) := by ring
        _ ≤ (4 * c * M ^ 3 * δ * d) * ρ ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * c * M ^ 2 * δ) * (M * ρ ^ k * d) := by ring
        _ ≤ (ρ * (1 - ρ)) * (M * ρ ^ k * d) :=
            mul_le_mul_of_nonneg_right hδc (by positivity)
        _ = (M * ρ ^ k * d) * (ρ * (1 - ρ)) := by ring
    exact le_of_mul_le_mul_right h3 hpos
  rw [iterate_sub_iterate_eq_add_sum F D ξ ξ' k]
  calc _ ≤ ‖D ^ k *ᵥ (ξ - ξ')‖ + ‖∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
        (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ'))‖ := norm_add_le _ _
    _ ≤ M * ρ ^ k * d + M * ρ ^ k * d := by
        refine add_le_add ((Matrix.linfty_opNorm_mulVec _ _).trans ?_) (hsum.trans hnl)
        exact mul_le_mul_of_nonneg_right (hpow k) hd0
    _ = 2 * M * ρ ^ k * d := by ring

/-- The powers of the continuous linear map of a matrix are the maps of its powers. -/
@[tmio T, powerlib_foundation] private theorem toCLM_pow_apply (D : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (y : Fin n → ℝ) :
    ((Matrix.toLin' D).toContinuousLinearMap ^ k) y = D ^ k *ᵥ y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((Matrix.toLin' D).toContinuousLinearMap ^ k)
      ((Matrix.toLin' D).toContinuousLinearMap y) = _
    rw [ih, pow_succ, ← Matrix.mulVec_mulVec]
    simp

/-- **Necessity: a bound at the rate `ρ` bounds the powers of the derivative.** If `F` fixes `p`
with derivative `D` there and `‖Fᵏ ξ − p‖ ≤ C ρᵏ ‖ξ − p‖` for all `k` and all `ξ` in a ball about
`p` (`C, ρ ≥ 0`), then `‖Dᵏ‖ ≤ C ρᵏ` for all `k`. -/
@[tmio T, powerlib_foundation] theorem norm_pow_le_of_norm_iterate_le
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasFDerivAt F (Matrix.toLin' D).toContinuousLinearMap p) (hFp : F p = p)
    {δ C ρ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hdec : ∀ ξ, ‖ξ - p‖ < δ → ∀ k : ℕ, ‖F^[k] ξ - p‖ ≤ C * ρ ^ k * ‖ξ - p‖) (k : ℕ) :
    ‖D ^ k‖ ≤ C * ρ ^ k := by
  have h := hF.iterate hFp k
  have hle := h.le_of_lip' (C := C * ρ ^ k) (by positivity) (by
    filter_upwards [Metric.ball_mem_nhds p hδ] with ξ hξ
    rw [Function.iterate_fixed hFp]
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    exact hdec ξ hξ k)
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h1 := ((Matrix.toLin' D).toContinuousLinearMap ^ k).le_opNorm y
  rw [toCLM_pow_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- **A quadratic remainder gives the derivative.** If `‖F ξ − p − D (ξ − p)‖ ≤ c ‖ξ − p‖²` on
the ball `‖ξ − p‖ ≤ r`, `r > 0`, then `F p = p` and `F` has the derivative `D` at `p`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_of_norm_sub_le_sq
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ} {r c : ℝ}
    (hr : 0 < r) (hrem : ∀ ξ, ‖ξ - p‖ ≤ r → ‖F ξ - p - D *ᵥ (ξ - p)‖ ≤ c * ‖ξ - p‖ ^ 2) :
    F p = p ∧ HasFDerivAt F (Matrix.toLin' D).toContinuousLinearMap p := by
  have hFp : F p = p := by
    have h := hrem p (by rw [sub_self, norm_zero]; exact hr.le)
    simp only [sub_self, Matrix.mulVec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, norm_le_zero_iff, sub_zero] at h
    exact sub_eq_zero.1 h
  refine ⟨hFp, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : Fin n → ℝ => F (p + h) - F p - (Matrix.toLin' D).toContinuousLinearMap h)
      =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : Fin n → ℝ) hr] with h hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    have := hrem (p + h) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at this
    simp only [hFp, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    exact this
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- **The rate of the linear part is attained exactly when it is power bounded.** Let `F` have
the quadratic remainder `‖F ξ − p − D (ξ − p)‖ ≤ c ‖ξ − p‖²` on `‖ξ − p‖ ≤ r`, `r > 0`, and let
`0 < ρ < 1`. Then the iterates satisfy `‖Fᵏ ξ − p‖ ≤ C ρᵏ ‖ξ − p‖` on some ball about `p` exactly
when `‖Dᵏ‖ ≤ M ρᵏ` for some `M` and all `k`. -/
@[tmio T, powerlib_foundation] theorem exists_norm_iterate_le_iff
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ} {r c ρ : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c)
    (hrem : ∀ ξ, ‖ξ - p‖ ≤ r → ‖F ξ - p - D *ᵥ (ξ - p)‖ ≤ c * ‖ξ - p‖ ^ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∃ δ C : ℝ, 0 < δ ∧ ∀ ξ, ‖ξ - p‖ < δ → ∀ k : ℕ, ‖F^[k] ξ - p‖ ≤ C * ρ ^ k * ‖ξ - p‖) ↔
      ∃ M : ℝ, ∀ k : ℕ, ‖D ^ k‖ ≤ M * ρ ^ k := by
  obtain ⟨hFp, hFD⟩ := hasFDerivAt_of_norm_sub_le_sq hr hrem
  constructor
  · rintro ⟨δ, C, hδ, hdec⟩
    refine ⟨max C 0, norm_pow_le_of_norm_iterate_le hFD hFp hδ (le_max_right _ _) hρ0.le
      fun ξ hξ k => (hdec ξ hξ k).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (pow_nonneg hρ0.le k)) (norm_nonneg _)
  · rintro ⟨M, hM⟩
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hpow : ∀ k : ℕ, ‖D ^ k‖ ≤ M' * ρ ^ k := fun k =>
      (hM k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ0.le k))
    have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
    set δ := min (r / (2 * M' + 1)) (ρ * (1 - ρ) / (4 * c * M' ^ 2 + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδr : 2 * M' * δ ≤ r := by
      have h1 : δ ≤ r / (2 * M' + 1) := min_le_left _ _
      have h2 : (2 * M' + 1) * δ ≤ r := by rwa [le_div_iff₀' (by positivity)] at h1
      nlinarith
    have hδc : 4 * c * M' ^ 2 * δ ≤ ρ * (1 - ρ) := by
      have h1 : δ ≤ ρ * (1 - ρ) / (4 * c * M' ^ 2 + 1) := min_le_right _ _
      have h2 : (4 * c * M' ^ 2 + 1) * δ ≤ ρ * (1 - ρ) := by
        rwa [le_div_iff₀' (by positivity)] at h1
      nlinarith
    exact ⟨δ, 2 * M', hδ0, fun ξ hξ k =>
      norm_iterate_sub_le_of_norm_pow_le hc hrem hρ0 hρ1 hM'0 hpow hδr hδc hξ.le k⟩

/-- **The rate of the linear part, spectral form.** Under the hypotheses of
`exists_norm_iterate_le_iff`, `‖Fᵏ ξ − p‖ ≤ C ρᵏ ‖ξ − p‖` near `p` exactly when every complex
eigenvalue of `D` has modulus `≤ ρ` and every eigenvalue `μ` of modulus `ρ` is semisimple,
`ker (D_ℂ − μ)² = ker (D_ℂ − μ)`. -/
@[tmio T, powerlib_foundation] theorem exists_norm_iterate_le_iff_spectrum
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ} {r c ρ : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c)
    (hrem : ∀ ξ, ‖ξ - p‖ ≤ r → ‖F ξ - p - D *ᵥ (ξ - p)‖ ≤ c * ‖ξ - p‖ ^ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∃ δ C : ℝ, 0 < δ ∧ ∀ ξ, ‖ξ - p‖ < δ → ∀ k : ℕ, ‖F^[k] ξ - p‖ ≤ C * ρ ^ k * ‖ξ - p‖) ↔
      (∀ μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ ρ) ∧
        ∀ μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)), ‖μ‖ = ρ →
          LinearAlgebra.SemisimpleAt (D.map (algebraMap ℝ ℂ)) μ :=
  (exists_norm_iterate_le_iff hr hc hrem hρ0 hρ1).trans (LTI.exists_norm_pow_le_iff_real D hρ0)

/-- **At `ρ = 0` the criterion fails.** The map `F(x) = x²` of `ℝ = Fin 1 → ℝ` has the quadratic
remainder `‖F ξ − 0 − 0 · ξ‖ ≤ ‖ξ‖²` and the derivative `D = 0`, power bounded at `ρ = 0`
(`‖0ᵏ‖ ≤ 0ᵏ`), but no bound `‖Fᵏ ξ‖ ≤ C 0ᵏ ‖ξ‖` holds on any ball: `F(ξ) ≠ 0` for `ξ ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem not_exists_norm_iterate_le_zero :
    (∀ ξ : Fin 1 → ℝ, ‖(fun _ => ξ 0 ^ 2 : Fin 1 → ℝ) - 0 -
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (ξ - 0)‖ ≤ 1 * ‖ξ - 0‖ ^ 2) ∧
    (∀ k : ℕ, ‖(0 : Matrix (Fin 1) (Fin 1) ℝ) ^ k‖ ≤ 1 * 0 ^ k) ∧
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ ξ : Fin 1 → ℝ, ‖ξ - 0‖ < δ → ∀ k : ℕ,
      ‖(fun x : Fin 1 → ℝ => (fun _ => x 0 ^ 2 : Fin 1 → ℝ))^[k] ξ - 0‖ ≤
        C * 0 ^ k * ‖ξ - 0‖ := by
  have hnorm : ∀ x : Fin 1 → ℝ, ‖x‖ = |x 0| := fun x => by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
    · rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  refine ⟨fun ξ => ?_, fun k => ?_, ?_⟩
  · rw [Matrix.zero_mulVec, sub_zero, sub_zero, sub_zero, hnorm, hnorm, one_mul, sq_abs]
    simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, pow_zero, one_mul]
      rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal, hnorm]
      simp
    · rw [zero_pow hk.ne', zero_pow hk.ne', norm_zero, mul_zero]
  · rintro ⟨δ, C, hδ, h⟩
    set ξ : Fin 1 → ℝ := fun _ => min (δ / 2) 1 with hξ
    have hξ0 : 0 < min (δ / 2) 1 := lt_min (by positivity) one_pos
    have hξn : ‖ξ - 0‖ < δ := by
      rw [sub_zero, hnorm, hξ, abs_of_pos hξ0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h1 := h ξ hξn 1
    simp only [Function.iterate_one, sub_zero, pow_one, mul_zero, zero_mul] at h1
    rw [hnorm] at h1
    have : 0 < |min (δ / 2) 1 ^ 2| := by positivity
    linarith
end powerlib.Map
