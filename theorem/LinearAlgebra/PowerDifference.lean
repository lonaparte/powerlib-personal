import theorem.Attributes
import dependencies.Mathlib

/-! # The difference of two powers in a normed ring (foundation)

In a seminormed ring with `‖1‖ = 1`, the telescoping identity
`xʲ⁺¹ − yʲ⁺¹ = x (xʲ − yʲ) + (x − y) yʲ` bounds the difference of two powers by the difference of
the bases: `‖xʲ − yʲ‖ ≤ j Mʲ⁻¹ ‖x − y‖` whenever `‖x‖, ‖y‖ ≤ M`. The ring need not be
commutative (matrices, operators), and the bound needs no `M ≥ 1`.

Scope.
* `SeminormedRing 𝔸` with `NormOneClass 𝔸` (complex numbers, matrices with an operator norm,
  bounded operators); no model family.

Source: the telescoping identity of `xʲ − yʲ`; Mathlib `abs_pow_sub_pow_le` is the ordered-ring
analogue (`|aⁿ − bⁿ| ≤ |a − b| n max(|a|, |b|)ⁿ⁻¹`). Read by
`theorem/Map/NeimarkSackerHigher.lean` (on `ℂ`) and by `Averaging.norm_pow_sub_pow_le`
(`theorem/Averaging/StateSpaceAveraging.lean`: `‖Mᵏ − Pᵏ‖ ≤ k Bᵏ ‖M − P‖` for `B ≥ 1`).

Results.
* `norm_pow_sub_pow_le` — `‖xʲ − yʲ‖ ≤ j Mʲ⁻¹ ‖x − y‖` for `‖x‖, ‖y‖ ≤ M`.

Corrections.
None.

Family and connection conclusions.
None: static estimates in normed rings.
-/

namespace powerlib.LinearAlgebra

/-- **The difference of two powers.** In a seminormed ring with `‖1‖ = 1`,
`‖xʲ − yʲ‖ ≤ j Mʲ⁻¹ ‖x − y‖` whenever `‖x‖, ‖y‖ ≤ M` (telescoping
`xʲ⁺¹ − yʲ⁺¹ = x (xʲ − yʲ) + (x − y) yʲ`; no commutativity, no `M ≥ 1`). -/
@[tmio T, powerlib_foundation] theorem norm_pow_sub_pow_le {𝔸 : Type*} [SeminormedRing 𝔸]
    [NormOneClass 𝔸] {x y : 𝔸} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (j : ℕ) :
    ‖x ^ j - y ^ j‖ ≤ j * M ^ (j - 1) * ‖x - y‖ := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hyj : ‖y ^ j‖ ≤ M ^ j :=
      (norm_pow_le y j).trans (pow_le_pow_left₀ (norm_nonneg _) hy j)
    rw [e]
    calc ‖x * (x ^ j - y ^ j) + (x - y) * y ^ j‖
        ≤ ‖x‖ * ‖x ^ j - y ^ j‖ + ‖x - y‖ * ‖y ^ j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * (j * M ^ (j - 1) * ‖x - y‖) + ‖x - y‖ * M ^ j :=
          add_le_add (mul_le_mul hx ih (norm_nonneg _) hM)
            (mul_le_mul_of_nonneg_left hyj (norm_nonneg _))
      _ = (j + 1 : ℕ) * M ^ (j + 1 - 1) * ‖x - y‖ := by
          rcases j with _ | j
          · simp
          · rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
            push_cast
            ring

end powerlib.LinearAlgebra
