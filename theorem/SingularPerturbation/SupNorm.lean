import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import theorem.Attributes

/-! # Dot product and sup norm on `Fin m → ℝ` (foundation)

The Euclidean square `|v|² = v ⬝ᵥ v` of a real vector is at least the square of its sup norm and
at most `m` times it.

Scope.
* Real vectors `v : Fin m → ℝ`, any `m` (the lower bound for `v : X → ℝ`, any finite index type
  `X`); `‖·‖` is the default sup norm of the product space.
* No definitions, models or dynamics: an inequality between two norms on `ℝᵐ`, kept in a module
  with no library imports so that low modules can use it.

Source: comparison of the Euclidean and sup norms on `ℝᵐ` (`|v|₂² ≤ m ‖v‖∞²`), needed by the
uniform linearization of the boundary layer (`theorem/SingularPerturbation/BoundaryLayer.lean`,
work-sync theory/T-tikhonov.md §1.2) and by the action bound of the gradient-path construction
of `theorem/Stochastic/LargeDeviations.lean` (theory/T-large-deviations.md).

Results.
* `norm_sq_le_dotProduct_self` — `‖v‖² ≤ v ⬝ᵥ v` on any finite index type (moved here from
  `theorem/SingularPerturbation/BoundaryLayer.lean` under its name and generalized from `Fin m`,
  so that the Floquet instability modules use it too).
* `dotProduct_self_le_card_mul_norm_sq` — `v ⬝ᵥ v ≤ m ‖v‖²` (moved here from
  `theorem/SingularPerturbation/BoundaryLayer.lean`, which imports this module, under its name).

Family and connection conclusions.
* None: a generic inequality, used inside the proofs of other modules.
-/

namespace powerlib.SingularPerturbation
open Matrix

variable {m : ℕ}

/-- `‖v‖² ≤ |v|²` for the sup norm, on any finite index type (the converse bound on `Fin m` is
`dotProduct_self_le_card_mul_norm_sq`). -/
@[tmio T, powerlib_foundation] theorem norm_sq_le_dotProduct_self {X : Type*} [Fintype X]
    (v : X → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hs : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : v i ^ 2 = v i * v i := sq _
    rw [this]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hs 2
    _ = v ⬝ᵥ v := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

/-- `|v|² ≤ m ‖v‖²` (sup norm). -/
@[tmio T, powerlib_foundation] theorem dotProduct_self_le_card_mul_norm_sq (v : Fin m → ℝ) :
    v ⬝ᵥ v ≤ m * ‖v‖ ^ 2 := by
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    have h2 := abs_nonneg (v i)
    nlinarith [abs_mul_abs_self (v i)]
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin m, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = m * ‖v‖ ^ 2 := by simp

end powerlib.SingularPerturbation
