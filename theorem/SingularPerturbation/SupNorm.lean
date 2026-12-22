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
  `X`; `sq_norm_le_sum`, `norm_dotProduct_le_sum` and `norm_dotProduct_le` for vectors in any
  normed group, resp. normed ring); `‖·‖` is the default sup norm of the product space.
* No definitions, models or dynamics: an inequality between two norms on `ℝᵐ`, kept in a module
  with no library imports so that low modules can use it.

Source: comparison of the Euclidean and sup norms on `ℝᵐ` (`|v|₂² ≤ m ‖v‖∞²`), needed by the
uniform linearization of the boundary layer (`theorem/SingularPerturbation/BoundaryLayer.lean`,
work-sync theory/T-tikhonov.md §1.2) and by the action bound of the gradient-path construction
of `theorem/Stochastic/LargeDeviations.lean` (theory/T-large-deviations.md).

Results.
* `sq_norm_le_sum` — `‖w‖² ≤ Σᵢ ‖wᵢ‖²` for vectors in any normed group (moved here from
  `ParametricResonance.KreinStrongStability`, generalized from `ℂ`).
* `norm_sq_le_dotProduct_self` — `‖v‖² ≤ v ⬝ᵥ v` on any finite index type (moved here from
  `theorem/SingularPerturbation/BoundaryLayer.lean` under its name and generalized from `Fin m`,
  so that the Floquet instability modules use it too).
* `norm_dotProduct_le_sum` — `‖u ⬝ᵥ y‖ ≤ (Σᵢ ‖uᵢ‖) ‖y‖` over any normed ring (its instance
  `Periodic.AndronovWittQuantitative.abs_dotProduct_le_sum_abs_mul_norm` over `ℝ`).
* `norm_dotProduct_le` — `‖v ⬝ᵥ w‖ ≤ |X| ‖v‖ ‖w‖` over any normed ring (its instances
  `KreinStrongStability.norm_star_dotProduct_le` over `ℂ` and `Periodic.abs_dotProduct_le_card`
  over `ℝ`).
* `dotProduct_self_le_card_mul_norm_sq` — `v ⬝ᵥ v ≤ m ‖v‖²` (moved here from
  `theorem/SingularPerturbation/BoundaryLayer.lean`, which imports this module, under its name).

Family and connection conclusions.
* None: a generic inequality, used inside the proofs of other modules.
-/

namespace powerlib.SingularPerturbation
open Matrix

variable {m : ℕ}

/-- `‖w‖² ≤ Σᵢ ‖wᵢ‖²` for the sup norm, on any finite index type and any normed group. -/
@[tmio T, powerlib_foundation] theorem sq_norm_le_sum {X : Type*} [Fintype X] {E : Type*}
    [SeminormedAddCommGroup E] (w : X → E) : ‖w‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖w‖ ≤ √(∑ i, ‖w i‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun i => ‖w i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  calc ‖w‖ ^ 2 ≤ √(∑ i, ‖w i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt hs

/-- `‖v‖² ≤ |v|²` for the sup norm, on any finite index type (the converse bound on `Fin m` is
`dotProduct_self_le_card_mul_norm_sq`; `sq_norm_le_sum`). -/
@[tmio T, powerlib_foundation] theorem norm_sq_le_dotProduct_self {X : Type*} [Fintype X]
    (v : X → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v :=
  (sq_norm_le_sum v).trans_eq
    (Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq])

/-- `‖u ⬝ᵥ y‖ ≤ (Σᵢ ‖uᵢ‖) ‖y‖` for the sup norm of `y`, over any normed ring. -/
@[tmio T, powerlib_foundation] theorem norm_dotProduct_le_sum {X : Type*} [Fintype X]
    {R : Type*} [SeminormedRing R] (u y : X → R) : ‖u ⬝ᵥ y‖ ≤ (∑ i, ‖u i‖) * ‖y‖ := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _))

/-- `‖v ⬝ᵥ w‖ ≤ |X| ‖v‖ ‖w‖` for the sup norm, over any normed ring. -/
@[tmio T, powerlib_foundation] theorem norm_dotProduct_le {X : Type*} [Fintype X] {R : Type*}
    [SeminormedRing R] (v w : X → R) : ‖v ⬝ᵥ w‖ ≤ Fintype.card X * (‖v‖ * ‖w‖) := by
  refine (norm_dotProduct_le_sum v w).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ∑ i, ‖v i‖ ≤ ∑ _i : X, ‖v‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm v i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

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
