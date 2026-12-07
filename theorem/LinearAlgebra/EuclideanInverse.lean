import theorem.Attributes
import dependencies.Mathlib
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The Euclidean operators of a matrix and of its inverse (foundation)

For a real square matrix `J` with `det J ≠ 0`, the continuous linear operators
`Matrix.toEuclideanCLM J` and `Matrix.toEuclideanCLM J⁻¹` on `EuclideanSpace ℝ (Fin n)` are
inverse to each other. This is the form in which the inverse Jacobian of a nondegenerate
equilibrium enters Bogoliubov's theorem on periodic orbits (`Averaging.exists_periodic_orbit`,
hypotheses `A (B v) = v`, `B (A v) = v`).

Scope.
* Generic linear algebra of real square matrices; no model family.

Source: `Matrix.toEuclideanCLM` is a star-algebra equivalence (Mathlib,
`Mathlib/Analysis/CStarAlgebra/Matrix.lean`), so it maps `J J⁻¹ = J⁻¹ J = 1`
(`Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`) to the identity operator.

Results.
* `toEuclideanCLM_inv_apply` — `J (J⁻¹ v) = v` and `J⁻¹ (J v) = v` as Euclidean operators.

Corrections.
None.

Family and connection conclusions.
None: static linear algebra.
-/

namespace powerlib.LinearAlgebra

/-- **The Euclidean operators of `J` and `J⁻¹` are inverse to each other** when `det J ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem toEuclideanCLM_inv_apply {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.det ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J⁻¹ v) = v ∧
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J⁻¹
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J v) = v := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J *
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  have h2 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J⁻¹ *
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) J = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]
  exact ⟨DFunLike.congr_fun h1 v, DFunLike.congr_fun h2 v⟩

end powerlib.LinearAlgebra
