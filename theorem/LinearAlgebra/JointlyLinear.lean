import dependencies.Mathlib
import theorem.Attributes

/-! # A jointly linear state–input map is a matrix pair `A x + B u`

A map `L : (n → K) → (m → K) → (k → K)` that is additive and homogeneous in the pair `(x, u)` is
`L x u = A x + B u`, with the columns `A e_j = L e_j 0` and `B e_j = L 0 e_j`. When `L` is the
reading over a field `K ⊇ ℝ` of a real map `L₀` (it commutes with `algebraMap ℝ K`), `A` and `B`
are the real matrices of `L₀` mapped into `K`. This identifies a linearized model written as block
equations with its state-space matrices once, for every field of coefficients (`ℝ` in the time
domain, `ℂ` for transfer matrices and admittances).

Scope.
* Generic linear algebra over a field `K` (and `ℝ`-algebras `K`), finite index types; no model.

Source: the standard matrix of a linear map (Mathlib `LinearMap.toMatrix'`,
`LinearMap.toMatrix'_mulVec`).

Results.
* `eq_mulVec_add_mulVec` — `L x u = A x + B u` with `A = of (i j ↦ L e_j 0 i)` and
  `B = of (i j ↦ L 0 e_j i)`.
* `eq_map_mulVec_add_map_mulVec` — the same with the real matrices of `L₀` mapped into `K` when
  `algebraMap ℝ K (L₀ x u i) = L (map x) (map u) i`.

Family and connection conclusions.
* None: static linear algebra. Instances: the small-signal block equations of the grid-following
  admittance (`GFL.GFLParams.lin_eq_mulVec`,
  `theorem/GridTiedConverter/GFL/Impedance/Admittance.lean`) and of the grid-forming cascade port
  (`GFM.Port.CascadeParams.lin_eq_mulVec`,
  `theorem/GridTiedConverter/GFM/Port/CascadeAdmittance.lean`).
-/

namespace powerlib.LinearAlgebra
open Matrix

variable {K n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **A jointly linear map is a matrix pair.** If `L` is additive and homogeneous in the pair
`(x, u)`, then `L x u = A x + B u` with `A e_j = L e_j 0` and `B e_j = L 0 e_j`. -/
@[tmio T, powerlib_foundation] theorem eq_mulVec_add_mulVec [Field K]
    (L : (n → K) → (m → K) → (k → K))
    (hadd : ∀ x y u v, L (x + y) (u + v) = L x u + L y v)
    (hsmul : ∀ (c : K) x u, L (c • x) (c • u) = c • L x u) (x : n → K) (u : m → K) :
    L x u = (Matrix.of fun i j => L (Pi.single j 1) 0 i) *ᵥ x +
      (Matrix.of fun i j => L 0 (Pi.single j 1) i) *ᵥ u := by
  let LX : (n → K) →ₗ[K] (k → K) :=
    { toFun := fun x => L x 0
      map_add' := fun x y => by simpa using hadd x y 0 0
      map_smul' := fun c x => by simpa using hsmul c x 0 }
  let LU : (m → K) →ₗ[K] (k → K) :=
    { toFun := fun u => L 0 u
      map_add' := fun u v => by simpa using hadd 0 0 u v
      map_smul' := fun c u => by simpa using hsmul c 0 u }
  have hX : LinearMap.toMatrix' LX = Matrix.of fun i j => L (Pi.single j 1) 0 i := by
    ext i j
    simp [LinearMap.toMatrix'_apply, LX]
  have hU : LinearMap.toMatrix' LU = Matrix.of fun i j => L 0 (Pi.single j 1) i := by
    ext i j
    simp [LinearMap.toMatrix'_apply, LU]
  rw [← hX, ← hU, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  have h := hadd x 0 0 u
  rw [add_zero, zero_add] at h
  exact h

/-- **The matrices of a real map read over `K`.** If `L` over a field `K ⊇ ℝ` is jointly linear
and reads the real map `L₀` (`algebraMap ℝ K (L₀ x u i) = L (map x) (map u) i`), then
`L x u = A x + B u` with `A`, `B` the real matrices of `L₀` (`eq_mulVec_add_mulVec`) mapped into
`K`. -/
@[tmio T, powerlib_foundation] theorem eq_map_mulVec_add_map_mulVec [Field K] [Algebra ℝ K]
    (L₀ : (n → ℝ) → (m → ℝ) → (k → ℝ)) (L : (n → K) → (m → K) → (k → K))
    (hadd : ∀ x y u v, L (x + y) (u + v) = L x u + L y v)
    (hsmul : ∀ (c : K) x u, L (c • x) (c • u) = c • L x u)
    (hmap : ∀ x u i, algebraMap ℝ K (L₀ x u i) =
      L (fun j => algebraMap ℝ K (x j)) (fun j => algebraMap ℝ K (u j)) i)
    (x : n → K) (u : m → K) :
    L x u = (Matrix.of fun i j => L₀ (Pi.single j 1) 0 i).map (algebraMap ℝ K) *ᵥ x +
      (Matrix.of fun i j => L₀ 0 (Pi.single j 1) i).map (algebraMap ℝ K) *ᵥ u := by
  have hsn : ∀ j : n, (fun l => algebraMap ℝ K ((Pi.single j (1 : ℝ) : n → ℝ) l)) =
      (Pi.single j (1 : K) : n → K) := fun j => by
    funext l
    by_cases h : l = j <;> simp [h]
  have hsm : ∀ j : m, (fun l => algebraMap ℝ K ((Pi.single j (1 : ℝ) : m → ℝ) l)) =
      (Pi.single j (1 : K) : m → K) := fun j => by
    funext l
    by_cases h : l = j <;> simp [h]
  have h0n : (fun l => algebraMap ℝ K ((0 : n → ℝ) l)) = (0 : n → K) := by
    funext l
    simp
  have h0m : (fun l => algebraMap ℝ K ((0 : m → ℝ) l)) = (0 : m → K) := by
    funext l
    simp
  rw [eq_mulVec_add_mulVec L hadd hsmul x u]
  congr 2 <;> ext i j <;> simp only [Matrix.map_apply, Matrix.of_apply, hmap, hsn, hsm, h0n, h0m]

end powerlib.LinearAlgebra
