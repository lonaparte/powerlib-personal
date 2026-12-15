import theorem.LinearAlgebra.SpectralGroupCounting
import theorem.LinearAlgebra.Eigen

/-! # Perturbation of a semisimple eigenvalue: reduction and first-order rates

`theorem/LinearAlgebra/SpectralGroupCounting.lean` counts the eigenvalues of `F` near a group of
eigenvalues of `E`. This file locates them, for `F = E + Δ`:

* **semisimple eigenvalue** `e` of algebraic multiplicity `m` (right eigenvectors the columns of
  `V`, left eigenvectors the rows of `W`, `W V = I`): the bordered matrix `E − eI + V W` is
  invertible (`isUnit_bordered`), `G = (E − eI + V W)⁻¹ − V W` is the reduced resolvent
  (`G (E − eI) = I − V W`), `‖(zI − E)⁻¹‖ ≤ ‖V W‖/|z − e| + 2‖G‖` for `|z − e| ‖G‖ ≤ 1/2`
  (`resolvent_semisimple`). The contraction `Z ↦ G (Z W Δ (V + Z) − Δ (V + Z))` has a fixed point
  `‖Z‖ ≤ c₀‖Δ‖`, `c₀ = ‖G‖ (‖W‖ + 1)(‖V‖ + 1)` (`exists_invariant`): `F (V + Z) = (V + Z) B` with
  the `m × m` matrix `B = eI + W Δ (V + Z)`, and `charpoly B` divides `charpoly F`
  (`charpoly_eq_mul_of_invariant`, no basis of a complement needed). Hence the eigenvalues of `F`
  in `B(e, ρ)` are exactly those of `B`, with multiplicity (`semisimple_reduction`);
* **simple eigenvalue** (`m = 1`, `E r = e r`, `l E = e l`, `l r = 1`): exactly one eigenvalue
  `μ` of `F` in `B(e, ρ)`, `|μ − e − l Δ r| ≤ (Σᵢ|lᵢ|) c₀ ‖Δ‖²`
  (`simple_eigenvalue_perturbation`); for `F = E + εS₁ + O(ε²)` (constant `C`):
  `|μ − e − ε l S₁ r| ≤ (Σᵢ|lᵢ|)(‖r‖ C + c₀ (‖S₁‖ + C)²) ε²` (`simple_eigenvalue_first_order`);
* **semisimple eigenvalue to first order** (`F = E + εS₁ + O(ε²)`): the eigenvalues of `F` near
  `e` are those of `eI + εB̃`, `‖B̃ − W S₁ V‖ ≤ Kε` (`semisimple_first_order`); they are `O(ε)`
  from `e` (`semisimple_order_one`), counted in `B(e + εν, ερ')` by the eigenvalues of the
  compressed matrix `W S₁ V` in `B(ν, ρ')` (`semisimple_first_order_count`), and each lies within
  `ερ'` of `e + εν`, `ν ∈ σ(W S₁ V)`, for every `ρ' > 0` (`semisimple_first_order_location`).
  A defective eigenvalue moves by `O(ε^{1/q})` instead:
  `theorem/LinearAlgebra/DefectivePerturbation.lean`; the resolvent hypothesis there holds for
  every matrix, `theorem/LinearAlgebra/ResolventGrowth.lean`.

Scope.
* Generic: complex square matrices on a finite index type with the operator `L∞` norm; the
  multiplicity is the root multiplicity in the characteristic polynomial; constants explicit
  in `‖G‖`, `‖V‖`, `‖W‖`.
* Generic mathematics; no model family.

Source: the reduction process of Kato, *Perturbation Theory for Linear Operators*, Ch. II §2 (the
reduced resolvent, first-order perturbation of a semisimple eigenvalue by the eigenvalues of the
compressed operator `W S₁ V`); Stewart–Sun, *Matrix Perturbation Theory*, Ch. V (invariant
subspaces as graphs, `Z ↦ G(Z W Δ (V + Z) − Δ(V + Z))`); the Weinstein–Aronszajn identity
(Mathlib `Matrix.det_one_add_mul_comm`); `LinearAlgebra.geom_le_alg`;
`SpectralCount.rootsIn_charpoly_ball_eq`, `SpectralCount.rootsIn_charpoly_smul_add`,
`SpectralCount.eventually_spectrum_near`.

Results.
* `charpoly_eq_mul_of_invariant` — `W U = I`, `F U = U B` ⇒ `charpoly B ∣ charpoly F`.
* `isUnit_bordered`, `reducedResolvent`, `reduced_props`, `resolvent_semisimple`,
  `rootsIn_ball_semisimple`.
* `exists_invariant`, `semisimple_reduction`.
* `simple_eigenvalue_perturbation`, `simple_eigenvalue_first_order`; `norm_dot_mulVec_le`
  (`|l M r| ≤ (Σᵢ|lᵢ|) ‖M‖ ‖r‖`). The derivative of a simple eigenvalue of a differentiable
  family: `theorem/LinearAlgebra/SimpleEigenvalueDerivative.lean`.
* `semisimple_first_order`, `semisimple_order_one`, `semisimple_first_order_count`,
  `semisimple_first_order_location`.

Corrections.
None: new generic infrastructure.

Family and connection conclusions.
None: static linear algebra.
-/

noncomputable section
namespace powerlib.LinearAlgebra.Semisimple

open Complex Polynomial Metric Set Matrix Topology Filter
open scoped Matrix.Norms.Operator
open SpectralCount (rootsIn)

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-! ## Invariant subspaces divide the characteristic polynomial -/

@[tmio T, powerlib_foundation] private theorem factor_aux {A : Matrix ι ι ℂ}
    {U : Matrix ι m ℂ} {W : Matrix m ι ℂ} {C : Matrix m m ℂ} (hWU : W * U = 1)
    (hAU : A * U = U * C) :
    A = (U * W + (1 - U * W) * A * (1 - U * W)) * (U * W * A + (1 - U * W)) := by
  have hWUX : ∀ X : Matrix m ι ℂ, W * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hWU, Matrix.one_mul]
  have hAUX : ∀ X : Matrix m ι ℂ, A * (U * X) = U * (C * X) :=
    fun X => by rw [← Matrix.mul_assoc, hAU, Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, hWUX, hAUX]
  abel

@[tmio T, powerlib_foundation] private theorem det_factor {F : Matrix ι ι ℂ}
    {U : Matrix ι m ℂ} {W : Matrix m ι ℂ} {B : Matrix m m ℂ} (hWU : W * U = 1)
    (hFU : F * U = U * B) (z : ℂ) :
    (z • (1 : Matrix ι ι ℂ) - F).det = (z • (1 : Matrix m m ℂ) - B).det *
      (U * W + (1 - U * W) * (z • (1 : Matrix ι ι ℂ) - F) * (1 - U * W)).det := by
  have hAU : (z • (1 : Matrix ι ι ℂ) - F) * U = U * (z • (1 : Matrix m m ℂ) - B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hFU, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
  have hQ : (U * W * (z • (1 : Matrix ι ι ℂ) - F) + (1 - U * W)).det =
      (z • (1 : Matrix m m ℂ) - B).det := by
    have e : U * W * (z • (1 : Matrix ι ι ℂ) - F) + (1 - U * W) =
        1 + U * (W * (z • (1 : Matrix ι ι ℂ) - F) - W) := by
      rw [Matrix.mul_sub U (W * (z • (1 : Matrix ι ι ℂ) - F)) W, ← Matrix.mul_assoc U W]; abel
    rw [e, Matrix.det_one_add_mul_comm]
    congr 1
    rw [Matrix.sub_mul, Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hWU, Matrix.one_mul]
    abel
  conv_lhs => rw [factor_aux hWU hAU]
  rw [Matrix.det_mul, hQ, mul_comm]

/-- **An invariant subspace divides the characteristic polynomial.** If `W U = I` and
`F U = U B` (the columns of `U` span an `F`-invariant subspace on which `F` acts by `B`), then
`charpoly F = charpoly B · q` for a polynomial `q`: with `Π = U W`,
`zI − F = (Π + (I − Π)(zI − F)(I − Π)) (Π (zI − F) + I − Π)` and
`det(Π (zI − F) + I − Π) = det(zI − B)` (Weinstein–Aronszajn). -/
@[tmio T, powerlib_foundation] theorem charpoly_eq_mul_of_invariant {F : Matrix ι ι ℂ}
    {U : Matrix ι m ℂ} {W : Matrix m ι ℂ} {B : Matrix m m ℂ} (hWU : W * U = 1)
    (hFU : F * U = U * B) : ∃ q : ℂ[X], F.charpoly = B.charpoly * q := by
  set P := U * W with hP
  set M : Matrix ι ι ℂ[X] := (P - (1 - P) * F * (1 - P)).map C + (X : ℂ[X]) • (1 - P).map C
    with hM
  refine ⟨M.det, Polynomial.funext fun z => ?_⟩
  have hev : (Polynomial.evalRingHom z).mapMatrix M =
      P + (1 - P) * (z • (1 : Matrix ι ι ℂ) - F) * (1 - P) := by
    have hPP : (1 - P) * (1 - P) = 1 - P := by
      rw [hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W U W, hWU, Matrix.one_mul]
      abel
    have e : P + (1 - P) * (z • (1 : Matrix ι ι ℂ) - F) * (1 - P) =
        (P - (1 - P) * F * (1 - P)) + z • (1 - P) := by
      rw [Matrix.mul_sub (1 - P) (z • (1 : Matrix ι ι ℂ)) F,
        Matrix.sub_mul _ _ (1 - P), Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPP]
      abel
    rw [e, hM]
    ext i j
    simp [Matrix.add_apply]
  rw [Polynomial.eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.scalar_apply,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.smul_one_eq_diagonal,
    ← Polynomial.coe_evalRingHom, RingHom.map_det, hev, det_factor hWU hFU z]

/-! ## A semisimple eigenvalue: the bordered matrix and the reduced resolvent -/

section Data

variable {E : Matrix ι ι ℂ} {e : ℂ} {V : Matrix ι m ℂ} {W : Matrix m ι ℂ}

/-- **The bordered matrix of a semisimple eigenvalue is invertible.** If `E V = e V`,
`W E = e W`, `W V = I` and `e` has algebraic multiplicity `m` (the number of columns of `V`),
then `E − eI + V W` is invertible (its kernel lies in `ker W ∩ ker(E − eI)`, and
`ker(E − eI) = range V` by `dim ker(E − eI) ≤ m`, `LinearAlgebra.geom_le_alg`). -/
@[tmio T, powerlib_foundation] theorem isUnit_bordered (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) :
    IsUnit (E - e • (1 : Matrix ι ι ℂ) + V * W) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hWA : W * (E - e • (1 : Matrix ι ι ℂ) + V * W) = W := by
    rw [Matrix.mul_add, Matrix.mul_sub, hWE, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      hWV, Matrix.one_mul]
    abel
  have hWx : W *ᵥ x = 0 := by
    have h := congrArg (W *ᵥ ·) hx
    simp only [Matrix.mulVec_mulVec, hWA, Matrix.mulVec_zero] at h
    exact h
  have hEx : E *ᵥ x = e • x := by
    have h := hx
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hWx, Matrix.mulVec_zero, add_zero,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have hle : LinearMap.range (Matrix.toLin' V) ≤ Module.End.eigenspace (Matrix.toLin' E) e := by
    rintro _ ⟨y, rfl⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, hEV, Matrix.smul_mulVec]
  have hinj : Function.Injective (Matrix.toLin' V) := by
    intro y₁ y₂ h
    have h' := congrArg (W *ᵥ ·) h
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hWV] using h'
  have hrank : Module.finrank ℂ (LinearMap.range (Matrix.toLin' V)) = Fintype.card m := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (by rw [hrank, ← hmult]; exact powerlib.LinearAlgebra.geom_le_alg E e)
  have hxmem : x ∈ Module.End.eigenspace (Matrix.toLin' E) e := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hEx]
  rw [← heq] at hxmem
  obtain ⟨y, hy⟩ := hxmem
  rw [Matrix.toLin'_apply] at hy
  have hy0 : y = 0 := by
    have h' := congrArg (W *ᵥ ·) hy
    simpa [Matrix.mulVec_mulVec, hWV, hWx] using h'
  exact hx0 (by rw [← hy, hy0, Matrix.mulVec_zero])

/-- The reduced resolvent `G = (E − eI + V W)⁻¹ − V W` of the eigenvalue `e`. -/
def reducedResolvent (E : Matrix ι ι ℂ) (e : ℂ) (V : Matrix ι m ℂ) (W : Matrix m ι ℂ) :
    Matrix ι ι ℂ :=
  (E - e • (1 : Matrix ι ι ℂ) + V * W)⁻¹ - V * W

/-- **The reduced resolvent inverts `E − eI` off the eigenspace.** For a semisimple eigenvalue
`e` with `E V = e V`, `W E = e W`, `W V = I`: `G V = 0`, `W G = 0` and
`(E − eI) G = G (E − eI) = I − V W`, `G = reducedResolvent E e V W`. -/
@[tmio T, powerlib_foundation] theorem reduced_props (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) :
    reducedResolvent E e V W * V = 0 ∧ W * reducedResolvent E e V W = 0 ∧
      (E - e • (1 : Matrix ι ι ℂ)) * reducedResolvent E e V W = 1 - V * W ∧
      reducedResolvent E e V W * (E - e • (1 : Matrix ι ι ℂ)) = 1 - V * W := by
  set A := E - e • (1 : Matrix ι ι ℂ) + V * W with hA
  have hAu := isUnit_bordered hEV hWE hWV hmult
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAu
  have hAV : A * V = V := by
    rw [hA, Matrix.add_mul, Matrix.sub_mul, hEV, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, hWV, Matrix.mul_one]
    abel
  have hWA : W * A = W := by
    rw [hA, Matrix.mul_add, Matrix.mul_sub, hWE, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, hWV, Matrix.one_mul]
    abel
  have hAiV : A⁻¹ * V = V := by
    conv_lhs => rw [← hAV]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hWAi : W * A⁻¹ = W := by
    conv_lhs => rw [← hWA]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have e1 : E - e • (1 : Matrix ι ι ℂ) = A - V * W := by rw [hA]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reducedResolvent, ← hA, Matrix.sub_mul, hAiV, Matrix.mul_assoc, hWV, Matrix.mul_one,
      sub_self]
  · rw [reducedResolvent, ← hA, Matrix.mul_sub, hWAi, ← Matrix.mul_assoc, hWV, Matrix.one_mul,
      sub_self]
  · have hEeV : (E - e • (1 : Matrix ι ι ℂ)) * V = 0 := by
      rw [Matrix.sub_mul, hEV, Matrix.smul_mul, Matrix.one_mul, sub_self]
    rw [reducedResolvent, ← hA, Matrix.mul_sub, ← Matrix.mul_assoc _ V W, hEeV, Matrix.zero_mul,
      sub_zero, e1, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_assoc V W,
      hWAi]
  · rw [reducedResolvent, ← hA, e1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.nonsing_inv_mul _ hdet, ← Matrix.mul_assoc A⁻¹ V W, hAiV, Matrix.mul_assoc V W A, hWA,
      Matrix.mul_assoc V W (V * W), ← Matrix.mul_assoc W V W, hWV, Matrix.one_mul]
    abel

/-- **The resolvent near a semisimple eigenvalue.** For `z ≠ e` with `|z − e| ‖G‖ ≤ 1/2`
(`G = reducedResolvent E e V W`), `zI − E` is invertible and
`‖(zI − E)⁻¹‖ ≤ ‖V W‖/|z − e| + 2‖G‖`: `(zI − E)⁻¹ = V W/(z − e) − G (I − (z − e) G)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem resolvent_semisimple (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) {z : ℂ} (hz : z ≠ e)
    (hzG : ‖z - e‖ * ‖reducedResolvent E e V W‖ ≤ 1 / 2) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ ‖V * W‖ / ‖z - e‖ + 2 * ‖reducedResolvent E e V W‖ := by
  set G := reducedResolvent E e V W with hG
  obtain ⟨hGV, hWG, hEG, -⟩ := reduced_props hEV hWE hWV hmult
  rw [← hG] at hGV hWG hEG
  have hze : z - e ≠ 0 := sub_ne_zero.mpr hz
  have hsmall : ‖(z - e) • G‖ < 1 := by
    rw [norm_smul]; linarith
  set N := 1 - (z - e) • G with hN
  have hNu : IsUnit N := (Units.oneSub _ hsmall).isUnit
  have hNdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).mp hNu
  set Y := G * N⁻¹ with hY
  set R := (z - e)⁻¹ • (V * W) - Y with hR
  have hVWN : V * W * N⁻¹ = V * W := by
    have h1 : V * W * N = V * W := by
      rw [hN, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc V W G, hWG,
        Matrix.mul_zero, smul_zero, sub_zero]
    conv_lhs => rw [← h1]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hNdet, Matrix.mul_one]
  have hzE : z • (1 : Matrix ι ι ℂ) - E = (z - e) • (1 : Matrix ι ι ℂ) - (E - e • 1) := by
    rw [sub_smul]; abel
  have hEeV : (E - e • (1 : Matrix ι ι ℂ)) * V = 0 := by
    rw [Matrix.sub_mul, hEV, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hright : (z • (1 : Matrix ι ι ℂ) - E) * R = 1 := by
    have h1 : (z • (1 : Matrix ι ι ℂ) - E) * ((z - e)⁻¹ • (V * W)) = V * W := by
      rw [hzE, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.mul_assoc, hEeV, Matrix.zero_mul, sub_zero, smul_smul, inv_mul_cancel₀ hze,
        one_smul]
    have h2 : (z • (1 : Matrix ι ι ℂ) - E) * Y = V * W - 1 := by
      have h3 : (z • (1 : Matrix ι ι ℂ) - E) * G = V * W - N := by
        rw [hzE, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hEG, hN]; abel
      rw [hY, ← Matrix.mul_assoc, h3, Matrix.sub_mul, hVWN, Matrix.mul_nonsing_inv _ hNdet]
    rw [hR, Matrix.mul_sub, h1, h2]; abel
  have hu : IsUnit (z • (1 : Matrix ι ι ℂ) - E) :=
    ⟨⟨_, _, hright, mul_eq_one_comm.mp hright⟩, rfl⟩
  refine ⟨hu, ?_⟩
  rw [Matrix.inv_eq_right_inv hright]
  -- `‖Y‖ ≤ 2 ‖G‖` from `Y = G + (z − e) Y G`
  have hYeq : Y = G + (z - e) • (Y * G) := by
    have h1 : Y * N = G := by
      rw [hY, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hNdet, Matrix.mul_one]
    have h2 : Y * N = Y - (z - e) • (Y * G) := by
      rw [hN, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    rw [h1] at h2
    exact sub_eq_iff_eq_add.mp h2.symm
  have hYn : ‖Y‖ ≤ 2 * ‖G‖ := by
    have h := norm_add_le G ((z - e) • (Y * G))
    rw [← hYeq, norm_smul] at h
    have h' : ‖z - e‖ * ‖Y * G‖ ≤ 1 / 2 * ‖Y‖ := by
      calc ‖z - e‖ * ‖Y * G‖ ≤ ‖z - e‖ * (‖Y‖ * ‖G‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = (‖z - e‖ * ‖G‖) * ‖Y‖ := by ring
        _ ≤ 1 / 2 * ‖Y‖ := mul_le_mul_of_nonneg_right hzG (norm_nonneg _)
    linarith
  calc ‖R‖ ≤ ‖(z - e)⁻¹ • (V * W)‖ + ‖Y‖ := norm_sub_le _ _
    _ = ‖V * W‖ / ‖z - e‖ + ‖Y‖ := by rw [norm_smul, norm_inv]; ring
    _ ≤ ‖V * W‖ / ‖z - e‖ + 2 * ‖G‖ := by linarith

/-- **A semisimple eigenvalue alone in a disc.** For `0 < ρ`, `ρ ‖G‖ ≤ 1/2`, `E` has exactly `m`
eigenvalues in `B(e, ρ)` (all equal to `e`). -/
@[tmio T, powerlib_foundation] theorem rootsIn_ball_semisimple (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) {ρ : ℝ} (hρ : 0 < ρ)
    (hρG : ρ * ‖reducedResolvent E e V W‖ ≤ 1 / 2) :
    rootsIn E.charpoly (ball e ρ) = Fintype.card m := by
  rw [← hmult, ← SpectralCount.rootsIn_singleton]
  refine SpectralCount.rootsIn_congr (fun z hz => ⟨fun hzb => ?_, fun hz' => ?_⟩)
    (Matrix.charpoly_monic E).ne_zero
  · by_contra hne
    have hzG : ‖z - e‖ * ‖reducedResolvent E e V W‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.mp hzb).le (norm_nonneg _)).trans hρG
    obtain ⟨hu, -⟩ := resolvent_semisimple hEV hWE hWV hmult hne hzG
    rw [IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hz
  · rw [Set.mem_singleton_iff.mp hz']
    exact mem_ball_self hρ

/-! ## The perturbed invariant subspace -/

/-- **The invariant subspace of the perturbed matrix.** With `G = reducedResolvent E e V W`,
`c₀ = ‖G‖ (‖W‖ + 1)(‖V‖ + 1)` and `c₀ ‖F − E‖ ≤ 1/4`, there is `Z` with `‖Z‖ ≤ c₀ ‖F − E‖`,
`W Z = 0` and `F (V + Z) = (V + Z) B`, `B = eI + W (F − E)(V + Z)`: `Z` is the fixed point of the
contraction `Z ↦ G (Z W Δ (V + Z) − Δ (V + Z))` (constant `1/2`, `Δ = F − E`). -/
@[tmio T, powerlib_foundation] theorem exists_invariant (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) {F : Matrix ι ι ℂ}
    (hF : ‖reducedResolvent E e V W‖ * (‖W‖ + 1) * (‖V‖ + 1) * ‖F - E‖ ≤ 1 / 4) :
    ∃ Z : Matrix ι m ℂ,
      ‖Z‖ ≤ ‖reducedResolvent E e V W‖ * (‖W‖ + 1) * (‖V‖ + 1) * ‖F - E‖ ∧ W * Z = 0 ∧
      F * (V + Z) = (V + Z) * (e • (1 : Matrix m m ℂ) + W * (F - E) * (V + Z)) := by
  set G := reducedResolvent E e V W with hG
  obtain ⟨hGV, hWG, hEG, -⟩ := reduced_props hEV hWE hWV hmult
  rw [← hG] at hGV hWG hEG
  set Δ := F - E with hΔ
  set c₀ := ‖G‖ * (‖W‖ + 1) * (‖V‖ + 1) with hc₀
  set ρZ := c₀ * ‖Δ‖ with hρZ
  have hρZ0 : 0 ≤ ρZ := by positivity
  have hρZ1 : ρZ ≤ 1 := by linarith
  set f : Matrix ι m ℂ → Matrix ι m ℂ := fun Z => G * (Z * (W * Δ * (V + Z)) - Δ * (V + Z))
    with hf
  have hlip : ∀ Z Z', ‖Z‖ ≤ ρZ → ‖Z'‖ ≤ ρZ → ‖f Z - f Z'‖ ≤ 2⁻¹ * ‖Z - Z'‖ := by
    intro Z Z' hZ hZ'
    have e : f Z - f Z' = G * ((Z - Z') * (W * Δ * (V + Z)) + Z' * (W * Δ * (Z - Z')) -
        Δ * (Z - Z')) := by
      simp only [hf]
      rw [← Matrix.mul_sub]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add]
      abel
    rw [e]
    have hVZ : ‖V + Z‖ ≤ ‖V‖ + 1 := (norm_add_le _ _).trans (by linarith)
    have hWD : ‖W * Δ‖ ≤ ‖W‖ * ‖Δ‖ := linfty_opNorm_mul W Δ
    have h1 : ‖(Z - Z') * (W * Δ * (V + Z))‖ ≤ ‖Z - Z'‖ * (‖W‖ * ‖Δ‖ * (‖V‖ + 1)) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ((linfty_opNorm_mul _ _).trans
        (mul_le_mul hWD hVZ (norm_nonneg _) (by positivity))) (norm_nonneg _))
    have h2 : ‖Z' * (W * Δ * (Z - Z'))‖ ≤ 1 * (‖W‖ * ‖Δ‖ * ‖Z - Z'‖) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul (by linarith) ((linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hWD (norm_nonneg _))) (norm_nonneg _) zero_le_one)
    have h3 : ‖Δ * (Z - Z')‖ ≤ ‖Δ‖ * ‖Z - Z'‖ := linfty_opNorm_mul _ _
    have hsum : ‖(Z - Z') * (W * Δ * (V + Z)) + Z' * (W * Δ * (Z - Z')) - Δ * (Z - Z')‖ ≤
        ‖Δ‖ * (‖W‖ * (‖V‖ + 2) + 1) * ‖Z - Z'‖ := by
      have h4 := norm_sub_le ((Z - Z') * (W * Δ * (V + Z)) + Z' * (W * Δ * (Z - Z')))
        (Δ * (Z - Z'))
      have h5 := norm_add_le ((Z - Z') * (W * Δ * (V + Z))) (Z' * (W * Δ * (Z - Z')))
      nlinarith [norm_nonneg (Z - Z'), norm_nonneg Δ, norm_nonneg W]
    have hw : ‖W‖ * (‖V‖ + 2) + 1 ≤ 2 * ((‖W‖ + 1) * (‖V‖ + 1)) := by
      nlinarith [norm_nonneg W, norm_nonneg V]
    calc ‖G * ((Z - Z') * (W * Δ * (V + Z)) + Z' * (W * Δ * (Z - Z')) - Δ * (Z - Z'))‖
        ≤ ‖G‖ * (‖Δ‖ * (‖W‖ * (‖V‖ + 2) + 1) * ‖Z - Z'‖) :=
          (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
      _ = (‖G‖ * ‖Δ‖ * (‖W‖ * (‖V‖ + 2) + 1)) * ‖Z - Z'‖ := by ring
      _ ≤ 2⁻¹ * ‖Z - Z'‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have : ‖G‖ * ‖Δ‖ * (‖W‖ * (‖V‖ + 2) + 1) ≤ ‖G‖ * ‖Δ‖ * (2 * ((‖W‖ + 1) * (‖V‖ + 1))) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
          have e2 : ‖G‖ * ‖Δ‖ * (2 * ((‖W‖ + 1) * (‖V‖ + 1))) = 2 * ρZ := by rw [hρZ, hc₀]; ring
          linarith
  have hball : ∀ Z, ‖Z‖ ≤ ρZ → ‖f Z‖ ≤ ρZ := by
    intro Z hZ
    have hVZ : ‖V + Z‖ ≤ ‖V‖ + 1 := (norm_add_le _ _).trans (by linarith)
    have hWD : ‖W * Δ‖ ≤ ‖W‖ * ‖Δ‖ := linfty_opNorm_mul W Δ
    have h1 : ‖Z * (W * Δ * (V + Z))‖ ≤ 1 * (‖W‖ * ‖Δ‖ * (‖V‖ + 1)) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul (by linarith) ((linfty_opNorm_mul _ _).trans
        (mul_le_mul hWD hVZ (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one)
    have h2 : ‖Δ * (V + Z)‖ ≤ ‖Δ‖ * (‖V‖ + 1) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hVZ (norm_nonneg _))
    calc ‖f Z‖ ≤ ‖G‖ * (‖W‖ * ‖Δ‖ * (‖V‖ + 1) + ‖Δ‖ * (‖V‖ + 1)) := by
          refine (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_sub_le _ _).trans ?_
          linarith
      _ = ρZ := by rw [hρZ, hc₀]; ring
  have hmaps : MapsTo f (Metric.closedBall 0 ρZ) (Metric.closedBall 0 ρZ) := by
    intro Z hZ
    rw [Metric.mem_closedBall, dist_zero_right] at hZ ⊢
    exact hball Z hZ
  have hcontr : ContractingWith 2⁻¹ (hmaps.restrict f _ _) := by
    refine ⟨by rw [inv_lt_one₀ (by norm_num)]; norm_num, ?_⟩
    apply LipschitzOnWith.mapsToRestrict
    refine LipschitzOnWith.of_dist_le_mul fun Z hZ Z' hZ' => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hZ hZ'
    rw [dist_eq_norm, dist_eq_norm]
    have : ((2⁻¹ : NNReal) : ℝ) = 2⁻¹ := by norm_num
    rw [this]
    exact hlip Z Z' hZ hZ'
  obtain ⟨Z, hZb, hZfix, -, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps (Metric.mem_closedBall_self hρZ0) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hZb
  have hZ : f Z = Z := hZfix
  have hWZ : W * Z = 0 := by
    rw [← hZ, hf]; dsimp only; rw [← Matrix.mul_assoc, hWG, Matrix.zero_mul]
  have hWZX : ∀ X : Matrix m m ℂ, W * (Z * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hWZ, Matrix.zero_mul]
  refine ⟨Z, hZb, hWZ, ?_⟩
  set X := Z * (W * Δ * (V + Z)) - Δ * (V + Z) with hX
  have hEZ : E * Z = e • Z + (1 - V * W) * X := by
    have h1 : (E - e • (1 : Matrix ι ι ℂ)) * Z = (1 - V * W) * X := by
      conv_lhs => rw [← hZ]
      rw [hf]; dsimp only; rw [← hX, ← Matrix.mul_assoc, hEG]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    rw [← h1]; abel
  have hFE : F = E + Δ := by rw [hΔ]; abel
  rw [hFE, Matrix.add_mul, Matrix.mul_add E V Z, hEV, hEZ, hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc, hWZX, Matrix.mul_zero, smul_add]
  abel

/-- **The reduction to an `m × m` matrix.** Under the semisimple hypotheses, with
`G = reducedResolvent E e V W`, `c₀ = ‖G‖ (‖W‖ + 1)(‖V‖ + 1)`, `0 < ρ`, `ρ ‖G‖ ≤ 1/2`, let
`d = ‖F − E‖` satisfy `c₀ d ≤ 1/4`, `(‖V W‖/ρ + 2‖G‖) d < 1` and `‖W‖ d (‖V‖ + c₀ d) < ρ`. Then
for `Z` of `exists_invariant` and `B = eI + W (F − E)(V + Z)`, `F` has exactly `m` eigenvalues in
`B(e, ρ)`, and in every `D ⊆ B(e, ρ)` the eigenvalues of `F` and of `B` agree with
multiplicity. (`charpoly F = charpoly B · q`, `charpoly_eq_mul_of_invariant`; both `F` and `B`
have `m` eigenvalues in `B(e, ρ)`, by `SpectralCount.rootsIn_charpoly_ball_eq` and by
`|β − e| ≤ ‖B − eI‖`, so `q` has none.) -/
@[tmio T, powerlib_foundation] theorem semisimple_reduction (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) {ρ : ℝ} (hρ : 0 < ρ)
    (hρG : ρ * ‖reducedResolvent E e V W‖ ≤ 1 / 2) {F : Matrix ι ι ℂ}
    (hF : ‖reducedResolvent E e V W‖ * (‖W‖ + 1) * (‖V‖ + 1) * ‖F - E‖ ≤ 1 / 4)
    (hFρ : (‖V * W‖ / ρ + 2 * ‖reducedResolvent E e V W‖) * ‖F - E‖ < 1)
    (hB : ‖W‖ * ‖F - E‖ * (‖V‖ + ‖reducedResolvent E e V W‖ * (‖W‖ + 1) * (‖V‖ + 1) *
      ‖F - E‖) < ρ) :
    ∃ Z : Matrix ι m ℂ,
      ‖Z‖ ≤ ‖reducedResolvent E e V W‖ * (‖W‖ + 1) * (‖V‖ + 1) * ‖F - E‖ ∧ W * Z = 0 ∧
      F * (V + Z) = (V + Z) * (e • (1 : Matrix m m ℂ) + W * (F - E) * (V + Z)) ∧
      rootsIn F.charpoly (ball e ρ) = Fintype.card m ∧
      ∀ D ⊆ ball e ρ, rootsIn F.charpoly D =
        rootsIn (e • (1 : Matrix m m ℂ) + W * (F - E) * (V + Z)).charpoly D := by
  obtain ⟨Z, hZ, hWZ, hFU⟩ := exists_invariant hEV hWE hWV hmult hF
  set B := e • (1 : Matrix m m ℂ) + W * (F - E) * (V + Z) with hBdef
  have hWU : W * (V + Z) = 1 := by rw [Matrix.mul_add, hWV, hWZ, add_zero]
  obtain ⟨q, hq⟩ := charpoly_eq_mul_of_invariant hWU hFU
  have hcountE := rootsIn_ball_semisimple hEV hWE hWV hmult hρ hρG
  have hcountF : rootsIn F.charpoly (ball e ρ) = Fintype.card m := by
    rw [← hcountE]
    refine SpectralCount.rootsIn_charpoly_ball_eq hρ (fun z hz => ?_) hFρ
    have hz' : ‖z - e‖ = ρ := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have hne : z ≠ e := fun h => by rw [h, sub_self, norm_zero] at hz'; linarith
    have h := resolvent_semisimple hEV hWE hWV hmult hne (by rw [hz']; exact hρG)
    rwa [hz'] at h
  have hcountB : rootsIn B.charpoly (ball e ρ) = Fintype.card m := by
    rw [SpectralCount.rootsIn_eq_natDegree fun β hβ => ?_, Matrix.charpoly_natDegree_eq_dim]
    have h := SpectralCount.norm_sub_le_of_isRoot_charpoly hβ e
    rw [hBdef, add_sub_cancel_left] at h
    rw [mem_ball, dist_eq_norm]
    refine h.trans_lt (lt_of_le_of_lt ?_ hB)
    calc ‖W * (F - E) * (V + Z)‖ ≤ ‖W * (F - E)‖ * ‖V + Z‖ := linfty_opNorm_mul _ _
      _ ≤ (‖W‖ * ‖F - E‖) * (‖V‖ + ‖Z‖) :=
          mul_le_mul (linfty_opNorm_mul _ _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hne : B.charpoly * q ≠ 0 := by rw [← hq]; exact (Matrix.charpoly_monic F).ne_zero
  have hq0 : rootsIn q (ball e ρ) = 0 := by
    have h := SpectralCount.rootsIn_mul hne (ball e ρ)
    rw [← hq, hcountF, hcountB] at h
    omega
  refine ⟨Z, hZ, hWZ, hFU, hcountF, fun D hD => ?_⟩
  change rootsIn F.charpoly D = rootsIn B.charpoly D
  have h := SpectralCount.rootsIn_mul hne D
  rw [← hq] at h
  have := SpectralCount.rootsIn_mono q hD
  omega

end Data

/-! ## A simple eigenvalue -/

section Simple

variable {E : Matrix ι ι ℂ} {e : ℂ} {r l : ι → ℂ}

@[tmio T, powerlib_foundation] private theorem norm_unit_entry (M : Matrix Unit Unit ℂ) :
    ‖M () ()‖ = ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  simp

omit [DecidableEq ι] in
@[tmio T, powerlib_foundation] private theorem row_mul_col (M : Matrix ι ι ℂ) :
    (replicateRow Unit l * M * replicateCol Unit r) () () = l ⬝ᵥ (M *ᵥ r) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.replicateRow_vecMul]
  simp [Matrix.mul_apply, dotProduct]

omit [DecidableEq ι] in
@[tmio T, powerlib_foundation] private theorem simple_data (hr : E *ᵥ r = e • r)
    (hl : l ᵥ* E = e • l) (hlr : l ⬝ᵥ r = 1) :
    E * replicateCol Unit r = e • replicateCol Unit r ∧
      replicateRow Unit l * E = e • replicateRow Unit l ∧
      replicateRow Unit l * replicateCol Unit r = 1 ∧
      replicateCol Unit r * replicateRow Unit l = vecMulVec r l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.replicateCol_mulVec, hr, Matrix.replicateCol_smul]
  · rw [← Matrix.replicateRow_vecMul, hl, Matrix.replicateRow_smul]
  · ext u u'
    simp [Matrix.mul_apply, ← hlr, dotProduct]
  · rw [Matrix.vecMulVec_eq (ι := Unit)]

/-- **A simple eigenvalue: one eigenvalue, at `e + l Δ r + O(‖Δ‖²)`.** Let `E r = e r`,
`l E = e l`, `l r = 1`, `e` a simple root of `charpoly E`; `G = reducedResolvent E e (col r)
(row l)`, `w = Σᵢ |lᵢ|`, `c₁ = ‖G‖ (w + 1)(‖r‖ + 1)`, `0 < ρ`, `ρ ‖G‖ ≤ 1/2`. If `d = ‖F − E‖`
satisfies `c₁ d ≤ 1/4`, `(‖r lᵀ‖/ρ + 2‖G‖) d < 1` and `w d (‖r‖ + c₁ d) < ρ`, then `F` has exactly
one eigenvalue `μ` in `B(e, ρ)`, and `|μ − e − l (F − E) r| ≤ w c₁ d²`
(`semisimple_reduction` with `m = 1`: `μ = e + l (F − E)(r + z)`, `‖z‖ ≤ c₁ d`). -/
@[tmio T, powerlib_foundation] theorem simple_eigenvalue_perturbation (hr : E *ᵥ r = e • r)
    (hl : l ᵥ* E = e • l) (hlr : l ⬝ᵥ r = 1) (hsimple : E.charpoly.rootMultiplicity e = 1)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρG : ρ * ‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖ ≤ 1 / 2)
    {F : Matrix ι ι ℂ}
    (hF : ‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖ *
      ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1) * ‖F - E‖ ≤ 1 / 4)
    (hFρ : (‖vecMulVec r l‖ / ρ +
      2 * ‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖) * ‖F - E‖ < 1)
    (hB : (∑ i, ‖l i‖) * ‖F - E‖ * (‖r‖ +
      ‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖ *
        ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1) * ‖F - E‖) < ρ) :
    rootsIn F.charpoly (ball e ρ) = 1 ∧ ∀ μ ∈ spectrum ℂ F, μ ∈ ball e ρ →
      ‖μ - e - l ⬝ᵥ ((F - E) *ᵥ r)‖ ≤ (∑ i, ‖l i‖) *
        (‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖ *
          ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1)) * ‖F - E‖ ^ 2 := by
  obtain ⟨hEV, hWE, hWV, hVW⟩ := simple_data hr hl hlr
  have hmult : E.charpoly.rootMultiplicity e = Fintype.card Unit := by
    rw [hsimple, Fintype.card_unit]
  have hWn : ‖replicateRow Unit l‖ = ∑ i, ‖l i‖ := Matrix.linfty_opNorm_replicateRow l
  have hVn : ‖replicateCol Unit r‖ = ‖r‖ := Matrix.linfty_opNorm_replicateCol r
  rw [← hWn, ← hVn] at hF hB
  rw [← hVW] at hFρ
  obtain ⟨Z, hZ, -, -, hcount, hD⟩ := semisimple_reduction hEV hWE hWV hmult hρ hρG hF hFρ hB
  rw [hWn, hVn] at hZ
  refine ⟨by rw [hcount, Fintype.card_unit], fun μ hμ hμb => ?_⟩
  set B := e • (1 : Matrix Unit Unit ℂ) + replicateRow Unit l * (F - E) *
    (replicateCol Unit r + Z) with hBdef
  -- `μ` is the eigenvalue of the `1 × 1` matrix `B`
  have hpos : 0 < rootsIn B.charpoly {μ} := by
    rw [← hD {μ} (Set.singleton_subset_iff.mpr hμb)]
    exact SpectralCount.rootsIn_pos (Matrix.charpoly_monic F).ne_zero
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ) rfl
  rw [SpectralCount.rootsIn_singleton] at hpos
  have hroot : B.charpoly.IsRoot μ :=
    (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic B).ne_zero).mp hpos
  rw [IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.det_unique] at hroot
  have hμB : μ = B () () := by
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq] at hroot
    exact sub_eq_zero.mp hroot
  have hdiff : μ - e - l ⬝ᵥ ((F - E) *ᵥ r) = (replicateRow Unit l * (F - E) * Z) () () := by
    rw [hμB, hBdef, ← row_mul_col]
    simp [Matrix.mul_add]
  rw [hdiff, norm_unit_entry]
  calc ‖replicateRow Unit l * (F - E) * Z‖ ≤ ‖replicateRow Unit l * (F - E)‖ * ‖Z‖ :=
        linfty_opNorm_mul _ _
    _ ≤ ((∑ i, ‖l i‖) * ‖F - E‖) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right ((linfty_opNorm_mul _ _).trans (by rw [hWn])) (norm_nonneg _)
    _ ≤ ((∑ i, ‖l i‖) * ‖F - E‖) *
        (‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖ *
          ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1) * ‖F - E‖) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = _ := by ring

/-- `|l M r| ≤ (Σᵢ |lᵢ|) ‖M‖ ‖r‖` (operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem norm_dot_mulVec_le (M : Matrix ι ι ℂ) :
    ‖l ⬝ᵥ (M *ᵥ r)‖ ≤ (∑ i, ‖l i‖) * ‖M‖ * ‖r‖ := by
  rw [← row_mul_col, norm_unit_entry, ← Matrix.linfty_opNorm_replicateRow l (ι := Unit),
    ← Matrix.linfty_opNorm_replicateCol r (ι := Unit)]
  exact (linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))

/-- **A simple eigenvalue to first order, with an explicit constant.** Let `E r = e r`,
`l E = e l`, `l r = 1`, `e` a simple root of `charpoly E`, `G = reducedResolvent E e (col r)
(row l)`, `w = Σᵢ |lᵢ|`, `c₁ = ‖G‖ (w + 1)(‖r‖ + 1)`. There is `ρ > 0` such that for all small
`ε > 0` every `F` with `‖F − E − εS₁‖ ≤ Cε²` has exactly one eigenvalue `μ` in `B(e, ρ)`, and
`|μ − (e + ε l S₁ r)| ≤ w (‖r‖ C + c₁ (‖S₁‖ + C)²) ε²` (`simple_eigenvalue_perturbation`,
`ρ = 1/(2(‖G‖ + 1))`). -/
@[tmio T, powerlib_foundation] theorem simple_eigenvalue_first_order (hr : E *ᵥ r = e • r)
    (hl : l ᵥ* E = e • l) (hlr : l ⬝ᵥ r = 1) (hsimple : E.charpoly.rootMultiplicity e = 1)
    (S₁ : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ F : Matrix ι ι ℂ,
      ‖F - E - (ε : ℂ) • S₁‖ ≤ C * ε ^ 2 →
      rootsIn F.charpoly (ball e ρ) = 1 ∧ ∀ μ ∈ spectrum ℂ F, μ ∈ ball e ρ →
        ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (S₁ *ᵥ r)))‖ ≤ (∑ i, ‖l i‖) * (‖r‖ * C +
          ‖reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l)‖ *
            ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1) * (‖S₁‖ + C) ^ 2) * ε ^ 2 := by
  set G := reducedResolvent E e (replicateCol Unit r) (replicateRow Unit l) with hG
  set w := ∑ i, ‖l i‖ with hw
  set c₁ := ‖G‖ * (w + 1) * (‖r‖ + 1) with hc₁
  set a := ‖S₁‖ + C with ha
  set ρ := 1 / (2 * (‖G‖ + 1)) with hρ
  set Kρ := ‖vecMulVec r l‖ / ρ + 2 * ‖G‖ with hKρ
  have hw0 : 0 ≤ w := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρG : ρ * ‖G‖ ≤ 1 / 2 := by
    rw [hρ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg G]
  have hKρ0 : 0 ≤ Kρ := by positivity
  set ε₀ := min 1 (min (1 / (4 * (c₁ * a + 1))) (min (1 / (Kρ * a + 1))
    (ρ / (w * a * (‖r‖ + 1) + 1)))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  refine ⟨ρ, hρ0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε ⟨hε0, hεlt⟩
  intro F hF
  have hε1 : ε ≤ 1 := (hεlt.trans_le (min_le_left _ _)).le
  have hε2 : ε < 1 / (4 * (c₁ * a + 1)) :=
    hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < 1 / (Kρ * a + 1) :=
    hεlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε4 : ε < ρ / (w * a * (‖r‖ + 1) + 1) :=
    hεlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- `d = ‖F − E‖ ≤ a ε`
  have hd : ‖F - E‖ ≤ a * ε := by
    have e1 : F - E = (F - E - (ε : ℂ) • S₁) + (ε : ℂ) • S₁ := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le, ha]
    have : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith) hC
    nlinarith
  have hc₁0 : 0 ≤ c₁ := by positivity
  have h1 : c₁ * ‖F - E‖ ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hε2
    nlinarith [mul_le_mul_of_nonneg_left hd hc₁0, mul_nonneg hc₁0 ha0]
  have h2 : Kρ * ‖F - E‖ < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hε3
    nlinarith [mul_le_mul_of_nonneg_left hd hKρ0, mul_nonneg hKρ0 ha0]
  have h3 : w * ‖F - E‖ * (‖r‖ + c₁ * ‖F - E‖) < ρ := by
    rw [lt_div_iff₀ (by positivity)] at hε4
    have hx : ‖r‖ + c₁ * ‖F - E‖ ≤ ‖r‖ + 1 := by linarith
    calc w * ‖F - E‖ * (‖r‖ + c₁ * ‖F - E‖) ≤ w * (a * ε) * (‖r‖ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd hw0) hx (by positivity) (by positivity)
      _ = ε * (w * a * (‖r‖ + 1)) := by ring
      _ < ρ := by nlinarith [mul_nonneg (mul_nonneg hw0 ha0) (norm_nonneg r)]
  obtain ⟨hcount, hloc⟩ := simple_eigenvalue_perturbation hr hl hlr hsimple hρ0 hρG
    (by rw [← hc₁]; linarith [h1]) h2 (by rw [← hc₁]; exact h3)
  refine ⟨hcount, fun μ hμ hμb => ?_⟩
  have hμ1 := hloc μ hμ hμb
  rw [← hw, ← hc₁] at hμ1
  have e2 : μ - (e + (ε : ℂ) * (l ⬝ᵥ (S₁ *ᵥ r))) =
      (μ - e - l ⬝ᵥ ((F - E) *ᵥ r)) + l ⬝ᵥ ((F - E - (ε : ℂ) • S₁) *ᵥ r) := by
    rw [Matrix.sub_mulVec (F - E) ((ε : ℂ) • S₁) r, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [e2]
  have hμ2 := norm_dot_mulVec_le (l := l) (r := r) (F - E - (ε : ℂ) • S₁)
  rw [← hw] at hμ2
  have hd2 : ‖F - E‖ ^ 2 ≤ (a * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  calc ‖(μ - e - l ⬝ᵥ ((F - E) *ᵥ r)) + l ⬝ᵥ ((F - E - (ε : ℂ) • S₁) *ᵥ r)‖
      ≤ w * c₁ * ‖F - E‖ ^ 2 + w * ‖F - E - (ε : ℂ) • S₁‖ * ‖r‖ :=
        (norm_add_le _ _).trans (add_le_add hμ1 hμ2)
    _ ≤ w * c₁ * (a * ε) ^ 2 + w * (C * ε ^ 2) * ‖r‖ := by
        gcongr
    _ = w * (‖r‖ * C + c₁ * a ^ 2) * ε ^ 2 := by ring

end Simple

/-! ## A semisimple eigenvalue to first order -/

section FirstOrder

variable {E : Matrix ι ι ℂ} {e : ℂ} {V : Matrix ι m ℂ} {W : Matrix m ι ℂ}

/-- **A semisimple eigenvalue to first order: the compressed matrix `W S₁ V`.** Under the
semisimple hypotheses there are `ρ > 0` and `K` such that for all small `ε > 0` and every `F`
with `‖F − E − εS₁‖ ≤ Cε²` there is an `m × m` matrix `B̃` with `‖B̃ − W S₁ V‖ ≤ Kε` such that
`F` has exactly `m` eigenvalues in `B(e, ρ)` and in every `D ⊆ B(e, ρ)` the same eigenvalues,
with multiplicity, as `eI + εB̃` (`semisimple_reduction`, `B̃ = ε⁻¹ W (F − E)(V + Z)`). -/
@[tmio T, powerlib_foundation] theorem semisimple_first_order (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) (S₁ : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ F : Matrix ι ι ℂ,
      ‖F - E - (ε : ℂ) • S₁‖ ≤ C * ε ^ 2 →
      ∃ B : Matrix m m ℂ, ‖B - W * S₁ * V‖ ≤ K * ε ∧
        rootsIn F.charpoly (ball e ρ) = Fintype.card m ∧
        ∀ D ⊆ ball e ρ, rootsIn F.charpoly D =
          rootsIn (e • (1 : Matrix m m ℂ) + (ε : ℂ) • B).charpoly D := by
  set G := reducedResolvent E e V W with hG
  set c₀ := ‖G‖ * (‖W‖ + 1) * (‖V‖ + 1) with hc₀
  set a := ‖S₁‖ + C with ha
  set ρ := 1 / (2 * (‖G‖ + 1)) with hρ
  set Kρ := ‖V * W‖ / ρ + 2 * ‖G‖ with hKρ
  have ha0 : 0 ≤ a := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρG : ρ * ‖G‖ ≤ 1 / 2 := by
    rw [hρ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg G]
  have hKρ0 : 0 ≤ Kρ := by positivity
  have hc₀0 : 0 ≤ c₀ := by positivity
  set w := ‖W‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  set ε₀ := min 1 (min (1 / (4 * (c₀ * a + 1))) (min (1 / (Kρ * a + 1))
    (ρ / (w * a * (‖V‖ + 1) + 1)))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  refine ⟨ρ, w * (C * ‖V‖ + c₀ * a ^ 2), hρ0, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε ⟨hε0, hεlt⟩
  intro F hF
  have hε1 : ε ≤ 1 := (hεlt.trans_le (min_le_left _ _)).le
  have hε2 : ε < 1 / (4 * (c₀ * a + 1)) :=
    hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < 1 / (Kρ * a + 1) :=
    hεlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε4 : ε < ρ / (w * a * (‖V‖ + 1) + 1) :=
    hεlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd : ‖F - E‖ ≤ a * ε := by
    have e1 : F - E = (F - E - (ε : ℂ) • S₁) + (ε : ℂ) • S₁ := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le, ha]
    have : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith) hC
    nlinarith
  have h1 : c₀ * ‖F - E‖ ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hε2
    nlinarith [mul_le_mul_of_nonneg_left hd hc₀0, mul_nonneg hc₀0 ha0]
  have h2 : Kρ * ‖F - E‖ < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hε3
    nlinarith [mul_le_mul_of_nonneg_left hd hKρ0, mul_nonneg hKρ0 ha0]
  have h3 : w * ‖F - E‖ * (‖V‖ + c₀ * ‖F - E‖) < ρ := by
    rw [lt_div_iff₀ (by positivity)] at hε4
    have hx : ‖V‖ + c₀ * ‖F - E‖ ≤ ‖V‖ + 1 := by linarith
    calc w * ‖F - E‖ * (‖V‖ + c₀ * ‖F - E‖) ≤ w * (a * ε) * (‖V‖ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd hw0) hx (by positivity) (by positivity)
      _ = ε * (w * a * (‖V‖ + 1)) := by ring
      _ < ρ := by nlinarith [mul_nonneg (mul_nonneg hw0 ha0) (norm_nonneg V)]
  obtain ⟨Z, hZ, -, -, hcount, hD⟩ := semisimple_reduction hEV hWE hWV hmult hρ0 hρG h1 h2 h3
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
  refine ⟨(ε : ℂ)⁻¹ • (W * (F - E) * (V + Z)), ?_, hcount, fun D hD' => ?_⟩
  · have e1 : ∀ Δ : Matrix ι ι ℂ, (ε : ℂ)⁻¹ • (W * Δ * (V + Z)) - W * S₁ * V =
        W * ((ε : ℂ)⁻¹ • (Δ - (ε : ℂ) • S₁)) * V + (ε : ℂ)⁻¹ • (W * Δ * Z) := by
      intro Δ
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hεC, one_smul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, smul_add]
      abel
    rw [e1 (F - E)]
    have hinv : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hA : ‖W * ((ε : ℂ)⁻¹ • (F - E - (ε : ℂ) • S₁)) * V‖ ≤ w * (C * ε) * ‖V‖ := by
      refine (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ hw0)) (norm_nonneg _))
      rw [norm_smul, hinv]
      calc ε⁻¹ * ‖F - E - (ε : ℂ) • S₁‖ ≤ ε⁻¹ * (C * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
        _ = C * ε := by field_simp
    have hB : ‖(ε : ℂ)⁻¹ • (W * (F - E) * Z)‖ ≤ w * c₀ * a ^ 2 * ε := by
      rw [norm_smul, hinv]
      have hZ' : ‖Z‖ ≤ c₀ * (a * ε) := hZ.trans (mul_le_mul_of_nonneg_left hd hc₀0)
      calc ε⁻¹ * ‖W * (F - E) * Z‖ ≤ ε⁻¹ * ((w * (a * ε)) * (c₀ * (a * ε))) := by
            refine mul_le_mul_of_nonneg_left ((linfty_opNorm_mul _ _).trans
              (mul_le_mul ((linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hd hw0)) hZ'
                (norm_nonneg _) (by positivity))) (by positivity)
        _ = w * c₀ * a ^ 2 * ε := by field_simp
    calc _ ≤ w * (C * ε) * ‖V‖ + w * c₀ * a ^ 2 * ε := (norm_add_le _ _).trans (add_le_add hA hB)
      _ = w * (C * ‖V‖ + c₀ * a ^ 2) * ε := by ring
  · rw [hD D hD', smul_smul, mul_inv_cancel₀ hεC, one_smul]

/-- **Semisimple eigenvalues are `O(ε)` from `e`.** Under the semisimple hypotheses there are
`ρ > 0` and `K` such that for all small `ε > 0` every `F` with `‖F − E − εS₁‖ ≤ Cε²` has exactly
`m` eigenvalues in `B(e, ρ)`, all with `|μ − e| ≤ Kε` (`K = ‖W S₁ V‖ + 1`). -/
@[tmio T, powerlib_foundation] theorem semisimple_order_one (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) (S₁ : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ F : Matrix ι ι ℂ,
      ‖F - E - (ε : ℂ) • S₁‖ ≤ C * ε ^ 2 →
      rootsIn F.charpoly (ball e ρ) = Fintype.card m ∧
        ∀ μ ∈ spectrum ℂ F, μ ∈ ball e ρ → ‖μ - e‖ ≤ (‖W * S₁ * V‖ + 1) * ε := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := semisimple_first_order hEV hWE hWV hmult S₁ hC
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (K + 1) by positivity)] with
    ε hε ⟨hε0, hεK⟩
  intro F hF
  obtain ⟨B, hB, hcount, hD⟩ := hε F hF
  refine ⟨hcount, fun μ hμ hμb => ?_⟩
  have hpos : 0 < rootsIn (e • (1 : Matrix m m ℂ) + (ε : ℂ) • B).charpoly {μ} := by
    rw [← hD {μ} (Set.singleton_subset_iff.mpr hμb)]
    exact SpectralCount.rootsIn_pos (Matrix.charpoly_monic F).ne_zero
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ) rfl
  rw [SpectralCount.rootsIn_singleton] at hpos
  have hroot := (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).mp hpos
  have h1 := SpectralCount.norm_sub_le_of_isRoot_charpoly hroot e
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le] at h1
  have hKε : K * ε ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεK
    nlinarith
  have h2 : ‖B‖ ≤ ‖W * S₁ * V‖ + 1 := by
    have := norm_le_insert' B (W * S₁ * V)
    linarith [hB]
  calc ‖μ - e‖ ≤ ε * ‖B‖ := h1
    _ ≤ ε * (‖W * S₁ * V‖ + 1) := mul_le_mul_of_nonneg_left h2 hε0.le
    _ = (‖W * S₁ * V‖ + 1) * ε := by ring

/-- **First-order counting by the compressed matrix.** Let no eigenvalue of `W S₁ V` lie on the
circle `|ζ − ν| = ρ'` (`ρ' > 0`). For all small `ε > 0` every `F` with `‖F − E − εS₁‖ ≤ Cε²` has
in `B(e + εν, ερ')` exactly as many eigenvalues as `W S₁ V` has in `B(ν, ρ')`, with
multiplicity: the multipliers near `e` are `e + εν + o(ε)`, `ν` over the eigenvalues of the
compressed first-order term (`semisimple_first_order`, `SpectralCount.rootsIn_charpoly_smul_add`,
`SpectralCount.rootsIn_charpoly_ball_eq`). -/
@[tmio T, powerlib_foundation] theorem semisimple_first_order_count (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) (S₁ : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0 ≤ C) {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * S₁ * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ F : Matrix ι ι ℂ, ‖F - E - (ε : ℂ) • S₁‖ ≤ C * ε ^ 2 →
      rootsIn F.charpoly (ball (e + ε * ν) (ε * ρ')) =
        rootsIn (W * S₁ * V).charpoly (ball ν ρ') := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := semisimple_first_order hEV hWE hWV hmult S₁ hC
  obtain ⟨K', hK'0, hK'⟩ := SpectralCount.exists_resolvent_bound (W * S₁ * V)
    (isCompact_sphere ν ρ') hν
  have hpos1 : (0 : ℝ) < 1 / (K' * K + 1) := by positivity
  have hpos2 : (0 : ℝ) < ρ / (‖ν‖ + ρ' + 1) := by positivity
  filter_upwards [h, Ioo_mem_nhdsGT (lt_min hpos1 hpos2)] with ε hε ⟨hε0, hεlt⟩
  intro F hF
  obtain ⟨B, hB, -, hD⟩ := hε F hF
  have hε1 : ε < 1 / (K' * K + 1) := hεlt.trans_le (min_le_left _ _)
  have hε2 : ε < ρ / (‖ν‖ + ρ' + 1) := hεlt.trans_le (min_le_right _ _)
  have hsub : ball (e + ε * ν) (ε * ρ') ⊆ ball e ρ := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have e1 : z - e = (z - (e + ε * ν)) + ε * ν := by ring
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    rw [lt_div_iff₀ (by positivity)] at hε2
    nlinarith [norm_nonneg ν]
  have hnε : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
  rw [hD _ hsub]
  have h1 := SpectralCount.rootsIn_charpoly_smul_add B e hεC ν ρ'
  rw [hnε] at h1
  rw [h1]
  refine SpectralCount.rootsIn_charpoly_ball_eq hρ' hK' ?_
  rw [lt_div_iff₀ (by positivity)] at hε1
  calc K' * ‖B - W * S₁ * V‖ ≤ K' * (K * ε) := mul_le_mul_of_nonneg_left hB hK'0
    _ < 1 := by nlinarith [mul_nonneg hK'0 hK]

/-- **First-order location of every eigenvalue near `e`.** For every `ρ' > 0` and all small
`ε > 0`, every eigenvalue `μ` of `F` (`‖F − E − εS₁‖ ≤ Cε²`) in `B(e, ρ)` satisfies
`|μ − e − εν| < ερ'` for some eigenvalue `ν` of the compressed matrix `W S₁ V`
(`SpectralCount.eventually_spectrum_near` applied to `B̃ = W S₁ V + O(ε)`). -/
@[tmio T, powerlib_foundation] theorem semisimple_first_order_location (hEV : E * V = e • V)
    (hWE : W * E = e • W) (hWV : W * V = 1)
    (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) (S₁ : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ρ' : ℝ, 0 < ρ' → ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ F : Matrix ι ι ℂ,
      ‖F - E - (ε : ℂ) • S₁‖ ≤ C * ε ^ 2 → ∀ μ ∈ spectrum ℂ F, μ ∈ ball e ρ →
        ∃ ν ∈ spectrum ℂ (W * S₁ * V), ‖μ - e - ε * ν‖ < ε * ρ' := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := semisimple_first_order hEV hWE hWV hmult S₁ hC
  refine ⟨ρ, hρ, fun ρ' hρ' => ?_⟩
  obtain ⟨η, hη, hnear⟩ := SpectralCount.eventually_spectrum_near (W * S₁ * V) hρ'
  filter_upwards [h, Ioo_mem_nhdsGT (show (0 : ℝ) < η / (K + 1) by positivity)] with
    ε hε ⟨hε0, hεη⟩
  intro F hF μ hμ hμb
  obtain ⟨B, hB, -, hD⟩ := hε F hF
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
  have hpos : 0 < rootsIn (e • (1 : Matrix m m ℂ) + (ε : ℂ) • B).charpoly {μ} := by
    rw [← hD {μ} (Set.singleton_subset_iff.mpr hμb)]
    exact SpectralCount.rootsIn_pos (Matrix.charpoly_monic F).ne_zero
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ) rfl
  rw [SpectralCount.rootsIn_singleton] at hpos
  have hmem : μ ∈ (e • (1 : Matrix m m ℂ) + (ε : ℂ) • B).charpoly.roots :=
    (mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
      ((Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).mp hpos)
  rw [SpectralCount.roots_charpoly_smul_add B e hεC, Multiset.mem_map] at hmem
  obtain ⟨x, hx, rfl⟩ := hmem
  have hxσ : x ∈ spectrum ℂ B := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((mem_roots (Matrix.charpoly_monic B).ne_zero).mp hx)
  have hBη : ‖B - W * S₁ * V‖ < η := by
    rw [lt_div_iff₀ (by positivity)] at hεη
    nlinarith
  obtain ⟨ν, hν, hxν⟩ := hnear B hBη x hxσ
  refine ⟨ν, hν, ?_⟩
  rw [show e + (ε : ℂ) * x - e - (ε : ℂ) * ν = (ε : ℂ) * (x - ν) by ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hε0.le]
  exact mul_lt_mul_of_pos_left hxν hε0

end FirstOrder

end powerlib.LinearAlgebra.Semisimple
