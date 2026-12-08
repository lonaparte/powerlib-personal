import theorem.GridTiedConverter.GFL.Parametric.AngleModulationHopf

/-! # GFL converter under grid-angle variation: `det(sI − A₀) = D_GFL(s)` at every parameter

`GFL.Parametric.AngleModulation` identifies `det(sI − A₀)` with the source's quartic `D_GFL` by
way of the four-state model `DCLink.FourState`, whose `A₀` equals the matrix `A₀` of the source
only at the operating point `V₀ sin δ₀ = X_g i_{d0}` (`A0_eq_fourState`). The identity itself
does not need the operating point: `A₀` and `D_GFL` are both written in the coefficients
`v_{d0} = V₀ cos δ₀`, `A₃₁`, `Γ = X_g A₃₁` and the gains, and the determinant expands to `D_GFL`
for every parameter. The resolvent form of the first-order response and the spectrum at the
Hopf point therefore hold without the operating-point hypothesis.

Model boundary.
* The matrix `A₀` and the quartic `D_GFL` of `GFL.Parametric.AngleModulation` for arbitrary
  real parameters (`Params`); no hypothesis on `δ₀`.
* The Hopf conditions of `GFL.Parametric.AngleModulationHopf`: `a₁ = a₃Ω²`, `a₀ = (a₂ − Ω²)Ω²`,
  `a₃ > 0`, `a₂ > Ω²`.

Source: slides "Hidden Instability of Grid-Following Converters Under Small Grid Angle
Variations" (KTH, 2026-11-27), pp. 10, 19–23, 29.

Results.
* `det_characteristicMatrix_A0_eq_Dg` — `det(sI − A₀) = D_GFL(s)` for every parameter
  (cofactor expansion along the first row).
* `zc_eq_resolvent` — `z⁽¹⁾ = −s(sI − A₀)⁻¹e₁` whenever `D_GFL(s) ≠ 0` (`zc_eq`).
* `geig_re_neg` — under the Hopf conditions every eigenvalue of `A₀` other than `±jΩ` has
  negative real part (`Criteria.det_characteristicMatrix_eq_zero_of_eigenpair`,
  `Criteria.quartic_hopf_re_neg`).

Corrections.
* `AngleModulation.Params.zc_eq_inv`, `det_characteristicMatrix_A0` and
  `AngleModulationHopf.Params.geig_stable` carry the hypothesis `V₀ sin δ₀ = X_g i_{d0}`; it is
  not needed (the statements here are the same with the hypothesis removed).

Family and connection conclusions.
None: static evidence on the GFL model (characteristic polynomial, resolvent, spectrum).
-/

noncomputable section
namespace powerlib.GFL.Parametric.AngleModulation
open Complex Matrix

namespace Params
variable (p : Params)

/-- `det(sI − A₀) = D_GFL(s)` for every parameter: cofactor expansion of the source's `A₀`. -/
@[tmio M, powerlib_domain] theorem det_characteristicMatrix_A0_eq_Dg (s : ℂ) :
    (Linear.characteristicMatrix p.A0 s).det = p.Dg s := by
  have a1 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
  have a2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  have a3 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
  rw [Linear.characteristicMatrix, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, A0, Matrix.submatrix, Matrix.one_apply, a1, a2,
    a3, Linear.complexify]
  simp only [Dg, Ldc, Gam, A31]
  push_cast
  ring

/-- `z⁽¹⁾ = −s (sI − A₀)⁻¹ e₁` whenever `D_GFL(s) ≠ 0`, at every parameter. -/
@[tmio M, powerlib_domain] theorem zc_eq_resolvent {s : ℂ} (hD : p.Dg s ≠ 0) :
    p.zc s = -s • ((Linear.characteristicMatrix p.A0 s)⁻¹ *ᵥ Pi.single 0 1) := by
  have hu : IsUnit (Linear.characteristicMatrix p.A0 s).det := by
    rw [p.det_characteristicMatrix_A0_eq_Dg]; exact isUnit_iff_ne_zero.2 hD
  have hM : Linear.characteristicMatrix p.A0 s *ᵥ p.zc s = -s • Pi.single 0 1 := by
    rw [Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact p.zc_eq hD
  calc p.zc s = ((Linear.characteristicMatrix p.A0 s)⁻¹ * Linear.characteristicMatrix p.A0 s) *ᵥ
        p.zc s := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = _ := by rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul]

/-- Under the Hopf conditions and `a₃ > 0`, `a₂ > Ω²`, every eigenvalue of `A₀` other than `±jΩ`
has negative real part, at every parameter: it is a root of `D_GFL`. -/
@[tmio M, powerlib_domain] theorem geig_re_neg {Ω : ℝ} (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2) (μ : ℂ)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (he : p.A0.map (algebraMap ℝ ℂ) *ᵥ v = μ • v)
    (h1 : μ ≠ Ω * I) (h2 : μ ≠ -(Ω * I)) : μ.re < 0 := by
  have hP : p.Dg μ = 0 := by
    rw [← p.det_characteristicMatrix_A0_eq_Dg]
    exact Criteria.det_characteristicMatrix_eq_zero_of_eigenpair _ hv he
  rw [p.Dg_eq] at hP
  exact Criteria.quartic_hopf_re_neg hA hB h3 hq hP h1 h2

end Params
end powerlib.GFL.Parametric.AngleModulation
