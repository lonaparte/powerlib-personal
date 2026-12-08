import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessData

/-! # BoundaryLayerRouthWitnessDeltaLow: a layer of
  `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`

Part of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`, split into layer modules; the
  header there gives the model, the
derivation and the sources.

Scope.
* As in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: as in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Results.
* `blFamily_fastDelta0` — `Δ₂` of the witness family.
* `blFamily_fastDelta1` — `Δ₄` of the witness family.
* `blFamily_fastDelta2` — `Δ₆` of the witness family.

Corrections.
None.

Family and connection conclusions.
None here; see `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.
-/
noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open powerlib.SingularPerturbation (realify)

/-- `Δ₂` of the witness family. -/
@[tmio M, powerlib_domain] theorem blFamily_fastDelta0 {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastDelta 0 = (11 * t + 10) / 10 := by
  rw [Params.fastDelta, blFamily_fastCoeff ht]
  simp only [FastLevel.coeffs, Criteria.quinticBilharz2, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Criteria.BilharzPoly.quintic2]
  ring

/-- `Δ₄` of the witness family. -/
@[tmio M, powerlib_domain] theorem blFamily_fastDelta1 {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastDelta 1 = blR4 t / 1000 := by
  rw [Params.fastDelta, blFamily_fastCoeff ht]
  simp only [FastLevel.coeffs, Criteria.quinticBilharz4, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Criteria.BilharzPoly.quintic4, blR4]
  ring

/-- `Δ₆` of the witness family. -/
@[tmio M, powerlib_domain] theorem blFamily_fastDelta2 {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastDelta 2 = t * blR6 t / 450000 := by
  rw [Params.fastDelta, blFamily_fastCoeff ht]
  simp only [FastLevel.coeffs, Criteria.quinticBilharz6, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Criteria.BilharzPoly.quintic6, blR6]
  ring


end powerlib.GFM.FullModel
