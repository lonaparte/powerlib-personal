import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessData

/-! # The boundary layer decided symbolically: the witness family, part `DeltaLow`

Part `DeltaLow` of the proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blFamily_fastDelta0` — `Δ₂` of the witness family.
* `blFamily_fastDelta1` — `Δ₄` of the witness family.
* `blFamily_fastDelta2` — `Δ₆` of the witness family.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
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
