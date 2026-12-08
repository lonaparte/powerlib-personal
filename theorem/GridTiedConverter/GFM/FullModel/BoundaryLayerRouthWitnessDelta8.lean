import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDeltaLow

/-! # BoundaryLayerRouthWitnessDelta8: a layer of
  `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`

Part of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`, split into layer modules; the
  header there gives the model, the
derivation and the sources.

Scope.
* As in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: as in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Results.
* `blFamily_fastDelta3` — `Δ₈` of the witness family.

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

/-- `Δ₈` of the witness family. -/
@[tmio M, powerlib_domain] theorem blFamily_fastDelta3 {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastDelta 3 = t ^ 2 * blR8 t / 12656250 := by
  rw [Params.fastDelta, blFamily_fastCoeff ht]
  simp only [FastLevel.coeffs, Criteria.quinticBilharz8, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Criteria.BilharzPoly.quintic8, Criteria.BilharzPoly.quintic8_0,
    Criteria.BilharzPoly.quintic8_1, Criteria.BilharzPoly.quintic8_2,
    Criteria.BilharzPoly.quintic8_3, Criteria.BilharzPoly.quintic8_4, blR8]
  ring


end powerlib.GFM.FullModel
