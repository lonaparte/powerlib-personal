import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDelta10Chunk0

/-! # The boundary layer decided symbolically: the witness family, part `Delta10Chunk1`

Part `Delta10Chunk1` of the proof split of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blDelta10Chunk1` — definition
* `blDelta10Chunk1_eq` — identity `Criteria.BilharzPoly.quintic10_4 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate

def blDelta10Chunk1 (t : ℝ) : ℝ :=
  (3819690134306816 / 6328125) * t ^ 14 + (12563655424442368 / 2109375) * t ^ 13
    + (153026579875674112 / 6328125) * t ^ 12 + (248126813799584768 / 6328125) * t ^ 11
    + (6650012245356032 / 421875) * t ^ 10 - (3353041272132608 / 253125) * t ^ 9
    - (23807223306752 / 3375) * t ^ 8 + (945101704192 / 375) * t ^ 7
    + (17163055104 / 25) * t ^ 6 - 169869312 * t ^ 5

@[tmio M, powerlib_domain] theorem blDelta10Chunk1_eq (t : ℝ) :
    Criteria.BilharzPoly.quintic10_4 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_5 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_6 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im = blDelta10Chunk1 t := by
  dsimp [blDelta10Coeffs, FastLevel.coeffs, Criteria.BilharzPoly.quintic10_4,
    Criteria.BilharzPoly.quintic10_5, Criteria.BilharzPoly.quintic10_6, blDelta10Chunk1]
  ring

end powerlib.GFM.FullModel
