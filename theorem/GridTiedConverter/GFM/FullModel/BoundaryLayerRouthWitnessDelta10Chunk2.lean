import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDelta10Chunk1

/-! # The boundary layer decided symbolically: the witness family, part `Delta10Chunk2`

Part `Delta10Chunk2` of the proof split of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blDelta10Chunk2` — definition
* `blDelta10Chunk2_eq` — identity `Criteria.BilharzPoly.quintic10_7 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate

def blDelta10Chunk2 (t : ℝ) : ℝ :=
  -(58443787730944 / 1265625) * t ^ 15 - (18844798673813504 / 18984375) * t ^ 14
    - (146019200988012544 / 18984375) * t ^ 13 - (527835108183719936 / 18984375) * t ^ 12
    - (116033189240493824 / 2109375) * t ^ 11 - (260579586052182272 / 3796875) * t ^ 10
    - (823454848591616 / 50625) * t ^ 9 + (231290196222208 / 5625) * t ^ 8
    + (731086024192 / 25) * t ^ 7 + 5406621696 * t ^ 6

@[tmio M, powerlib_domain] theorem blDelta10Chunk2_eq (t : ℝ) :
    Criteria.BilharzPoly.quintic10_7 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_8 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_9 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im = blDelta10Chunk2 t := by
  dsimp [blDelta10Coeffs, FastLevel.coeffs, Criteria.BilharzPoly.quintic10_7,
    Criteria.BilharzPoly.quintic10_8, Criteria.BilharzPoly.quintic10_9, blDelta10Chunk2]
  ring

end powerlib.GFM.FullModel
