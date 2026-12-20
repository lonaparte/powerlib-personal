import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDelta10Chunk2

/-! # The boundary layer decided symbolically: the witness family, part `Delta10Chunk3`

Part `Delta10Chunk3` of the proof split of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blDelta10Chunk3` — definition
* `blDelta10Chunk3_eq` — identity `Criteria.BilharzPoly.quintic10_10 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate

def blDelta10Chunk3 (t : ℝ) : ℝ :=
  (208445390913536 / 3796875) * t ^ 14 + (10785857249312768 / 18984375) * t ^ 13
    + (19044515075588096 / 3796875) * t ^ 12 + (129740280759252992 / 6328125) * t ^ 11
    + (148344901888183552 / 3796875) * t ^ 10 - (7629551370632704 / 253125) * t ^ 9
    - (805632907019008 / 16875) * t ^ 8 - (4901504087552 / 375) * t ^ 7
    - (893171712 / 25) * t ^ 6 + 84934656 * t ^ 5

@[tmio M, powerlib_domain] theorem blDelta10Chunk3_eq (t : ℝ) :
    Criteria.BilharzPoly.quintic10_10 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_11 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_12 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_13 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im = blDelta10Chunk3 t := by
  dsimp [blDelta10Coeffs, FastLevel.coeffs, Criteria.BilharzPoly.quintic10_10,
    Criteria.BilharzPoly.quintic10_11, Criteria.BilharzPoly.quintic10_12,
    Criteria.BilharzPoly.quintic10_13, blDelta10Chunk3]
  ring

end powerlib.GFM.FullModel
