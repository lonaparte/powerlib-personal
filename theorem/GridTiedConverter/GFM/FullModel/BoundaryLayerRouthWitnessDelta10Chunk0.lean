import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDelta8

/-! # The boundary layer decided symbolically: the witness family, part `Delta10Chunk0`

Part `Delta10Chunk0` of the proof split of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blDelta10Coeffs` — definition
* `blDelta10Chunk0` — definition
* `blDelta10Chunk0_eq` — identity `Criteria.BilharzPoly.quintic10_0 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate

def blDelta10Coeffs (t : ℝ) : Fin 5 → ℂ :=
  FastLevel.coeffs t (2 * t ^ 2) (t / 10) 1 1 10 (28 / 15) 0 24 0 0 0

def blDelta10Chunk0 (t : ℝ) : ℝ :=
  (3737684099072 / 421875) * t ^ 16 + (219430547173376 / 6328125) * t ^ 15
    + (7242420067116032 / 94921875) * t ^ 14 + (54057757161841408 / 94921875) * t ^ 13
    + (129470545215103616 / 94921875) * t ^ 12 + (6390146804411648 / 1265625) * t ^ 11
    + (62824867393438336 / 3796875) * t ^ 10 + (1333485233775104 / 50625) * t ^ 9
    + (72921639744512 / 5625) * t ^ 8 - (103917094912 / 25) * t ^ 7
    - (105300559872 / 25) * t ^ 6 - 764411904 * t ^ 5

@[tmio M, powerlib_domain] theorem blDelta10Chunk0_eq (t : ℝ) :
    Criteria.BilharzPoly.quintic10_0 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_1 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_2 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im
      + Criteria.BilharzPoly.quintic10_3 (blDelta10Coeffs t 4).re (blDelta10Coeffs t 4).im
        (blDelta10Coeffs t 3).re (blDelta10Coeffs t 3).im
        (blDelta10Coeffs t 2).re (blDelta10Coeffs t 2).im
        (blDelta10Coeffs t 1).re (blDelta10Coeffs t 1).im
        (blDelta10Coeffs t 0).re (blDelta10Coeffs t 0).im = blDelta10Chunk0 t := by
  dsimp [blDelta10Coeffs, FastLevel.coeffs, Criteria.BilharzPoly.quintic10_0,
    Criteria.BilharzPoly.quintic10_1, Criteria.BilharzPoly.quintic10_2,
    Criteria.BilharzPoly.quintic10_3, blDelta10Chunk0]
  ring

end powerlib.GFM.FullModel
