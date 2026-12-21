import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3CoefficientG1

/-! # The VSM with a power filter on the zero-current slice, part `Y3CoefficientG2`

Part `Y3CoefficientG2` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `slY3_coefficient_g2` — identity `slY3TargetG2 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
namespace Internal

set_option maxHeartbeats 1000000 in
@[powerlib_foundation] theorem slY3_coefficient_g2 (d c σ w O j : ℂ) :
    slY3TargetG2 d c σ w O j =
      slY3K21 d c σ w O j * slY3RelationH2Linear c w +
      slY3KJ2 d c σ w O j * slY3RelationHJ j := by
  simp only [slY3TargetG2, slY3K20, slY3K21, slY3RelationH2Linear, slY3KJ2,
    slY3RelationHJ, slS0Constant, slS0Linear, slS4Constant, slS4Linear,
    sliceVecQ, sliceVecP, slS, slY3CoeffH2, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
    ring

end Internal
end VSMLPF
end powerlib.GFM.Line
