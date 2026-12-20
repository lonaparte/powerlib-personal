import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3CoefficientG0

/-! # The VSM with a power filter on the zero-current slice, part `Y3CoefficientG1`

Part `Y3CoefficientG1` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `slY3_coefficient_g1` — identity `slY3TargetG1 … = …`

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
@[powerlib_foundation] theorem slY3_coefficient_g1 (d c σ w O j : ℂ) :
    slY3TargetG1 d c σ w O j =
      slY3K20 d c σ w O j * slY3RelationH2Linear c w +
      slY3K21 d c σ w O j * slY3RelationH2Constant d c σ w O +
      slY3KJ1 d c σ w O j * slY3RelationHJ j := by
  simp only [slY3TargetG1, slY3K20, slY3RelationH2Linear, slY3K21,
    slY3RelationH2Constant, slY3KJ1, slY3KJ2, slY3RelationHJ, slS0Constant, slS0Linear,
    slS4Constant, sliceVecQ, sliceVecP, slS, slY3CoeffH2, slY3CoeffHJ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
    ring

end Internal
end VSMLPF
end powerlib.GFM.Line
