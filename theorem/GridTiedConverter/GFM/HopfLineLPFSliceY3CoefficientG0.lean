import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3Components

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
namespace Internal

set_option maxHeartbeats 1000000 in
@[powerlib_foundation] theorem slY3_coefficient_g0 (d c σ w O j : ℂ) :
    slY3TargetG0 d c σ w O j =
      slY3K1 d c σ w O j * slY3RelationH1 d c σ w O +
      slY3K20 d c σ w O j * slY3RelationH2Constant d c σ w O := by
  simp only [slY3TargetG0, slY3K1, slY3RelationH1, slY3K20,
    slY3RelationH2Constant, slS0Constant, sliceVecQ, sliceVecP, slS, slY3r, slY3i,
    slY3CoeffH1, slY3CoeffH2, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
    ring

end Internal
end VSMLPF
end powerlib.GFM.Line
