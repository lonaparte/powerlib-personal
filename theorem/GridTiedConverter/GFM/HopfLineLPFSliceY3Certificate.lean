import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3CoefficientG2

/-! # The VSM with a power filter on the zero-current slice, part `Y3Certificate`

Part `Y3Certificate` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Internal.sl_Y3` — identity `w … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
namespace Internal
end Internal
open Internal

@[tmio M, powerlib_domain] theorem Internal.sl_Y3 {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) =
      O ^ 2 * (σ ^ 2 + w ^ 2 - O ^ 2 + 2 * σ * d))
    (h2 : c * g * w = O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) ^ 2 * (sliceVecP d c σ w (-O) j ⬝ᵥ
      slBil c g (sliceVecQ d σ w (-O) j) (slS d c g σ w O j)) =
      slY3r d σ w O + slY3i d σ w O * j := by
  have hH1 : slY3RelationH1 d c σ w O = 0 := by
    exact sub_eq_zero.mpr h1
  have hH2 :
      slY3RelationH2Constant d c σ w O + g * slY3RelationH2Linear c w = 0 := by
    simp only [slY3RelationH2Constant, slY3RelationH2Linear]
    linear_combination h2
  have hHJ : slY3RelationHJ j = 0 := by
    simp only [slY3RelationHJ, hj]
    ring
  apply sub_eq_zero.mp
  calc
    w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) ^ 2 *
          (sliceVecP d c σ w (-O) j ⬝ᵥ
            slBil c g (sliceVecQ d σ w (-O) j) (slS d c g σ w O j)) -
        (slY3r d σ w O + slY3i d σ w O * j) =
        slY3TargetG0 d c σ w O j + g * slY3TargetG1 d c σ w O j +
          g ^ 2 * slY3TargetG2 d c σ w O j := by
      simp only [slY3TargetG0, slY3TargetG1, slY3TargetG2, slBil, dotProduct,
        Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons, slS_zero_affine, slS_four_affine]
      ring
    _ =
        (slY3K1 d c σ w O j * slY3RelationH1 d c σ w O +
          slY3K20 d c σ w O j * slY3RelationH2Constant d c σ w O) +
        g * (slY3K20 d c σ w O j * slY3RelationH2Linear c w +
          slY3K21 d c σ w O j * slY3RelationH2Constant d c σ w O +
          slY3KJ1 d c σ w O j * slY3RelationHJ j) +
        g ^ 2 * (slY3K21 d c σ w O j * slY3RelationH2Linear c w +
          slY3KJ2 d c σ w O j * slY3RelationHJ j) := by
      rw [slY3_coefficient_g0, slY3_coefficient_g1, slY3_coefficient_g2]
    _ =
        (slY3K20 d c σ w O j + g * slY3K21 d c σ w O j) *
          (slY3RelationH2Constant d c σ w O + g * slY3RelationH2Linear c w) := by
      rw [hH1, hHJ]
      ring
    _ = 0 := by rw [hH2, mul_zero]

end VSMLPF
end powerlib.GFM.Line
