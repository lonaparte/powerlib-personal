import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY1

/-! # The VSM with a power filter on the zero-current slice, part `Y2`

Part `Y2` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Internal.sl_Y2` — identity `w … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
namespace Internal
end Internal
open Internal

@[tmio M, powerlib_domain] theorem Internal.sl_Y2 {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) =
      O ^ 2 * (σ ^ 2 + w ^ 2 - O ^ 2 + 2 * σ * d))
    (h2 : c * g * w = O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) * (sliceVecP d c σ w (-O) j ⬝ᵥ
        slBil c g (sliceVecQ d σ w O j) (slR σ w O)) =
      slY2r d σ w O + slY2i d σ w O * j := by
  simp only [sliceVecP, slBil, sliceVecQ, slR, slY2r, slY2i, dotProduct, Fin.sum_univ_five,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((((d * σ ^ (8:ℕ) * w * O * j + d * σ ^ (7:ℕ) * w * O ^ (2:ℕ) +
    3 * d * σ ^ (6:ℕ) * w ^ (3:ℕ) * O * j + 3 * d * σ ^ (6:ℕ) * w * O ^ (3:ℕ) * j) +
    (-d * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) - d * σ ^ (5:ℕ) * w * O ^ (4:ℕ) +
    3 * d * σ ^ (4:ℕ) * w ^ (5:ℕ) * O * j + 2 * d * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j -
    d * σ ^ (4:ℕ) * w * O ^ (5:ℕ) * j)) + ((-5 * d * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ) +
    2 * d * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) - d * σ ^ (3:ℕ) * w * O ^ (6:ℕ) +
    d * σ ^ (2:ℕ) * w ^ (7:ℕ) * O * j - d * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (3:ℕ) * j) +
    (3 * d * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (5:ℕ) * j - 3 * d * σ ^ (2:ℕ) * w * O ^ (7:ℕ) * j -
    3 * d * σ * w ^ (7:ℕ) * O ^ (2:ℕ) + 3 * d * σ * w ^ (5:ℕ) * O ^ (4:ℕ) -
    d * σ * w ^ (3:ℕ) * O ^ (6:ℕ)))) + (((d * σ * w * O ^ (8:ℕ) + σ ^ (8:ℕ) * w * O ^ (2:ℕ) +
    2 * σ ^ (6:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) - 2 * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j -
    2 * σ ^ (5:ℕ) * w * O ^ (5:ℕ) * j) + (4 * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) -
    4 * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (3:ℕ) * j - 4 * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (5:ℕ) * j -
    2 * σ ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (2:ℕ) + 8 * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ))) +
    ((2 * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) - 2 * σ * w ^ (7:ℕ) * O ^ (3:ℕ) * j +
    6 * σ * w ^ (5:ℕ) * O ^ (5:ℕ) * j - 6 * σ * w ^ (3:ℕ) * O ^ (7:ℕ) * j +
    2 * σ * w * O ^ (9:ℕ) * j) + (-w ^ (9:ℕ) * O ^ (2:ℕ) + 4 * w ^ (7:ℕ) * O ^ (4:ℕ) -
    6 * w ^ (5:ℕ) * O ^ (6:ℕ) + 4 * w ^ (3:ℕ) * O ^ (8:ℕ) - w * O ^ (10:ℕ))))) * h1 +
    ((((2 * d * σ ^ (8:ℕ) * w + 3 * d * σ ^ (7:ℕ) * w * O * j + 5 * d * σ ^ (6:ℕ) * w ^ (3:ℕ) -
    3 * d * σ ^ (6:ℕ) * w * O ^ (2:ℕ)) + (5 * d * σ ^ (5:ℕ) * w ^ (3:ℕ) * O * j -
    3 * d * σ ^ (5:ℕ) * w * O ^ (3:ℕ) * j + 3 * d * σ ^ (4:ℕ) * w ^ (5:ℕ) +
    2 * d * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) - d * σ ^ (4:ℕ) * w * O ^ (4:ℕ))) +
    ((d * σ ^ (3:ℕ) * w ^ (5:ℕ) * O * j + 6 * d * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j -
    3 * d * σ ^ (3:ℕ) * w * O ^ (5:ℕ) * j - d * σ ^ (2:ℕ) * w ^ (7:ℕ) +
    9 * d * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ)) + (-11 * d * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    3 * d * σ ^ (2:ℕ) * w * O ^ (6:ℕ) - d * σ * w ^ (7:ℕ) * O * j +
    9 * d * σ * w ^ (5:ℕ) * O ^ (3:ℕ) * j - 11 * d * σ * w ^ (3:ℕ) * O ^ (5:ℕ) * j))) +
    (((3 * d * σ * w * O ^ (7:ℕ) * j - d * w ^ (9:ℕ) + 4 * d * w ^ (7:ℕ) * O ^ (2:ℕ) -
    6 * d * w ^ (5:ℕ) * O ^ (4:ℕ) + 4 * d * w ^ (3:ℕ) * O ^ (6:ℕ)) + (-d * w * O ^ (8:ℕ) -
    4 * σ ^ (7:ℕ) * w * O ^ (2:ℕ) - 6 * σ ^ (6:ℕ) * w * O ^ (3:ℕ) * j -
    6 * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) + 2 * σ ^ (5:ℕ) * w * O ^ (4:ℕ))) +
    ((-4 * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j - 12 * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    4 * σ ^ (3:ℕ) * w * O ^ (6:ℕ) + 2 * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (3:ℕ) * j -
    16 * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (5:ℕ) * j) + (6 * σ ^ (2:ℕ) * w * O ^ (7:ℕ) * j +
    2 * σ * w ^ (7:ℕ) * O ^ (2:ℕ) - 6 * σ * w ^ (5:ℕ) * O ^ (4:ℕ) + 6 * σ * w ^ (3:ℕ) * O ^ (6:ℕ) -
    2 * σ * w * O ^ (8:ℕ))))) * h2 + ((((2 * d ^ (2:ℕ) * c * σ ^ (9:ℕ) * w * O ^ (2:ℕ) +
    6 * d ^ (2:ℕ) * c * σ ^ (7:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) -
    2 * d ^ (2:ℕ) * c * σ ^ (7:ℕ) * w * O ^ (4:ℕ) +
    6 * d ^ (2:ℕ) * c * σ ^ (5:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ) +
    4 * d ^ (2:ℕ) * c * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) -
    2 * d ^ (2:ℕ) * c * σ ^ (5:ℕ) * w * O ^ (6:ℕ)) +
    (2 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (7:ℕ) * O ^ (2:ℕ) +
    6 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ) -
    10 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) +
    2 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w * O ^ (8:ℕ) - 2 * d ^ (2:ℕ) * σ ^ (8:ℕ) * w * O ^ (4:ℕ) -
    6 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ))) +
    ((2 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w * O ^ (6:ℕ) - 6 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ)
    - 4 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) + 2 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w * O ^ (8:ℕ)
    - 2 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (4:ℕ) -
    6 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ)) +
    (10 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (8:ℕ) - 2 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w * O ^ (10:ℕ)
    - 6 * d * c * σ ^ (8:ℕ) * w * O ^ (4:ℕ) - 14 * d * c * σ ^ (6:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    2 * d * c * σ ^ (6:ℕ) * w * O ^ (6:ℕ) - 10 * d * c * σ ^ (4:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ) -
    20 * d * c * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ)))) + (((6 * d * c * σ ^ (4:ℕ) * w * O ^ (8:ℕ) -
    2 * d * c * σ ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (4:ℕ) - 6 * d * c * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ) +
    10 * d * c * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (8:ℕ) - 2 * d * c * σ ^ (2:ℕ) * w * O ^ (10:ℕ) -
    2 * d * σ ^ (9:ℕ) * w * O ^ (4:ℕ)) + (-6 * d * σ ^ (7:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    6 * d * σ ^ (7:ℕ) * w * O ^ (6:ℕ) - 6 * d * σ ^ (5:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ) +
    4 * d * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) + 2 * d * σ ^ (5:ℕ) * w * O ^ (8:ℕ) -
    2 * d * σ ^ (3:ℕ) * w ^ (7:ℕ) * O ^ (4:ℕ))) + ((-2 * d * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ) +
    26 * d * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (8:ℕ) - 6 * d * σ ^ (3:ℕ) * w * O ^ (10:ℕ) +
    4 * c * σ ^ (7:ℕ) * w * O ^ (6:ℕ) + 8 * c * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) +
    4 * c * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ)) + (16 * c * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (8:ℕ) -
    4 * c * σ ^ (3:ℕ) * w * O ^ (10:ℕ) + 4 * σ ^ (8:ℕ) * w * O ^ (6:ℕ) +
    8 * σ ^ (6:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) + 4 * σ ^ (4:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ) +
    16 * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (8:ℕ) - 4 * σ ^ (4:ℕ) * w * O ^ (10:ℕ))))) * hj


end VSMLPF
end powerlib.GFM.Line
