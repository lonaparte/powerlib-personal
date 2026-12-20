import theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore

/-! # The VSM with a power filter on the zero-current slice, part `Y1`

Part `Y1` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `slicePairRe` — The real part of `Q_c ⟨p̃, q⟩`, reduced modulo the Hopf relations
  (`Q_c = d (σ² + w² − ω²) − 2σω²`, `p̃` the unnormalised left eigenvector of the slice).
* `slicePairIm` — The imaginary part of `Q_c ⟨p̃, q⟩`, reduced modulo the Hopf relations
  (`Q_c = d (σ² + w² − ω²) − 2σω²`, `p̃` the unnormalised left eigenvector of the slice).
* `sliceShiftRe` — The real part of `Q_c χ`, reduced modulo the Hopf relations
  (`χ(s) = s(s + d)(s + c)((s + σ)² + w²) + c g w` at `s = 2iω`).
* `sliceShiftIm` — The imaginary part of `Q_c χ`, reduced modulo the Hopf relations
  (`χ(s) = s(s + d)(s + c)((s + σ)² + w²) + c g w` at `s = 2iω`).
* `Internal.sl_Y1` — identity `w … = …`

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

/-- The real part of `Q_c ⟨p̃, q⟩`, reduced modulo the Hopf relations (`Q_c = d (σ² + w² − ω²) −
2σω²`, `p̃` the unnormalised left eigenvector of the slice). -/
def slicePairRe {R : Type*} [CommRing R] (d σ w ω : R) : R :=
  4 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w * ω ^ (2:ℕ) + 4 * d ^ (2:ℕ) * σ * w ^ (3:ℕ) * ω ^ (2:ℕ) +
    2 * d * σ ^ (4:ℕ) * w * ω ^ (2:ℕ) + 4 * d * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (2:ℕ) -
    4 * d * σ ^ (2:ℕ) * w * ω ^ (4:ℕ) + 2 * d * w ^ (5:ℕ) * ω ^ (2:ℕ) -
    4 * d * w ^ (3:ℕ) * ω ^ (4:ℕ) + 2 * d * w * ω ^ (6:ℕ) + 4 * σ * w * ω ^ (6:ℕ)

/-- The imaginary part of `Q_c ⟨p̃, q⟩`, reduced modulo the Hopf relations (`Q_c = d (σ² + w² − ω²)
− 2σω²`, `p̃` the unnormalised left eigenvector of the slice). -/
def slicePairIm {R : Type*} [CommRing R] (d σ w ω : R) : R :=
  -2 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w * ω - 4 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω -
    2 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w * ω ^ (3:ℕ) - 2 * d ^ (2:ℕ) * w ^ (5:ℕ) * ω +
    6 * d ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (3:ℕ) - 4 * d ^ (2:ℕ) * w * ω ^ (5:ℕ) +
    4 * d * σ ^ (3:ℕ) * w * ω ^ (3:ℕ) + 4 * d * σ * w ^ (3:ℕ) * ω ^ (3:ℕ) -
    4 * d * σ * w * ω ^ (5:ℕ) - 2 * σ ^ (4:ℕ) * w * ω ^ (3:ℕ) -
    4 * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (3:ℕ) - 10 * σ ^ (2:ℕ) * w * ω ^ (5:ℕ) -
    2 * w ^ (5:ℕ) * ω ^ (3:ℕ) + 6 * w ^ (3:ℕ) * ω ^ (5:ℕ) - 4 * w * ω ^ (7:ℕ)

/-- The real part of `Q_c χ`, reduced modulo the Hopf relations (`χ(s) = s(s + d)(s + c)((s + σ)² +
w²) + c g w` at `s = 2iω`). -/
def sliceShiftRe {R : Type*} [CommRing R] (d σ w ω : R) : R :=
  -3 * d ^ (2:ℕ) * σ ^ (4:ℕ) * ω ^ (2:ℕ) - 6 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * ω ^ (2:ℕ) +
    6 * d ^ (2:ℕ) * σ ^ (2:ℕ) * ω ^ (4:ℕ) - 3 * d ^ (2:ℕ) * w ^ (4:ℕ) * ω ^ (2:ℕ) +
    18 * d ^ (2:ℕ) * w ^ (2:ℕ) * ω ^ (4:ℕ) - 15 * d ^ (2:ℕ) * ω ^ (6:ℕ) +
    24 * d * σ ^ (3:ℕ) * ω ^ (4:ℕ) + 24 * d * σ * w ^ (2:ℕ) * ω ^ (4:ℕ) - 24 * d * σ * ω ^ (6:ℕ) -
    3 * σ ^ (4:ℕ) * ω ^ (4:ℕ) - 6 * σ ^ (2:ℕ) * w ^ (2:ℕ) * ω ^ (4:ℕ) - 42 * σ ^ (2:ℕ) * ω ^ (6:ℕ) -
    3 * w ^ (4:ℕ) * ω ^ (4:ℕ) + 18 * w ^ (2:ℕ) * ω ^ (6:ℕ) - 15 * ω ^ (8:ℕ)

/-- The imaginary part of `Q_c χ`, reduced modulo the Hopf relations (`χ(s) = s(s + d)(s + c)((s +
σ)² + w²) + c g w` at `s = 2iω`). -/
def sliceShiftIm {R : Type*} [CommRing R] (d σ w ω : R) : R :=
  -12 * d ^ (2:ℕ) * σ ^ (3:ℕ) * ω ^ (3:ℕ) - 12 * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * ω ^ (3:ℕ) -
    6 * d * σ ^ (4:ℕ) * ω ^ (3:ℕ) - 12 * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * ω ^ (3:ℕ) +
    30 * d * σ ^ (2:ℕ) * ω ^ (5:ℕ) - 6 * d * w ^ (4:ℕ) * ω ^ (3:ℕ) + 30 * d * w ^ (2:ℕ) * ω ^ (5:ℕ)
    - 24 * d * ω ^ (7:ℕ) - 48 * σ * ω ^ (7:ℕ)

@[tmio M, powerlib_domain] theorem Internal.sl_Y1 {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) =
      O ^ 2 * (σ ^ 2 + w ^ 2 - O ^ 2 + 2 * σ * d))
    (h2 : c * g * w = O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) * (sliceVecP d c σ w (-O) j ⬝ᵥ
        slTri c g (sliceVecQ d σ w O j) (sliceVecQ d σ w O j)
      (sliceVecQ d σ w (-O) j)) =
      slY1r d σ w O + slY1i d σ w O * j := by
  simp only [sliceVecP, slTri, sliceVecQ, slY1r, slY1i, dotProduct, Fin.sum_univ_five, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (((d * σ ^ (6:ℕ) * w ^ (2:ℕ) * O * j -
    8 * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) + 3 * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * O * j -
    7 * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) * j - 16 * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) +
    3 * d * σ ^ (2:ℕ) * w ^ (6:ℕ) * O * j - 10 * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) * j) +
    (7 * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j - 8 * d * σ * w ^ (6:ℕ) * O ^ (2:ℕ) +
    16 * d * σ * w ^ (4:ℕ) * O ^ (4:ℕ) - 8 * d * σ * w ^ (2:ℕ) * O ^ (6:ℕ) + d * w ^ (8:ℕ) * O * j -
    3 * d * w ^ (6:ℕ) * O ^ (3:ℕ) * j + 3 * d * w ^ (4:ℕ) * O ^ (5:ℕ) * j -
    d * w ^ (2:ℕ) * O ^ (7:ℕ) * j)) + ((-4 * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    6 * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) * j - 12 * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) +
    4 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) - 12 * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) * j +
    4 * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j - 12 * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ) +
    16 * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ)) + (-4 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) -
    6 * σ * w ^ (6:ℕ) * O ^ (3:ℕ) * j + 12 * σ * w ^ (4:ℕ) * O ^ (5:ℕ) * j -
    6 * σ * w ^ (2:ℕ) * O ^ (7:ℕ) * j - 4 * w ^ (8:ℕ) * O ^ (2:ℕ) + 12 * w ^ (6:ℕ) * O ^ (4:ℕ) -
    12 * w ^ (4:ℕ) * O ^ (6:ℕ) + 4 * w ^ (2:ℕ) * O ^ (8:ℕ)))) * h1 +
    (((-3 * d * σ ^ (6:ℕ) * w ^ (2:ℕ) - 4 * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O * j -
    9 * d * σ ^ (4:ℕ) * w ^ (4:ℕ) + 5 * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    8 * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O * j + 8 * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) * j) +
    (-9 * d * σ ^ (2:ℕ) * w ^ (6:ℕ) + 14 * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    5 * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) - 4 * d * σ * w ^ (6:ℕ) * O * j +
    8 * d * σ * w ^ (4:ℕ) * O ^ (3:ℕ) * j - 4 * d * σ * w ^ (2:ℕ) * O ^ (5:ℕ) * j)) +
    ((-3 * d * w ^ (8:ℕ) + 9 * d * w ^ (6:ℕ) * O ^ (2:ℕ) - 9 * d * w ^ (4:ℕ) * O ^ (4:ℕ) +
    3 * d * w ^ (2:ℕ) * O ^ (6:ℕ) + 6 * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) +
    8 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) * j) + (12 * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    4 * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) + 8 * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) * j -
    8 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j + 6 * σ * w ^ (6:ℕ) * O ^ (2:ℕ) -
    12 * σ * w ^ (4:ℕ) * O ^ (4:ℕ) + 6 * σ * w ^ (2:ℕ) * O ^ (6:ℕ)))) * h2 +
    ((((2 * d ^ (2:ℕ) * c * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    4 * d ^ (2:ℕ) * c * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) * j +
    6 * d ^ (2:ℕ) * c * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    8 * d ^ (2:ℕ) * c * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    2 * d ^ (2:ℕ) * c * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    8 * d ^ (2:ℕ) * c * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) * j +
    8 * d ^ (2:ℕ) * c * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j +
    6 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ)) +
    ((-8 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) -
    4 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
    8 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    2 * d ^ (2:ℕ) * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ)) +
    (-4 * d ^ (2:ℕ) * c * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (3:ℕ) * j +
    8 * d ^ (2:ℕ) * c * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) * j -
    4 * d ^ (2:ℕ) * c * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) * j +
    2 * d ^ (2:ℕ) * c * σ * w ^ (8:ℕ) * O ^ (2:ℕ) - 6 * d ^ (2:ℕ) * c * σ * w ^ (6:ℕ) * O ^ (4:ℕ))))
    + (((6 * d ^ (2:ℕ) * c * σ * w ^ (4:ℕ) * O ^ (6:ℕ) -
    2 * d ^ (2:ℕ) * c * σ * w ^ (2:ℕ) * O ^ (8:ℕ) +
    4 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) +
    8 * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j) +
    (8 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) -
    8 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) +
    8 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) * j -
    8 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) * j +
    4 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ))) +
    ((-8 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) +
    4 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) +
    4 * d * c * g * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
    4 * d * c * g * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ)) +
    (-4 * d * c * g * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    16 * d * c * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j +
    16 * d * c * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    16 * d * c * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) +
    16 * d * c * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) * j)))) +
    (((-16 * d * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) * j -
    2 * d * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) + 4 * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) * j -
    6 * d * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
    8 * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    10 * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) + 8 * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) * j -
    24 * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) * j) + ((-6 * d * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) +
    8 * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    4 * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) -
    8 * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ)) +
    (10 * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) + 4 * d * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (5:ℕ) * j -
    8 * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (7:ℕ) * j + 4 * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (9:ℕ) * j -
    2 * d * σ * w ^ (8:ℕ) * O ^ (4:ℕ)))) + (((6 * d * σ * w ^ (6:ℕ) * O ^ (6:ℕ) -
    6 * d * σ * w ^ (4:ℕ) * O ^ (8:ℕ) + 2 * d * σ * w ^ (2:ℕ) * O ^ (10:ℕ) -
    8 * c * g * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ)) + (-8 * c * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) -
    16 * c * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) * j - 8 * c * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) +
    8 * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) + 4 * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ))) +
    ((-8 * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) * j + 8 * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) -
    16 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) + 8 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ)) +
    (-8 * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (7:ℕ) * j + 8 * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (9:ℕ) * j +
    4 * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) - 8 * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) +
    4 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ)))))) * hj


end VSMLPF
end powerlib.GFM.Line
