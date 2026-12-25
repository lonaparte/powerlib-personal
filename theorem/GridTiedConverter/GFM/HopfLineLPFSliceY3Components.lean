import theorem.Dynamics.PolyIdentity
import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3CoeffHJ

/-! # The VSM with a power filter on the zero-current slice, part `Y3Components`

Part `Y3Components` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `slS0Constant` — definition
* `slS4Constant` — definition
* `slS0Linear` — definition
* `slS4Linear` — definition
* `slS_zero_affine` — `slS d c g σ w O j 0 = slS0Constant d c σ w O j + g * slS0Linear d c σ w O j`
* `slS_four_affine` — `slS d c g σ w O j 4 = slS4Constant d c σ w O j + g * slS4Linear d c σ w O j`
* `slY3RelationH1` — definition
* `slY3RelationH2Constant` — definition
* `slY3RelationH2Linear` — definition
* `slY3RelationHJ` — definition
* `slY3K1` … `slY3K21` (3 definitions; e.g. `slY3K1`: definition)
* `slY3KJ2` — definition
* `slY3KJ1` — definition
* `slY3K1_constant` — `slY3CoeffH1 d c g σ w O j = slY3K1 d c σ w O j`
* `slY3K2_affine` — `slY3CoeffH2 d c g σ w O j = slY3K20 d c σ w O j + g * slY3K21 d c σ w O j`
* `slY3KJ_quadratic` — identity `slY3CoeffHJ … = …`
* `slY3TargetG0` … `slY3TargetG2` (3 definitions; e.g. `slY3TargetG0`: definition)

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
namespace Internal

def slS0Constant (d c σ w O j : ℂ) : ℂ :=
  slS d c 0 σ w O j 0

def slS0Linear (d c σ w O j : ℂ) : ℂ :=
  slS d c 1 σ w O j 0 - slS0Constant d c σ w O j

def slS4Constant (d c σ w O j : ℂ) : ℂ :=
  slS d c 0 σ w O j 4

def slS4Linear (d c σ w O j : ℂ) : ℂ :=
  slS d c 1 σ w O j 4 - slS4Constant d c σ w O j

@[powerlib_foundation] theorem slS_zero_affine (d c g σ w O j : ℂ) :
    slS d c g σ w O j 0 = slS0Constant d c σ w O j + g * slS0Linear d c σ w O j := by
  simp only [slS0Constant, slS0Linear, slS, Fin.isValue, Matrix.cons_val_zero]
  poly_rfl

@[powerlib_foundation] theorem slS_four_affine (d c g σ w O j : ℂ) :
    slS d c g σ w O j 4 = slS4Constant d c σ w O j + g * slS4Linear d c σ w O j := by
  simp only [slS4Constant, slS4Linear, slS, Fin.isValue, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  poly_rfl

def slY3RelationH1 (d c σ w O : ℂ) : ℂ :=
  c * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) -
    O ^ 2 * (σ ^ 2 + w ^ 2 - O ^ 2 + 2 * σ * d)

def slY3RelationH2Constant (d c σ w O : ℂ) : ℂ :=
  -(O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2)))

def slY3RelationH2Linear (c w : ℂ) : ℂ :=
  c * w

def slY3RelationHJ (j : ℂ) : ℂ :=
  j ^ 2 + 1

def slY3K1 (d c σ w O j : ℂ) : ℂ :=
  slY3CoeffH1 d c 0 σ w O j

def slY3K20 (d c σ w O j : ℂ) : ℂ :=
  slY3CoeffH2 d c 0 σ w O j

def slY3K21 (d c σ w O j : ℂ) : ℂ :=
  slY3CoeffH2 d c 1 σ w O j - slY3K20 d c σ w O j

def slY3KJ2 (d c σ w O _j : ℂ) : ℂ :=
  -2 * c * O ^ 2 * w ^ 2 *
    (-O ^ 2 * d - 2 * O ^ 2 * σ + d * σ ^ 2 + d * w ^ 2) ^ 2 *
    (-10 * c * σ ^ 4 * w - 6 * c * σ ^ 2 * w ^ 3 - 3 * O ^ 4 * c * w +
      3 * O ^ 2 * c * w ^ 3 + 27 * O ^ 2 * c * σ ^ 2 * w)

def slY3KJ1 (d c σ w O j : ℂ) : ℂ :=
  slY3CoeffHJ d c 1 σ w O j - slY3KJ2 d c σ w O j

@[powerlib_foundation] theorem slY3K1_constant (d c g σ w O j : ℂ) :
    slY3CoeffH1 d c g σ w O j = slY3K1 d c σ w O j := by
  rfl

@[powerlib_foundation] theorem slY3K2_affine (d c g σ w O j : ℂ) :
    slY3CoeffH2 d c g σ w O j =
      slY3K20 d c σ w O j + g * slY3K21 d c σ w O j := by
  simp only [slY3K20, slY3K21, slY3CoeffH2]
  poly_rfl

@[powerlib_foundation] theorem slY3KJ_quadratic (d c g σ w O j : ℂ) :
    slY3CoeffHJ d c g σ w O j =
      g * slY3KJ1 d c σ w O j + g ^ 2 * slY3KJ2 d c σ w O j := by
  simp only [slY3KJ1, slY3KJ2, slY3CoeffHJ]
  poly_rfl

def slY3TargetG0 (d c σ w O j : ℂ) : ℂ :=
  let q := sliceVecQ d σ w (-O) j
  let p := sliceVecP d c σ w (-O) j
  w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) ^ 2 *
      (-(p 3 * q 0 * slS0Constant d c σ w O j)) - slY3r d σ w O - slY3i d σ w O * j

def slY3TargetG1 (d c σ w O j : ℂ) : ℂ :=
  let q := sliceVecQ d σ w (-O) j
  let p := sliceVecP d c σ w (-O) j
  w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) ^ 2 *
    (p 2 * c * (q 0 * slS4Constant d c σ w O j + q 4 * slS0Constant d c σ w O j) -
      p 3 * q 0 * slS0Linear d c σ w O j)

def slY3TargetG2 (d c σ w O j : ℂ) : ℂ :=
  let q := sliceVecQ d σ w (-O) j
  let p := sliceVecP d c σ w (-O) j
  w * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) ^ 2 *
    (p 2 * c * (q 0 * slS4Linear d c σ w O j + q 4 * slS0Linear d c σ w O j))

end Internal
end VSMLPF
end powerlib.GFM.Line
