import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3CoeffH2

/-! # The VSM with a power filter on the zero-current slice, part `Y3CoeffHJ`

Part `Y3CoeffHJ` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `slY3CoeffHJ` — definition

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
namespace Internal

def slY3CoeffHJ (d c g σ w O j : ℂ) : ℂ :=
  -2 * c * g * (O) ^ (2:ℕ) * (w) ^ (2:ℕ) * ((-O ^ (2:ℕ)*d - 2*O ^ (2:ℕ)*σ + d*σ ^ (2:ℕ) + d*w ^ (2:ℕ))) ^ (2:ℕ) *
  (
    -11*O ^ (4:ℕ)*σ ^ (5:ℕ)
    - 3*O ^ (8:ℕ)*σ
    - 3*O ^ (2:ℕ)*σ ^ (7:ℕ)
    + 3*O ^ (8:ℕ)*c
    + 3*O ^ (8:ℕ)*d
    + 37*O ^ (6:ℕ)*σ ^ (3:ℕ)
    - 37*O ^ (4:ℕ)*c*σ ^ (4:ℕ)
    - 37*O ^ (4:ℕ)*d*σ ^ (4:ℕ)
    - 34*O ^ (5:ℕ)*j*σ ^ (4:ℕ)
    - 19*O ^ (2:ℕ)*σ ^ (3:ℕ)*w ^ (4:ℕ)
    - 14*O ^ (2:ℕ)*σ ^ (5:ℕ)*w ^ (2:ℕ)
    - 8*O ^ (2:ℕ)*σ*w ^ (6:ℕ)
    - 8*O ^ (6:ℕ)*σ*w ^ (2:ℕ)
    - 6*O ^ (6:ℕ)*c*w ^ (2:ℕ)
    - 6*O ^ (6:ℕ)*d*w ^ (2:ℕ)
    + 3*c*d*σ ^ (7:ℕ)
    + 3*O ^ (4:ℕ)*c*w ^ (4:ℕ)
    + 3*O ^ (4:ℕ)*d*w ^ (4:ℕ)
    + 5*O ^ (2:ℕ)*c*σ ^ (6:ℕ)
    + 5*O ^ (2:ℕ)*d*σ ^ (6:ℕ)
    + 6*O ^ (7:ℕ)*j*σ ^ (2:ℕ)
    + 8*O ^ (3:ℕ)*j*σ ^ (6:ℕ)
    + 9*O ^ (6:ℕ)*c*σ ^ (2:ℕ)
    + 9*O ^ (6:ℕ)*d*σ ^ (2:ℕ)
    + 19*O ^ (4:ℕ)*σ*w ^ (4:ℕ)
    + 52*O ^ (4:ℕ)*σ ^ (3:ℕ)*w ^ (2:ℕ)
    - 37*O ^ (4:ℕ)*c*d*σ ^ (3:ℕ)
    - 34*O ^ (5:ℕ)*c*j*σ ^ (3:ℕ)
    - 34*O ^ (5:ℕ)*d*j*σ ^ (3:ℕ)
    - 19*O ^ (2:ℕ)*c*σ ^ (2:ℕ)*w ^ (4:ℕ)
    - 19*O ^ (2:ℕ)*d*σ ^ (2:ℕ)*w ^ (4:ℕ)
    - 14*O ^ (2:ℕ)*c*σ ^ (4:ℕ)*w ^ (2:ℕ)
    - 14*O ^ (2:ℕ)*d*σ ^ (4:ℕ)*w ^ (2:ℕ)
    - 10*c*g*σ ^ (4:ℕ)*w
    - 6*c*g*σ ^ (2:ℕ)*w ^ (3:ℕ)
    - 6*O ^ (5:ℕ)*j*σ ^ (2:ℕ)*w ^ (2:ℕ)
    - 3*O ^ (4:ℕ)*c*g*w
    + 2*c*d*σ*w ^ (6:ℕ)
    + 3*O ^ (6:ℕ)*c*d*σ
    + 3*O ^ (2:ℕ)*c*g*w ^ (3:ℕ)
    + 6*O ^ (7:ℕ)*c*j*σ
    + 6*O ^ (7:ℕ)*d*j*σ
    + 7*c*d*σ ^ (3:ℕ)*w ^ (4:ℕ)
    + 8*c*d*σ ^ (5:ℕ)*w ^ (2:ℕ)
    + 8*O ^ (3:ℕ)*c*j*σ ^ (5:ℕ)
    + 8*O ^ (3:ℕ)*d*j*σ ^ (5:ℕ)
    + 8*O ^ (3:ℕ)*j*σ ^ (4:ℕ)*w ^ (2:ℕ)
    + 11*O ^ (2:ℕ)*c*d*σ ^ (5:ℕ)
    + 22*O ^ (4:ℕ)*c*σ ^ (2:ℕ)*w ^ (2:ℕ)
    + 22*O ^ (4:ℕ)*d*σ ^ (2:ℕ)*w ^ (2:ℕ)
    - 16*O ^ (2:ℕ)*c*d*σ ^ (3:ℕ)*w ^ (2:ℕ)
    - 8*O*c*d*j*σ ^ (6:ℕ)
    - 7*O ^ (2:ℕ)*c*d*σ*w ^ (4:ℕ)
    - 6*O ^ (5:ℕ)*c*d*j*σ ^ (2:ℕ)
    - 6*O ^ (5:ℕ)*c*j*σ*w ^ (2:ℕ)
    - 6*O ^ (5:ℕ)*d*j*σ*w ^ (2:ℕ)
    + 2*O ^ (4:ℕ)*c*d*σ*w ^ (2:ℕ)
    + 8*O ^ (3:ℕ)*c*j*σ ^ (3:ℕ)*w ^ (2:ℕ)
    + 8*O ^ (3:ℕ)*d*j*σ ^ (3:ℕ)*w ^ (2:ℕ)
    + 27*O ^ (2:ℕ)*c*g*σ ^ (2:ℕ)*w
    + 34*O ^ (3:ℕ)*c*d*j*σ ^ (4:ℕ)
    - 8*O*c*d*j*σ ^ (4:ℕ)*w ^ (2:ℕ)
    + 6*O ^ (3:ℕ)*c*d*j*σ ^ (2:ℕ)*w ^ (2:ℕ)
  )

end Internal
end VSMLPF
end powerlib.GFM.Line
