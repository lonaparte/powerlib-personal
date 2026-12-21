import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateUi

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateW`

Part `CertificateW` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agWrS1` — The coefficient of `σ^1` in `AngleKey.denRe`.
* `agWrS2` — The coefficient of `σ^2` in `AngleKey.denRe`.
* `agWrS3` — The coefficient of `σ^3` in `AngleKey.denRe`.
* `agWrS4` — The coefficient of `σ^4` in `AngleKey.denRe`.
* `agWrS5` — The coefficient of `σ^5` in `AngleKey.denRe`.
* `agWrS6` — The coefficient of `σ^6` in `AngleKey.denRe`.
* `agWiS0` — The coefficient of `σ^0` in `AngleKey.denIm`.
* `agWiS1` — The coefficient of `σ^1` in `AngleKey.denIm`.
* `agWiS2` — The coefficient of `σ^2` in `AngleKey.denIm`.
* `agWiS3` — The coefficient of `σ^3` in `AngleKey.denIm`.
* `agWiS4` — The coefficient of `σ^4` in `AngleKey.denIm`.
* `agWiS5` — The coefficient of `σ^5` in `AngleKey.denIm`.
* `agWiS6` — The coefficient of `σ^6` in `AngleKey.denIm`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

/-- The coefficient of `σ^1` in `AngleKey.denRe`. -/
def agWrS1 (c d w O : ℝ) : ℝ :=
  6 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (2:ℕ) * O + 6 * c * d * w ^ (4:ℕ) * O -
    6 * c ^ (2:ℕ) * d ^ (2:ℕ) * O ^ (3:ℕ) - 36 * c * d * w ^ (2:ℕ) * O ^ (3:ℕ) -
    6 * w ^ (4:ℕ) * O ^ (3:ℕ) + 30 * c * d * O ^ (5:ℕ) + 30 * w ^ (2:ℕ) * O ^ (5:ℕ) - 24 * O ^ (7:ℕ)

/-- The coefficient of `σ^2` in `AngleKey.denRe`. -/
def agWrS2 (c d w O : ℝ) : ℝ :=
  -12 * c * w ^ (4:ℕ) * O - 12 * d * w ^ (4:ℕ) * O + 12 * c ^ (2:ℕ) * d * O ^ (3:ℕ) +
    12 * c * d ^ (2:ℕ) * O ^ (3:ℕ) + 60 * c * w ^ (2:ℕ) * O ^ (3:ℕ) + 60 * d * w ^ (2:ℕ) * O ^ (3:ℕ)
    - 60 * c * O ^ (5:ℕ) - 60 * d * O ^ (5:ℕ)

/-- The coefficient of `σ^3` in `AngleKey.denRe`. -/
def agWrS3 (c d w O : ℝ) : ℝ :=
  -18 * c ^ (2:ℕ) * d ^ (2:ℕ) * O - 24 * c ^ (2:ℕ) * w ^ (2:ℕ) * O - 60 * c * d * w ^ (2:ℕ) * O -
    24 * d ^ (2:ℕ) * w ^ (2:ℕ) * O + 48 * c ^ (2:ℕ) * O ^ (3:ℕ) + 228 * c * d * O ^ (3:ℕ) +
    48 * d ^ (2:ℕ) * O ^ (3:ℕ) + 60 * w ^ (2:ℕ) * O ^ (3:ℕ) - 210 * O ^ (5:ℕ)

/-- The coefficient of `σ^4` in `AngleKey.denRe`. -/
def agWrS4 (c d w O : ℝ) : ℝ :=
  -48 * c ^ (2:ℕ) * d * O - 48 * c * d ^ (2:ℕ) * O - 24 * c * w ^ (2:ℕ) * O - 24 * d * w ^ (2:ℕ) * O
    + 204 * c * O ^ (3:ℕ) + 204 * d * O ^ (3:ℕ)

/-- The coefficient of `σ^5` in `AngleKey.denRe`. -/
def agWrS5 (c d _w O : ℝ) : ℝ :=
  -24 * c ^ (2:ℕ) * O - 66 * c * d * O - 24 * d ^ (2:ℕ) * O + 66 * O ^ (3:ℕ)

/-- The coefficient of `σ^6` in `AngleKey.denRe`. -/
def agWrS6 (c d _w O : ℝ) : ℝ :=
  -12 * c * O - 12 * d * O

/-- The coefficient of `σ^0` in `AngleKey.denIm`. -/
def agWiS0 (c d w O : ℝ) : ℝ :=
  c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (4:ℕ) - 2 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    2 * c * d * w ^ (4:ℕ) * O ^ (2:ℕ) + c ^ (2:ℕ) * d ^ (2:ℕ) * O ^ (4:ℕ) +
    4 * c * d * w ^ (2:ℕ) * O ^ (4:ℕ) + w ^ (4:ℕ) * O ^ (4:ℕ) - 2 * c * d * O ^ (6:ℕ) -
    2 * w ^ (2:ℕ) * O ^ (6:ℕ) + O ^ (8:ℕ)

/-- The coefficient of `σ^1` in `AngleKey.denIm`. -/
def agWiS1 (c d w O : ℝ) : ℝ :=
  -4 * c ^ (2:ℕ) * d * w ^ (4:ℕ) - 4 * c * d ^ (2:ℕ) * w ^ (4:ℕ) +
    14 * c ^ (2:ℕ) * d * w ^ (2:ℕ) * O ^ (2:ℕ) + 14 * c * d ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) +
    4 * c * w ^ (4:ℕ) * O ^ (2:ℕ) + 4 * d * w ^ (4:ℕ) * O ^ (2:ℕ) - 10 * c ^ (2:ℕ) * d * O ^ (4:ℕ) -
    10 * c * d ^ (2:ℕ) * O ^ (4:ℕ) - 14 * c * w ^ (2:ℕ) * O ^ (4:ℕ) - 14 * d * w ^ (2:ℕ) * O ^ (4:ℕ)
    + 10 * c * O ^ (6:ℕ) + 10 * d * O ^ (6:ℕ)

/-- The coefficient of `σ^2` in `AngleKey.denIm`. -/
def agWiS2 (c d w O : ℝ) : ℝ :=
  -6 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (2:ℕ) + 4 * c ^ (2:ℕ) * w ^ (4:ℕ) + 8 * c * d * w ^ (4:ℕ) +
    4 * d ^ (2:ℕ) * w ^ (4:ℕ) - 2 * c ^ (2:ℕ) * d ^ (2:ℕ) * O ^ (2:ℕ) -
    20 * c ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) - 24 * c * d * w ^ (2:ℕ) * O ^ (2:ℕ) -
    20 * d ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) - 8 * w ^ (4:ℕ) * O ^ (2:ℕ) + 16 * c ^ (2:ℕ) * O ^ (4:ℕ)
    + 56 * c * d * O ^ (4:ℕ) + 16 * d ^ (2:ℕ) * O ^ (4:ℕ) + 30 * w ^ (2:ℕ) * O ^ (4:ℕ) -
    54 * O ^ (6:ℕ)

/-- The coefficient of `σ^3` in `AngleKey.denIm`. -/
def agWiS3 (c d w O : ℝ) : ℝ :=
  8 * c ^ (2:ℕ) * d * w ^ (2:ℕ) + 8 * c * d ^ (2:ℕ) * w ^ (2:ℕ) - 58 * c ^ (2:ℕ) * d * O ^ (2:ℕ) -
    58 * c * d ^ (2:ℕ) * O ^ (2:ℕ) - 80 * c * w ^ (2:ℕ) * O ^ (2:ℕ) - 80 * d * w ^ (2:ℕ) * O ^ (2:ℕ)
    + 202 * c * O ^ (4:ℕ) + 202 * d * O ^ (4:ℕ)

/-- The coefficient of `σ^4` in `AngleKey.denIm`. -/
def agWiS4 (c d w O : ℝ) : ℝ :=
  9 * c ^ (2:ℕ) * d ^ (2:ℕ) + 8 * c ^ (2:ℕ) * w ^ (2:ℕ) + 16 * c * d * w ^ (2:ℕ) +
    8 * d ^ (2:ℕ) * w ^ (2:ℕ) - 52 * c ^ (2:ℕ) * O ^ (2:ℕ) - 198 * c * d * O ^ (2:ℕ) -
    52 * d ^ (2:ℕ) * O ^ (2:ℕ) - 16 * w ^ (2:ℕ) * O ^ (2:ℕ) + 189 * O ^ (4:ℕ)

/-- The coefficient of `σ^5` in `AngleKey.denIm`. -/
def agWiS5 (c d _w O : ℝ) : ℝ :=
  12 * c ^ (2:ℕ) * d + 12 * c * d ^ (2:ℕ) - 84 * c * O ^ (2:ℕ) - 84 * d * O ^ (2:ℕ)

/-- The coefficient of `σ^6` in `AngleKey.denIm`. -/
def agWiS6 (c d _w O : ℝ) : ℝ :=
  4 * c ^ (2:ℕ) + 8 * c * d + 4 * d ^ (2:ℕ) - 8 * O ^ (2:ℕ)

end Internal

end VSMLPF
end powerlib.GFM.Line
