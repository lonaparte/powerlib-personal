import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKInterpolation1To8

/-! # Proof part `HopfLineLPFAngleCertificateSigmaKInterpolation9To19`

Part `CertificateSigmaKInterpolation9To19` of the proof split of
`theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agKS9_interpolation` — identity `agKS9 … = …`
* `agKS10_interpolation` — identity `agKS10 … = …`
* `agKS11_interpolation` — identity `agKS11 … = …`
* `agKS12_interpolation` — identity `agKS12 … = …`
* `agKS13_interpolation` — identity `agKS13 … = …`
* `agKS14_interpolation` — identity `agKS14 … = …`
* `agKS15_interpolation` — identity `agKS15 … = …`
* `agKS16_interpolation` — identity `agKS16 … = …`
* `agKS17_interpolation` — identity `agKS17 … = …`
* `agKS18_interpolation` — identity `agKS18 … = …`
* `agKS19_interpolation` — identity `agKS19 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_foundation] theorem agKS9_interpolation (c d N w O : ℝ) :
    agKS9 c d N w O =
      (N * (N + 1) * agKS9 c d 1 w O + N * (N - 1) * agKS9 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS9 c d 0 w O) / 2 := by
  simp only [agKS9]
  ring

@[tmio M, powerlib_foundation] theorem agKS10_interpolation (c d N w O : ℝ) :
    agKS10 c d N w O =
      (N * (N + 1) * agKS10 c d 1 w O + N * (N - 1) * agKS10 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS10 c d 0 w O) / 2 := by
  simp only [agKS10]
  ring

@[tmio M, powerlib_foundation] theorem agKS11_interpolation (c d N w O : ℝ) :
    agKS11 c d N w O =
      (N * (N + 1) * agKS11 c d 1 w O + N * (N - 1) * agKS11 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS11 c d 0 w O) / 2 := by
  simp only [agKS11]
  ring

@[tmio M, powerlib_foundation] theorem agKS12_interpolation (c d N w O : ℝ) :
    agKS12 c d N w O =
      (N * (N + 1) * agKS12 c d 1 w O + N * (N - 1) * agKS12 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS12 c d 0 w O) / 2 := by
  simp only [agKS12]
  ring

@[tmio M, powerlib_foundation] theorem agKS13_interpolation (c d N w O : ℝ) :
    agKS13 c d N w O =
      (N * (N + 1) * agKS13 c d 1 w O + N * (N - 1) * agKS13 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS13 c d 0 w O) / 2 := by
  simp only [agKS13]
  ring

@[tmio M, powerlib_foundation] theorem agKS14_interpolation (c d N w O : ℝ) :
    agKS14 c d N w O =
      (N * (N + 1) * agKS14 c d 1 w O + N * (N - 1) * agKS14 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS14 c d 0 w O) / 2 := by
  simp only [agKS14]
  ring

@[tmio M, powerlib_foundation] theorem agKS15_interpolation (c d N w O : ℝ) :
    agKS15 c d N w O =
      (N * (N + 1) * agKS15 c d 1 w O + N * (N - 1) * agKS15 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS15 c d 0 w O) / 2 := by
  simp only [agKS15]
  ring

@[tmio M, powerlib_foundation] theorem agKS16_interpolation (c d N w O : ℝ) :
    agKS16 c d N w O =
      (N * (N + 1) * agKS16 c d 1 w O + N * (N - 1) * agKS16 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS16 c d 0 w O) / 2 := by
  simp only [agKS16]
  ring

@[tmio M, powerlib_foundation] theorem agKS17_interpolation (c d N w O : ℝ) :
    agKS17 c d N w O =
      (N * (N + 1) * agKS17 c d 1 w O + N * (N - 1) * agKS17 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS17 c d 0 w O) / 2 := by
  simp only [agKS17]
  ring

@[tmio M, powerlib_foundation] theorem agKS18_interpolation (c d N w O : ℝ) :
    agKS18 c d N w O =
      (N * (N + 1) * agKS18 c d 1 w O + N * (N - 1) * agKS18 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS18 c d 0 w O) / 2 := by
  simp only [agKS18]
  ring

@[tmio M, powerlib_foundation] theorem agKS19_interpolation (c d N w O : ℝ) :
    agKS19 c d N w O =
      (N * (N + 1) * agKS19 c d 1 w O + N * (N - 1) * agKS19 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS19 c d 0 w O) / 2 := by
  simp only [agKS19]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
