import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKData

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_foundation] theorem agKS1_interpolation (c d N w O : ℝ) :
    agKS1 c d N w O =
      (N * (N + 1) * agKS1 c d 1 w O + N * (N - 1) * agKS1 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS1 c d 0 w O) / 2 := by
  simp only [agKS1]
  ring

@[tmio M, powerlib_foundation] theorem agKS2_interpolation (c d N w O : ℝ) :
    agKS2 c d N w O =
      (N * (N + 1) * agKS2 c d 1 w O + N * (N - 1) * agKS2 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS2 c d 0 w O) / 2 := by
  simp only [agKS2]
  ring

@[tmio M, powerlib_foundation] theorem agKS3_interpolation (c d N w O : ℝ) :
    agKS3 c d N w O =
      (N * (N + 1) * agKS3 c d 1 w O + N * (N - 1) * agKS3 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS3 c d 0 w O) / 2 := by
  simp only [agKS3]
  ring

@[tmio M, powerlib_foundation] theorem agKS4_interpolation (c d N w O : ℝ) :
    agKS4 c d N w O =
      (N * (N + 1) * agKS4 c d 1 w O + N * (N - 1) * agKS4 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS4 c d 0 w O) / 2 := by
  simp only [agKS4]
  ring

@[tmio M, powerlib_foundation] theorem agKS5_interpolation (c d N w O : ℝ) :
    agKS5 c d N w O =
      (N * (N + 1) * agKS5 c d 1 w O + N * (N - 1) * agKS5 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS5 c d 0 w O) / 2 := by
  simp only [agKS5]
  ring

@[tmio M, powerlib_foundation] theorem agKS6_interpolation (c d N w O : ℝ) :
    agKS6 c d N w O =
      (N * (N + 1) * agKS6 c d 1 w O + N * (N - 1) * agKS6 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS6 c d 0 w O) / 2 := by
  simp only [agKS6]
  ring

@[tmio M, powerlib_foundation] theorem agKS7_interpolation (c d N w O : ℝ) :
    agKS7 c d N w O =
      (N * (N + 1) * agKS7 c d 1 w O + N * (N - 1) * agKS7 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS7 c d 0 w O) / 2 := by
  simp only [agKS7]
  ring

@[tmio M, powerlib_foundation] theorem agKS8_interpolation (c d N w O : ℝ) :
    agKS8 c d N w O =
      (N * (N + 1) * agKS8 c d 1 w O + N * (N - 1) * agKS8 c d (-1) w O +
        2 * (1 - N ^ 2) * agKS8 c d 0 w O) / 2 := by
  simp only [agKS8]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
