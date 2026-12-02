import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaUi

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agWr_sigma (c d σ w O : ℝ) :
    AngleKey.denRe c d σ w O =
      σ * agWrS1 c d w O + σ ^ 2 * agWrS2 c d w O + σ ^ 3 * agWrS3 c d w O + σ ^ 4 * agWrS4 c d w O
        + σ ^ 5 * agWrS5 c d w O + σ ^ 6 * agWrS6 c d w O := by
  simp only [AngleKey.denRe, AngleKey.cubRe, AngleKey.cubIm, AngleKey.cub2Re, AngleKey.cub2Im,
      agWrS1, agWrS2, agWrS3, agWrS4, agWrS5, agWrS6]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
