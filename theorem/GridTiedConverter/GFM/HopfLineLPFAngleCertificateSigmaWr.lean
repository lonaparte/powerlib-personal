import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaUi

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateSigmaWr`

Part `CertificateSigmaWr` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agWr_sigma` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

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
