import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaUr

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateSigmaUi`

Part `CertificateSigmaUi` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agUi_sigma` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agUi_sigma (c d N σ w O : ℝ) :
    AngleKey.numIm c d N σ w O =
      σ * agUiS1 c d N w O + σ ^ 2 * agUiS2 c d N w O + σ ^ 3 * agUiS3 c d N w O + σ ^ 4 * agUiS4 c
        d N w O + σ ^ 5 * agUiS5 c d N w O + σ ^ 6 * agUiS6 c d N w O + σ ^ 7 * agUiS7 c d N w O +
        σ ^ 8 * agUiS8 c d N w O + σ ^ 9 * agUiS9 c d N w O + σ ^ 10 * agUiS10 c d N w O +
        σ ^ 11 * agUiS11 c d N w O + σ ^ 12 * agUiS12 c d N w O + σ ^ 13 * agUiS13 c d N w O := by
  simp only [AngleKey.numIm, agUiS1, agUiS2, agUiS3, agUiS4, agUiS5, agUiS6, agUiS7, agUiS8,
      agUiS9, agUiS10, agUiS11, agUiS12, agUiS13]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
