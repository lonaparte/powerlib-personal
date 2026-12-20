import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateK9To19

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateSigmaUr`

Part `CertificateSigmaUr` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agUr_sigma` — identity `AngleKey.numRe … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agUr_sigma (c d N σ w O : ℝ) :
    AngleKey.numRe c d N σ w O =
      agUrS0 c d N w O + σ * agUrS1 c d N w O + σ ^ 2 * agUrS2 c d N w O + σ ^ 3 * agUrS3 c d N w O
        + σ ^ 4 * agUrS4 c d N w O + σ ^ 5 * agUrS5 c d N w O + σ ^ 6 * agUrS6 c d N w O +
        σ ^ 7 * agUrS7 c d N w O + σ ^ 8 * agUrS8 c d N w O + σ ^ 9 * agUrS9 c d N w O +
        σ ^ 10 * agUrS10 c d N w O + σ ^ 11 * agUrS11 c d N w O + σ ^ 12 * agUrS12 c d N w O +
        σ ^ 13 * agUrS13 c d N w O := by
  simp only [AngleKey.numRe, agUrS0, agUrS1, agUrS2, agUrS3, agUrS4, agUrS5, agUrS6, agUrS7,
      agUrS8, agUrS9, agUrS10, agUrS11, agUrS12, agUrS13]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
