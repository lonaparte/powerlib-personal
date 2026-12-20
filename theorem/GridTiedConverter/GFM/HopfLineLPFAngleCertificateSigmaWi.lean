import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaWr

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateSigmaWi`

Part `CertificateSigmaWi` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agWi_sigma` — identity `AngleKey.denIm … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agWi_sigma (c d σ w O : ℝ) :
    AngleKey.denIm c d σ w O =
      agWiS0 c d w O + σ * agWiS1 c d w O + σ ^ 2 * agWiS2 c d w O + σ ^ 3 * agWiS3 c d w O +
        σ ^ 4 * agWiS4 c d w O + σ ^ 5 * agWiS5 c d w O + σ ^ 6 * agWiS6 c d w O := by
  simp only [AngleKey.denIm, AngleKey.cubRe, AngleKey.cubIm, AngleKey.cub2Re, AngleKey.cub2Im,
      agWiS0, agWiS1, agWiS2, agWiS3, agWiS4, agWiS5, agWiS6]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
