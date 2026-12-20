import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK2

/-! # The Bautin form of the VSM with a power filter at every angle, part `CoefficientK3`

Part `CoefficientK3` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `ag_K2s3` — identity `agUrS0 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s3 (c d N w O : ℝ) :
    agUrS0 c d N w O * agWrS3 c d w O + agUrS1 c d N w O * agWrS2 c d w O + agUrS2 c d N w
      O * agWrS1 c d w O + agUiS1 c d N w O * agWiS2 c d w O + agUiS2 c d N w O * agWiS1 c d w O +
      agUiS3 c d N w O * agWiS0 c d w O =
      agKS3 c d N w O := by
  simp only [agKS3, agUiS1, agUiS2, agUiS3, agUrS0, agUrS1, agUrS2, agWiS0, agWiS1, agWiS2, agWrS1,
      agWrS2, agWrS3]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
