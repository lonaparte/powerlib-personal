import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK1To8

/-! # The Bautin form of the VSM with a power filter at every angle, part `CoefficientK9`

Part `CoefficientK9` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `ag_K2s9` — identity `agUrS3 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s9 (c d N w O : ℝ) :
    agUrS3 c d N w O * agWrS6 c d w O + agUrS4 c d N w O * agWrS5 c d w O + agUrS5 c d N w
      O * agWrS4 c d w O + agUrS6 c d N w O * agWrS3 c d w O + agUrS7 c d N w O * agWrS2 c d w O +
      agUrS8 c d N w O * agWrS1 c d w O + agUiS3 c d N w O * agWiS6 c d w O + agUiS4 c d N w
      O * agWiS5 c d w O + agUiS5 c d N w O * agWiS4 c d w O + agUiS6 c d N w O * agWiS3 c d w O +
      agUiS7 c d N w O * agWiS2 c d w O + agUiS8 c d N w O * agWiS1 c d w O + agUiS9 c d N w
      O * agWiS0 c d w O =
      agKS9 c d N w O := by
  simp only [agKS9, agUiS3, agUiS4, agUiS5, agUiS6, agUiS7, agUiS8, agUiS9, agUrS3, agUrS4, agUrS5,
      agUrS6, agUrS7, agUrS8, agWiS0, agWiS1, agWiS2, agWiS3, agWiS4, agWiS5, agWiS6, agWrS1,
          agWrS2, agWrS3, agWrS4, agWrS5, agWrS6]
  poly_rfl

end Internal

end VSMLPF
end powerlib.GFM.Line
