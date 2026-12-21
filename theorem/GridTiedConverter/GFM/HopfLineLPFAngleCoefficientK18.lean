import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK17

/-! # The Bautin form of the VSM with a power filter at every angle, part `CoefficientK18`

Part `CoefficientK18` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `ag_K2s18` — identity `agUrS12 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s18 (c d N w O : ℝ) :
    agUrS12 c d N w O * agWrS6 c d w O + agUrS13 c d N w O * agWrS5 c d w O + agUiS12 c d N w
      O * agWiS6 c d w O + agUiS13 c d N w O * agWiS5 c d w O =
      agKS18 c d N w O := by
  simp only [agKS18, agUiS12, agUiS13, agUrS12, agUrS13, agWiS5, agWiS6, agWrS5, agWrS6]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
