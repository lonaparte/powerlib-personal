import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK17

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
