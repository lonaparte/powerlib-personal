import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK16

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s17 (c d N w O : ℝ) :
    agUrS11 c d N w O * agWrS6 c d w O + agUrS12 c d N w O * agWrS5 c d w O + agUrS13 c d N w
      O * agWrS4 c d w O + agUiS11 c d N w O * agWiS6 c d w O + agUiS12 c d N w O * agWiS5 c d w O +
      agUiS13 c d N w O * agWiS4 c d w O =
      agKS17 c d N w O := by
  simp only [agKS17, agUiS11, agUiS12, agUiS13, agUrS11, agUrS12, agUrS13, agWiS4, agWiS5, agWiS6,
      agWrS4, agWrS5, agWrS6]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
