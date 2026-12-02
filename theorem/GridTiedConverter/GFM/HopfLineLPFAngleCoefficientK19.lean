import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK18

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s19 (c d N w O : ℝ) :
    agUrS13 c d N w O * agWrS6 c d w O + agUiS13 c d N w O * agWiS6 c d w O =
      agKS19 c d N w O := by
  simp only [agKS19, agUiS13, agUrS13, agWiS6, agWrS6]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
