import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK14

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s15 (c d N w O : ℝ) :
    agUrS9 c d N w O * agWrS6 c d w O + agUrS10 c d N w O * agWrS5 c d w O + agUrS11 c d N w
      O * agWrS4 c d w O + agUrS12 c d N w O * agWrS3 c d w O + agUrS13 c d N w O * agWrS2 c d w O +
      agUiS9 c d N w O * agWiS6 c d w O + agUiS10 c d N w O * agWiS5 c d w O + agUiS11 c d N w
      O * agWiS4 c d w O + agUiS12 c d N w O * agWiS3 c d w O + agUiS13 c d N w O * agWiS2 c d w O =
      agKS15 c d N w O := by
  simp only [agKS15, agUiS10, agUiS11, agUiS12, agUiS13, agUiS9, agUrS10, agUrS11, agUrS12,
      agUrS13, agUrS9, agWiS2, agWiS3, agWiS4, agWiS5, agWiS6, agWrS2, agWrS3, agWrS4, agWrS5,
          agWrS6]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
