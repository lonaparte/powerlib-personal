import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK2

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
