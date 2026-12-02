import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigma

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem ag_K2s1 (c d N w O : ℝ) :
    agUrS0 c d N w O * agWrS1 c d w O + agUiS1 c d N w O * agWiS0 c d w O =
      agKS1 c d N w O := by
  simp only [agKS1, agUiS1, agUrS0, agWiS0, agWrS1]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
