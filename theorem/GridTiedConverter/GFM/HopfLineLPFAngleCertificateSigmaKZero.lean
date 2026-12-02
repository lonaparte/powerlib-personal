import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKInterpolation

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agK_sigma_zero (c d σ w O : ℝ) :
    6 * σ * O * angleBautin c d 0 σ w O = agKPolynomial c d 0 σ w O := by
  simp only [angleBautin, angleBautin0, angleBautinF, angleBautin0Coeff, agKPolynomial,
      agKS1, agKS2, agKS3, agKS4, agKS5, agKS6, agKS7, agKS8, agKS9, agKS10, agKS11, agKS12, agKS13, agKS14, agKS15, agKS16, agKS17, agKS18, agKS19]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
