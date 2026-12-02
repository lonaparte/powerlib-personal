import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaWi

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

def agKPolynomial (c d N σ w O : ℝ) : ℝ :=
  σ * agKS1 c d N w O + σ ^ 2 * agKS2 c d N w O + σ ^ 3 * agKS3 c d N w O + σ ^ 4 * agKS4 c d N w O + σ ^ 5 * agKS5 c d N w O + σ ^ 6 * agKS6 c d N w O + σ ^ 7 * agKS7 c d N w O + σ ^ 8 * agKS8 c d N w O + σ ^ 9 * agKS9 c d N w O + σ ^ 10 * agKS10 c d N w O + σ ^ 11 * agKS11 c d N w O + σ ^ 12 * agKS12 c d N w O + σ ^ 13 * agKS13 c d N w O + σ ^ 14 * agKS14 c d N w O + σ ^ 15 * agKS15 c d N w O + σ ^ 16 * agKS16 c d N w O + σ ^ 17 * agKS17 c d N w O + σ ^ 18 * agKS18 c d N w O + σ ^ 19 * agKS19 c d N w O

end Internal

end VSMLPF
end powerlib.GFM.Line
