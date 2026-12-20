import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKNegOne

/-! # The Bautin form of the VSM with a power filter at every angle, part `CertificateSigmaK`

Part `CertificateSigmaK` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agK_sigma` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agK_sigma (c d N σ w O : ℝ) :
    6 * σ * O * angleBautin c d N σ w O =
      σ * agKS1 c d N w O + σ ^ 2 * agKS2 c d N w O + σ ^ 3 * agKS3 c d N w O + σ ^ 4 * agKS4 c d N
        w O + σ ^ 5 * agKS5 c d N w O + σ ^ 6 * agKS6 c d N w O + σ ^ 7 * agKS7 c d N w O +
        σ ^ 8 * agKS8 c d N w O + σ ^ 9 * agKS9 c d N w O + σ ^ 10 * agKS10 c d N w O +
        σ ^ 11 * agKS11 c d N w O + σ ^ 12 * agKS12 c d N w O + σ ^ 13 * agKS13 c d N w O +
        σ ^ 14 * agKS14 c d N w O + σ ^ 15 * agKS15 c d N w O + σ ^ 16 * agKS16 c d N w O +
        σ ^ 17 * agKS17 c d N w O + σ ^ 18 * agKS18 c d N w O + σ ^ 19 * agKS19 c d N w O := by
  change 6 * σ * O * angleBautin c d N σ w O = agKPolynomial c d N σ w O
  rw [angleBautin_interpolation, agKPolynomial_interpolation]
  calc
    6 * σ * O *
          ((N * (N + 1) * angleBautin c d 1 σ w O +
              N * (N - 1) * angleBautin c d (-1) σ w O +
              2 * (1 - N ^ 2) * angleBautin c d 0 σ w O) / 2) =
        (N * (N + 1) * (6 * σ * O * angleBautin c d 1 σ w O) +
          N * (N - 1) * (6 * σ * O * angleBautin c d (-1) σ w O) +
          2 * (1 - N ^ 2) * (6 * σ * O * angleBautin c d 0 σ w O)) / 2 := by ring
    _ = (N * (N + 1) * agKPolynomial c d 1 σ w O +
          N * (N - 1) * agKPolynomial c d (-1) σ w O +
          2 * (1 - N ^ 2) * agKPolynomial c d 0 σ w O) / 2 := by
      rw [agK_sigma_one, agK_sigma_neg_one, agK_sigma_zero]

end Internal

end VSMLPF
end powerlib.GFM.Line
