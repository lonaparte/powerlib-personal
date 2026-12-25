import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKOne

/-! # Proof part `HopfLineLPFAngleCertificateSigmaKDeltaNegOne`

Part `CertificateSigmaKDeltaNegOne` of the proof split of
`theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `agK_sigma_delta_neg_one` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_domain] theorem agK_sigma_delta_neg_one (c d σ w O : ℝ) :
    24 * σ ^ 3 * O * w * c * angleBautinF c d σ w O *
        (w * c + (σ ^ 2 + w ^ 2 + O ^ 2) * (c * d - O ^ 2)) =
      agKPolynomial c d (-1) σ w O - agKPolynomial c d 0 σ w O := by
  simp only [angleBautinF, agKPolynomial, agKS1, agKS2, agKS3, agKS4, agKS5, agKS6,
    agKS7, agKS8, agKS9, agKS10, agKS11, agKS12, agKS13, agKS14, agKS15, agKS16,
    agKS17, agKS18, agKS19]
  poly_rfl

end Internal

end VSMLPF
end powerlib.GFM.Line
