import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCertificateSigmaKInterpolation9To19

/-! # Proof part `HopfLineLPFAngleCertificateSigmaKInterpolation`

Part `CertificateSigmaKInterpolation` of the proof split of
`theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `angleBautin_interpolation` — identity `angleBautin … = …`
* `agKPolynomial_interpolation` — identity `agKPolynomial … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

namespace Internal

@[tmio M, powerlib_foundation] theorem angleBautin_interpolation
    (c d N σ w O : ℝ) :
    angleBautin c d N σ w O =
      (N * (N + 1) * angleBautin c d 1 σ w O +
        N * (N - 1) * angleBautin c d (-1) σ w O +
        2 * (1 - N ^ 2) * angleBautin c d 0 σ w O) / 2 := by
  simp only [angleBautin]
  ring

@[tmio M, powerlib_foundation] theorem agKPolynomial_interpolation
    (c d N σ w O : ℝ) :
    agKPolynomial c d N σ w O =
      (N * (N + 1) * agKPolynomial c d 1 σ w O +
        N * (N - 1) * agKPolynomial c d (-1) σ w O +
        2 * (1 - N ^ 2) * agKPolynomial c d 0 σ w O) / 2 := by
  simp only [agKPolynomial]
  rw [agKS1_interpolation (N := N),
      agKS2_interpolation (N := N),
      agKS3_interpolation (N := N),
      agKS4_interpolation (N := N),
      agKS5_interpolation (N := N),
      agKS6_interpolation (N := N),
      agKS7_interpolation (N := N),
      agKS8_interpolation (N := N),
      agKS9_interpolation (N := N),
      agKS10_interpolation (N := N),
      agKS11_interpolation (N := N),
      agKS12_interpolation (N := N),
      agKS13_interpolation (N := N),
      agKS14_interpolation (N := N),
      agKS15_interpolation (N := N),
      agKS16_interpolation (N := N),
      agKS17_interpolation (N := N),
      agKS18_interpolation (N := N),
      agKS19_interpolation (N := N)]
  ring

end Internal

end VSMLPF
end powerlib.GFM.Line
