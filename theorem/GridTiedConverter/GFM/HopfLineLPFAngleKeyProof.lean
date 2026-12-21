import theorem.GridTiedConverter.GFM.HopfLineLPFAngleCoefficientK14To19

/-! # The Bautin form of the VSM with a power filter at every angle, part `KeyProof`

Part `KeyProof` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `AngleKey.key` — **The key identity**: `Re(Û conj W) = 6 σ O 𝔅` (split along the powers of `σ`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex
open Internal

/-- **The key identity**: `Re(Û conj W) = 6 σ O 𝔅` (split along the powers of `σ`). -/
@[tmio M, powerlib_domain] theorem AngleKey.key (c d N σ w O : ℝ) :
    AngleKey.numRe c d N σ w O * AngleKey.denRe c d σ w O + AngleKey.numIm c d N σ w O
        * AngleKey.denIm c d σ w O =
      6 * σ * O * angleBautin c d N σ w O := by
  rw [agUr_sigma, agUi_sigma, agWr_sigma, agWi_sigma, agK_sigma]
  linear_combination σ * ag_K2s1 c d N w O + σ ^ 2 * ag_K2s2 c d N w O + σ ^ 3 * ag_K2s3 c d N w O +
    σ ^ 4 * ag_K2s4 c d N w O + σ ^ 5 * ag_K2s5 c d N w O + σ ^ 6 * ag_K2s6 c d N w O +
    σ ^ 7 * ag_K2s7 c d N w O + σ ^ 8 * ag_K2s8 c d N w O + σ ^ 9 * ag_K2s9 c d N w O +
    σ ^ 10 * ag_K2s10 c d N w O + σ ^ 11 * ag_K2s11 c d N w O + σ ^ 12 * ag_K2s12 c d N w O +
    σ ^ 13 * ag_K2s13 c d N w O + σ ^ 14 * ag_K2s14 c d N w O + σ ^ 15 * ag_K2s15 c d N w O +
    σ ^ 16 * ag_K2s16 c d N w O + σ ^ 17 * ag_K2s17 c d N w O + σ ^ 18 * ag_K2s18 c d N w O +
    σ ^ 19 * ag_K2s19 c d N w O

end VSMLPF
end powerlib.GFM.Line
