import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDelta10Chunk3

/-! # The boundary layer decided symbolically: the witness family, part `Delta10`

Part `Delta10` of the proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blFamily_fastDelta4` — `Δ₁₀` of the witness family.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open powerlib.SingularPerturbation (realify)

/-- `Δ₁₀` of the witness family. -/
@[tmio M, powerlib_domain] theorem blFamily_fastDelta4 {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastDelta 4 = 128 * t ^ 5 * blThresholdPoly t / 31640625 := by
  let c := blDelta10Coeffs t
  let q0 := Criteria.BilharzPoly.quintic10_0 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q1 := Criteria.BilharzPoly.quintic10_1 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q2 := Criteria.BilharzPoly.quintic10_2 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q3 := Criteria.BilharzPoly.quintic10_3 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q4 := Criteria.BilharzPoly.quintic10_4 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q5 := Criteria.BilharzPoly.quintic10_5 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q6 := Criteria.BilharzPoly.quintic10_6 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q7 := Criteria.BilharzPoly.quintic10_7 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q8 := Criteria.BilharzPoly.quintic10_8 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q9 := Criteria.BilharzPoly.quintic10_9 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q10 := Criteria.BilharzPoly.quintic10_10 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q11 := Criteria.BilharzPoly.quintic10_11 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q12 := Criteria.BilharzPoly.quintic10_12 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  let q13 := Criteria.BilharzPoly.quintic10_13 (c 4).re (c 4).im (c 3).re (c 3).im
    (c 2).re (c 2).im (c 1).re (c 1).im (c 0).re (c 0).im
  have h0 : q0 + q1 + q2 + q3 = blDelta10Chunk0 t := by
    simpa [q0, q1, q2, q3, c] using blDelta10Chunk0_eq t
  have h1 : q4 + q5 + q6 = blDelta10Chunk1 t := by
    simpa [q4, q5, q6, c] using blDelta10Chunk1_eq t
  have h2 : q7 + q8 + q9 = blDelta10Chunk2 t := by
    simpa [q7, q8, q9, c] using blDelta10Chunk2_eq t
  have h3 : q10 + q11 + q12 + q13 = blDelta10Chunk3 t := by
    simpa [q10, q11, q12, q13, c] using blDelta10Chunk3_eq t
  rw [Params.fastDelta, blFamily_fastCoeff ht]
  change Criteria.quinticBilharz10 (c 4) (c 3) (c 2) (c 1) (c 0) = _
  rw [Criteria.quinticBilharz10, Criteria.BilharzPoly.quintic10]
  change q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 + q12 + q13 = _
  calc
    _ = (q0 + q1 + q2 + q3) + (q4 + q5 + q6) + (q7 + q8 + q9) + (q10 + q11 + q12 + q13) := by
      ring
    _ = blDelta10Chunk0 t + blDelta10Chunk1 t + blDelta10Chunk2 t + blDelta10Chunk3 t := by
      rw [h0, h1, h2, h3]
    _ = 128 * t ^ 5 * blThresholdPoly t / 31640625 := by
      unfold blDelta10Chunk0 blDelta10Chunk1 blDelta10Chunk2 blDelta10Chunk3 blThresholdPoly
      ring

end powerlib.GFM.FullModel
