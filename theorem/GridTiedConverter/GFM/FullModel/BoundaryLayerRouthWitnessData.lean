import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore

/-! # The boundary layer decided symbolically: the witness family, part `Data`

Part `Data` of the proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blWitness_fastDelta` — **The decision at the witness**: `Δ₂ = 21/10 > 0` and
  `Δ₄ = −2257/1000 < 0`, so the boundary layer of `blWitness` is not spectrally stable — in
  agreement with its eigenvalue `1 + 3j` (`blWitness_not_spectrallyStable`).
* `blThresholdPoly` — The polynomial `R(t)` of the threshold of the witness family
  `blWitness.currentScaled (1/t)`: its last Bilharz determinant is `128/31640625 · t⁵ R(t)`
  (`blFamily_fastDelta4`).
* `blR4` — The factor of `Δ₄` of the witness family (`blFamily_fastDelta1`).
* `blR6` — The factor of `Δ₆` of the witness family (`blFamily_fastDelta2`).
* `blR8` — The factor of `Δ₈` of the witness family (`blFamily_fastDelta3`).
* `blFamily_fastCoeff` — The coefficients of the witness family `blWitness.currentScaled t⁻¹`
  (`t > 0`): `k_p = t`, `k_i = 2t²`, `ρ = t/10`, `r = w = 1`, `c = 10`, `P = 28/15`, `q = 24`, the
  ideal design.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open powerlib.SingularPerturbation (realify)

/-! ### Checks at the witness and at the faster current loop -/

/-- **The decision at the witness**: `Δ₂ = 21/10 > 0` and `Δ₄ = −2257/1000 < 0`, so the
boundary layer of `blWitness` is not spectrally stable — in agreement with its eigenvalue
`1 + 3j` (`blWitness_not_spectrallyStable`). -/
@[tmio M, powerlib_domain] theorem blWitness_fastDelta :
    blWitness.fastDelta 0 = 21 / 10 ∧ blWitness.fastDelta 1 = -2257 / 1000 := by
  have hLf : blWitness.Lf ≠ 0 := by norm_num [blWitness]
  have hCf : blWitness.Cf ≠ 0 := by norm_num [blWitness]
  have hLg : blWitness.Lg ≠ 0 := by norm_num [blWitness]
  rw [blWitness.fastDelta_zero hLf hCf hLg, blWitness.fastDelta_one hLf hCf hLg]
  norm_num [blWitness, FastLevel.delta4, Params.Zv]

/-! ### The exact threshold of the witness family -/

/-- The polynomial `R(t)` of the threshold of the witness family `blWitness.currentScaled (1/t)`:
its last Bilharz determinant is `128/31640625 · t⁵ R(t)` (`blFamily_fastDelta4`). -/
def blThresholdPoly (t : ℝ) : ℝ :=
  2190049276800 * t ^ 11 - 2843296542240 * t ^ 10 - 63737204464872 * t ^ 9
  - 147772050603518 * t ^ 8 + 681787966982599 * t ^ 7 + 2410869564820880 * t ^ 6
  + 679706604013275 * t ^ 5 - 8234805387546750 * t ^ 4 - 176272201942500 * t ^ 3
  + 3593275195500000 * t ^ 2 + 456167497500000 * t - 209952000000000

/-- The factor of `Δ₄` of the witness family (`blFamily_fastDelta1`). -/
def blR4 (t : ℝ) : ℝ :=
  2420 * t ^ 4 + 1683 * t ^ 3 - 14560 * t ^ 2 - 1800 * t + 10000

/-- The factor of `Δ₆` of the witness family (`blFamily_fastDelta2`). -/
def blR6 (t : ℝ) : ℝ :=
  12487200 * t ^ 7 - 8791200 * t ^ 6 - 245181462 * t ^ 5 - 208970839 * t ^ 4 + 1164646990 * t ^ 3
  + 324891300 * t ^ 2 - 3994140000 * t + 768900000

/-- The factor of `Δ₈` of the witness family (`blFamily_fastDelta3`). -/
def blR8 (t : ℝ) : ℝ :=
  71367542400 * t ^ 10 - 81811324320 * t ^ 9 - 2008407531096 * t ^ 8 - 4011256434014 * t ^ 7
  + 18857285841937 * t ^ 6 + 59053299404225 * t ^ 5 - 3212809286850 * t ^ 4
  - 166382747026500 * t ^ 3 + 14179579800000 * t ^ 2 + 27026365500000 * t - 4665600000000

/-- The coefficients of the witness family `blWitness.currentScaled t⁻¹` (`t > 0`): `k_p = t`,
`k_i = 2t²`, `ρ = t/10`, `r = w = 1`, `c = 10`, `P = 28/15`, `q = 24`, the ideal design. -/
@[tmio M, powerlib_domain] theorem blFamily_fastCoeff {t : ℝ} (ht : 0 < t) :
    (blWitness.currentScaled t⁻¹).fastCoeff =
      FastLevel.coeffs t (2 * t ^ 2) (t / 10) 1 1 10 (28 / 15) 0 24 0 0 0 := by
  have hLf : (blWitness.currentScaled t⁻¹).Lf ≠ 0 := by
    simp [Params.currentScaled, blWitness, ht.ne']
  have hCf : (blWitness.currentScaled t⁻¹).Cf ≠ 0 := by norm_num [Params.currentScaled, blWitness]
  have hLg : (blWitness.currentScaled t⁻¹).Lg ≠ 0 := by norm_num [Params.currentScaled, blWitness]
  rw [(blWitness.currentScaled t⁻¹).fastCoeff_eq hLf hCf hLg]
  have ht' : t ≠ 0 := ht.ne'
  congr 1 <;> simp [Params.currentScaled, blWitness] <;> field_simp


end powerlib.GFM.FullModel
