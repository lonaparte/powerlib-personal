import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessMonotonicity

/-! # The 13-state grid-forming converter: the exact stability threshold of the witness family

The boundary layer of the witness family `blWitness.currentScaled μ` decided for every `μ > 0`, from
the five Bilharz determinants signed by exact certificates in the modules
`BoundaryLayerRouthWitness*`. This module is the public entry point of the symbolic decision of the
boundary layer and imports the complete proof chain.

Source: proof split of the symbolic decision of the boundary layer; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blWitness_currentScaled_threshold` — there is `μ_c` with `100/581 < μ_c < 5/29` and
  `blThresholdPoly (1/μ_c) = 0` (degree 11, `μ_c ≈ 0.172306`) such that for every `μ > 0` the
  boundary layer of `blWitness.currentScaled μ` is spectrally stable at every angle iff `μ < μ_c`.
* `blWitness_currentScaled_spectrallyStable` — its instance `μ = 1/10 < μ_c`, at every angle `δ`.

Scope.
* The ten-state fast block of the 13-state model at the witness parameters; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open powerlib.SingularPerturbation (realify)

/-- **The exact stability threshold of the witness family.** There is `μ_c` with
`100/581 < μ_c < 5/29` and `R(1/μ_c) = 0` (`blThresholdPoly`, degree 11; `μ_c ≈ 0.172306`) such
that for every `μ > 0` the boundary layer of `blWitness.currentScaled μ` is spectrally stable at
every angle iff `μ < μ_c`. With `t = 1/μ`: `Δ₈ < 0` on `(0, 1/5]`, `Δ₆ < 0` on `[1/5, 19/4]`,
`Δ₁₀ ≤ 0` on `[19/4, 1/μ_c]`, and all five determinants are positive for `t > 1/μ_c`. -/
@[tmio M, powerlib_domain] theorem blWitness_currentScaled_threshold :
    ∃ μc : ℝ, 100 / 581 < μc ∧ μc < 5 / 29 ∧ blThresholdPoly μc⁻¹ = 0 ∧
      ∀ μ, 0 < μ →
        ((∀ δ, Linear.SpectrallyStable ((blWitness.currentScaled μ).fastBlock δ)) ↔ μ < μc) := by
  have hcont : Continuous blThresholdPoly := by unfold blThresholdPoly; fun_prop
  obtain ⟨tc, ⟨htc1, htc2⟩, hroot⟩ : ∃ tc ∈ Set.Ioo (29 / 5 : ℝ) (581 / 100),
      blThresholdPoly tc = 0 :=
    intermediate_value_Ioo (by norm_num) hcont.continuousOn
      ⟨by norm_num [blThresholdPoly], by norm_num [blThresholdPoly]⟩
  have htc0 : 0 < tc := by linarith
  refine ⟨tc⁻¹, ?_, ?_, by rw [inv_inv]; exact hroot, fun μ hμ => ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) htc0]; norm_num; linarith
  · rw [inv_lt_comm₀ htc0 (by norm_num)]; norm_num; linarith
  have ht : 0 < μ⁻¹ := inv_pos.mpr hμ
  obtain ⟨t, rfl⟩ : ∃ t, μ = t⁻¹ := ⟨μ⁻¹, (inv_inv μ).symm⟩
  rw [inv_inv] at ht
  have hLf : (blWitness.currentScaled t⁻¹).Lf ≠ 0 := by
    simp [Params.currentScaled, blWitness, ht.ne']
  have hCf : (blWitness.currentScaled t⁻¹).Cf ≠ 0 := by norm_num [Params.currentScaled, blWitness]
  have hLg : (blWitness.currentScaled t⁻¹).Lg ≠ 0 := by norm_num [Params.currentScaled, blWitness]
  have hiff : (∀ δ, Linear.SpectrallyStable ((blWitness.currentScaled t⁻¹).fastBlock δ)) ↔
      ∀ k, 0 < (blWitness.currentScaled t⁻¹).fastDelta k :=
    ⟨fun h => ((blWitness.currentScaled t⁻¹).spectrallyStable_fastBlock_iff_fastDelta hLf hCf
      hLg 0).mp (h 0), fun h δ =>
      ((blWitness.currentScaled t⁻¹).spectrallyStable_fastBlock_iff_fastDelta hLf hCf hLg δ).mpr
        h⟩
  rw [hiff, inv_lt_inv₀ ht htc0, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [blFamily_fastDelta0 ht, blFamily_fastDelta1 ht]
  erw [blFamily_fastDelta2 ht, blFamily_fastDelta3 ht, blFamily_fastDelta4 ht]
  constructor
  · rintro ⟨-, -, h6, h8, h10⟩
    by_contra hle'
    have hle := not_lt.mp hle'
    rcases le_or_gt t (1 / 5) with h15 | h15
    · have := blR8_neg ht h15
      nlinarith [pow_pos ht 2]
    rcases le_or_gt t (19 / 4) with h194 | h194
    · have hR : blR6 t < 0 := by
        rcases le_or_gt t (99 / 40) with h | h
        · exact blR6_neg_left h15.le h
        · exact blR6_neg_right h.le h194
      nlinarith
    have hR : blThresholdPoly t ≤ 0 := by
      rcases le_or_gt t (107 / 20) with h | h
      · exact (blThresholdPoly_neg h194.le h).le
      · rcases hle.lt_or_eq with h' | h'
        · exact (blThresholdPoly_lt h.le h').le.trans hroot.le
        · rw [h', hroot]
    have h5 : 0 < t ^ 5 := pow_pos ht 5
    nlinarith
  · intro htc
    have h29 : 29 / 5 ≤ t := by linarith
    have hR : 0 < blThresholdPoly t := hroot ▸ blThresholdPoly_lt (by linarith) htc
    refine ⟨by positivity, by have := blR4_pos h29; positivity, ?_, ?_, ?_⟩
    · have := blR6_pos h29; positivity
    · have := blR8_pos h29; positivity
    · positivity

/-- **A ten times faster current loop stabilizes the witness's boundary layer**: the fast block of
`blWitness.currentScaled (1/10)` is spectrally stable at every angle (`1/10 < μ_c`,
`blWitness_currentScaled_threshold`), while that of `blWitness` is not
(`blWitness_not_spectrallyStable`). -/
@[tmio M, powerlib_domain] theorem blWitness_currentScaled_spectrallyStable (δ : ℝ) :
    Linear.SpectrallyStable ((blWitness.currentScaled (1 / 10)).fastBlock δ) := by
  obtain ⟨μc, h1, -, -, h⟩ := blWitness_currentScaled_threshold
  exact (h (1 / 10) (by norm_num)).mpr (by linarith) δ

end powerlib.GFM.FullModel
