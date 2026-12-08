import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessMonotonicity

/-! # The 13-state grid-forming converter: the boundary layer decided symbolically

Model boundary.
The ten-state fast block `fastBlock δ` of
`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayer.lean` (filter current, capacitor voltage,
line current, current- and voltage-loop integrators, dq, linearized in the fast states; the
real form of the complex `5 × 5` matrix `fastMatrix δ`). Continuous time, constant matrices.
Every parameter value with `L_f, C_f, L_g ≠ 0`: any feed-forward `k_ff`, decoupling `k_dv`,
virtual impedance `Z_v = R_v + jX_v`, any signs of the gains and resistances. The normalized
parameters are `k_p = K_pc/L_f`, `k_i = K_ic/L_f`, `ρ = R_f/L_f` (current loop), `r = R_g/L_g`,
`w = ω₀`, `c = 1/(C_f L_g)` (filter and line), `P = K_pv/C_f`, `e = 1 − k_dv`, `q = K_iv/C_f`
(voltage loop), `κ = (1 − k_ff)/(C_f L_g)`, `r_v = R_v/L_g`, `x_v = X_v/L_g`. Excluded: the
expansion of `Δ₆, Δ₈, Δ₁₀` for the general design (below; the ideal design and the pole–zero
sub-family are expanded in the modules named there), and everything excluded by the full-order
model.

Source: GFM counterpart study, full-order model note (t5: "fast block Hurwitz only numerically");
the complex Routh–Hurwitz criterion of H. Bilharz, *Z. Angew. Math. Mech.* 24 (1944), in
determinant form (`theorem/Criteria/Bilharz.lean`), the Routh table of `χ χ̄`
(`theorem/Criteria/RouthTable.lean`, `theorem/Criteria/RouthComplex.lean`). The characteristic
polynomial, its normalized coefficients and the factorizations below were derived by exact
computer algebra (symbolic determinant, fraction-free elimination over `ℤ[parameters]`,
factorization; discovery evidence) and are checked here by `ring`.

Layers. The content is split into the modules
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessMonotonicity` (imported here);
the names below live in those layers.

Results.
* **The characteristic polynomial for symbolic parameters** (`Params.charDet_fastMatrix`):
  `det(s − fastMatrix 0) = s⁵ + a₄ s⁴ + … + a₀ = (k_p s + k_i) χ_v(s) +
  s²(s + ρ)((s + jω₀)(s + Z_g/L_g) + 1/(C_f L_g))`, `χ_v` the voltage-level cubic
  (`Params.det_voltageMatrix`), with the coefficients `Params.fastCoeff`; in the normalized
  parameters `Params.fastCoeff_eq` (`FastLevel.coeffs`, explicit polynomial real and imaginary
  parts).
* **Exact decision for every parameter value**: `Params.spectrallyStable_fastBlock_iff_fastDelta`,
  the boundary layer is spectrally stable at an angle iff its five Bilharz determinants
  `Params.fastDelta k` (`Criteria.quinticBilharz2 … 10` of the coefficients) are positive;
  explicitly `Params.fastDelta_zero` (`Δ₂ = (K_pc + R_f)/L_f + R_g/L_g`), `Params.fastDelta_one`
  (`Δ₄ = FastLevel.delta4`, 42 terms) and
  `Params.spectrallyStable_fastBlock_iff_explicit`. The remaining three are explicit
  polynomials of the ten coefficient parts (`Criteria.BilharzPoly.quintic6`, `quintic8`,
  `quintic10`: 28, 181 and 549 terms); expanded in the normalized parameters they are irreducible
  over `ℚ` with 1256 terms (`Δ₆`, general design; not expanded here). In the ideal design
  `k_ff = k_dv = 1`, `Z_v = 0` they are the explicit polynomials of 398, 2922 and `k_i q` times
  7215 terms, kernel-checked by the reflective identity check of
  `theorem/Dynamics/PolyIdentity.lean`: `Params.fastDelta_two_ideal`,
  `Params.fastDelta_three_ideal`, `Params.spectrallyStable_fastBlock_iff_ideal`
  (`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerIdeal.lean`) and
  `Params.fastDelta_four_ideal`, `Params.spectrallyStable_fastBlock_iff_ideal_explicit`
  (`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerIdealDelta10.lean`); none of them has a
  sign law of its own (143, 1285 and 3277 negative coefficients). On the pole–zero sub-family
  `K_ic/K_pc = R_f/L_f` (every design) the characteristic polynomial factors through `s + R_f/L_f`
  and the decision is that of a quartic with determinants of 2, 17, `k_p` times 302 and `k_p² q`
  times 2619 terms; in the ideal design `Δ₄ = (k_p + r) G` with the explicit bound `G > 0` on the
  voltage-loop integral gain (`Params.spectrallyStable_fastBlock_iff_pz`,
  `Params.spectrallyStable_fastBlock_iff_pz_explicit`,
  `Params.spectrallyStable_fastBlock_iff_pz_ideal`,
  `theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerPoleZero.lean`).
  Computer algebra (not formalized) shows the time-scale structure in the
  ideal design: with the current loop of `currentScaled (1/t)` the leading coefficients in `t` of
  `Δ₂, Δ₄` are `k_p + ρ` and `k_i (k_p + ρ)²`, and that of `Δ_{2k+4}` is `(k_p + ρ)² k_i^{2k+1}`
  times the voltage-level determinant `Δ_{2k}` — the exact form of
  `Params.exists_muStar_spectrallyStable_fastBlock`.
* The voltage level in normalized parameters (`VoltageLevel.delta4`, `VoltageLevel.lineTerm`,
  `VoltageLevel.cross`, `VoltageLevel.third`): `Params.voltage_routh_eq`, the second Routh–Hurwitz
  condition is `VoltageLevel.delta4` (21 terms) and the third `complexCubicDet a₂ a₁ a₀ = q (Δ₄ L +
  q ((P − r_v)² (r + r_v) q − G))` with `L = P|z_t|² + e w (r x_v − r_v w) + κ (r + r_v)`
  (`z_t = r + r_v + j(w + x_v)`) and `G` (42 terms);
  `Params.spectrallyStable_voltageMatrix_iff_normalized`.
* The decision at fixed gains through the Routh table of `χ χ̄`: the fast block is
  `realify (fastMatrix δ)`, so `Criteria.charpoly_realify` and
  `Criteria.spectrallyStable_realify_iff_routhColumn_of_det` apply to it directly.
* Checks, read from the symbolic decision: `blWitness_fastDelta` (`Δ₂ = 21/10`, `Δ₄ = −2257/1000`
  at the witness of `BoundaryLayer.lean`, in agreement with its eigenvalue `1 + 3j`).
* **The exact stability threshold of the witness family** `blWitness.currentScaled μ`
  (`blWitness_currentScaled_threshold`): there is `μ_c ∈ (100/581, 5/29)` with
  `blThresholdPoly (1/μ_c) = 0` (an explicit integer polynomial of degree 11, `μ_c ≈ 0.172306`)
  such that for every `μ > 0` the boundary layer is stable iff `μ < μ_c`. Proof: with `t = 1/μ`
  the five determinants are explicit polynomials of `t` (`(11t + 10)/10`, `R₄/1000`,
  `t R₆/450000`, `t² R₈/12656250`, `128 t⁵ R/31640625`), signed on intervals with rational
  endpoints by exact certificates: Bernstein coefficients on `(0, 1/5]`, `[1/5, 99/40]`,
  `[99/40, 19/4]`, `[19/4, 107/20]`, Taylor coefficients on `[29/5, ∞)`, and the monotonicity
  of `R` on `[107/20, ∞)` (a divided difference with positive coefficients); the root by the
  intermediate value theorem. Its instance `blWitness_currentScaled_spectrallyStable`
  (`μ = 1/10 < μ_c`).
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
