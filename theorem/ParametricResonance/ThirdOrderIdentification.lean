import theorem.ParametricResonance.CriticalMultiplierExpansion
import theorem.ParametricResonance.BlockThirdOrderClosedForm

/-! # Block cores at third order: the Picard and the harmonic quantities are one

Two criteria decide a block core `BlockAveraging.fullB s d ω A_s A₁ B ε` (`T = 2π/ω`,
`ρ(e^{TA_s}) < 1`) on the degenerate part of its first-order boundary: the Picard criterion
`BlockThirdOrder.averagingB_boundary_third`, by the sign of `frameThird F T E` (Picard integrals of
the standard form `F = BlockAveraging.FzcB s d ω T A_s A₁ B`, `E = e^{TA_s}`), and the harmonic
criterion `BlockThirdOrderClosedForm.core_third_order_sd`, by the sign of `thirdK D`
(`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`, the harmonic recursion with the
coefficients `a_k`, `b_k` and `G_k = realify2 (a_k, b_k)`). One order lower, the first-order
boundary is decided by `mixedDet(F̄₁₁, N_eff)`, `N_eff = BlockBoundary.effSecond F T E`, in closed
form through `BlockCoreClosedForm.blockMixed` (`ThreeStateCore.coreMixed` for three states), while
the harmonic recursion carries `secondM = Re(a₁ā₂ − b₁b̄₂)`. The frame monodromy
(`BlockThirdOrder.frame_blocks_three`) and the monodromy in the basis of the approximate critical
subbundle (`subbundle_blocks`, the step of `BlockThirdOrderClosedForm.core_third_order`, valid off
the boundary) are two block forms of one matrix, so `CriticalExpansion.critical_coefficients_unique`
identifies their decisive quantities, for every core and without boundary hypotheses:

* `frame_subbundle_eq`: `tr F̄₁₁ = tr G₁`, `det F̄₁₁ = det G₁`, `tr N_eff = tr taylorN T G₁ G₂`,
  `mixedDet(F̄₁₁, N_eff) = mixedDet(G₁, taylorN T G₁ G₂)`, `tr N_eff3 = tr taylorN3 T G₁ G₂ G₃`
  (`N_eff3 = BlockThirdOrder.effThirdFrame F T E`) and
  `frameThird F T E = det(taylorN T G₁ G₂) + T mixedDet(G₁, taylorN3 T G₁ G₂ G₃)`;
* closed forms (`δ = |a₁|² − |b₁|²`): `first_order_data`, `Re a₁ = −(s − shiftRe B)` and
  `δ = (s − shiftRe B)² + (d − shiftIm B)² − |g/2|²`; `frame_mixed_closed_form`,
  `mixedDet(F̄₁₁, N_eff) = 2T secondM + T² Re a₁ δ`; `frameThird_closed_form`,
  `frameThird = T² thirdK + T³(2 Re a₁ secondM + δ Re a₂) + T⁴ δ(2(Re a₁)²/3 − δ/12)`;
* second order: `blockMixed_eq_secondM`, `blockMixed s d ω A_s A₁ B = 2 secondM D`;
  `coreMixed_eq_secondM`, `coreMixed = 2 secondM` for the three-state core (`a < 0`);
* third order: `frameThird_eq_thirdK`, `frameThird F T E = T² thirdK D` on `|a₁| = |b₁|`,
  `secondM = 0`; `third_order_criteria_agree`, the hypotheses of the two third-order theorems are
  equivalent and their decisive quantities differ by the factor `T² > 0`;
  `core_critical_multiplier_third`, the critical multiplier is
  `μ_c = −1 − (T thirdK/(2 Re a₁)) ε³ + O(ε⁴)` (`CriticalExpansion.critical_multiplier_third`).

Scope.
* Generic: the block cores of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` on
  `Fin 2 ⊕ Y` (`Y` finite): the critical pair `±jω/2` in real modal form with damping `s` and
  detuning `d`, a stable block `A_s` with `ρ(e^{TA_s}) < 1`, the modulation `ε Re{A₁ e^{jωt}}` and
  the constant `εB` on all four blocks, `ω > 0`, `T = 2π/ω`; the identities are equalities of
  real numbers for every such core; `subbundle_blocks` and the multiplier for all small `ε > 0`.
* The identification is of invariants (traces, determinants, `mixedDet` with the first-order
  matrix). The matrices themselves: `F̄₁₁ = G₁`, while `N_eff` and `taylorN T G₁ G₂` differ by
  `T[G₁, W₁]` (`W₁` the first-order coefficient of the subbundle basis) and are not equal in
  general (`EffectiveMatrixIdentification.effective_matrices`, `effective_matrices_differ`);
  the invariants used here are all the basis-free ones
  (`EffectiveMatrixIdentification.third_order_invariants_complete`).
* Higher orders: `theorem/ParametricResonance/FourthOrderIdentification.lean` (fourth) and
  `theorem/ParametricResonance/AllOrdersIdentification.lean` (every order), through the generic
  comparison `FourthOrderIdentification.coefficients_of_subspace`.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` (Scope:
`T² thirdK = frameThird` expected, `secondM` not identified with `blockMixed`), the wave-10
question of this library; `CriticalExpansion.critical_coefficients_unique`,
`CriticalExpansion.critical_multiplier_third`
(`theorem/ParametricResonance/CriticalMultiplierExpansion.lean`),
`BlockThirdOrder.frame_blocks_three`, `BlockThirdOrder.monodromy_fullB_frame`,
`BlockThirdOrderClosedForm.subX_monodromy`, `BlockThirdOrderClosedForm.basis_conj`,
`BlockThirdOrderClosedForm.basis_estimates`, `BlockThirdOrderClosedForm.fullB_sd`,
`BlockCoreClosedForm.mixedDet_effSecond`, `ThreeStateCore.mixedDet_effSecond_core`,
`BlockAveraging.average_toBlocks₁₁_B`.

Results.
* `subG₁`, `subG₂`, `subG₃`, `subbundle_blocks` — the core in the basis of its subbundle.
* `frame_subbundle_eq` — the identification.
* `first_order_data`, `frame_mixed_closed_form`, `frameThird_closed_form` — closed forms.
* `blockMixed_eq_secondM`, `coreMixed_eq_secondM` — second order.
* `frameThird_eq_thirdK`, `third_order_criteria_agree`, `core_critical_multiplier_third` — third
  order.

Corrections.
* `T² thirdK = frameThird` holds with the constant `1`, but only where both third-order criteria
  apply (`|a₁| = |b₁|`, `secondM = 0`); off that set
  `frameThird − T² thirdK = T³(2 Re a₁ secondM + δ Re a₂) + T⁴ δ(2(Re a₁)²/3 − δ/12)`.
* The second-order quantities differ by the factor `2`: `blockMixed = coreMixed = 2 secondM`
  (`secondM = mixedDet(G₁, G₂)/2`), for every core, not only on the first-order boundary.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThirdOrderIdentification

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open BlockThirdOrderClosedForm (HData coreData realify2 taylorN taylorN3 thirdK secondM)

/-! ## The core in the basis of its approximate critical subbundle -/

section Subbundle

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The first-order exponent coefficient `G₁ = realify2 (a₁, b₁)` of the harmonic recursion. -/
def subG₁ (D : HData Y) : Matrix (Fin 2) (Fin 2) ℝ := realify2 D.a1 D.b1

/-- The second-order exponent coefficient `G₂ = realify2 (a₂, b₂)`. -/
def subG₂ (D : HData Y) : Matrix (Fin 2) (Fin 2) ℝ := realify2 D.a2 D.b2

/-- The third-order exponent coefficient `G₃ = realify2 (a₃, b₃)`. -/
def subG₃ (D : HData Y) : Matrix (Fin 2) (Fin 2) ℝ := realify2 D.a3 D.b3

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem toRows₁_sub' {n : Type*}
    (X Z : Matrix (Fin 2 ⊕ Y) n ℝ) : (X - Z).toRows₁ = X.toRows₁ - Z.toRows₁ := rfl

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem toRows₂_sub' {n : Type*}
    (X Z : Matrix (Fin 2 ⊕ Y) n ℝ) : (X - Z).toRows₂ = X.toRows₂ - Z.toRows₂ := rfl

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_toRows₁_le' (X : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ) :
    ‖X.toRows₁‖ ≤ ‖X‖ :=
  BlockAveraging.norm_submatrix_le X Sum.inl (Function.Embedding.refl _)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_toRows₂_le' (X : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ) :
    ‖X.toRows₂‖ ≤ ‖X‖ :=
  BlockAveraging.norm_submatrix_le X Sum.inr (Function.Embedding.refl _)

set_option maxHeartbeats 4000000 in
/-- **A core in the basis of its approximate critical subbundle.** For
`BlockAveraging.fullB 0 0 ω A_s A₁ B ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with the
coefficients `G_k = realify2 (a_k, b_k)` of the harmonic recursion of `coreData ω A_s A₁ B`, there
are `C`, `Q₂`, `S₁` such that for all small `ε > 0` the monodromy `Φ` is similar,
`W⁻¹ Φ W = [[P, Q], [R, S]]` (`W = BlockThirdOrderClosedForm.basisW` of the subbundle
`X(ε, 0)`), to a block matrix with
`P = −(I + εT G₁ + ε² taylorN T G₁ G₂ + ε³ taylorN3 T G₁ G₂ G₃) + O(ε⁴)`, `Q = ε² Q₂ + O(ε³)`,
`R = O(ε³)`, `S = E + ε S₁ + O(ε²)` (`E = e^{TA_s}`): the step of
`BlockThirdOrderClosedForm.core_third_order`, valid off the boundary. -/
@[tmio T, powerlib_foundation] theorem subbundle_blocks {ω : ℝ} (hω : 0 < ω) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ (C : ℝ) (Q₂ : Matrix (Fin 2) Y ℝ) (S₁ : Matrix Y Y ℝ), 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (Wm Wi : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
        (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ), Wi * Wm = 1 ∧ Wm * Wi = 1 ∧
        Wi * Periodic.monodromy (BlockAveraging.fullB 0 0 ω As A B ε) (2 * Real.pi / ω) 0 * Wm =
          fromBlocks P Q R S ∧
        ‖P + 1 + (ε * (2 * Real.pi / ω)) • subG₁ (coreData ω As A B) +
            ε ^ 2 • taylorN (2 * Real.pi / ω) (subG₁ (coreData ω As A B))
              (subG₂ (coreData ω As A B)) +
            ε ^ 3 • taylorN3 (2 * Real.pi / ω) (subG₁ (coreData ω As A B))
              (subG₂ (coreData ω As A B)) (subG₃ (coreData ω As A B))‖ ≤ C * ε ^ 4 ∧
        ‖Q - ε ^ 2 • Q₂‖ ≤ C * ε ^ 3 ∧ ‖R‖ ≤ C * ε ^ 3 ∧
        ‖S - BlockAveraging.expS As (2 * Real.pi / ω) - ε • S₁‖ ≤ C * ε ^ 2 := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  set E := BlockAveraging.expS As T with hE
  set M := realify2 D.a1 D.b1 with hMdef
  set G₂ := realify2 D.a2 D.b2 with hG₂
  set G₃ := realify2 D.a3 D.b3 with hG₃
  set F := BlockAveraging.FzcB 0 0 ω T As A B with hF
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFbar
  set Q₂ := -(T • Fbar.toBlocks₁₂) with hQ₂
  set S₁ := T • (E * Fbar.toBlocks₂₂) with hS₁
  set N := taylorN T M G₂ with hN
  set N₃ := taylorN3 T M G₂ G₃ with hN₃
  obtain ⟨C₂, hC₂, hsub⟩ := BlockThirdOrderClosedForm.subX_monodromy As A B hω hρ
  obtain ⟨cX, hcX, hX0⟩ := BlockThirdOrderClosedForm.subX_zero As A B (ω := ω)
  obtain ⟨cy, hcy, hYe⟩ := BlockThirdOrderClosedForm.ypoly_expansion M G₂ G₃ hT.le
  obtain ⟨MF, hM0, hMF⟩ := BlockAveraging.exists_bound_FzcB 0 0 ω hT.le As A B
  have hFc : Continuous F := BlockAveraging.continuous_FzcB 0 0 ω T As A B
  obtain ⟨cQ, hcQ, hf2⟩ := BlockBoundary.frame_blocks_two (E := E) hT hFc hM0 hMF
  have hf3 := BlockThirdOrder.frame_blocks_three (E := E) hT hFc hM0 hMF
  set cS := (1 + ‖E‖) * (‖Boundary.secondTerm F T‖ + ‖ThirdOrder.thirdTerm F T‖ + MF * T *
    (MF * T * (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
      Real.exp (MF * T)))))) with hcS
  have hcS0 : 0 ≤ cS := by positivity
  set C := (2 * C₂ + cy) + (2 * cQ + 2 * cX * ‖Q₂‖) + (C₂ + 2 * cX * C₂) +
    (cS + 2 * cX * (‖Q₂‖ + cQ)) with hCdef
  have hC : 0 ≤ C := by positivity
  refine ⟨C, Q₂, S₁, hC, ?_⟩
  filter_upwards [BlockAveraging.eventually_lt_nhdsGT (show (0 : ℝ) < min 1 (1 / (2 * (cX + 1)))
    by positivity)] with ε ⟨hε, hlt⟩
  have hε1 : ε ≤ 1 := hlt.le.trans (min_le_left _ _)
  have hεX : cX * ε ≤ 1 / 2 := by
    have h2 := hlt.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  set Φ := Periodic.monodromy (BlockAveraging.fullB 0 0 ω As A B ε) T 0 with hΦ
  set X₀ := BlockThirdOrderClosedForm.subX ω As A B ε 0 with hX₀
  set Xc := X₀.toRows₁ with hXc
  set Xy := X₀.toRows₂ with hXy
  set Yc := BlockThirdOrderClosedForm.ypoly (BlockThirdOrderClosedForm.subG ω As A B ε) T with hYc
  have hX0' := hX0 ε hε.le hε1
  have hXc1 : ‖Xc - 1‖ ≤ cX * ε := by
    have : Xc - 1 = (X₀ - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).toRows₁ := by
      rw [toRows₁_sub', Matrix.toRows₁_fromRows]
    rw [this]; exact (norm_toRows₁_le' _).trans hX0'
  have hXy1 : ‖Xy‖ ≤ cX * ε := by
    have : Xy = (X₀ - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).toRows₂ := by
      rw [toRows₂_sub', Matrix.toRows₂_fromRows, sub_zero]
    rw [this]; exact (norm_toRows₂_le' _).trans hX0'
  obtain ⟨hU, hinv2, hinv1⟩ := BlockThirdOrderClosedForm.inv_near_one (hXc1.trans hεX)
  have hinv1' : ‖Xc⁻¹ - 1‖ ≤ 2 * (cX * ε) :=
    hinv1.trans (mul_le_mul_of_nonneg_left hXc1 zero_le_two)
  have hXinv : Xc⁻¹ * Xc = 1 := Matrix.nonsing_inv_mul Xc hU
  have hmono := BlockThirdOrder.monodromy_fullB_frame 0 0 hω As A B ε
  set Φz := Periodic.monodromy (fun t => ε • F t) T 0 with hΦz
  have hΦblk : Φ = fromBlocks (-Φz.toBlocks₁₁) (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁)
      (E * Φz.toBlocks₂₂) := hmono
  have hE4 : ‖Matrix.fromRows (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy + Xc * Yc)
      (E * Φz.toBlocks₂₁ * Xc + E * Φz.toBlocks₂₂ * Xy + Xy * Yc)‖ ≤ C₂ * ε ^ 4 := by
    have h := hsub ε hε hε1
    have e : Φ * X₀ + X₀ * Yc = Matrix.fromRows (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy +
        Xc * Yc) (E * Φz.toBlocks₂₁ * Xc + E * Φz.toBlocks₂₂ * Xy + Xy * Yc) := by
      rw [← Matrix.fromRows_toRows X₀, hΦblk, Matrix.fromBlocks_mul_fromRows,
        Matrix.fromRows_mul]
      ext (i | i) j <;> rfl
    rw [← e]
    exact h
  have hY := hYe ε hε.le hε1
  rw [← BlockThirdOrderClosedForm.subG_eq As A B ε] at hY
  obtain ⟨-, hQb, -, -⟩ := hf2 ε hε hε1
  obtain ⟨-, -, -, hSb⟩ := hf3 ε hε hε1
  have hQb' : ‖-Φz.toBlocks₁₂ - ε • Q₂‖ ≤ cQ * ε ^ 2 := hQb
  have hSb' : ‖E * Φz.toBlocks₂₂ - E - ε • S₁‖ ≤ cS * ε ^ 2 := hSb
  obtain ⟨b1, b2, b3, b4⟩ := BlockThirdOrderClosedForm.basis_estimates hε hε1 hC₂ hcX hcQ hE4
    hXinv hinv2 hinv1' hXy1 hY hQb' hSb'
  obtain ⟨hWi, hWm, hconj⟩ := BlockThirdOrderClosedForm.basis_conj (-Φz.toBlocks₁₁)
    (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁) (E * Φz.toBlocks₂₂) Xy hε.ne' hU
  rw [smul_zero, sub_zero] at b2
  rw [smul_zero, smul_zero, sub_zero, sub_zero] at b3
  refine ⟨BlockThirdOrderClosedForm.basisW Xc Xy ε, BlockThirdOrderClosedForm.basisWinv Xc Xy ε,
    Xc⁻¹ * (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy), ε • (Xc⁻¹ * -Φz.toBlocks₁₂),
    ε⁻¹ • (E * Φz.toBlocks₂₁ * Xc + E * Φz.toBlocks₂₂ * Xy -
      Xy * Xc⁻¹ * (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy)),
    E * Φz.toBlocks₂₂ - Xy * Xc⁻¹ * -Φz.toBlocks₁₂, hWi, hWm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΦblk]; exact hconj
  · refine b1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
  · refine b2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
  · refine b3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
  · refine b4.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]

end Subbundle

/-! ## The identification -/

section Identities

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 4000000 in
/-- **The frame (Picard) and the subbundle (harmonic) quantities of a core agree.** For
`BlockAveraging.fullB s d ω A_s A₁ B ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`), with the
standard form `F = BlockAveraging.FzcB s d ω T A_s A₁ B`, `E = e^{TA_s}`, its mean `F̄` and the
coefficients `G_k = realify2 (a_k, b_k)` of the harmonic recursion of
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`: `tr F̄₁₁ = tr G₁`,
`det F̄₁₁ = det G₁`, `tr N_eff = tr taylorN T G₁ G₂`,
`mixedDet(F̄₁₁, N_eff) = mixedDet(G₁, taylorN T G₁ G₂)`, `tr N_eff3 = tr taylorN3 T G₁ G₂ G₃` and
`frameThird F T E = det(taylorN T G₁ G₂) + T mixedDet(G₁, taylorN3 T G₁ G₂ G₃)`
(`N_eff = BlockBoundary.effSecond F T E`, `N_eff3 = BlockThirdOrder.effThirdFrame F T E`), with
no boundary hypothesis. The frame monodromy (`BlockThirdOrder.frame_blocks_three`) and the
monodromy in the subbundle basis (`subbundle_blocks`) are two block forms of one matrix
(`BlockThirdOrderClosedForm.fullB_sd`), so `CriticalExpansion.critical_coefficients_unique`
applies. -/
@[tmio T, powerlib_foundation] theorem frame_subbundle_eq {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁.trace =
      (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))).trace ∧
    ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁.det =
      (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))).det ∧
    (BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))).trace =
      (taylorN (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))).trace ∧
    mixedDet ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁
      (BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) =
      mixedDet (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (taylorN (2 * Real.pi / ω)
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
          (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))) ∧
    (BlockThirdOrder.effThirdFrame (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))).trace =
      (taylorN3 (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₃ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))).trace ∧
    BlockThirdOrder.frameThird (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      (taylorN (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))).det +
        2 * Real.pi / ω * mixedDet
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
          (taylorN3 (2 * Real.pi / ω)
            (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
            (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
            (subG₃ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, hM0, hMF⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  have hf3 := BlockThirdOrder.frame_blocks_three (E := BlockAveraging.expS As (2 * Real.pi / ω))
    hT (BlockAveraging.continuous_FzcB s d ω (2 * Real.pi / ω) As A B) hM0 hMF
  obtain ⟨Cs, Q₂, S₁, hCs, hsub⟩ :=
    subbundle_blocks hω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) hρ
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.FzcB s d ω T As A B with hF
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set Cf := (1 + ‖E‖) * (‖Boundary.secondTerm F T‖ + ‖ThirdOrder.thirdTerm F T‖ + MF * T *
    (MF * T * (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
      Real.exp (MF * T)))))) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFbar
  have h := CriticalExpansion.critical_coefficients_unique (T := T) hT.ne'
    (M := Fbar.toBlocks₁₁) (N := (Boundary.secondTerm F T).toBlocks₁₁)
    (N₃ := (ThirdOrder.thirdTerm F T).toBlocks₁₁) (Q₁ := -(T • Fbar.toBlocks₁₂))
    (Q₂ := -(Boundary.secondTerm F T).toBlocks₁₂) (R₁ := T • (E * Fbar.toBlocks₂₁))
    (R₂ := E * (Boundary.secondTerm F T).toBlocks₂₁) (E := E) (S₁ := T • (E * Fbar.toBlocks₂₂))
    (M' := subG₁ D) (N' := taylorN T (subG₁ D) (subG₂ D))
    (N₃' := taylorN3 T (subG₁ D) (subG₂ D) (subG₃ D)) (Q₁' := 0) (Q₂' := Q₂) (R₁' := 0)
    (R₂' := 0) (E' := E) (S₁' := S₁) hρ hρ (C := Cf + Cs) (by positivity) ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have e1 : BlockDecoupling.effThird T (subG₁ D) (taylorN3 T (subG₁ D) (subG₂ D) (subG₃ D)) 0
        Q₂ 0 0 E S₁ = taylorN3 T (subG₁ D) (subG₂ D) (subG₃ D) := by
      simp [BlockDecoupling.effThird]
    rw [Matrix.mul_zero, add_zero] at h3 h4 h6
    rw [e1] at h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · filter_upwards [hsub, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, hconj, b1, b2, b3, b4⟩ := hε
    obtain ⟨f1, f2, f3, f4⟩ := hf3 ε h0 h1.le
    set Φz := Periodic.monodromy (fun t => ε • F t) T 0 with hΦz
    have hΦblk : Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) T 0 =
        fromBlocks (-Φz.toBlocks₁₁) (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁) (E * Φz.toBlocks₂₂) :=
      BlockThirdOrder.monodromy_fullB_frame s d hω As A B ε
    have hsd : Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) T 0 =
        Periodic.monodromy (BlockAveraging.fullB 0 0 ω As A
          (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) ε) T 0 := by
      rw [BlockThirdOrderClosedForm.fullB_sd]
    have hw : ∀ k : ℕ, ∀ x : ℝ, x ≤ Cf * ε ^ k → x ≤ (Cf + Cs) * ε ^ k := fun k x hx =>
      hx.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hw' : ∀ k : ℕ, ∀ x : ℝ, x ≤ Cs * ε ^ k → x ≤ (Cf + Cs) * ε ^ k := fun k x hx =>
      hx.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine ⟨-Φz.toBlocks₁₁, -Φz.toBlocks₁₂, E * Φz.toBlocks₂₁, E * Φz.toBlocks₂₂, P, Q, R, S,
      hw _ _ f1, hw _ _ f2, hw _ _ f3, hw _ _ f4, hw' _ _ b1, ?_, ?_, hw' _ _ b4, ?_⟩
    · rw [smul_zero, sub_zero]; exact hw' _ _ b2
    · rw [smul_zero, smul_zero, sub_zero, sub_zero]; exact hw' _ _ b3
    · rw [← hΦblk, hsd, ← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWm,
        Matrix.one_mul]

@[tmio T, powerlib_foundation] private theorem mixed_taylor (D : HData Y) (T : ℝ) :
    mixedDet (subG₁ D) (taylorN T (subG₁ D) (subG₂ D)) =
      2 * T * secondM D + T ^ 2 * D.a1.re * (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) := by
  simp [subG₁, subG₂, taylorN, realify2, secondM, mixedDet, Matrix.trace_fin_two,
    Complex.sq_norm, Complex.normSq_apply]
  ring

@[tmio T, powerlib_foundation] private theorem third_taylor (D : HData Y) (T : ℝ) :
    (taylorN T (subG₁ D) (subG₂ D)).det +
        T * mixedDet (subG₁ D) (taylorN3 T (subG₁ D) (subG₂ D) (subG₃ D)) =
      T ^ 2 * thirdK D + T ^ 3 * (2 * D.a1.re * secondM D + (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) * D.a2.re) +
        T ^ 4 * (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) *
          (2 * D.a1.re ^ 2 / 3 - (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) / 12) := by
  simp [subG₁, subG₂, subG₃, taylorN, taylorN3, realify2, secondM, thirdK, mixedDet,
    Matrix.det_fin_two, Matrix.trace_fin_two, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The second-order quantity of the frame in closed form, off the boundary.**
`mixedDet(F̄₁₁, N_eff) = 2T secondM + T² Re a₁ (|a₁|² − |b₁|²)` for every core with
`ρ(e^{TA_s}) < 1` (`N_eff = BlockBoundary.effSecond F T E`, notation of `frame_subbundle_eq`). -/
@[tmio T, powerlib_foundation] theorem frame_mixed_closed_form {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    mixedDet ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁
      (BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) =
      2 * (2 * Real.pi / ω) *
          secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) +
        (2 * Real.pi / ω) ^ 2 *
          (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re *
          (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
            ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) := by
  rw [(frame_subbundle_eq hω As A B hρ).2.2.2.1, mixed_taylor]

/-- **The Picard third-order quantity in closed form, off the boundary.** For every core with
`ρ(e^{TA_s}) < 1` (notation of `frame_subbundle_eq`, `δ = |a₁|² − |b₁|²`):
`frameThird F T E = T² thirdK + T³ (2 Re a₁ secondM + δ Re a₂) + T⁴ δ (2 (Re a₁)²/3 − δ/12)`. -/
@[tmio T, powerlib_foundation] theorem frameThird_closed_form {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    BlockThirdOrder.frameThird (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      (2 * Real.pi / ω) ^ 2 *
          thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) +
        (2 * Real.pi / ω) ^ 3 *
          (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re *
              secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) +
            (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
              ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a2.re) +
        (2 * Real.pi / ω) ^ 4 *
          (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
            ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) *
          (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re ^ 2 / 3 -
            (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
              ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) / 12) := by
  rw [(frame_subbundle_eq hω As A B hρ).2.2.2.2.2, third_taylor]

/-- **`T² thirdK = frameThird` on the boundary.** For every core with `ρ(e^{TA_s}) < 1`, on
`|a₁| = |b₁|` and `secondM = 0` (`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`):
`BlockThirdOrder.frameThird F T E = T² thirdK D` — the decisive quantities of
`BlockThirdOrder.averagingB_boundary_third` and `BlockThirdOrderClosedForm.core_third_order_sd`
differ by the factor `T² > 0`. -/
@[tmio T, powerlib_foundation] theorem frameThird_eq_thirdK {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    BlockThirdOrder.frameThird (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      (2 * Real.pi / ω) ^ 2 *
        thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) := by
  rw [frameThird_closed_form hω As A B hρ, hb, hm]
  ring

/-- **The first-order data of the two criteria agree.** For every core with
`ρ(e^{TA_s}) < 1`: `Re a₁ = −(s − shiftRe B)` and
`|a₁|² − |b₁|² = (s − shiftRe B)² + (d − shiftIm B)² − |g/2|²` (`g = u (A₁)₁₁ r̄`,
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`): the boundary and the sign of the
first-order damping are the same in both descriptions. -/
@[tmio T, powerlib_foundation] theorem first_order_data {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re =
        -(s - BlockAveraging.shiftRe B) ∧
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
          ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2 =
        (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 -
          ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := frame_subbundle_eq hω As A B hρ
  rw [BlockAveraging.average_toBlocks₁₁_B s d hω As A B, trace_slowFlowMatrix, subG₁,
    BlockThirdOrderClosedForm.trace_realify2] at h1
  rw [BlockAveraging.average_toBlocks₁₁_B s d hω As A B, det_slowFlowMatrix, subG₁,
    BlockThirdOrderClosedForm.det_realify2] at h2
  exact ⟨by linarith, h2.symm⟩

/-- **`blockMixed = 2 secondM`.** For every core `BlockAveraging.fullB s d ω A_s A₁ B ε` with
`ρ(e^{TA_s}) < 1`: `BlockCoreClosedForm.blockMixed s d ω A_s A₁ B = 2 secondM D`,
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`, with no boundary hypothesis
(`BlockCoreClosedForm.mixedDet_effSecond`, `frame_mixed_closed_form`, `first_order_data`). -/
@[tmio T, powerlib_foundation] theorem blockMixed_eq_secondM {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    BlockCoreClosedForm.blockMixed s d ω As A B =
      2 * secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hm := BlockCoreClosedForm.mixedDet_effSecond s d hω As A B hρ
  rw [← BlockAveraging.average_toBlocks₁₁_B s d hω As A B, frame_mixed_closed_form hω As A B hρ]
    at hm
  obtain ⟨ha, hδ⟩ := first_order_data (s := s) (d := d) hω As A B hρ
  rw [ha, hδ] at hm
  have h0 : 2 * Real.pi / ω * (BlockCoreClosedForm.blockMixed s d ω As A B -
      2 * secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) = 0 := by
    linear_combination -hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hT.ne')

/-- **`coreMixed = 2 secondM`.** For the three-state core of `ThreeStateCore.three_state_boundary`
(`BlockAveraging.fullB s d ω [a] (coreA A₁₁ c) (coreB β γ b) ε`, `a < 0`):
`ThreeStateCore.coreMixed s d ω a A₁₁ β γ = 2 secondM D`,
`D = coreData ω [a] (coreA A₁₁ c) (coreB β γ b + diag(slowFlowMatrix s d 0, 0))`, with no
boundary hypothesis (`ThreeStateCore.mixedDet_effSecond_core`, `frame_mixed_closed_form`). -/
@[tmio T, powerlib_foundation] theorem coreMixed_eq_secondM {s d ω a : ℝ} (hω : 0 < ω)
    (ha : a < 0) (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (β : Matrix (Fin 2) (Fin 1) ℝ)
    (γ : Matrix (Fin 1) (Fin 2) ℝ) (b : ℝ) :
    ThreeStateCore.coreMixed s d ω a A₁₁ β γ =
      2 * secondM (coreData ω !![a] (ThreeStateCore.coreA A₁₁ c)
        (ThreeStateCore.coreB β γ b + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hρ : spectralRadius ℂ ((BlockAveraging.expS (!![a] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1 := by
    have hq : ‖BlockAveraging.expS (!![a] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / ω)‖ < 1 := by
      rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg hT ha
    exact BlockAveraging.spectralRadius_lt_one_of_norm _ hq
  have hA : (ThreeStateCore.coreA A₁₁ c).toBlocks₁₁ = A₁₁ := toBlocks_fromBlocks₁₁ _ _ _ _
  have hre : BlockAveraging.shiftRe (ThreeStateCore.coreB β γ b) = 0 := by
    simp [BlockAveraging.shiftRe, ThreeStateCore.coreB]
  have him : BlockAveraging.shiftIm (ThreeStateCore.coreB β γ b) = 0 := by
    simp [BlockAveraging.shiftIm, ThreeStateCore.coreB]
  have hm := ThreeStateCore.mixedDet_effSecond_core s d hω a A₁₁ c β γ b
  have hF := BlockAveraging.average_toBlocks₁₁_B s d hω !![a] (ThreeStateCore.coreA A₁₁ c)
    (ThreeStateCore.coreB β γ b)
  rw [hre, him, sub_zero, sub_zero, hA] at hF
  rw [← hF, frame_mixed_closed_form hω !![a] (ThreeStateCore.coreA A₁₁ c)
    (ThreeStateCore.coreB β γ b) hρ] at hm
  obtain ⟨ha1, hδ⟩ := first_order_data (s := s) (d := d) hω !![a] (ThreeStateCore.coreA A₁₁ c)
    (ThreeStateCore.coreB β γ b) hρ
  simp only [hre, him, sub_zero, hA] at ha1 hδ
  rw [ha1, hδ] at hm
  have h0 : 2 * Real.pi / ω * (ThreeStateCore.coreMixed s d ω a A₁₁ β γ -
      2 * secondM (coreData ω !![a] (ThreeStateCore.coreA A₁₁ c)
        (ThreeStateCore.coreB β γ b + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) = 0 := by
    linear_combination -hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hT.ne')

/-- **The two third-order criteria are one criterion.** For every core with `ρ(e^{TA_s}) < 1`,
the hypotheses of `BlockThirdOrder.averagingB_boundary_third` (`s' = s − shiftRe B > 0`,
`s'² + d'² = |g/2|²`, `mixedDet(M, N_eff) = 0`) hold exactly when those of
`BlockThirdOrderClosedForm.core_third_order_sd` do (`Re a₁ < 0`, `|a₁| = |b₁|`, `secondM = 0`,
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`), and then
`frameThird F T E = T² thirdK D`: the two verdicts never disagree. -/
@[tmio T, powerlib_foundation] theorem third_order_criteria_agree {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ((0 < s - BlockAveraging.shiftRe B ∧
        (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
          ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2 ∧
        mixedDet (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
            (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2))
          (BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
            (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) = 0) ↔
      ((coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
        ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
          ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ∧
        secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0)) ∧
    ((coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 →
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
        ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ →
      secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0 →
      BlockThirdOrder.frameThird (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
        (2 * Real.pi / ω) ^ 2 *
          thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨ha, hδ⟩ := first_order_data (s := s) (d := d) hω As A B hρ
  have hm := frame_mixed_closed_form (s := s) (d := d) hω As A B hρ
  rw [BlockAveraging.average_toBlocks₁₁_B s d hω As A B] at hm
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  have hn : ‖D.a1‖ = ‖D.b1‖ ↔ ‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2 = 0 := by
    rw [sub_eq_zero]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm
  refine ⟨⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨by linarith, ?_, ?_⟩⟩,
    fun _ hb hs => frameThird_eq_thirdK hω As A B hρ hb hs⟩
  · rw [hn, hδ, h2, sub_self]
  · have hδ0 : ‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2 = 0 := by rw [hδ, h2, sub_self]
    rw [hδ0, mul_zero, add_zero, h3] at hm
    have : 2 * (2 * Real.pi / ω) * secondM D = 0 := hm.symm
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  · have := hn.mp h2
    rw [hδ] at this
    linarith
  · rw [hm, (hn.mp h2), h3]; ring

set_option maxHeartbeats 2000000 in
/-- **The critical Floquet multiplier of a core at third order.** For
`BlockAveraging.fullB s d ω A_s A₁ B ε` with `ρ(e^{TA_s}) < 1` on the boundary of
`BlockThirdOrderClosedForm.core_third_order_sd` (`Re a₁ < 0`, `|a₁| = |b₁|`, `secondM = 0`,
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`) there is `K` such that for all
small `ε > 0` the monodromy has a real eigenvalue
`μ_c = −1 − (T thirdK/(2 Re a₁)) ε³ + O(ε⁴)` (error `≤ Kε⁴`, `T = 2π/ω`): `thirdK` is, up to the
factor `−T/(2 Re a₁) > 0`, the `ε³` coefficient of the critical multiplier
(`CriticalExpansion.critical_multiplier_third` for the frame blocks, `frameThird_eq_thirdK`). -/
@[tmio T, powerlib_foundation] theorem core_critical_multiplier_third {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
        Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω *
          thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) /
          (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re) * ε ^ 3)| ≤
        K * ε ^ 4 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨h1, h2, -, h4, -, -⟩ := frame_subbundle_eq (s := s) (d := d) hω As A B hρ
  have hK3 := frameThird_eq_thirdK hω As A B hρ hb hm
  have hmix := frame_mixed_closed_form (s := s) (d := d) hω As A B hρ
  obtain ⟨MF, hM0, hMF⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  have hblk := BlockThirdOrder.frame_blocks_three (E := BlockAveraging.expS As (2 * Real.pi / ω))
    hT (BlockAveraging.continuous_FzcB s d ω (2 * Real.pi / ω) As A B) hM0 hMF
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.FzcB s d ω T As A B with hF
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFbar
  have hδ : ‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2 = 0 := by rw [hb, sub_self]
  rw [subG₁, BlockThirdOrderClosedForm.det_realify2, hδ] at h2
  rw [subG₁, BlockThirdOrderClosedForm.trace_realify2] at h1
  rw [hm, hδ, mul_zero, mul_zero, add_zero] at hmix
  have htr : Fbar.toBlocks₁₁.trace < 0 := by rw [h1]; linarith
  set Cf := (1 + ‖E‖) * (‖Boundary.secondTerm F T‖ + ‖ThirdOrder.thirdTerm F T‖ + MF * T *
    (MF * T * (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
      Real.exp (MF * T)))))) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  obtain ⟨K, hK, hev⟩ := CriticalExpansion.critical_multiplier_third (T := T) hT
    (N₃ := (ThirdOrder.thirdTerm F T).toBlocks₁₁) (Q₂ := -(Boundary.secondTerm F T).toBlocks₁₂)
    (R₂ := E * (Boundary.secondTerm F T).toBlocks₂₁) (S₁ := T • (E * Fbar.toBlocks₂₂)) hρ h2 htr
    hmix hCf0
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1'⟩
  obtain ⟨f1, f2, f3, f4⟩ := hblk ε h0 h1'.le
  obtain ⟨μ, hμ, hμb⟩ := hε _ _ _ _ f1 f2 f3 f4
  refine ⟨μ, ?_, ?_⟩
  · rw [BlockThirdOrder.monodromy_fullB_frame s d hω As A B ε]; exact hμ
  · change |μ - (-1 - BlockThirdOrder.frameThird F T E / (T * Fbar.toBlocks₁₁.trace) * ε ^ 3)| ≤
      K * ε ^ 4 at hμb
    rw [hK3, h1] at hμb
    have e : T ^ 2 * thirdK D / (T * (2 * D.a1.re)) = T * thirdK D / (2 * D.a1.re) := by
      field_simp
    rwa [e] at hμb

end Identities

end powerlib.ParametricResonance.ThirdOrderIdentification
