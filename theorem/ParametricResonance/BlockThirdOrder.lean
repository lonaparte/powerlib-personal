import theorem.ParametricResonance.BlockDecoupling

/-! # Block monodromies at third order: the frame expansion and the Picard decision

`BlockBoundary.frame_blocks_two` expands a frame monodromy `diag(−I, E) Φ_z(T)` (`Φ_z` the
transition matrix of `ż = εF(t) z`) to the order that decides the first-order boundary at second
order. On the degenerate boundary `mixedDet(M, N_eff) = 0` the decision needs one order more
(`BlockDecoupling.block_boundary_third`: `P` to `ε³`, `Q`, `R` to `ε²`, `S` to `ε`). This file
supplies that expansion with an explicit constant and the resulting decision for frame
monodromies and for the cores of `BlockAveraging`.

* `frame_blocks_three`: with `F̄ = (1/T)∫₀ᵀ F`, `N₂ = Boundary.secondTerm F T`,
  `N₃ = ThirdOrder.thirdTerm F T`, for `0 < ε ≤ 1`
  `P = −(I + εT F̄₁₁ + ε² (N₂)₁₁ + ε³ (N₃)₁₁) + O(ε⁴)`, `Q = −εT F̄₁₂ − ε² (N₂)₁₂ + O(ε³)`,
  `R = εT E F̄₂₁ + ε² E (N₂)₂₁ + O(ε³)`, `S = E + εT E F̄₂₂ + O(ε²)`, all with the constant
  `(1 + ‖E‖)(‖N₂‖ + ‖N₃‖ + (M_F T)⁴ ‖I‖ e^{M_F T})` (`ThirdOrder.monodromy_expansion_three`).
* `frame_boundary_third`: on `det F̄₁₁ = 0 > tr F̄₁₁` and `mixedDet(F̄₁₁, effSecond F T E) = 0`
  the sign of `frameThird F T E = det N_eff + T mixedDet(F̄₁₁, N_eff3)`,
  `N_eff3 = effThirdFrame F T E` (`BlockDecoupling.effThird` of the frame blocks), decides.
* `averagingB_boundary_third`: the same for the first-order-shifted cores
  `BlockAveraging.fullN s d ω A_s A₁ B 0 ε` (`monodromy_fullB_frame`: their monodromy is the frame
  monodromy of the standard form `BlockAveraging.Fzc`).

The quantity `frameThird` is a function of Picard integrals of the standard form and of
`E = e^{TA_s}`; its evaluation in closed form, free of `e^{TA_s}`, is the separate criterion of
`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` (`core_third_order`, by the harmonic
recursion); the two agree, `frameThird = T² thirdK` on the boundary, with a closed form off it
(`ThirdOrderIdentification.frameThird_eq_thirdK`, `frameThird_closed_form`,
`theorem/ParametricResonance/ThirdOrderIdentification.lean`). Every further order:
`theorem/ParametricResonance/BlockAllOrders.lean` (`frame_all_orders`, `frameKappa`).

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm, `F`
  continuous and bounded, `T > 0`, `ρ(E) < 1` for the complexified `E`; statements for all
  sufficiently small `ε > 0`.
* Cores: `BlockAveraging.fullN s d ω A_s A₁ B 0 ε`, `ω > 0`, `T = 2π/ω`, on the first-order
  boundary with positive first-order damping and `mixedDet(M, N_eff) = 0`.
* Generic mathematics; no model family.

Source: the wave-9 question of this library (the next order on the degenerate boundary left by
`BlockBoundary.averagingB_boundary` and `theorem/ParametricResonance/BlockCoreClosedForm.lean`);
`BlockDecoupling.block_boundary_third`, `BlockDecoupling.effThird`
(`theorem/ParametricResonance/BlockDecoupling.lean`), `ThirdOrder.monodromy_expansion_three`
(`theorem/ParametricResonance/ThirdOrderBoundary.lean`), `BlockBoundary.frame_blocks_two`,
`BlockAveraging.transition_fullN`.

Results.
* `frame_blocks_three` — the frame monodromy to third order with explicit constant.
* `effThirdFrame`, `frameThird`, `frame_boundary_third` — the third-order decision of a frame
  monodromy.
* `monodromy_fullB_frame`, `averagingB_boundary_third` — the cores of `BlockAveraging`.

Corrections.
None: an extension (the case `mixedDet(M, N_eff) = 0` of `BlockBoundary.averagingB_boundary`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockThirdOrder

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet secondTerm)
open ThirdOrder (thirdTerm)

section Frame

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 1000000 in
/-- **A frame monodromy to third order.** If the monodromy is `diag(−I, E) · Φ_z(T)` with `Φ_z`
the transition matrix of `ż = εF(t) z` (`F` continuous, `‖F(t)‖ ≤ M_F`), then for `0 < ε ≤ 1`
its blocks are `P = −(I + εT F̄₁₁ + ε² (N₂)₁₁ + ε³ (N₃)₁₁) + O(ε⁴)`,
`Q = −εT F̄₁₂ − ε² (N₂)₁₂ + O(ε³)`, `R = εT E F̄₂₁ + ε² E (N₂)₂₁ + O(ε³)`,
`S = E + εT E F̄₂₂ + O(ε²)` (`F̄ = (1/T)∫₀ᵀ F`, `N₂`, `N₃` the second and third Picard terms
`Boundary.secondTerm`, `ThirdOrder.thirdTerm`), with the explicit constant
`C = (1 + ‖E‖)(‖N₂‖ + ‖N₃‖ + (M_F T)⁴ ‖I‖ e^{M_F T})` (`ThirdOrder.monodromy_expansion_three`). -/
@[tmio T, powerlib_foundation] theorem frame_blocks_three
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T : ℝ} (hT : 0 < T) (hF : Continuous F) {MF : ℝ}
    (hM0 : 0 ≤ MF) (hM : ∀ t, ‖F t‖ ≤ MF) (E : Matrix Y Y ℝ) :
    ∀ ε, 0 < ε → ε ≤ 1 →
      ‖-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁ + 1 +
          (ε * T) • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ +
          ε ^ 2 • (secondTerm F T).toBlocks₁₁ + ε ^ 3 • (thirdTerm F T).toBlocks₁₁‖ ≤
        (1 + ‖E‖) * (‖secondTerm F T‖ + ‖thirdTerm F T‖ + MF * T * (MF * T * (MF * T *
          (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))))) * ε ^ 4 ∧
      ‖-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂ -
          ε • (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂)) -
          ε ^ 2 • (-(secondTerm F T).toBlocks₁₂)‖ ≤
        (1 + ‖E‖) * (‖secondTerm F T‖ + ‖thirdTerm F T‖ + MF * T * (MF * T * (MF * T *
          (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))))) * ε ^ 3 ∧
      ‖E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁ -
          ε • (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁)) -
          ε ^ 2 • (E * (secondTerm F T).toBlocks₂₁)‖ ≤
        (1 + ‖E‖) * (‖secondTerm F T‖ + ‖thirdTerm F T‖ + MF * T * (MF * T * (MF * T *
          (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))))) * ε ^ 3 ∧
      ‖E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂ - E -
          ε • (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂))‖ ≤
        (1 + ‖E‖) * (‖secondTerm F T‖ + ‖thirdTerm F T‖ + MF * T * (MF * T * (MF * T *
          (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))))) * ε ^ 2 := by
  intro ε hε hε1
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFbar
  have havg : ∫ t in (0 : ℝ)..T, F t = T • Fbar := by
    rw [hFbar, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  set N₂ := secondTerm F T with hN₂
  set N₃ := thirdTerm F T with hN₃
  set K := MF * T * (MF * T * (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
    Real.exp (MF * T))))) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set e := ‖E‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  set C := (1 + e) * (‖N₂‖ + ‖N₃‖ + K) with hC
  have hX0 : 0 ≤ ‖N₂‖ + ‖N₃‖ + K := by positivity
  have hCa : ‖N₂‖ + ‖N₃‖ + K ≤ C := by
    rw [hC]; exact le_mul_of_one_le_left hX0 (by linarith)
  have hCb : e * (‖N₂‖ + ‖N₃‖ + K) ≤ C := by
    rw [hC]; exact mul_le_mul_of_nonneg_right (by linarith) hX0
  have hexp := ThirdOrder.monodromy_expansion_three hF hM hM0 hT.le havg hε.le hε1
  set Φz := Periodic.monodromy (fun t => ε • F t) T 0 with hΦz
  set R4 := Φz - 1 - (ε * T) • Fbar - ε ^ 2 • N₂ - ε ^ 3 • N₃ with hR4
  have hR4n : ‖R4‖ ≤ K * ε ^ 4 := by
    calc ‖R4‖ ≤ ε ^ 4 * K := hexp
      _ = K * ε ^ 4 := by ring
  have hΦzR : Φz = 1 + (ε * T) • Fbar + ε ^ 2 • N₂ + ε ^ 3 • N₃ + R4 := by rw [hR4]; abel
  obtain ⟨b11, b12, b21, b22⟩ := BlockAveraging.norm_toBlocks_le R4
  obtain ⟨n11, n12, n21, n22⟩ := BlockAveraging.norm_toBlocks_le N₂
  obtain ⟨m11, m12, m21, m22⟩ := BlockAveraging.norm_toBlocks_le N₃
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hε43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε32 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have h12 : Φz.toBlocks₁₂ = (ε * T) • Fbar.toBlocks₁₂ + ε ^ 2 • N₂.toBlocks₁₂ +
      ε ^ 3 • N₃.toBlocks₁₂ + R4.toBlocks₁₂ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₁₂]
  have h21 : Φz.toBlocks₂₁ = (ε * T) • Fbar.toBlocks₂₁ + ε ^ 2 • N₂.toBlocks₂₁ +
      ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₁]
  have h22 : Φz.toBlocks₂₂ = 1 + ((ε * T) • Fbar.toBlocks₂₂ + ε ^ 2 • N₂.toBlocks₂₂ +
      ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂) := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply, add_assoc]
  have h11 : -Φz.toBlocks₁₁ + 1 + (ε * T) • Fbar.toBlocks₁₁ + ε ^ 2 • N₂.toBlocks₁₁ +
      ε ^ 3 • N₃.toBlocks₁₁ = -R4.toBlocks₁₁ := by
    rw [hΦzR]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]; ring
  -- the common bound of the two `O(ε³)` coupling remainders
  have hcoup : ∀ (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ → ℝ),
      X N₃ ≤ ‖N₃‖ → X R4 ≤ ‖R4‖ → ε ^ 3 * X N₃ + X R4 ≤ (‖N₂‖ + ‖N₃‖ + K) * ε ^ 3 := by
    intro X h1 h2
    have h3 : ε ^ 3 * X N₃ ≤ ε ^ 3 * ‖N₃‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : ‖R4‖ ≤ K * ε ^ 3 := hR4n.trans (mul_le_mul_of_nonneg_left hε43 hK0)
    nlinarith [norm_nonneg N₂, pow_pos hε 3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h11, norm_neg]
    refine b11.trans (hR4n.trans ?_)
    exact mul_le_mul_of_nonneg_right (hCa.trans' (by linarith [norm_nonneg N₂, norm_nonneg N₃]))
      (by positivity)
  · have e' : -Φz.toBlocks₁₂ - ε • -(T • Fbar.toBlocks₁₂) - ε ^ 2 • -N₂.toBlocks₁₂ =
        -(ε ^ 3 • N₃.toBlocks₁₂ + R4.toBlocks₁₂) := by
      rw [h12, smul_neg, smul_neg, smul_smul]; abel
    rw [e', norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := hcoup (fun X => ‖X.toBlocks₁₂‖) m12 b12
    exact this.trans (mul_le_mul_of_nonneg_right hCa (by positivity))
  · have e' : E * Φz.toBlocks₂₁ - ε • (T • (E * Fbar.toBlocks₂₁)) - ε ^ 2 • (E * N₂.toBlocks₂₁) =
        E * (ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁) := by
      rw [h21]
      simp only [Matrix.mul_add, Matrix.mul_smul, smul_smul]
      abel
    rw [e']
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁‖ ≤ (‖N₂‖ + ‖N₃‖ + K) * ε ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hcoup (fun X => ‖X.toBlocks₂₁‖) m21 b21
    calc ‖E‖ * ‖ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁‖ ≤ e * ((‖N₂‖ + ‖N₃‖ + K) * ε ^ 3) :=
          mul_le_mul_of_nonneg_left h he0
      _ = (e * (‖N₂‖ + ‖N₃‖ + K)) * ε ^ 3 := by ring
      _ ≤ C * ε ^ 3 := mul_le_mul_of_nonneg_right hCb (by positivity)
  · have e' : E * Φz.toBlocks₂₂ - E - ε • (T • (E * Fbar.toBlocks₂₂)) =
        E * (ε ^ 2 • N₂.toBlocks₂₂ + ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂) := by
      rw [h22]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      abel
    rw [e']
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖ε ^ 2 • N₂.toBlocks₂₂ + ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂‖ ≤
        (‖N₂‖ + ‖N₃‖ + K) * ε ^ 2 := by
      refine norm_add₃_le.trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      have h1 : ε ^ 2 * ‖N₂.toBlocks₂₂‖ ≤ ε ^ 2 * ‖N₂‖ :=
        mul_le_mul_of_nonneg_left n22 (by positivity)
      have h2 : ε ^ 3 * ‖N₃.toBlocks₂₂‖ ≤ ε ^ 2 * ‖N₃‖ :=
        (mul_le_mul_of_nonneg_left m22 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hε32 (norm_nonneg _))
      have h3 : ‖R4.toBlocks₂₂‖ ≤ K * ε ^ 2 := b22.trans (hR4n.trans
        (mul_le_mul_of_nonneg_left (hε43.trans hε32) hK0))
      linarith
    calc ‖E‖ * ‖ε ^ 2 • N₂.toBlocks₂₂ + ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂‖ ≤
          e * ((‖N₂‖ + ‖N₃‖ + K) * ε ^ 2) := mul_le_mul_of_nonneg_left h he0
      _ = e * (‖N₂‖ + ‖N₃‖ + K) * ε ^ 2 := by ring
      _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hCb (by positivity)

/-- The third-order effective matrix of a frame monodromy `diag(−I, E) Φ_z(T)`:
`BlockDecoupling.effThird` with the blocks of `frame_blocks_three`, `M = F̄₁₁`, `N₃ = (N₃)₁₁`,
`Q₁ = −T F̄₁₂`, `Q₂ = −(N₂)₁₂`, `R₁ = T E F̄₂₁`, `R₂ = E (N₂)₂₁`, `S₁ = T E F̄₂₂`. -/
def effThirdFrame (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  BlockDecoupling.effThird T (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (thirdTerm F T).toBlocks₁₁
    (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂)) (-(secondTerm F T).toBlocks₁₂)
    (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁)) (E * (secondTerm F T).toBlocks₂₁) E
    (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂))

/-- The decisive third-order quantity of a frame monodromy,
`K_eff = det N_eff + T mixedDet(F̄₁₁, N_eff3)` with `N_eff = BlockBoundary.effSecond F T E` and
`N_eff3 = effThirdFrame F T E`. -/
def frameThird (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) : ℝ :=
  (BlockBoundary.effSecond F T E).det +
    T * mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (effThirdFrame F T E)

/-- **The boundary of a frame monodromy at third order.** If, for `0 < ε ≤ 1`, the monodromy of
a system is `diag(−I, E) Φ_z(T)` with `Φ_z` the transition matrix of `ż = εF(t)z` (`F` continuous,
bounded, `T > 0`), `ρ(E) < 1`, the critical block of the mean lies on the first-order boundary
(`det F̄₁₁ = 0 > tr F̄₁₁`) and the second-order quantity vanishes,
`mixedDet(F̄₁₁, effSecond F T E) = 0`, then `frameThird F T E > 0` gives all multipliers inside the
unit circle and `< 0` a multiplier outside, for all small `ε > 0`
(`BlockDecoupling.block_boundary_third` with the blocks of `frame_blocks_three`). -/
@[tmio T, powerlib_foundation] theorem frame_boundary_third
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T : ℝ} (hT : 0 < T) (hF : Continuous F)
    {MF : ℝ} (hM0 : 0 ≤ MF) (hM : ∀ t, ‖F t‖ ≤ MF) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace < 0)
    (hmix : mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (BlockBoundary.effSecond F T E) =
      0) :
    (0 < frameThird F T E →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (frameThird F T E < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ ρ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map
          (algebraMap ℝ ℂ)), 1 < ‖ρ‖) := by
  have hblk := frame_blocks_three (E := E) hT hF hM0 hM
  set C := (1 + ‖E‖) * (‖secondTerm F T‖ + ‖thirdTerm F T‖ + MF * T * (MF * T * (MF * T *
    (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T))))))
  have hC : 0 ≤ C := by positivity
  have h := BlockDecoupling.block_boundary_third (N₃ := (thirdTerm F T).toBlocks₁₁)
    (Q₂ := -(secondTerm F T).toBlocks₁₂) (R₂ := E * (secondTerm F T).toBlocks₂₁)
    (S₁ := T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂)) hT hρ hdet htr hmix hC
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · filter_upwards [h.1 hK, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
    obtain ⟨hP, hQ, hR, hS⟩ := hblk ε hε0 hε1.le
    rw [hmono ε hε0 hε1.le]
    exact hε _ _ _ _ hP hQ hR hS
  · filter_upwards [h.2 hK, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
    obtain ⟨hP, hQ, hR, hS⟩ := hblk ε hε0 hε1.le
    rw [hmono ε hε0 hε1.le]
    exact hε _ _ _ _ hP hQ hR hS

@[tmio T, powerlib_foundation] private theorem psi_period' {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) :
    BlockAveraging.Psi ω As (2 * Real.pi / ω) =
      fromBlocks (-1) 0 0 (BlockAveraging.expS As (2 * Real.pi / ω)) := by
  have h : ω * (2 * Real.pi / ω) / 2 = Real.pi := by field_simp
  rw [BlockAveraging.Psi, h]
  congr 1
  simp [Transform.rot_eq_cos_add_sin_J]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem psi_mul_blocks' (E : Matrix Y Y ℝ)
    (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fromBlocks (-1) 0 0 E * Φ = fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁)
      (E * Φ.toBlocks₂₂) := by
  rw [← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

/-- **The monodromy of a first-order-shifted core in its frame**:
`Φ = diag(−I, e^{TA_s}) Φ_z(T)`, `Φ_z` the transition matrix of `ż = ε F_z(t) z` with the clamped
standard form `BlockAveraging.Fzc` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem monodromy_fullB_frame (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • BlockAveraging.Fzc s d ω (2 * Real.pi / ω)
          As A B t) (2 * Real.pi / ω) 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B t)
          (2 * Real.pi / ω) 0).toBlocks₁₂)
        (BlockAveraging.expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t => ε •
          BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B t) (2 * Real.pi / ω) 0).toBlocks₂₁)
        (BlockAveraging.expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t => ε •
          BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B t) (2 * Real.pi / ω)
          0).toBlocks₂₂) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  rw [Periodic.monodromy, zero_add, BlockAveraging.transition_fullN s d ω hT.le As A B 0 ε
      continuous_const]
  simp only [BlockAveraging.Gzc_zero, smul_zero, add_zero]
  rw [psi_period' hω, psi_mul_blocks', Periodic.monodromy, zero_add]

/-- **The `n`-state core with a first-order shift, on its boundary at third order.** For
`BlockAveraging.fullN s d ω A_s A₁ B 0 ε` on the first-order boundary
`(s − a)² + (d − b)² = |g/2|²`, `s − a > 0` (`a + jb` the first-order shift of `B`,
`g = u (A₁)₁₁ r̄`) where the second-order quantity vanishes,
`mixedDet(M, N_eff) = 0` (`M = slowFlowMatrix (s − a) (d − b) (g/2)`,
`N_eff = BlockBoundary.effSecond` of the standard form `BlockAveraging.Fzc`), the sign of
`K_eff = frameThird F_z T e^{TA_s}` decides: `K_eff > 0` puts every Floquet multiplier inside the
unit circle, `K_eff < 0` gives Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem averagingB_boundary_third {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (hs : 0 < s - BlockAveraging.shiftRe B)
    (hb : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hmix : mixedDet (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
        (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2))
      (BlockBoundary.effSecond (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) = 0) :
    (0 < frameThird (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (frameThird (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
          (BlockAveraging.expS As (2 * Real.pi / ω)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, hM0, hM⟩ := BlockAveraging.exists_bound_Fzc s d ω hT.le As A B
  have hF11 := BlockAveraging.average_toBlocks₁₁ s d hω As A B
  have hdet : (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
      (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, ← hb]; ring
  have htr : (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
      (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).trace < 0 := by
    rw [trace_slowFlowMatrix]; linarith
  rw [← hF11] at hdet htr hmix
  exact frame_boundary_third hT (BlockAveraging.continuous_Fzc s d ω _ As A B) hM0 hM hρ
    (fun ε _ _ => monodromy_fullB_frame s d hω As A B ε) hdet htr hmix

end Frame

end powerlib.ParametricResonance.BlockThirdOrder
