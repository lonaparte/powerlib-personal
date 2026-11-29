import theorem.ParametricResonance.BlockThirdOrder
import theorem.ParametricResonance.BlockRemainderSecond

/-! # Block monodromies with second- and third-order data: the expansion to third order

`theorem/ParametricResonance/BlockThirdOrder.lean` expands a frame monodromy
`diag(−I, E) Φ_z(T)` to third order when `Φ_z` is the transition matrix of `ż = εF(t) z`. The
variational equation along a forced orbit is not of that shape: its coefficient matrix has the
orders `ε`, `ε²`, `ε³` and a remainder (`theorem/ParametricResonance/ForcedOrbitThirdOrder.lean`).
This file supplies the expansion and the third-order decision for the standard form
`ż = (εF + ε²G + ε³H + ε⁴W_ε) z`, for the `n`-state cores with an expanded remainder and in
physical coordinates.

* Expansion (`monodromy_expansion_third`): for continuous `F`, `G`, `H`, `W` bounded by `M_F`,
  `M_G`, `M_H`, `M_W` and `0 ≤ ε ≤ 1`,
  `Φ(T) = I + ε∫₀ᵀF + ε²(N₂(F) + ∫₀ᵀG) + ε³(N₃(F) + N₁₁(F, G) + ∫₀ᵀH) + R` with
  `‖R‖ ≤ ε⁴ expansionConst M_F M_G M_H M_W T`; `N₂`, `N₃` the Picard terms
  (`Boundary.secondTerm`, `ThirdOrder.thirdTerm`) and `N₁₁(F, G) = ∫₀ᵀ (F(r)∫₀ʳG + G(r)∫₀ʳF) dr`
  the mixed second Picard term (`mixTerm`). The proof applies
  `ThirdOrder.norm_transition_sub_third_le` to the full coefficient matrix and expands its Picard
  terms (`secondTerm_add_smul`, `mixTerm_add_smul`, `norm_thirdTerm_add_sub_le`).
* Blocks (`frame_blocks_of_expansion_three`, `frame_blocks_third`): with `N = N₂(F) + ∫₀ᵀG`,
  `N₃' = N₃(F) + N₁₁(F, G) + ∫₀ᵀH`, `F̄ = (1/T)∫₀ᵀF`, the blocks of `diag(−I, E) Φ_z(T)` are
  `P = −(I + εT F̄₁₁ + ε² N₁₁ + ε³ (N₃')₁₁) + O(ε⁴)`, `Q = −εT F̄₁₂ − ε² N₁₂ + O(ε³)`,
  `R = εT E F̄₂₁ + ε² E N₂₁ + O(ε³)`, `S = E + εT E F̄₂₂ + O(ε²)`, all with the constant
  `(1 + ‖E‖)(‖N‖ + ‖N₃'‖ + expansionConst M_F M_G M_H M_W T)`.
* Decision (`frame_boundary_thirdR`): on `det F̄₁₁ = 0 > tr F̄₁₁` and
  `mixedDet(F̄₁₁, effSecond F T E + (∫₀ᵀG)₁₁) = 0` (the second-order quantity of
  `RemainderSecond.frame_boundary_second` void) the sign of `frameThirdR F G H T E =
  det N_eff + T mixedDet(F̄₁₁, effThirdR F G H T E)` decides (`BlockDecoupling.block_boundary_third`
  with these blocks): positive, every multiplier inside the unit circle; negative, a multiplier
  outside, for all small `ε > 0`. For `G = H = 0` the quantity is that of
  `BlockThirdOrder.frameThird` (`N₁₁(F, 0) = 0`).
* Cores (`averagingR3_boundary_third`): `BlockAveraging.fullR s d ω A_s A₁ B R` with
  `R ε t = R₂(t) + ε R₃(t) + ε² R₄,ε(t)`; the standard form is `ε F_z + ε² Ψ⁻¹R₂Ψ + ε³ Ψ⁻¹R₃Ψ +
  ε⁴ Ψ⁻¹R₄Ψ` (`RemainderSecond.frameConj`). Physical coordinates (`physicalR3_boundary_third`,
  `physThird`): the variational matrix `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R₂ + ε³R₃ + ε⁴R₄,ε`
  (`BlockAveraging.physJR`) with real modal coordinates.

Scope.
* Generic expansions: matrices on a finite index type with the operator `L∞` norm; continuous
  bounded `F`, `G`, `H`, `W`, `0 ≤ ε ≤ 1`; constants explicit in the bounds and `T`.
* Block statements: real matrices on `Fin 2 ⊕ Y` (`Y` finite); the monodromy written as
  `diag(−I, E) Φ_z(T)`, `ρ(E) < 1` for the complexified `E`, `T > 0`, the critical block of the
  mean on the first-order boundary `det F̄₁₁ = 0 > tr F̄₁₁` with vanishing second-order quantity;
  `W_ε` continuous and bounded uniformly for `0 < ε ≤ ε₁`; statements for all sufficiently
  small `ε > 0`.
* Cores and physical coordinates: `ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`, the first-order
  boundary `(s − a)² + (d − b)² = |g/2|²`, `s − a > 0` (physical: `|λ₁| = |g/2|`, `Re λ₁ < 0`);
  `R₂`, `R₃` continuous, `R₄,ε` continuous and bounded uniformly in small `ε`.
* Not covered: a closed form of `frameThirdR` free of `e^{TA_s}` with a stable block (for
  `G = H = 0` and the cores of `BlockAveraging` the harmonic criterion of
  `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` decides the same multipliers; for
  two states the averaged form is `theorem/ParametricResonance/TwoStateThirdOrder.lean`); points
  where `frameThirdR` vanishes as well are decided at every order for power series in `ε` in
  `theorem/ParametricResonance/ForcedOrbitAllOrders.lean`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ForcedOrbitCriticalMultipliers.lean`
(Scope: "`Δ = 0` (next order: the generic block criterion is
`BlockDecoupling.block_boundary_third`; the third-order block expansions of these monodromies are
not derived)"); the small-parameter (Picard–Dyson) expansion of the monodromy
(Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*);
`ThirdOrder.norm_transition_sub_third_le`, `RemainderSecond.norm_secondTerm_add_sub_le`,
`BlockThirdOrder.frame_blocks_three`, `BlockDecoupling.block_boundary_third`,
`BlockAveraging.transition_fullR`, `RemainderSecond.averagingR2_boundary`,
`RemainderSecond.physicalR2_boundary`.

Results.
* `mixTerm`, `secondTerm_add_smul`, `mixTerm_add_smul`, `norm_secondTerm_le`, `norm_mixTerm_le`,
  `norm_thirdTerm_add_sub_le`, `expansionConst`, `expansionConst_nonneg`,
  `monodromy_expansion_third` — the expansion.
* `frame_blocks_of_expansion_three`, `frame_blocks_third` — the blocks with explicit constants.
* `secondData`, `thirdData`, `effThirdR`, `frameThirdR`, `secondData_eff`,
  `frameThirdR_of_isEmpty`, `frame_boundary_thirdR` — the third-order decision of a frame
  monodromy with second- and third-order data (two states: `frameThirdR_of_isEmpty`).
* `monodromy_fullR_frame3`, `averagingR3_boundary_third` — the `n`-state core with an expanded
  remainder; `physThird`, `physical_monodromy_frame3`, `physicalR3_boundary_third` — physical
  coordinates.

Corrections.
None: an extension (the case `mixedDet = 0` of `RemainderSecond.frame_boundary_second`,
`RemainderSecond.averagingR2_boundary` and `RemainderSecond.physicalR2_boundary`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.RemainderThird

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator Interval
open Boundary (mixedDet secondTerm)
open ThirdOrder (thirdTerm)

/-! ## The monodromy of `ż = (εF + ε²G + ε³H + ε⁴W) z` to third order -/

section Expansion

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The mixed second Picard term over `[0, t]`: `N₁₁(F, G) = ∫₀ᵗ (F(r) ∫₀ʳ G + G(r) ∫₀ʳ F) dr`,
the coefficient of `ε` in `N₂(F + εG)`. -/
def mixTerm (F G : ℝ → Matrix X X ℝ) (t : ℝ) : Matrix X X ℝ :=
  ∫ r in (0 : ℝ)..t, (F r * (∫ u in (0 : ℝ)..r, G u) + G r * ∫ u in (0 : ℝ)..r, F u)

@[tmio T, powerlib_foundation] private theorem norm_primitive_le' {F : ℝ → Matrix X X ℝ}
    {MF r : ℝ} (hMF : ∀ t, ‖F t‖ ≤ MF) (hr : 0 ≤ r) : ‖∫ u in (0 : ℝ)..r, F u‖ ≤ MF * r := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
    (fun t _ => hMF t)
  rwa [sub_zero, abs_of_nonneg hr] at h

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem continuous_primitive' {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) : Continuous (fun r => ∫ u in (0 : ℝ)..r, F u) :=
  intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable a b) 0

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem integral_add_smul' {F V : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hV : Continuous V) (ε r : ℝ) :
    (∫ u in (0 : ℝ)..r, (F u + ε • V u)) =
      (∫ u in (0 : ℝ)..r, F u) + ε • ∫ u in (0 : ℝ)..r, V u := by
  rw [intervalIntegral.integral_add (f := F) (g := fun u => ε • V u) (hF.intervalIntegrable 0 r)
    ((hV.const_smul ε).intervalIntegrable 0 r), intervalIntegral.integral_smul]

omit [DecidableEq X] in
/-- `N₂(F + εV) = N₂(F) + ε N₁₁(F, V) + ε² N₂(V)`. -/
@[tmio T, powerlib_foundation] theorem secondTerm_add_smul {F V : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hV : Continuous V) (ε t : ℝ) :
    secondTerm (fun s => F s + ε • V s) t =
      secondTerm F t + ε • mixTerm F V t + ε ^ 2 • secondTerm V t := by
  have hpt : ∀ r, (F r + ε • V r) * (∫ u in (0 : ℝ)..r, (F u + ε • V u)) =
      F r * (∫ u in (0 : ℝ)..r, F u) +
        ε • (F r * (∫ u in (0 : ℝ)..r, V u) + V r * ∫ u in (0 : ℝ)..r, F u) +
        ε ^ 2 • (V r * ∫ u in (0 : ℝ)..r, V u) := fun r => by
    rw [integral_add_smul' hF hV]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c1 : Continuous (fun r => F r * ∫ u in (0 : ℝ)..r, F u) :=
    hF.mul (continuous_primitive' hF)
  have c2 : Continuous (fun r => F r * (∫ u in (0 : ℝ)..r, V u) + V r * ∫ u in (0 : ℝ)..r, F u) :=
    (hF.mul (continuous_primitive' hV)).add (hV.mul (continuous_primitive' hF))
  have c3 : Continuous (fun r => V r * ∫ u in (0 : ℝ)..r, V u) :=
    hV.mul (continuous_primitive' hV)
  simp only [secondTerm, mixTerm]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      (f := fun r => F r * (∫ u in (0 : ℝ)..r, F u) +
        ε • (F r * (∫ u in (0 : ℝ)..r, V u) + V r * ∫ u in (0 : ℝ)..r, F u))
      (g := fun r => ε ^ 2 • (V r * ∫ u in (0 : ℝ)..r, V u))
      ((c1.add (c2.const_smul ε)).intervalIntegrable 0 t)
      ((c3.const_smul (ε ^ 2)).intervalIntegrable 0 t),
    intervalIntegral.integral_add (f := fun r => F r * ∫ u in (0 : ℝ)..r, F u)
      (g := fun r => ε • (F r * (∫ u in (0 : ℝ)..r, V u) + V r * ∫ u in (0 : ℝ)..r, F u))
      (c1.intervalIntegrable 0 t) ((c2.const_smul ε).intervalIntegrable 0 t),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]

omit [DecidableEq X] in
/-- `N₁₁(F, G + εU) = N₁₁(F, G) + ε N₁₁(F, U)`. -/
@[tmio T, powerlib_foundation] theorem mixTerm_add_smul {F G U : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (hU : Continuous U) (ε t : ℝ) :
    mixTerm F (fun s => G s + ε • U s) t = mixTerm F G t + ε • mixTerm F U t := by
  have hpt : ∀ r, F r * (∫ u in (0 : ℝ)..r, (G u + ε • U u)) + (G r + ε • U r) *
      ∫ u in (0 : ℝ)..r, F u =
      (F r * (∫ u in (0 : ℝ)..r, G u) + G r * ∫ u in (0 : ℝ)..r, F u) +
        ε • (F r * (∫ u in (0 : ℝ)..r, U u) + U r * ∫ u in (0 : ℝ)..r, F u) := fun r => by
    rw [integral_add_smul' hG hU]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c1 : Continuous (fun r => F r * (∫ u in (0 : ℝ)..r, G u) + G r * ∫ u in (0 : ℝ)..r, F u) :=
    (hF.mul (continuous_primitive' hG)).add (hG.mul (continuous_primitive' hF))
  have c2 : Continuous (fun r => F r * (∫ u in (0 : ℝ)..r, U u) + U r * ∫ u in (0 : ℝ)..r, F u) :=
    (hF.mul (continuous_primitive' hU)).add (hU.mul (continuous_primitive' hF))
  simp only [mixTerm]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      (f := fun r => F r * (∫ u in (0 : ℝ)..r, G u) + G r * ∫ u in (0 : ℝ)..r, F u)
      (g := fun r => ε • (F r * (∫ u in (0 : ℝ)..r, U u) + U r * ∫ u in (0 : ℝ)..r, F u))
      (c1.intervalIntegrable 0 t) ((c2.const_smul ε).intervalIntegrable 0 t),
    intervalIntegral.integral_smul]

/-- `‖N₂(V)(t)‖ ≤ M_V (M_V t) t`. -/
@[tmio T, powerlib_foundation] theorem norm_secondTerm_le {V : ℝ → Matrix X X ℝ} {MV t : ℝ}
    (hMV : ∀ s, ‖V s‖ ≤ MV) (hMV0 : 0 ≤ MV) (ht : 0 ≤ t) :
    ‖secondTerm V t‖ ≤ MV * (MV * t) * t := by
  have hb : ∀ r ∈ Ι (0 : ℝ) t, ‖V r * ∫ u in (0 : ℝ)..r, V u‖ ≤ MV * (MV * t) := by
    intro r hr
    rw [Set.uIoc_of_le ht] at hr
    refine (norm_mul_le _ _).trans (mul_le_mul (hMV r) ((norm_primitive_le' hMV hr.1.le).trans
      (mul_le_mul_of_nonneg_left hr.2 hMV0)) (norm_nonneg _) hMV0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht] at h
  exact h

/-- `‖N₁₁(F, U)(t)‖ ≤ (M_F (M_U t) + M_U (M_F t)) t`. -/
@[tmio T, powerlib_foundation] theorem norm_mixTerm_le {F U : ℝ → Matrix X X ℝ} {MF MU t : ℝ}
    (hMF : ∀ s, ‖F s‖ ≤ MF) (hMU : ∀ s, ‖U s‖ ≤ MU) (hMF0 : 0 ≤ MF) (hMU0 : 0 ≤ MU)
    (ht : 0 ≤ t) : ‖mixTerm F U t‖ ≤ (MF * (MU * t) + MU * (MF * t)) * t := by
  have hb : ∀ r ∈ Ι (0 : ℝ) t,
      ‖F r * (∫ u in (0 : ℝ)..r, U u) + U r * ∫ u in (0 : ℝ)..r, F u‖ ≤
        MF * (MU * t) + MU * (MF * t) := by
    intro r hr
    rw [Set.uIoc_of_le ht] at hr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (hMF r) ((norm_primitive_le' hMU hr.1.le).trans
        (mul_le_mul_of_nonneg_left hr.2 hMU0)) (norm_nonneg _) hMF0)
    · exact (norm_mul_le _ _).trans (mul_le_mul (hMU r) ((norm_primitive_le' hMF hr.1.le).trans
        (mul_le_mul_of_nonneg_left hr.2 hMF0)) (norm_nonneg _) hMU0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht] at h
  exact h

/-- `‖N₃(F + εV)(t) − N₃(F)(t)‖ ≤ ε t³ (M_V (M_F + M_V)² + M_F M_V (2M_F + M_V))` for
`0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_thirdTerm_add_sub_le {F V : ℝ → Matrix X X ℝ}
    {MF MV t ε : ℝ} (hF : Continuous F) (hV : Continuous V) (hMF : ∀ s, ‖F s‖ ≤ MF)
    (hMV : ∀ s, ‖V s‖ ≤ MV) (hMF0 : 0 ≤ MF) (hMV0 : 0 ≤ MV) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    ‖thirdTerm (fun s => F s + ε • V s) t - thirdTerm F t‖ ≤
      ε * (t * (t * (t * (MV * ((MF + MV) * (MF + MV)) + MF * (MV * (2 * MF + MV)))))) := by
  have hB : Continuous (fun s => F s + ε • V s) := hF.add (hV.const_smul ε)
  have hMB : ∀ s, ‖F s + ε • V s‖ ≤ MF + MV := fun s => by
    refine (norm_add_le _ _).trans (add_le_add (hMF s) ?_)
    rw [norm_smul, Real.norm_of_nonneg hε]
    calc ε * ‖V s‖ ≤ 1 * MV := mul_le_mul hε1 (hMV s) (norm_nonneg _) zero_le_one
      _ = MV := one_mul _
  have c1 : Continuous (fun r => (F r + ε • V r) * secondTerm (fun s => F s + ε • V s) r) :=
    hB.mul (ThirdOrder.continuous_secondTerm hB)
  have c0 : Continuous (fun r => F r * secondTerm F r) :=
    hF.mul (ThirdOrder.continuous_secondTerm hF)
  simp only [thirdTerm]
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable 0 t) (c0.intervalIntegrable 0 t)]
  have hb : ∀ r ∈ Ι (0 : ℝ) t,
      ‖(F r + ε • V r) * secondTerm (fun s => F s + ε • V s) r - F r * secondTerm F r‖ ≤
        ε * (t * (t * (MV * ((MF + MV) * (MF + MV)) + MF * (MV * (2 * MF + MV))))) := by
    intro r hr
    rw [Set.uIoc_of_le ht] at hr
    have hr0 : 0 ≤ r := hr.1.le
    have hrt : r ≤ t := hr.2
    have e : (F r + ε • V r) * secondTerm (fun s => F s + ε • V s) r - F r * secondTerm F r =
        ε • (V r * secondTerm (fun s => F s + ε • V s) r) +
          F r * (secondTerm (fun s => F s + ε • V s) r - secondTerm F r) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul]
      abel
    rw [e]
    have h2 := norm_secondTerm_le hMB (by positivity) hr0
    have h3 := RemainderSecond.norm_secondTerm_add_sub_le hF hV hMF hMV hMF0 hMV0 hr0 hε hε1
    have hrr : r * r ≤ t * t := mul_le_mul hrt hrt hr0 ht
    have b1 : ‖ε • (V r * secondTerm (fun s => F s + ε • V s) r)‖ ≤
        ε * (t * t * (MV * ((MF + MV) * (MF + MV)))) := by
      rw [norm_smul, Real.norm_of_nonneg hε]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hε
      calc ‖V r‖ * ‖secondTerm (fun s => F s + ε • V s) r‖ ≤
            MV * ((MF + MV) * ((MF + MV) * r) * r) :=
            mul_le_mul (hMV r) h2 (norm_nonneg _) hMV0
        _ = r * r * (MV * ((MF + MV) * (MF + MV))) := by ring
        _ ≤ t * t * (MV * ((MF + MV) * (MF + MV))) :=
            mul_le_mul_of_nonneg_right hrr (by positivity)
    have b2 : ‖F r * (secondTerm (fun s => F s + ε • V s) r - secondTerm F r)‖ ≤
        ε * (t * t * (MF * (MV * (2 * MF + MV)))) := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖F r‖ * ‖secondTerm (fun s => F s + ε • V s) r - secondTerm F r‖ ≤
            MF * (ε * (r * (r * (MV * (2 * MF + MV))))) :=
            mul_le_mul (hMF r) h3 (norm_nonneg _) hMF0
        _ = ε * (r * r * (MF * (MV * (2 * MF + MV)))) := by ring
        _ ≤ ε * (t * t * (MF * (MV * (2 * MF + MV)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrr (by positivity)) hε
    calc _ ≤ ε * (t * t * (MV * ((MF + MV) * (MF + MV)))) +
          ε * (t * t * (MF * (MV * (2 * MF + MV)))) := (norm_add_le _ _).trans (add_le_add b1 b2)
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht] at h
  calc _ ≤ ε * (t * (t * (MV * ((MF + MV) * (MF + MV)) + MF * (MV * (2 * MF + MV))))) * t := h
    _ = _ := by ring

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem secondTerm_smul' (F : ℝ → Matrix X X ℝ)
    (ε r : ℝ) : secondTerm (fun t => ε • F t) r = ε ^ 2 • secondTerm F r := by
  simp only [secondTerm]
  have : ∀ r : ℝ, (ε • F r) * ∫ u in (0 : ℝ)..r, ε • F u =
      (ε ^ 2) • (F r * ∫ u in (0 : ℝ)..r, F u) := fun r => by
    rw [intervalIntegral.integral_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  simp_rw [this]
  rw [intervalIntegral.integral_smul]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem thirdTerm_smul' (F : ℝ → Matrix X X ℝ)
    (ε t : ℝ) : thirdTerm (fun t => ε • F t) t = ε ^ 3 • thirdTerm F t := by
  simp only [thirdTerm]
  have : ∀ r : ℝ, (ε • F r) * secondTerm (fun t => ε • F t) r =
      (ε ^ 3) • (F r * secondTerm F r) := fun r => by
    rw [secondTerm_smul', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ring_nf
  simp_rw [this]
  rw [intervalIntegral.integral_smul]

/-- The constant of the third-order expansion (`monodromy_expansion_third`): with
`M_U = M_H + M_W`, `M_V = M_G + M_U`, `M = M_F + M_V`,
`(MT)⁴ ‖I‖ e^{MT} + M_W T + (M_F M_U T + M_U M_F T) T + M_V² T² +
T³ (M_V M² + M_F M_V (2M_F + M_V))`. -/
def expansionConst (X : Type*) [Fintype X] [DecidableEq X] (MF MG MH MW T : ℝ) : ℝ :=
  (MF + (MG + (MH + MW))) * T * ((MF + (MG + (MH + MW))) * T * ((MF + (MG + (MH + MW))) * T *
    ((MF + (MG + (MH + MW))) * T * (‖(1 : Matrix X X ℝ)‖ *
      Real.exp ((MF + (MG + (MH + MW))) * T))))) + MW * T +
  (MF * ((MH + MW) * T) + (MH + MW) * (MF * T)) * T +
  (MG + (MH + MW)) * ((MG + (MH + MW)) * T) * T +
  T * (T * (T * ((MG + (MH + MW)) * ((MF + (MG + (MH + MW))) * (MF + (MG + (MH + MW)))) +
    MF * ((MG + (MH + MW)) * (2 * MF + (MG + (MH + MW)))))))

@[tmio T, powerlib_foundation] theorem expansionConst_nonneg {MF MG MH MW T : ℝ} (hMF0 : 0 ≤ MF)
    (hMG0 : 0 ≤ MG) (hMH0 : 0 ≤ MH) (hMW0 : 0 ≤ MW) (hT : 0 ≤ T) :
    0 ≤ expansionConst X MF MG MH MW T := by
  unfold expansionConst; positivity

/-- **The third-order expansion of the monodromy of `ż = (εF + ε²G + ε³H + ε⁴W) z`.** For
continuous `F`, `G`, `H`, `W` bounded by `M_F`, `M_G`, `M_H`, `M_W` and `0 ≤ ε ≤ 1`:
`Φ(T) = I + ε∫₀ᵀF + ε²(N₂(F) + ∫₀ᵀG) + ε³(N₃(F) + N₁₁(F, G) + ∫₀ᵀH) + R`,
`‖R‖ ≤ ε⁴ expansionConst M_F M_G M_H M_W T` (`N₂ = Boundary.secondTerm`,
`N₃ = ThirdOrder.thirdTerm`, `N₁₁ = mixTerm`). The `O(ε²)` part enters at third order through its
mixed Picard term with `F`, the `O(ε³)` part only through its integral, and the `O(ε⁴)` part not
at all. -/
@[tmio T, powerlib_foundation] theorem monodromy_expansion_third {F G H W : ℝ → Matrix X X ℝ}
    {MF MG MH MW T ε : ℝ} (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hW : Continuous W) (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG)
    (hMH : ∀ t, ‖H t‖ ≤ MH) (hMW : ∀ t, ‖W t‖ ≤ MW) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hMH0 : 0 ≤ MH) (hMW0 : 0 ≤ MW) (hT : 0 ≤ T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W t) T 0 - 1 -
        ε • (∫ t in (0 : ℝ)..T, F t) - ε ^ 2 • (secondTerm F T + ∫ t in (0 : ℝ)..T, G t) -
        ε ^ 3 • (thirdTerm F T + mixTerm F G T + ∫ t in (0 : ℝ)..T, H t)‖ ≤
      ε ^ 4 * expansionConst X MF MG MH MW T := by
  set U : ℝ → Matrix X X ℝ := fun t => H t + ε • W t with hUd
  set V : ℝ → Matrix X X ℝ := fun t => G t + ε • U t with hVd
  set B : ℝ → Matrix X X ℝ := fun t => F t + ε • V t with hBd
  set MU := MH + MW with hMU
  set MV := MG + MU with hMV
  set M := MF + MV with hM
  have hsm : ∀ {a : ℝ → Matrix X X ℝ} {Ma : ℝ}, (∀ t, ‖a t‖ ≤ Ma) → ∀ t, ‖ε • a t‖ ≤ Ma :=
    fun {a Ma} ha t => by
      rw [norm_smul, Real.norm_of_nonneg hε]
      calc ε * ‖a t‖ ≤ 1 * Ma := mul_le_mul hε1 (ha t) (norm_nonneg _) zero_le_one
        _ = Ma := one_mul _
  have hUc : Continuous U := hH.add (hW.const_smul ε)
  have hVc : Continuous V := hG.add (hUc.const_smul ε)
  have hBc : Continuous B := hF.add (hVc.const_smul ε)
  have hMUb : ∀ t, ‖U t‖ ≤ MU := fun t => (norm_add_le _ _).trans (add_le_add (hMH t) (hsm hMW t))
  have hMVb : ∀ t, ‖V t‖ ≤ MV := fun t => (norm_add_le _ _).trans (add_le_add (hMG t) (hsm hMUb t))
  have hMBb : ∀ t, ‖B t‖ ≤ M := fun t => (norm_add_le _ _).trans (add_le_add (hMF t) (hsm hMVb t))
  have hMU0 : 0 ≤ MU := by positivity
  have hMV0 : 0 ≤ MV := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hA : (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W t) = fun t => ε • B t := by
    funext t
    simp only [hBd, hVd, hUd, smul_add, smul_smul]
    module
  rw [hA]
  have hAc : Continuous (fun t => ε • B t) := hBc.const_smul ε
  have hMε : ∀ t, ‖ε • B t‖ ≤ ε * M := fun t => by
    rw [norm_smul, Real.norm_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hMBb t) hε
  have h1 := ThirdOrder.norm_transition_sub_third_le hAc hMε (mul_nonneg hε hM0) hT
  have hint : ∫ t in (0 : ℝ)..T, ε • B t =
      ε • (∫ t in (0 : ℝ)..T, F t) + ε ^ 2 • (∫ t in (0 : ℝ)..T, G t) +
        ε ^ 3 • (∫ t in (0 : ℝ)..T, H t) + ε ^ 4 • ∫ t in (0 : ℝ)..T, W t := by
    rw [intervalIntegral.integral_smul, hBd, integral_add_smul' hF hVc, hVd,
      integral_add_smul' hG hUc, hUd, integral_add_smul' hH hW]
    simp only [smul_add, smul_smul]
    module
  have hsec : secondTerm (fun t => ε • B t) T =
      ε ^ 2 • secondTerm F T + ε ^ 3 • mixTerm F G T +
        ε ^ 4 • (mixTerm F U T + secondTerm V T) := by
    rw [secondTerm_smul', hBd, secondTerm_add_smul hF hVc, hVd, mixTerm_add_smul hF hG hUc]
    simp only [smul_add, smul_smul]
    module
  have hthird : thirdTerm (fun t => ε • B t) T = ε ^ 3 • thirdTerm F T +
      ε ^ 3 • (thirdTerm B T - thirdTerm F T) := by
    rw [thirdTerm_smul', ← smul_add]
    congr 1
    abel
  have hd := norm_thirdTerm_add_sub_le hF hVc hMF hMVb hMF0 hMV0 hT hε hε1
  have hWi : ‖∫ t in (0 : ℝ)..T, W t‖ ≤ MW * T := norm_primitive_le' hMW hT
  have hmix := norm_mixTerm_le hMF hMUb hMF0 hMU0 hT
  have hsV := norm_secondTerm_le hMVb hMV0 hT
  rw [Periodic.monodromy, zero_add]
  set Φ := Periodic.transition (fun t => ε • B t) T 0
  have e : Φ - 1 - ε • (∫ t in (0 : ℝ)..T, F t) -
      ε ^ 2 • (secondTerm F T + ∫ t in (0 : ℝ)..T, G t) -
      ε ^ 3 • (thirdTerm F T + mixTerm F G T + ∫ t in (0 : ℝ)..T, H t) =
      (Φ - 1 - (∫ t in (0 : ℝ)..T, ε • B t) - secondTerm (fun t => ε • B t) T -
        thirdTerm (fun t => ε • B t) T) + ε ^ 4 • (∫ t in (0 : ℝ)..T, W t) +
        ε ^ 4 • (mixTerm F U T + secondTerm V T) + ε ^ 3 • (thirdTerm B T - thirdTerm F T) := by
    rw [hint, hsec, hthird]
    simp only [smul_add]
    abel
  rw [e]
  have hexp : Real.exp (ε * M * T) ≤ Real.exp (M * T) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hM0 hT])
  have hn1 : 0 ≤ ‖(1 : Matrix X X ℝ)‖ := norm_nonneg _
  have hMT : 0 ≤ M * T := mul_nonneg hM0 hT
  have b1 : ε * M * T * (ε * M * T * (ε * M * T * (ε * M * T *
      (‖(1 : Matrix X X ℝ)‖ * Real.exp (ε * M * T))))) ≤
      ε ^ 4 * (M * T * (M * T * (M * T * (M * T *
        (‖(1 : Matrix X X ℝ)‖ * Real.exp (M * T)))))) := by
    calc ε * M * T * (ε * M * T * (ε * M * T * (ε * M * T *
          (‖(1 : Matrix X X ℝ)‖ * Real.exp (ε * M * T)))))
        = ε ^ 4 * (M * T * (M * T * (M * T * (M * T *
            (‖(1 : Matrix X X ℝ)‖ * Real.exp (ε * M * T)))))) := by ring
      _ ≤ _ := by gcongr
  have b2 : ‖ε ^ 4 • ∫ t in (0 : ℝ)..T, W t‖ ≤ ε ^ 4 * (MW * T) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hWi (by positivity)
  have b3 : ‖ε ^ 4 • (mixTerm F U T + secondTerm V T)‖ ≤
      ε ^ 4 * ((MF * (MU * T) + MU * (MF * T)) * T + MV * (MV * T) * T) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hmix hsV)) (by positivity)
  have b4 : ‖ε ^ 3 • (thirdTerm B T - thirdTerm F T)‖ ≤
      ε ^ 4 * (T * (T * (T * (MV * ((MF + MV) * (MF + MV)) + MF * (MV * (2 * MF + MV)))))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ε ^ 3 * ‖thirdTerm B T - thirdTerm F T‖ ≤
          ε ^ 3 * (ε * (T * (T * (T * (MV * ((MF + MV) * (MF + MV)) +
            MF * (MV * (2 * MF + MV))))))) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  calc _ ≤ ‖Φ - 1 - (∫ t in (0 : ℝ)..T, ε • B t) - secondTerm (fun t => ε • B t) T -
        thirdTerm (fun t => ε • B t) T‖ + ‖ε ^ 4 • (∫ t in (0 : ℝ)..T, W t)‖ +
        ‖ε ^ 4 • (mixTerm F U T + secondTerm V T)‖ +
        ‖ε ^ 3 • (thirdTerm B T - thirdTerm F T)‖ := by
          exact (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ ≤ ε ^ 4 * (M * T * (M * T * (M * T * (M * T * (‖(1 : Matrix X X ℝ)‖ *
          Real.exp (M * T)))))) + ε ^ 4 * (MW * T) +
        ε ^ 4 * ((MF * (MU * T) + MU * (MF * T)) * T + MV * (MV * T) * T) +
        ε ^ 4 * (T * (T * (T * (MV * ((MF + MV) * (MF + MV)) + MF * (MV * (2 * MF + MV)))))) := by
      gcongr
      exact h1.trans b1
    _ = _ := by rw [expansionConst]; ring

end Expansion

/-! ## Frame monodromies with second- and third-order data -/

section Frame

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 1000000 in
/-- **Blocks of a frame monodromy from a third-order expansion.** If
`‖Φ_z − I − εT F̄ − ε² N − ε³ N₃‖ ≤ K ε⁴` (`0 < ε ≤ 1`), then the blocks of `diag(−I, E) Φ_z` are
`P = −(I + εT F̄₁₁ + ε² N₁₁ + ε³ (N₃)₁₁) + O(ε⁴)`, `Q = −εT F̄₁₂ − ε² N₁₂ + O(ε³)`,
`R = εT E F̄₂₁ + ε² E N₂₁ + O(ε³)`, `S = E + εT E F̄₂₂ + O(ε²)`, all with the constant
`(1 + ‖E‖)(‖N‖ + ‖N₃‖ + K)`. -/
@[tmio T, powerlib_foundation] theorem frame_blocks_of_expansion_three {T ε K : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hK0 : 0 ≤ K) {Φz Fbar N N₃ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (E : Matrix Y Y ℝ) (hexp : ‖Φz - 1 - (ε * T) • Fbar - ε ^ 2 • N - ε ^ 3 • N₃‖ ≤ K * ε ^ 4) :
    ‖-Φz.toBlocks₁₁ + 1 + (ε * T) • Fbar.toBlocks₁₁ + ε ^ 2 • N.toBlocks₁₁ +
        ε ^ 3 • N₃.toBlocks₁₁‖ ≤ (1 + ‖E‖) * (‖N‖ + ‖N₃‖ + K) * ε ^ 4 ∧
      ‖-Φz.toBlocks₁₂ - ε • (-(T • Fbar.toBlocks₁₂)) - ε ^ 2 • (-N.toBlocks₁₂)‖ ≤
        (1 + ‖E‖) * (‖N‖ + ‖N₃‖ + K) * ε ^ 3 ∧
      ‖E * Φz.toBlocks₂₁ - ε • (T • (E * Fbar.toBlocks₂₁)) - ε ^ 2 • (E * N.toBlocks₂₁)‖ ≤
        (1 + ‖E‖) * (‖N‖ + ‖N₃‖ + K) * ε ^ 3 ∧
      ‖E * Φz.toBlocks₂₂ - E - ε • (T • (E * Fbar.toBlocks₂₂))‖ ≤
        (1 + ‖E‖) * (‖N‖ + ‖N₃‖ + K) * ε ^ 2 := by
  set e := ‖E‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  set C := (1 + e) * (‖N‖ + ‖N₃‖ + K) with hC
  have hX0 : 0 ≤ ‖N‖ + ‖N₃‖ + K := by positivity
  have hCa : ‖N‖ + ‖N₃‖ + K ≤ C := by
    rw [hC]; exact le_mul_of_one_le_left hX0 (by linarith)
  have hCb : e * (‖N‖ + ‖N₃‖ + K) ≤ C := by
    rw [hC]; exact mul_le_mul_of_nonneg_right (by linarith) hX0
  set R4 := Φz - 1 - (ε * T) • Fbar - ε ^ 2 • N - ε ^ 3 • N₃ with hR4
  have hR4n : ‖R4‖ ≤ K * ε ^ 4 := hexp
  have hΦzR : Φz = 1 + (ε * T) • Fbar + ε ^ 2 • N + ε ^ 3 • N₃ + R4 := by rw [hR4]; abel
  obtain ⟨b11, b12, b21, b22⟩ := BlockAveraging.norm_toBlocks_le R4
  obtain ⟨n11, n12, n21, n22⟩ := BlockAveraging.norm_toBlocks_le N
  obtain ⟨m11, m12, m21, m22⟩ := BlockAveraging.norm_toBlocks_le N₃
  have hε43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε32 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have h12 : Φz.toBlocks₁₂ = (ε * T) • Fbar.toBlocks₁₂ + ε ^ 2 • N.toBlocks₁₂ +
      ε ^ 3 • N₃.toBlocks₁₂ + R4.toBlocks₁₂ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₁₂]
  have h21 : Φz.toBlocks₂₁ = (ε * T) • Fbar.toBlocks₂₁ + ε ^ 2 • N.toBlocks₂₁ +
      ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₁]
  have h22 : Φz.toBlocks₂₂ = 1 + ((ε * T) • Fbar.toBlocks₂₂ + ε ^ 2 • N.toBlocks₂₂ +
      ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂) := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply, add_assoc]
  have h11 : -Φz.toBlocks₁₁ + 1 + (ε * T) • Fbar.toBlocks₁₁ + ε ^ 2 • N.toBlocks₁₁ +
      ε ^ 3 • N₃.toBlocks₁₁ = -R4.toBlocks₁₁ := by
    rw [hΦzR]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]; ring
  have hcoup : ∀ (Z : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ → ℝ),
      Z N₃ ≤ ‖N₃‖ → Z R4 ≤ ‖R4‖ → ε ^ 3 * Z N₃ + Z R4 ≤ (‖N‖ + ‖N₃‖ + K) * ε ^ 3 := by
    intro Z h1 h2
    have h3 : ε ^ 3 * Z N₃ ≤ ε ^ 3 * ‖N₃‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : ‖R4‖ ≤ K * ε ^ 3 := hR4n.trans (mul_le_mul_of_nonneg_left hε43 hK0)
    nlinarith [norm_nonneg N, pow_pos hε 3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h11, norm_neg]
    refine b11.trans (hR4n.trans ?_)
    exact mul_le_mul_of_nonneg_right (hCa.trans' (by linarith [norm_nonneg N, norm_nonneg N₃]))
      (by positivity)
  · have e' : -Φz.toBlocks₁₂ - ε • -(T • Fbar.toBlocks₁₂) - ε ^ 2 • -N.toBlocks₁₂ =
        -(ε ^ 3 • N₃.toBlocks₁₂ + R4.toBlocks₁₂) := by
      rw [h12, smul_neg, smul_neg, smul_smul]; abel
    rw [e', norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := hcoup (fun Z => ‖Z.toBlocks₁₂‖) m12 b12
    exact this.trans (mul_le_mul_of_nonneg_right hCa (by positivity))
  · have e' : E * Φz.toBlocks₂₁ - ε • (T • (E * Fbar.toBlocks₂₁)) - ε ^ 2 • (E * N.toBlocks₂₁) =
        E * (ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁) := by
      rw [h21]
      simp only [Matrix.mul_add, Matrix.mul_smul, smul_smul]
      abel
    rw [e']
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁‖ ≤ (‖N‖ + ‖N₃‖ + K) * ε ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hcoup (fun Z => ‖Z.toBlocks₂₁‖) m21 b21
    calc ‖E‖ * ‖ε ^ 3 • N₃.toBlocks₂₁ + R4.toBlocks₂₁‖ ≤ e * ((‖N‖ + ‖N₃‖ + K) * ε ^ 3) :=
          mul_le_mul_of_nonneg_left h he0
      _ = (e * (‖N‖ + ‖N₃‖ + K)) * ε ^ 3 := by ring
      _ ≤ C * ε ^ 3 := mul_le_mul_of_nonneg_right hCb (by positivity)
  · have e' : E * Φz.toBlocks₂₂ - E - ε • (T • (E * Fbar.toBlocks₂₂)) =
        E * (ε ^ 2 • N.toBlocks₂₂ + ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂) := by
      rw [h22]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      abel
    rw [e']
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖ε ^ 2 • N.toBlocks₂₂ + ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂‖ ≤
        (‖N‖ + ‖N₃‖ + K) * ε ^ 2 := by
      refine norm_add₃_le.trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      have h1 : ε ^ 2 * ‖N.toBlocks₂₂‖ ≤ ε ^ 2 * ‖N‖ :=
        mul_le_mul_of_nonneg_left n22 (by positivity)
      have h2 : ε ^ 3 * ‖N₃.toBlocks₂₂‖ ≤ ε ^ 2 * ‖N₃‖ :=
        (mul_le_mul_of_nonneg_left m22 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hε32 (norm_nonneg _))
      have h3 : ‖R4.toBlocks₂₂‖ ≤ K * ε ^ 2 := b22.trans (hR4n.trans
        (mul_le_mul_of_nonneg_left (hε43.trans hε32) hK0))
      linarith
    calc ‖E‖ * ‖ε ^ 2 • N.toBlocks₂₂ + ε ^ 3 • N₃.toBlocks₂₂ + R4.toBlocks₂₂‖ ≤
          e * ((‖N‖ + ‖N₃‖ + K) * ε ^ 2) := mul_le_mul_of_nonneg_left h he0
      _ = e * (‖N‖ + ‖N₃‖ + K) * ε ^ 2 := by ring
      _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hCb (by positivity)

/-- The second-order coefficient `N = N₂(F) + ∫₀ᵀ G` of the frame monodromy. -/
def secondData (F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  secondTerm F T + ∫ t in (0 : ℝ)..T, G t

/-- The third-order coefficient `N₃' = N₃(F) + N₁₁(F, G) + ∫₀ᵀ H` of the frame monodromy. -/
def thirdData (F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  thirdTerm F T + mixTerm F G T + ∫ t in (0 : ℝ)..T, H t

set_option maxHeartbeats 1000000 in
/-- **A frame monodromy with second- and third-order data, to third order.** If the monodromy is
`diag(−I, E) Φ_z(T)` with `Φ_z` the transition matrix of `ż = (εF + ε²G + ε³H + ε⁴W) z` (`F`,
`G`, `H`, `W` continuous, bounded by `M_F`, `M_G`, `M_H`, `M_W`, `T > 0`), then for `0 < ε ≤ 1`
its blocks are `P = −(I + εT F̄₁₁ + ε² N₁₁ + ε³ (N₃')₁₁) + O(ε⁴)`,
`Q = −εT F̄₁₂ − ε² N₁₂ + O(ε³)`, `R = εT E F̄₂₁ + ε² E N₂₁ + O(ε³)`,
`S = E + εT E F̄₂₂ + O(ε²)` (`N = secondData F G T`, `N₃' = thirdData F G H T`), all with the
explicit constant `(1 + ‖E‖)(‖N‖ + ‖N₃'‖ + expansionConst M_F M_G M_H M_W T)`. -/
@[tmio T, powerlib_foundation] theorem frame_blocks_third
    {F G H W : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {MF MG MH MW T ε : ℝ} (hT : 0 < T)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) (hW : Continuous W)
    (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG) (hMH : ∀ t, ‖H t‖ ≤ MH)
    (hMW : ∀ t, ‖W t‖ ≤ MW) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG) (hMH0 : 0 ≤ MH) (hMW0 : 0 ≤ MW)
    (E : Matrix Y Y ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W t) T
          0).toBlocks₁₁ + 1 + (ε * T) • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ +
        ε ^ 2 • (secondData F G T).toBlocks₁₁ + ε ^ 3 • (thirdData F G H T).toBlocks₁₁‖ ≤
      (1 + ‖E‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
        expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 4 ∧
    ‖-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W t) T
          0).toBlocks₁₂ - ε • (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂)) -
        ε ^ 2 • (-(secondData F G T).toBlocks₁₂)‖ ≤
      (1 + ‖E‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
        expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 3 ∧
    ‖E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W t) T
          0).toBlocks₂₁ - ε • (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁)) -
        ε ^ 2 • (E * (secondData F G T).toBlocks₂₁)‖ ≤
      (1 + ‖E‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
        expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 3 ∧
    ‖E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W t) T
          0).toBlocks₂₂ - E - ε • (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂))‖ ≤
      (1 + ‖E‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
        expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 2 := by
  have hexp := monodromy_expansion_third hF hG hH hW hMF hMG hMH hMW hMF0 hMG0 hMH0 hMW0 hT.le
    hε.le hε1
  have hεT : (ε * T) • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t) = ε • ∫ t in (0 : ℝ)..T, F t := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hT.ne', mul_one]
  rw [← hεT] at hexp
  refine frame_blocks_of_expansion_three (N := secondData F G T) (N₃ := thirdData F G H T) hε hε1
    (expansionConst_nonneg hMF0 hMG0 hMH0 hMW0 hT.le) E ?_
  rw [mul_comm (expansionConst (Fin 2 ⊕ Y) MF MG MH MW T)]
  exact hexp

/-- The third-order effective matrix of a frame monodromy with second- and third-order data:
`BlockDecoupling.effThird` with the blocks of `frame_blocks_third`, `M = F̄₁₁`,
`N₃ = (thirdData F G H T)₁₁`, `Q₁ = −T F̄₁₂`, `Q₂ = −(secondData F G T)₁₂`, `R₁ = T E F̄₂₁`,
`R₂ = E (secondData F G T)₂₁`, `S₁ = T E F̄₂₂`. -/
def effThirdR (F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  BlockDecoupling.effThird T (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁
    (thirdData F G H T).toBlocks₁₁ (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂))
    (-(secondData F G T).toBlocks₁₂) (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁))
    (E * (secondData F G T).toBlocks₂₁) E (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂))

/-- The decisive third-order quantity of a frame monodromy with second- and third-order data,
`K_eff = det N_eff + T mixedDet(F̄₁₁, N_eff3)` with `N_eff = effSecond F T E + (∫₀ᵀ G)₁₁` and
`N_eff3 = effThirdR F G H T E`. -/
def frameThirdR (F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) : ℝ :=
  (BlockBoundary.effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁).det +
    T * mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (effThirdR F G H T E)

/-- The effective second-order matrix of the blocks: `N₁₁ + Q₁ (I + E)⁻¹ R₁ =
effSecond F T E + (∫₀ᵀ G)₁₁`. -/
@[tmio T, powerlib_foundation] theorem secondData_eff (F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (T : ℝ) (E : Matrix Y Y ℝ) :
    (secondData F G T).toBlocks₁₁ + (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂)) *
        (1 + E)⁻¹ * (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁)) =
      BlockBoundary.effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁ := by
  have h : (secondData F G T).toBlocks₁₁ =
      (secondTerm F T).toBlocks₁₁ + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁ := rfl
  rw [h, BlockBoundary.effSecond]
  abel

/-- **Two states.** Without a stable block (`Y` empty) the couplings vanish and the decisive
quantity is `frameThirdR F G H T E = det N₁₁ + T mixedDet(F̄₁₁, (N₃')₁₁)`, `N = N₂(F) + ∫₀ᵀ G`,
`N₃' = N₃(F) + N₁₁(F, G) + ∫₀ᵀ H` (the quantity of `ThirdOrder.critical_jury_three` for the
critical block itself). -/
@[tmio T, powerlib_foundation] theorem frameThirdR_of_isEmpty [IsEmpty Y]
    (F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) :
    frameThirdR F G H T E = (secondData F G T).toBlocks₁₁.det +
      T * mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (thirdData F G H T).toBlocks₁₁ := by
  have hz : ∀ (A : Matrix (Fin 2) Y ℝ) (B : Matrix Y (Fin 2) ℝ), A * B = 0 := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  have h1 : (secondData F G T).toBlocks₁₁ =
      (secondTerm F T).toBlocks₁₁ + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁ := rfl
  simp only [frameThirdR, effThirdR, BlockDecoupling.effThird, BlockBoundary.effSecond, hz,
    Matrix.zero_mul, add_zero, sub_zero, smul_zero, h1]

set_option maxHeartbeats 1000000 in
/-- **The boundary of a frame monodromy with second- and third-order data, at third order.** Let
the monodromy of a system be, for `0 < ε ≤ ε₁`, `diag(−I, E) Φ_z(T)` with `Φ_z` the transition
matrix of `ż = (εF + ε²G + ε³H + ε⁴W_ε) z` (`F`, `G`, `H` continuous and bounded, `W_ε` continuous
and bounded uniformly in `ε`, `T > 0`), `ρ(E) < 1`, the critical block of the mean on the
first-order boundary (`det F̄₁₁ = 0 > tr F̄₁₁`) and the second-order quantity void,
`mixedDet(F̄₁₁, effSecond F T E + (∫₀ᵀ G)₁₁) = 0`. Then `frameThirdR F G H T E > 0` puts every
multiplier inside the unit circle and `< 0` gives a multiplier outside, for all small `ε > 0`
(`BlockDecoupling.block_boundary_third` with the blocks of `frame_blocks_third`). -/
@[tmio T, powerlib_foundation] theorem frame_boundary_thirdR
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {W : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH MW : ℝ} (hT : 0 < T) (hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) (hW : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (W ε)) (hMF0 : 0 ≤ MF)
    (hMG0 : 0 ≤ MG) (hMH0 : 0 ≤ MH) (hMW0 : 0 ≤ MW) (hMF : ∀ t, ‖F t‖ ≤ MF)
    (hMG : ∀ t, ‖G t‖ ≤ MG) (hMH : ∀ t, ‖H t‖ ≤ MH)
    (hMW : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖W ε t‖ ≤ MW) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Periodic.monodromy (X ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace < 0)
    (hmix : mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁
      (BlockBoundary.effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁) = 0) :
    (0 < frameThirdR F G H T E →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (frameThirdR F G H T E < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ ρ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map
          (algebraMap ℝ ℂ)), 1 < ‖ρ‖) := by
  set C := (1 + ‖E‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
    expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) with hC
  have hC0 : 0 ≤ C := by
    have := expansionConst_nonneg (X := Fin 2 ⊕ Y) hMF0 hMG0 hMH0 hMW0 hT.le
    positivity
  have heq := secondData_eff F G T E
  have h := BlockDecoupling.block_boundary_third (N := (secondData F G T).toBlocks₁₁)
    (N₃ := (thirdData F G H T).toBlocks₁₁) (Q₂ := -(secondData F G T).toBlocks₁₂)
    (R₂ := E * (secondData F G T).toBlocks₂₁)
    (S₁ := T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂)) hT hρ hdet htr
    (by rw [heq]; exact hmix) hC0
  rw [heq] at h
  have hmin : 0 < min ε₁ 1 := lt_min hε₁ one_pos
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · filter_upwards [h.1 hK, BlockAveraging.eventually_lt_nhdsGT hmin] with ε hε ⟨hε0, hε1⟩
    have hεa : ε ≤ ε₁ := hε1.le.trans (min_le_left _ _)
    have hεb : ε ≤ 1 := hε1.le.trans (min_le_right _ _)
    obtain ⟨hP, hQ, hR, hS⟩ := frame_blocks_third hT hF hG hH (hW ε hε0 hεa) hMF hMG hMH
      (hMW ε hε0 hεa) hMF0 hMG0 hMH0 hMW0 E hε0 hεb
    rw [hmono ε hε0 hεa]
    exact hε _ _ _ _ hP hQ hR hS
  · filter_upwards [h.2 hK, BlockAveraging.eventually_lt_nhdsGT hmin] with ε hε ⟨hε0, hε1⟩
    have hεa : ε ≤ ε₁ := hε1.le.trans (min_le_left _ _)
    have hεb : ε ≤ 1 := hε1.le.trans (min_le_right _ _)
    obtain ⟨hP, hQ, hR, hS⟩ := frame_blocks_third hT hF hG hH (hW ε hε0 hεa) hMF hMG hMH
      (hMW ε hε0 hεa) hMF0 hMG0 hMH0 hMW0 E hε0 hεb
    rw [hmono ε hε0 hεa]
    exact hε _ _ _ _ hP hQ hR hS

end Frame

/-! ## The `n`-state core with an expanded remainder -/

section Core

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open TwoToOne (left right)
open _root_.powerlib.ParametricResonance.NormalForm (rot)
open BlockAveraging (fullB fullR FzcB FzcR GzcR GzR expS Psi PsiInv shiftRe shiftIm clampT)
open BlockBoundary (effSecond)
open RemainderSecond (critIntegral frameConj)

set_option maxHeartbeats 1000000 in
/-- **The monodromy of a core with an expanded remainder in its frame**: for
`R ε t = R₂(t) + ε R₃(t) + ε² R₄,ε(t)` (continuous), `Φ = diag(−I, e^{TA_s}) Φ_z(T)` with `Φ_z` the
transition matrix of `ż = (ε F_z + ε² Ψ⁻¹R₂Ψ + ε³ Ψ⁻¹R₃Ψ + ε⁴ Ψ⁻¹R₄,εΨ) z`
(`F_z = BlockAveraging.FzcB`, the frame conjugates `RemainderSecond.frameConj`, `T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem monodromy_fullR_frame3 (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {R₂ R₃ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hR₂ : Continuous R₂) (hR₃ : Continuous R₃) (R₄ : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (ε : ℝ) (hR₄ : Continuous (R₄ ε)) :
    Periodic.monodromy (fullR s d ω As A B (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ε)
        (2 * Real.pi / ω) 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • FzcB s d ω (2 * Real.pi / ω) As A B t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As R₂ t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As R₃ t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (R₄ ε) t) (2 * Real.pi / ω) 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • FzcB s d ω (2 * Real.pi / ω) As A B t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As R₂ t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As R₃ t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (R₄ ε) t) (2 * Real.pi / ω) 0).toBlocks₁₂)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t =>
          ε • FzcB s d ω (2 * Real.pi / ω) As A B t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As R₂ t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As R₃ t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (R₄ ε) t) (2 * Real.pi / ω) 0).toBlocks₂₁)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t =>
          ε • FzcB s d ω (2 * Real.pi / ω) As A B t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As R₂ t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As R₃ t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (R₄ ε) t) (2 * Real.pi / ω) 0).toBlocks₂₂) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  have hpsiT : Psi ω As T = fromBlocks (-1) 0 0 (expS As T) := by
    have h : ω * T / 2 = Real.pi := by rw [hTdef]; field_simp
    rw [Psi, h]
    congr 1
    simp [rot]
  have hRc : Continuous ((fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ε) :=
    (hR₂.add (hR₃.const_smul ε)).add (hR₄.const_smul (ε ^ 2))
  have hfz : (fun t => ε • FzcR s d ω T As A B (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ε t) =
      fun t => ε • FzcB s d ω T As A B t + ε ^ 2 • frameConj ω T As R₂ t +
        ε ^ 3 • frameConj ω T As R₃ t + ε ^ 4 • frameConj ω T As (R₄ ε) t := by
    funext t
    simp only [FzcR, GzcR, GzR, frameConj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, smul_smul]
    module
  rw [Periodic.monodromy, zero_add, BlockAveraging.transition_fullR s d ω hT.le As A B _ ε hRc,
    hfz, hpsiT]
  set Φ := Periodic.transition (fun t => ε • FzcB s d ω T As A B t +
    ε ^ 2 • frameConj ω T As R₂ t + ε ^ 3 • frameConj ω T As R₃ t +
    ε ^ 4 • frameConj ω T As (R₄ ε) t) T 0 with hΦ
  rw [Periodic.monodromy, zero_add, ← hΦ, ← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

set_option maxHeartbeats 2000000 in
/-- **The `n`-state core with an expanded remainder, on its first-order boundary at third
order.** For `BlockAveraging.fullR s d ω A_s A₁ B R` with the remainder
`ε²(R₂(t) + ε R₃(t) + ε² R₄,ε(t))` (`R₂`, `R₃` continuous, `R₄,ε` continuous and bounded uniformly
for `0 < ε ≤ ε₁`) on the first-order boundary `(s − a)² + (d − b)² = |g/2|²`, `s − a > 0`,
`ρ(e^{TA_s}) < 1`, `T = 2π/ω`, where the second-order quantity of
`RemainderSecond.averagingR2_boundary` vanishes,
`mixedDet(M, N_eff + ∫₀ᵀ R(−ωt/2) (R₂)₁₁ R(ωt/2) dt) = 0`
(`M = slowFlowMatrix (s − a) (d − b) (g/2)`, `N_eff = effSecond F_z T e^{TA_s}`,
`F_z = BlockAveraging.FzcB`): the sign of `frameThirdR F_z (Ψ⁻¹R₂Ψ) (Ψ⁻¹R₃Ψ) T e^{TA_s}`
(`RemainderSecond.frameConj`) decides — positive, every Floquet multiplier inside the unit
circle; negative, Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem averagingR3_boundary_third {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {R₂ R₃ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {R₄ : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {ε₁ CR : ℝ} (hε₁ : 0 < ε₁)
    (hR₂ : Continuous R₂) (hR₃ : Continuous R₃)
    (hR₄c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₄ ε))
    (hR₄b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₄ ε t‖ ≤ CR)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hmix : mixedDet (slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
          (Element.pump A.toBlocks₁₁ left right / 2))
        (effSecond (FzcB s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
          (expS As (2 * Real.pi / ω)) + critIntegral ω (2 * Real.pi / ω) R₂) = 0) :
    (0 < frameThirdR (FzcB s d ω (2 * Real.pi / ω) As A B) (frameConj ω (2 * Real.pi / ω) As R₂)
        (frameConj ω (2 * Real.pi / ω) As R₃) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (fullR s d ω As A B (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (frameThirdR (FzcB s d ω (2 * Real.pi / ω) As A B) (frameConj ω (2 * Real.pi / ω) As R₂)
          (frameConj ω (2 * Real.pi / ω) As R₃) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) <
          0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
          (fullR s d ω As A B (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ε)
          (2 * Real.pi / ω)) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, hMF0, hMF⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hR₂.continuousOn
  obtain ⟨C3, hC3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hR₃.continuousOn
  set MG := CP * max C2 0 * CP with hMG
  set MH := CP * max C3 0 * CP with hMH
  set MW := CP * max CR 0 * CP with hMW
  have hMG0 : 0 ≤ MG := by positivity
  have hMH0 : 0 ≤ MH := by positivity
  have hMW0 : 0 ≤ MW := by positivity
  have hG : ∀ t, ‖frameConj ω T As R₂ t‖ ≤ MG := fun t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t ht => (hC2 t ht).trans (le_max_left _ _)) t
  have hH : ∀ t, ‖frameConj ω T As R₃ t‖ ≤ MH := fun t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t ht => (hC3 t ht).trans (le_max_left _ _)) t
  have hW : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖frameConj ω T As (R₄ ε) t‖ ≤ MW := fun ε h0 h1 t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t _ => (hR₄b ε h0 h1 t).trans (le_max_left _ _)) t
  have hF11 := BlockAveraging.average_toBlocks₁₁_B s d hω As A B
  have hdet : (slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
      (Element.pump A.toBlocks₁₁ left right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, ← hb]; ring
  have htr : (slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
      (Element.pump A.toBlocks₁₁ left right / 2)).trace < 0 := by
    rw [trace_slowFlowMatrix]; linarith
  have hG11 := RemainderSecond.integral_frameConj_toBlocks₁₁ ω hT.le As hR₂
  rw [← hF11] at hdet htr hmix
  rw [← hG11] at hmix
  exact frame_boundary_thirdR hT hε₁ (BlockAveraging.continuous_FzcB s d ω T As A B)
    (RemainderSecond.continuous_frameConj ω T As hR₂)
    (RemainderSecond.continuous_frameConj ω T As hR₃)
    (fun ε h0 h1 => RemainderSecond.continuous_frameConj ω T As (hR₄c ε h0 h1))
    hMF0 hMG0 hMH0 hMW0 hMF hG hH hW hρ
    (fun ε h0 h1 => monodromy_fullR_frame3 s d hω As A B hR₂ hR₃ R₄ ε (hR₄c ε h0 h1)) hdet htr hmix

end Core

/-! ## Physical coordinates -/

section Physical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open TwoToOne (base left right)
open BlockAveraging (fullR FzcB expS physJR physLeft physRight shiftRe shiftIm)
open BlockBoundary (effSecond)
open RemainderSecond (critIntegral frameConj)

/-- **The third-order decisive quantity of a physical variational matrix**
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R₂(t) + ε³R₃(t) + O(ε⁴)` with real modal coordinates `P`, `Q`:
`frameThirdR` of the modal standard form `FzcB 0 0 ω T A_s (Q A₁ P) (Q A₀' P)` with the frame
conjugates of `Q R₂ P` and `Q R₃ P` and `E = e^{TA_s}`, `T = 2π/ω`. -/
def physThird (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (ω : ℝ) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (R₂ R₃ : ℝ → Matrix X X ℝ) : ℝ :=
  frameThirdR (FzcB 0 0 ω (2 * Real.pi / ω) As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P))
    (frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₂ t * P))
    (frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₃ t * P)) (2 * Real.pi / ω)
    (expS As (2 * Real.pi / ω))

/-- **Physical coordinates in the frame.** For the variational matrix
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²(R₂(t) + ε R₃(t) + ε² R₄,ε(t))` with real modal coordinates
`Q A₀c P = diag(base(0, ω/2), A_s)`, the monodromy in modal coordinates is the frame monodromy
`Q Φ P = diag(−I, e^{TA_s}) Φ_z(T)` of `ż = (εF + ε²G + ε³H + ε⁴W_ε) z` with
`F = FzcB 0 0 ω T A_s (Q A₁ P) (Q A₀' P)`, `G`, `H`, `W_ε` the frame conjugates of `Q R₂ P`,
`Q R₃ P`, `Q R₄,ε P` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem physical_monodromy_frame3 {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (base 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R₂ R₃ : ℝ → Matrix X X ℝ} (hR₂ : Continuous R₂) (hR₃ : Continuous R₃)
    (R₄ : ℝ → ℝ → Matrix X X ℝ) (ε : ℝ) (hR₄ : Continuous (R₄ ε)) :
    Q * Periodic.monodromy (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε)
        (2 * Real.pi / ω) 0 * P =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • FzcB 0 0 ω (2 * Real.pi / ω) As
            (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₂ t * P) t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₃ t * P) t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₄ ε t * P) t)
          (2 * Real.pi / ω) 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • FzcB 0 0 ω (2 * Real.pi / ω) As
            (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₂ t * P) t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₃ t * P) t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₄ ε t * P) t)
          (2 * Real.pi / ω) 0).toBlocks₁₂)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t => ε • FzcB 0 0 ω
            (2 * Real.pi / ω) As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
            (Q * A0' * P) t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₂ t * P) t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₃ t * P) t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₄ ε t * P) t)
          (2 * Real.pi / ω) 0).toBlocks₂₁)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t => ε • FzcB 0 0 ω
            (2 * Real.pi / ω) As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
            (Q * A0' * P) t +
          ε ^ 2 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₂ t * P) t +
          ε ^ 3 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₃ t * P) t +
          ε ^ 4 • frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₄ ε t * P) t)
          (2 * Real.pi / ω) 0).toBlocks₂₂) := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  have hR₂' : Continuous (fun t => Q * R₂ t * P) :=
    (continuous_const.matrix_mul hR₂).matrix_mul continuous_const
  have hR₃' : Continuous (fun t => Q * R₃ t * P) :=
    (continuous_const.matrix_mul hR₃).matrix_mul continuous_const
  have hR₄' : Continuous (fun t => Q * R₄ ε t * P) :=
    (continuous_const.matrix_mul hR₄).matrix_mul continuous_const
  have hrem : (fun ε t => Q * (R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) * P) =
      fun ε t => (fun t => Q * R₂ t * P) t + ε • (fun t => Q * R₃ t * P) t +
        ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t := by
    funext ε t
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hfun : physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε =
      fun t => P * fullR 0 0 ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P) (fun ε t => (fun t => Q * R₂ t * P) t + ε • (fun t => Q * R₃ t * P) t +
          ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t) ε t * Q :=
    funext fun t => by rw [BlockAveraging.physJR_eq hPQ hA0 A0' A1 _ ε t, ← hrem]
  have hRc : Continuous ((fun ε t => (fun t => Q * R₂ t * P) t +
      ε • (fun t => Q * R₃ t * P) t + ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t) ε) :=
    (hR₂'.add (hR₃'.const_smul ε)).add (hR₄'.const_smul (ε ^ 2))
  have hQPM : ∀ M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ, Q * (P * M * Q) * P = M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP,
      Matrix.mul_one]
  have hmono : Periodic.monodromy (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t +
      ε ^ 2 • R₄ ε t) ω ε) (2 * Real.pi / ω) 0 = P * Periodic.monodromy (fullR 0 0 ω As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
        (fun ε t => (fun t => Q * R₂ t * P) t + ε • (fun t => Q * R₃ t * P) t +
          ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t) ε) (2 * Real.pi / ω) 0 * Q := by
    simp only [Periodic.monodromy, zero_add]
    rw [hfun]
    exact BlockAveraging.transition_conj (BlockAveraging.continuous_fullR _ _ _ _ _ _ _ _ hRc)
      hPQ hQP hT
  rw [hmono, hQPM]
  exact monodromy_fullR_frame3 0 0 hω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
    (Q * A0' * P) hR₂' hR₃' (fun ε t => Q * R₄ ε t * P) ε hR₄'

set_option maxHeartbeats 2000000 in
/-- **Physical coordinates: the first-order boundary at third order.** For the variational matrix
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²(R₂(t) + ε R₃(t) + ε² R₄,ε(t))` (`BlockAveraging.physJR`;
`R₂`, `R₃` continuous, `R₄,ε` continuous and bounded uniformly in small `ε`) with real modal
coordinates `Q A₀c P = diag(base(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, on the first-order
boundary `|λ₁| = |g/2|`, `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`), where the second-order
quantity of `RemainderSecond.physicalR2_boundary` vanishes,
`mixedDet(M, N_eff + ∫₀ᵀ R(−ωt/2) (Q R₂ P)₁₁ R(ωt/2) dt) = 0`: the sign of
`physThird P Q A_s ω A₀' A₁ R₂ R₃` decides — positive, every Floquet multiplier inside the unit
circle; negative, Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physicalR3_boundary_third {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (base 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R₂ R₃ : ℝ → Matrix X X ℝ} {R₄ : ℝ → ℝ → Matrix X X ℝ} {ε₁ CR : ℝ}
    (hε₁ : 0 < ε₁) (hR₂ : Continuous R₂) (hR₃ : Continuous R₃)
    (hR₄c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₄ ε))
    (hR₄b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₄ ε t‖ ≤ CR)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hmix : mixedDet (slowFlowMatrix (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
          (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im)
          (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2))
        (effSecond (FzcB 0 0 ω (2 * Real.pi / ω) As
            (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P))
          (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) +
          critIntegral ω (2 * Real.pi / ω) (fun t => Q * R₂ t * P)) = 0) :
    (0 < physThird P Q As ω A0' A1 R₂ R₃ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (physThird P Q As ω A0' A1 R₂ R₃ < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
          (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε)
          (2 * Real.pi / ω)) := by
  set B := Q * A0' * P with hBd
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  have hshift := BlockAveraging.shift_conj P Q A0'
  have hpump := BlockAveraging.pump_conj P Q A1
  rw [← hBd] at hshift
  rw [← hAm] at hpump
  have hre : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re = shiftRe B := by
    rw [hshift]; simp
  have him : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im = shiftIm B := by
    rw [hshift]; simp
  have hn : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      shiftRe B ^ 2 + shiftIm B ^ 2 := by
    rw [hshift, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hs' : 0 < 0 - shiftRe B := by rw [← hre]; linarith
  have hb' : (0 - shiftRe B) ^ 2 + (0 - shiftIm B) ^ 2 =
      ‖Element.pump Am.toBlocks₁₁ left right / 2‖ ^ 2 := by
    rw [hpump, ← hb, hn]; ring
  have hrem : (fun ε t => Q * (R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) * P) =
      fun ε t => (fun t => Q * R₂ t * P) t + ε • (fun t => Q * R₃ t * P) t +
        ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t := by
    funext ε t
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨hR₄c', hR₄b'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hR₄c hR₄b
  have hR₂' : Continuous (fun t => Q * R₂ t * P) :=
    (continuous_const.matrix_mul hR₂).matrix_mul continuous_const
  have hR₃' : Continuous (fun t => Q * R₃ t * P) :=
    (continuous_const.matrix_mul hR₃).matrix_mul continuous_const
  have hMeq : slowFlowMatrix (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
      (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im)
      (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2) =
      slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
        (Element.pump Am.toBlocks₁₁ left right / 2) := by
    rw [hre, him, hpump, zero_sub, zero_sub]
  rw [hMeq] at hmix
  have hcore := averagingR3_boundary_third (s := 0) (d := 0) hω As Am B hε₁ hR₂' hR₃' hR₄c'
    hR₄b' hs' hb' hρ hmix
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  have hfun : ∀ ε, physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε =
      fun t => P * fullR 0 0 ω As Am B (fun ε t => (fun t => Q * R₂ t * P) t +
        ε • (fun t => Q * R₃ t * P) t + ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t) ε t * Q :=
    fun ε => funext fun t => by rw [BlockAveraging.physJR_eq hPQ hA0 A0' A1 _ ε t, ← hrem]
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · filter_upwards [hcore.1 hK, BlockAveraging.eventually_lt_nhdsGT hε₁] with ε hε ⟨hε0, hεe⟩
    intro μ v hv hμ
    have hRc : Continuous ((fun ε t => (fun t => Q * R₂ t * P) t +
        ε • (fun t => Q * R₃ t * P) t + ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t) ε) :=
      (hR₂'.add (hR₃'.const_smul ε)).add ((hR₄c' ε hε0 hεe.le).const_smul (ε ^ 2))
    rw [hfun, Periodic.monodromy, zero_add, BlockAveraging.transition_conj
      (BlockAveraging.continuous_fullR _ _ _ _ _ _ _ _ hRc) hPQ hQP hT] at hμ
    obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hPQ hQP hv hμ
    exact hε μ _ hw (by rw [Periodic.monodromy, zero_add]; exact hw')
  · filter_upwards [hcore.2 hK, BlockAveraging.eventually_lt_nhdsGT hε₁] with ε hε ⟨hε0, hεe⟩
    obtain ⟨ρ, hρ, hn1⟩ := hε
    refine ⟨ρ, ?_, hn1⟩
    have hRc : Continuous ((fun ε t => (fun t => Q * R₂ t * P) t +
        ε • (fun t => Q * R₃ t * P) t + ε ^ 2 • (fun ε t => Q * R₄ ε t * P) ε t) ε) :=
      (hR₂'.add (hR₃'.const_smul ε)).add ((hR₄c' ε hε0 hεe.le).const_smul (ε ^ 2))
    rw [hfun, Periodic.monodromy, zero_add, BlockAveraging.transition_conj
      (BlockAveraging.continuous_fullR _ _ _ _ _ _ _ _ hRc) hPQ hQP hT]
    rw [Periodic.monodromy, zero_add] at hρ
    exact BlockAveraging.spectrum_conj hQP hρ

end Physical

end powerlib.ParametricResonance.RemainderThird
