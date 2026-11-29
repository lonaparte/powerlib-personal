import theorem.ParametricResonance.BlockAllOrders
import theorem.ParametricResonance.ThirdOrderIdentification
import theorem.ParametricResonance.BlockFourthOrderClosedForm

/-! # Block cores at fourth order: the Picard and the harmonic quantities are one

On the fourth-order boundary of a block core `BlockAveraging.fullB s d ω A_s A₁ B ε`
(`T = 2π/ω`, `ρ(e^{TA_s}) < 1`; the first-order boundary with `κ₁ = κ₂ = 0`)
`BlockAllOrders.core_all_orders` decides by the sign of `κ₃ = frameFourth/(T tr F̄₁₁)`, a
function of the Picard terms `N₁ … N₄` of the standard form
`F = BlockAveraging.FzcB s d ω T A_s A₁ B` and of `E = e^{TA_s}`. This file identifies
`frameFourth` with the harmonic recursion of
`theorem/ParametricResonance/BlockFourthOrderClosedForm.lean`
(`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`, `G_k = realify2 (a_k, b_k)`) and
decides the fourth-order boundary in closed form.

* Generic (`coefficients_of_subspace`): for a block family `Φ(ε)` with entries analytic at `0`,
  `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, effective matrix `F` (`CriticalBranch.effective_family`), and
  families `X(ε) = [I; 0] + O(ε)`, `H(ε)` analytic with `Φ X + X(I + εH) = O(εⁿ⁺¹)`: the
  coefficients of `tr F` and `det F` of order `< n` are those of `tr H`, `det H`. The deviation of
  `X` from the invariant graph of the analytic Riccati decoupling solves a Sylvester equation and
  is `O(εⁿ⁺¹)`, so `F = X_c H X_c⁻¹ + O(εⁿ)`; an analytic function bounded by `Kεⁿ` has vanishing
  coefficients below `n` (`tc_eq_zero_of_abs_le`; `tc_trace_det`). Only one block form needs
  expansion estimates: the other is the analytic frame family (`BlockAllOrders.frame_family`), at
  every order.
* The harmonic exponent: `ypoly4(G(ε), T) = I + εH(ε)`, `H₀ = T G₁`, `H₁ = taylorN T G₁ G₂`,
  `H₂ = taylorN3 T G₁ G₂ G₃`, `H₃ = taylorN4 T G₁ G₂ G₃ G₄` (`mtc_hpoly`).
* Identification (`frame_fourth_eq`, for every core, no boundary hypothesis):
  `tr (BlockAllOrders.effFourthFrame F T E) = tr taylorN4 T G₁ G₂ G₃ G₄` and
  `frameFourth F T E = mixedDet(taylorN T G₁ G₂, taylorN3 T G₁ G₂ G₃) +
  T mixedDet(G₁, taylorN4 T G₁ G₂ G₃ G₄)`; in closed form (`frameFourth_closed_form`,
  `δ = |a₁|² − |b₁|²`) `frameFourth = T² fourthK + T³(thirdK Re a₁ + 2 secondM Re a₂ + δ Re a₃) +
  T⁴(4 secondM (Re a₁)²/3 − δ secondM/3 + 4δ Re a₁ Re a₂/3) + T⁵ δ Re a₁(4 (Re a₁)² − δ)/12`;
  on `δ = secondM = thirdK = 0`, `frameFourth = T² fourthK` (`frameFourth_eq_fourthK`).
* Fourth order: `frameKappa_fourth`, `κ₀ = κ₁ = κ₂ = 0` and `κ₃ = T fourthK/(2 Re a₁)` on the
  fourth-order boundary; `core_fourth_order_sd`, `fourthK > 0` puts every Floquet multiplier inside
  the unit circle and `fourthK < 0` gives Floquet instability, for all small `ε > 0`;
  `core_critical_multiplier_fourth`, the critical multiplier is
  `μ_c = −1 − (T fourthK/(2 Re a₁)) ε⁴ + O(ε⁵)`; in physical coordinates
  `physical_fourth_order`.

Scope.
* Generic: the block cores of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` on
  `Fin 2 ⊕ Y` (`Y` finite) with damping `s` and detuning `d` of the pair, a stable block `A_s` with
  `ρ(e^{TA_s}) < 1`, the modulation `ε Re{A₁ e^{jωt}}` and the constant `εB`, `ω > 0`; the
  identities are equalities of real numbers for every such core, the verdicts for all small
  `ε > 0`.
* `coefficients_of_subspace` holds at every order `n`; with `n = 3` it gives the third-order
  identities of `theorem/ParametricResonance/ThirdOrderIdentification.lean` again, which are not
  restated. Only invariants (traces, `detCoeff`) are identified, not the effective matrices.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/BlockAllOrders.lean` (Scope: the closed
form of `frameFourth` free of `e^{TA_s}`) and `theorem/ParametricResonance/CriticalBranch.lean`
(`κ₃ = frameFourth/(T tr F̄₁₁)`), the wave-11 question of this library; analytic perturbation of
an eigenvalue group and invariant subspaces (Kato, *Perturbation Theory for Linear Operators*,
Ch. II; Stewart–Sun, *Matrix Perturbation Theory*, Ch. V); `CriticalBranch.effective_family`,
`CriticalBranch.critical_branch`, `CriticalBranch.detCoeff_low`, `BlockAllOrders.frame_family`,
`BlockAllOrders.frame_effCoeff_low`, `BlockAllOrders.frame_detCoeff_low`,
`BlockAllOrders.frameKappa_low`, `BlockAllOrders.core_all_orders`,
`BlockFourthOrderClosedForm.subX4_monodromy`, `ThirdOrderIdentification.frame_subbundle_eq`,
`ThirdOrderIdentification.first_order_data`, `ThirdOrderIdentification.frame_mixed_closed_form`,
`ThirdOrderIdentification.frameThird_eq_thirdK`.

Results.
* `tc_eq_zero_of_abs_le`, `tc_trace_det`, `coefficients_of_subspace` — the generic comparison.
* `mtc_hpoly` — the Taylor coefficients of the harmonic exponent.
* `subG₄`, `frame_fourth_eq`, `frameFourth_closed_form`, `frameFourth_eq_fourthK` — the
  identification.
* `frameKappa_fourth`, `core_fourth_order_sd`, `core_critical_multiplier_fourth`,
  `physical_fourth_order` — the fourth order.

Corrections.
* `frameFourth = T² fourthK` holds with the constant `1`, but only on the fourth-order boundary
  (`|a₁| = |b₁|`, `secondM = 0`, `thirdK = 0`); off it `frameFourth_closed_form` has terms in
  `T³`, `T⁴`, `T⁵`.
* `κ₃ = frameFourth/(T tr F̄₁₁)` of `BlockAllOrders.frameKappa_low` is `T fourthK/(2 Re a₁)`:
  the stable block enters only through the resolvents `(jmν − A_s)⁻¹`, not through `e^{TA_s}`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.FourthOrderIdentification

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open CriticalBranch

/-! ## Analytic coefficients from an approximately invariant subspace -/

section Generic

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Coefficients below a bound vanish.** If `f` is analytic at `0` and `|f(ε)| ≤ K εⁿ` for all
small `ε > 0`, then the Taylor coefficients of `f` of order `< n` vanish. -/
@[tmio T, powerlib_foundation] theorem tc_eq_zero_of_abs_le {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {n : ℕ} {K : ℝ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |f ε| ≤ K * ε ^ n) {k : ℕ} (hk : k < n) :
    tc f k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (tc f)) 0 :=
      hf.hasFPowerSeriesAt
    obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).bound
    have hpart : ∀ y : ℝ, (FormalMultilinearSeries.ofScalars ℝ (tc f)).partialSum (k + 1) y =
        tc f k * y ^ k := by
      intro y
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [FormalMultilinearSeries.ofScalars_apply_eq, ih j hj' (by omega), zero_smul]
    have hb : ∀ᶠ y in 𝓝[>] (0 : ℝ), |tc f k| ≤ (|K| + |C|) * y := by
      filter_upwards [nhdsWithin_le_nhds hC, h, BlockAveraging.eventually_lt_nhdsGT one_pos] with
        y hy hfy hy01
      obtain ⟨h0, h1⟩ := hy01
      rw [zero_add, hpart y, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        abs_abs, abs_of_pos h0] at hy
      have hyk : 0 < y ^ k := pow_pos h0 k
      have hn : y ^ n ≤ y ^ (k + 1) := pow_le_pow_of_le_one h0.le h1.le hk
      have e1 : |tc f k| * y ^ k ≤ |f y| + |f y - tc f k * y ^ k| := by
        have e0 : |tc f k * y ^ k| = |tc f k| * y ^ k := by rw [abs_mul, abs_of_pos hyk]
        rw [← e0]
        calc |tc f k * y ^ k| = |f y - (f y - tc f k * y ^ k)| := by ring_nf
          _ ≤ |f y| + |f y - tc f k * y ^ k| := abs_sub _ _
      have e2 : |f y| ≤ |K| * y ^ (k + 1) := by
        refine hfy.trans ?_
        calc K * y ^ n ≤ |K| * y ^ n := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
          _ ≤ |K| * y ^ (k + 1) := mul_le_mul_of_nonneg_left hn (abs_nonneg K)
      have e3 : |f y - tc f k * y ^ k| ≤ |C| * y ^ (k + 1) :=
        hy.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have e4 : |tc f k| * y ^ k ≤ ((|K| + |C|) * y) * y ^ k := by
        have : ((|K| + |C|) * y) * y ^ k = |K| * y ^ (k + 1) + |C| * y ^ (k + 1) := by ring
        rw [this]; linarith
      exact le_of_mul_le_mul_right e4 hyk
    have hg : Tendsto (fun y : ℝ => (|K| + |C|) * y) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun y : ℝ => (|K| + |C|) * y := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    exact abs_nonpos_iff.mp (ge_of_tendsto hg hb)

/-- **Trace and determinant of an analytic `2 × 2` family.** Their Taylor coefficients are
`tr Fₖ` and `detCoeff F k` (`Fₖ = mtc F k`). -/
@[tmio T, powerlib_foundation] theorem tc_trace_det {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ i j, AnalyticAt ℝ (fun ε => F ε i j) 0) :
    AnalyticAt ℝ (fun ε => (F ε).trace) 0 ∧ AnalyticAt ℝ (fun ε => (F ε).det) 0 ∧
      ∀ k, tc (fun ε => (F ε).trace) k = (mtc F k).trace ∧
        tc (fun ε => (F ε).det) k = detCoeff (mtc F) k := by
  have hτe : (fun ε => (F ε).trace) = fun ε => F ε 0 0 + F ε 1 1 := by
    funext ε; simp [Matrix.trace_fin_two]
  have hδe : (fun ε => (F ε).det) = fun ε => F ε 0 0 * F ε 1 1 - F ε 0 1 * F ε 1 0 := by
    funext ε; simp [Matrix.det_fin_two]
  refine ⟨by rw [hτe]; exact (hF 0 0).add (hF 1 1), by
    rw [hδe]; exact ((hF 0 0).mul (hF 1 1)).sub ((hF 0 1).mul (hF 1 0)), fun k => ⟨?_, ?_⟩⟩
  · rw [hτe, tc_add (hF 0 0) (hF 1 1), Matrix.trace_fin_two]
    rfl
  · rw [hδe, tc_sub (f := fun ε => F ε 0 0 * F ε 1 1) (g := fun ε => F ε 0 1 * F ε 1 0)
      ((hF 0 0).mul (hF 1 1)) ((hF 0 1).mul (hF 1 0)), tc_mul (hF 0 0) (hF 1 1),
      tc_mul (hF 0 1) (hF 1 0), detCoeff, ← Finset.sum_sub_distrib]
    rfl

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem continuousAt_of_entries {m n : Type*} [Fintype m]
    [Fintype n] {f : ℝ → Matrix m n ℝ} (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) :
    ContinuousAt f 0 :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hf i j).continuousAt

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem eventually_norm_lt {m n : Type*} [Fintype m]
    [Fintype n] {f : ℝ → Matrix m n ℝ} (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ‖f ε‖ < ‖f 0‖ + 1 :=
  (continuousAt_of_entries hf).norm.eventually (gt_mem_nhds (lt_add_one _))

@[tmio T, powerlib_foundation] private theorem abs_trace_le_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    |A.trace| ≤ 2 * ‖A‖ := by
  rw [Matrix.trace_fin_two]
  have h0 := BlockAllOrders.abs_entry_le_norm A 0 0
  have h1 := BlockAllOrders.abs_entry_le_norm A 1 1
  calc |A 0 0 + A 1 1| ≤ |A 0 0| + |A 1 1| := abs_add_le _ _
    _ ≤ 2 * ‖A‖ := by linarith

@[tmio T, powerlib_foundation] private theorem abs_det_sub_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    |A.det - B.det| ≤ 2 * ‖A - B‖ * (‖A‖ + ‖B‖) := by
  have h := fun (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) =>
    BlockAllOrders.abs_entry_le_norm M i j
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  have e : A 0 0 * A 1 1 - A 0 1 * A 1 0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0) =
      (A - B) 0 0 * A 1 1 + B 0 0 * (A - B) 1 1 - ((A - B) 0 1 * A 1 0 + B 0 1 * (A - B) 1 0) := by
    simp only [Matrix.sub_apply]; ring
  rw [e]
  have hD := norm_nonneg (A - B)
  have hA := norm_nonneg A
  have hB := norm_nonneg B
  calc _ ≤ |(A - B) 0 0 * A 1 1 + B 0 0 * (A - B) 1 1| +
        |(A - B) 0 1 * A 1 0 + B 0 1 * (A - B) 1 0| := abs_sub _ _
    _ ≤ (|(A - B) 0 0| * |A 1 1| + |B 0 0| * |(A - B) 1 1|) +
        (|(A - B) 0 1| * |A 1 0| + |B 0 1| * |(A - B) 1 0|) := by
          gcongr <;> exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖) + (‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖) := by
          gcongr <;> exact h _ _ _
    _ = 2 * ‖A - B‖ * (‖A‖ + ‖B‖) := by ring

/-- **One step of the comparison** (no limits): a block matrix `[[P, Q], [R, S]]` with a Riccati
graph (`S X_r − X_r P = R − X_r Q X_r`, critical block `P − Q X_r = −(I + εF)`) and a basis
`[X_c; X_y]` with `‖[P, Q; R, S][X_c; X_y] + [X_c; X_y](I + εH)‖ ≤ δ` (in rows),
`X_c X_c⁻¹ = I`:
`‖F − X_c H X_c⁻¹‖ ≤ ε⁻¹ · 2(1 + 2 q g (1 + x)) δ` when `g = ‖(I + E)⁻¹‖` bounds the Sylvester
operator (`g‖S + X_r Q − E‖ ≤ 1/4`, `g‖εH‖ ≤ 1/4`), `‖X_r‖ ≤ x`, `‖Q‖ ≤ q`, `‖X_c⁻¹‖ ≤ 2`. -/
@[tmio T, powerlib_foundation] private theorem block_step {P : Matrix (Fin 2) (Fin 2) ℝ}
    {Q : Matrix (Fin 2) Y ℝ} {R : Matrix Y (Fin 2) ℝ} {S E : Matrix Y Y ℝ}
    {Xc Hm Fm : Matrix (Fin 2) (Fin 2) ℝ} {Xy Xr : Matrix Y (Fin 2) ℝ} {ε δ g xb qb : ℝ}
    (hε : 0 < ε) (hg0 : 0 ≤ g) (hxb : 0 ≤ xb) (hqb : 0 ≤ qb)
    (hE : (1 + E)⁻¹ * (1 + E) = 1) (hg : ‖(1 + E)⁻¹‖ ≤ g)
    (hric : S * Xr - Xr * P = R - Xr * Q * Xr) (hCF : P - Q * Xr = -(1 + ε • Fm))
    (hS : g * ‖S + Xr * Q - E‖ ≤ 1 / 4) (hY : g * ‖ε • Hm‖ ≤ 1 / 4)
    (hXr : ‖Xr‖ ≤ xb) (hQ : ‖Q‖ ≤ qb) (hXc' : Xc * Xc⁻¹ = 1) (hXci : ‖Xc⁻¹‖ ≤ 2)
    (h1 : ‖P * Xc + Q * Xy + Xc * (1 + ε • Hm)‖ ≤ δ)
    (h2 : ‖R * Xc + S * Xy + Xy * (1 + ε • Hm)‖ ≤ δ) :
    ‖Fm - Xc * Hm * Xc⁻¹‖ ≤ ε⁻¹ * (2 * (1 + 2 * qb * g * (1 + xb)) * δ) := by
  set Y1 := 1 + ε • Hm with hY1
  set R1 := P * Xc + Q * Xy + Xc * Y1 with hR1
  set R2 := R * Xc + S * Xy + Xy * Y1 with hR2
  set Dv := Xy + Xr * Xc with hDv
  set S' := S + Xr * Q with hS'
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h1
  -- the deviation from the invariant graph solves a Sylvester equation
  have hB : (1 + E) * Dv = R2 + Xr * R1 - (S' - E) * Dv - Dv * (ε • Hm) := by
    have key : (S' * Dv + Dv * Y1) - (R2 + Xr * R1) =
        (S * Xr - Xr * P - (R - Xr * Q * Xr)) * Xc := by
      simp only [hS', hDv, hR1, hR2, hY1, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_assoc]
      abel
    rw [hric, sub_self, Matrix.zero_mul, sub_eq_zero] at key
    rw [← key, hY1]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hDvn : ‖Dv‖ ≤ 2 * g * (1 + xb) * δ := by
    have e : Dv = (1 + E)⁻¹ * ((1 + E) * Dv) := by rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
    have hR1n : ‖R1‖ ≤ δ := h1
    have hR2n : ‖R2‖ ≤ δ := h2
    have b1 : ‖Xr * R1‖ ≤ xb * δ := (linfty_opNorm_mul _ _).trans
      (mul_le_mul hXr hR1n (norm_nonneg _) hxb)
    have b2 : ‖(S' - E) * Dv‖ ≤ ‖S' - E‖ * ‖Dv‖ := linfty_opNorm_mul _ _
    have b3 : ‖Dv * (ε • Hm)‖ ≤ ‖Dv‖ * ‖ε • Hm‖ := linfty_opNorm_mul _ _
    have b4 : ‖R2 + Xr * R1 - (S' - E) * Dv - Dv * (ε • Hm)‖ ≤
        δ + xb * δ + ‖S' - E‖ * ‖Dv‖ + ‖Dv‖ * ‖ε • Hm‖ := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_sub_le (R2 + Xr * R1) ((S' - E) * Dv)
      have := norm_add_le R2 (Xr * R1)
      linarith
    have b5 : ‖Dv‖ ≤ g * (δ + xb * δ + ‖S' - E‖ * ‖Dv‖ + ‖Dv‖ * ‖ε • Hm‖) := by
      calc ‖Dv‖ = ‖(1 + E)⁻¹ * ((1 + E) * Dv)‖ := by rw [← e]
        _ ≤ ‖(1 + E)⁻¹‖ * ‖(1 + E) * Dv‖ := linfty_opNorm_mul _ _
        _ ≤ g * (δ + xb * δ + ‖S' - E‖ * ‖Dv‖ + ‖Dv‖ * ‖ε • Hm‖) := by
          rw [hB]; exact mul_le_mul hg b4 (norm_nonneg _) hg0
    have hS2 : g * (‖S' - E‖ * ‖Dv‖) ≤ 1 / 4 * ‖Dv‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    have hY2 : g * (‖Dv‖ * ‖ε • Hm‖) ≤ 1 / 4 * ‖Dv‖ := by
      rw [mul_comm ‖Dv‖, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hY (norm_nonneg _)
    nlinarith
  -- the critical block in the basis `X_c`
  have hA : ε • (Xc * Hm - Fm * Xc) = R1 - Q * Dv := by
    have : R1 = (P - Q * Xr) * Xc + Xc * Y1 + Q * Dv := by
      simp only [hR1, hDv, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    rw [this, hCF, hY1]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  have e : Fm - Xc * Hm * Xc⁻¹ = -(ε⁻¹ • ((R1 - Q * Dv) * Xc⁻¹)) := by
    rw [← hA, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, Matrix.sub_mul,
      Matrix.mul_assoc Fm, hXc', Matrix.mul_one]
    abel
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hε.le)
  have c1 : ‖R1 - Q * Dv‖ ≤ δ + qb * (2 * g * (1 + xb) * δ) := by
    refine (norm_sub_le _ _).trans ?_
    have := (linfty_opNorm_mul Q Dv).trans (mul_le_mul hQ hDvn (norm_nonneg _) hqb)
    have h1' : ‖R1‖ ≤ δ := h1
    linarith
  calc ‖(R1 - Q * Dv) * Xc⁻¹‖ ≤ ‖R1 - Q * Dv‖ * ‖Xc⁻¹‖ := linfty_opNorm_mul _ _
    _ ≤ (δ + qb * (2 * g * (1 + xb) * δ)) * 2 :=
        mul_le_mul c1 hXci (norm_nonneg _) (by positivity)
    _ = 2 * (1 + 2 * qb * g * (1 + xb)) * δ := by ring

/-- **The critical factor from an approximately invariant subspace.** Let `Φ(ε)` be a block family
on `Fin 2 ⊕ Y` with entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, with effective
matrix `F` (coefficients `effCoeff (mtc Φ)`, `CriticalBranch.effective_family`). If an `n × 2`
family `X(ε) = [I; 0] + O(ε)` and a `2 × 2` family `H(ε)` with analytic entries satisfy
`Φ(ε) X(ε) + X(ε)(I + εH(ε)) = O(εⁿ⁺¹)` for small `ε > 0` (`X` spans an approximately
invariant subspace on which `Φ` acts as `−(I + εH)`), then `tr F` and `det F` agree with `tr H`
and `det H` to order `n − 1`: `tr Fₖ = tr Hₖ` and `detCoeff F k = detCoeff H k` for `k < n`.
(The deviation of `X` from the invariant graph of the Riccati decoupling solves a Sylvester
equation, hence is `O(εⁿ⁺¹)`; then `F = X_c H X_c⁻¹ + O(εⁿ)`.) -/
@[tmio T, powerlib_foundation] theorem coefficients_of_subspace
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    {X : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ} {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : ∀ i j, AnalyticAt ℝ (fun ε => H ε i j) 0) {n : ℕ} {c K : ℝ}
    (hX : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖X ε - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ c * ε)
    (hinv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖Φ ε * X ε + X ε * (1 + ε • H ε)‖ ≤ K * ε ^ (n + 1))
    {k : ℕ} (hk : k < n) :
    (effCoeff (mtc Φ) k).trace = (mtc H k).trace ∧
      detCoeff (effCoeff (mtc Φ)) k = detCoeff (mtc H) k := by
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨Xr, Fe, hXr, hFa, hric, hCF, hFc, hS'c, hS'0⟩ := effective_family hΦ h0 hE
  have hEi : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul _ hE
  set g := ‖(1 + E)⁻¹‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  set xb := ‖Xr 0‖ + 1 with hxb
  set qb := ‖(Φ 0).toBlocks₁₂‖ + 1 with hqb
  set hb := ‖H 0‖ + 1 with hhb
  set fb := ‖Fe 0‖ + 1 with hfb
  have hxb0 : 0 ≤ xb := by positivity
  have hqb0 : 0 ≤ qb := by positivity
  have hhb0 : 0 < hb := by positivity
  have hQa : ∀ i j, AnalyticAt ℝ (fun ε => (Φ ε).toBlocks₁₂ i j) 0 := fun i j => hΦ _ _
  have bXr := eventually_norm_lt hXr
  have bQ := eventually_norm_lt hQa
  have bH := eventually_norm_lt hH
  have bF := eventually_norm_lt hFa
  have hη : (0 : ℝ) < 1 / (4 * (g + 1)) := by positivity
  have bS : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖(Φ ε).toBlocks₂₂ + Xr ε * (Φ ε).toBlocks₁₂ - E‖ ≤ 1 / (4 * (g + 1)) := by
    have := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
    filter_upwards [this] with ε hε
    rwa [dist_eq_norm, hS'0] at hε
  have hε₀ : (0 : ℝ) < min 1 (min (1 / (4 * (g + 1) * hb)) (1 / (2 * (|c| + 1)))) := by
    positivity
  set K₁ := 2 * (1 + 2 * qb * g * (1 + xb)) * K with hK₁
  have main : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖Fe ε - (X ε).toRows₁ * H ε * ((X ε).toRows₁)⁻¹‖ ≤ K₁ * ε ^ n ∧
      ‖(X ε).toRows₁‖ ≤ 3 / 2 ∧ ‖((X ε).toRows₁)⁻¹‖ ≤ 2 ∧ IsUnit ((X ε).toRows₁).det ∧
      ‖H ε‖ < hb ∧ ‖Fe ε‖ < fb := by
    filter_upwards [nhdsWithin_le_nhds bXr, nhdsWithin_le_nhds bQ, nhdsWithin_le_nhds bH,
      nhdsWithin_le_nhds bF, nhdsWithin_le_nhds bS, nhdsWithin_le_nhds hric, hX, hinv,
      BlockAveraging.eventually_lt_nhdsGT hε₀] with ε e1 e2 e3 e4 e5 e6 e7 e8 e9
    obtain ⟨hε0, hε1⟩ := e9
    have hεa : ε ≤ 1 := hε1.le.trans (min_le_left _ _)
    have hεb : ε ≤ 1 / (4 * (g + 1) * hb) := hε1.le.trans ((min_le_right _ _).trans
      (min_le_left _ _))
    have hεc : ε ≤ 1 / (2 * (|c| + 1)) := hε1.le.trans ((min_le_right _ _).trans
      (min_le_right _ _))
    set Xc := (X ε).toRows₁ with hXcdef
    set Xy := (X ε).toRows₂ with hXydef
    have hXc1 : ‖Xc - 1‖ ≤ 1 / 2 := by
      have e : Xc - 1 = (X ε - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).toRows₁ := by
        ext i j; simp [hXcdef, Matrix.toRows₁]
      rw [e]
      refine (BlockAveraging.norm_submatrix_le _ Sum.inl (Function.Embedding.refl _)).trans
        (e7.trans ?_)
      have : c * ε ≤ |c| * ε := mul_le_mul_of_nonneg_right (le_abs_self c) hε0.le
      rw [le_div_iff₀ (by positivity)] at hεc
      nlinarith [abs_nonneg c]
    obtain ⟨hU, hinv2, -⟩ := BlockThirdOrderClosedForm.inv_near_one hXc1
    have hXcn : ‖Xc‖ ≤ 3 / 2 := by
      have := norm_add_le (Xc - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    have hrows : (Φ ε * X ε + X ε * (1 + ε • H ε)).toRows₁ =
          (Φ ε).toBlocks₁₁ * Xc + (Φ ε).toBlocks₁₂ * Xy + Xc * (1 + ε • H ε) ∧
        (Φ ε * X ε + X ε * (1 + ε • H ε)).toRows₂ =
          (Φ ε).toBlocks₂₁ * Xc + (Φ ε).toBlocks₂₂ * Xy + Xy * (1 + ε • H ε) := by
      constructor <;> ext i j <;>
        simp [Matrix.toRows₁, Matrix.toRows₂, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, hXcdef,
          hXydef]
    have h1 : ‖(Φ ε).toBlocks₁₁ * Xc + (Φ ε).toBlocks₁₂ * Xy + Xc * (1 + ε • H ε)‖ ≤
        K * ε ^ (n + 1) := by
      rw [← hrows.1]
      exact (BlockAveraging.norm_submatrix_le _ Sum.inl (Function.Embedding.refl _)).trans e8
    have h2 : ‖(Φ ε).toBlocks₂₁ * Xc + (Φ ε).toBlocks₂₂ * Xy + Xy * (1 + ε • H ε)‖ ≤
        K * ε ^ (n + 1) := by
      rw [← hrows.2]
      exact (BlockAveraging.norm_submatrix_le _ Sum.inr (Function.Embedding.refl _)).trans e8
    have hS : g * ‖(Φ ε).toBlocks₂₂ + Xr ε * (Φ ε).toBlocks₁₂ - E‖ ≤ 1 / 4 := by
      calc _ ≤ g * (1 / (4 * (g + 1))) := mul_le_mul_of_nonneg_left e5 hg0
        _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hY : g * ‖ε • H ε‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      have h3 : ε * ‖H ε‖ ≤ 1 / (4 * (g + 1)) := by
        calc ε * ‖H ε‖ ≤ ε * hb := mul_le_mul_of_nonneg_left e3.le hε0.le
          _ ≤ 1 / (4 * (g + 1) * hb) * hb := mul_le_mul_of_nonneg_right hεb hhb0.le
          _ = 1 / (4 * (g + 1)) := by field_simp
      calc g * (ε * ‖H ε‖) ≤ g * (1 / (4 * (g + 1))) := mul_le_mul_of_nonneg_left h3 hg0
        _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hstep := block_step hε0 hg0 hxb0 hqb0 hEi le_rfl e6 (hCF ε) hS hY e1.le e2.le
      (Matrix.mul_nonsing_inv _ hU) hinv2 h1 h2
    refine ⟨hstep.trans (le_of_eq ?_), hXcn, hinv2, hU, e3, e4⟩
    rw [hK₁, pow_succ]
    field_simp
  -- traces and determinants
  obtain ⟨hFtr, hFdet, hFtc⟩ := tc_trace_det hFa
  obtain ⟨hHtr, hHdet, hHtc⟩ := tc_trace_det hH
  have btr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(Fe ε).trace - (H ε).trace| ≤ (2 * K₁) * ε ^ n := by
    filter_upwards [main] with ε hm
    obtain ⟨m1, -, -, hU, -, -⟩ := hm
    set Xc := (X ε).toRows₁
    have htr : (Xc * H ε * Xc⁻¹).trace = (H ε).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
    rw [← htr, ← Matrix.trace_sub]
    exact (abs_trace_le_two _).trans (by linarith)
  have bdet : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(Fe ε).det - (H ε).det| ≤ (2 * K₁ * (fb + 3 * hb)) * ε ^ n := by
    filter_upwards [main] with ε hm
    obtain ⟨m1, m2, m3, hU, m5, m6⟩ := hm
    set Xc := (X ε).toRows₁
    have hdet : (Xc * H ε * Xc⁻¹).det = (H ε).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
        Matrix.nonsing_inv_mul _ hU, Matrix.det_one, one_mul]
    have hM : ‖Xc * H ε * Xc⁻¹‖ ≤ 3 * hb := by
      calc ‖Xc * H ε * Xc⁻¹‖ ≤ ‖Xc * H ε‖ * ‖Xc⁻¹‖ := linfty_opNorm_mul _ _
        _ ≤ (‖Xc‖ * ‖H ε‖) * ‖Xc⁻¹‖ := by gcongr; exact linfty_opNorm_mul _ _
        _ ≤ (3 / 2 * hb) * 2 := by gcongr
        _ = 3 * hb := by ring
    rw [← hdet]
    refine (abs_det_sub_le _ _).trans ?_
    have h0 : 0 ≤ ‖Fe ε - Xc * H ε * Xc⁻¹‖ := norm_nonneg _
    have := mul_le_mul m1 (add_le_add m6.le hM) (by positivity) (h0.trans m1)
    nlinarith
  have hdtr := tc_eq_zero_of_abs_le (f := fun ε => (Fe ε).trace - (H ε).trace)
    (hFtr.sub hHtr) btr hk
  have hddet := tc_eq_zero_of_abs_le (f := fun ε => (Fe ε).det - (H ε).det)
    (hFdet.sub hHdet) bdet hk
  rw [tc_sub hFtr hHtr, (hFtc k).1, (hHtc k).1, sub_eq_zero, hFc] at hdtr
  rw [tc_sub hFdet hHdet, (hFtc k).2, (hHtc k).2, sub_eq_zero] at hddet
  refine ⟨hdtr, ?_⟩
  rw [← hddet]
  congr 1
  funext m
  exact (hFc m).symm

end Generic

/-! ## The Taylor coefficients of the harmonic exponent -/

section Polynomial

@[tmio T, powerlib_foundation] private theorem tc_cubic (a b c d : ℝ) :
    tc (fun ε => a + ε * (b + ε * (c + ε * d))) 0 = a ∧
      tc (fun ε => a + ε * (b + ε * (c + ε * d))) 1 = b ∧
      tc (fun ε => a + ε * (b + ε * (c + ε * d))) 2 = c ∧
      tc (fun ε => a + ε * (b + ε * (c + ε * d))) 3 = d := by
  have h3 : AnalyticAt ℝ (fun ε : ℝ => c + ε * d) 0 := by fun_prop
  have h2 : AnalyticAt ℝ (fun ε : ℝ => b + ε * (c + ε * d)) 0 := by fun_prop
  have h1 : AnalyticAt ℝ (fun ε : ℝ => ε * (b + ε * (c + ε * d))) 0 := by fun_prop
  have h2' : AnalyticAt ℝ (fun ε : ℝ => ε * (c + ε * d)) 0 := by fun_prop
  have h3' : AnalyticAt ℝ (fun ε : ℝ => ε * d) 0 := by fun_prop
  have s1 : ∀ k, tc (fun ε => a + ε * (b + ε * (c + ε * d))) (k + 1) =
      tc (fun ε => b + ε * (c + ε * d)) k := fun k => by
    rw [tc_add (f := fun _ => a) analyticAt_const h1, tc_const, tc_id_mul h2]; simp
  have s2 : ∀ k, tc (fun ε => b + ε * (c + ε * d)) (k + 1) = tc (fun ε => c + ε * d) k :=
    fun k => by
      rw [tc_add (f := fun _ => b) analyticAt_const h2', tc_const, tc_id_mul h3]; simp
  have s3 : ∀ k, tc (fun ε => c + ε * d) (k + 1) = tc (fun _ => d) k := fun k => by
    rw [tc_add (f := fun _ => c) analyticAt_const h3', tc_const, tc_id_mul analyticAt_const]; simp
  refine ⟨by rw [tc_zero]; ring, ?_, ?_, ?_⟩
  · rw [s1, tc_zero]; ring
  · rw [s1, s2, tc_zero]; ring
  · rw [s1, s2, s3, tc_const]; simp

@[tmio T, powerlib_foundation] private theorem analytic_gpoly
    (G₁ G₂ G₃ G₄ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    AnalyticAt ℝ (fun ε => BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε i j) 0 := by
  simp only [BlockFourthOrderClosedForm.gpoly, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

@[tmio T, powerlib_foundation] private theorem mtc_gpoly (G₁ G₂ G₃ G₄ : Matrix (Fin 2) (Fin 2) ℝ) :
    mtc (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄) 0 = G₁ ∧
      mtc (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄) 1 = G₂ ∧
      mtc (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄) 2 = G₃ ∧
      mtc (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄) 3 = G₄ := by
  have e : ∀ i j, (fun ε => BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε i j) =
      fun ε => G₁ i j + ε * (G₂ i j + ε * (G₃ i j + ε * G₄ i j)) := fun i j => by
    funext ε; simp [BlockFourthOrderClosedForm.gpoly]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> rw [mtc_apply, e i j]
  exacts [(tc_cubic _ _ _ _).1, (tc_cubic _ _ _ _).2.1, (tc_cubic _ _ _ _).2.2.1,
    (tc_cubic _ _ _ _).2.2.2]

@[tmio T, powerlib_foundation] private theorem mtc_smul_const' {m n : Type*} (c : ℝ)
    (f : ℝ → Matrix m n ℝ) (k : ℕ) : mtc (fun ε => c • f ε) k = c • mtc f k := by
  ext i j
  simp only [mtc_apply, Matrix.smul_apply, smul_eq_mul]
  exact tc_const_mul c _ k

@[tmio T, powerlib_foundation] private theorem mtc_add_id_smul {m n : Type*}
    {U f : ℝ → Matrix m n ℝ} (hU : ∀ i j, AnalyticAt ℝ (fun ε => U ε i j) 0)
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) :
    mtc (fun ε => U ε + ε • f ε) 0 = mtc U 0 ∧
      ∀ k, mtc (fun ε => U ε + ε • f ε) (k + 1) = mtc U (k + 1) + mtc f k := by
  have hεf : ∀ i j, AnalyticAt ℝ (fun ε => (ε • f ε) i j) 0 := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact analyticAt_id.mul (hf i j)
  refine ⟨?_, fun k => ?_⟩
  · rw [mtc_zero, mtc_zero]; simp
  · rw [mtc_add hU hεf, mtc_id_smul hf]

@[tmio T, powerlib_foundation] private theorem analytic_smul_const {m n : Type*} (c : ℝ)
    {f : ℝ → Matrix m n ℝ} (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (i : m) (j : n) :
    AnalyticAt ℝ (fun ε => (c • f ε) i j) 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul]; exact analyticAt_const.mul (hf i j)

@[tmio T, powerlib_foundation] private theorem analytic_add_id_smul {m n : Type*}
    {U f : ℝ → Matrix m n ℝ} (hU : ∀ i j, AnalyticAt ℝ (fun ε => U ε i j) 0)
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (i : m) (j : n) :
    AnalyticAt ℝ (fun ε => (U ε + ε • f ε) i j) 0 := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hU i j).add (analyticAt_id.mul (hf i j))

/-- **The Taylor coefficients of the harmonic exponent.** For `H(ε) = hpoly T G̃(ε) ε`,
`G̃ = gpoly G₁ G₂ G₃ G₄` (`ypoly4 (εG̃) T = I + εH`): `H` is analytic with
`H₀ = T G₁`, `H₁ = taylorN T G₁ G₂`, `H₂ = taylorN3 T G₁ G₂ G₃`, `H₃ = taylorN4 T G₁ G₂ G₃ G₄`. -/
@[tmio T, powerlib_foundation] theorem mtc_hpoly (T : ℝ) (G₁ G₂ G₃ G₄ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ i j, AnalyticAt ℝ (fun ε => BlockFourthOrderClosedForm.hpoly T
      (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε) ε i j) 0) ∧
    mtc (fun ε => BlockFourthOrderClosedForm.hpoly T
      (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε) ε) 0 = T • G₁ ∧
    mtc (fun ε => BlockFourthOrderClosedForm.hpoly T
      (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε) ε) 1 =
      BlockThirdOrderClosedForm.taylorN T G₁ G₂ ∧
    mtc (fun ε => BlockFourthOrderClosedForm.hpoly T
      (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε) ε) 2 =
      BlockThirdOrderClosedForm.taylorN3 T G₁ G₂ G₃ ∧
    mtc (fun ε => BlockFourthOrderClosedForm.hpoly T
      (BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ ε) ε) 3 =
      BlockFourthOrderClosedForm.taylorN4 T G₁ G₂ G₃ G₄ := by
  have hg := analytic_gpoly G₁ G₂ G₃ G₄
  obtain ⟨g0, g1, g2, g3⟩ := mtc_gpoly G₁ G₂ G₃ G₄
  set g := BlockFourthOrderClosedForm.gpoly G₁ G₂ G₃ G₄ with hgdef
  have hg2 : ∀ i j, AnalyticAt ℝ (fun ε => (g ε * g ε) i j) 0 := analyticAt_mul_entry hg hg
  have hg3 : ∀ i j, AnalyticAt ℝ (fun ε => (g ε * g ε * g ε) i j) 0 :=
    analyticAt_mul_entry hg2 hg
  have hg4 : ∀ i j, AnalyticAt ℝ (fun ε => (g ε * g ε * g ε * g ε) i j) 0 :=
    analyticAt_mul_entry hg3 hg
  have m2 : ∀ k, mtc (fun ε => g ε * g ε) k =
      ∑ i ∈ Finset.range (k + 1), mtc g i * mtc g (k - i) := mtc_mul hg hg
  have m3 : ∀ k, mtc (fun ε => g ε * g ε * g ε) k =
      ∑ i ∈ Finset.range (k + 1), mtc (fun ε => g ε * g ε) i * mtc g (k - i) := mtc_mul hg2 hg
  have m4 : ∀ k, mtc (fun ε => g ε * g ε * g ε * g ε) k =
      ∑ i ∈ Finset.range (k + 1), mtc (fun ε => g ε * g ε * g ε) i * mtc g (k - i) :=
    mtc_mul hg3 hg
  -- the nested layers of `hpoly`
  set C4 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => (T ^ 4 / 24) • (g ε * g ε * g ε * g ε)
  set B3 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => (T ^ 3 / 6) • (g ε * g ε * g ε) + ε • C4 ε
  set A2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => (T ^ 2 / 2) • (g ε * g ε) + ε • B3 ε
  have hC4 : ∀ i j, AnalyticAt ℝ (fun ε => C4 ε i j) 0 := analytic_smul_const _ hg4
  have hB3 : ∀ i j, AnalyticAt ℝ (fun ε => B3 ε i j) 0 :=
    analytic_add_id_smul (analytic_smul_const _ hg3) hC4
  have hA2 : ∀ i j, AnalyticAt ℝ (fun ε => A2 ε i j) 0 :=
    analytic_add_id_smul (analytic_smul_const _ hg2) hB3
  have hH : (fun ε => BlockFourthOrderClosedForm.hpoly T (g ε) ε) = fun ε => T • g ε + ε • A2 ε :=
    rfl
  obtain ⟨a0, as⟩ := mtc_add_id_smul (analytic_smul_const (m := Fin 2) T hg) hA2
  obtain ⟨b0, bs⟩ := mtc_add_id_smul (analytic_smul_const (m := Fin 2) (T ^ 2 / 2) hg2) hB3
  obtain ⟨c0, cs⟩ := mtc_add_id_smul (analytic_smul_const (m := Fin 2) (T ^ 3 / 6) hg3) hC4
  have hA2' : A2 = fun ε => (T ^ 2 / 2) • (g ε * g ε) + ε • B3 ε := rfl
  have hB3' : B3 = fun ε => (T ^ 3 / 6) • (g ε * g ε * g ε) + ε • C4 ε := rfl
  have hC4' : C4 = fun ε => (T ^ 4 / 24) • (g ε * g ε * g ε * g ε) := rfl
  refine ⟨analytic_add_id_smul (analytic_smul_const T hg) hA2, ?_, ?_, ?_, ?_⟩
  · rw [hH, a0, mtc_smul_const', g0]
  · rw [hH, as, mtc_smul_const', g1, hA2', b0, mtc_smul_const', m2]
    simp [g0, BlockThirdOrderClosedForm.taylorN]
  · rw [hH, as, mtc_smul_const', g2, hA2', bs, mtc_smul_const', hB3', c0, mtc_smul_const']
    simp only [m2, m3, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      Nat.sub_zero, Nat.sub_self, g0, g1, BlockThirdOrderClosedForm.taylorN3]
    rw [add_assoc]
  · rw [hH, as, mtc_smul_const', g3, hA2', bs, mtc_smul_const', hB3', cs, mtc_smul_const', hC4',
      mtc_smul_const']
    simp only [m2, m3, m4, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      Nat.reduceSub, Nat.sub_zero, Nat.sub_self, g0, g1, g2]
    simp only [BlockFourthOrderClosedForm.taylorN4, Matrix.add_mul, Matrix.mul_assoc]
    abel_nf

end Polynomial

/-! ## The fourth-order quantity of a block core -/

section Core

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open BlockThirdOrderClosedForm (HData coreData realify2 taylorN taylorN3 thirdK secondM)
open ThirdOrderIdentification (subG₁ subG₂ subG₃)
open BlockFourthOrderClosedForm (a4 b4 taylorN4 fourthK gpoly hpoly)

/-- The fourth-order exponent coefficient `G₄ = realify2 (a₄, b₄)` of the harmonic recursion. -/
def subG₄ (D : HData Y) : Matrix (Fin 2) (Fin 2) ℝ := realify2 (a4 D) (b4 D)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem diag_mul_blocks' (E : Matrix Y Y ℝ)
    (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fromBlocks (-1) 0 0 E * Φ = fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁)
      (E * Φ.toBlocks₂₂) := by
  rw [← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

@[tmio T, powerlib_foundation] private theorem frame_eq_monodromy (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    fromBlocks (-1) 0 0 (BlockAveraging.expS As (2 * Real.pi / ω)) *
        Periodic.monodromy (fun t => ε • BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B t)
          (2 * Real.pi / ω) 0 =
      Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω) 0 := by
  rw [diag_mul_blocks', BlockThirdOrder.monodromy_fullB_frame s d hω As A B ε]

@[tmio T, powerlib_foundation] private theorem mixedDet_smul_left' (c : ℝ)
    (M N : Matrix (Fin 2) (Fin 2) ℝ) : mixedDet (c • M) N = c * mixedDet M N := by
  simp only [Boundary.mixedDet, Matrix.trace_smul, Matrix.smul_mul, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **The fourth-order Picard quantity of a core is harmonic.** For
`BlockAveraging.fullB s d ω A_s A₁ B ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with the standard
form `F = BlockAveraging.FzcB s d ω T A_s A₁ B`, `E = e^{TA_s}` and the coefficients
`G_k = realify2 (a_k, b_k)`, `k ≤ 4`, of the harmonic recursion of
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`:
`tr (BlockAllOrders.effFourthFrame F T E) = tr (taylorN4 T G₁ G₂ G₃ G₄)` and
`BlockAllOrders.frameFourth F T E = mixedDet(taylorN T G₁ G₂, taylorN3 T G₁ G₂ G₃) +
T mixedDet(G₁, taylorN4 T G₁ G₂ G₃ G₄)`, with no boundary hypothesis. The frame family
`diag(−I, E) Φ_ε(T)` is analytic (`BlockAllOrders.frame_family`) and the fourth-order subbundle
satisfies `Φ X₀ + X₀ (I + εH) = O(ε⁵)`, `I + εH = ypoly4 (G(ε)) T`
(`BlockFourthOrderClosedForm.subX4_monodromy`), so `coefficients_of_subspace` applies with
`n = 4` (`mtc_hpoly`). -/
@[tmio T, powerlib_foundation] theorem frame_fourth_eq {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    (BlockAllOrders.effFourthFrame (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))).trace =
      (taylorN4 (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₃ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₄ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))).trace ∧
    BlockAllOrders.frameFourth (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      mixedDet (taylorN (2 * Real.pi / ω)
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
          (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))))
        (taylorN3 (2 * Real.pi / ω)
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
          (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
          (subG₃ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))) +
        2 * Real.pi / ω * mixedDet
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
          (taylorN4 (2 * Real.pi / ω)
            (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
            (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
            (subG₃ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
            (subG₄ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.FzcB s d ω T As A B with hF
  set B' := B + fromBlocks (slowFlowMatrix s d 0) 0 0 0 with hB'
  set D := coreData ω As A B' with hD
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T E := funext hmtc
  have hmono : ∀ ε, fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0 =
      Periodic.monodromy (BlockAveraging.fullB 0 0 ω As A B' ε) T 0 := fun ε => by
    rw [frame_eq_monodromy s d hω As A B ε, BlockThirdOrderClosedForm.fullB_sd]
  obtain ⟨hHa, h0, h1, h2, h3⟩ := mtc_hpoly T (subG₁ D) (subG₂ D) (subG₃ D) (subG₄ D)
  obtain ⟨C₅, -, hsub⟩ := BlockFourthOrderClosedForm.subX4_monodromy As A B' hω hρ
  obtain ⟨cX, -, hX0⟩ := BlockFourthOrderClosedForm.subX4_zero As A B' (ω := ω)
  have hinv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0 *
          BlockFourthOrderClosedForm.subX4 ω As A B' ε 0 +
        BlockFourthOrderClosedForm.subX4 ω As A B' ε 0 *
          (1 + ε • hpoly T (gpoly (subG₁ D) (subG₂ D) (subG₃ D) (subG₄ D) ε) ε)‖ ≤
        C₅ * ε ^ (4 + 1) := by
    filter_upwards [BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    rw [hmono ε, ← BlockFourthOrderClosedForm.ypoly4_smul]
    have e : BlockFourthOrderClosedForm.subG4 ω As A B' ε =
        ε • gpoly (subG₁ D) (subG₂ D) (subG₃ D) (subG₄ D) ε :=
      BlockFourthOrderClosedForm.subG4_eq ω As A B' ε
    rw [← e]
    exact hsub ε hε0 hε1.le
  have hX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖BlockFourthOrderClosedForm.subX4 ω As A B' ε 0 -
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ cX * ε := by
    filter_upwards [BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε
    exact hX0 ε hε.1.le hε.2.le
  obtain ⟨htr, hdet⟩ := coefficients_of_subspace hΨ hΨ0 hρ hHa hX hinv (n := 4) (k := 3)
    (by norm_num)
  rw [hφ, h3] at htr
  rw [hφ] at hdet
  obtain ⟨-, -, e3⟩ := BlockAllOrders.frame_effCoeff_low F hT.ne' E
  obtain ⟨-, -, -, d3⟩ := BlockAllOrders.frame_detCoeff_low F hT.ne' E
  obtain ⟨-, -, -, k3⟩ := detCoeff_low (mtc fun ε => hpoly T
    (gpoly (subG₁ D) (subG₂ D) (subG₃ D) (subG₄ D) ε) ε)
  refine ⟨by rw [← e3]; exact htr, ?_⟩
  rw [← d3, hdet, k3, h0, h1, h2, h3, mixedDet_smul_left']

/-- **The Picard fourth-order quantity in closed form, off the boundary.** For every core with
`ρ(e^{TA_s}) < 1` (notation of `frame_fourth_eq`, `δ = |a₁|² − |b₁|²`):
`frameFourth F T E = T² fourthK + T³(thirdK Re a₁ + 2 secondM Re a₂ + δ Re a₃) +
T⁴(4 secondM (Re a₁)²/3 − δ secondM/3 + 4δ Re a₁ Re a₂/3) + T⁵ δ Re a₁ (4 (Re a₁)² − δ)/12`
(`frame_fourth_eq`, `BlockFourthOrderClosedForm.taylor_fourth_harmonic`). -/
@[tmio T, powerlib_foundation] theorem frameFourth_closed_form {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    BlockAllOrders.frameFourth (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      (2 * Real.pi / ω) ^ 2 *
          fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) +
        (2 * Real.pi / ω) ^ 3 *
          (thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re +
            2 * secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a2.re +
            (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
              ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a3.re) +
        (2 * Real.pi / ω) ^ 4 *
          (4 * secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re ^ 2 / 3 -
            (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
              ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) *
              secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) / 3 +
            4 * (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
              ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re *
              (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a2.re / 3) +
        (2 * Real.pi / ω) ^ 5 *
          (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
            ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2) *
          (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re *
          (4 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re ^ 2 -
            (‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
              ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2)) /
          12 := by
  rw [(frame_fourth_eq hω As A B hρ).2]
  exact BlockFourthOrderClosedForm.taylor_fourth_harmonic _ _

/-- **`T² fourthK = frameFourth` on the fourth-order boundary.** For every core with
`ρ(e^{TA_s}) < 1`, on `|a₁| = |b₁|`, `secondM = 0` and `thirdK = 0`
(`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`):
`BlockAllOrders.frameFourth F T E = T² fourthK D`. -/
@[tmio T, powerlib_foundation] theorem frameFourth_eq_fourthK {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0)
    (hk : thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    BlockAllOrders.frameFourth (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      (2 * Real.pi / ω) ^ 2 *
        fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) := by
  rw [frameFourth_closed_form hω As A B hρ, hb, hm, hk]
  ring

/-- **The critical exponent of a core to third order on the fourth-order boundary.** For
`BlockAveraging.fullB s d ω A_s A₁ B ε` with `ρ(e^{TA_s}) < 1`, on `Re a₁ ≠ 0`, `|a₁| = |b₁|`,
`secondM = 0`, `thirdK = 0` (`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`), the
Taylor coefficients `κₖ = BlockAllOrders.frameKappa F T E k` of the critical exponent are
`κ₀ = κ₁ = κ₂ = 0` and `κ₃ = T fourthK D/(2 Re a₁)` (`BlockAllOrders.frameKappa_low`:
`κ₃ = frameFourth/(T tr F̄₁₁)`, `frameFourth_eq_fourthK`). -/
@[tmio T, powerlib_foundation] theorem frameKappa_fourth {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re ≠ 0)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0)
    (hk : thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    (∀ j < 3, BlockAllOrders.frameKappa (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
    BlockAllOrders.frameKappa (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 3 =
      2 * Real.pi / ω * fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) /
        (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨h1, -⟩ := ThirdOrderIdentification.frame_subbundle_eq (s := s) (d := d) hω As A B hρ
  rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.trace_realify2] at h1
  have hmix := ThirdOrderIdentification.frame_mixed_closed_form (s := s) (d := d) hω As A B hρ
  have h3 := ThirdOrderIdentification.frameThird_eq_thirdK hω As A B hρ hb hm
  have h4 := frameFourth_eq_fourthK hω As A B hρ hb hm hk
  set T := 2 * Real.pi / ω with hTdef
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  have hδ : ‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2 = 0 := by rw [hb, sub_self]
  rw [hm, hδ, mul_zero, mul_zero, add_zero] at hmix
  rw [hk, mul_zero] at h3
  have htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, BlockAveraging.FzcB s d ω T As A B t).toBlocks₁₁.trace ≠ 0 :=
    by rw [h1]; exact mul_ne_zero two_ne_zero ha
  obtain ⟨k1, k2, k3⟩ := BlockAllOrders.frameKappa_low (BlockAveraging.FzcB s d ω T As A B) hT.ne'
    (BlockAveraging.expS As T) htr
  refine ⟨fun j hj => ?_, ?_⟩
  · interval_cases j
    · simp [BlockAllOrders.frameKappa, kappaCoeff]
    · rw [k1, hmix, zero_div]
    · rw [k2 hmix, h3, zero_div]
  · rw [k3 hmix h3, h4, h1]
    field_simp

/-- **A block core on its fourth-order boundary, decided at fourth order.** For
`BlockAveraging.fullB s d ω A_s A₁ B ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with the
coefficients `a_k`, `b_k` of the harmonic recursion of
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`: on the first-order boundary
`|a₁| = |b₁|`, `Re a₁ < 0`, with `secondM D = 0` and `thirdK D = 0` (the second- and third-order
quantities vanish), the sign of
`fourthK = 2 Re(a₂ā₃ − b₂b̄₃) + 2 Re(a₁ā₄ − b₁b̄₄)` decides: `fourthK > 0` puts every Floquet
multiplier inside the unit circle and `fourthK < 0` gives Floquet instability, for all small
`ε > 0` (`BlockAllOrders.core_all_orders` at `k = 3`, `frameKappa_fourth`). -/
@[tmio T, powerlib_foundation] theorem core_fourth_order_sd {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0)
    (hk : thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    (0 < fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨ha', hδ⟩ := ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ
  have hs : 0 < s - BlockAveraging.shiftRe B := by linarith
  have hbd : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2 := by
    have : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 -
        ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2 = 0 := by
      rw [hb, sub_self]
    linarith
  obtain ⟨hk0, hk3⟩ := frameKappa_fourth hω As A B hρ ha.ne hb hm hk
  have hv := BlockAllOrders.core_all_orders hω As A B hs hbd hρ hk0
  rw [hk3] at hv
  refine ⟨fun hK => hv.1 ?_, fun hK => hv.2 ?_⟩
  · exact div_neg_of_pos_of_neg (mul_pos hT hK) (by linarith)
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hT hK) (by linarith)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem det_eq_zero_of_mem_spectrum [DecidableEq Y]
    {M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {μ : ℝ}
    (h : (μ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - M).det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map] at h
  have h2 : Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ μ) M.charpoly = 0 := by
    simpa using h
  rw [Polynomial.eval₂_at_apply] at h2
  have h3 : M.charpoly.eval μ = 0 := (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])
  rwa [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at h3

set_option maxHeartbeats 1000000 in
/-- **The critical Floquet multiplier of a core at fourth order.** For
`BlockAveraging.fullB s d ω A_s A₁ B ε` with `ρ(e^{TA_s}) < 1` on the fourth-order boundary
(`Re a₁ < 0`, `|a₁| = |b₁|`, `secondM = 0`, `thirdK = 0`,
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`) there is `K` such that for all
small `ε > 0` the monodromy has a real eigenvalue
`μ_c = −1 − (T fourthK/(2 Re a₁)) ε⁴ + O(ε⁵)` (error `≤ Kε⁵`, `T = 2π/ω`): `fourthK` is, up to
the factor `−T/(2 Re a₁) > 0`, the `ε⁴` coefficient of the critical multiplier
(`CriticalBranch.critical_branch` for the analytic frame family, `μ_c = −1 − εκ(ε)`,
`κ(ε) = κ₃ε³ + O(ε⁴)`, `frameKappa_fourth`). -/
@[tmio T, powerlib_foundation] theorem core_critical_multiplier_fourth {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0)
    (hk : thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
        Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω *
          fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) /
          (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re) * ε ^ 4)| ≤
        K * ε ^ 5 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  obtain ⟨hk0, hk3⟩ := frameKappa_fourth hω As A B hρ ha.ne hb hm hk
  obtain ⟨h1, h2, -⟩ := ThirdOrderIdentification.frame_subbundle_eq (s := s) (d := d) hω As A B hρ
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.FzcB s d ω T As A B with hF
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set κ₃ := T * fourthK D / (2 * D.a1.re) with hκ₃
  rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.trace_realify2] at h1
  rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.det_realify2, hb, sub_self] at h2
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T E := funext hmtc
  have hdet' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).det = 0 := by
    rw [hφ, BlockAllOrders.frame_effCoeff_zero F hT.ne' E, Matrix.det_smul, h2, mul_zero]
  have htr' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).trace < 0 := by
    rw [hφ, BlockAllOrders.frame_effCoeff_zero F hT.ne' E, Matrix.trace_smul, smul_eq_mul, h1]
    nlinarith
  obtain ⟨κ, hκa, -, hκc, hmem, -⟩ := critical_branch hΨ hΨ0 hρ hdet' htr'
  rw [hφ] at hκc
  have hκk : ∀ j, tc κ j = BlockAllOrders.frameKappa F T E j := hκc
  -- the Taylor bound `κ(ε) = κ₃ ε³ + O(ε⁴)`
  have hp : HasFPowerSeriesAt κ (FormalMultilinearSeries.ofScalars ℝ (tc κ)) 0 :=
    hκa.hasFPowerSeriesAt
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow 4).bound
  have hpart : ∀ y : ℝ, (FormalMultilinearSeries.ofScalars ℝ (tc κ)).partialSum 4 y =
      κ₃ * y ^ 3 := by
    intro y
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hκk, hk0 0 (by norm_num),
      hk0 1 (by norm_num), hk0 2 (by norm_num), hk3]
    ring
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with
    ε hεC hεm hε0
  have hε0' : (0 : ℝ) < ε := hε0
  refine ⟨-1 - ε * κ ε, ?_, ?_⟩
  · rw [← frame_eq_monodromy s d hω As A B ε]
    exact det_eq_zero_of_mem_spectrum hεm
  · rw [zero_add, hpart ε, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_abs, abs_of_pos hε0'] at hεC
    have e : -1 - ε * κ ε - (-1 - κ₃ * ε ^ 4) = -(ε * (κ ε - κ₃ * ε ^ 3)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hε0']
    calc ε * |κ ε - κ₃ * ε ^ 3| ≤ ε * (|C| * ε ^ 4) :=
          mul_le_mul_of_nonneg_left (hεC.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (by positivity))) hε0'.le
      _ = |C| * ε ^ 5 := by ring

/-- **The fourth-order verdict in physical coordinates.** Let `Q A₀c P = diag(base(0, ω/2), A_s)`
(`P Q = Q P = 1`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`) and let the modal data
`D = coreData ω A_s (Q A₁ P) (Q A₀' P)` lie on the fourth-order boundary `|a₁| = |b₁|`,
`Re a₁ < 0`, `secondM D = thirdK D = 0`. Then `fourthK D > 0` gives every Floquet multiplier of
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside the unit circle and `fourthK D < 0` Floquet instability,
for all small `ε > 0` (`core_fourth_order_sd`, `BlockThirdOrderClosedForm.physical_transfer`). -/
@[tmio T, powerlib_foundation] theorem physical_fourth_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω : ℝ} (hω : 0 < ω) {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (As : Matrix Y Y ℝ) (hA0 : Q * A0c * P = fromBlocks (TwoToOne.base 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re < 0)
    (hb : ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)).a1‖ =
      ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).b1‖)
    (hm : secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)) = 0)
    (hk : thirdK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)) = 0) :
    (0 < fourthK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (fourthK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 ω ε) (2 * Real.pi / ω)) := by
  have e : Q * A0' * P + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = Q * A0' * P := by
    have h0 : slowFlowMatrix 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
    rw [h0, fromBlocks_zero, add_zero]
  have hsd := core_fourth_order_sd (s := 0) (d := 0) hω As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) hρ (by rwa [e])
    (by rwa [e]) (by rwa [e]) (by rwa [e])
  rw [e] at hsd
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  exact ⟨fun h => t1 (hsd.1 h), fun h => t2 (hsd.2 h)⟩

end Core

end powerlib.ParametricResonance.FourthOrderIdentification
