import theorem.ParametricResonance.BlockAllOrdersHarmonic
import theorem.ParametricResonance.FourthOrderIdentification

/-! # Block cores at every order: the critical exponent in harmonic closed form

`BlockAllOrders.core_all_orders` decides a block core `BlockAveraging.fullN s d ω A_s A₁ B 0 ε`
(`T = 2π/ω`, `ρ(e^{TA_s}) < 1`) on its first-order boundary at every order by the first
nonvanishing coefficient `κₖ = frameKappa F T E k` of the critical exponent, a function of the
Picard terms of the standard form `F` and of `E = e^{TA_s}`. This file identifies every `κₖ` with
the harmonic recursion at every order of
`theorem/ParametricResonance/BlockAllOrdersHarmonic.lean`
(`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`, `G_k = realify2 (a_k, b_k)`):

* the harmonic decisive quantities of graded data `harmG G k = detCoeff (G_{·+1}) k`, the `εᵏ`
  coefficient of `det(∑ εʲ G_{j+1})`, and `harmK D k = harmG (ofHData D) k`; explicitly
  `harmK D k = ∑_{i ≤ k} Re(a_{i+1} ā_{k−i+1} − b_{i+1} b̄_{k−i+1})` (`harmK_eq`, from
  `detCoeff_realify2` for every pair of sequences), with `harmK 0 = |a₁|² − |b₁|²`,
  `harmK 1 = 2 secondM`, `harmK 2 = thirdK`, `harmK 3 = fourthK` (`harmK_low`), and the
  fifth-order quantity
  `harmK 4 = 2 Re(a₁ā₅ − b₁b̄₅) + 2 Re(a₂ā₄ − b₂b̄₄) + |a₃|² − |b₃|²`;
* the harmonic exponent `H(ε) = hS N T G̃(ε) ε` (`I + εH = ypolyS N (εG̃) T`, `G̃ = G.gG N`) of
  every graded data `G`: `detCoeff H k = T² ∑_{i ≤ k} harmG G i · q_{k−i}` with `q₀ = 1`
  (`detCoeff_hS`,
  `tc_det_QS_zero`; `H = T G̃ Q`, `det H = T² det G̃ det Q`), `conv_boundary`;
* at every order `N` the frame and the harmonic coefficients agree, `tr Fₖ = tr Hₖ` and
  `detCoeff F k = detCoeff H k` for `k < N` (`frame_eq_harmonic`, through
  `FourthOrderIdentification.coefficients_of_subspace` and `GradedHarmonic.GData.subXG_monodromy`
  for `ofHData D`, `BlockAllOrdersHarmonic.modM_ofHData`); hence every `κₖ` in harmonic closed form
  (`frameKappa_eq_harmonic`), `τ₀ = 2T Re a₁` (`frame_trace_zero`);
* on the boundaries: the frame coefficients below `k` vanish exactly when `harmK D i`, `i < k`,
  do, and then `detCoeff F k = T² harmK D k` (`frame_detCoeff_harmonic`); with
  `harmK D 0 = 0`, `κ₁ = … = κ_{k−1} = 0` iff `harmK D 1 = … = harmK D (k−1) = 0`
  (`frameKappa_boundary_iff`), and then `κₖ = T harmK D k/(2 Re a₁)` (`frameKappa_harmonic`);
* the verdict at every order (`core_all_orders_harmonic`): with `Re a₁ < 0`, the first
  nonvanishing `harmK D k` (`k ≥ 1`) decides, positive Schur stable and negative Floquet unstable,
  for all small `ε > 0`; the critical multiplier is
  `μ_c = −1 − (T harmK D k/(2 Re a₁)) ε^{k+1} + O(ε^{k+2})`
  (`core_critical_multiplier_harmonic`; in physical coordinates `physical_all_orders_harmonic`);
  if every `harmK D k` vanishes, `−1` is an exact multiplier (`core_flat_harmonic`). No
  `e^{TA_s}` enters. The orders `k = 2`, `3` are the third- and fourth-order verdicts
  (`harmK D 2 = thirdK`, `harmK D 3 = fourthK`), stated through these theorems only.

Scope.
* Generic: the block cores of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` on
  `Fin 2 ⊕ Y` (`Y` finite) with damping `s` and detuning `d` of the pair, a stable block `A_s` with
  `ρ(e^{TA_s}) < 1`, the modulation `ε Re{A₁ e^{jωt}}` and the constant `εB`, `ω > 0`; every
  order `k`; the verdicts for all small `ε > 0` (the size of the neighbourhood depends on `k`).
* The flat case (every `harmK D k = 0`): `−1` is an exact multiplier for all small `ε > 0`, with
  no multiplier of modulus `> 1` (`core_flat_harmonic`). Physical coordinates
  (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`): `physical_all_orders_harmonic`.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/BlockFourthOrderClosedForm.lean` and
`theorem/ParametricResonance/FourthOrderIdentification.lean` (fifth and higher orders), the
wave-11 question of this library; `FourthOrderIdentification.coefficients_of_subspace`,
`FourthOrderIdentification.tc_trace_det`, `CriticalBranch.critical_branch`,
`CriticalBranch.kappaCoeff_vanish_iff`, `CriticalBranch.kappaCoeff_eq_of_vanish`,
`BlockAllOrders.frame_family`, `BlockAllOrders.frame_effCoeff_zero`,
`BlockAllOrders.core_all_orders`, `ThirdOrderIdentification.frame_subbundle_eq`,
`ThirdOrderIdentification.first_order_data`.

Results.
* `harmG`, `harmK`, `detCoeff_realify2`, `harmK_eq`, `harmK_low` — the harmonic decisive
  quantities.
* `analytic_polyM`, `mtc_polyM`, `mtc_gG`, `analytic_poly`, `detCoeff_congr`,
  `detCoeff_hS_of_analytic`, `detCoeff_hS`, `tc_det_QS_zero`, `conv_boundary` — the harmonic
  exponent.
* `frame_eq_harmonic`, `frame_trace_zero`, `frame_detCoeff_harmonic`, `kappaCoeff_congr`,
  `frameKappa_eq_harmonic` — the identification at every order.
* `frameKappa_harmonic`, `frameKappa_boundary_iff`, `core_all_orders_harmonic`,
  `core_critical_multiplier_harmonic`, `core_flat_harmonic`, `physical_all_orders_harmonic` — the
  verdict at every order.

Corrections.
* On the `k`-th order boundary `κₖ = δₖ/τ₀` (`CriticalBranch.kappaCoeff_low`) is
  `T harmK D k/(2 Re a₁)`, with the constant `1` between the frame quantity and `T² harmK D k`
  only on that boundary; off it `detCoeff F k = T² ∑_{i ≤ k} harmK i q_{k−i}`.
* The harmonic boundaries are nested sums of `Re(a_i ā_j − b_i b̄_j)`, not conditions on the
  individual coefficients: `harmK D k` involves `a₁ … a_{k+1}`, `b₁ … b_{k+1}`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.AllOrdersIdentification

open Matrix Complex Set Filter Topology Finset
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open CriticalBranch
open BlockThirdOrderClosedForm (HData coreData realify2 thirdK secondM modU modV)
open GradedHarmonic
open BlockAllOrdersHarmonic

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The harmonic decisive quantities -/

/-- The harmonic decisive quantities of graded data: the `εᵏ` coefficient of
`det(∑ εʲ G_{j+1})`, `G_j = realify2 (a_j, b_j)`. -/
def harmG (G : GData Y) (k : ℕ) : ℝ :=
  detCoeff (fun j => realify2 (G.aG (j + 1)) (G.bG (j + 1))) k

/-- **The harmonic decisive quantity of order `k + 1`**: `harmG` of the harmonic data read as
graded data, the `εᵏ` coefficient of `det G̃(ε)`, `G̃ = ∑_{j} εʲ G_{j+1}`,
`G_j = realify2 (a_j, b_j)`; explicitly `∑_{i+j = k+2, i, j ≥ 1} Re(a_i ā_j − b_i b̄_j)`
(`harmK_eq`): `harmK 0 = |a₁|² − |b₁|²`, `harmK 1 = 2 secondM`, `harmK 2 = thirdK`,
`harmK 3 = fourthK` (`harmK_low`). -/
def harmK (D : HData Y) (k : ℕ) : ℝ := harmG (ofHData D) k

omit [Fintype Y] [DecidableEq Y] in
/-- `detCoeff f k` depends only on `f 0 … f k`. -/
@[tmio T, powerlib_foundation] theorem detCoeff_congr {f f' : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {k : ℕ} (h : ∀ j ≤ k, f j = f' j) : detCoeff f k = detCoeff f' k := by
  unfold detCoeff
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega), h (k - i) (by omega)]

omit [Fintype Y] [DecidableEq Y] in
/-- **The determinant coefficients of a sequence `realify2 (a_j, b_j)` explicitly**:
`detCoeff (realify2 (a, b)) k = ∑_{i ≤ k} Re(a_i ā_{k−i} − b_i b̄_{k−i})`. -/
@[tmio T, powerlib_foundation] theorem detCoeff_realify2 (a b : ℕ → ℂ) (k : ℕ) :
    detCoeff (fun j => realify2 (a j) (b j)) k = ∑ i ∈ range (k + 1),
      ((a i * star (a (k - i))).re - (b i * star (b (k - i))).re) := by
  set X : ℕ → ℝ := fun i => (b i).re * (a (k - i)).re + (b i).im * (a (k - i)).im -
    ((a i).re * (b (k - i)).re + (a i).im * (b (k - i)).im) with hX
  have hX0 : ∑ i ∈ range (k + 1), X i = 0 := by
    have hr := Finset.sum_range_reflect X (k + 1)
    have hneg : ∑ j ∈ range (k + 1), X (k + 1 - 1 - j) = -∑ j ∈ range (k + 1), X j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      simp only [hX, show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
      ring
    linarith
  rw [detCoeff, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hX0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [realify2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hX]
  ring

/-- **`harmK` explicitly**: `harmK D k = ∑_{i ≤ k} Re(a_{i+1} ā_{k−i+1} − b_{i+1} b̄_{k−i+1})`. -/
@[tmio T, powerlib_foundation] theorem harmK_eq (D : HData Y) (k : ℕ) :
    harmK D k = ∑ i ∈ range (k + 1), ((aS D (i + 1) * star (aS D (k - i + 1))).re -
      (bS D (i + 1) * star (bS D (k - i + 1))).re) :=
  detCoeff_realify2 (fun i => aS D (i + 1)) (fun i => bS D (i + 1)) k

/-- **The first harmonic decisive quantities are the named ones**: `harmK 0 = |a₁|² − |b₁|²`
(the first-order boundary), `harmK 1 = 2 secondM`, `harmK 2 = thirdK`,
`harmK 3 = BlockFourthOrderClosedForm.fourthK`. -/
@[tmio T, powerlib_foundation] theorem harmK_low (D : HData Y) :
    harmK D 0 = ‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2 ∧ harmK D 1 = 2 * secondM D ∧ harmK D 2 = thirdK D ∧
      harmK D 3 = BlockFourthOrderClosedForm.fourthK D := by
  obtain ⟨-, -, -, a1, a2, a3, a4, b1, b2, b3, b4, -⟩ := cS_low D
  obtain ⟨d0, d1, d2, d3⟩ := detCoeff_low (fun j => realify2 (aS D (j + 1)) (bS D (j + 1)))
  simp only [zero_add, Nat.reduceAdd] at d0 d1 d2 d3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show harmK D 0 = _ from d0, a1, b1, BlockThirdOrderClosedForm.det_realify2]
  · rw [show harmK D 1 = _ from d1, a1, b1, a2, b2, BlockThirdOrderClosedForm.mixedDet_realify2,
      secondM]
    ring
  · rw [show harmK D 2 = _ from d2, a1, b1, a2, b2, a3, b3,
      BlockThirdOrderClosedForm.det_realify2, BlockThirdOrderClosedForm.mixedDet_realify2, thirdK]
    ring
  · rw [show harmK D 3 = _ from d3, a1, b1, a2, b2, a3, b3, a4, b4,
      BlockThirdOrderClosedForm.mixedDet_realify2,
      BlockThirdOrderClosedForm.mixedDet_realify2, BlockFourthOrderClosedForm.fourthK]
    ring

/-! ## The Taylor coefficients of the harmonic exponent at every order -/

section Polynomial

@[tmio T, powerlib_foundation] private theorem tc_pow_mul (j : ℕ) (c : ℝ) (k : ℕ) :
    tc (fun ε => ε ^ j * c) k = if k = j then c else 0 := by
  induction j generalizing k with
  | zero =>
    have e : (fun ε : ℝ => ε ^ 0 * c) = fun _ => c := by funext ε; ring
    rw [e, tc_const]
  | succ j ih =>
    have e : (fun ε : ℝ => ε ^ (j + 1) * c) = fun ε => ε * (ε ^ j * c) := by funext ε; ring
    rw [e]
    rcases k with _ | k
    · rw [tc_id_mul_zero]; simp
    · rw [tc_id_mul (by fun_prop), ih]; simp

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem polyM_entry (C : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (i j : Fin 2) : (fun ε : ℝ => (∑ l ∈ range N, ε ^ l • C l) i j) =
      fun ε => ∑ l ∈ range N, ε ^ l * C l i j := by
  funext ε; simp [Matrix.sum_apply]

omit [Fintype Y] [DecidableEq Y] in
/-- The entries of a matrix polynomial `∑_{l < N} εˡ C_l` are analytic. -/
@[tmio T, powerlib_foundation] theorem analytic_polyM (C : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (i j : Fin 2) : AnalyticAt ℝ (fun ε : ℝ => (∑ l ∈ range N, ε ^ l • C l) i j) 0 := by
  rw [polyM_entry]
  exact Finset.analyticAt_fun_sum _ fun l _ => by fun_prop

omit [Fintype Y] [DecidableEq Y] in
/-- The Taylor coefficients of a matrix polynomial `∑_{l < N} εˡ C_l` are `C_k` for `k < N` and
`0` beyond. -/
@[tmio T, powerlib_foundation] theorem mtc_polyM (C : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (N k : ℕ) :
    mtc (fun ε : ℝ => ∑ l ∈ range N, ε ^ l • C l) k = if k < N then C k else 0 := by
  ext i j
  rw [mtc_apply, polyM_entry, tc_sum _ (fun l _ => by fun_prop)]
  simp only [tc_pow_mul]
  rw [Finset.sum_ite_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Finset.mem_range.mp h1) h2
  · exact absurd (Finset.mem_range.mpr h2) h1
  · rfl

@[tmio T, powerlib_foundation] private theorem analytic_gG (G : GData Y) (N : ℕ) (i j : Fin 2) :
    AnalyticAt ℝ (fun ε => G.gG N ε i j) 0 :=
  analytic_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1))) N i j

/-- The Taylor coefficients of `G̃(ε) = G.gG N ε` are `G_{k+1}` for `k < N` and `0` beyond. -/
@[tmio T, powerlib_foundation] theorem mtc_gG (G : GData Y) (N k : ℕ) :
    mtc (G.gG N) k = if k < N then realify2 (G.aG (k + 1)) (G.bG (k + 1)) else 0 :=
  mtc_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1))) N k

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem analytic_pow {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (n : ℕ) :
    ∀ i j, AnalyticAt ℝ (fun ε => (f ε ^ n) i j) 0 := by
  induction n with
  | zero => intro i j; simp only [pow_zero]; exact analyticAt_const
  | succ n ih =>
    intro i j
    simp only [pow_succ]
    exact analyticAt_mul_entry ih hf i j

omit [Fintype Y] [DecidableEq Y] in
/-- The entries of `∑_{k < N} c_k εᵏ f(ε)^{e_k}` are analytic when those of `f` are. -/
@[tmio T, powerlib_foundation] theorem analytic_poly {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (N : ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) :
    ∀ i j, AnalyticAt ℝ (fun ε => (∑ k ∈ range N, c k • (ε ^ k • f ε ^ e k)) i j) 0 := by
  intro i j
  have h : (fun ε => (∑ k ∈ range N, c k • (ε ^ k • f ε ^ e k)) i j) =
      fun ε => ∑ k ∈ range N, c k * (ε ^ k * (f ε ^ e k) i j) := by
    funext ε; simp [Matrix.sum_apply]
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    analyticAt_const.mul ((analyticAt_id.pow k).mul (analytic_pow hf (e k) i j))

/-- **The determinant of a harmonic exponent.** For every `g(ε)` with entries analytic at `0`
and `H(ε) = hS N T g(ε) ε` (`I + εH = ypolyS N (εg) T`):
`detCoeff H k = T² ∑_{i ≤ k} detCoeff g i · q_{k−i}`, `q_j` the Taylor coefficients of
`det QS N T g(ε) ε` (`H = T g QS`). -/
@[tmio T, powerlib_foundation] theorem detCoeff_hS_of_analytic
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hg : ∀ i j, AnalyticAt ℝ (fun ε => g ε i j) 0)
    (T : ℝ) (N k : ℕ) :
    detCoeff (mtc fun ε => hS N T (g ε) ε) k =
      T ^ 2 * ∑ i ∈ range (k + 1),
        detCoeff (mtc g) i * tc (fun ε => (QS N T (g ε) ε).det) (k - i) := by
  have hH : ∀ i j, AnalyticAt ℝ (fun ε => hS N T (g ε) ε i j) 0 := analytic_poly hg N _ _
  have hQ : ∀ i j, AnalyticAt ℝ (fun ε => QS N T (g ε) ε i j) 0 := analytic_poly hg N _ _
  obtain ⟨-, -, hHtc⟩ := FourthOrderIdentification.tc_trace_det hH
  obtain ⟨-, hgd, hgtc⟩ := FourthOrderIdentification.tc_trace_det hg
  obtain ⟨-, hQd, -⟩ := FourthOrderIdentification.tc_trace_det hQ
  have e : (fun ε => (hS N T (g ε) ε).det) =
      fun ε => T ^ 2 * ((g ε).det * (QS N T (g ε) ε).det) := by
    funext ε
    rw [hS_eq_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin]
  rw [← (hHtc k).2, e, tc_const_mul, tc_mul hgd hQd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hgtc i).2]

/-- **The determinant of the harmonic exponent.** For graded data `G`,
`H(ε) = hS N T G̃(ε) ε` (`I + εH = ypolyS N (εG̃) T`, `G̃ = G.gG N`) and `k < N`:
`detCoeff H k = T² ∑_{i ≤ k} harmG G i · q_{k−i}`, `q_j` the Taylor coefficients of
`det QS N T G̃(ε) ε` (`q₀ = 1`, `tc_det_QS_zero`; `H = T G̃ Q`, `det H = T² det G̃ det Q`). -/
@[tmio T, powerlib_foundation] theorem detCoeff_hS (G : GData Y) (T : ℝ) {N k : ℕ} (hk : k < N) :
    detCoeff (mtc fun ε => hS N T (G.gG N ε) ε) k =
      T ^ 2 * ∑ i ∈ range (k + 1),
        harmG G i * tc (fun ε => (QS N T (G.gG N ε) ε).det) (k - i) := by
  rw [detCoeff_hS_of_analytic (analytic_gG G N)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [harmG]
  congr 1
  refine detCoeff_congr fun j hj => ?_
  simp [mtc_gG, show j < N by omega]

@[tmio T, powerlib_foundation] theorem tc_det_QS_zero (G : GData Y) (T : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    tc (fun ε => (QS N T (G.gG N ε) ε).det) 0 = 1 := by
  rw [tc_zero, QS_zero hN, Matrix.det_one]

omit [Fintype Y] [DecidableEq Y] in
/-- **A convolution with a unit**: if `q₀ = 1`, the first nonvanishing terms of `h` and of
`∑_{i ≤ j} hᵢ q_{j−i}` have the same order and value. -/
@[tmio T, powerlib_foundation] theorem conv_boundary (h q : ℕ → ℝ) (hq : q 0 = 1) (k : ℕ) :
    ((∀ i < k, h i = 0) ↔ ∀ j < k, ∑ i ∈ range (j + 1), h i * q (j - i) = 0) ∧
      ((∀ i < k, h i = 0) → ∑ i ∈ range (k + 1), h i * q (k - i) = h k) := by
  have last : ∀ j, (∀ i < j, h i = 0) → ∑ i ∈ range (j + 1), h i * q (j - i) = h j := by
    intro j hj
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [hj i (Finset.mem_range.mp hi), zero_mul], Nat.sub_self, hq, mul_one, zero_add]
  refine ⟨⟨fun hk j hj => ?_, fun hc => ?_⟩, last k⟩
  · rw [last j fun i hi => hk i (by omega)]; exact hk j hj
  · intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rw [← last i fun l hl => ih l hl (by omega)]
      exact hc i hi

end Polynomial

/-! ## The identification at every order -/

section Core

set_option maxHeartbeats 1000000 in
/-- **The frame (Picard) and the harmonic coefficients agree at every order.** For
`BlockAveraging.fullN s d ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`), the standard
form `F = BlockAveraging.Fzc s d ω T A_s A₁ B`, `E = e^{TA_s}`, the harmonic recursion of
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))` and every order `N`: the effective
coefficients of the frame family (`BlockAllOrders.frameCoeff`) and those of the harmonic exponent
`H(ε) = hS N T G̃(ε) ε` (`I + εH = ypolyS N (εG̃) T`) have the same traces and `detCoeff` below
`N` (`FourthOrderIdentification.coefficients_of_subspace` with the subbundle of order `N`,
`GradedHarmonic.GData.subXG_monodromy` for `G̃ = (ofHData D).gG N`). -/
@[tmio T, powerlib_foundation] theorem frame_eq_harmonic {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (N : ℕ) {k : ℕ} (hk : k < N) :
    (effCoeff (BlockAllOrders.frameCoeff (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) k).trace =
      (mtc (fun ε => hS N (2 * Real.pi / ω)
        ((ofHData (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))).gG N ε) ε)
          k).trace ∧
    detCoeff (effCoeff (BlockAllOrders.frameCoeff
        (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)))) k =
      detCoeff (mtc (fun ε => hS N (2 * Real.pi / ω)
        ((ofHData (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))).gG N ε) ε))
          k := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc s d ω hT.le As A B
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.Fzc s d ω T As A B with hF
  set B' := B + fromBlocks (slowFlowMatrix s d 0) 0 0 0 with hB'
  set D := coreData ω As A B' with hD
  set G := ofHData D with hG
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T E := funext hmtc
  have hmono : ∀ ε, fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0 =
      Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B' 0 ε) T 0 := fun ε => by
    rw [BlockAveraging.fromBlocks_neg_one_mul,
      ← BlockAveraging.monodromy_fullB_frame s d hω As A B ε, BlockThirdOrderClosedForm.fullB_sd]
  have hHa : ∀ i j, AnalyticAt ℝ (fun ε => hS N T (G.gG N ε) ε i j) 0 :=
    analytic_poly (analytic_gG G N) N _ _
  have hν : G.ν ≠ 0 := div_ne_zero hω.ne' two_ne_zero
  have hνT : G.ν * T = Real.pi := by simp only [hG, hD, ofHData, coreData, hTdef]; field_simp
  have h𝒜 : ∀ ε t, modU * (BlockAveraging.fullN 0 0 ω As A B' 0 ε t).map (algebraMap ℝ ℂ) *
      modV = G.modM (N + 1) ε t := fun ε t =>
    (BlockThirdOrderClosedForm.fullB_modal ω As A B' ε t).trans (modM_ofHData D N ε t).symm
  obtain ⟨C, -, hsub⟩ := GData.subXG_monodromy hν
    (BlockThirdOrderClosedForm.resolvent_of_spectralRadius hω hρ) hT hνT N N.le_succ h𝒜
  obtain ⟨cX, -, hX0⟩ := G.subXG_zero N
  have hinv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0 * G.subXG N ε 0 +
        G.subXG N ε 0 * (1 + ε • hS N T (G.gG N ε) ε)‖ ≤ C * ε ^ (N + 1) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    rw [hmono ε, ← ypolyS_smul, ← G.subGG_eq]
    exact hsub ε hε0 hε1.le
  have hX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖G.subXG N ε 0 -
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ cX * ε := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    exact hX0 ε hε.1.le hε.2.le
  have h := FourthOrderIdentification.coefficients_of_subspace hΨ hΨ0 hρ hHa hX hinv hk
  rwa [hφ] at h

/-- **The trace of the first-order effective matrix**: `τ₀ = T tr F̄₁₁ = 2T Re a₁`. -/
@[tmio T, powerlib_foundation] theorem frame_trace_zero {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    (effCoeff (BlockAllOrders.frameCoeff (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) 0).trace =
      2 * Real.pi / ω *
        (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨h1, -⟩ := ThirdOrderIdentification.frame_subbundle_eq (s := s) (d := d) hω As A B hρ
  rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.trace_realify2] at h1
  rw [BlockAllOrders.frame_effCoeff_zero _ hT.ne', Matrix.trace_smul, smul_eq_mul, h1]

/-- **The frame determinant coefficients on a harmonic boundary.** For every core with
`ρ(e^{TA_s}) < 1` (notation of `frame_eq_harmonic`) and every `k`: if `harmK D i = 0` for
`i < k`, then `detCoeff (effCoeff (frameCoeff F T E)) i = 0` for `i < k` and
`detCoeff (effCoeff (frameCoeff F T E)) k = T² harmK D k`; conversely the vanishing of the frame
coefficients below `k` implies that of `harmK D i`, `i < k` (`detCoeff_hS`, `conv_boundary`). -/
@[tmio T, powerlib_foundation] theorem frame_detCoeff_harmonic {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (k : ℕ) :
    ((∀ i < k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0) ↔
      ∀ i < k, detCoeff (effCoeff (BlockAllOrders.frameCoeff
        (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)))) i = 0) ∧
    ((∀ i < k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0) →
      detCoeff (effCoeff (BlockAllOrders.frameCoeff
        (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)))) k =
      (2 * Real.pi / ω) ^ 2 *
        harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) k) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  set T := 2 * Real.pi / ω with hTdef
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set q := fun j => tc (fun ε => (QS (k + 1) T ((ofHData D).gG (k + 1) ε) ε).det) j with hq
  have hq0 : q 0 = 1 := tc_det_QS_zero (ofHData D) T (by omega)
  have hδ : ∀ j ≤ k, detCoeff (effCoeff (BlockAllOrders.frameCoeff
      (BlockAveraging.Fzc s d ω T As A B) T (BlockAveraging.expS As T))) j =
      T ^ 2 * ∑ i ∈ range (j + 1), harmK D i * q (j - i) := fun j hj => by
    rw [(frame_eq_harmonic hω As A B hρ (k + 1) (by omega : j < k + 1)).2,
      detCoeff_hS (ofHData D) T (by omega : j < k + 1)]
    rfl
  obtain ⟨hiff, hlast⟩ := conv_boundary (harmK D) q hq0 k
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT.ne'
  refine ⟨⟨fun h i hi => ?_, fun h => hiff.mpr fun j hj => ?_⟩, fun h => ?_⟩
  · rw [hδ i hi.le, hiff.mp h i hi, mul_zero]
  · have := h j hj
    rw [hδ j hj.le] at this
    exact (mul_eq_zero.mp this).resolve_left hT2
  · rw [hδ k le_rfl, hlast h]

/-- **The critical exponent in harmonic closed form on the `k`-th order boundary.** For every
core with `ρ(e^{TA_s}) < 1`, `Re a₁ ≠ 0` and `k ≥ 1`: if `harmK D i = 0` for `i < k` (for `i = 0`
the first-order boundary `|a₁| = |b₁|`), then the Taylor coefficients
`κⱼ = BlockAllOrders.frameKappa F T E j` of the critical exponent vanish for `j < k` and
`κₖ = T harmK D k/(2 Re a₁)`. -/
@[tmio T, powerlib_foundation] theorem frameKappa_harmonic {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k)
    (hK : ∀ i < k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0) :
    (∀ j < k, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
    BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) k =
      2 * Real.pi / ω * harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) k /
        (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨hiff, hlast⟩ := frame_detCoeff_harmonic (s := s) (d := d) hω As A B hρ k
  have hτ := frame_trace_zero (s := s) (d := d) hω As A B hρ
  set T := 2 * Real.pi / ω with hTdef
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set φ := BlockAllOrders.frameCoeff (BlockAveraging.Fzc s d ω T As A B) T
    (BlockAveraging.expS As T) with hφ
  have hτ0 : (effCoeff φ 0).trace ≠ 0 := by rw [hτ]; exact mul_ne_zero hT.ne' (by positivity)
  have hδ := hiff.mp hK
  have hκ : ∀ j < k, kappaCoeff (fun k => (effCoeff φ k).trace) (detCoeff (effCoeff φ)) j = 0 :=
    (kappaCoeff_vanish_iff _ _ hτ0 k).mpr fun j hj _ => hδ j hj
  refine ⟨hκ, ?_⟩
  show kappaCoeff (fun k => (effCoeff φ k).trace) (detCoeff (effCoeff φ)) k = _
  rw [kappaCoeff_eq_of_vanish _ _ hk1 hκ, hlast hK, hτ]
  field_simp

/-- **The boundaries of every order in harmonic form.** For every core with `ρ(e^{TA_s}) < 1`,
`Re a₁ ≠ 0`, on the first-order boundary `harmK D 0 = |a₁|² − |b₁|² = 0`, and every `k ≥ 1`: the
coefficients `κ₁ … κ_{k−1}` of the critical exponent vanish exactly when `harmK D 1 … harmK D (k−1)`
do. -/
@[tmio T, powerlib_foundation] theorem frameKappa_boundary_iff {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re ≠ 0)
    (h0 : harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 0 = 0) (k : ℕ) :
    (∀ j < k, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ↔
    ∀ i < k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨hiff, -⟩ := frame_detCoeff_harmonic (s := s) (d := d) hω As A B hρ k
  obtain ⟨hiff1, hlast1⟩ := frame_detCoeff_harmonic (s := s) (d := d) hω As A B hρ 0
  have hτ := frame_trace_zero (s := s) (d := d) hω As A B hρ
  set T := 2 * Real.pi / ω with hTdef
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set φ := BlockAllOrders.frameCoeff (BlockAveraging.Fzc s d ω T As A B) T
    (BlockAveraging.expS As T) with hφ
  have hτ0 : (effCoeff φ 0).trace ≠ 0 := by rw [hτ]; exact mul_ne_zero hT.ne' (by positivity)
  have hd0 : detCoeff (effCoeff φ) 0 = 0 := by
    rw [hlast1 fun i hi => absurd hi (Nat.not_lt_zero i), h0, mul_zero]
  have hv := kappaCoeff_vanish_iff (fun k => (effCoeff φ k).trace) (detCoeff (effCoeff φ)) hτ0 k
  constructor
  · intro hκ
    refine hiff.mpr fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact hd0
    · exact hv.mp hκ j hj hj1
  · intro hK
    exact hv.mpr fun j hj _ => hiff.mp hK j hj

/-- **A block core at every order, in harmonic form.** For
`BlockAveraging.fullN s d ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with the
harmonic recursion of `D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))` and
`Re a₁ < 0`: let `k ≥ 1` with `harmK D i = 0` for `i < k` (`harmK D 0 = |a₁|² − |b₁|²` — the
first-order boundary —, `harmK D 1 = 2 secondM`, `harmK D 2 = thirdK`, …). Then
`harmK D k > 0` puts every Floquet multiplier inside the unit circle and `harmK D k < 0` gives
Floquet instability, for all small `ε > 0`: the first nonvanishing
`harmK D k = ∑_{i+j=k+2} Re(a_i ā_j − b_i b̄_j)` decides, free of `e^{TA_s}`
(`frameKappa_harmonic`, `BlockAllOrders.core_all_orders`). -/
@[tmio T, powerlib_foundation] theorem core_all_orders_harmonic {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0) {k : ℕ}
    (hk1 : 1 ≤ k)
    (hK : ∀ i < k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0) :
    (0 < harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) k < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨ha', hδ⟩ := ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ
  have hs : 0 < s - BlockAveraging.shiftRe B := by linarith
  have h0 := hK 0 (by omega)
  rw [(harmK_low _).1] at h0
  have hbd : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2 := by linarith
  obtain ⟨hk0, hkk⟩ := frameKappa_harmonic hω As A B hρ ha.ne hk1 hK
  have hv := BlockAllOrders.core_all_orders hω As A B hs hbd hρ hk0
  rw [hkk] at hv
  refine ⟨fun hpos => hv.1 ?_, fun hneg => hv.2 ?_⟩
  · exact div_neg_of_pos_of_neg (mul_pos hT hpos) (by linarith)
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hT hneg) (by linarith)

set_option maxHeartbeats 1000000 in
/-- **The critical Floquet multiplier of a core at every order.** Under the hypotheses of
`core_all_orders_harmonic` there is `K` such that for all small `ε > 0` the monodromy has a real
eigenvalue `μ_c = −1 − (T harmK D k/(2 Re a₁)) ε^{k+1} + O(ε^{k+2})` (error `≤ K ε^{k+2}`). -/
@[tmio T, powerlib_foundation] theorem core_critical_multiplier_harmonic {s d ω : ℝ}
    (hω : 0 < ω) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0) {k : ℕ}
    (hk1 : 1 ≤ k)
    (hK : ∀ i < k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
        Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω *
          harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) k /
          (2 * (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re) *
            ε ^ (k + 1))| ≤ K * ε ^ (k + 2) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc s d ω hT.le As A B
  obtain ⟨hk0, hkk⟩ := frameKappa_harmonic hω As A B hρ ha.ne hk1 hK
  obtain ⟨h1, h2, -⟩ := ThirdOrderIdentification.frame_subbundle_eq (s := s) (d := d) hω As A B hρ
  have h00 := hK 0 (by omega)
  rw [(harmK_low _).1] at h00
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.Fzc s d ω T As A B with hF
  set D := coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) with hD
  set κk := T * harmK D k / (2 * D.a1.re) with hκk
  rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.trace_realify2] at h1
  rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.det_realify2, h00] at h2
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
  have hκj : ∀ j, tc κ j = BlockAllOrders.frameKappa F T E j := hκc
  have hp : HasFPowerSeriesAt κ (FormalMultilinearSeries.ofScalars ℝ (tc κ)) 0 :=
    hκa.hasFPowerSeriesAt
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).bound
  have hpart : ∀ y : ℝ, (FormalMultilinearSeries.ofScalars ℝ (tc κ)).partialSum (k + 1) y =
      κk * y ^ k := by
    intro y
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, hκj, hkk]
    · intro j hj
      rw [FormalMultilinearSeries.ofScalars_apply_eq, hκj, hk0 j (Finset.mem_range.mp hj),
        zero_smul]
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with
    ε hεC hεm hε0
  have hε0' : (0 : ℝ) < ε := hε0
  refine ⟨-1 - ε * κ ε, ?_, ?_⟩
  · rw [BlockAveraging.monodromy_fullB_frame s d hω As A B ε,
      ← BlockAveraging.fromBlocks_neg_one_mul]
    exact BlockAveraging.det_eq_zero_of_mem_spectrum hεm
  · rw [zero_add, hpart ε, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_abs, abs_of_pos hε0'] at hεC
    have e : -1 - ε * κ ε - (-1 - κk * ε ^ (k + 1)) = -(ε * (κ ε - κk * ε ^ k)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hε0']
    calc ε * |κ ε - κk * ε ^ k| ≤ ε * (|C| * ε ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hεC.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (by positivity))) hε0'.le
      _ = |C| * ε ^ (k + 2) := by ring

omit [Fintype Y] [DecidableEq Y] in
/-- `κₖ` depends only on `τ₀ … τₖ`, `δ₀ … δₖ`. -/
@[tmio T, powerlib_foundation] theorem kappaCoeff_congr {τ δ τ' δ' : ℕ → ℝ} (k : ℕ)
    (hτ : ∀ j ≤ k, τ j = τ' j) (hδ : ∀ j ≤ k, δ j = δ' j) :
    kappaCoeff τ δ k = kappaCoeff τ' δ' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [kappaCoeff, kappaCoeff]
    · rw [kappaCoeff, kappaCoeff, hδ (k + 1) le_rfl, hτ 0 (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha := a.isLt
      rw [ih (a + 1) (by omega) (fun j hj => hτ j (by omega)) (fun j hj => hδ j (by omega)),
        ih (k - a) (by omega) (fun j hj => hτ j (by omega)) (fun j hj => hδ j (by omega)),
        hτ (k - a) (by omega)]

/-- **The critical exponent in harmonic closed form at every order, off the boundaries.** For
every core with `ρ(e^{TA_s}) < 1` and every `k`: `κₖ = BlockAllOrders.frameKappa F T E k` is
`kappaCoeff` of the traces and `detCoeff` of the harmonic exponent
`H = hS (k + 1) T G̃(ε) ε` (`frame_eq_harmonic`, `kappaCoeff_congr`). -/
@[tmio T, powerlib_foundation] theorem frameKappa_eq_harmonic {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (k : ℕ) :
    BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) k =
      kappaCoeff (fun j => (mtc (fun ε => hS (k + 1) (2 * Real.pi / ω)
          ((ofHData (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))).gG (k + 1) ε)
            ε)
            j).trace)
        (detCoeff (mtc (fun ε => hS (k + 1) (2 * Real.pi / ω)
          ((ofHData (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))).gG (k + 1) ε)
            ε))) k :=
  kappaCoeff_congr k (fun j hj => (frame_eq_harmonic hω As A B hρ (k + 1) (by omega)).1)
    (fun j hj => (frame_eq_harmonic hω As A B hρ (k + 1) (by omega)).2)

/-- **The flat core in harmonic form.** For every core with `ρ(e^{TA_s}) < 1` and `Re a₁ < 0`
(notation of `core_all_orders_harmonic`), if every harmonic decisive quantity vanishes,
`harmK D k = 0` for all `k`, then for all small `ε > 0` the core has a real Floquet solution with
multiplier exactly `−1`, `x(nT) = (−1)ⁿ x(0)`, `x(0) = v ≠ 0`, and no multiplier of modulus `> 1`
(`BlockAllOrders.core_flat`, `frameKappa_boundary_iff`). -/
@[tmio T, powerlib_foundation] theorem core_flat_harmonic {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0)
    (hK : ∀ k, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ v : Fin 2 ⊕ Y → ℝ, v ≠ 0 ∧ ∀ n : ℕ,
        Periodic.transition (BlockAveraging.fullN s d ω As A B 0 ε) (n * (2 * Real.pi / ω)) 0 *ᵥ v =
          (-1 : ℝ) ^ n • v) ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1 := by
  obtain ⟨ha', hδ⟩ := ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ
  have hs : 0 < s - BlockAveraging.shiftRe B := by linarith
  have h0 := hK 0
  rw [(harmK_low _).1] at h0
  have hbd : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2 := by linarith
  have hflat : ∀ k, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) k = 0 := fun k =>
    (frameKappa_boundary_iff hω As A B hρ ha.ne (hK 0) (k + 1)).mpr (fun i _ => hK i) k
      (Nat.lt_succ_self k)
  exact BlockAllOrders.core_flat hω As A B hs hbd hρ hflat

set_option maxHeartbeats 1000000 in
/-- **The verdict at every order in physical coordinates.** Let
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`) and
`D = coreData ω A_s (Q A₁ P) (Q A₀' P)` with `Re a₁ < 0`, `k ≥ 1` and `harmK D i = 0` for `i < k`.
Then for all small `ε > 0`, for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: `harmK D k > 0` puts every Floquet
multiplier inside the unit circle, `harmK D k < 0` gives Floquet instability, and there is a real
multiplier `μ_c = −1 − (T harmK D k/(2 Re a₁)) ε^{k+1} + O(ε^{k+2})`
(`core_all_orders_harmonic`, `core_critical_multiplier_harmonic`,
`BlockThirdOrderClosedForm.physical_transfer`, `BlockAveraging.spectrum_conj`). -/
@[tmio T, powerlib_foundation] theorem physical_all_orders_harmonic {X : Type*} [Fintype X]
    [DecidableEq X] {ω : ℝ} (hω : 0 < ω) {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (As : Matrix Y Y ℝ) (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re < 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hK : ∀ i < k, harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)) i = 0) :
    (0 < harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω *
          harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
            (Q * A0' * P)) k /
          (2 * (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
            (Q * A0' * P)).a1.re) * ε ^ (k + 1))| ≤ K * ε ^ (k + 2) := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  have e : Q * A0' * P + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = Q * A0' * P := by
    rw [slowFlowMatrix_zero, fromBlocks_zero, add_zero]
  have hsd := core_all_orders_harmonic (s := 0) (d := 0) hω As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) hρ (by rwa [e]) hk1
    (by rwa [e])
  have hmul := core_critical_multiplier_harmonic (s := 0) (d := 0) hω As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) hρ (by rwa [e]) hk1
    (by rwa [e])
  rw [e] at hsd hmul
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  refine ⟨fun h => t1 (hsd.1 h), fun h => t2 (hsd.2 h), ?_⟩
  obtain ⟨K, hK0, hev⟩ := hmul
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hev] with ε hε
  obtain ⟨μ, hdet, hb⟩ := hε
  refine ⟨μ, ?_, hb⟩
  have hfun : BlockAveraging.physJ A0c A0' A1 0 ω ε = fun t => P * BlockAveraging.fullN 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) 0 ε t * Q :=
    funext fun t => (by
      rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 0 ε t]
      simp only [show (fun ε t => Q * (0 : ℝ → ℝ → Matrix X X ℝ) ε t * P) = 0 from by
        funext ε t; simp])
  have hm : Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0 =
      P * Periodic.monodromy (BlockAveraging.fullN 0 0 ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map
          (algebraMap ℝ ℂ)) (Q * A0' * P) 0 ε)
        (2 * Real.pi / ω) 0 * Q := by
    rw [hfun, Periodic.monodromy, Periodic.monodromy, zero_add,
      BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ 0 _
          continuous_const) hPQ hQP hT]
  rw [hm]
  exact BlockAveraging.det_eq_zero_of_mem_spectrum
    ((Set.ext_iff.1 (BlockAveraging.spectrum_conj hPQ hQP _) _).2
      (BlockAveraging.mem_spectrum_of_det hdet))

end Core

end powerlib.ParametricResonance.AllOrdersIdentification
