import theorem.ParametricResonance.SmoothForcedOrbitFifth
import theorem.ParametricResonance.SmoothForcedOrbitFourthBounds

/-! # The fifth-order expansion of a smooth forced orbit and the fourth variational coefficient

`ForcedOrbitFourth.smooth_h4_bound` and `ForcedOrbitFourth.smooth_B4_bound` expand the forced
orbit of a smooth field `F(x, w)` (equilibrium `F(x₀, w₀) = 0`, drive `w₀ + εV̂ cos ωt`, state
perturbation `εA₀'`) and its variational matrix to order `ε⁴`, and
`ForcedOrbitFourth.jacobian_coeff_four` identifies with them the third coefficient `R₂ = A₄` of
the variational series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)`. This file goes one order
further, with the fifth-order data `ForcedOrbitFifth.smH5`, `ForcedOrbitFifth.smB5`:
* `taylor_five`: a `C⁶` Taylor bound,
  `‖G(q₀ + h) − ∑_{n ≤ 5} G⁽ⁿ⁾(q₀)hⁿ/n!‖ ≤ L‖h‖⁶`
  (`ForcedOrbitFourth.taylor_four` for `G'` and the mean value inequality);
* `taylor_split_five`: the split form for `h = h₁ + h₂` with remainder
  `L₁‖h₂‖³ + L₂‖h₁‖²‖h₂‖² + L₃‖h₁‖⁴‖h₂‖ + L₄‖h₁‖⁶`;
* `smooth_h5_bound`: for a `C⁶` field and bounded responses `y₂`, …, `y₅`, the nonlinearity
  along `εy₁ + ε²y₂ + … + ε⁵y₅` is `ε²h₂ + ε³h₃ + ε⁴h₄ + ε⁵h₅ + O(ε⁶)`;
* `smooth_B5_bound`: for a `C⁷` field, the variational matrix along it is
  `A + εA₁ + … + ε⁵A₅ + O(ε⁶)`, `A₅ = D_x(∂ₓF)(q₀) y₅ + B₅`;
* `jacobian_coeff_five`: for an analytic field with periodic responses `y₂`, …, `y₅`, the
  fourth coefficient of the variational series is `R₃ = A₅`
  (`JacobianApprox.jacobian_coeff_approx` at `m = 3`).

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`), `C⁶`/`C⁷` at `q₀` for the bounds (constants
  existential, `0 ≤ ε ≤ ε₀`), analytic at `q₀` with the hypotheses of
  `ForcedOrbitFourth.jacobian_coeff_four` for `jacobian_coeff_five`; the Taylor bounds for maps
  between real normed spaces.
* `R₄` and higher are not identified here (they need the sixth-order data).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/SmoothForcedOrbitFourthBounds.lean`
(Scope: "`R₃` and higher are not identified here"); `ForcedOrbitFourth.taylor_four`,
`ForcedOrbitThird.taylor_three`, `ForcedOrbitSecond.taylor_two`, `ForcedOrbit.quad_remainder`,
`ForcedOrbit.exists_lipschitz_ball`, `ForcedOrbit.smooth_estimates`, `ForcedOrbit.smooth_link`,
`JacobianApprox.jacobian_coeff_approx`; Taylor's theorem with the mean value remainder
(Dieudonné, *Foundations of Modern Analysis*, (8.14)); regular perturbation of periodic
solutions (Hale, *Ordinary Differential Equations*, Ch. IV).

Results.
* `taylor_five` — the fifth-order Taylor bound of a `C⁶` map.
* `taylor_split_five` — the split fifth-order Taylor bound.
* `smooth_h5_bound` — the residual of the fifth-order truncation of the forced orbit is
  `O(ε⁶)`.
* `smooth_B5_bound` — the Jacobian along it is `A + εA₁ + … + ε⁵A₅ + O(ε⁶)`.
* `jacobian_coeff_five` — `R₃ = A₅ = D_x(∂ₓF)(q₀) y₅ + B₅`.

Corrections.
None: an extension (the next order of `ForcedOrbitFourth.smooth_h4_bound`,
`ForcedOrbitFourth.smooth_B4_bound`, `ForcedOrbitFourth.jacobian_coeff_four`).

Family and connection conclusions.
None: static evidence on analytic periodically forced ODEs (forced orbit and variational
matrix); no family membership is stated.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitFifth

set_option maxSynthPendingDepth 4

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open ForcedOrbit (jacX matX matX_mulVec smDx smM1 smMwV smB smN smJ smJV smDu smA1 harm
  smooth_estimates smooth_link exists_lipschitz_ball smN_rhs norm_prod_zero quad_remainder)
open ForcedOrbitSecond (taylor_two smK smH2 smB2 continuous_smH2 smH2_periodic)
open ForcedOrbitThird (taylor_three smH3 smB3 continuous_smH3 smH3_periodic)
open ForcedOrbitFourth (taylor_four smH4 smB4 continuous_smH4 smH4_periodic)
open BlockAveraging (expS physJ)

/-! ## Fifth-order Taylor bounds -/

section Taylor

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

set_option maxHeartbeats 1000000 in
/-- **Fifth-order Taylor bound.** If `G`, …, `G⁽⁴⁾` are differentiable on the ball
`‖q − q₀‖ ≤ r` and `G⁽⁵⁾` is Lipschitz at `q₀` (`‖G⁽⁵⁾(q) − G⁽⁵⁾(q₀)‖ ≤ L ‖q − q₀‖`), then
`‖G(q₀ + h) − G(q₀) − G'h − ½G''hh − ⅙G'''h³ − ¹⁄₂₄G⁽⁴⁾h⁴ − ¹⁄₁₂₀G⁽⁵⁾h⁵‖ ≤ L ‖h‖⁶` for
`‖h‖ ≤ r` (mean value inequality, the derivative bounded by `ForcedOrbitFourth.taylor_four` for
`G'`). -/
@[tmio T, powerlib_foundation] theorem taylor_five {G : P → V} {q0 : P} {r L : ℝ} (hL0 : 0 ≤ L)
    (hd : ∀ q ∈ closedBall q0 r, HasFDerivAt G (fderiv ℝ G q) q)
    (hd2 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) q) q)
    (hd3 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ G))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q) q)
    (hd4 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q) q)
    (hd5 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q) q)
    (hL : ∀ q ∈ closedBall q0 r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q -
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0‖ ≤ L * ‖q - q0‖)
    {h : P} (hh : ‖h‖ ≤ r) :
    ‖G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h h -
      (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h h h -
      (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h h h h -
      (1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0 h h h h h‖ ≤
      L * ‖h‖ ^ 6 := by
  set D2 := fderiv ℝ (fderiv ℝ G) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 with hD3
  set D4 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 with hD4
  set D5 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0 with hD5
  set g : ℝ → V := fun s => G (q0 + s • h) - s • fderiv ℝ G q0 h - (s ^ 2 / 2) • D2 h h -
    (s ^ 3 / 6) • D3 h h h - (s ^ 4 / 24) • D4 h h h h - (s ^ 5 / 120) • D5 h h h h h with hg
  set g' : ℝ → V := fun s => fderiv ℝ G (q0 + s • h) h - fderiv ℝ G q0 h - s • D2 h h -
    (s ^ 2 / 2) • D3 h h h - (s ^ 3 / 6) • D4 h h h h - (s ^ 4 / 24) • D5 h h h h h with hg'
  have hsn : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • h‖ ≤ ‖h‖ := fun s hs => by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, q0 + s • h ∈ closedBall q0 r := fun s hs => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hsn s hs).trans hh
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc 0 1) s := by
    intro s hs
    have hline : HasDerivAt (fun s : ℝ => q0 + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add q0
    have h1 := (hd _ (hmem s hs)).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ G q0 h) (fderiv ℝ G q0 h) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ G q0 h)
    have h3 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) • D2 h h) (s • D2 h h) s := by
      have := ((hasDerivAt_pow 2 s).div_const 2).smul_const (D2 h h)
      convert this using 1
      rw [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = s by norm_num]
    have h4 : HasDerivAt (fun s : ℝ => (s ^ 3 / 6) • D3 h h h) ((s ^ 2 / 2) • D3 h h h) s := by
      have := ((hasDerivAt_pow 3 s).div_const 6).smul_const (D3 h h h)
      convert this using 2
      norm_num
      ring
    have h5 : HasDerivAt (fun s : ℝ => (s ^ 4 / 24) • D4 h h h h)
        ((s ^ 3 / 6) • D4 h h h h) s := by
      have := ((hasDerivAt_pow 4 s).div_const 24).smul_const (D4 h h h h)
      convert this using 2
      norm_num
      ring
    have h6 : HasDerivAt (fun s : ℝ => (s ^ 5 / 120) • D5 h h h h h)
        ((s ^ 4 / 24) • D5 h h h h h) s := by
      have := ((hasDerivAt_pow 5 s).div_const 120).smul_const (D5 h h h h h)
      convert this using 2
      norm_num
      ring
    exact (((((h1.sub h2).sub h3).sub h4).sub h5).sub h6).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ L * ‖h‖ ^ 6 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hm : ‖s • h‖ ≤ r := (hsn s hs').trans hh
    have ht := taylor_four (G := fderiv ℝ G) (q0 := q0) (r := r) (L := L) hL0 hd2 hd3 hd4 hd5 hL
      hm
    have e : g' s = (fderiv ℝ G (q0 + s • h) - fderiv ℝ G q0 - D2 (s • h) -
        (1 / 2 : ℝ) • D3 (s • h) (s • h) - (1 / 6 : ℝ) • D4 (s • h) (s • h) (s • h) -
        (1 / 24 : ℝ) • D5 (s • h) (s • h) (s • h) (s • h)) h := by
      simp only [hg', map_smul, _root_.sub_apply, _root_.smul_apply, smul_smul]
      module
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h0 := norm_nonneg h
    calc _ ≤ L * ‖s • h‖ ^ 5 * ‖h‖ := mul_le_mul_of_nonneg_right ht h0
      _ ≤ L * ‖h‖ ^ 5 * ‖h‖ := by
          have := hsn s hs'
          gcongr
      _ = L * ‖h‖ ^ 6 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  have e : g 1 - g 0 = G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • D2 h h -
      (1 / 6 : ℝ) • D3 h h h - (1 / 24 : ℝ) • D4 h h h h - (1 / 120 : ℝ) • D5 h h h h h := by
    simp only [hg, one_smul, zero_smul, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero]
    abel
  rw [← e]
  exact hmv

/-- **The split fifth-order Taylor bound.** For `G` with `G''` and `G'''` Lipschitz on the ball
`‖q − q₀‖ ≤ r` (constants `L₁`, `L₂`) and `G⁽⁴⁾`, `G⁽⁵⁾` Lipschitz at `q₀` (constants `L₃`,
`L₄`), and `‖h₁‖ + ‖h₂‖ ≤ r`: `G(q₀ + h₁ + h₂)` is `G(q₀) + G'(h₁ + h₂) + ∑_{n=2}^{5}
G⁽ⁿ⁾h₁ⁿ/n! + G''h₁h₂ + ½G'''h₁h₁h₂ + ⅙G⁽⁴⁾h₁h₁h₁h₂ + ½G''h₂h₂ + ½G'''h₁h₂h₂` up to
`L₁‖h₂‖³ + L₂‖h₁‖²‖h₂‖² + L₃‖h₁‖⁴‖h₂‖ + L₄‖h₁‖⁶` (the cubic remainder around `q₀ + h₁` in the
direction `h₂`, the cubic remainder of `G'` at `q₀`, the linear remainder of `G''` at `q₀`, and
`taylor_five`). -/
@[tmio T, powerlib_foundation] theorem taylor_split_five {G : P → V} {q0 : P}
    {r L₁ L₂ L₃ L₄ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄)
    (hd : ∀ q ∈ closedBall q0 r, HasFDerivAt G (fderiv ℝ G q) q)
    (hd2 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) q) q)
    (hl2 : ∀ q ∈ closedBall q0 r, ∀ q' ∈ closedBall q0 r,
      ‖fderiv ℝ (fderiv ℝ G) q - fderiv ℝ (fderiv ℝ G) q'‖ ≤ L₁ * ‖q - q'‖)
    (hd3 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ G))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q) q)
    (hl3 : ∀ q ∈ closedBall q0 r, ∀ q' ∈ closedBall q0 r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q - fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q'‖ ≤
        L₂ * ‖q - q'‖)
    (hd4 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q) q)
    (hl4 : ∀ q ∈ closedBall q0 r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q -
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0‖ ≤ L₃ * ‖q - q0‖)
    (hd5 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q) q)
    (hl5 : ∀ q ∈ closedBall q0 r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q -
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0‖ ≤ L₄ * ‖q - q0‖)
    {h₁ h₂ : P} (hh : ‖h₁‖ + ‖h₂‖ ≤ r) :
    ‖G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
        (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₁ -
        (1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0 h₁ h₁ h₁ h₁ h₁ -
        fderiv ℝ (fderiv ℝ G) q0 h₁ h₂ -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₂ -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₂ -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₂ h₂ -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₂ h₂‖ ≤
      L₁ * ‖h₂‖ ^ 3 + L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ ^ 2 + L₃ * ‖h₁‖ ^ 4 * ‖h₂‖ + L₄ * ‖h₁‖ ^ 6 := by
  have h10 := norm_nonneg h₁
  have h20 := norm_nonneg h₂
  have hm : ‖h₁‖ ≤ r := by linarith
  have hq1 : q0 + h₁ ∈ closedBall q0 r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hm
  have hsub : closedBall (q0 + h₁) ‖h₂‖ ⊆ closedBall q0 r := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    have : ‖q - q0‖ ≤ ‖q - (q0 + h₁)‖ + ‖h₁‖ := by
      have := norm_add_le (q - (q0 + h₁)) h₁
      rwa [show q - (q0 + h₁) + h₁ = q - q0 by abel] at this
    linarith
  have hsub1 : closedBall q0 ‖h₁‖ ⊆ closedBall q0 r := closedBall_subset_closedBall hm
  -- the cubic remainder around `q₀ + h₁`
  have ha := taylor_two (G := G) (q0 := q0 + h₁) (r := ‖h₂‖) (L := L₁) hL₁
    (fun q hq => hd q (hsub hq)) (fun q hq => hd2 q (hsub hq))
    (fun q hq => hl2 q (hsub hq) _ hq1) (h := h₂) le_rfl
  -- the cubic remainder of `G'` at `q₀`
  have hb := taylor_three (G := fderiv ℝ G) (q0 := q0) (r := r) (L := L₃) hL₃ hd2 hd3 hd4 hl4 hm
  have hb' : ‖(fderiv ℝ G (q0 + h₁) - fderiv ℝ G q0 - fderiv ℝ (fderiv ℝ G) q0 h₁ -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ -
      (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁) h₂‖ ≤
      L₃ * ‖h₁‖ ^ 4 * ‖h₂‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb h20)
  -- the linear remainder of `G''` at `q₀`
  have hc0 := quad_remainder (G := fderiv ℝ (fderiv ℝ G)) (q0 := q0) (R := r) (K := L₂) hL₂ hd3
    hl3 (a := q0) (h := h₁) hsub1
  have hc : ‖(1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ G) (q0 + h₁) - fderiv ℝ (fderiv ℝ G) q0 -
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁) h₂ h₂)‖ ≤ L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ ^ 2 := by
    have h2 : ‖(fderiv ℝ (fderiv ℝ G) (q0 + h₁) - fderiv ℝ (fderiv ℝ G) q0 -
        fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁) h₂ h₂‖ ≤ L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ ^ 2 := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      calc _ ≤ L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ * ‖h₂‖ := by gcongr
        _ = L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ ^ 2 := by ring
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_nonneg ((fderiv ℝ (fderiv ℝ G) (q0 + h₁) - fderiv ℝ (fderiv ℝ G) q0 -
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁) h₂ h₂)
    linarith
  have hd' := taylor_five hL₄ hd hd2 hd3 hd4 hd5 hl5 hm
  have e : G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
        (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₁ -
        (1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0 h₁ h₁ h₁ h₁ h₁ -
        fderiv ℝ (fderiv ℝ G) q0 h₁ h₂ -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₂ -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₂ -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₂ h₂ -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₂ h₂ =
      (G (q0 + h₁ + h₂) - G (q0 + h₁) - fderiv ℝ G (q0 + h₁) h₂ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) (q0 + h₁) h₂ h₂) +
        (fderiv ℝ G (q0 + h₁) - fderiv ℝ G q0 - fderiv ℝ (fderiv ℝ G) q0 h₁ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁) h₂ +
        (1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ G) (q0 + h₁) - fderiv ℝ (fderiv ℝ G) q0 -
          fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁) h₂ h₂) +
        (G (q0 + h₁) - G q0 - fderiv ℝ G q0 h₁ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
          (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₁ -
          (1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0
            h₁ h₁ h₁ h₁ h₁) := by
    simp only [_root_.sub_apply, _root_.smul_apply, map_add, smul_sub]
    abel
  rw [e]
  refine norm_add₄_le.trans ?_
  have := mul_nonneg hL₂ (mul_nonneg (pow_nonneg h10 2) (pow_nonneg h20 2))
  linarith

/-- The balls of the split fifth-order Taylor bound for a `C⁶` map. -/
@[tmio T, powerlib_foundation] private theorem exists_split_five_ball {G : P → V} {q0 : P}
    (hG : ContDiffAt ℝ 6 G q0) :
    ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ h₁ h₂ : P, ‖h₁‖ + ‖h₂‖ ≤ r →
      ‖G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
          (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₁ -
          (1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0
            h₁ h₁ h₁ h₁ h₁ -
          fderiv ℝ (fderiv ℝ G) q0 h₁ h₂ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₂ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₂ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₂ h₂ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₂ h₂‖ ≤
        L * (‖h₂‖ ^ 3 + ‖h₁‖ ^ 2 * ‖h₂‖ ^ 2 + ‖h₁‖ ^ 4 * ‖h₂‖ + ‖h₁‖ ^ 6) := by
  obtain ⟨r1, -, hr1, -, hd1, -⟩ := exists_lipschitz_ball (hG.of_le (by norm_num))
  have hG1 : ContDiffAt ℝ 5 (fderiv ℝ G) q0 := hG.fderiv_right (m := 5) (by norm_num)
  obtain ⟨r2, L1, hr2, hL1, hd2, hl2⟩ := exists_lipschitz_ball (hG1.of_le (by norm_num))
  have hG2 : ContDiffAt ℝ 4 (fderiv ℝ (fderiv ℝ G)) q0 := hG1.fderiv_right (m := 4) (by norm_num)
  obtain ⟨r3, L2, hr3, hL2, hd3, hl3⟩ := exists_lipschitz_ball (hG2.of_le (by norm_num))
  have hG3 : ContDiffAt ℝ 3 (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 :=
    hG2.fderiv_right (m := 3) (by norm_num)
  obtain ⟨r4, L3, hr4, hL3, hd4, hl4⟩ := exists_lipschitz_ball (hG3.of_le (by norm_num))
  have hG4 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0 :=
    hG3.fderiv_right (m := 2) (by norm_num)
  obtain ⟨r5, L4, hr5, hL4, hd5, hl5⟩ := exists_lipschitz_ball hG4
  set r := min (min r1 r2) (min (min r3 r4) r5) with hr
  have hs1 : closedBall q0 r ⊆ closedBall q0 r1 :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : closedBall q0 r ⊆ closedBall q0 r2 :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : closedBall q0 r ⊆ closedBall q0 r3 :=
    closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hs4 : closedBall q0 r ⊆ closedBall q0 r4 :=
    closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hs5 : closedBall q0 r ⊆ closedBall q0 r5 :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, L1 + L2 + L3 + L4,
    lt_min (lt_min hr1 hr2) (lt_min (lt_min hr3 hr4) hr5), by positivity,
    fun h₁ h₂ hh => ?_⟩
  have ht := taylor_split_five hL1 hL2 hL3 hL4 (fun q hq => hd1 q (hs1 hq))
    (fun q hq => hd2 q (hs2 hq)) (fun q hq q' hq' => hl2 q (hs2 hq) q' (hs2 hq'))
    (fun q hq => hd3 q (hs3 hq)) (fun q hq q' hq' => hl3 q (hs3 hq) q' (hs3 hq'))
    (fun q hq => hd4 q (hs4 hq)) (fun q hq => hl4 q (hs4 hq) q0 (mem_closedBall_self hr4.le))
    (fun q hq => hd5 q (hs5 hq)) (fun q hq => hl5 q (hs5 hq) q0 (mem_closedBall_self hr5.le)) hh
  refine ht.trans ?_
  have a1 := norm_nonneg h₁
  have a2 := norm_nonneg h₂
  have b1 : 0 ≤ ‖h₂‖ ^ 3 := by positivity
  have b2 : 0 ≤ ‖h₁‖ ^ 2 * ‖h₂‖ ^ 2 := by positivity
  have b3 : 0 ≤ ‖h₁‖ ^ 4 * ‖h₂‖ := by positivity
  have b4 : 0 ≤ ‖h₁‖ ^ 6 := by positivity
  nlinarith [mul_nonneg hL1 b2, mul_nonneg hL1 b3, mul_nonneg hL1 b4, mul_nonneg hL2 b1,
    mul_nonneg hL2 b3, mul_nonneg hL2 b4, mul_nonneg hL3 b1, mul_nonneg hL3 b2,
    mul_nonneg hL3 b4, mul_nonneg hL4 b1, mul_nonneg hL4 b2, mul_nonneg hL4 b3]

set_option maxHeartbeats 4000000 in
/-- The fifth-order Taylor bound along `q₀ + εk + ε²k₂ + ε³k₃ + ε⁴k₄ + ε⁵k₅` for a `C⁶` map,
uniformly for `‖k‖, ‖kᵢ‖ ≤ B`: the remainder after the terms of order `ε⁵` is `O(ε⁶)`
(`exists_split_five_ball` for `h₁ = εk`, `h₂ = ε²k₂ + … + ε⁵k₅`, and the terms of order `ε⁶`
and higher of the split polynomial). -/
@[tmio T, powerlib_foundation] private theorem exists_eps_five {G : P → V} {q0 : P}
    (hG : ContDiffAt ℝ 6 G q0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε₀ K, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ k k₂ k₃ k₄ k₅ : P, ‖k‖ ≤ B → ‖k₂‖ ≤ B →
      ‖k₃‖ ≤ B → ‖k₄‖ ≤ B → ‖k₅‖ ≤ B →
      ‖G (q0 + ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅)) - G q0 -
          fderiv ℝ G q0 (ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅)) -
          ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 k k) -
          ε ^ 3 • ((1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 k k k +
            fderiv ℝ (fderiv ℝ G) q0 k k₂) -
          ε ^ 4 • ((1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 k k k k +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 k k k₂ +
            fderiv ℝ (fderiv ℝ G) q0 k k₃ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 k₂ k₂) -
          ε ^ 5 • ((1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0
              k k k k k +
            (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 k k k k₂ +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 k k k₃ +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 k k₂ k₂ +
            fderiv ℝ (fderiv ℝ G) q0 k k₄ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 k₂ k₃ +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 k₃ k₂)‖ ≤
        K * ε ^ 6 := by
  obtain ⟨r, L, hr, hL, hsplit⟩ := exists_split_five_ball hG
  set D2 := fderiv ℝ (fderiv ℝ G) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 with hD3
  set D4 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 with hD4
  set D5 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)))) q0 with hD5
  set Kw := ‖D2‖ * B * B + (1 / 2) * (‖D3‖ * B * B * (2 * B)) +
    (1 / 6) * (‖D4‖ * B * B * B * (3 * B)) + (1 / 2) * (‖D2‖ * B * (2 * B)) +
    (1 / 2) * (‖D2‖ * (2 * B) * B) + (1 / 2) * (‖D2‖ * (3 * B) * (3 * B)) +
    (1 / 2) * (‖D3‖ * B * B * (3 * B)) + (1 / 2) * (‖D3‖ * B * (3 * B) * B) +
    (1 / 2) * (‖D3‖ * B * (3 * B) * (3 * B)) with hKw
  refine ⟨min 1 (r / (5 * B + 1)),
    L * (64 * B ^ 3 + 16 * B ^ 4 + 4 * B ^ 5 + B ^ 6) + Kw, lt_min one_pos (by positivity),
    fun ε h0 h1 k k₂ k₃ k₄ k₅ hk hk₂ hk₃ hk₄ hk₅ => ?_⟩
  have hε1 : ε ≤ 1 := h1.trans (min_le_left _ _)
  have hεr : ε * (5 * B + 1) ≤ r := by
    have h := h1.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at h
  set u := k₄ + ε • k₅ with hu
  set v := k₃ + ε • u with hv
  have hub : ‖u‖ ≤ 2 * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    have := mul_le_mul hε1 hk₅ (norm_nonneg _) zero_le_one
    linarith
  have hvb : ‖v‖ ≤ 3 * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    have := mul_le_mul hε1 hub (norm_nonneg _) zero_le_one
    linarith
  -- the norms of `h₁ = εk`, `h₂ = ε²k₂ + ε³k₃ + ε⁴k₄ + ε⁵k₅`
  have ha : ‖ε • k‖ ≤ ε * B := by
    rw [norm_smul, Real.norm_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hk h0
  have e2 : ε ^ 2 ≤ ε := pow_le_of_le_one h0 hε1 two_ne_zero
  have hb : ‖ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅‖ ≤ 4 * B * ε ^ 2 := by
    refine (norm_add₄_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have e3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε1 (by norm_num)
    have e4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε1 (by norm_num)
    have e5 : ε ^ 5 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hk₂ (by positivity : (0 : ℝ) ≤ ε ^ 2)
    have := mul_le_mul e3 hk₃ (norm_nonneg _) (by positivity)
    have := mul_le_mul e4 hk₄ (norm_nonneg _) (by positivity)
    have := mul_le_mul e5 hk₅ (norm_nonneg _) (by positivity)
    linarith
  have hab : ‖ε • k‖ + ‖ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅‖ ≤ r := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith
  have hs := hsplit _ _ hab
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ ε * B → b ≤ 4 * B * ε ^ 2 →
      L * (b ^ 3 + a ^ 2 * b ^ 2 + a ^ 4 * b + a ^ 6) ≤
        L * (64 * B ^ 3 + 16 * B ^ 4 + 4 * B ^ 5 + B ^ 6) * ε ^ 6 := by
    intro a b a0 b0 ha hb
    have p1 : b ^ 3 ≤ 64 * B ^ 3 * ε ^ 6 := by
      calc b ^ 3 ≤ (4 * B * ε ^ 2) ^ 3 := pow_le_pow_left₀ b0 hb 3
        _ = 64 * B ^ 3 * ε ^ 6 := by ring
    have p2 : a ^ 2 * b ^ 2 ≤ 16 * B ^ 4 * ε ^ 6 := by
      calc a ^ 2 * b ^ 2 ≤ (ε * B) ^ 2 * (4 * B * ε ^ 2) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ a0 ha 2) (pow_le_pow_left₀ b0 hb 2) (by positivity)
              (by positivity)
        _ = 16 * B ^ 4 * ε ^ 6 := by ring
    have p3 : a ^ 4 * b ≤ 4 * B ^ 5 * ε ^ 6 := by
      calc a ^ 4 * b ≤ (ε * B) ^ 4 * (4 * B * ε ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ a0 ha 4) hb b0 (by positivity)
        _ = 4 * B ^ 5 * ε ^ 6 := by ring
    have p4 : a ^ 6 ≤ B ^ 6 * ε ^ 6 := by
      calc a ^ 6 ≤ (ε * B) ^ 6 := pow_le_pow_left₀ a0 ha 6
        _ = B ^ 6 * ε ^ 6 := by ring
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add p1 p2) p3) p4) hL
    linarith
  have hpoly := key _ _ (norm_nonneg _) (norm_nonneg _) ha hb
  -- the terms of order `ε⁶` and higher of the split polynomial
  set W := D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v +
    (1 / 2 : ℝ) • D2 k₂ u + (1 / 2 : ℝ) • D2 u k₂ + (1 / 2 : ℝ) • D2 v v +
    (1 / 2 : ℝ) • D3 k k₂ v + (1 / 2 : ℝ) • D3 k v k₂ + (1 / 2 : ℝ) • (ε • D3 k v v) with hW
  have hWb : ‖W‖ ≤ Kw := by
    have n2 : ∀ x y : P, ‖D2 x y‖ ≤ ‖D2‖ * ‖x‖ * ‖y‖ := fun x y =>
      ContinuousLinearMap.le_opNorm₂ D2 x y
    have n3 : ∀ x y w : P, ‖D3 x y w‖ ≤ ‖D3‖ * ‖x‖ * ‖y‖ * ‖w‖ := fun x y w =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm₂ D3 x y) (norm_nonneg _))
    have n4 : ∀ x y w w' : P, ‖D4 x y w w'‖ ≤ ‖D4‖ * ‖x‖ * ‖y‖ * ‖w‖ * ‖w'‖ := fun x y w w' =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm₂ D4 x y) (norm_nonneg _))) (norm_nonneg _))
    have hD20 := norm_nonneg D2
    have hD30 := norm_nonneg D3
    have hD40 := norm_nonneg D4
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have t1 : ‖D2 k k₅‖ ≤ ‖D2‖ * B * B := (n2 _ _).trans (by gcongr)
    have t2 : ‖(1 / 2 : ℝ) • D3 k k u‖ ≤ (1 / 2) * (‖D3‖ * B * B * (2 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg hh]; gcongr; exact (n3 _ _ _).trans (by gcongr)
    have t3 : ‖(1 / 6 : ℝ) • D4 k k k v‖ ≤ (1 / 6) * (‖D4‖ * B * B * B * (3 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; gcongr
      exact (n4 _ _ _ _).trans (by gcongr)
    have t4 : ‖(1 / 2 : ℝ) • D2 k₂ u‖ ≤ (1 / 2) * (‖D2‖ * B * (2 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg hh]; gcongr; exact (n2 _ _).trans (by gcongr)
    have t5 : ‖(1 / 2 : ℝ) • D2 u k₂‖ ≤ (1 / 2) * (‖D2‖ * (2 * B) * B) := by
      rw [norm_smul, Real.norm_of_nonneg hh]; gcongr; exact (n2 _ _).trans (by gcongr)
    have t6 : ‖(1 / 2 : ℝ) • D2 v v‖ ≤ (1 / 2) * (‖D2‖ * (3 * B) * (3 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg hh]; gcongr; exact (n2 _ _).trans (by gcongr)
    have t7 : ‖(1 / 2 : ℝ) • D3 k k₂ v‖ ≤ (1 / 2) * (‖D3‖ * B * B * (3 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg hh]; gcongr; exact (n3 _ _ _).trans (by gcongr)
    have t8 : ‖(1 / 2 : ℝ) • D3 k v k₂‖ ≤ (1 / 2) * (‖D3‖ * B * (3 * B) * B) := by
      rw [norm_smul, Real.norm_of_nonneg hh]; gcongr; exact (n3 _ _ _).trans (by gcongr)
    have t9 : ‖(1 / 2 : ℝ) • (ε • D3 k v v)‖ ≤ (1 / 2) * (‖D3‖ * B * (3 * B) * (3 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg hh, norm_smul, Real.norm_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ?_ hh
      calc ε * ‖D3 k v v‖ ≤ 1 * ‖D3 k v v‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
        _ ≤ ‖D3‖ * B * (3 * B) * (3 * B) := by rw [one_mul]; exact (n3 _ _ _).trans (by gcongr)
    have s1 := norm_add_le (D2 k k₅) ((1 / 2 : ℝ) • D3 k k u)
    have s2 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u) ((1 / 6 : ℝ) • D4 k k k v)
    have s3 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v)
      ((1 / 2 : ℝ) • D2 k₂ u)
    have s4 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v +
      (1 / 2 : ℝ) • D2 k₂ u) ((1 / 2 : ℝ) • D2 u k₂)
    have s5 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v +
      (1 / 2 : ℝ) • D2 k₂ u + (1 / 2 : ℝ) • D2 u k₂) ((1 / 2 : ℝ) • D2 v v)
    have s6 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v +
      (1 / 2 : ℝ) • D2 k₂ u + (1 / 2 : ℝ) • D2 u k₂ + (1 / 2 : ℝ) • D2 v v)
      ((1 / 2 : ℝ) • D3 k k₂ v)
    have s7 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v +
      (1 / 2 : ℝ) • D2 k₂ u + (1 / 2 : ℝ) • D2 u k₂ + (1 / 2 : ℝ) • D2 v v +
      (1 / 2 : ℝ) • D3 k k₂ v) ((1 / 2 : ℝ) • D3 k v k₂)
    have s8 := norm_add_le (D2 k k₅ + (1 / 2 : ℝ) • D3 k k u + (1 / 6 : ℝ) • D4 k k k v +
      (1 / 2 : ℝ) • D2 k₂ u + (1 / 2 : ℝ) • D2 u k₂ + (1 / 2 : ℝ) • D2 v v +
      (1 / 2 : ℝ) • D3 k k₂ v + (1 / 2 : ℝ) • D3 k v k₂) ((1 / 2 : ℝ) • (ε • D3 k v v))
    rw [hW, hKw]
    linarith
  set Gv := G (q0 + ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅)) with hGv
  set lin := fderiv ℝ G q0 (ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅))
    with hlin
  set h₂ := ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄ + ε ^ 5 • k₅ with hh₂
  have e : Gv - G q0 - lin - ε ^ 2 • ((1 / 2 : ℝ) • D2 k k) -
        ε ^ 3 • ((1 / 6 : ℝ) • D3 k k k + D2 k k₂) -
        ε ^ 4 • ((1 / 24 : ℝ) • D4 k k k k + (1 / 2 : ℝ) • D3 k k k₂ + D2 k k₃ +
          (1 / 2 : ℝ) • D2 k₂ k₂) -
        ε ^ 5 • ((1 / 120 : ℝ) • D5 k k k k k + (1 / 6 : ℝ) • D4 k k k k₂ +
          (1 / 2 : ℝ) • D3 k k k₃ + (1 / 2 : ℝ) • D3 k k₂ k₂ + D2 k k₄ +
          (1 / 2 : ℝ) • D2 k₂ k₃ + (1 / 2 : ℝ) • D2 k₃ k₂) =
      (Gv - G q0 - lin - (1 / 2 : ℝ) • D2 (ε • k) (ε • k) -
        (1 / 6 : ℝ) • D3 (ε • k) (ε • k) (ε • k) -
        (1 / 24 : ℝ) • D4 (ε • k) (ε • k) (ε • k) (ε • k) -
        (1 / 120 : ℝ) • D5 (ε • k) (ε • k) (ε • k) (ε • k) (ε • k) -
        D2 (ε • k) h₂ - (1 / 2 : ℝ) • D3 (ε • k) (ε • k) h₂ -
        (1 / 6 : ℝ) • D4 (ε • k) (ε • k) (ε • k) h₂ -
        (1 / 2 : ℝ) • D2 h₂ h₂ - (1 / 2 : ℝ) • D3 (ε • k) h₂ h₂) + ε ^ 6 • W := by
    simp only [hW, hv, hu, hh₂, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_add, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left hWb (by positivity : (0 : ℝ) ≤ ε ^ 6)
  linarith

end Taylor

/-! ## The fifth-order expansion of the forced orbit and of its Jacobian -/

section Smooth

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem smK_point5 (q0 : (X → ℝ) × ℝ) (z : X → ℂ)
    (Vh ω ε t : ℝ) (y₂ y₃ y₄ y₅ : X → ℝ) :
    q0 + ε • smK z Vh ω t + (ε ^ 2 • ((y₂, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 5 • ((y₅, (0 : ℝ)) : (X → ℝ) × ℝ)) =
      ((q0.1 + (ε • harm z ω t + ε ^ 2 • y₂ + ε ^ 3 • y₃ + ε ^ 4 • y₄ + ε ^ 5 • y₅),
        q0.2 + ε * (Vh * Real.cos (ω * t))) : (X → ℝ) × ℝ) := by
  ext <;> simp [smK, add_assoc]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem smK_lin5 (z : X → ℂ) (Vh ω ε t : ℝ)
    (y₂ y₃ y₄ y₅ : X → ℝ) :
    ε • smK z Vh ω t + (ε ^ 2 • ((y₂, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 5 • ((y₅, (0 : ℝ)) : (X → ℝ) × ℝ)) =
      ((ε • harm z ω t + ε ^ 2 • y₂ + ε ^ 3 • y₃ + ε ^ 4 • y₄ + ε ^ 5 • y₅, (0 : ℝ)) :
          (X → ℝ) × ℝ) +
        (ε * (Vh * Real.cos (ω * t))) • (((0 : X → ℝ), (1 : ℝ)) : (X → ℝ) × ℝ) := by
  ext <;> simp [smK, add_assoc]

set_option maxHeartbeats 1000000 in
/-- **The nonlinearity along the fourth-order orbit is `ε²h₂ + ε³h₃ + ε⁴h₄ + ε⁵h₅ + O(ε⁶)`.**
For a `C⁶` field with `F(q₀) = 0` and responses `y₂`, …, `y₅` bounded by `B` (with the first-order
displacement `k = smK z V̂ ω t`): `‖N_ε(t, εy₁ + ε²y₂ + … + ε⁵y₅) − ε²h₂ − ε³h₃ − ε⁴h₄ − ε⁵h₅‖ ≤
K ε⁶` for `0 ≤ ε ≤ ε₀` (the split fifth-order Taylor bound `taylor_split_five` of `F` at `q₀` for
`h₁ = εk`, `h₂ = ε²k₂ + … + ε⁵k₅`; the fifth-order version of
`ForcedOrbitFourth.smooth_h4_bound`). -/
@[tmio T, powerlib_foundation] theorem smooth_h5_bound {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 6 F q0) (hF0 : F q0 = 0) (Vh ω : ℝ)
    (A0' : Matrix X X ℝ) (z : X → ℂ) (y₂ y₃ y₄ y₅ : ℝ → X → ℝ) {B : ℝ}
    (hB : ∀ t, ‖smK z Vh ω t‖ ≤ B ∧ ‖y₂ t‖ ≤ B ∧ ‖y₃ t‖ ≤ B ∧ ‖y₄ t‖ ≤ B ∧ ‖y₅ t‖ ≤ B) :
    ∃ ε₀ K, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ t,
      ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t +
            ε ^ 5 • y₅ t) -
          ε ^ 2 • smH2 F q0 Vh ω A0' z t - ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t -
          ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t - ε ^ 5 • smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t‖ ≤
        K * ε ^ 6 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  obtain ⟨ε₀, K, hε₀, hb⟩ := exists_eps_five hF hB0
  refine ⟨min ε₀ 1, K + ‖A0'‖ * B, lt_min hε₀ one_pos, fun ε h0 h1 t => ?_⟩
  obtain ⟨hk, h2, h3, h4, h5⟩ := hB t
  have hk₂ : ‖((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h2
  have hk₃ : ‖((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h3
  have hk₄ : ‖((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h4
  have hk₅ : ‖((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h5
  have ht := hb ε h0 (h1.trans (min_le_left _ _)) _ _ _ _ _ hk hk₂ hk₃ hk₄ hk₅
  set k := smK z Vh ω t with hkd
  have hlin : fderiv ℝ F q0 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ))) =
      matX F q0 *ᵥ (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t +
        ε ^ 5 • y₅ t) + ε • smB F q0 Vh ω t := by
    rw [hkd, smK_lin5, map_add, map_smul, matX_mulVec, smB, smul_smul]
  have e : smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t +
          ε ^ 4 • y₄ t + ε ^ 5 • y₅ t) -
        ε ^ 2 • smH2 F q0 Vh ω A0' z t - ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t -
        ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t - ε ^ 5 • smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t =
      (F (q0 + ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        F q0 - fderiv ℝ F q0 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 k k) -
        ε ^ 3 • ((1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 k k k +
          fderiv ℝ (fderiv ℝ F) q0 k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) -
        ε ^ 4 • ((1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 k k k k +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 k k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          fderiv ℝ (fderiv ℝ F) q0 k ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
            ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) -
        ε ^ 5 • ((1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)))) q0
            k k k k k +
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 k k k
            ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 k k ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
            ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          fderiv ℝ (fderiv ℝ F) q0 k ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
            ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)
            ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ))) + ε ^ 6 • (A0' *ᵥ y₅ t) := by
    rw [hlin, hkd, smK_point5, hF0, smN, smH2, smH3, smH4, smH5]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hA := (Matrix.linfty_opNorm_mulVec A0' (y₅ t)).trans
    (mul_le_mul_of_nonneg_left h5 (norm_nonneg A0'))
  have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ ε ^ 6)
  linarith

set_option maxHeartbeats 8000000 in
/-- **The variational matrix along the fourth-order orbit is
`A + εA₁ + ε²A₂ + ε³A₃ + ε⁴A₄ + ε⁵A₅ + O(ε⁶)`** for a `C⁷` field and responses `y₂`, …, `y₅`
bounded by `B`, with `A₅ = D_x(∂ₓF)(q₀) y₅ + B₅` (`ForcedOrbitFifth.smB5`): the remainder is the
split fifth-order Taylor remainder of `∂ₓF` at `q₀` for `h₁ = εk`, `h₂ = ε²k₂ + … + ε⁵k₅`
(`taylor_split_five`; the fifth-order version of `ForcedOrbitFourth.smooth_B4_bound`). -/
@[tmio T, powerlib_foundation] theorem smooth_B5_bound {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 7 F q0) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ y₃ y₄ y₅ : ℝ → X → ℝ) {B : ℝ}
    (hB : ∀ t, ‖smK z Vh ω t‖ ≤ B ∧ ‖y₂ t‖ ≤ B ∧ ‖y₃ t‖ ≤ B ∧ ‖y₄ t‖ ≤ B ∧ ‖y₅ t‖ ≤ B) :
    ∃ ε₀ K, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ t,
      ‖smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t +
            ε ^ 5 • y₅ t) -
          matX F q0 - ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
          ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) -
          ε ^ 3 • (smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) -
          ε ^ 4 • (smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) -
          ε ^ 5 • (smDx F q0 (y₅ t) + smB5 F q0 Vh ω z y₂ y₃ y₄ t)‖ ≤ K * ε ^ 6 := by
  have hJ6 : ContDiffAt ℝ 6 (jacX F) q0 :=
    (hF.fderiv_right (m := 6) (by norm_num)).clm_comp contDiffAt_const
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  obtain ⟨ε₀, K, hε₀, hb⟩ := exists_eps_five hJ6 hB0
  refine ⟨ε₀, K, hε₀, fun ε h0 h1 t => ?_⟩
  obtain ⟨hk, h2, h3, h4, h5⟩ := hB t
  have hk₂ : ‖((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h2
  have hk₃ : ‖((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h3
  have hk₄ : ‖((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h4
  have hk₅ : ‖((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h5
  have ht := hb ε h0 h1 _ _ _ _ _ hk hk₂ hk₃ hk₄ hk₅
  set k := smK z Vh ω t with hkd
  set D1 := fderiv ℝ (jacX F) q0 with hD1
  set D2 := fderiv ℝ (fderiv ℝ (jacX F)) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 with hD3
  set D4 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0 with hD4
  set D5 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))))) q0 with hD5
  have hlin : D1 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ))) =
      ε • D1 ((harm z ω t, (0 : ℝ))) +
        (ε * (Vh * Real.cos (ω * t))) • D1 (((0 : X → ℝ), (1 : ℝ))) +
        ε ^ 2 • D1 ((y₂ t, (0 : ℝ))) + ε ^ 3 • D1 ((y₃ t, (0 : ℝ))) +
        ε ^ 4 • D1 ((y₄ t, (0 : ℝ))) + ε ^ 5 • D1 ((y₅ t, (0 : ℝ))) := by
    rw [hkd, smK_lin5, map_add, map_smul]
    have e : ((ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t + ε ^ 5 • y₅ t,
        (0 : ℝ)) : (X → ℝ) × ℝ) = ε • ((harm z ω t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ) := by
      ext <;> simp
    rw [e]
    simp only [map_add, map_smul]
    abel
  have e : smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t +
          ε ^ 4 • y₄ t + ε ^ 5 • y₅ t) -
        matX F q0 - ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
        ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) -
        ε ^ 3 • (smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) -
        ε ^ 4 • (smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) -
        ε ^ 5 • (smDx F q0 (y₅ t) + smB5 F q0 Vh ω z y₂ y₃ y₄ t) =
      LinearMap.toMatrix' ((jacX F (q0 + ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        jacX F q0 - D1 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 5 • ((y₅ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        ε ^ 2 • ((1 / 2 : ℝ) • D2 k k) -
        ε ^ 3 • ((1 / 6 : ℝ) • D3 k k k + D2 k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) -
        ε ^ 4 • ((1 / 24 : ℝ) • D4 k k k k +
          (1 / 2 : ℝ) • D3 k k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          D2 k ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • D2 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) -
        ε ^ 5 • ((1 / 120 : ℝ) • D5 k k k k k +
          (1 / 6 : ℝ) • D4 k k k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • D3 k k ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • D3 k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          D2 k ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • D2 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • D2 ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) :
          (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
    rw [hlin, smK_point5]
    simp only [smJ, smJV, smul_eq_mul, smDu, smDx, smM1, smMwV, smB2, smB3, smB4, smB5, matX,
      LinearMap.coe_mk, AddHom.coe_mk, hD1, hD2, hD3, hD4, hD5, hkd,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_add, smul_smul]
    module
  rw [e, Matrix.linfty_opNorm_toMatrix]
  exact ht

end Smooth

/-! ## The fourth coefficient of the variational series -/

section Coeff

variable {X : Type*} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 1000000 in
/-- **The fourth coefficient of the variational series is `A₅`.** Under the hypotheses of
`ForcedOrbitFourth.jacobian_coeff_four` (an analytic field, `T`-periodic responses `y₂`, `y₃`,
`y₄`, the power series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` of the variational matrix
along the small forced orbits) and a `T`-periodic fifth-order response `ẏ₅ = A y₅ + h₅`
(`ForcedOrbitFifth.smH5`): `R₃ = A₅ = D_x(∂ₓF)(q₀) y₅ + B₅` (`ForcedOrbitFifth.smB5`). The
truncation `εy₁ + … + ε⁵y₅` solves the forced system up to `O(ε⁶)` (`smooth_h5_bound`) and the
variational matrix along it is `A + εA₁ + … + ε⁵A₅ + O(ε⁶)` (`smooth_B5_bound`), so
`JacobianApprox.jacobian_coeff_approx` at `m = 3` applies. -/
@[tmio T, powerlib_foundation] theorem jacobian_coeff_five {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (matX F q0 *ᵥ y₃ t + smH3 F q0 Vh ω A0' z y₂ t) t)
    {y₄ : ℝ → X → ℝ} (h₄yp : ∀ t, y₄ (t + 2 * Real.pi / ω) = y₄ t)
    (h₄d : ∀ t, HasDerivAt y₄ (matX F q0 *ᵥ y₄ t + smH4 F q0 Vh ω A0' z y₂ y₃ t) t)
    {y₅ : ℝ → X → ℝ} (h₅yp : ∀ t, y₅ (t + 2 * Real.pi / ω) = y₅ t)
    (h₅d : ∀ t, HasDerivAt y₅ (matX F q0 *ᵥ y₅ t + smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t) t)
    {R : ℕ → ℝ → Matrix X X ℝ} {C r : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t) :
    R 3 = fun t => smDx F q0 (y₅ t) + smB5 F q0 Vh ω z y₂ y₃ y₄ t := by
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.contDiffAt
  have hF6 : ContDiffAt ℝ 6 F q0 := hF.contDiffAt
  have hF7 : ContDiffAt ℝ 7 F q0 := hF.contDiffAt
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  obtain ⟨hb, hbp, hNp, -, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨-, ρb, ε0s, -, -, -, hρb, hε0s, -, -, hNc, -⟩ := smooth_estimates hF3 hF0 Vh ω A0'
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  have hy₄c : Continuous y₄ := continuous_iff_continuousAt.2 fun t => (h₄d t).continuousAt
  have hy₅c : Continuous y₅ := continuous_iff_continuousAt.2 fun t => (h₅d t).continuousAt
  obtain ⟨M1, hM1⟩ := Periodic.exists_bound_of_periodic (ForcedOrbitSecond.continuous_smK z Vh ω)
    (ForcedOrbitSecond.smK_periodic z Vh hω.ne') hT
  obtain ⟨M2, hM2⟩ := Periodic.exists_bound_of_periodic hy₂c h₂yp hT
  obtain ⟨M3, hM3⟩ := Periodic.exists_bound_of_periodic hy₃c h₃yp hT
  obtain ⟨M4, hM4⟩ := Periodic.exists_bound_of_periodic hy₄c h₄yp hT
  obtain ⟨M5, hM5⟩ := Periodic.exists_bound_of_periodic hy₅c h₅yp hT
  set B := max (max M1 M2) (max (max M3 M4) M5) with hBd
  have hB : ∀ t, ‖smK z Vh ω t‖ ≤ B ∧ ‖y₂ t‖ ≤ B ∧ ‖y₃ t‖ ≤ B ∧ ‖y₄ t‖ ≤ B ∧
      ‖y₅ t‖ ≤ B := fun t =>
    ⟨(hM1 t).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hM2 t).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hM3 t).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
      (hM4 t).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
      (hM5 t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hhB : ∀ t, ‖harm z ω t‖ ≤ B := fun t => (norm_fst_le (smK z Vh ω t)).trans (hB t).1
  obtain ⟨ε₁, K₁, hε₁, hN5⟩ := smooth_h5_bound hF6 hF0 Vh ω A0' z y₂ y₃ y₄ y₅ hB
  obtain ⟨ε₂, K₂, hε₂, hJ5⟩ := smooth_B5_bound hF7 Vh ω A0' z y₂ y₃ y₄ y₅ hB
  set ε₀ := min (min ε₁ ε₂) (min 1 (min ε0s (ρb / (5 * B + 1)))) with hε₀d
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (lt_min one_pos (lt_min hε0s (by positivity)))
  have hε₀1 : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀2 : ε₀ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀3 : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀4 : ε₀ ≤ ε0s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀5 : ε₀ ≤ ρb / (5 * B + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the approximate orbit `εy₁ + ε²y₂ + ε³y₃ + ε⁴y₄ + ε⁵y₅` and its residual
  set ya : ℝ → ℝ → X → ℝ := fun ε t => ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t +
    ε ^ 4 • y₄ t + ε ^ 5 • y₅ t with hyad
  have hyab : ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ t, ‖ya ε t‖ ≤ 5 * B * ε ∧ ‖ya ε t‖ ≤ ρb := by
    intro ε h0 h1 t
    have hε1 : ε ≤ 1 := h1.trans hε₀3
    have e2 : ε ^ 2 ≤ ε := pow_le_of_le_one h0 hε1 two_ne_zero
    have e3 : ε ^ 3 ≤ ε := pow_le_of_le_one h0 hε1 (by norm_num)
    have e4 : ε ^ 4 ≤ ε := pow_le_of_le_one h0 hε1 (by norm_num)
    have e5 : ε ^ 5 ≤ ε := pow_le_of_le_one h0 hε1 (by norm_num)
    obtain ⟨-, h2, h3, h4, h5⟩ := hB t
    have hn : ‖ya ε t‖ ≤ 5 * B * ε := by
      refine (norm_add_le (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t)
        (ε ^ 5 • y₅ t)).trans ?_
      refine (add_le_add (norm_add₄_le (a := ε • harm z ω t) (b := ε ^ 2 • y₂ t)
        (c := ε ^ 3 • y₃ t) (d := ε ^ 4 • y₄ t)) le_rfl).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (hhB t) h0
      have := mul_le_mul e2 h2 (norm_nonneg _) h0
      have := mul_le_mul e3 h3 (norm_nonneg _) h0
      have := mul_le_mul e4 h4 (norm_nonneg _) h0
      have := mul_le_mul e5 h5 (norm_nonneg _) h0
      linarith
    refine ⟨hn, hn.trans ?_⟩
    have h := h1.trans hε₀5
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set ρ : ℝ → ℝ → X → ℝ := fun ε t => if 0 ≤ ε ∧ ε ≤ ε₀ then
    ε ^ 2 • smH2 F q0 Vh ω A0' z t + ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t +
      ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t + ε ^ 5 • smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t -
      smN F q0 Vh ω A0' ε t (ya ε t) else 0 with hρd
  have hyap : ∀ ε t, ya ε (t + 2 * Real.pi / ω) = ya ε t := fun ε t => by
    simp only [hyad, hpp t, h₂yp t, h₃yp t, h₄yp t, h₅yp t]
  have hρc : ∀ ε, Continuous (ρ ε) := by
    intro ε
    by_cases h : 0 ≤ ε ∧ ε ≤ ε₀
    · simp only [hρd, h, and_self, ↓reduceIte]
      have hyac : Continuous (ya ε) := by
        simp only [hyad]
        exact (((((ForcedOrbit.continuous_harm z ω).const_smul ε).add
          (hy₂c.const_smul (ε ^ 2))).add (hy₃c.const_smul (ε ^ 3))).add
          (hy₄c.const_smul (ε ^ 4))).add (hy₅c.const_smul (ε ^ 5))
      have hNy : Continuous fun t => smN F q0 Vh ω A0' ε t (ya ε t) :=
        (hNc ε h.1 (h.2.trans hε₀4)).comp_continuous (continuous_id.prodMk hyac) fun t =>
          ⟨mem_univ _, mem_closedBall_zero_iff.2 (hyab ε h.1 h.2 t).2⟩
      exact (((((continuous_smH2 F q0 Vh ω A0' z).const_smul (ε ^ 2)).add
        ((continuous_smH3 F q0 Vh ω A0' z hy₂c).const_smul (ε ^ 3))).add
        ((continuous_smH4 F q0 Vh ω A0' z hy₂c hy₃c).const_smul (ε ^ 4))).add
        ((continuous_smH5 F q0 Vh ω A0' z hy₂c hy₃c hy₄c).const_smul (ε ^ 5))).sub hNy
    · simp only [hρd, h, ↓reduceIte]
      exact continuous_const
  have hρp : ∀ ε t, ρ ε (t + 2 * Real.pi / ω) = ρ ε t := fun ε t => by
    simp only [hρd]
    split_ifs
    · rw [smH2_periodic F q0 Vh hω.ne' A0' z, smH3_periodic F q0 Vh hω.ne' A0' z h₂yp,
        smH4_periodic F q0 Vh hω.ne' A0' z h₂yp h₃yp,
        smH5_periodic F q0 Vh hω.ne' A0' z h₂yp h₃yp h₄yp, hNp, hyap]
    · rfl
  have hya : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t, ‖ya ε t‖ ≤ (5 * B) * ε ∧
      ‖ρ ε t‖ ≤ K₁ * ε ^ (3 + 3) ∧
      HasDerivAt (ya ε) (F (q0.1 + ya ε t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ ya ε t) + ρ ε t) t := by
    intro ε h0 h1 t
    have hρe : ρ ε t = ε ^ 2 • smH2 F q0 Vh ω A0' z t + ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t +
        ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t + ε ^ 5 • smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t -
        smN F q0 Vh ω A0' ε t (ya ε t) := by
      simp only [hρd, h0.le, h1, and_self, ↓reduceIte]
    refine ⟨(hyab ε h0.le h1 t).1, ?_, ?_⟩
    · rw [hρe, ← norm_neg]
      have e : -(ε ^ 2 • smH2 F q0 Vh ω A0' z t + ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t +
          ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t + ε ^ 5 • smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t -
          smN F q0 Vh ω A0' ε t (ya ε t)) =
          smN F q0 Vh ω A0' ε t (ya ε t) - ε ^ 2 • smH2 F q0 Vh ω A0' z t -
            ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t - ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t -
            ε ^ 5 • smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t := by abel
      rw [e]
      exact hN5 ε h0.le (h1.trans hε₀1) t
    · have hd := (((((hpd t).const_smul ε).add ((h₂d t).const_smul (ε ^ 2))).add
        ((h₃d t).const_smul (ε ^ 3))).add ((h₄d t).const_smul (ε ^ 4))).add
        ((h₅d t).const_smul (ε ^ 5))
      refine hd.congr_deriv ?_
      rw [← smN_rhs F q0 Vh ω A0' ε t (ya ε t), hρe]
      simp only [hyad, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
      abel
  -- the variational matrix along the approximate orbit
  set S : ℕ → ℝ → Matrix X X ℝ := fun n => if n = 0 then
    (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) else if n = 1 then
    (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) else if n = 2 then
    (fun t => smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) else
    (fun t => smDx F q0 (y₅ t) + smB5 F q0 Vh ω z y₂ y₃ y₄ t) with hSd
  have hS : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t, ‖smJ F q0 Vh ω A0' ε t (ya ε t) -
      physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑ n ∈ Finset.range (3 + 1), ε ^ n • S n t) ω ε t‖ ≤ K₂ * ε ^ (3 + 3) := by
    intro ε h0 h1 t
    have e : smJ F q0 Vh ω A0' ε t (ya ε t) - physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑ n ∈ Finset.range (3 + 1), ε ^ n • S n t) ω ε t =
        smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t +
            ε ^ 5 • y₅ t) -
          matX F q0 - ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
          ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) -
          ε ^ 3 • (smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) -
          ε ^ 4 • (smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) -
          ε ^ 5 • (smDx F q0 (y₅ t) + smB5 F q0 Vh ω z y₂ y₃ y₄ t) := by
      rw [hlink t]
      simp only [physJ, Finset.sum_range_succ, Finset.sum_range_zero, hSd, hyad]
      simp only [one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
        pow_zero, pow_one, one_smul, zero_add, smul_add, smul_smul,
        show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
        show (3 : ℕ) ≠ 2 by norm_num, show (2 : ℕ) ≠ 1 by norm_num]
      module
    rw [e]
    exact hJ5 ε h0.le (h1.trans hε₀2) t
  have h := JacobianApprox.jacobian_coeff_approx hF hF0 hω A0' hL hR hz hr hRb hRJ 3 hε₀ hyap
    hρc hρp hya hS 3 le_rfl
  rw [h, hSd]
  simp

end Coeff

end powerlib.ParametricResonance.ForcedOrbitFifth
