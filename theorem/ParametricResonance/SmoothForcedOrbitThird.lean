import theorem.ParametricResonance.ForcedOrbitThirdOrder
import theorem.ParametricResonance.SmoothForcedOrbitSecond

/-! # The forced orbit of a smooth field on the degenerate first-order boundary `Δ = 0`

`ForcedOrbitSecond.smooth_orbit_boundary_floquet` and `ForcedOrbitSecond.smooth_orbit_boundary`
decide the forced orbit of a `C⁴` field `F(x, w)` (equilibrium `F(x₀, w₀) = 0`, drive
`w₀ + εV̂ cos ωt`, state perturbation `εA₀'`) on the first-order boundary `|λ₁| = |g/2|` by the sign
of `Δ = orbitMixed P Q A_s ω A₀' A₁ A₂`; `Δ = 0` needs the next order. This file decides it for a
`C⁵` field, at the levels L1 (Floquet multipliers of the variational equation of the actual forced
orbit) and L0 (the nonlinear orbit), through `ForcedOrbitThird.orbit_boundary_third`.

The third-order data are explicit in the derivatives of the field at `q₀ = (x₀, w₀)`, the
first-order displacement `k(t) = (Re{z e^{jωt}}, V̂ cos ωt)` (`ForcedOrbitSecond.smK`) and the
second-order state response `k₂(t) = (y₂(t), 0)`:
* the third-order forcing `h₃ = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, k₂] + A₀' y₂` (`smH3`): the cubic
  term of the field on the first-order displacement, the quadratic term coupling the first- and
  second-order displacements, and the state perturbation on the second-order response; `y₃` is
  its periodic response `ẏ₃ = ∂ₓF(q₀) y₃ + h₃`;
* the third-order part of the Jacobian along the second-order orbit
  `B₃ = ⅙ D³(∂ₓF)(q₀)[k, k, k] + D²(∂ₓF)(q₀)[k, k₂]` (`smB3`), so that the variational matrix is
  `A₀ + ε A₁ + ε² A₂ + ε³ A₃ + O(ε⁴)` with `A₂ = D_x(∂ₓF)(q₀)[y₂] + ½ D²(∂ₓF)(q₀)[k, k]` and
  `A₃ = D_x(∂ₓF)(q₀)[y₃] + B₃`;
* the decisive quantity `Δ₃ = RemainderThird.physThird P Q A_s ω A₀' A₁ A₂ A₃`.
On `|λ₁| = |g/2|`, `Re λ₁ < 0`, `Δ = 0`: `Δ₃ > 0` gives all Floquet multipliers inside the unit
circle and a locally exponentially stable nonlinear orbit, `Δ₃ < 0` Floquet instability and an
unstable nonlinear orbit, for all small `ε > 0` (`smooth_orbit_boundary_third_floquet`,
`smooth_orbit_boundary_third`). The estimates are the split Taylor bound `taylor_split` (no
symmetry of the derivatives is used: `D²F(q₀)[k, k₂]` is the derivative of `F'` in the direction
`k` applied to `k₂`).

Model boundary.
* `F : ℝ^X × ℝ → ℝ^X` (finite `X`, sup norms), `ContDiffAt ℝ 5 F q₀` (`C⁴` for the orbit
  expansion, `C⁵` for the third-order Jacobian), `F(q₀) = 0`; scalar input `w₀ + εV̂ cos ωt`,
  `ω > 0`, `T = 2π/ω`; state perturbation `εA₀'` with a constant real `A₀'`; deviation coordinates
  `x = state − x₀`.
* Real modal coordinates `Q ∂ₓF(q₀) P = diag(complexSymm(0, ω/2), A_s)` with
  `ρ(e^{TA_s}) < 1`; `z` with `(jωI − ∂ₓF(q₀)) z = V̂ ∂_wF(q₀)`; `y₂`, `y₃` any `T`-periodic
  solutions of `ẏ₂ = ∂ₓF(q₀) y₂ + h₂`, `ẏ₃ = ∂ₓF(q₀) y₃ + h₃` (`ForcedOrbitSecond.smH2`, `smH3`).
* The first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`,
  `A₁ = ForcedOrbit.smA1`) with `Δ = 0`. Conclusions for all sufficiently small `ε > 0`; `Δ₃ = 0`
  is not decided here (for analytic fields the next nonvanishing coefficient decides:
  `SmoothAllOrders.smooth_orbit_all_orders`, `SmoothAllOrders.analytic_kappa_low`; for two states
  `Δ₃` can be negative or zero, `theorem/ParametricResonance/TwoStateCounterexample.lean`, and the
  nonlinear verdicts for that family are
  `theorem/ParametricResonance/TwoStateCounterexampleOrbit.lean`).
* Solutions of the stability statements are integral curves on `[s, ∞)`, those of the instability
  statements on segments `[s, t]`.

Source: the open item of `theorem/ParametricResonance/ForcedOrbitCriticalMultipliers.lean` (Scope:
"`Δ = 0` (next order …)") and of `theorem/ParametricResonance/SmoothForcedOrbitSecond.lean` (Model
boundary: "`Δ = 0` is not decided (it needs the next order)"); third-order perturbation of a
forced periodic orbit (Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5);
`ForcedOrbitThird.orbit_boundary_third`, `ForcedOrbitSecond.smooth_orbit_L0`,
`ForcedOrbitSecond.taylor_two`, `ForcedOrbit.quad_remainder`,
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`.

Results.
* `taylor_three` — `‖G(q₀ + h) − G(q₀) − G'h − ½G''hh − ⅙G'''hhh‖ ≤ L‖h‖⁴`;
  `taylor_split` — the expansion of `G(q₀ + h₁ + h₂)` to the orders `‖h₁‖⁴`, `‖h₁‖²‖h₂‖`, `‖h₂‖²`.
* `smH3`, `smB3`, `continuous_smH3`, `smH3_periodic`, `continuous_smB3` — the third-order data;
  `third_response` — existence, uniqueness and Green-function form of `y₃`.
* `smooth_h3_bound`, `smooth_B3_bound` — the third-order estimates of the nonlinearity and of the
  Jacobian along the second-order orbit.
* `smooth_orbit_boundary_third_floquet` — level L1 on `Δ = 0`, decided by the sign of `Δ₃`.
* `smooth_orbit_boundary_third` — level L0 on `Δ = 0`.

Corrections.
None: an extension (the case `Δ = 0` of `ForcedOrbitSecond.smooth_orbit_boundary`).

Family and connection conclusions.
None: static evidence on smooth periodically forced ODEs (forced orbit, Floquet multipliers,
local exponential stability and instability).
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitThird

set_option maxSynthPendingDepth 3

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open ForcedOrbit (jacX matX matX_mulVec smDx smM1 smMwV smB smN smJ smJV smDu smA1 smooth_estimates
  smooth_link harm norm_prod_zero continuous_toMatrix exists_minv_of_modal exists_lipschitz_ball
  quad_remainder smN_rhs)
open ForcedOrbitSecond (taylor_two smK smH2 smB2 smooth_h2_bound smooth_jac_lip continuous_smK
  smK_periodic smK_smul continuous_smH2 continuous_smB2 smH2_periodic orbitMixed smooth_orbit_L0)
open BlockAveraging (expS physJ physLeft physRight)
open TwoToOne (modReal)
open RemainderThird (physThird)
open Transform (complexSymm)

/-! ## Third-order Taylor bounds -/

section Taylor

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Third-order Taylor bound.** If `G`, `G'`, `G''` are differentiable on the ball
`‖q − q₀‖ ≤ r` and `G'''` is Lipschitz at `q₀` (`‖G'''(q) − G'''(q₀)‖ ≤ L ‖q − q₀‖`), then
`‖G(q₀ + h) − G(q₀) − G'(q₀) h − ½ G''(q₀) h h − ⅙ G'''(q₀) h h h‖ ≤ L ‖h‖⁴` for `‖h‖ ≤ r` (mean
value inequality for `s ↦ G(q₀ + s h) − s G'h − (s²/2) G''hh − (s³/6) G'''hhh`, whose derivative is
bounded by `ForcedOrbitSecond.taylor_two` for `G'`). -/
@[tmio T, powerlib_foundation] theorem taylor_three {G : P → V} {q0 : P} {r L : ℝ} (hL0 : 0 ≤ L)
    (hd : ∀ q ∈ closedBall q0 r, HasFDerivAt G (fderiv ℝ G q) q)
    (hd2 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) q) q)
    (hd3 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ G))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q) q)
    (hL : ∀ q ∈ closedBall q0 r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q -
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0‖ ≤ L * ‖q - q0‖)
    {h : P} (hh : ‖h‖ ≤ r) :
    ‖G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h h -
      (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h h h‖ ≤ L * ‖h‖ ^ 4 := by
  set D2 := fderiv ℝ (fderiv ℝ G) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 with hD3
  set g : ℝ → V := fun s => G (q0 + s • h) - s • fderiv ℝ G q0 h - (s ^ 2 / 2) • D2 h h -
    (s ^ 3 / 6) • D3 h h h with hg
  set g' : ℝ → V := fun s => fderiv ℝ G (q0 + s • h) h - fderiv ℝ G q0 h - s • D2 h h -
    (s ^ 2 / 2) • D3 h h h with hg'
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
    exact (((h1.sub h2).sub h3).sub h4).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ L * ‖h‖ ^ 4 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hm : ‖s • h‖ ≤ r := (hsn s hs').trans hh
    have ht := taylor_two (G := fderiv ℝ G) (q0 := q0) (r := r) (L := L) hL0 hd2 hd3 hL hm
    have e : g' s = (fderiv ℝ G (q0 + s • h) - fderiv ℝ G q0 - D2 (s • h) -
        (1 / 2 : ℝ) • D3 (s • h) (s • h)) h := by
      simp only [hg', map_smul, _root_.sub_apply, _root_.smul_apply,
        smul_smul]
      congr 1
      congr 1
      ring
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h0 := norm_nonneg h
    calc _ ≤ L * ‖s • h‖ ^ 3 * ‖h‖ := mul_le_mul_of_nonneg_right ht h0
      _ ≤ L * ‖h‖ ^ 3 * ‖h‖ := by
          have := hsn s hs'
          gcongr
      _ = L * ‖h‖ ^ 4 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  have e : g 1 - g 0 = G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • D2 h h -
      (1 / 6 : ℝ) • D3 h h h := by
    simp only [hg, one_smul, zero_smul, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero]
    abel
  rw [← e]
  exact hmv

/-- **The split Taylor bound.** Under the hypotheses of `taylor_three` and a Lipschitz derivative
on the ball (`‖G'(q) − G'(q')‖ ≤ L₁ ‖q − q'‖`), with `G''` Lipschitz at `q₀` (constant `L₂`) and
`G'''` Lipschitz at `q₀` (constant `L₃`): for `‖h₁‖ + ‖h₂‖ ≤ r`,
`‖G(q₀ + h₁ + h₂) − G(q₀) − G'(h₁ + h₂) − ½G''h₁h₁ − ⅙G'''h₁h₁h₁ − G''h₁h₂‖ ≤
L₁‖h₂‖² + L₂‖h₁‖²‖h₂‖ + L₃‖h₁‖⁴` (the quadratic remainder around `q₀ + h₁` in the direction `h₂`,
the first-order remainder of `G'` at `q₀` in the direction `h₁`, and `taylor_three`). -/
@[tmio T, powerlib_foundation] theorem taylor_split {G : P → V} {q0 : P} {r L₁ L₂ L₃ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hd : ∀ q ∈ closedBall q0 r, HasFDerivAt G (fderiv ℝ G q) q)
    (hl : ∀ q ∈ closedBall q0 r, ∀ q' ∈ closedBall q0 r,
      ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ L₁ * ‖q - q'‖)
    (hd2 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) q) q)
    (hl2 : ∀ q ∈ closedBall q0 r,
      ‖fderiv ℝ (fderiv ℝ G) q - fderiv ℝ (fderiv ℝ G) q0‖ ≤ L₂ * ‖q - q0‖)
    (hd3 : ∀ q ∈ closedBall q0 r, HasFDerivAt (fderiv ℝ (fderiv ℝ G))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q) q)
    (hl3 : ∀ q ∈ closedBall q0 r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q -
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0‖ ≤ L₃ * ‖q - q0‖)
    {h₁ h₂ : P} (hh : ‖h₁‖ + ‖h₂‖ ≤ r) :
    ‖G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
        fderiv ℝ (fderiv ℝ G) q0 h₁ h₂‖ ≤
      L₁ * ‖h₂‖ ^ 2 + L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ + L₃ * ‖h₁‖ ^ 4 := by
  have h10 := norm_nonneg h₁
  have h20 := norm_nonneg h₂
  have hsub : closedBall (q0 + h₁) ‖h₂‖ ⊆ closedBall q0 r := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    have : ‖q - q0‖ ≤ ‖q - (q0 + h₁)‖ + ‖h₁‖ := by
      have := norm_add_le (q - (q0 + h₁)) h₁
      rwa [show q - (q0 + h₁) + h₁ = q - q0 by abel] at this
    linarith
  have ha := quad_remainder hL₁ hd hl hsub
  have hm : ‖h₁‖ ≤ r := by linarith
  have hb := (convex_closedBall q0 ‖h₁‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun q hq => (hd2 q (closedBall_subset_closedBall hm hq)).hasFDerivWithinAt)
    (fun q hq => (hl2 q (closedBall_subset_closedBall hm hq)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hq) hL₂))
    (mem_closedBall_self (by positivity))
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] : q0 + h₁ ∈ _)
  rw [add_sub_cancel_left] at hb
  have hb' : ‖(fderiv ℝ G (q0 + h₁) - fderiv ℝ G q0 - fderiv ℝ (fderiv ℝ G) q0 h₁) h₂‖ ≤
      L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ L₂ * ‖h₁‖ * ‖h₁‖ * ‖h₂‖ := mul_le_mul_of_nonneg_right hb h20
      _ = L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ := by ring
  have hc := taylor_three hL₃ hd hd2 hd3 hl3 hm
  have e : G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
        fderiv ℝ (fderiv ℝ G) q0 h₁ h₂ =
      (G (q0 + h₁ + h₂) - G (q0 + h₁) - fderiv ℝ G (q0 + h₁) h₂) +
        (fderiv ℝ G (q0 + h₁) - fderiv ℝ G q0 - fderiv ℝ (fderiv ℝ G) q0 h₁) h₂ +
        (G (q0 + h₁) - G q0 - fderiv ℝ G q0 h₁ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁) := by
    simp only [_root_.sub_apply, map_add]
    abel
  rw [e]
  calc _ ≤ ‖G (q0 + h₁ + h₂) - G (q0 + h₁) - fderiv ℝ G (q0 + h₁) h₂‖ +
        ‖(fderiv ℝ G (q0 + h₁) - fderiv ℝ G q0 - fderiv ℝ (fderiv ℝ G) q0 h₁) h₂‖ +
        ‖G (q0 + h₁) - G q0 - fderiv ℝ G q0 h₁ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁‖ := norm_add₃_le
    _ ≤ L₁ * ‖h₂‖ ^ 2 + L₂ * ‖h₁‖ ^ 2 * ‖h₂‖ + L₃ * ‖h₁‖ ^ 4 := by gcongr

end Taylor

/-! ## The third-order data of a smooth field -/

section Smooth

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The third-order forcing along the second-order orbit:
`h₃(t) = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, k₂] + A₀' y₂(t)`, `k = smK z V̂ ω t`, `k₂ = (y₂(t), 0)`. -/
def smH3 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t) (smK z Vh ω t)
      (smK z Vh ω t) +
    fderiv ℝ (fderiv ℝ F) q0 (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) + A0' *ᵥ y₂ t

/-- The third-order part of the Jacobian along the second-order orbit:
`B₃(t) = ⅙ D³(∂ₓF)(q₀)[k, k, k] + D²(∂ₓF)(q₀)[k, k₂]`. -/
def smB3 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (z : X → ℂ)
    (y₂ : ℝ → X → ℝ) (t : ℝ) : Matrix X X ℝ :=
  LinearMap.toMatrix' (((1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) +
    fderiv ℝ (fderiv ℝ (jacX F)) q0 (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :
      (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem continuous_smH3 (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ) (z : X → ℂ) {y₂ : ℝ → X → ℝ}
    (hy₂ : Continuous y₂) : Continuous (smH3 F q0 Vh ω A0' z y₂) := by
  have hk := continuous_smK z Vh ω
  have hk₂ : Continuous fun t => ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₂.prodMk continuous_const
  have h1 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0).continuous.comp hk).clm_apply hk).clm_apply hk)
  have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ F) q0 (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hk).clm_apply hk₂
  have h3 : Continuous fun t => A0' *ᵥ y₂ t := continuous_const.matrix_mulVec hy₂
  exact ((h1.const_smul (1 / 6 : ℝ)).add h2).add h3

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem smH3_periodic (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh : ℝ) {ω : ℝ} (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (z : X → ℂ)
    {y₂ : ℝ → X → ℝ} (hy₂ : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t) (t : ℝ) :
    smH3 F q0 Vh ω A0' z y₂ (t + 2 * Real.pi / ω) = smH3 F q0 Vh ω A0' z y₂ t := by
  rw [smH3, smH3, smK_periodic z Vh hω, hy₂]

@[tmio T, powerlib_foundation] theorem continuous_smB3 (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (z : X → ℂ) {y₂ : ℝ → X → ℝ} (hy₂ : Continuous y₂) :
    Continuous (smB3 F q0 Vh ω z y₂) := by
  have hk := continuous_smK z Vh ω
  have hk₂ : Continuous fun t => ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₂.prodMk continuous_const
  have h1 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0).continuous.comp hk).clm_apply hk).clm_apply
      hk)
  have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ (jacX F)) q0 (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ (jacX F)) q0).continuous.comp hk).clm_apply hk₂
  exact continuous_toMatrix.comp ((h1.const_smul (1 / 6 : ℝ)).add h2)

/-- The third-order forced response exists and is unique: with `(I − e^{TA})⁻¹` (`A = ∂ₓF(q₀)`,
`T = 2π/ω`) and a continuous `T`-periodic `y₂`, the `T`-periodic solutions of
`ẏ₃ = A y₃ + h₃` are exactly the Green function `y₃ = G h₃` (`ForcedOrbit.green`). -/
@[tmio T, powerlib_foundation] theorem third_response {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} {Minv : Matrix X X ℝ} {Vh ω : ℝ} (hω : 0 < ω)
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) (A0' : Matrix X X ℝ)
    (z : X → ℂ) {y₂ : ℝ → X → ℝ} (hy₂ : Continuous y₂)
    (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t) :
    (∀ t, ForcedOrbit.green (matX F q0) Minv (2 * Real.pi / ω) (smH3 F q0 Vh ω A0' z y₂)
        (t + 2 * Real.pi / ω) =
      ForcedOrbit.green (matX F q0) Minv (2 * Real.pi / ω) (smH3 F q0 Vh ω A0' z y₂) t) ∧
    (∀ t, HasDerivAt (ForcedOrbit.green (matX F q0) Minv (2 * Real.pi / ω)
        (smH3 F q0 Vh ω A0' z y₂))
      (matX F q0 *ᵥ ForcedOrbit.green (matX F q0) Minv (2 * Real.pi / ω)
        (smH3 F q0 Vh ω A0' z y₂) t + smH3 F q0 Vh ω A0' z y₂ t) t) ∧
    ∀ y₃ : ℝ → X → ℝ, (∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t) →
      (∀ t, HasDerivAt y₃ (matX F q0 *ᵥ y₃ t + smH3 F q0 Vh ω A0' z y₂ t) t) →
      y₃ = ForcedOrbit.green (matX F q0) Minv (2 * Real.pi / ω) (smH3 F q0 Vh ω A0' z y₂) := by
  have hc := continuous_smH3 F q0 Vh ω A0' z hy₂
  have hp := smH3_periodic F q0 Vh hω.ne' A0' z h₂yp
  refine ⟨ForcedOrbit.green_periodic _ _ _ hc hp, ForcedOrbit.green_hasDerivAt hL hR hc hp,
    fun y₃ hy hd => funext fun t => ForcedOrbit.periodic_eq_green hL hR hc hp hd hy t⟩

/-- The balls of the split Taylor bound for a `C⁴` map. -/
@[tmio T, powerlib_foundation] private theorem exists_split_ball {P V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : P → V} {q0 : P} (hG : ContDiffAt ℝ 4 G q0) :
    ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ h₁ h₂ : P, ‖h₁‖ + ‖h₂‖ ≤ r →
      ‖G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
          fderiv ℝ (fderiv ℝ G) q0 h₁ h₂‖ ≤
        L * (‖h₁‖ ^ 4 + ‖h₁‖ ^ 2 * ‖h₂‖ + ‖h₂‖ ^ 2) := by
  obtain ⟨r1, L1, hr1, hL1, hd1, hl1⟩ := exists_lipschitz_ball (hG.of_le (by norm_num))
  have hG1 : ContDiffAt ℝ 3 (fderiv ℝ G) q0 := hG.fderiv_right (m := 3) (by norm_num)
  obtain ⟨r2, L2, hr2, hL2, hd2, hl2⟩ := exists_lipschitz_ball (hG1.of_le (by norm_num))
  have hG2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ G)) q0 := hG1.fderiv_right (m := 2) (by norm_num)
  obtain ⟨r3, L3, hr3, hL3, hd3, hl3⟩ := exists_lipschitz_ball hG2
  set r := min r1 (min r2 r3) with hr
  have hs1 : closedBall q0 r ⊆ closedBall q0 r1 := closedBall_subset_closedBall (min_le_left _ _)
  have hs2 : closedBall q0 r ⊆ closedBall q0 r2 :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : closedBall q0 r ⊆ closedBall q0 r3 :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, L1 + L2 + L3, lt_min hr1 (lt_min hr2 hr3), by positivity, fun h₁ h₂ hh => ?_⟩
  have ht := taylor_split hL1 hL2 hL3 (fun q hq => hd1 q (hs1 hq))
    (fun q hq q' hq' => hl1 q (hs1 hq) q' (hs1 hq')) (fun q hq => hd2 q (hs2 hq))
    (fun q hq => hl2 q (hs2 hq) q0 (mem_closedBall_self hr2.le)) (fun q hq => hd3 q (hs3 hq))
    (fun q hq => hl3 q (hs3 hq) q0 (mem_closedBall_self hr3.le)) hh
  refine ht.trans ?_
  have a1 := norm_nonneg h₁
  have a2 := norm_nonneg h₂
  have b1 : 0 ≤ ‖h₂‖ ^ 2 := by positivity
  have b2 : 0 ≤ ‖h₁‖ ^ 2 * ‖h₂‖ := by positivity
  have b3 : 0 ≤ ‖h₁‖ ^ 4 := by positivity
  nlinarith [mul_nonneg hL1 b2, mul_nonneg hL1 b3, mul_nonneg hL2 b1, mul_nonneg hL2 b3,
    mul_nonneg hL3 b1, mul_nonneg hL3 b2]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem smK_point (q0 : (X → ℝ) × ℝ) (z : X → ℂ)
    (Vh ω ε t : ℝ) (y : X → ℝ) :
    q0 + ε • smK z Vh ω t + ε ^ 2 • ((y, (0 : ℝ)) : (X → ℝ) × ℝ) =
      ((q0.1 + (ε • harm z ω t + ε ^ 2 • y), q0.2 + ε * (Vh * Real.cos (ω * t))) :
        (X → ℝ) × ℝ) := by
  ext <;> simp [smK, add_assoc]

/-- The nonlinearity along the second-order orbit is `ε² h₂ + ε³ h₃ + O(ε⁴)`: with `F(q₀) = 0`,
`N_ε(t, ε y₁ + ε² y₂) − ε² h₂ − ε³ h₃` is the split Taylor remainder of `F` at `q₀` for
`h₁ = ε k`, `h₂ = ε² (y₂, 0)` (`taylor_split`), for a `C⁴` field. -/
@[tmio T, powerlib_foundation] theorem smooth_h3_bound {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) (Vh ω : ℝ)
    (A0' : Matrix X X ℝ) (z : X → ℂ) (y₂ : ℝ → X → ℝ) :
    ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ ε t,
      ‖ε • smK z Vh ω t‖ + ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ r →
      ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - ε ^ 2 • smH2 F q0 Vh ω A0' z t -
          ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t‖ ≤
        L * (‖ε • smK z Vh ω t‖ ^ 4 + ‖ε • smK z Vh ω t‖ ^ 2 *
          ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ +
          ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ^ 2) := by
  obtain ⟨r, L, hr, hL, hsplit⟩ := exists_split_ball hF
  refine ⟨r, L, hr, hL, fun ε t hk => ?_⟩
  have ht := hsplit _ _ hk
  set k := smK z Vh ω t with hkd
  set k₂ : (X → ℝ) × ℝ := (y₂ t, 0) with hk₂
  set D2 := fderiv ℝ (fderiv ℝ F) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 with hD3
  have hlin : fderiv ℝ F q0 (ε • k + ε ^ 2 • k₂) =
      matX F q0 *ᵥ (ε • harm z ω t + ε ^ 2 • y₂ t) + ε • smB F q0 Vh ω t := by
    rw [map_add, hkd, smK_smul, map_add, map_smul, map_smul, Matrix.mulVec_add, matX_mulVec,
      matX_mulVec, smB, smul_smul, hk₂]
    rw [show ((ε ^ 2 • y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) = ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) by
      simp, map_smul]
    abel
  have hquad : D2 (ε • k) (ε • k) = ε ^ 2 • D2 k k := by
    simp only [map_smul, _root_.smul_apply, smul_smul, sq]
  have hcub : D3 (ε • k) (ε • k) (ε • k) = ε ^ 3 • D3 k k k := by
    simp only [map_smul, _root_.smul_apply, smul_smul]
    ring_nf
  have hmix : D2 (ε • k) (ε ^ 2 • k₂) = ε ^ 3 • D2 k k₂ := by
    simp only [map_smul, _root_.smul_apply, smul_smul]
    ring_nf
  have e : smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) -
        ε ^ 2 • smH2 F q0 Vh ω A0' z t - ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t =
      F (q0 + ε • k + ε ^ 2 • k₂) - F q0 - fderiv ℝ F q0 (ε • k + ε ^ 2 • k₂) -
        (1 / 2 : ℝ) • D2 (ε • k) (ε • k) - (1 / 6 : ℝ) • D3 (ε • k) (ε • k) (ε • k) -
        D2 (ε • k) (ε ^ 2 • k₂) := by
    rw [hlin, hquad, hcub, hmix, hkd, hk₂, smK_point, hF0, smN, smH2, smH3, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [smul_add, smul_smul]
    module
  rw [e]
  exact ht

/-- The variational matrix along the second-order orbit is
`A + ε A₁ + ε² A₂ + ε³ B₃ + O(ε⁴)` for a `C⁵` field: the remainder is the split Taylor remainder
of `∂ₓF` at `q₀` for `h₁ = ε k`, `h₂ = ε² (y₂, 0)`. -/
@[tmio T, powerlib_foundation] theorem smooth_B3_bound {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 5 F q0) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ : ℝ → X → ℝ) :
    ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ ε t,
      ‖ε • smK z Vh ω t‖ + ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ r →
      ‖smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - matX F q0 -
          ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
          ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) - ε ^ 3 • smB3 F q0 Vh ω z y₂ t‖ ≤
        L * (‖ε • smK z Vh ω t‖ ^ 4 + ‖ε • smK z Vh ω t‖ ^ 2 *
          ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ +
          ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ^ 2) := by
  have hJ4 : ContDiffAt ℝ 4 (jacX F) q0 :=
    (hF.fderiv_right (m := 4) (by norm_num)).clm_comp contDiffAt_const
  obtain ⟨r, L, hr, hL, hsplit⟩ := exists_split_ball hJ4
  refine ⟨r, L, hr, hL, fun ε t hk => ?_⟩
  have ht := hsplit _ _ hk
  set k := smK z Vh ω t with hkd
  set k₂ : (X → ℝ) × ℝ := (y₂ t, 0) with hk₂
  set D1 := fderiv ℝ (jacX F) q0 with hD1
  set D2 := fderiv ℝ (fderiv ℝ (jacX F)) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 with hD3
  have hlin : D1 (ε • k + ε ^ 2 • k₂) = ε • D1 ((harm z ω t, (0 : ℝ))) +
      (ε * (Vh * Real.cos (ω * t))) • D1 (((0 : X → ℝ), (1 : ℝ))) +
      ε ^ 2 • D1 ((y₂ t, (0 : ℝ))) := by
    rw [map_add, hkd, smK_smul, map_add, map_smul, map_smul, hk₂]
    congr 2
    rw [show ((ε • harm z ω t, (0 : ℝ)) : (X → ℝ) × ℝ) =
      ε • ((harm z ω t, (0 : ℝ)) : (X → ℝ) × ℝ) by simp, map_smul]
  have hquad : D2 (ε • k) (ε • k) = ε ^ 2 • D2 k k := by
    simp only [map_smul, _root_.smul_apply, smul_smul, sq]
  have hcub : D3 (ε • k) (ε • k) (ε • k) = ε ^ 3 • D3 k k k := by
    simp only [map_smul, _root_.smul_apply, smul_smul]
    ring_nf
  have hmix : D2 (ε • k) (ε ^ 2 • k₂) = ε ^ 3 • D2 k k₂ := by
    simp only [map_smul, _root_.smul_apply, smul_smul]
    ring_nf
  have e : smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - matX F q0 -
        ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
        ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) - ε ^ 3 • smB3 F q0 Vh ω z y₂ t =
      LinearMap.toMatrix' ((jacX F (q0 + ε • k + ε ^ 2 • k₂) - jacX F q0 -
        D1 (ε • k + ε ^ 2 • k₂) - (1 / 2 : ℝ) • D2 (ε • k) (ε • k) -
        (1 / 6 : ℝ) • D3 (ε • k) (ε • k) (ε • k) - D2 (ε • k) (ε ^ 2 • k₂) :
          (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
    rw [hlin, hquad, hcub, hmix, smK_point]
    simp only [smJ, smJV, smul_eq_mul, smDu, smDx, smM1, smMwV, smB2, smB3, matX, LinearMap.coe_mk,
        AddHom.coe_mk, hD1, hD2,
      hD3, hkd, hk₂, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_add, smul_smul]
    module
  rw [e, Matrix.linfty_opNorm_toMatrix]
  exact ht

end Smooth

/-! ## The forced orbit of a smooth field on `Δ = 0` -/

section Boundary

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem exists_bound_smK' (z : X → ℂ) (Vh : ℝ) {ω : ℝ}
    (hω : 0 < ω) : ∃ B, 0 ≤ B ∧ ∀ t, ‖smK z Vh ω t‖ ≤ B := by
  obtain ⟨Bh, hBh⟩ := Periodic.exists_bound_of_periodic (ForcedOrbit.continuous_harm z ω)
    (ForcedOrbit.harm_periodic z hω.ne') (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
  refine ⟨max (max Bh |Vh|) 0, le_max_right _ _, fun t => ?_⟩
  rw [smK, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ((hBh t).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    ((le_max_right _ _).trans (le_max_left _ _))

set_option maxHeartbeats 8000000 in
/-- **The forced orbit of a `C⁵` field on `Δ = 0`, level L1.** `F(x₀, w₀) = 0`, drive
`w₀ + ε V̂ cos ωt`, state perturbation `ε A₀'`; real modal coordinates of `∂ₓF(q₀)` with the pair
`±jω/2` and `ρ(e^{TA_s}) < 1` (`T = 2π/ω`); `z` the first-order forced response, `y₂`, `y₃`
`T`-periodic second- and third-order forced responses (`ẏ₂ = ∂ₓF(q₀) y₂ + h₂`,
`ẏ₃ = ∂ₓF(q₀) y₃ + h₃`, `h₂ = ForcedOrbitSecond.smH2`, `h₃ = smH3`); the first-order boundary
`|λ₁| = |g/2|`, `Re λ₁ < 0` with `Δ = orbitMixed P Q A_s ω A₀' A₁ A₂ = 0`
(`A₂ = D_x(∂ₓF)(q₀)[y₂] + ½ D²(∂ₓF)(q₀)[k, k]`). With `A₃ = D_x(∂ₓF)(q₀)[y₃] + B₃`
(`B₃ = smB3`) and `Δ₃ = physThird P Q A_s ω A₀' A₁ A₂ A₃`: for all small `ε > 0` the forced orbit
exists (unique in the ball of radius `cε`); `Δ₃ > 0` puts every Floquet multiplier of its
variational equation inside the unit circle and `Δ₃ < 0` makes it Floquet unstable. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_boundary_third_floquet {Y : Type*} [Fintype Y]
    [DecidableEq Y] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 5 F q0)
    (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (matX F q0 *ᵥ y₃ t + smH3 F q0 Vh ω A0' z y₂ t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
      (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) = 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (F (q0.1 + y t,
          q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      (0 < physThird P Q As ω A0' (smA1 F q0 Vh z)
          (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t)
          (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (F (q0.1 + y t,
            q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) →
          ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
            (Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω) 0).map
              (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (physThird P Q As ω A0' (smA1 F q0 Vh z)
          (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t)
          (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (F (q0.1 + y t,
            q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) →
          Periodic.FloquetUnstable (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω)) := by
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.of_le (by norm_num)
  have hF4 : ContDiffAt ℝ 4 F q0 := hF.of_le (by norm_num)
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  obtain ⟨K, ρ, ε0, -, KD, hK, hρ, hε0, -, hKD, hNc, hN0, hNL, hDx, hJc, -⟩ :=
    smooth_estimates hF3 hF0 Vh ω A0'
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨r1, L1, hr1, hL1, hN2b⟩ := smooth_h2_bound hF3 hF0 Vh ω A0' z
  obtain ⟨r3, L3, hr3, hL3, hJLb⟩ := smooth_jac_lip hF3 Vh ω A0'
  obtain ⟨r4, L4, hr4, hL4, hN3b⟩ := smooth_h3_bound hF4 hF0 Vh ω A0' z y₂
  obtain ⟨r5, L5, hr5, hL5, hJ3b⟩ := smooth_B3_bound hF Vh ω A0' z y₂
  obtain ⟨Bk, hBk0, hBk⟩ := exists_bound_smK' z Vh hω
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  obtain ⟨E0, hE0⟩ := Periodic.exists_bound_of_periodic hy₂c h₂yp hT
  set B2 := max E0 0 with hB2
  have hB2b : ∀ t, ‖y₂ t‖ ≤ B2 := fun t => (hE0 t).trans (le_max_left _ _)
  have hB20 : 0 ≤ B2 := le_max_right _ _
  set a := |Vh| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set ρ' := min ρ (r3 / 3) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by positivity)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'3 : ρ' ≤ r3 / 3 := min_le_right _ _
  set ε0' := min (min ε0 1) (min (r1 / (Bk + 1)) (min (r3 / (3 * (a + 1)))
    (min (r4 / (Bk + B2 + 1)) (r5 / (Bk + B2 + 1))))) with hε0'
  have hε0'p : 0 < ε0' := lt_min (lt_min hε0 one_pos)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε0'a : ε0' ≤ ε0 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0'b : ε0' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε0'1 : ε0' ≤ r1 / (Bk + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε0'3 : ε0' ≤ r3 / (3 * (a + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε0'4 : ε0' ≤ r4 / (Bk + B2 + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε0'5 : ε0' ≤ r5 / (Bk + B2 + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hkn : ∀ ε t, 0 ≤ ε → ‖ε • smK z Vh ω t‖ ≤ ε * Bk := fun ε t hε => by
    rw [norm_smul, Real.norm_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hBk t) hε
  have hk2n : ∀ ε t, 0 ≤ ε → ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ ε ^ 2 * B2 :=
    fun ε t hε => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_prod_zero]
      exact mul_le_mul_of_nonneg_left (hB2b t) (by positivity)
  have hεBk : ∀ ε r, 0 ≤ ε → 0 < r → ε ≤ r / (Bk + 1) → ε * Bk ≤ r := fun ε r hε hr h => by
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hsum : ∀ ε t r, 0 ≤ ε → ε ≤ 1 → 0 < r → ε ≤ r / (Bk + B2 + 1) →
      ‖ε • smK z Vh ω t‖ + ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ r := by
    intro ε t r hε hε1 hr h
    rw [le_div_iff₀ (by positivity)] at h
    have h1 := hkn ε t hε
    have h2 := hk2n ε t hε
    have : ε ^ 2 * B2 ≤ ε * B2 := mul_le_mul_of_nonneg_right (by nlinarith) hB20
    nlinarith
  have hcube : ∀ ε t (L : ℝ), 0 ≤ ε → 0 ≤ L → L * ‖ε • smK z Vh ω t‖ ^ 3 ≤ L * Bk ^ 3 * ε ^ 3 :=
    fun ε t L hε hL0 => by
      have h1 := hkn ε t hε
      have h2 : ‖ε • smK z Vh ω t‖ ^ 3 ≤ (ε * Bk) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 3
      calc L * ‖ε • smK z Vh ω t‖ ^ 3 ≤ L * (ε * Bk) ^ 3 := mul_le_mul_of_nonneg_left h2 hL0
        _ = L * Bk ^ 3 * ε ^ 3 := by ring
  set Q4 := Bk ^ 4 + Bk ^ 2 * B2 + B2 ^ 2 with hQ4
  have hquart : ∀ ε t (L : ℝ), 0 ≤ ε → 0 ≤ L →
      L * (‖ε • smK z Vh ω t‖ ^ 4 + ‖ε • smK z Vh ω t‖ ^ 2 *
        ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ +
        ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ^ 2) ≤ L * Q4 * ε ^ 4 := by
    intro ε t L hε hL0
    have h1 := hkn ε t hε
    have h2 := hk2n ε t hε
    have n1 := norm_nonneg (ε • smK z Vh ω t)
    have n2 := norm_nonneg (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ))
    have a1 : ‖ε • smK z Vh ω t‖ ^ 4 ≤ (ε * Bk) ^ 4 := pow_le_pow_left₀ n1 h1 4
    have a2 : ‖ε • smK z Vh ω t‖ ^ 2 ≤ (ε * Bk) ^ 2 := pow_le_pow_left₀ n1 h1 2
    have a3 : ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ^ 2 ≤ (ε ^ 2 * B2) ^ 2 :=
      pow_le_pow_left₀ n2 h2 2
    have a4 : ‖ε • smK z Vh ω t‖ ^ 2 * ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤
        (ε * Bk) ^ 2 * (ε ^ 2 * B2) := mul_le_mul a2 h2 n2 (by positivity)
    calc _ ≤ L * ((ε * Bk) ^ 4 + (ε * Bk) ^ 2 * (ε ^ 2 * B2) + (ε ^ 2 * B2) ^ 2) := by
          gcongr
      _ = L * Q4 * ε ^ 4 := by rw [hQ4]; ring
  -- the restricted hypotheses
  have hNc' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ContinuousOn
      (fun p : ℝ × (X → ℝ) => smN F q0 Vh ω A0' ε p.1 p.2) (Set.univ ×ˢ closedBall 0 ρ') :=
    fun ε h0 h1 => (hNc ε h0 (h1.trans hε0'a)).mono
      (Set.prod_mono le_rfl (closedBall_subset_closedBall hρ'ρ))
  have hN0' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t, ‖smN F q0 Vh ω A0' ε t 0‖ ≤ K * ε ^ 2 :=
    fun ε h0 h1 => hN0 ε h0 (h1.trans hε0'a)
  have hNL' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t y1 y2, ‖y1‖ ≤ ρ' → ‖y2‖ ≤ ρ' →
      ‖smN F q0 Vh ω A0' ε t y1 - smN F q0 Vh ω A0' ε t y2‖ ≤
        K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖ := fun ε h0 h1 t y1 y2 hy1 hy2 =>
    hNL ε h0 (h1.trans hε0'a) t y1 y2 (hy1.trans hρ'ρ) (hy2.trans hρ'ρ)
  have hJc' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ContinuousOn
      (fun p : ℝ × (X → ℝ) => smJ F q0 Vh ω A0' ε p.1 p.2) (Set.univ ×ˢ closedBall 0 ρ') :=
    fun ε h0 h1 => (hJc ε h0 (h1.trans hε0'a)).mono
      (Set.prod_mono le_rfl (closedBall_subset_closedBall hρ'ρ))
  have hN₂ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t, ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t) -
      ε ^ 2 • smH2 F q0 Vh ω A0' z t‖ ≤ (L1 * Bk ^ 3) * ε ^ 3 := fun ε h0 h1 t =>
    (hN2b ε t ((hkn ε t h0.le).trans (hεBk ε r1 h0.le hr1 (h1.trans hε0'1)))).trans
      (hcube ε t L1 h0.le hL1)
  have hN₃ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t,
      ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - ε ^ 2 • smH2 F q0 Vh ω A0' z t -
        ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t‖ ≤ (L4 * Q4) * ε ^ 4 := fun ε h0 h1 t =>
    (hN3b ε t (hsum ε t r4 h0.le (h1.trans hε0'b) hr4 (h1.trans hε0'4))).trans
      (hquart ε t L4 h0.le hL4)
  set KJ := L3 * (1 + a) + L5 * Q4 with hKJ
  have hQ40 : 0 ≤ Q4 := by positivity
  have hKJ0 : 0 ≤ KJ := by positivity
  have hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t,
      ‖smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - matX F q0 -
        ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
        ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) - ε ^ 3 • smB3 F q0 Vh ω z y₂ t‖ ≤
        KJ * ε ^ 4 := fun ε h0 h1 t => by
    refine (hJ3b ε t (hsum ε t r5 h0.le (h1.trans hε0'b) hr5 (h1.trans hε0'5))).trans
      ((hquart ε t L5 h0.le hL5).trans ?_)
    have : L5 * Q4 ≤ KJ := by rw [hKJ]; nlinarith [mul_nonneg hL3 (by linarith : (0:ℝ) ≤ 1 + a)]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t (y y' : X → ℝ), ‖y‖ ≤ ρ' → ‖y'‖ ≤ ρ' →
      ‖smJ F q0 Vh ω A0' ε t y - smJ F q0 Vh ω A0' ε t y' - smDx F q0 (y - y')‖ ≤
        KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖ := fun ε h0 h1 t y y' hy hy' => by
    have hεa : ε * a ≤ r3 / 3 := by
      have h := h1.trans hε0'3
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hm : ‖y‖ + ‖y'‖ + ε * a ≤ r3 := by linarith
    refine (hJLb ε t y y' h0 hm).trans ?_
    have hd0 := norm_nonneg (y - y')
    have hk : L3 * (‖y‖ + ‖y'‖ + ε * a) ≤ KJ * (‖y‖ + ‖y'‖ + ε) := by
      have hy0 := norm_nonneg y
      have hy'0 := norm_nonneg y'
      have h2 : L3 * (‖y‖ + ‖y'‖ + ε * a) ≤ L3 * (1 + a) * (‖y‖ + ‖y'‖ + ε) := by
        nlinarith [mul_nonneg hL3 ha0, mul_nonneg (mul_nonneg hL3 ha0) (add_nonneg hy0 hy'0)]
      have h3 : L3 * (1 + a) * (‖y‖ + ‖y'‖ + ε) ≤ KJ * (‖y‖ + ‖y'‖ + ε) :=
        mul_le_mul_of_nonneg_right (by rw [hKJ]; nlinarith [mul_nonneg hL5 hQ40]) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hk hd0
  have hA₁ : Continuous (fun t => smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) :=
    ((LinearMap.continuous_of_finiteDimensional (smDx F q0)).comp
      (ForcedOrbit.continuous_harm z ω)).add hDu
  have hA₂ : Continuous (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) :=
    ((LinearMap.continuous_of_finiteDimensional (smDx F q0)).comp hy₂c).add
      (continuous_smB2 F q0 Vh ω z)
  have h := orbit_boundary_third hT hL hR hb hbp hK hρ'0 hε0'p hNc' hNp hN0' hNL' hpp hpd
    (continuous_smH2 F q0 Vh ω A0' z) (smH2_periodic F q0 Vh hω.ne' A0' z) hN₂ h₂yp h₂d
    (continuous_smH3 F q0 Vh ω A0' z hy₂c) (smH3_periodic F q0 Vh hω.ne' A0' z h₂yp) hN₃ h₃yp h₃d
    hKJ0 hKD hDx hJc' hJL hA₁ hA₂ (continuous_smB3 F q0 Vh ω z hy₂c) hJ₃ hω rfl hPQ hQP As hA0 A0'
    (smA1 F q0 Vh z) hlink hsr hs hbd hΔ
  simp only [smN_rhs] at h
  exact h

/-- **The nonlinear forced orbit of a `C⁵` field on `Δ = 0`, level L0.** Under the hypotheses of
`smooth_orbit_boundary_third_floquet` (on the boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`, with
`Δ = 0` and `Δ₃ = physThird P Q A_s ω A₀' A₁ A₂ A₃`): if `Δ₃ > 0`, for all small `ε > 0` the forced
periodic orbit `y` exists and is locally exponentially stable for the nonlinear driven system; if
`Δ₃ < 0`, it exists and is unstable from every initial time
(`ForcedOrbitSecond.smooth_orbit_L0`). -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_boundary_third {Y : Type*} [Fintype Y]
    [DecidableEq Y] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 5 F q0)
    (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (matX F q0 *ᵥ y₃ t + smH3 F q0 Vh ω A0' z y₂ t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
      (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) = 0) :
    ∃ c, 0 ≤ c ∧
      (0 < physThird P Q As ω A0' (smA1 F q0 Vh z)
          (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t)
          (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (F (q0.1 + y t,
            q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
          ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ),
            IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) +
              ε • (A0' *ᵥ v)) (Ici s) →
            ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
              ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
      (physThird P Q As ω A0' (smA1 F q0 Vh z)
          (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t)
          (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (F (q0.1 + y t,
            q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
          ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X → ℝ) (t : ℝ), s ≤ t ∧
            IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) +
              ε • (A0' *ᵥ v)) (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨c, hc, hex, hst, hun⟩ := smooth_orbit_boundary_third_floquet hF hF0 hω hPQ hQP As hA0
    hsr hz A0' h₂yp h₂d h₃yp h₃d hs hbd hΔ
  have hL0 := smooth_orbit_L0 (hF.of_le (by norm_num)) hF0 Vh hω A0' c
  refine ⟨c, hc, fun hK3 => ?_, fun hK3 => ?_⟩
  · filter_upwards [hex, hst hK3, hL0] with ε hεex hεst hεL0
    obtain ⟨y, hper, hbd', hode⟩ := hεex
    exact ⟨y, hper, hbd', hode, (hεL0 y hper hbd' hode).1 (hεst y hper hbd' hode)⟩
  · filter_upwards [hex, hun hK3, hL0] with ε hεex hεun hεL0
    obtain ⟨y, hper, hbd', hode⟩ := hεex
    exact ⟨y, hper, hbd', hode, (hεL0 y hper hbd' hode).2 (hεun y hper hbd' hode)⟩

end Boundary

end powerlib.ParametricResonance.ForcedOrbitThird
