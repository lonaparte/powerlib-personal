import theorem.ParametricResonance.SmoothForcedOrbitFourth
import theorem.ParametricResonance.JacobianCoeffApprox

/-! # The fourth-order expansion of a smooth forced orbit and the third variational coefficient

`ForcedOrbitThird.smooth_h3_bound` and `ForcedOrbitThird.smooth_B3_bound` expand the forced orbit
of a smooth field `F(x, w)` (equilibrium `F(x₀, w₀) = 0`, drive `w₀ + εV̂ cos ωt`, state
perturbation `εA₀'`) and its variational matrix to order `ε³`, and
`SmoothAllOrders.jacobian_coeff_low` identifies with them the first two coefficients `R₀ = A₂`,
`R₁ = A₃` of the variational series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)`. This file
goes one order further, with the fourth-order data `ForcedOrbitFourth.smH4`,
`ForcedOrbitFourth.smB4`:
* the split Taylor bound `ForcedOrbit.exists_split_ball` at the orders `m = 2`, `N = 4`
  (`h = h₁ + h₂`, remainder `O(‖h₂‖³ + ‖h₁‖‖h₂‖² + ‖h₁‖³‖h₂‖ + ‖h₁‖⁵)` for a `C⁵` map) along
  `h₁ = εk`, `h₂ = ε²k₂ + ε³k₃ + ε⁴k₄`;
* `smooth_h4_bound`: for a `C⁵` field and bounded responses `y₂`, `y₃`, `y₄`, the nonlinearity
  along `εy₁ + ε²y₂ + ε³y₃ + ε⁴y₄` is `ε²h₂ + ε³h₃ + ε⁴h₄ + O(ε⁵)`;
* `smooth_B4_bound`: for a `C⁶` field, the variational matrix along it is
  `A + εA₁ + ε²A₂ + ε³A₃ + ε⁴A₄ + O(ε⁵)`, `A₄ = D_x(∂ₓF)(q₀) y₄ + B₄`;
* `jacobian_coeff_four`: for an analytic field with periodic responses `y₂`, `y₃`, `y₄`, the
  first three coefficients of the variational series are `R₀ = A₂`, `R₁ = A₃`, `R₂ = A₄`
  (`JacobianApprox.jacobian_coeff_approx` at `m = 2`).

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`), `C⁵`/`C⁶` at `q₀` for the bounds (constants
  existential, `0 ≤ ε ≤ ε₀`), analytic at `q₀` with the hypotheses of
  `SmoothAllOrders.jacobian_coeff_low` for `jacobian_coeff_four`.
* `R₃` and higher are not identified here (they need the fifth-order data).
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/SmoothForcedOrbitFourth.lean` (the
expansion to order `ε⁴` with the data `smH4`, `smB4`) and of
`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThree.lean` (the hypothesis `R 2 = A₄` of
`Loaded.kappa3_harmonic`, discharged with `jacobian_coeff_four`);
`ForcedOrbit.exists_split_ball`, `ForcedOrbit.smooth_estimates`, `ForcedOrbit.smooth_link`,
`JacobianApprox.jacobian_coeff_approx`; Taylor's theorem with the mean value remainder
(Dieudonné, *Foundations of Modern Analysis*, (8.14)); regular perturbation of periodic
solutions (Hale, *Ordinary Differential Equations*, Ch. IV).

Results.
* `smooth_h4_bound` — the residual of the fourth-order truncation of the forced orbit is
  `O(ε⁵)`.
* `smooth_B4_bound` — the Jacobian along it is `A + εA₁ + … + ε⁴A₄ + O(ε⁵)`.
* `jacobian_coeff_four` — `R₀ = A₂`, `R₁ = A₃`, `R₂ = A₄ = D_x(∂ₓF)(q₀) y₄ + B₄`.

Corrections.
None: an extension (the next order of `ForcedOrbitThird.smooth_h3_bound`,
`ForcedOrbitThird.smooth_B3_bound`, `SmoothAllOrders.jacobian_coeff_low`).

Family and connection conclusions.
None: static evidence on analytic periodically forced ODEs (forced orbit and variational
matrix); no family membership is stated.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitFourth

set_option maxSynthPendingDepth 3

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open ForcedOrbit (jacX matX matX_mulVec smDx smM1 smMwV smB smN smJ smJV smDu smA1 harm
  smooth_estimates smooth_link smN_rhs norm_prod_zero exists_split_ball)
open ForcedOrbitSecond (smK smH2 smB2 smK_smul continuous_smB2 continuous_smH2 smH2_periodic)
open ForcedOrbitThird (smH3 smB3 continuous_smH3 smH3_periodic continuous_smB3)
open BlockAveraging (expS physJ)

/-! ## Fourth-order Taylor bounds -/

section Taylor

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The fourth-order Taylor bound along `q₀ + εk + ε²k₂ + ε³k₃ + ε⁴k₄` for a `C⁵` map, uniformly
for `‖k‖, ‖kᵢ‖ ≤ B`: the remainder after the terms of order `ε⁴` is `O(ε⁵)`
(`ForcedOrbit.exists_split_ball` at the orders `m = 2`, `N = 4` for `h₁ = εk`,
`h₂ = ε²k₂ + ε³k₃ + ε⁴k₄`, and the terms of order `ε⁵` and higher of the split polynomial). -/
@[tmio T, powerlib_foundation] private theorem exists_eps_four {G : P → V} {q0 : P}
    (hG : ContDiffAt ℝ 5 G q0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε₀ K, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ k k₂ k₃ k₄ : P, ‖k‖ ≤ B → ‖k₂‖ ≤ B →
      ‖k₃‖ ≤ B → ‖k₄‖ ≤ B →
      ‖G (q0 + ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄)) - G q0 -
          fderiv ℝ G q0 (ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄)) -
          ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 k k) -
          ε ^ 3 • ((1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 k k k +
            fderiv ℝ (fderiv ℝ G) q0 k k₂) -
          ε ^ 4 • ((1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 k k k k +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 k k k₂ +
            fderiv ℝ (fderiv ℝ G) q0 k k₃ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 k₂ k₂)‖ ≤
        K * ε ^ 5 := by
  obtain ⟨r, L, hr, hL, hsplit'⟩ := exists_split_ball (m := 2) (N := 4) (by norm_num) hG
  have hsplit : ∀ h₁ h₂ : P, ‖h₁‖ + ‖h₂‖ ≤ r →
      ‖G (q0 + h₁ + h₂) - G q0 - fderiv ℝ G q0 (h₁ + h₂) -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₁ h₁ -
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₁ -
          (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 h₁ h₁ h₁ h₁ -
          fderiv ℝ (fderiv ℝ G) q0 h₁ h₂ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 h₁ h₁ h₂ -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h₂ h₂‖ ≤
        L * (‖h₂‖ ^ 3 + ‖h₁‖ * ‖h₂‖ ^ 2 + ‖h₁‖ ^ 3 * ‖h₂‖ + ‖h₁‖ ^ 5) := fun h₁ h₂ hh => by
    convert hsplit' h₁ h₂ hh using 2
    · simp [Finset.sum_range_succ, iteratedFDeriv_succ_apply_right, Fin.init,
        Nat.factorial]
      abel
    · simp [Finset.sum_range_succ]
      ring
  set D2 := fderiv ℝ (fderiv ℝ G) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q0 with hD3
  set D4 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) q0 with hD4
  set Kw := ‖D2‖ * B * B + (1 / 2) * (‖D3‖ * B * B * (2 * B)) + (1 / 2) * (‖D2‖ * B * (2 * B)) +
    (1 / 2) * (‖D2‖ * (2 * B) * B) + (1 / 2) * (‖D2‖ * (2 * B) * (2 * B)) with hKw
  refine ⟨min 1 (r / (4 * B + 1)),
    L * (27 * B ^ 3 + 9 * B ^ 3 + 3 * B ^ 4 + B ^ 5) + Kw, lt_min one_pos (by positivity),
    fun ε h0 h1 k k₂ k₃ k₄ hk hk₂ hk₃ hk₄ => ?_⟩
  have hε1 : ε ≤ 1 := h1.trans (min_le_left _ _)
  have hεr : ε * (4 * B + 1) ≤ r := by
    have h := h1.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at h
  set w := k₃ + ε • k₄ with hw
  have hwb : ‖w‖ ≤ 2 * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    have := mul_le_mul hε1 hk₄ (norm_nonneg _) zero_le_one
    linarith
  -- the norms of `h₁ = εk`, `h₂ = ε²k₂ + ε³k₃ + ε⁴k₄`
  have ha : ‖ε • k‖ ≤ ε * B := by
    rw [norm_smul, Real.norm_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hk h0
  have e2 : ε ^ 2 ≤ ε := pow_le_of_le_one h0 hε1 two_ne_zero
  have hb : ‖ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄‖ ≤ 3 * B * ε ^ 2 := by
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have e3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε1 (by norm_num)
    have e4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hk₂ (by positivity : (0 : ℝ) ≤ ε ^ 2)
    have := mul_le_mul e3 hk₃ (norm_nonneg _) (by positivity)
    have := mul_le_mul e4 hk₄ (norm_nonneg _) (by positivity)
    linarith
  have hab : ‖ε • k‖ + ‖ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄‖ ≤ r := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 3 * B)
    linarith
  have hs := hsplit _ _ hab
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ ε * B → b ≤ 3 * B * ε ^ 2 →
      L * (b ^ 3 + a * b ^ 2 + a ^ 3 * b + a ^ 5) ≤
        L * (27 * B ^ 3 + 9 * B ^ 3 + 3 * B ^ 4 + B ^ 5) * ε ^ 5 := by
    intro a b a0 b0 ha hb
    have p1 : b ^ 3 ≤ 27 * B ^ 3 * ε ^ 5 := by
      calc b ^ 3 ≤ (3 * B * ε ^ 2) ^ 3 := pow_le_pow_left₀ b0 hb 3
        _ = 27 * B ^ 3 * ε ^ 5 * ε := by ring
        _ ≤ 27 * B ^ 3 * ε ^ 5 := mul_le_of_le_one_right (by positivity) hε1
    have p2 : a * b ^ 2 ≤ 9 * B ^ 3 * ε ^ 5 := by
      calc a * b ^ 2 ≤ (ε * B) * (3 * B * ε ^ 2) ^ 2 :=
            mul_le_mul ha (pow_le_pow_left₀ b0 hb 2) (by positivity) (by positivity)
        _ = 9 * B ^ 3 * ε ^ 5 := by ring
    have p3 : a ^ 3 * b ≤ 3 * B ^ 4 * ε ^ 5 := by
      calc a ^ 3 * b ≤ (ε * B) ^ 3 * (3 * B * ε ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ a0 ha 3) hb b0 (by positivity)
        _ = 3 * B ^ 4 * ε ^ 5 := by ring
    have p4 : a ^ 5 ≤ B ^ 5 * ε ^ 5 := by
      calc a ^ 5 ≤ (ε * B) ^ 5 := pow_le_pow_left₀ a0 ha 5
        _ = B ^ 5 * ε ^ 5 := by ring
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add p1 p2) p3) p4) hL
    linarith
  have hpoly := key _ _ (norm_nonneg _) (norm_nonneg _) ha hb
  -- the terms of order `ε⁵` and higher of the split polynomial
  set W := D2 k k₄ + (1 / 2 : ℝ) • D3 k k w + (1 / 2 : ℝ) • D2 k₂ w + (1 / 2 : ℝ) • D2 w k₂ +
    (1 / 2 : ℝ) • (ε • D2 w w) with hW
  have hWb : ‖W‖ ≤ Kw := by
    have n2 : ∀ x y : P, ‖D2 x y‖ ≤ ‖D2‖ * ‖x‖ * ‖y‖ := fun x y =>
      ContinuousLinearMap.le_opNorm₂ D2 x y
    have n3 : ∀ x y u : P, ‖D3 x y u‖ ≤ ‖D3‖ * ‖x‖ * ‖y‖ * ‖u‖ := fun x y u =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm₂ D3 x y) (norm_nonneg _))
    have hD20 := norm_nonneg D2
    have hD30 := norm_nonneg D3
    have t1 : ‖D2 k k₄‖ ≤ ‖D2‖ * B * B := (n2 _ _).trans (by gcongr)
    have t2 : ‖(1 / 2 : ℝ) • D3 k k w‖ ≤ (1 / 2) * (‖D3‖ * B * B * (2 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; gcongr; exact (n3 _ _ _).trans (by gcongr)
    have t3 : ‖(1 / 2 : ℝ) • D2 k₂ w‖ ≤ (1 / 2) * (‖D2‖ * B * (2 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; gcongr; exact (n2 _ _).trans (by gcongr)
    have t4 : ‖(1 / 2 : ℝ) • D2 w k₂‖ ≤ (1 / 2) * (‖D2‖ * (2 * B) * B) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; gcongr; exact (n2 _ _).trans (by gcongr)
    have t5 : ‖(1 / 2 : ℝ) • (ε • D2 w w)‖ ≤ (1 / 2) * (‖D2‖ * (2 * B) * (2 * B)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ε * ‖D2 w w‖ ≤ 1 * ‖D2 w w‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
        _ ≤ ‖D2‖ * (2 * B) * (2 * B) := by rw [one_mul]; exact (n2 _ _).trans (by gcongr)
    calc ‖W‖ ≤ ‖D2 k k₄‖ + ‖(1 / 2 : ℝ) • D3 k k w‖ + ‖(1 / 2 : ℝ) • D2 k₂ w‖ +
          ‖(1 / 2 : ℝ) • D2 w k₂‖ + ‖(1 / 2 : ℝ) • (ε • D2 w w)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add₃_le
      _ ≤ Kw := by rw [hKw]; gcongr
  set Gv := G (q0 + ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄)) with hGv
  set lin := fderiv ℝ G q0 (ε • k + (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄)) with hlin
  have e : Gv - G q0 - lin - ε ^ 2 • ((1 / 2 : ℝ) • D2 k k) -
        ε ^ 3 • ((1 / 6 : ℝ) • D3 k k k + D2 k k₂) -
        ε ^ 4 • ((1 / 24 : ℝ) • D4 k k k k + (1 / 2 : ℝ) • D3 k k k₂ + D2 k k₃ +
          (1 / 2 : ℝ) • D2 k₂ k₂) =
      (Gv - G q0 - lin - (1 / 2 : ℝ) • D2 (ε • k) (ε • k) -
        (1 / 6 : ℝ) • D3 (ε • k) (ε • k) (ε • k) -
        (1 / 24 : ℝ) • D4 (ε • k) (ε • k) (ε • k) (ε • k) -
        D2 (ε • k) (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄) -
        (1 / 2 : ℝ) • D3 (ε • k) (ε • k) (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄) -
        (1 / 2 : ℝ) • D2 (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄)
          (ε ^ 2 • k₂ + ε ^ 3 • k₃ + ε ^ 4 • k₄)) + ε ^ 5 • W := by
    simp only [hW, hw, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_add,
      smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left hWb (by positivity : (0 : ℝ) ≤ ε ^ 5)
  linarith

end Taylor

/-! ## The fourth-order expansion of the forced orbit and of its Jacobian -/

section Smooth

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem smK_point4 (q0 : (X → ℝ) × ℝ) (z : X → ℂ)
    (Vh ω ε t : ℝ) (y₂ y₃ y₄ : X → ℝ) :
    q0 + ε • smK z Vh ω t + (ε ^ 2 • ((y₂, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄, (0 : ℝ)) : (X → ℝ) × ℝ)) =
      ((q0.1 + (ε • harm z ω t + ε ^ 2 • y₂ + ε ^ 3 • y₃ + ε ^ 4 • y₄),
        q0.2 + ε * (Vh * Real.cos (ω * t))) : (X → ℝ) × ℝ) := by
  ext <;> simp [smK, add_assoc]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem smK_lin4 (z : X → ℂ) (Vh ω ε t : ℝ)
    (y₂ y₃ y₄ : X → ℝ) :
    ε • smK z Vh ω t + (ε ^ 2 • ((y₂, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄, (0 : ℝ)) : (X → ℝ) × ℝ)) =
      ((ε • harm z ω t + ε ^ 2 • y₂ + ε ^ 3 • y₃ + ε ^ 4 • y₄, (0 : ℝ)) : (X → ℝ) × ℝ) +
        (ε * (Vh * Real.cos (ω * t))) • (((0 : X → ℝ), (1 : ℝ)) : (X → ℝ) × ℝ) := by
  ext <;> simp [smK, add_assoc]

/-- **The nonlinearity along the third-order orbit is `ε²h₂ + ε³h₃ + ε⁴h₄ + O(ε⁵)`.** For a `C⁵`
field with `F(q₀) = 0` and responses `y₂`, `y₃`, `y₄` bounded by `B` (with the first-order
displacement `k = smK z V̂ ω t`):
`‖N_ε(t, εy₁ + ε²y₂ + ε³y₃ + ε⁴y₄) − ε²h₂ − ε³h₃ − ε⁴h₄‖ ≤ K ε⁵` for `0 ≤ ε ≤ ε₀` (the split
fourth-order Taylor bound `ForcedOrbit.exists_split_ball` of `F` at `q₀` for `h₁ = εk`,
`h₂ = ε²k₂ + ε³k₃ + ε⁴k₄`; the fourth-order version of `ForcedOrbitThird.smooth_h3_bound`). -/
@[tmio T, powerlib_foundation] theorem smooth_h4_bound {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 5 F q0) (hF0 : F q0 = 0) (Vh ω : ℝ)
    (A0' : Matrix X X ℝ) (z : X → ℂ) (y₂ y₃ y₄ : ℝ → X → ℝ) {B : ℝ}
    (hB : ∀ t, ‖smK z Vh ω t‖ ≤ B ∧ ‖y₂ t‖ ≤ B ∧ ‖y₃ t‖ ≤ B ∧ ‖y₄ t‖ ≤ B) :
    ∃ ε₀ K, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ t,
      ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t) -
          ε ^ 2 • smH2 F q0 Vh ω A0' z t - ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t -
          ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t‖ ≤ K * ε ^ 5 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  obtain ⟨ε₀, K, hε₀, hb⟩ := exists_eps_four hF hB0
  refine ⟨min ε₀ 1, K + ‖A0'‖ * B, lt_min hε₀ one_pos, fun ε h0 h1 t => ?_⟩
  obtain ⟨hk, h2, h3, h4⟩ := hB t
  have hk₂ : ‖((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h2
  have hk₃ : ‖((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h3
  have hk₄ : ‖((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h4
  have ht := hb ε h0 (h1.trans (min_le_left _ _)) _ _ _ _ hk hk₂ hk₃ hk₄
  set k := smK z Vh ω t with hkd
  have hlin : fderiv ℝ F q0 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ))) =
      matX F q0 *ᵥ (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t) +
        ε • smB F q0 Vh ω t := by
    rw [hkd, smK_lin4, map_add, map_smul, matX_mulVec, smB, smul_smul]
  have e : smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t) -
        ε ^ 2 • smH2 F q0 Vh ω A0' z t - ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t -
        ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t =
      (F (q0 + ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        F q0 - fderiv ℝ F q0 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 k k) -
        ε ^ 3 • ((1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 k k k +
          fderiv ℝ (fderiv ℝ F) q0 k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) -
        ε ^ 4 • ((1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 k k k k +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 k k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          fderiv ℝ (fderiv ℝ F) q0 k ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
            ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ))) + ε ^ 5 • (A0' *ᵥ y₄ t) := by
    rw [hlin, hkd, smK_point4, hF0, smN, smH2, smH3, smH4]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hA := (Matrix.linfty_opNorm_mulVec A0' (y₄ t)).trans
    (mul_le_mul_of_nonneg_left h4 (norm_nonneg A0'))
  have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ ε ^ 5)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The variational matrix along the third-order orbit is
`A + εA₁ + ε²A₂ + ε³A₃ + ε⁴A₄ + O(ε⁵)`** for a `C⁶` field and responses `y₂`, `y₃`, `y₄` bounded
by `B`, with `A₄ = D_x(∂ₓF)(q₀) y₄ + B₄` (`smB4`): the remainder is the split fourth-order Taylor
remainder of `∂ₓF` at `q₀` for `h₁ = εk`, `h₂ = ε²k₂ + ε³k₃ + ε⁴k₄` (`exists_split_ball`; the
fourth-order version of `ForcedOrbitThird.smooth_B3_bound`). -/
@[tmio T, powerlib_foundation] theorem smooth_B4_bound {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 6 F q0) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ y₃ y₄ : ℝ → X → ℝ) {B : ℝ}
    (hB : ∀ t, ‖smK z Vh ω t‖ ≤ B ∧ ‖y₂ t‖ ≤ B ∧ ‖y₃ t‖ ≤ B ∧ ‖y₄ t‖ ≤ B) :
    ∃ ε₀ K, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ t,
      ‖smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t) -
          matX F q0 - ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
          ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) -
          ε ^ 3 • (smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) -
          ε ^ 4 • (smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t)‖ ≤ K * ε ^ 5 := by
  have hJ5 : ContDiffAt ℝ 5 (jacX F) q0 :=
    (hF.fderiv_right (m := 5) (by norm_num)).clm_comp contDiffAt_const
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  obtain ⟨ε₀, K, hε₀, hb⟩ := exists_eps_four hJ5 hB0
  refine ⟨ε₀, K, hε₀, fun ε h0 h1 t => ?_⟩
  obtain ⟨hk, h2, h3, h4⟩ := hB t
  have hk₂ : ‖((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h2
  have hk₃ : ‖((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h3
  have hk₄ : ‖((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ B := by rw [norm_prod_zero]; exact h4
  have ht := hb ε h0 h1 _ _ _ _ hk hk₂ hk₃ hk₄
  set k := smK z Vh ω t with hkd
  set D1 := fderiv ℝ (jacX F) q0 with hD1
  set D2 := fderiv ℝ (fderiv ℝ (jacX F)) q0 with hD2
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 with hD3
  set D4 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0 with hD4
  have hlin : D1 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
        ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ))) =
      ε • D1 ((harm z ω t, (0 : ℝ))) +
        (ε * (Vh * Real.cos (ω * t))) • D1 (((0 : X → ℝ), (1 : ℝ))) +
        ε ^ 2 • D1 ((y₂ t, (0 : ℝ))) + ε ^ 3 • D1 ((y₃ t, (0 : ℝ))) +
        ε ^ 4 • D1 ((y₄ t, (0 : ℝ))) := by
    rw [hkd, smK_lin4, map_add, map_smul]
    have e : ((ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t, (0 : ℝ)) :
        (X → ℝ) × ℝ) = ε • ((harm z ω t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) := by
      ext <;> simp
    rw [e]
    simp only [map_add, map_smul]
    abel
  have e : smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t) -
        matX F q0 - ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
        ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) -
        ε ^ 3 • (smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) -
        ε ^ 4 • (smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) =
      LinearMap.toMatrix' ((jacX F (q0 + ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        jacX F q0 - D1 (ε • k + (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          ε ^ 3 • ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) + ε ^ 4 • ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ))) -
        ε ^ 2 • ((1 / 2 : ℝ) • D2 k k) -
        ε ^ 3 • ((1 / 6 : ℝ) • D3 k k k + D2 k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) -
        ε ^ 4 • ((1 / 24 : ℝ) • D4 k k k k +
          (1 / 2 : ℝ) • D3 k k ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          D2 k ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
          (1 / 2 : ℝ) • D2 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)) :
          (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
    rw [hlin, smK_point4]
    simp only [smJ, smJV, smul_eq_mul, smDu, smDx, smM1, smMwV, smB2, smB3, smB4, matX,
      LinearMap.coe_mk, AddHom.coe_mk, hD1, hD2, hD3, hD4, hkd,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_add, smul_smul]
    module
  rw [e, Matrix.linfty_opNorm_toMatrix]
  exact ht

end Smooth

/-! ## The third coefficient of the variational series -/

section Coeff

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The third coefficient of the variational series is `A₄`.** Under the hypotheses of
`SmoothAllOrders.jacobian_coeff_low` (an analytic field, `T`-periodic second- and third-order
responses `y₂`, `y₃`, the power series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` of the
variational matrix along the small forced orbits) and a `T`-periodic fourth-order response
`ẏ₄ = A y₄ + h₄` (`smH4`): `R₀ = A₂`, `R₁ = A₃` (as in `SmoothAllOrders.jacobian_coeff_low`)
and `R₂ = A₄ = D_x(∂ₓF)(q₀) y₄ + B₄` (`smB4`). The truncation
`εy₁ + ε²y₂ + ε³y₃ + ε⁴y₄` solves the forced system up to `O(ε⁵)` (`smooth_h4_bound`) and the
variational matrix along it is `A + εA₁ + ε²A₂ + ε³A₃ + ε⁴A₄ + O(ε⁵)` (`smooth_B4_bound`), so
`JacobianApprox.jacobian_coeff_approx` at `m = 2` applies. -/
@[tmio T, powerlib_foundation] theorem jacobian_coeff_four {F : (X → ℝ) × ℝ → X → ℝ}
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
    {R : ℕ → ℝ → Matrix X X ℝ} {C r : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t) :
    R 0 = (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) ∧
      R 1 = (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) ∧
      R 2 = fun t => smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t := by
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.contDiffAt
  have hF5 : ContDiffAt ℝ 5 F q0 := hF.contDiffAt
  have hF6 : ContDiffAt ℝ 6 F q0 := hF.contDiffAt
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  obtain ⟨hb, hbp, hNp, -, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨-, ρb, ε0s, -, -, -, hρb, hε0s, -, -, hNc, -⟩ := smooth_estimates hF3 hF0 Vh ω A0'
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  have hy₄c : Continuous y₄ := continuous_iff_continuousAt.2 fun t => (h₄d t).continuousAt
  obtain ⟨M1, hM1⟩ := Periodic.exists_bound_of_periodic (ForcedOrbitSecond.continuous_smK z Vh ω)
    (ForcedOrbitSecond.smK_periodic z Vh hω.ne') hT
  obtain ⟨M2, hM2⟩ := Periodic.exists_bound_of_periodic hy₂c h₂yp hT
  obtain ⟨M3, hM3⟩ := Periodic.exists_bound_of_periodic hy₃c h₃yp hT
  obtain ⟨M4, hM4⟩ := Periodic.exists_bound_of_periodic hy₄c h₄yp hT
  set B := max (max M1 M2) (max M3 M4) with hBd
  have hB : ∀ t, ‖smK z Vh ω t‖ ≤ B ∧ ‖y₂ t‖ ≤ B ∧ ‖y₃ t‖ ≤ B ∧ ‖y₄ t‖ ≤ B := fun t =>
    ⟨(hM1 t).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hM2 t).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hM3 t).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM4 t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hhB : ∀ t, ‖harm z ω t‖ ≤ B := fun t => (norm_fst_le (smK z Vh ω t)).trans (hB t).1
  obtain ⟨ε₁, K₁, hε₁, hN4⟩ := smooth_h4_bound hF5 hF0 Vh ω A0' z y₂ y₃ y₄ hB
  obtain ⟨ε₂, K₂, hε₂, hJ4⟩ := smooth_B4_bound hF6 Vh ω A0' z y₂ y₃ y₄ hB
  set ε₀ := min (min ε₁ ε₂) (min 1 (min ε0s (ρb / (4 * B + 1)))) with hε₀d
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (lt_min one_pos (lt_min hε0s (by positivity)))
  have hε₀1 : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀2 : ε₀ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀3 : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀4 : ε₀ ≤ ε0s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀5 : ε₀ ≤ ρb / (4 * B + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the approximate orbit `εy₁ + ε²y₂ + ε³y₃ + ε⁴y₄` and its residual
  set ya : ℝ → ℝ → X → ℝ := fun ε t => ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t +
    ε ^ 4 • y₄ t with hyad
  have hyab : ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ t, ‖ya ε t‖ ≤ 4 * B * ε ∧ ‖ya ε t‖ ≤ ρb := by
    intro ε h0 h1 t
    have hε1 : ε ≤ 1 := h1.trans hε₀3
    have e2 : ε ^ 2 ≤ ε := pow_le_of_le_one h0 hε1 two_ne_zero
    have e3 : ε ^ 3 ≤ ε := pow_le_of_le_one h0 hε1 (by norm_num)
    have e4 : ε ^ 4 ≤ ε := pow_le_of_le_one h0 hε1 (by norm_num)
    obtain ⟨-, h2, h3, h4⟩ := hB t
    have hn : ‖ya ε t‖ ≤ 4 * B * ε := by
      refine (norm_add₄_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (hhB t) h0
      have := mul_le_mul e2 h2 (norm_nonneg _) h0
      have := mul_le_mul e3 h3 (norm_nonneg _) h0
      have := mul_le_mul e4 h4 (norm_nonneg _) h0
      linarith
    refine ⟨hn, hn.trans ?_⟩
    have h := h1.trans hε₀5
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set ρ : ℝ → ℝ → X → ℝ := fun ε t => if 0 ≤ ε ∧ ε ≤ ε₀ then
    ε ^ 2 • smH2 F q0 Vh ω A0' z t + ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t +
      ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t - smN F q0 Vh ω A0' ε t (ya ε t) else 0 with hρd
  have hyap : ∀ ε t, ya ε (t + 2 * Real.pi / ω) = ya ε t := fun ε t => by
    simp only [hyad, hpp t, h₂yp t, h₃yp t, h₄yp t]
  have hρc : ∀ ε, Continuous (ρ ε) := by
    intro ε
    by_cases h : 0 ≤ ε ∧ ε ≤ ε₀
    · simp only [hρd, h, and_self, ↓reduceIte]
      have hyac : Continuous (ya ε) := by
        simp only [hyad]
        exact ((((ForcedOrbit.continuous_harm z ω).const_smul ε).add
          (hy₂c.const_smul (ε ^ 2))).add (hy₃c.const_smul (ε ^ 3))).add (hy₄c.const_smul (ε ^ 4))
      have hNy : Continuous fun t => smN F q0 Vh ω A0' ε t (ya ε t) :=
        (hNc ε h.1 (h.2.trans hε₀4)).comp_continuous (continuous_id.prodMk hyac) fun t =>
          ⟨mem_univ _, mem_closedBall_zero_iff.2 (hyab ε h.1 h.2 t).2⟩
      exact ((((continuous_smH2 F q0 Vh ω A0' z).const_smul (ε ^ 2)).add
        ((continuous_smH3 F q0 Vh ω A0' z hy₂c).const_smul (ε ^ 3))).add
        ((continuous_smH4 F q0 Vh ω A0' z hy₂c hy₃c).const_smul (ε ^ 4))).sub hNy
    · simp only [hρd, h, ↓reduceIte]
      exact continuous_const
  have hρp : ∀ ε t, ρ ε (t + 2 * Real.pi / ω) = ρ ε t := fun ε t => by
    simp only [hρd]
    split_ifs
    · rw [smH2_periodic F q0 Vh hω.ne' A0' z, smH3_periodic F q0 Vh hω.ne' A0' z h₂yp,
        smH4_periodic F q0 Vh hω.ne' A0' z h₂yp h₃yp, hNp, hyap]
    · rfl
  have hya : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t, ‖ya ε t‖ ≤ (4 * B) * ε ∧
      ‖ρ ε t‖ ≤ K₁ * ε ^ (2 + 3) ∧
      HasDerivAt (ya ε) (F (q0.1 + ya ε t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ ya ε t) + ρ ε t) t := by
    intro ε h0 h1 t
    have hρe : ρ ε t = ε ^ 2 • smH2 F q0 Vh ω A0' z t + ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t +
        ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t - smN F q0 Vh ω A0' ε t (ya ε t) := by
      simp only [hρd, h0.le, h1, and_self, ↓reduceIte]
    refine ⟨(hyab ε h0.le h1 t).1, ?_, ?_⟩
    · rw [hρe, ← norm_neg]
      have e : -(ε ^ 2 • smH2 F q0 Vh ω A0' z t + ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t +
          ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t - smN F q0 Vh ω A0' ε t (ya ε t)) =
          smN F q0 Vh ω A0' ε t (ya ε t) - ε ^ 2 • smH2 F q0 Vh ω A0' z t -
            ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t - ε ^ 4 • smH4 F q0 Vh ω A0' z y₂ y₃ t := by abel
      rw [e]
      exact hN4 ε h0.le (h1.trans hε₀1) t
    · have hd := ((((hpd t).const_smul ε).add ((h₂d t).const_smul (ε ^ 2))).add
        ((h₃d t).const_smul (ε ^ 3))).add ((h₄d t).const_smul (ε ^ 4))
      refine hd.congr_deriv ?_
      rw [← smN_rhs F q0 Vh ω A0' ε t (ya ε t), hρe]
      simp only [hyad, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
      abel
  -- the variational matrix along the approximate orbit
  set S : ℕ → ℝ → Matrix X X ℝ := fun n => if n = 0 then
    (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) else if n = 1 then
    (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) else
    (fun t => smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) with hSd
  have hS : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t, ‖smJ F q0 Vh ω A0' ε t (ya ε t) -
      physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑ n ∈ Finset.range (2 + 1), ε ^ n • S n t) ω ε t‖ ≤ K₂ * ε ^ (2 + 3) := by
    intro ε h0 h1 t
    have e : smJ F q0 Vh ω A0' ε t (ya ε t) - physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑ n ∈ Finset.range (2 + 1), ε ^ n • S n t) ω ε t =
        smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t + ε ^ 3 • y₃ t + ε ^ 4 • y₄ t) -
          matX F q0 - ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
          ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) -
          ε ^ 3 • (smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) -
          ε ^ 4 • (smDx F q0 (y₄ t) + smB4 F q0 Vh ω z y₂ y₃ t) := by
      rw [hlink t]
      simp only [physJ, Finset.sum_range_succ, Finset.sum_range_zero, hSd, hyad]
      simp only [one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        pow_zero, pow_one, one_smul, zero_add, smul_add, smul_smul]
      module
    rw [e]
    exact hJ4 ε h0.le (h1.trans hε₀2) t
  have h := JacobianApprox.jacobian_coeff_approx hF hF0 hω A0' hL hR hz hr hRb hRJ 2 hε₀ hyap
    hρc hρp hya hS
  exact ⟨(h 0 (by norm_num)).trans (by simp [hSd]), (h 1 (by norm_num)).trans (by simp [hSd]),
    (h 2 le_rfl).trans (by simp [hSd])⟩

end Coeff

end powerlib.ParametricResonance.ForcedOrbitFourth
