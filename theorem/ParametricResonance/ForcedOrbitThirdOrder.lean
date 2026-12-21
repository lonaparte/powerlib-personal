import theorem.ParametricResonance.BlockRemainderThird
import theorem.ParametricResonance.ForcedOrbitSecond

/-! # The forced orbit to third order: block expansions of its monodromy and the boundary `Δ = 0`

`ForcedOrbitSecond.orbit_boundary_floquet` decides the forced orbit of
`ẏ = A y + ε b(t) + N_ε(t, y)` on the first-order boundary `|λ₁| = |g/2|` by the sign of
`Δ = orbitMixed P Q A_s ω A₀' A₁ A₂`, and
`theorem/ParametricResonance/ForcedOrbitCriticalMultipliers.lean` locates its multipliers;
`Δ = 0` was left to the next order. This file carries the orbit and its variational equation one
order further and decides `Δ = 0` at level L1.

* Third-order orbit (`orbit_expansion_third`): if the nonlinearity along the second-order orbit has
  a third-order coefficient, `‖N_ε(t, ε y₁ + ε² y₂) − ε² h₂ − ε³ h₃‖ ≤ K₃ ε⁴`, the orbit is
  `y = ε y₁ + ε² y₂ + ε³ y₃ + O(ε⁴)`, `y₃` the periodic solution of `ẏ₃ = A y₃ + h₃` (the periodic
  Green operator applied to the `O(ε⁴)` residual, `ForcedOrbit.periodic_eq_green`).
* Third-order variational matrix (`orbit_variational_third`): if the Jacobian field satisfies the
  Lipschitz bound of `ForcedOrbitSecond.orbit_variational_second` and, along the second-order orbit,
  `‖J_ε(t, ε y₁ + ε² y₂) − A − ε A₁ − ε² A₂ − ε³ B₃‖ ≤ K_J ε⁴`, then along the orbit
  `J_ε(t, y(t)) = A + ε A₁ + ε² A₂ + ε³ (D_x y₃ + B₃) + ε⁴ R₄,ε(t)`, `R₄,ε` continuous and bounded
  uniformly in small `ε`: the third-order response `y₃` enters through the curvature `D_x`.
* Block expansions (`orbit_monodromy_frame3`, `orbit_blocks_third`): in real modal coordinates
  `Q A P = diag(complexSymm(0, ω/2), A_s)` the monodromy along the orbit is `Q Φ P = diag(−I, E)
  Φ_z(T)`,
  `E = e^{TA_s}`, with `Φ_z` the transition matrix of `ż = (εF + ε²G + ε³H + ε⁴W_ε) z`,
  `F = Fzc 0 0 ω T A_s (Q A₁ᶜ P) (Q A₀' P)` and `G`, `H` the frame conjugates of `Q A₂ P`,
  `Q A₃ P` (`A₃ = D_x y₃ + B₃`); its blocks are
  `P = −(I + εT F̄₁₁ + ε² N₁₁ + ε³ (N₃')₁₁) + O(ε⁴)`, `Q = −εT F̄₁₂ − ε² N₁₂ + O(ε³)`,
  `R = εT E F̄₂₁ + ε² E N₂₁ + O(ε³)`, `S = E + εT E F̄₂₂ + O(ε²)` with `N = N₂(F) + ∫₀ᵀ G`,
  `N₃' = N₃(F) + N₁₁(F, G) + ∫₀ᵀ H` and the constant
  `(1 + ‖E‖)(‖N‖ + ‖N₃'‖ + expansionConst M_F M_G M_H M_W T)` (`RemainderThird.frame_blocks_third`).
* The boundary `Δ = 0` (`orbit_boundary_third`, level L1): with
  `Δ₃ = physThird P Q A_s ω A₀' A₁ᶜ A₂ A₃ = det N_eff + T mixedDet(M, N_eff3)`
  (`RemainderThird.frameThirdR`), `Δ₃ > 0` puts every Floquet multiplier of the variational equation
  inside the unit circle and `Δ₃ < 0` makes it Floquet unstable, for all small `ε > 0`. Here
  `M = slowFlowMatrix (−Re λ₁) (−Im λ₁) (g/2)`, `N_eff = effSecond F T E + (∫₀ᵀ G)₁₁` (the matrix
  whose mixed determinant with `M` is `Δ`) and `N_eff3 = BlockDecoupling.effThird` of the blocks:
  the third Picard term of `F`, the mixed Picard term of `F` and `G`, the rotating-frame mean of the
  critical block of `A₃`, and the coupling to the stable block through `(I + E)⁻¹`.

Scope.
* The forced system of `ForcedOrbit.forced_orbit` on a finite state space (sup norms), with the
  second-order data of `ForcedOrbitSecond.orbit_expansion_second` (`h₂`, `y₂`) and the third-order
  data `h₃` (continuous, `T`-periodic), `y₃` (a `T`-periodic solution of `ẏ₃ = A y₃ + h₃`); a matrix
  field `J_ε(t, y)` with the stated bounds (for a concrete model the Jacobian of the field).
* The block and boundary statements need real modal coordinates of `A` with the pair `±jω/2`, a
  stable block with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), the first-order part
  `A₁ = A₀' + Re{A₁ᶜ e^{jωt}}` on the boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`, and `Δ = 0`.
  Statements for all small `ε > 0`.
* The conclusions are Floquet statements (level L1); for a smooth field the nonlinear orbit
  (level L0) follows in `theorem/ParametricResonance/SmoothForcedOrbitThird.lean`. The critical
  multiplier `μ_c = −1 + (Δ₃/(2σT)) ε³ + O(ε⁴)` is
  `theorem/ParametricResonance/ForcedOrbitThirdMultiplier.lean`; `Δ = Δ₃ = 0` and every further
  order, for variational data analytic in `ε`, is
  `theorem/ParametricResonance/ForcedOrbitAllOrders.lean` (for analytic fields at L0:
  `SmoothAllOrders.smooth_orbit_all_orders`); for two states
  `Δ₃ = T²(det Λ₂ + mixedDet(Λ₁, Λ₃))` in averaged form is
  `theorem/ParametricResonance/TwoStateThirdOrder.lean`, and `Δ₃` takes both signs
  (`theorem/ParametricResonance/TwoStateCounterexample.lean`); with a stable block that the
  first-order data do not couple to the pair (`Q A₀' P`, `Q A₁ P` block diagonal) the same
  averaged form holds for every `Y`, free of `e^{TA_s}` (`TwoStateThird.physThird_decoupled`).
  With a stable block coupled to the pair at first order, `Δ₃` free of `e^{TA_s}` is
  `CoupledThirdOrder.coupled_third_order` (`Δ₃ = T² harmG G 2`, trigonometric-polynomial
  remainders, `theorem/ParametricResonance/CoupledThirdOrder.lean`); every order is
  `CoupledAllOrders.coupled_kappa` and `CoupledAllOrders.physical_coupled_all_orders`, and
  remainders with infinitely many harmonics are `CoupledAllOrders.coupled_kappa_limit`
  (`theorem/ParametricResonance/CoupledAllOrders.lean`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ForcedOrbitCriticalMultipliers.lean` (Scope:
"`Δ = 0` (next order: the generic block criterion is `BlockDecoupling.block_boundary_third`; the
third-order block expansions of these monodromies are not derived)"); third-order perturbation of a
forced periodic orbit by the periodic Green operator and the small-parameter expansion of its
variational equation (Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5; Yakubovich–Starzhinskii,
*Linear Differential Equations with Periodic Coefficients*);
`ForcedOrbitSecond.orbit_expansion_second`, `ForcedOrbit.periodic_eq_green`,
`RemainderThird.physical_monodromy_frame3`,
`RemainderThird.frame_blocks_third`, `RemainderThird.physicalR3_boundary_third`.

Results.
* `orbit_expansion_third` — `‖y − ε y₁ − ε² y₂ − ε³ y₃‖ ≤ C₄ ε⁴` for the forced orbit.
* `jacRem4`, `jacRem4_eq`, `orbit_variational_third` — the variational matrix along the orbit
  `A + ε A₁ + ε² A₂ + ε³ (D_x y₃ + B₃) + ε⁴ R₄,ε`.
* `orbit_monodromy_frame3`, `orbit_blocks_third` — the monodromy along the orbit in modal
  coordinates and its third-order block expansions.
* `orbit_boundary_third` — the forced orbit on `Δ = 0` decided by the sign of `Δ₃`.

Corrections.
None: an extension (the case `Δ = 0` of `ForcedOrbitSecond.orbit_boundary_floquet`).

Family and connection conclusions.
None: static evidence on periodically forced ODEs (forced orbit, Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitThird

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open ForcedOrbit (green green_bound periodic_eq_green)
open BlockAveraging (expS physJ physLeft physRight Fzc)
open TwoToOne (modReal)
open BlockBoundary (effSecond)
open RemainderSecond (critIntegral frameConj)
open RemainderThird (secondData thirdData physThird expansionConst)
open ForcedOrbitSecond (orbitMixed)
open Boundary (mixedDet)
open Transform (complexSymm)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The forced orbit to third order -/

set_option maxHeartbeats 1000000 in
/-- **The forced orbit to third order.** Under the hypotheses of
`ForcedOrbitSecond.orbit_expansion_second` (forced system, second-order data `h₂`, `y₂`), let the
nonlinearity along the second-order orbit have the third-order coefficient `h₃`:
`‖N_ε(t, ε y₁(t) + ε² y₂(t)) − ε² h₂(t) − ε³ h₃(t)‖ ≤ K₃ ε⁴`, and let `y₃` be the periodic solution
of `ẏ₃ = A y₃ + h₃` (the third-order forced response). Then for all small `ε > 0` the forced orbit
exists (unique in the ball of radius `cε`) and every such periodic solution satisfies
`‖y − ε y₁ − ε² y₂ − ε³ y₃‖ ≤ C₄ ε⁴`. -/
@[tmio T, powerlib_foundation] theorem orbit_expansion_third {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {h₃ : ℝ → X → ℝ} (h₃c : Continuous h₃) (h₃p : ∀ t, h₃ (t + T) = h₃ t) {K₃ : ℝ}
    (hN₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖N ε t (ε • y₁ t + ε ^ 2 • y₂ t) - ε ^ 2 • h₂ t - ε ^ 3 • h₃ t‖ ≤ K₃ * ε ^ 4)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + T) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (A *ᵥ y₃ t + h₃ t) t) :
    ∃ c C₄ ε1, 0 ≤ c ∧ 0 ≤ C₄ ∧ 0 < ε1 ∧ ε1 ≤ ε0 ∧ c * ε1 ≤ ρ ∧ ∀ ε, 0 < ε → ε ≤ ε1 →
      (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      (∀ y1 y2 : ℝ → X → ℝ, (∀ t, y1 (t + T) = y1 t) → (∀ t, ‖y1 t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y1 (A *ᵥ y1 t + (ε • b t + N ε t (y1 t))) t) →
        (∀ t, y2 (t + T) = y2 t) → (∀ t, ‖y2 t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y2 (A *ᵥ y2 t + (ε • b t + N ε t (y2 t))) t) → y1 = y2) ∧
      ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        ∀ t, ‖y t - ε • y₁ t - ε ^ 2 • y₂ t - ε ^ 3 • y₃ t‖ ≤ C₄ * ε ^ 4 := by
  obtain ⟨c, C₃, ε1, hc, hC₃, hε1, hε1e, hcρ, hmain⟩ :=
    ForcedOrbitSecond.orbit_expansion_second hT hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d
      h₂c h₂p hN₂ h₂yp h₂d
  obtain ⟨CL, hCL0, hCL⟩ := green_bound A Minv hT.le
  have hy₁c : Continuous y₁ := continuous_iff_continuousAt.2 fun t => (h₁d t).continuousAt
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  obtain ⟨B0, hB0⟩ := Periodic.exists_bound_of_periodic hy₁c h₁p hT
  obtain ⟨E0, hE0⟩ := Periodic.exists_bound_of_periodic hy₂c h₂yp hT
  set B1 := max B0 0 with hB1
  set B2 := max E0 0 with hB2
  have hB1b : ∀ t, ‖y₁ t‖ ≤ B1 := fun t => (hB0 t).trans (le_max_left _ _)
  have hB2b : ∀ t, ‖y₂ t‖ ≤ B2 := fun t => (hE0 t).trans (le_max_left _ _)
  have hB10 : 0 ≤ B1 := le_max_right _ _
  have hB20 : 0 ≤ B2 := le_max_right _ _
  set ε2 := min ε1 (min 1 (ρ / (B1 + B2 + 1))) with hε2
  have hε2p : 0 < ε2 := lt_min hε1 (lt_min one_pos (by positivity))
  have hε2a : ε2 ≤ ε1 := min_le_left _ _
  have hε2b : ε2 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε2c : ε2 ≤ ρ / (B1 + B2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hK₃ : 0 ≤ K₃ := by
    have h := hN₃ (min ε0 1) (lt_min hε0 one_pos) (min_le_left _ _) 0
    have hp : 0 < (min ε0 1) ^ 4 := by have := lt_min hε0 one_pos; positivity
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : K₃ * (min ε0 1) ^ 4 < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [norm_nonneg (N (min ε0 1) 0 (min ε0 1 • y₁ 0 + min ε0 1 ^ 2 • y₂ 0) -
      min ε0 1 ^ 2 • h₂ 0 - min ε0 1 ^ 3 • h₃ 0)]
  set K' := K * (c + B1 + B2 + 1) * C₃ + K₃ with hK'
  refine ⟨c, CL * K', ε2, hc, by positivity, hε2p, hε2a.trans hε1e,
    (mul_le_mul_of_nonneg_left hε2a hc).trans hcρ, fun ε hε hεe => ?_⟩
  have hεe1 : ε ≤ ε1 := hεe.trans hε2a
  obtain ⟨hex, huniq, hexp⟩ := hmain ε hε hεe1
  refine ⟨hex, huniq, fun y hyp hyb hyd => ?_⟩
  have hε0' : ε ≤ ε0 := hεe1.trans hε1e
  have hε1' : ε ≤ 1 := hεe.trans hε2b
  have hcρε : c * ε ≤ ρ := (mul_le_mul_of_nonneg_left hεe1 hc).trans hcρ
  have hεB : ε * (B1 + B2) ≤ ρ := by
    have h := hεe.trans hε2c
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  have hNyc : Continuous (fun s => N ε s (y s)) :=
    (hNc ε hε.le hε0').comp_continuous (continuous_id.prodMk hyc) fun s =>
      Set.mk_mem_prod (Set.mem_univ _) (mem_closedBall_zero_iff.2 ((hyb s).trans hcρε))
  set h : ℝ → X → ℝ := fun s => N ε s (y s) - ε ^ 2 • h₂ s - ε ^ 3 • h₃ s with hh
  have hhc : Continuous h :=
    (hNyc.sub (Continuous.smul (f := fun _ => ε ^ 2) (g := h₂) continuous_const h₂c)).sub
      (Continuous.smul (f := fun _ => ε ^ 3) (g := h₃) continuous_const h₃c)
  have hhp : ∀ s, h (s + T) = h s := fun s => by simp only [hh, hNp, hyp, h₂p, h₃p]
  set w : ℝ → X → ℝ := fun t => y t - ε • y₁ t - ε ^ 2 • y₂ t - ε ^ 3 • y₃ t with hw
  have hwd : ∀ t, HasDerivAt w (A *ᵥ w t + h t) t := by
    intro t
    have hd := (((hyd t).sub ((h₁d t).const_smul ε)).sub ((h₂d t).const_smul (ε ^ 2))).sub
      ((h₃d t).const_smul (ε ^ 3))
    refine hd.congr_deriv ?_
    simp only [hw, hh, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_add]
    abel
  have hwp : ∀ t, w (t + T) = w t := fun t => by simp only [hw, hyp, h₁p, h₂yp, h₃yp]
  have hhb : ∀ s, ‖h s‖ ≤ K' * ε ^ 4 := by
    intro s
    have hε21 : ε ^ 2 ≤ ε := by nlinarith
    have hy12n : ‖ε • y₁ s + ε ^ 2 • y₂ s‖ ≤ ε * (B1 + B2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (by positivity)]
      have h1 : ε * ‖y₁ s‖ ≤ ε * B1 := mul_le_mul_of_nonneg_left (hB1b s) hε.le
      have h2 : ε ^ 2 * ‖y₂ s‖ ≤ ε * B2 :=
        (mul_le_mul_of_nonneg_left (hB2b s) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hε21 hB20)
      linarith
    have e : h s = (N ε s (y s) - N ε s (ε • y₁ s + ε ^ 2 • y₂ s)) +
        (N ε s (ε • y₁ s + ε ^ 2 • y₂ s) - ε ^ 2 • h₂ s - ε ^ 3 • h₃ s) := by
      simp only [hh]; abel
    rw [e]
    have h1 := hNL ε hε.le hε0' s (y s) (ε • y₁ s + ε ^ 2 • y₂ s) ((hyb s).trans hcρε)
      (hy12n.trans hεB)
    have h2 := hN₃ ε hε hε0' s
    have h3 : ‖y s - (ε • y₁ s + ε ^ 2 • y₂ s)‖ ≤ C₃ * ε ^ 3 := by
      rw [← sub_sub]; exact hexp y hyp hyb hyd s
    have hfac : K * (‖y s‖ + ‖ε • y₁ s + ε ^ 2 • y₂ s‖ + ε) ≤ K * ((c + B1 + B2 + 1) * ε) := by
      have := hyb s
      gcongr
      nlinarith
    have hm : K * (‖y s‖ + ‖ε • y₁ s + ε ^ 2 • y₂ s‖ + ε) * ‖y s - (ε • y₁ s + ε ^ 2 • y₂ s)‖ ≤
        K * ((c + B1 + B2 + 1) * ε) * (C₃ * ε ^ 3) :=
      mul_le_mul hfac h3 (norm_nonneg _) (by positivity)
    calc ‖N ε s (y s) - N ε s (ε • y₁ s + ε ^ 2 • y₂ s) +
          (N ε s (ε • y₁ s + ε ^ 2 • y₂ s) - ε ^ 2 • h₂ s - ε ^ 3 • h₃ s)‖
        ≤ K * ((c + B1 + B2 + 1) * ε) * (C₃ * ε ^ 3) + K₃ * ε ^ 4 :=
          (norm_add_le _ _).trans (add_le_add (h1.trans hm) h2)
      _ = K' * ε ^ 4 := by rw [hK']; ring
  intro t
  rw [show y t - ε • y₁ t - ε ^ 2 • y₂ t - ε ^ 3 • y₃ t = w t from rfl,
    periodic_eq_green hL hR hhc hhp hwd hwp t]
  refine (hCL h _ hhc hhb t).trans (le_of_eq ?_)
  ring

/-- The remainder of the variational matrix at fourth order:
`R₄,ε(t) = ε⁻⁴ (J_ε(t, y(t)) − A − ε A₁(t) − ε² A₂(t) − ε³ A₃(t))`. -/
def jacRem4 (Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ) (A : Matrix X X ℝ)
    (A₁ A₂ A₃ : ℝ → Matrix X X ℝ) (y : ℝ → X → ℝ) (ε t : ℝ) : Matrix X X ℝ :=
  (ε ^ 4)⁻¹ • (Jf ε t (y t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • A₃ t)

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem jacRem4_eq (Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ)
    (A : Matrix X X ℝ) (A₁ A₂ A₃ : ℝ → Matrix X X ℝ) (y : ℝ → X → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (t : ℝ) :
    Jf ε t (y t) = A + ε • A₁ t + ε ^ 2 • A₂ t + ε ^ 3 • A₃ t +
      ε ^ 4 • jacRem4 Jf A A₁ A₂ A₃ y ε t := by
  rw [jacRem4, smul_smul, mul_inv_cancel₀ (pow_ne_zero 4 hε), one_smul]
  abel

set_option maxHeartbeats 1000000 in
/-- **The variational matrix along the forced orbit to third order.** Under the hypotheses of
`orbit_expansion_third`, let the matrix field `J_ε(t, y)` satisfy
`‖J_ε(t, y) − J_ε(t, y') − D_x(y − y')‖ ≤ K_J (‖y‖ + ‖y'‖ + ε)‖y − y'‖` on the ball and, along the
second-order orbit, `‖J_ε(t, ε y₁ + ε² y₂) − A − ε A₁ − ε² A₂ − ε³ B₃‖ ≤ K_J ε⁴`. Then for all
small `ε > 0` the variational matrix along the (unique small) forced orbit is
`A + ε A₁(t) + ε² A₂(t) + ε³ (D_x y₃(t) + B₃(t)) + ε⁴ R₄,ε(t)` with `R₄,ε` continuous and
uniformly bounded. -/
@[tmio T, powerlib_foundation] theorem orbit_variational_third {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {h₃ : ℝ → X → ℝ} (h₃c : Continuous h₃) (h₃p : ∀ t, h₃ (t + T) = h₃ t) {K₃ : ℝ}
    (hN₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖N ε t (ε • y₁ t + ε ^ 2 • y₂ t) - ε ^ 2 • h₂ t - ε ^ 3 • h₃ t‖ ≤ K₃ * ε ^ 4)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + T) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (A *ᵥ y₃ t + h₃ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ A₂ B₃ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hB₃ : Continuous B₃)
    (hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t + ε ^ 2 • y₂ t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t‖ ≤
        KJ * ε ^ 4) :
    ∃ c ε1 CR, 0 ≤ c ∧ 0 < ε1 ∧ ∃ R₄ : ℝ → ℝ → Matrix X X ℝ,
      (∀ ε, 0 < ε → ε ≤ ε1 → Continuous (R₄ ε)) ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖R₄ ε t‖ ≤ CR) ∧
      ∀ ε, 0 < ε → ε ≤ ε1 → (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
        ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          (fun t => Jf ε t (y t)) = fun t => A + ε • A₁ t + ε ^ 2 • A₂ t +
            ε ^ 3 • (Dx (y₃ t) + B₃ t) + ε ^ 4 • R₄ ε t := by
  obtain ⟨c, C₄, ε1, hc, hC₄, hε1, hε1e, hcρ, hmain⟩ := orbit_expansion_third hT hL hR hb hbp
    hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d h₃c h₃p hN₃ h₃yp h₃d
  have hy₁c : Continuous y₁ := continuous_iff_continuousAt.2 fun t => (h₁d t).continuousAt
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  obtain ⟨B0, hB0⟩ := Periodic.exists_bound_of_periodic hy₁c h₁p hT
  obtain ⟨E0, hE0⟩ := Periodic.exists_bound_of_periodic hy₂c h₂yp hT
  obtain ⟨G0, hG0⟩ := Periodic.exists_bound_of_periodic hy₃c h₃yp hT
  set B1 := max B0 0 with hB1
  set B2 := max E0 0 with hB2
  set B3 := max G0 0 with hB3
  have hB1b : ∀ t, ‖y₁ t‖ ≤ B1 := fun t => (hB0 t).trans (le_max_left _ _)
  have hB2b : ∀ t, ‖y₂ t‖ ≤ B2 := fun t => (hE0 t).trans (le_max_left _ _)
  have hB3b : ∀ t, ‖y₃ t‖ ≤ B3 := fun t => (hG0 t).trans (le_max_left _ _)
  have hB10 : 0 ≤ B1 := le_max_right _ _
  have hB20 : 0 ≤ B2 := le_max_right _ _
  have hB30 : 0 ≤ B3 := le_max_right _ _
  set ε2 := min ε1 (min 1 (ρ / (B1 + B2 + 1))) with hε2
  have hε2p : 0 < ε2 := lt_min hε1 (lt_min one_pos (by positivity))
  have hε2a : ε2 ≤ ε1 := min_le_left _ _
  have hε2b : ε2 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε2c : ε2 ≤ ρ / (B1 + B2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hex : ∀ ε, 0 < ε → ε ≤ ε2 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧
      (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t :=
    fun ε h0 h1 => (hmain ε h0 (h1.trans hε2a)).1
  set orb : ℝ → ℝ → X → ℝ := fun ε =>
    if h : 0 < ε ∧ ε ≤ ε2 then Classical.choose (hex ε h.1 h.2) else 0 with horb
  have horbS : ∀ ε, 0 < ε → ε ≤ ε2 → (∀ t, orb ε (t + T) = orb ε t) ∧
      (∀ t, ‖orb ε t‖ ≤ c * ε) ∧
      ∀ t, HasDerivAt (orb ε) (A *ᵥ orb ε t + (ε • b t + N ε t (orb ε t))) t := by
    intro ε h0 h1
    simp only [horb, h0, h1, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hex ε h0 h1)
  set A₃ : ℝ → Matrix X X ℝ := fun t => Dx (y₃ t) + B₃ t with hA₃
  have hA₃c : Continuous A₃ :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₃c).add hB₃
  set R₄ : ℝ → ℝ → Matrix X X ℝ := fun ε => jacRem4 Jf A A₁ A₂ A₃ (orb ε) ε with hR₄
  set CR := KJ * (c + B1 + B2 + 1) * (C₄ + B3) + KD * C₄ + KJ with hCR
  refine ⟨c, ε2, CR, hc, hε2p, R₄, ?_, ?_, ?_⟩
  · intro ε h0 h1
    have hy := horbS ε h0 h1
    have hcρε : c * ε ≤ ρ := (mul_le_mul_of_nonneg_left (h1.trans hε2a) hc).trans hcρ
    have hyc : Continuous (orb ε) :=
      continuous_iff_continuousAt.2 fun t => (hy.2.2 t).continuousAt
    have hJo : Continuous fun t => Jf ε t (orb ε t) :=
      (hJc ε h0.le ((h1.trans hε2a).trans hε1e)).comp_continuous (continuous_id.prodMk hyc)
        fun s => Set.mk_mem_prod (Set.mem_univ _)
          (mem_closedBall_zero_iff.2 ((hy.2.1 s).trans hcρε))
    show Continuous fun t => (ε ^ 4)⁻¹ • (Jf ε t (orb ε t) - A - ε • A₁ t - ε ^ 2 • A₂ t -
      ε ^ 3 • A₃ t)
    exact ((((hJo.sub continuous_const).sub (hA₁.const_smul ε)).sub
      (hA₂.const_smul (ε ^ 2))).sub (hA₃c.const_smul (ε ^ 3))).const_smul ((ε ^ 4)⁻¹ : ℝ)
  · intro ε h0 h1 t
    have hy := horbS ε h0 h1
    have hεe1 : ε ≤ ε1 := h1.trans hε2a
    have hε0' : ε ≤ ε0 := hεe1.trans hε1e
    have hε1' : ε ≤ 1 := h1.trans hε2b
    have hcρε : c * ε ≤ ρ := (mul_le_mul_of_nonneg_left hεe1 hc).trans hcρ
    have hεB : ε * (B1 + B2) ≤ ρ := by
      have h := h1.trans hε2c
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have h4 := (hmain ε h0 hεe1).2.2 (orb ε) hy.1 hy.2.1 hy.2.2 t
    set u := orb ε t with hu
    set v := ε • y₁ t + ε ^ 2 • y₂ t with hv
    have hε21 : ε ^ 2 ≤ ε := by nlinarith
    have hvn : ‖v‖ ≤ ε * (B1 + B2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by positivity)]
      have h1 : ε * ‖y₁ t‖ ≤ ε * B1 := mul_le_mul_of_nonneg_left (hB1b t) h0.le
      have h2 : ε ^ 2 * ‖y₂ t‖ ≤ ε * B2 :=
        (mul_le_mul_of_nonneg_left (hB2b t) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hε21 hB20)
      linarith
    have h4' : ‖u - v - ε ^ 3 • y₃ t‖ ≤ C₄ * ε ^ 4 := by
      rw [hv, sub_add_eq_sub_sub]; exact h4
    have huv : ‖u - v‖ ≤ (C₄ + B3) * ε ^ 3 := by
      have e : u - v = (u - v - ε ^ 3 • y₃ t) + ε ^ 3 • y₃ t := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hε43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0.le hε1' (by norm_num)
      have : C₄ * ε ^ 4 ≤ C₄ * ε ^ 3 := mul_le_mul_of_nonneg_left hε43 hC₄
      nlinarith [hB3b t, pow_pos h0 3]
    have e : Jf ε t u - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • A₃ t =
        (Jf ε t u - Jf ε t v - Dx (u - v)) + Dx (u - v - ε ^ 3 • y₃ t) +
          (Jf ε t v - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t) := by
      simp only [hA₃, map_sub, map_smul, smul_add]
      abel
    have hb1 := hJL ε h0.le hε0' t u v ((hy.2.1 t).trans hcρε) (hvn.trans hεB)
    have hfac : KJ * (‖u‖ + ‖v‖ + ε) ≤ KJ * ((c + B1 + B2 + 1) * ε) := by
      have := hy.2.1 t
      gcongr
      nlinarith
    have hb1' : ‖Jf ε t u - Jf ε t v - Dx (u - v)‖ ≤
        KJ * (c + B1 + B2 + 1) * (C₄ + B3) * ε ^ 4 := by
      refine hb1.trans ?_
      calc KJ * (‖u‖ + ‖v‖ + ε) * ‖u - v‖ ≤
            KJ * ((c + B1 + B2 + 1) * ε) * ((C₄ + B3) * ε ^ 3) :=
            mul_le_mul hfac huv (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hb2 : ‖Dx (u - v - ε ^ 3 • y₃ t)‖ ≤ KD * C₄ * ε ^ 4 := by
      refine (hDx _).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4' hKD
    have hb3 := hJ₃ ε h0 hε0' t
    have hε4p : 0 < ε ^ 4 := by positivity
    show ‖(ε ^ 4)⁻¹ • (Jf ε t (orb ε t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • A₃ t)‖ ≤ CR
    rw [← hu, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε4p.le), inv_mul_le_iff₀ hε4p, e]
    calc _ ≤ ‖Jf ε t u - Jf ε t v - Dx (u - v)‖ + ‖Dx (u - v - ε ^ 3 • y₃ t)‖ +
          ‖Jf ε t v - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t‖ := norm_add₃_le
      _ ≤ KJ * (c + B1 + B2 + 1) * (C₄ + B3) * ε ^ 4 + KD * C₄ * ε ^ 4 + KJ * ε ^ 4 := by
          gcongr
      _ = ε ^ 4 * CR := by rw [hCR]; ring
  · intro ε h0 h1
    refine ⟨hex ε h0 h1, fun y hy1 hy2 hy3 => ?_⟩
    have hyo : y = orb ε := (hmain ε h0 (h1.trans hε2a)).2.1 y (orb ε) hy1 hy2 hy3
      (horbS ε h0 h1).1 (horbS ε h0 h1).2.1 (horbS ε h0 h1).2.2
    funext t
    rw [hyo, jacRem4_eq Jf A A₁ A₂ A₃ (orb ε) h0.ne' t]

/-! ## The monodromy along the orbit in modal coordinates and its block expansions -/

section Blocks

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 2000000 in
/-- **The monodromy along the forced orbit in its frame.** Under the hypotheses of
`orbit_variational_third`, with real modal coordinates of `A` (`Q A P = diag(complexSymm(0, ω/2),
A_s)`,
`T = 2π/ω`) and the first-order part `A₁(t) = A₀' + Re{A₁ᶜ e^{jωt}}`: for all small `ε > 0` the
monodromy of the variational equation along the (unique small) forced orbit is, in modal
coordinates, the frame monodromy `Q Φ P = diag(−I, e^{TA_s}) Φ_z(T)` of
`ż = (εF + ε²G + ε³H + ε⁴W_ε) z` with `F = Fzc 0 0 ω T A_s (Q A₁ᶜ P) (Q A₀' P)`,
`G = Ψ⁻¹(Q A₂ P)Ψ`, `H = Ψ⁻¹(Q (D_x y₃ + B₃) P)Ψ` (`RemainderSecond.frameConj`) and `W_ε`
continuous and bounded by `M_W` uniformly in `ε`. -/
@[tmio T, powerlib_foundation] theorem orbit_monodromy_frame3 {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {h₃ : ℝ → X → ℝ} (h₃c : Continuous h₃) (h₃p : ∀ t, h₃ (t + T) = h₃ t) {K₃ : ℝ}
    (hN₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖N ε t (ε • y₁ t + ε ^ 2 • y₂ t) - ε ^ 2 • h₂ t - ε ^ 3 • h₃ t‖ ≤ K₃ * ε ^ 4)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + T) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (A *ᵥ y₃ t + h₃ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ A₂ B₃ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hB₃ : Continuous B₃)
    (hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t + ε ^ 2 • y₂ t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t‖ ≤
        KJ * ε ^ 4)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (hlink : ∀ t, A₁ t = A0' + modReal A1 ω t)
    {F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hFd : F = Fzc 0 0 ω T As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P))
    (hGd : G = frameConj ω T As (fun t => Q * A₂ t * P))
    (hHd : H = frameConj ω T As (fun t => Q * (Dx (y₃ t) + B₃ t) * P)) :
    ∃ c ε1 MW, 0 ≤ c ∧ 0 < ε1 ∧ 0 ≤ MW ∧ ∃ W : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ,
      (∀ ε, 0 < ε → ε ≤ ε1 → Continuous (W ε)) ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖W ε t‖ ≤ MW) ∧
      ∀ ε, 0 < ε → ε ≤ ε1 → (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
        ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          Q * Periodic.monodromy (fun t => Jf ε t (y t)) T 0 * P =
            fromBlocks
              (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t +
                ε ^ 4 • W ε t) T 0).toBlocks₁₁)
              (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t +
                ε ^ 4 • W ε t) T 0).toBlocks₁₂)
              (expS As T * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t +
                ε ^ 4 • W ε t) T 0).toBlocks₂₁)
              (expS As T * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t +
                ε ^ 4 • W ε t) T 0).toBlocks₂₂) := by
  obtain ⟨c, ε1, CR, hc, hε1, R₄, hR₄c, hR₄b, hmain⟩ := orbit_variational_third hT hL hR hb hbp
    hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d h₃c h₃p hN₃ h₃yp h₃d hKJ hKD hDx hJc
    hJL hA₁ hA₂ hB₃ hJ₃
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  have hA₃c : Continuous (fun t => Dx (y₃ t) + B₃ t) :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₃c).add hB₃
  subst hTω hFd hGd hHd
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As (2 * Real.pi / ω)
  obtain ⟨hR₄c', hR₄b'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hR₄c hR₄b
  refine ⟨c, ε1, CP * max (‖Q‖ * CR * ‖P‖) 0 * CP, hc, hε1, by positivity,
    fun ε t => frameConj ω (2 * Real.pi / ω) As (fun t => Q * R₄ ε t * P) t,
    fun ε h0 h1 => RemainderSecond.continuous_frameConj ω _ As (hR₄c' ε h0 h1),
    fun ε h0 h1 t => RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t _ => (hR₄b' ε h0 h1 t).trans (le_max_left _ _)) t,
    fun ε h0 h1 => ⟨(hmain ε h0 h1).1, fun y hy1 hy2 hy3 => ?_⟩⟩
  have hJeq : (fun t => Jf ε t (y t)) =
      physJ A A0' A1 (fun ε t => A₂ t + ε • (Dx (y₃ t) + B₃ t) + ε ^ 2 • R₄ ε t) ω ε := by
    rw [(hmain ε h0 h1).2 y hy1 hy2 hy3]
    funext t
    simp only [physJ, BlockAveraging.physJ, hlink, smul_add, smul_smul]
    module
  rw [hJeq]
  exact RemainderThird.physical_monodromy_frame3 hω hPQ hQP As hA0 A0' A1 hA₂ hA₃c R₄ ε
    (hR₄c ε h0 h1)

set_option maxHeartbeats 2000000 in
/-- **The third-order block expansions of the monodromy along the forced orbit.** Under the
hypotheses of `orbit_monodromy_frame3`, let `M_F`, `M_G`, `M_H` bound `F`, `G`, `H`. Then there is
`M_W` such that for all small `ε > 0` the blocks of `Q Φ P` (`Φ` the monodromy along the forced
orbit, `E = e^{TA_s}`, `F̄ = (1/T)∫₀ᵀ F`, `N = N₂(F) + ∫₀ᵀ G`, `N₃' = N₃(F) + N₁₁(F, G) + ∫₀ᵀ H`)
satisfy `P = −(I + εT F̄₁₁ + ε² N₁₁ + ε³ (N₃')₁₁) + O(ε⁴)`, `Q = −εT F̄₁₂ − ε² N₁₂ + O(ε³)`,
`R = εT E F̄₂₁ + ε² E N₂₁ + O(ε³)`, `S = E + εT E F̄₂₂ + O(ε²)`, all with the constant
`(1 + ‖E‖)(‖N‖ + ‖N₃'‖ + expansionConst M_F M_G M_H M_W T)` (`RemainderThird.frame_blocks_third`).
These are the expansions of `BlockDecoupling.block_boundary_third`. -/
@[tmio T, powerlib_foundation] theorem orbit_blocks_third {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {h₃ : ℝ → X → ℝ} (h₃c : Continuous h₃) (h₃p : ∀ t, h₃ (t + T) = h₃ t) {K₃ : ℝ}
    (hN₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖N ε t (ε • y₁ t + ε ^ 2 • y₂ t) - ε ^ 2 • h₂ t - ε ^ 3 • h₃ t‖ ≤ K₃ * ε ^ 4)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + T) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (A *ᵥ y₃ t + h₃ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ A₂ B₃ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hB₃ : Continuous B₃)
    (hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t + ε ^ 2 • y₂ t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t‖ ≤
        KJ * ε ^ 4)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (hlink : ∀ t, A₁ t = A0' + modReal A1 ω t)
    {F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hFd : F = Fzc 0 0 ω T As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P))
    (hGd : G = frameConj ω T As (fun t => Q * A₂ t * P))
    (hHd : H = frameConj ω T As (fun t => Q * (Dx (y₃ t) + B₃ t) * P))
    {MF MG MH : ℝ} (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG) (hMH0 : 0 ≤ MH) (hMF : ∀ t, ‖F t‖ ≤ MF)
    (hMG : ∀ t, ‖G t‖ ≤ MG) (hMH : ∀ t, ‖H t‖ ≤ MH) :
    ∃ c ε1 MW, 0 ≤ c ∧ 0 < ε1 ∧ 0 ≤ MW ∧
      ∀ ε, 0 < ε → ε ≤ ε1 → (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
        ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          ‖(Q * Periodic.monodromy (fun t => Jf ε t (y t)) T 0 * P).toBlocks₁₁ + 1 +
              (ε * T) • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ +
              ε ^ 2 • (secondData F G T).toBlocks₁₁ + ε ^ 3 • (thirdData F G H T).toBlocks₁₁‖ ≤
            (1 + ‖expS As T‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
              expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 4 ∧
          ‖(Q * Periodic.monodromy (fun t => Jf ε t (y t)) T 0 * P).toBlocks₁₂ -
              ε • (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂)) -
              ε ^ 2 • (-(secondData F G T).toBlocks₁₂)‖ ≤
            (1 + ‖expS As T‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
              expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 3 ∧
          ‖(Q * Periodic.monodromy (fun t => Jf ε t (y t)) T 0 * P).toBlocks₂₁ -
              ε • (T • (expS As T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁)) -
              ε ^ 2 • (expS As T * (secondData F G T).toBlocks₂₁)‖ ≤
            (1 + ‖expS As T‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
              expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 3 ∧
          ‖(Q * Periodic.monodromy (fun t => Jf ε t (y t)) T 0 * P).toBlocks₂₂ - expS As T -
              ε • (T • (expS As T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂))‖ ≤
            (1 + ‖expS As T‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
              expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) * ε ^ 2 := by
  obtain ⟨c, ε1, MW, hc, hε1, hMW0, W, hWc, hWb, hmain⟩ := orbit_monodromy_frame3 hT hL hR hb
    hbp hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d h₃c h₃p hN₃ h₃yp h₃d hKJ hKD hDx
    hJc hJL hA₁ hA₂ hB₃ hJ₃ hω hTω hPQ hQP As hA0 A0' A1 hlink hFd hGd hHd
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  have hA₃c : Continuous (fun t => Dx (y₃ t) + B₃ t) :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₃c).add hB₃
  have hFc : Continuous F := by rw [hFd]; exact BlockAveraging.continuous_Fzc 0 0 ω T As _ _
  have hGc : Continuous G := by
    rw [hGd]; exact RemainderSecond.continuous_frameConj ω T As
      ((continuous_const.matrix_mul hA₂).matrix_mul continuous_const)
  have hHc : Continuous H := by
    rw [hHd]; exact RemainderSecond.continuous_frameConj ω T As
      ((continuous_const.matrix_mul hA₃c).matrix_mul continuous_const)
  refine ⟨c, min ε1 1, MW, hc, lt_min hε1 one_pos, hMW0, fun ε h0 h1 => ?_⟩
  have hεa : ε ≤ ε1 := h1.trans (min_le_left _ _)
  have hεb : ε ≤ 1 := h1.trans (min_le_right _ _)
  refine ⟨((hmain ε h0 hεa).1), fun y hy1 hy2 hy3 => ?_⟩
  rw [(hmain ε h0 hεa).2 y hy1 hy2 hy3]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact RemainderThird.frame_blocks_third hT hFc hGc hHc (hWc ε h0 hεa) hMF hMG hMH
    (hWb ε h0 hεa) hMF0 hMG0 hMH0 hMW0 (expS As T) h0 hεb

end Blocks

/-! ## The forced orbit on `Δ = 0` -/

section Boundary

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 2000000 in
/-- **The forced orbit on the degenerate first-order boundary `Δ = 0`, level L1.** Under the
hypotheses of `orbit_variational_third` (forced system, orbit data `h₂`, `y₂`, `h₃`, `y₃`,
Jacobian data `D_x`, `A₁`, `A₂`, `B₃`), with real modal coordinates of `A`
(`Q A P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`), the first-order part
`A₁(t) = A₀' + Re{A₁ᶜ e^{jωt}}` on the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`, and the
second-order quantity of `ForcedOrbitSecond.orbit_boundary_floquet` void,
`Δ = orbitMixed P Q A_s ω A₀' A₁ᶜ A₂ = 0`: for all small `ε > 0` the forced orbit exists (unique in
the ball of radius `cε`), and with `Δ₃ = physThird P Q A_s ω A₀' A₁ᶜ A₂ (D_x y₃ + B₃)`,
`Δ₃ > 0` puts every Floquet multiplier of its variational equation inside the unit circle and
`Δ₃ < 0` makes it Floquet unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_boundary_third {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {h₃ : ℝ → X → ℝ} (h₃c : Continuous h₃) (h₃p : ∀ t, h₃ (t + T) = h₃ t) {K₃ : ℝ}
    (hN₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖N ε t (ε • y₁ t + ε ^ 2 • y₂ t) - ε ^ 2 • h₂ t - ε ^ 3 • h₃ t‖ ≤ K₃ * ε ^ 4)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + T) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (A *ᵥ y₃ t + h₃ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ A₂ B₃ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hB₃ : Continuous B₃)
    (hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t + ε ^ 2 • y₂ t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t‖ ≤
        KJ * ε ^ 4)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (hlink : ∀ t, A₁ t = A0' + modReal A1 ω t)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' A1 A₂ = 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      (0 < physThird P Q As ω A0' A1 A₂ (fun t => Dx (y₃ t) + B₃ t) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
            (Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
              ‖μ‖ < 1) ∧
      (physThird P Q As ω A0' A1 A₂ (fun t => Dx (y₃ t) + B₃ t) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          Periodic.FloquetUnstable (fun t => Jf ε t (y t)) T) := by
  obtain ⟨c, ε1, CR, hc, hε1, R₄, hR₄c, hR₄b, hmain⟩ := orbit_variational_third hT hL hR hb hbp
    hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d h₃c h₃p hN₃ h₃yp h₃d hKJ hKD hDx hJc
    hJL hA₁ hA₂ hB₃ hJ₃
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  have hA₃c : Continuous (fun t => Dx (y₃ t) + B₃ t) :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₃c).add hB₃
  have hphys := RemainderThird.physicalR3_boundary_third hω hPQ hQP As hA0 A0' A1 hε1 hA₂ hA₃c
    hR₄c hR₄b hs hbd hsr hΔ
  have hJeq : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) →
      (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
      (fun t => Jf ε t (y t)) =
        physJ A A0' A1 (fun ε t => A₂ t + ε • (Dx (y₃ t) + B₃ t) + ε ^ 2 • R₄ ε t) ω ε := by
    intro ε h0 h1 y hy1 hy2 hy3
    rw [(hmain ε h0 h1).2 y hy1 hy2 hy3]
    funext t
    simp only [physJ, BlockAveraging.physJ, hlink, smul_add, smul_smul]
    module
  refine ⟨c, hc, ?_, fun hK3 => ?_, fun hK3 => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [hphys.1 hK3, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3 μ v hv hμ
    rw [hJeq ε h0 h1.le y hy1 hy2 hy3, hTω] at hμ
    exact hε μ v hv hμ
  · filter_upwards [hphys.2 hK3, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [hJeq ε h0 h1.le y hy1 hy2 hy3, hTω]
    exact hε

end Boundary

end powerlib.ParametricResonance.ForcedOrbitThird
