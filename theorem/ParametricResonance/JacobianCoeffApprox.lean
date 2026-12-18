import theorem.ParametricResonance.SmoothForcedOrbitAllOrders

/-! # The coefficients of the variational matrix at every order, from an approximate orbit

`SmoothAllOrders.jacobian_coeff_low` identifies the first two coefficients `R₀`, `R₁` of the power
series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` of the variational matrix along the forced
orbit of an analytic field with the second- and third-order data, by comparison with the
third-order expansion of the orbit. This file identifies any number of coefficients, once an
approximate orbit of the matching order is known:

* `periodic_close`: two `T`-periodic solutions of `ẏ = A y + u`, `ẏ' = A y' + u'` (`I − e^{TA}`
  invertible) with `‖u − u'‖ ≤ L ‖y − y'‖ + δ` and `C_L L ≤ 1/2` are within `2 C_L δ` (periodic
  Green operator `ForcedOrbit.green`, its bound `ForcedOrbit.green_bound`);
* `coeff_eq_zero_of_norm_le`: a geometrically bounded power series that is `O(ε^{m+1})` for small
  `ε > 0` has vanishing coefficients up to order `m`;
* `jacobian_coeff_approx`: if `ỹ_ε` is periodic, `‖ỹ_ε‖ ≤ c₀ε`, solves the forced system up to a
  periodic residual `O(ε^{m+3})`, and the variational matrix along it is
  `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ₌₀ᵐ εⁿ Sₙ(t) + O(ε^{m+3})`, then `Rₙ = Sₙ` for `n ≤ m`.

For a polynomial field the truncation `ỹ_ε = ∑ₖ₌₁^{m+2} εᵏ yₖ` of the forced-response hierarchy has
a polynomial residual and a polynomial variational matrix, so the coefficients `R₀, …, Rₘ` become
explicit trigonometric polynomials.

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` analytic at `q₀` with `F(q₀) = 0`, the hypotheses of
  `SmoothAllOrders.jacobian_coeff_low` (scalar cosine drive, state perturbation `εA₀'`,
  `I − e^{TA}` invertible, the series identity along the small forced orbits). The approximate
  orbit and its residual are hypotheses; the constants are existential, the comparison is for all
  sufficiently small `ε > 0`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/SmoothForcedOrbitAllOrders.lean` (Scope:
"`R₀`, `R₁` are given in closed form by the second- and third-order data; `κₖ` for `k ≥ 3` is not
reduced to closed form here"); `SmoothAllOrders.analytic_orbit_ball`,
`SmoothAllOrders.eq_zero_of_norm_le_mul`, `ForcedOrbit.periodic_eq_green`,
`ForcedOrbit.green_bound`, `ForcedOrbit.smooth_estimates`, `ForcedOrbit.smooth_link`,
`ForcedOrbitSecond.smooth_jac_lip`; regular perturbation of periodic solutions (Hale, *Ordinary
Differential Equations*, Ch. IV).

Results.
* `periodic_close` — periodic solutions with close right-hand sides are close.
* `coeff_eq_zero_of_norm_le` — vanishing coefficients of a power series that is `O(ε^{m+1})`.
* `jacobian_coeff_approx` — `Rₙ = Sₙ`, `n ≤ m`, from an approximate orbit of order `m + 2`.

Corrections.
None: an extension (every order of `SmoothAllOrders.jacobian_coeff_low`, given an approximate
orbit).

Family and connection conclusions.
None: static evidence on analytic periodically forced ODEs (variational matrix along the forced
orbit).
-/

noncomputable section
namespace powerlib.ParametricResonance.JacobianApprox

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open ForcedOrbit (green green_bound periodic_eq_green matX smB smN smJ smDx smA1 smooth_estimates
  smooth_link smN_rhs)
open BlockAveraging (expS physJ)
open Dynamics (exists_forall_le_of_eventually_nhdsGT_zero)

section Close

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Two periodic solutions with close right-hand sides are close.** If `I − e^{TA}` is
invertible, there is `C_L ≥ 0` (the bound of the periodic Green operator) such that for
`T`-periodic `y`, `y'` with `ẏ = A y + u`, `ẏ' = A y' + u'` (`u`, `u'` continuous, `T`-periodic) and
`‖u(t) − u'(t)‖ ≤ L ‖y(t) − y'(t)‖ + δ` with `C_L L ≤ 1/2`, `‖y(t) − y'(t)‖ ≤ 2 C_L δ`. -/
@[tmio T, powerlib_foundation] theorem periodic_close {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1) :
    ∃ CL, 0 ≤ CL ∧ ∀ (y y' u u' : ℝ → X → ℝ) (L δ : ℝ), Continuous u → Continuous u' →
      (∀ t, u (t + T) = u t) → (∀ t, u' (t + T) = u' t) → (∀ t, y (t + T) = y t) →
      (∀ t, y' (t + T) = y' t) → (∀ t, HasDerivAt y (A *ᵥ y t + u t) t) →
      (∀ t, HasDerivAt y' (A *ᵥ y' t + u' t) t) → 0 ≤ L → CL * L ≤ 1 / 2 →
      (∀ t, ‖u t - u' t‖ ≤ L * ‖y t - y' t‖ + δ) → ∀ t, ‖y t - y' t‖ ≤ 2 * CL * δ := by
  obtain ⟨CL, hCL0, hCL⟩ := green_bound A Minv hT.le
  refine ⟨CL, hCL0, fun y y' u u' L δ hu hu' hup hu'p hyp hy'p hy hy' hL0 hLc hb => ?_⟩
  set w : ℝ → X → ℝ := fun t => y t - y' t with hw
  have hwd : ∀ t, HasDerivAt w (A *ᵥ w t + (u t - u' t)) t := fun t =>
    ((hy t).sub (hy' t)).congr_deriv (by simp only [hw, Matrix.mulVec_sub]; abel)
  have hwp : ∀ t, w (t + T) = w t := fun t => by simp only [hw, hyp t, hy'p t]
  have hdc : Continuous fun s => u s - u' s := hu.sub hu'
  have hg : ∀ t, w t = green A Minv T (fun s => u s - u' s) t := fun t =>
    periodic_eq_green hL hR hdc (fun s => by simp only [hup s, hu'p s]) hwd hwp t
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hwd t).continuousAt
  obtain ⟨M, hM⟩ := Periodic.exists_bound_of_periodic hwc hwp hT
  have hbdd : BddAbove (range fun t => ‖w t‖) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩
  set W := ⨆ t, ‖w t‖ with hW
  have hwW : ∀ t, ‖w t‖ ≤ W := fun t => le_ciSup hbdd t
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hwW 0)
  have hub : ∀ s, ‖u s - u' s‖ ≤ L * W + δ := fun s =>
    (hb s).trans (by gcongr; exact hwW s)
  have hWle : W ≤ CL * (L * W + δ) := ciSup_le fun t => by
    rw [hg t]; exact hCL _ _ hdc hub t
  intro t
  have : W ≤ 2 * CL * δ := by nlinarith
  exact (hwW t).trans this

end Close

section Coeff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The first coefficients of a power series that is `O(ε^{m+1})` vanish**: if `‖aₙ‖ ≤ C rⁿ`
and `‖∑ₙ εⁿ aₙ‖ ≤ K ε^{m+1}` for `0 < ε ≤ ε₁`, then `a₀ = ⋯ = aₘ = 0`. -/
@[tmio T, powerlib_foundation] theorem coeff_eq_zero_of_norm_le {a : ℕ → V} {C r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ n, ‖a n‖ ≤ C * r ^ n) {m : ℕ} {K ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (h : ∀ ε, 0 < ε → ε ≤ ε₁ → ‖∑' n, ε ^ n • a n‖ ≤ K * ε ^ (m + 1)) :
    ∀ n ≤ m, a n = 0 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
  set ε₂ := min (min ε₁ 1) (1 / (2 * (r + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (lt_min hε₁ one_pos) (by positivity)
  have hε₂1 : ε₂ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂2 : ε₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂3 : ε₂ ≤ 1 / (2 * (r + 1)) := min_le_right _ _
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h ε₂ hε₂0 hε₂1)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  -- tails
  have hsm : ∀ ε, 0 < ε → ε ≤ ε₂ → ∀ k, Summable (fun n => ε ^ n • a (n + k)) ∧
      ‖∑' n, ε ^ n • a (n + k)‖ ≤ C * r ^ k * 2 := by
    intro ε h0 h1 k
    have hεr : ε * r ≤ 1 / 2 := by
      have h' := h1.trans hε₂3
      rw [le_div_iff₀ (by positivity)] at h'
      nlinarith
    have hb' : ∀ n, ‖ε ^ n • a (n + k)‖ ≤ C * r ^ k * (ε * r) ^ n := fun n => by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg h0.le]
      calc ε ^ n * ‖a (n + k)‖ ≤ ε ^ n * (C * r ^ (n + k)) :=
            mul_le_mul_of_nonneg_left (ha _) (by positivity)
        _ = C * r ^ k * (ε * r) ^ n := by ring
    have hgeo := (hasSum_geometric_of_lt_one (by positivity) (by linarith : ε * r < 1)).mul_left
      (C * r ^ k)
    have hs := Summable.of_norm_bounded hgeo.summable hb'
    refine ⟨hs, (hs.hasSum.norm_le_of_bounded hgeo hb').trans ?_⟩
    have h1' : 0 < 1 - ε * r := by linarith
    rw [mul_inv_le_iff₀ h1']
    nlinarith [mul_nonneg hC (pow_nonneg hr k)]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    refine SmoothAllOrders.eq_zero_of_norm_le_mul (K := K + C * r ^ (n + 1) * 2) hε₂0
      fun ε h0 h1 => ?_
    obtain ⟨hs0, -⟩ := hsm ε h0 h1 0
    obtain ⟨hsn, -⟩ := hsm ε h0 h1 n
    obtain ⟨-, hbn1⟩ := hsm ε h0 h1 (n + 1)
    simp only [add_zero] at hs0
    -- `∑ εᵏ aₖ = εⁿ (aₙ + ε ∑ εʲ aₙ₊₁₊ⱼ)`
    have e1 : ∑' k, ε ^ k • a k = ε ^ n • ∑' j, ε ^ j • a (j + n) := by
      rw [← hs0.sum_add_tsum_nat_add n]
      have hz : ∑ i ∈ Finset.range n, ε ^ i • a i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).le.trans hn), smul_zero]
      rw [hz, zero_add, ← tsum_const_smul'' (ε ^ n)]
      refine tsum_congr fun j => ?_
      rw [smul_smul, ← pow_add, add_comm j n, add_comm n j]
    have e2 : ∑' j, ε ^ j • a (j + n) = a n + ε • ∑' j, ε ^ j • a (j + (n + 1)) := by
      rw [hsn.tsum_eq_zero_add, pow_zero, one_smul, zero_add, ← tsum_const_smul'' ε]
      congr 1
      refine tsum_congr fun j => ?_
      rw [smul_smul, ← pow_succ', show j + 1 + n = j + (n + 1) by ring]
    have hbound := h ε h0 (h1.trans hε₂1)
    rw [e1, e2, norm_smul, norm_pow, Real.norm_of_nonneg h0.le] at hbound
    have hεn : 0 < ε ^ n := by positivity
    have hle : ‖a n + ε • ∑' j, ε ^ j • a (j + (n + 1))‖ ≤ K * ε := by
      have hpow : ε ^ (m + 1) = ε ^ n * ε ^ (m - n) * ε := by
        rw [← pow_add, ← pow_succ, Nat.add_sub_cancel' hn]
      rw [hpow] at hbound
      have hε1 : ε ≤ 1 := h1.trans hε₂2
      have hp : ε ^ (m - n) ≤ 1 := pow_le_one₀ h0.le hε1
      have h2 : K * (ε ^ n * ε ^ (m - n) * ε) ≤ ε ^ n * (K * ε) := by
        have := mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hK hεn.le) h0.le)
        nlinarith
      exact le_of_mul_le_mul_left (hbound.trans h2) hεn
    calc ‖a n‖ = ‖(a n + ε • ∑' j, ε ^ j • a (j + (n + 1))) -
          ε • ∑' j, ε ^ j • a (j + (n + 1))‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖a n + ε • ∑' j, ε ^ j • a (j + (n + 1))‖ +
          ‖ε • ∑' j, ε ^ j • a (j + (n + 1))‖ := norm_sub_le _ _
      _ ≤ K * ε + ε * (C * r ^ (n + 1) * 2) := by
          rw [norm_smul, Real.norm_of_nonneg h0.le]
          gcongr
      _ = (K + C * r ^ (n + 1) * 2) * ε := by ring

end Coeff

section Main

variable {X : Type*} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 4000000 in
/-- **The coefficients of the variational matrix along the forced orbit, read off an approximate
orbit.** Under the hypotheses of `SmoothAllOrders.jacobian_coeff_low` (an analytic field, the
power series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` of the variational matrix along the
small forced orbits), let `ya_ε` be `T`-periodic with `‖ya_ε‖ ≤ c₀ε`, solving the forced system up
to a continuous periodic residual `ρ_ε = O(ε^{m+3})`, and let the variational matrix along `ya_ε` be
`A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ₌₀ᵐ εⁿ Sₙ(t) + O(ε^{m+3})`. Then `Rₙ = Sₙ` for `n ≤ m`: the
forced orbit is within `O(ε^{m+3})` of `ya_ε` (`periodic_close`, the Lipschitz bound of the
nonlinear remainder), the variational matrices differ by `O(ε^{m+3})`
(`ForcedOrbitSecond.smooth_jac_lip`), and the first `m + 1` coefficients of a power series that is
`O(ε^{m+1})` vanish (`coeff_eq_zero_of_norm_le`). -/
@[tmio T, powerlib_foundation] theorem jacobian_coeff_approx {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    {R : ℕ → ℝ → Matrix X X ℝ} {C r : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t)
    (m : ℕ) {ya ρ : ℝ → ℝ → X → ℝ} {S : ℕ → ℝ → Matrix X X ℝ} {c₀ K₀ K₁ ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hyap : ∀ ε t, ya ε (t + 2 * Real.pi / ω) = ya ε t)
    (hρc : ∀ ε, Continuous (ρ ε)) (hρp : ∀ ε t, ρ ε (t + 2 * Real.pi / ω) = ρ ε t)
    (hya : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t, ‖ya ε t‖ ≤ c₀ * ε ∧ ‖ρ ε t‖ ≤ K₀ * ε ^ (m + 3) ∧
      HasDerivAt (ya ε) (F (q0.1 + ya ε t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ ya ε t) + ρ ε t) t)
    (hS : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t, ‖smJ F q0 Vh ω A0' ε t (ya ε t) -
      physJ (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑ n ∈ Finset.range (m + 1), ε ^ n • S n t) ω ε t‖ ≤ K₁ * ε ^ (m + 3)) :
    ∀ n ≤ m, R n = S n := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.contDiffAt
  obtain ⟨K, ρb, ε0s, -, KD, hK, hρb, hε0s, -, hKD, hNc, -, hNL, hDx, -, -⟩ :=
    smooth_estimates hF3 hF0 Vh ω A0'
  obtain ⟨hbc, hbp, hNp, -, -, -, -⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨r3, L3, hr3, hL3, hJL⟩ := ForcedOrbitSecond.smooth_jac_lip hF3 Vh ω A0'
  obtain ⟨c, hc, hex⟩ := SmoothAllOrders.analytic_orbit_ball hF hF0 Vh hω A0' hL hR
  obtain ⟨ε₂, hε₂, hex'⟩ := exists_forall_le_of_eventually_nhdsGT_zero hex
  obtain ⟨ε₃, hε₃, hJ⟩ :=
    exists_forall_le_of_eventually_nhdsGT_zero (nhdsWithin_le_nhds (hRJ c))
  obtain ⟨CL, hCL0, hclose⟩ := periodic_close hT hL hR
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hRb 0 0)
  have hc₀ : 0 ≤ c₀ := by
    have := (norm_nonneg _).trans (hya ε₀ hε₀ le_rfl 0).1
    exact nonneg_of_mul_nonneg_left this hε₀
  have hK₀ : 0 ≤ K₀ := by
    have := (norm_nonneg _).trans (hya ε₀ hε₀ le_rfl 0).2.1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set a := |Vh| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set s := c + c₀ + 1 with hs
  have hs0 : 0 < s := by positivity
  set ε₄ := min (min (min ε₀ ε0s) (min ε₂ ε₃)) (min (min 1 (ρb / s))
    (min (r3 / (s + a)) (1 / (2 * CL * K * s + 1)))) with hε₄
  have hε₄0 : 0 < ε₄ := lt_min (lt_min (lt_min hε₀ hε0s) (lt_min hε₂ hε₃))
    (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)))
  have hε₄a : ε₄ ≤ ε₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₄b : ε₄ ≤ ε0s := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄c : ε₄ ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄d : ε₄ ≤ ε₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₄e : ε₄ ≤ ρb / s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄f : ε₄ ≤ r3 / (s + a) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄g : ε₄ ≤ 1 / (2 * CL * K * s + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set K₂ := K₁ + (KD + L3 * r3) * (2 * CL * K₀) with hK₂
  -- the series of `R` minus the polynomial of `S` is `O(ε^{m+1})`
  have key : ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ t, ‖(∑' n, ε ^ n • R n t) -
      ∑ n ∈ Finset.range (m + 1), ε ^ n • S n t‖ ≤ K₂ * ε ^ (m + 1) := by
    intro ε h0 h1 t
    obtain ⟨y, hyp, hyb, hyd⟩ := hex' ε h0 (h1.trans hε₄c)
    have hsε : s * ε ≤ ρb := by
      have h := h1.trans hε₄e; rw [le_div_iff₀ hs0] at h; linarith
    have hyρ : ∀ t, ‖y t‖ ≤ ρb := fun t => (hyb t).trans (by nlinarith)
    have hyaρ : ∀ t, ‖ya ε t‖ ≤ ρb := fun t =>
      (hya ε h0 (h1.trans hε₄a) t).1.trans (by nlinarith)
    have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
    have hyad : ∀ t, HasDerivAt (ya ε) _ t := fun t => (hya ε h0 (h1.trans hε₄a) t).2.2
    have hyac : Continuous (ya ε) :=
      continuous_iff_continuousAt.2 fun t => (hyad t).continuousAt
    have hNcε := hNc ε h0.le (h1.trans hε₄b)
    have hu : Continuous fun t => ε • smB F q0 Vh ω t + smN F q0 Vh ω A0' ε t (y t) :=
      (hbc.const_smul ε).add (hNcε.comp_continuous (continuous_id.prodMk hyc) fun t =>
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (hyρ t)⟩)
    have hu' : Continuous fun t => ε • smB F q0 Vh ω t + smN F q0 Vh ω A0' ε t (ya ε t) +
        ρ ε t :=
      ((hbc.const_smul ε).add (hNcε.comp_continuous (continuous_id.prodMk hyac) fun t =>
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (hyaρ t)⟩)).add (hρc ε)
    have hL0 : 0 ≤ K * s * ε := by positivity
    have hLc : CL * (K * s * ε) ≤ 1 / 2 := by
      have h := h1.trans hε₄g
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [mul_nonneg (mul_nonneg hCL0 hK) hs0.le]
    have hw := hclose y (ya ε) _ _ (K * s * ε) (K₀ * ε ^ (m + 3)) hu hu'
      (fun t => by simp only [hbp t, hNp, hyp t])
      (fun t => by simp only [hbp t, hNp, hρp, hyap ε t])
      hyp (hyap ε) (fun t => (hyd t).congr_deriv (smN_rhs F q0 Vh ω A0' ε t (y t)).symm)
      (fun t => (hyad t).congr_deriv (by rw [← smN_rhs F q0 Vh ω A0' ε t (ya ε t)]; abel))
      hL0 hLc (fun t => by
        have e : ε • smB F q0 Vh ω t + smN F q0 Vh ω A0' ε t (y t) -
            (ε • smB F q0 Vh ω t + smN F q0 Vh ω A0' ε t (ya ε t) + ρ ε t) =
            (smN F q0 Vh ω A0' ε t (y t) - smN F q0 Vh ω A0' ε t (ya ε t)) - ρ ε t := by abel
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (hya ε h0 (h1.trans hε₄a) t).2.1)
        refine (hNL ε h0.le (h1.trans hε₄b) t _ _ (hyρ t) (hyaρ t)).trans ?_
        have h2 : ‖y t‖ + ‖ya ε t‖ + ε ≤ s * ε := by
          have := hyb t; have := (hya ε h0 (h1.trans hε₄a) t).1; rw [hs]; nlinarith
        have := mul_le_mul_of_nonneg_left h2 hK
        calc K * (‖y t‖ + ‖ya ε t‖ + ε) * ‖y t - ya ε t‖ ≤ K * (s * ε) * ‖y t - ya ε t‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = K * s * ε * ‖y t - ya ε t‖ := by ring)
    -- the variational matrices
    have hJd : ‖smJ F q0 Vh ω A0' ε t (y t) - smJ F q0 Vh ω A0' ε t (ya ε t)‖ ≤
        (KD + L3 * r3) * (2 * CL * (K₀ * ε ^ (m + 3))) := by
      have hm : ‖y t‖ + ‖ya ε t‖ + ε * a ≤ r3 := by
        have h := h1.trans hε₄f
        rw [le_div_iff₀ (by positivity)] at h
        have := hyb t; have := (hya ε h0 (h1.trans hε₄a) t).1; rw [hs] at h; nlinarith
      have h1' := hJL ε t (y t) (ya ε t) h0.le hm
      have h2' := hDx (y t - ya ε t)
      have e : smJ F q0 Vh ω A0' ε t (y t) - smJ F q0 Vh ω A0' ε t (ya ε t) =
          (smJ F q0 Vh ω A0' ε t (y t) - smJ F q0 Vh ω A0' ε t (ya ε t) -
            smDx F q0 (y t - ya ε t)) + smDx F q0 (y t - ya ε t) := by abel
      rw [e]
      have hw' := hw t
      have hnn := norm_nonneg (y t - ya ε t)
      calc _ ≤ L3 * (‖y t‖ + ‖ya ε t‖ + ε * a) * ‖y t - ya ε t‖ + KD * ‖y t - ya ε t‖ :=
            (norm_add_le _ _).trans (add_le_add h1' h2')
        _ ≤ L3 * r3 * ‖y t - ya ε t‖ + KD * ‖y t - ya ε t‖ := by gcongr
        _ = (KD + L3 * r3) * ‖y t - ya ε t‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw' (by positivity)
    have E := hJ ε h0 (h1.trans hε₄d) y hyp (fun t => by rw [abs_of_pos h0]; exact hyb t) hyd t
    have hSb := hS ε h0 (h1.trans hε₄a) t
    rw [E] at hJd
    have hsum : ‖physJ (matX F q0) A0' (smA1 F q0 Vh z) (fun ε t => ∑' n, ε ^ n • R n t) ω ε t -
        physJ (matX F q0) A0' (smA1 F q0 Vh z)
          (fun ε t => ∑ n ∈ Finset.range (m + 1), ε ^ n • S n t) ω ε t‖ ≤ K₂ * ε ^ (m + 3) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (smJ F q0 Vh ω A0' ε t (ya ε t)) _).trans ?_
      rw [hK₂]
      nlinarith [hJd, hSb]
    have e : physJ (matX F q0) A0' (smA1 F q0 Vh z) (fun ε t => ∑' n, ε ^ n • R n t) ω ε t -
        physJ (matX F q0) A0' (smA1 F q0 Vh z)
          (fun ε t => ∑ n ∈ Finset.range (m + 1), ε ^ n • S n t) ω ε t =
        ε ^ 2 • ((∑' n, ε ^ n • R n t) - ∑ n ∈ Finset.range (m + 1), ε ^ n • S n t) := by
      simp only [physJ, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity),
      show ε ^ (m + 3) = ε ^ 2 * ε ^ (m + 1) by ring] at hsum
    have h2 : 0 < ε ^ 2 := by positivity
    nlinarith
  -- the coefficients
  intro n hn
  funext t
  set M := ∑ k ∈ Finset.range (m + 1), ‖S k t‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set D : ℕ → Matrix X X ℝ := fun k => R k t - if k < m + 1 then S k t else 0 with hD
  have hr' : 0 ≤ max r 1 := le_max_of_le_right zero_le_one
  have hDb : ∀ k, ‖D k‖ ≤ (C + M) * max r 1 ^ k := fun k => by
    have h1 : C * r ^ k ≤ C * max r 1 ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_max_left _ _) k) hC0
    have h2 : 1 ≤ max r 1 ^ k := one_le_pow₀ (le_max_right _ _)
    have h3 : ‖(if k < m + 1 then S k t else 0 : Matrix X X ℝ)‖ ≤ M := by
      split_ifs with hk
      · exact Finset.single_le_sum (f := fun k => ‖S k t‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 hk)
      · simpa using hM0
    calc ‖D k‖ ≤ ‖R k t‖ + ‖(if k < m + 1 then S k t else 0 : Matrix X X ℝ)‖ :=
          norm_sub_le _ _
      _ ≤ C * r ^ k + M := add_le_add (hRb k t) h3
      _ ≤ C * max r 1 ^ k + M * max r 1 ^ k := add_le_add h1 (by nlinarith)
      _ = (C + M) * max r 1 ^ k := by ring
  set ε₅ := min ε₄ (1 / (2 * (r + 1))) with hε₅
  have hε₅0 : 0 < ε₅ := lt_min hε₄0 (by positivity)
  have hD0 := coeff_eq_zero_of_norm_le hr' hDb (m := m) (K := K₂) hε₅0 fun ε h0 h1 => by
    have hεr : ε * r < 1 := by
      have h' := h1.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h'
      nlinarith
    have hRs : Summable fun k => ε ^ k • R k t :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hεr).mul_left C)
        fun k => by
          rw [norm_smul, norm_pow, Real.norm_of_nonneg h0.le]
          calc ε ^ k * ‖R k t‖ ≤ ε ^ k * (C * r ^ k) :=
                mul_le_mul_of_nonneg_left (hRb k t) (by positivity)
            _ = C * (ε * r) ^ k := by ring
    have hSs : ∑' k, ε ^ k • (if k < m + 1 then S k t else 0 : Matrix X X ℝ) =
        ∑ k ∈ Finset.range (m + 1), ε ^ k • S k t := by
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk => by
        rw [ite_eq_right (by simpa using hk), smul_zero]]
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_range.1 hk)]
    have hSsum : Summable fun k => ε ^ k • (if k < m + 1 then S k t else 0 : Matrix X X ℝ) :=
      summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk => by
        rw [ite_eq_right (by simpa using hk), smul_zero]
    have e : ∑' k, ε ^ k • D k = (∑' k, ε ^ k • R k t) -
        ∑ k ∈ Finset.range (m + 1), ε ^ k • S k t := by
      rw [← hSs, ← hRs.tsum_sub hSsum]
      exact tsum_congr fun k => by simp only [hD, smul_sub]
    show ‖∑' k, ε ^ k • D k‖ ≤ _
    rw [e]
    exact key ε h0 (h1.trans (min_le_left _ _)) t
  have := hD0 n hn
  simp only [hD, ite_eq_left (Nat.lt_succ_of_le hn)] at this
  exact sub_eq_zero.1 this

end Main

end powerlib.ParametricResonance.JacobianApprox
