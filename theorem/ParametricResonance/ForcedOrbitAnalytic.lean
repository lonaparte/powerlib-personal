import theorem.ParametricResonance.SmoothForcedOrbit

/-! # The forced orbit of an analytic field is analytic in `ε`

`SeriesAllOrders.orbit_all_orders` decides the forced orbit on the first-order boundary at every
order when the variational matrix along the orbit is a power series `A + ε A₁(t) + ε² ∑ₙ εⁿ Rₙ(t)`
with `‖Rₙ(t)‖ ≤ C rⁿ`. This file proves that hypothesis for every analytic field. For
`F : ℝ^X × ℝ → ℝ^X` analytic at an equilibrium `q₀ = (x₀, w₀)`, the drive `w₀ + ε V̂ cos ωt` and the
state perturbation `ε A₀'`, the forced orbit `y_ε` of `ẏ = F(x₀ + y, w₀ + ε V̂ cos ωt) + ε A₀' y` is
an analytic function of `ε` with values in the Banach space `ℝ →ᵇ ℝ^X` of bounded continuous
functions, by the analytic implicit function theorem applied to
`Φ(ε, y) = y − G(F̂(ε, y) + ε A₀' y − A y)`.

* Superposition operators (`liftML`, `liftSeries`, `radius_liftSeries`, `liftSeries_sum_apply`,
  `analyticAt_liftSeries_sum`, `hasFDerivAt_liftSeries_sum`): if `f` has the power series `p` at
  `x`, the pointwise lift of `p` to bounded continuous functions converges at least where `p`
  does (`‖liftML m‖ ≤ ‖m‖`), its sum at `u` (`‖u‖ < r`) is `t ↦ f(x + u(t))`, and it is analytic
  at `0` with derivative `v ↦ (t ↦ f'(x) v(t))`.
* The periodic Green operator on bounded continuous functions (`continuous_green`, `green_shift`,
  `greenConst`, `greenCLM`): `G h(t) = M ∫_{t−T}^{t} e^{(t−s)A} h(s) ds` (`ForcedOrbit.green`,
  `M = (I − e^{TA})⁻¹`) is continuous for every continuous `h`, commutes with the shift by `T`
  and is a continuous linear map with the bound of `ForcedOrbit.green_bound`.
* The implicit equation (`driveBCF`, `embedCLM`, `mulBCF`, `orbitEq`, `orbitEq_apply`,
  `contDiffAt_orbitEq`, `orbitEq_zero`, `hasFDerivAt_orbitEq_snd`, `hasFDerivAt_orbitEq_fst`):
  `Φ` is analytic at `(0, 0)` (composition of the analytic superposition operator with continuous
  linear maps), `Φ(0, 0) = 0`, `∂_yΦ(0, 0) = I` (the derivative of `F̂` in `y` is `A`, which the
  term `−A y` cancels) and `∂_εΦ(0, 0) = −G(V̂ cos(ω·) ∂_wF(q₀))`.
* The orbit (`analytic_orbit`): Mathlib's `ContDiffAt.implicitFunction` with `n = ω` gives
  `ψ : ℝ → (ℝ →ᵇ ℝ^X)` analytic at `0`, `ψ(0) = 0`, `Φ(ε, ψ(ε)) = 0`. The fixed point is
  `T`-periodic because `Φ` commutes with the shift by `T = 2π/ω` and the implicit function is
  locally unique (`shiftCLM`); it solves the forced system (`ForcedOrbit.green_hasDerivAt`); for
  every `c` and small `ε` it is the only `T`-periodic solution with `‖y‖ ≤ c|ε|`
  (`ForcedOrbit.periodic_eq_green`), hence the orbit of `ForcedOrbit.forced_orbit`; and
  `∂_εψ(0)` is the first-order response `y_p`.
* The variational matrix (`toMatrixCLM`, `precompInl`, `analyticAt_matX`, `fderiv_matX_apply`,
  `jacobian_series`): `ε ↦ ∂ₓF(x₀ + ψ(ε)(·), w₀ + ε V̂ cos ω·) + ε A₀'` is analytic into
  `ℝ →ᵇ ℝ^{X×X}` (superposition operator of the analytic `∂ₓF`); its Taylor coefficients
  `Jₙ` satisfy `‖Jₙ‖ ≤ C s⁻ⁿ`, `J₀ = A`, and `J₁ = D_x(∂ₓF)(q₀) y_p + V̂ cos(ωt) D_w(∂ₓF)(q₀) + A₀'
  = A₀' + Re{A₁ e^{jωt}}` (`ForcedOrbit.smooth_link`); with `Rₙ = Jₙ₊₂` the variational matrix
  along every small forced orbit is `BlockAveraging.physJR A A₀' A₁ (∑ₙ εⁿ Rₙ)`, the hypothesis
  of `SeriesAllOrders.orbit_all_orders`.

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`, sup norms; matrices with the operator `L∞` norm)
  analytic at `q₀` (`AnalyticAt ℝ F q₀`: every polynomial field, every field built from
  `exp`, `sin`, `cos`, rational functions without poles at `q₀`), `F(q₀) = 0`, scalar input
  `w₀ + ε V̂ cos ωt`, `ω > 0`, `T = 2π/ω`, state perturbation `ε A₀'`; `I − e^{TA}` invertible
  (`A = ∂ₓF(q₀)` without eigenvalues in `(2πj/T)ℤ`; on the first-order boundary it follows from the
  modal coordinates, `ForcedOrbitFloquet.exists_minv_of_modal`).
* The statements hold for `ε` in a neighbourhood of `0` (both signs); radii are not explicit.
  For merely smooth fields the orbit need not be analytic and the Taylor coefficients need not
  decide (`CriticalBranch.smooth_flat_counterexample`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ForcedOrbitAllOrders.lean` (Scope: "That a
polynomial or analytic field with cosine forcing has an analytic forced orbit (analytic implicit
function theorem on periodic functions) … is not derived here"); analytic dependence of periodic
solutions on parameters (Hale, *Ordinary Differential Equations*, Ch. IV; Chow–Hale, *Methods of
Bifurcation Theory*, Ch. 2, the Lyapunov–Schmidt method on spaces of periodic functions);
superposition operators on spaces of bounded continuous functions; Mathlib
`ContDiffAt.implicitFunction`, `ContDiffAt.contDiffAt_implicitFunction`,
`ContDiffAt.eventually_apply_eq_iff_implicitFunction`,
`ContDiffAt.hasStrictFDerivAt_implicitFunction`, `FormalMultilinearSeries.hasFPowerSeriesOnBall`,
`HasFPowerSeriesAt.hasFDerivAt`, `AnalyticAt.fderiv`; `ForcedOrbit.green`,
`ForcedOrbit.green_bound`, `ForcedOrbit.periodic_eq_green`, `ForcedOrbit.smooth_link`.

Results.
* `apply_update_eval`, `norm_eval_le`, `liftML`, `liftML_apply`, `norm_liftML_le`, `liftSeries`,
  `radius_liftSeries`, `edist_coe_le`, `liftSeries_sum_apply`, `analyticAt_liftSeries_sum`,
  `hasFDerivAt_liftSeries_sum` — analytic superposition operators.
* `hasDerivAt_window`, `continuous_green`, `green_shift`, `greenConst`, `greenConst_nonneg`,
  `norm_green_le`, `greenCLM`, `greenCLM_apply` — the Green operator on `ℝ →ᵇ ℝ^X`.
* `norm_drive_le`, `driveBCF`, `embedCLM`, `embedCLM_apply`, `embedCLM_zero`, `mulBCF`,
  `mulBCF_apply`, `orbitEq`, `orbitRhs_apply`, `orbitEq_apply`, `contDiffAt_orbitEq`,
  `orbitEq_zero`, `hasFDerivAt_orbitEq_snd`, `hasFDerivAt_orbitEq_fst`, `drive_deriv_apply`,
  `shiftCLM`, `shiftCLM_apply`, `cos_shift` — the implicit equation.
* `analytic_orbit` — the forced orbit is analytic in `ε`, periodic, unique, with first-order
  coefficient `y_p`.
* `toMatrixCLM`, `precompInl`, `jacX_eq`, `matX_eq`, `analyticAt_matX`, `fderiv_matX_apply`,
  `jacobian_series` — the variational matrix along the orbit is a power series in `ε`.

Corrections.
None: an extension (the analyticity hypothesis of `SeriesAllOrders.orbit_all_orders`, discharged
for analytic fields).

Family and connection conclusions.
None: static evidence on analytic periodically forced ODEs (forced orbit and variational matrix).
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitAnalytic

open Matrix Set Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal Matrix.Norms.Operator
open ForcedOrbit (green green_eq green_add green_smul green_bound green_hasDerivAt green_periodic
  periodic_eq_green mulVecCLM mulVecCLM_apply matX matX_mulVec smB smJ jacX smDx smM1 smDu smA1
  harm smooth_link continuous_expS_neg_mulVec)
open BlockAveraging (expS)

/-! ## Superposition operators of analytic maps on bounded continuous functions -/

section Superposition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {α : Type*} [TopologicalSpace α]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

omit [NormedSpace 𝕜 E] in
@[tmio T, powerlib_foundation] theorem apply_update_eval {ι : Type*} [DecidableEq ι]
    (u : ι → α →ᵇ E) (i : ι) (x : α →ᵇ E) (t : α) :
    (fun j => Function.update u i x j t) = Function.update (fun j => u j t) i (x t) :=
  funext fun j => Function.apply_update (fun _ (v : α →ᵇ E) => v t) u i x j

/-- `‖m(u₁(t), …, uₙ(t))‖ ≤ ‖m‖ ∏ ‖uᵢ‖`. -/
@[tmio T, powerlib_foundation] theorem norm_eval_le {n : ℕ}
    (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) G) (u : Fin n → α →ᵇ E) (t : α) :
    ‖m (fun i => u i t)‖ ≤ ‖m‖ * ∏ i, ‖u i‖ :=
  (m.le_opNorm _).trans (by gcongr with i; exact norm_coe_le_norm (u i) t)

/-- The pointwise lift of a continuous multilinear map to bounded continuous functions:
`(u₁, …, uₙ) ↦ (t ↦ m(u₁(t), …, uₙ(t)))`. -/
def liftML {n : ℕ} (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) G) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n => α →ᵇ E) (α →ᵇ G) :=
  MultilinearMap.mkContinuous
    { toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => m (fun i => u i t)) (m.cont.comp (continuous_pi fun i => (u i).continuous))
        (‖m‖ * ∏ i, ‖u i‖) (norm_eval_le m u)
      map_update_add' := fun u i x y => by
        ext t
        simp only [coe_ofNormedAddCommGroup, coe_add, Pi.add_apply]
        rw [apply_update_eval, apply_update_eval, apply_update_eval]
        exact m.map_update_add _ i (x t) (y t)
      map_update_smul' := fun u i c x => by
        ext t
        simp only [coe_ofNormedAddCommGroup, coe_smul]
        rw [apply_update_eval, apply_update_eval]
        exact m.map_update_smul _ i c (x t) }
    ‖m‖ (fun u => norm_ofNormedAddCommGroup_le _ (by positivity) (norm_eval_le m u))

@[tmio T, powerlib_foundation] theorem liftML_apply {n : ℕ}
    (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) G) (u : Fin n → α →ᵇ E) (t : α) :
    liftML m u t = m (fun i => u i t) := rfl

@[tmio T, powerlib_foundation] theorem norm_liftML_le {n : ℕ}
    (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) G) :
    ‖(liftML m : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => α →ᵇ E) (α →ᵇ G))‖ ≤ ‖m‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The pointwise lift of a formal multilinear series. -/
def liftSeries (p : FormalMultilinearSeries 𝕜 E G) :
    FormalMultilinearSeries 𝕜 (α →ᵇ E) (α →ᵇ G) := fun n => liftML (p n)

/-- The lifted series converges at least where the series does. -/
@[tmio T, powerlib_foundation] theorem radius_liftSeries (p : FormalMultilinearSeries 𝕜 E G) :
    p.radius ≤ (liftSeries p : FormalMultilinearSeries 𝕜 (α →ᵇ E) (α →ᵇ G)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  exact (liftSeries p).le_radius_of_bound C fun n =>
    (mul_le_mul_of_nonneg_right (norm_liftML_le (p n)) (by positivity)).trans (hC n)

omit [NormedSpace 𝕜 E] in
@[tmio T, powerlib_foundation] theorem edist_coe_le {u : α →ᵇ E} (t : α) :
    edist (u t) 0 ≤ edist u 0 := by
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (by simpa using dist_coe_le_dist (f := u) (g := 0) t)

variable [CompleteSpace G]

/-- **The superposition operator.** If `f` has the power series `p` on the ball of radius `r`
about `x`, the sum of the lifted series at `u` (`‖u‖ < r`) is `t ↦ f(x + u(t))`. -/
@[tmio T, powerlib_foundation] theorem liftSeries_sum_apply {f : E → G}
    {p : FormalMultilinearSeries 𝕜 E G} {x : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x r)
    {u : α →ᵇ E} (hu : u ∈ Metric.eball 0 r) (t : α) :
    (liftSeries p).sum u t = f (x + u t) := by
  have hu' : u ∈ Metric.eball (0 : α →ᵇ E) (liftSeries p).radius :=
    Metric.eball_subset_eball (hf.r_le.trans (radius_liftSeries (α := α) p)) hu
  have h1 := ((liftSeries p).hasSum hu').map (evalCLM 𝕜 t) (evalCLM 𝕜 t).continuous
  have h2 := hf.hasSum (y := u t) (Metric.mem_eball.2 ((edist_coe_le t).trans_lt
    (Metric.mem_eball.1 hu)))
  exact h1.unique h2

/-- The superposition operator of an analytic map is analytic at `0`. -/
@[tmio T, powerlib_foundation] theorem analyticAt_liftSeries_sum {f : E → G}
    {p : FormalMultilinearSeries 𝕜 E G} {x : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x r) :
    AnalyticAt 𝕜 (liftSeries p : FormalMultilinearSeries 𝕜 (α →ᵇ E) (α →ᵇ G)).sum 0 :=
  ((liftSeries p).hasFPowerSeriesOnBall
    (hf.r_pos.trans_le (hf.r_le.trans (radius_liftSeries (α := α) p)))).analyticAt

/-- Its derivative at `0` is the pointwise derivative: `v ↦ (t ↦ f'(x) v(t))`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_liftSeries_sum {f : E → G}
    {p : FormalMultilinearSeries 𝕜 E G} {x : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x r) :
    HasFDerivAt (liftSeries p : FormalMultilinearSeries 𝕜 (α →ᵇ E) (α →ᵇ G)).sum
      ((fderiv 𝕜 f x).compLeftContinuousBounded α) 0 := by
  have h := ((liftSeries p).hasFPowerSeriesOnBall
    (hf.r_pos.trans_le (hf.r_le.trans
      (radius_liftSeries (α := α) p)))).hasFPowerSeriesAt.hasFDerivAt
  refine h.congr_fderiv ?_
  ext v t
  rw [hf.hasFPowerSeriesAt.fderiv_eq]
  simp only [continuousMultilinearCurryFin1_apply, liftSeries, liftML_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply]
  congr 1

end Superposition

/-! ## The periodic Green operator on bounded continuous functions -/

section Green

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem hasDerivAt_window {g : ℝ → X → ℝ} (hg : Continuous g)
    (T t : ℝ) : HasDerivAt (fun t => ∫ s in (t - T)..t, g s) (g t - g (t - T)) t := by
  have hIeq : (fun t => ∫ s in (t - T)..t, g s) =
      fun t => (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..(t - T), g s := by
    funext t
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
  rw [hIeq]
  have h1 := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => t - T) 1 t := by
    simpa using (hasDerivAt_id t).sub_const T
  have h2 := (hg.integral_hasStrictDerivAt 0 (t - T)).hasDerivAt.scomp t hl
  have h3 := h1.sub h2
  simp only [one_smul] at h3
  exact h3

/-- `G h` is continuous for every continuous `h` (periodic or not). -/
@[tmio T, powerlib_foundation] theorem continuous_green (A Minv : Matrix X X ℝ) (T : ℝ)
    {h : ℝ → X → ℝ} (hh : Continuous h) : Continuous (green A Minv T h) := by
  have hI : Continuous (fun t => ∫ s in (t - T)..t, expS A (-s) *ᵥ h s) :=
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_window (continuous_expS_neg_mulVec A hh) T t).continuousAt
  unfold green
  exact continuous_const.matrix_mulVec ((BlockAveraging.continuous_expS A).matrix_mulVec hI)

/-- `G` commutes with the shift by a period: `(G h)(t + T) = G(h(· + T))(t)`. -/
@[tmio T, powerlib_foundation] theorem green_shift (A Minv : Matrix X X ℝ) (T : ℝ)
    {h : ℝ → X → ℝ} (hh : Continuous h) (t : ℝ) :
    green A Minv T h (t + T) = green A Minv T (fun s => h (s + T)) t := by
  have hh' : Continuous (fun s => h (s + T)) := hh.comp (continuous_id.add continuous_const)
  rw [green_eq A Minv T hh, green_eq A Minv T hh']
  congr 1
  have e := intervalIntegral.integral_comp_add_right
    (fun s => expS A (t + T - s) *ᵥ h s) T (a := t - T) (b := t)
  rw [show t + T - T = t - T + T by ring, ← e]
  congr 1
  funext s
  congr 2
  ring

/-- A bound `C_L` of the Green operator (`ForcedOrbit.green_bound`). -/
def greenConst (A Minv : Matrix X X ℝ) {T : ℝ} (hT : 0 ≤ T) : ℝ := (green_bound A Minv hT).choose

@[tmio T, powerlib_foundation] theorem greenConst_nonneg (A Minv : Matrix X X ℝ) {T : ℝ}
    (hT : 0 ≤ T) : 0 ≤ greenConst A Minv hT := (green_bound A Minv hT).choose_spec.1

@[tmio T, powerlib_foundation] theorem norm_green_le (A Minv : Matrix X X ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h : ℝ →ᵇ (X → ℝ)) (t : ℝ) :
    ‖green A Minv T h t‖ ≤ greenConst A Minv hT * ‖h‖ :=
  (green_bound A Minv hT).choose_spec.2 h ‖h‖ h.continuous (fun s => norm_coe_le_norm h s) t

/-- **The periodic Green operator `G` as a continuous linear map** on the Banach space of bounded
continuous functions `ℝ → ℝ^X` (`T ≥ 0`; `Minv` any matrix). -/
def greenCLM (A Minv : Matrix X X ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (ℝ →ᵇ (X → ℝ)) →L[ℝ] (ℝ →ᵇ (X → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun h => BoundedContinuousFunction.ofNormedAddCommGroup (green A Minv T h)
        (continuous_green A Minv T h.continuous) (greenConst A Minv hT * ‖h‖)
        (norm_green_le A Minv hT h)
      map_add' := fun h1 h2 => BoundedContinuousFunction.ext fun t => by
        simp only [coe_ofNormedAddCommGroup, coe_add, Pi.add_apply]
        exact green_add A Minv T h1.continuous h2.continuous t
      map_smul' := fun c h => BoundedContinuousFunction.ext fun t => by
        simp only [coe_ofNormedAddCommGroup, coe_smul, RingHom.id_apply]
        exact green_smul A Minv T c h.continuous t }
    (greenConst A Minv hT)
    (fun h => norm_ofNormedAddCommGroup_le _
      (mul_nonneg (greenConst_nonneg A Minv hT) (norm_nonneg _)) (norm_green_le A Minv hT h))

@[tmio T, powerlib_foundation] theorem greenCLM_apply (A Minv : Matrix X X ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h : ℝ →ᵇ (X → ℝ)) (t : ℝ) : greenCLM A Minv hT h t = green A Minv T h t := by
  simp [greenCLM]

end Green

/-! ## The implicit equation of the forced orbit -/

section Orbit

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem norm_drive_le (Vh ω t : ℝ) :
    ‖(((0 : X → ℝ), Vh * Real.cos (ω * t)) : (X → ℝ) × ℝ)‖ ≤ |Vh| := by
  rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul]
  exact max_le (abs_nonneg _) (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

/-- The drive `t ↦ (0, V̂ cos ωt)` as a bounded continuous function. -/
def driveBCF (Vh ω : ℝ) : ℝ →ᵇ ((X → ℝ) × ℝ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (((0 : X → ℝ), Vh * Real.cos (ω * t)) : (X → ℝ) × ℝ)) (by fun_prop) |Vh|
    (norm_drive_le Vh ω)

/-- The state and the input: `(ε, y) ↦ (t ↦ (y(t), ε V̂ cos ωt))`, a continuous linear map. -/
def embedCLM (Vh ω : ℝ) : ℝ × (ℝ →ᵇ (X → ℝ)) →L[ℝ] (ℝ →ᵇ ((X → ℝ) × ℝ)) :=
  ((ContinuousLinearMap.inl ℝ (X → ℝ) ℝ).compLeftContinuousBounded ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ (X → ℝ))) +
    (ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ (X → ℝ))).smulRight (driveBCF Vh ω)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem embedCLM_apply (Vh ω : ℝ) (q : ℝ × (ℝ →ᵇ (X → ℝ)))
    (t : ℝ) : embedCLM Vh ω q t = (q.2 t, q.1 * (Vh * Real.cos (ω * t))) := by
  simp [embedCLM, driveBCF]

/-- Multiplication by a constant matrix on bounded continuous functions. -/
def mulBCF (M : Matrix X X ℝ) : (ℝ →ᵇ (X → ℝ)) →L[ℝ] (ℝ →ᵇ (X → ℝ)) :=
  (mulVecCLM M).compLeftContinuousBounded ℝ

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem mulBCF_apply (M : Matrix X X ℝ) (y : ℝ →ᵇ (X → ℝ))
    (t : ℝ) : mulBCF M y t = M *ᵥ y t := rfl

/-- **The implicit equation of the forced orbit** of `ẏ = F(x₀ + y, w₀ + ε V̂ cos ωt) + ε A₀' y`
(`p` a power series of `F` at `q₀ = (x₀, w₀)`, `A` its state matrix):
`Φ(ε, y) = y − G(F̂(ε, y) + ε A₀' y − A y)`, `F̂(ε, y)(t) = F(x₀ + y(t), w₀ + ε V̂ cos ωt)` the
superposition operator, `G` the periodic Green operator of `ẏ = A y + h`. -/
def orbitEq (p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)) (A A0' Minv : Matrix X X ℝ)
    {T : ℝ} (hT : 0 ≤ T) (Vh ω : ℝ) : ℝ × (ℝ →ᵇ (X → ℝ)) → (ℝ →ᵇ (X → ℝ)) := fun q =>
  q.2 - greenCLM A Minv hT ((liftSeries p).sum (embedCLM Vh ω q) + q.1 • mulBCF A0' q.2 -
    mulBCF A q.2)

omit [DecidableEq X] in
/-- The forcing of the implicit equation in the ball, pointwise. -/
@[tmio T, powerlib_foundation] theorem orbitRhs_apply {F : (X → ℝ) × ℝ → X → ℝ}
    {p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)} {q0 : (X → ℝ) × ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p q0 r) (A A0' : Matrix X X ℝ) (Vh ω : ℝ)
    {q : ℝ × (ℝ →ᵇ (X → ℝ))} (hq : embedCLM Vh ω q ∈ Metric.eball 0 r) :
    ⇑((liftSeries p).sum (embedCLM Vh ω q) + q.1 • mulBCF A0' q.2 - mulBCF A q.2) =
      fun s => F (q0.1 + q.2 s, q0.2 + q.1 * (Vh * Real.cos (ω * s))) +
        q.1 • (A0' *ᵥ q.2 s) - A *ᵥ q.2 s := by
  funext s
  simp only [coe_sub, coe_add, coe_smul, Pi.sub_apply, Pi.add_apply, mulBCF_apply]
  rw [liftSeries_sum_apply hp hq, embedCLM_apply]
  rfl

@[tmio T, powerlib_foundation] theorem orbitEq_apply {F : (X → ℝ) × ℝ → X → ℝ}
    {p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)} {q0 : (X → ℝ) × ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p q0 r) (A A0' Minv : Matrix X X ℝ) {T : ℝ} (hT : 0 ≤ T)
    (Vh ω : ℝ) {q : ℝ × (ℝ →ᵇ (X → ℝ))} (hq : embedCLM Vh ω q ∈ Metric.eball 0 r) (t : ℝ) :
    orbitEq p A A0' Minv hT Vh ω q t = q.2 t - green A Minv T
      (fun s => F (q0.1 + q.2 s, q0.2 + q.1 * (Vh * Real.cos (ω * s))) +
        q.1 • (A0' *ᵥ q.2 s) - A *ᵥ q.2 s) t := by
  rw [orbitEq, coe_sub, Pi.sub_apply, greenCLM_apply, orbitRhs_apply hp A A0' Vh ω hq]

/-- The implicit equation is analytic at `(0, 0)`. -/
@[tmio T, powerlib_foundation] theorem contDiffAt_orbitEq {F : (X → ℝ) × ℝ → X → ℝ}
    {p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)} {q0 : (X → ℝ) × ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p q0 r) (A A0' Minv : Matrix X X ℝ) {T : ℝ} (hT : 0 ≤ T)
    (Vh ω : ℝ) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (orbitEq p A A0' Minv hT Vh ω) (0, 0) := by
  have h0 : embedCLM (X := X) Vh ω (0, 0) = 0 := by
    rw [← Prod.zero_eq_mk, map_zero]
  have hS : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (liftSeries p).sum (embedCLM (X := X) Vh ω (0, 0)) := by
    rw [h0]; exact (analyticAt_liftSeries_sum hp).contDiffAt
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun q : ℝ × (ℝ →ᵇ (X → ℝ)) => (liftSeries p).sum (embedCLM Vh ω q)) (0, 0) :=
    hS.comp (0, 0) ((embedCLM (X := X) Vh ω).contDiff (n := (⊤ : WithTop ℕ∞))).contDiffAt
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun q : ℝ × (ℝ →ᵇ (X → ℝ)) => q.1 • mulBCF A0' q.2) (0, 0) :=
    contDiffAt_fst.smul ((mulBCF A0').contDiff.contDiffAt.comp _ contDiffAt_snd)
  have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun q : ℝ × (ℝ →ᵇ (X → ℝ)) => mulBCF A q.2) (0, 0) :=
    (mulBCF A).contDiff.contDiffAt.comp _ contDiffAt_snd
  exact contDiffAt_snd.sub ((greenCLM A Minv hT).contDiff.contDiffAt.comp _ ((h1.add h2).sub h3))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem embedCLM_zero (Vh ω : ℝ) :
    embedCLM (X := X) Vh ω (0, 0) = 0 := by
  rw [← Prod.zero_eq_mk, map_zero]

/-- At `(0, 0)` the implicit equation vanishes (`F(q₀) = 0`). -/
@[tmio T, powerlib_foundation] theorem orbitEq_zero {F : (X → ℝ) × ℝ → X → ℝ}
    {p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)} {q0 : (X → ℝ) × ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p q0 r) (hF0 : F q0 = 0) (A A0' Minv : Matrix X X ℝ) {T : ℝ}
    (hT : 0 ≤ T) (Vh ω : ℝ) : orbitEq p A A0' Minv hT Vh ω (0, 0) = 0 := by
  have hS : (liftSeries p).sum (0 : ℝ →ᵇ ((X → ℝ) × ℝ)) = 0 := by
    refine BoundedContinuousFunction.ext fun t => ?_
    rw [liftSeries_sum_apply hp (Metric.mem_eball_self hp.r_pos)]
    simpa using hF0
  rw [orbitEq, embedCLM_zero, hS]
  have h0 : (0 : ℝ) • (0 : ℝ →ᵇ (X → ℝ)) = 0 := zero_smul ℝ (0 : ℝ →ᵇ (X → ℝ))
  simp only [map_zero, h0, zero_add, sub_zero]

/-- **The partial derivative in `y` of the implicit equation at `(0, 0)` is the identity**: the
derivative of the superposition operator is `v ↦ ∂ₓF(q₀) v = A v`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_orbitEq_snd {F : (X → ℝ) × ℝ → X → ℝ}
    {p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)} {q0 : (X → ℝ) × ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p q0 r) (A0' Minv : Matrix X X ℝ) {T : ℝ} (hT : 0 ≤ T)
    (Vh ω : ℝ) :
    HasFDerivAt (fun y => orbitEq p (matX F q0) A0' Minv hT Vh ω (0, y))
      (ContinuousLinearMap.id ℝ (ℝ →ᵇ (X → ℝ))) 0 := by
  have e : (fun y => orbitEq p (matX F q0) A0' Minv hT Vh ω (0, y)) = fun y =>
      y - greenCLM (matX F q0) Minv hT ((liftSeries p).sum (embedCLM Vh ω (0, y)) -
        mulBCF (matX F q0) y) := by
    funext y
    have h0 : (0 : ℝ) • mulBCF A0' y = 0 := zero_smul ℝ (mulBCF A0' y)
    simp only [orbitEq, h0, add_zero]
  rw [e]
  have hS := hasFDerivAt_liftSeries_sum (α := ℝ) hp
  rw [← embedCLM_zero (X := X) Vh ω] at hS
  have hι : HasFDerivAt (fun y : ℝ →ᵇ (X → ℝ) => embedCLM Vh ω ((0 : ℝ), y))
      ((embedCLM Vh ω).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ →ᵇ (X → ℝ)))) 0 :=
    (embedCLM (X := X) Vh ω).hasFDerivAt.comp (0 : ℝ →ᵇ (X → ℝ))
      (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ →ᵇ (X → ℝ)))
  have hc := hS.comp (0 : ℝ →ᵇ (X → ℝ)) hι
  have hd := (hasFDerivAt_id (0 : ℝ →ᵇ (X → ℝ))).sub
    ((greenCLM (matX F q0) Minv hT).hasFDerivAt.comp 0 (hc.sub (mulBCF (matX F q0)).hasFDerivAt))
  refine hd.congr_fderiv ?_
  have hz : ((fderiv ℝ F q0).compLeftContinuousBounded ℝ).comp ((embedCLM Vh ω).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ →ᵇ (X → ℝ)))) - mulBCF (matX F q0) = 0 := by
    refine ContinuousLinearMap.ext fun v => BoundedContinuousFunction.ext fun t => ?_
    simp [embedCLM_apply, mulBCF_apply, matX_mulVec]
  rw [hz, ContinuousLinearMap.comp_zero, sub_zero]

/-- The partial derivative in `ε` at `(0, 0)`: `−G(t ↦ ∂_wF(q₀) V̂ cos ωt)`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_orbitEq_fst {F : (X → ℝ) × ℝ → X → ℝ}
    {p : FormalMultilinearSeries ℝ ((X → ℝ) × ℝ) (X → ℝ)} {q0 : (X → ℝ) × ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p q0 r) (A A0' Minv : Matrix X X ℝ) {T : ℝ} (hT : 0 ≤ T)
    (Vh ω : ℝ) :
    HasFDerivAt (fun ε : ℝ => orbitEq p A A0' Minv hT Vh ω (ε, 0))
      (-((greenCLM A Minv hT).comp (((fderiv ℝ F q0).compLeftContinuousBounded ℝ).comp
        ((embedCLM Vh ω).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ →ᵇ (X → ℝ))))))) 0 := by
  have e : (fun ε : ℝ => orbitEq p A A0' Minv hT Vh ω (ε, 0)) = fun ε =>
      -greenCLM A Minv hT ((liftSeries p).sum (embedCLM Vh ω (ε, 0))) := by
    funext ε
    have h0 : ε • (0 : ℝ →ᵇ (X → ℝ)) = 0 := smul_zero (A := ℝ →ᵇ (X → ℝ)) ε
    simp only [orbitEq, map_zero, h0, add_zero, sub_zero, zero_sub]
  rw [e]
  have hS := hasFDerivAt_liftSeries_sum (α := ℝ) hp
  rw [← embedCLM_zero (X := X) Vh ω] at hS
  have hι : HasFDerivAt (fun ε : ℝ => embedCLM Vh ω (ε, (0 : ℝ →ᵇ (X → ℝ))))
      ((embedCLM Vh ω).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ →ᵇ (X → ℝ)))) 0 :=
    (embedCLM (X := X) Vh ω).hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_left (0 : ℝ) (0 : ℝ →ᵇ (X → ℝ)))
  have h1 := hS.comp (0 : ℝ) hι
  have h2 := ((greenCLM A Minv hT).hasFDerivAt.comp (0 : ℝ) h1).neg
  exact h2

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem drive_deriv_apply (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω t : ℝ) :
    (((fderiv ℝ F q0).compLeftContinuousBounded ℝ).comp ((embedCLM Vh ω).comp
      (ContinuousLinearMap.inl ℝ ℝ (ℝ →ᵇ (X → ℝ))))) 1 t = smB F q0 Vh ω t := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply, embedCLM_apply, one_mul, smB]
  rw [show ((0 : ℝ →ᵇ (X → ℝ)) t, Vh * Real.cos (ω * t)) =
    (Vh * Real.cos (ω * t)) • (((0 : X → ℝ), (1 : ℝ)) : (X → ℝ) × ℝ) by
      ext <;> simp, map_smul]

/-- The shift by `T` on bounded continuous functions. -/
def shiftCLM (T : ℝ) : (ℝ →ᵇ (X → ℝ)) →L[ℝ] (ℝ →ᵇ (X → ℝ)) :=
  BoundedContinuousFunction.compContinuousCLM (X → ℝ) ℝ
    (⟨fun t => t + T, continuous_id.add continuous_const⟩ : C(ℝ, ℝ))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem shiftCLM_apply (T : ℝ) (y : ℝ →ᵇ (X → ℝ)) (t : ℝ) :
    shiftCLM T y t = y (t + T) := rfl

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem cos_shift {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    Real.cos (ω * (s + 2 * Real.pi / ω)) = Real.cos (ω * s) := by
  rw [show ω * (s + 2 * Real.pi / ω) = ω * s + 2 * Real.pi by field_simp, Real.cos_add_two_pi]

set_option maxHeartbeats 1000000 in
/-- **The forced orbit of an analytic field is an analytic function of `ε`** with values in the
Banach space of bounded continuous functions. Let `F` be analytic at `q₀ = (x₀, w₀)`,
`F(q₀) = 0`, `A = ∂ₓF(q₀)` with `I − e^{TA}` invertible (`T = 2π/ω`: no Floquet multiplier `1`
of the linearization), drive `w₀ + ε V̂ cos ωt` and state perturbation `ε A₀'`. Then there is
`ψ : ℝ → (ℝ →ᵇ ℝ^X)`, analytic at `0`, `ψ(0) = 0`, such that for every `ε` near `0` the function
`ψ(ε)` is a `T`-periodic solution of `ẏ = F(x₀ + y, w₀ + ε V̂ cos ωt) + ε A₀' y`; for every `c`
and every `ε` near `0` it is the only `T`-periodic solution with `‖y(t)‖ ≤ c|ε|`; and
`∂_ε ψ(0) = y_p`, the periodic solution of `ẏ_p = A y_p + V̂ cos(ωt) ∂_wF(q₀)` (analytic implicit
function theorem for `Φ(ε, y) = y − G(F̂(ε, y) + ε A₀' y − A y)`, `∂_yΦ(0, 0) = I`). -/
@[tmio T, powerlib_foundation] theorem analytic_orbit {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) (Vh : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) :
    ∃ ψ : ℝ → (ℝ →ᵇ (X → ℝ)), AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), (∀ t, ψ ε (t + 2 * Real.pi / ω) = ψ ε t) ∧
        ∀ t, HasDerivAt (ψ ε) (F (q0.1 + ψ ε t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ ψ ε t)) t) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) → ⇑(ψ ε) = y) ∧
      ∀ yp : ℝ → X → ℝ, (∀ t, yp (t + 2 * Real.pi / ω) = yp t) →
        (∀ t, HasDerivAt yp (matX F q0 *ᵥ yp t + smB F q0 Vh ω t) t) →
        ∀ t, HasDerivAt (fun ε => ψ ε t) (yp t) 0 := by
  obtain ⟨p, r, hp⟩ := hF
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 ≤ T := by positivity
  set A := matX F q0 with hA
  set f := orbitEq p A A0' Minv hT Vh ω with hf
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f (0, 0) := contDiffAt_orbitEq hp A A0' Minv hT Vh ω
  have hpn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hdiff : DifferentiableAt ℝ f (0, 0) := hcd.differentiableAt (by simp)
  have hcomp2 : HasFDerivAt (fun y => f (0, y))
      ((fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ →ᵇ (X → ℝ)))) 0 :=
    hdiff.hasFDerivAt.comp (0 : ℝ →ᵇ (X → ℝ))
      (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ →ᵇ (X → ℝ)))
  have he2 : (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ →ᵇ (X → ℝ))) =
      ContinuousLinearMap.id ℝ _ := hcomp2.unique (hasFDerivAt_orbitEq_snd hp A0' Minv hT Vh ω)
  have hinv : ((fderiv ℝ f (0, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ →ᵇ (X → ℝ)))).IsInvertible := by
    rw [he2]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hf00 : f (0, 0) = 0 := orbitEq_zero hp hF0 A A0' Minv hT Vh ω
  set ψ := hcd.implicitFunction hpn hinv with hψ
  have hψ0 : ψ 0 = 0 := hcd.implicitFunction_apply_self hpn hinv
  have hψeq : ∀ᶠ ε in 𝓝 (0 : ℝ), f (ε, ψ ε) = 0 := by
    have h := hcd.eventually_apply_implicitFunction hpn hinv
    rw [hf00] at h
    exact h
  have hiff : ∀ᶠ v in 𝓝 ((0 : ℝ), (0 : ℝ →ᵇ (X → ℝ))), f v = 0 ↔ ψ v.1 = v.2 := by
    have h := hcd.eventually_apply_eq_iff_implicitFunction hpn hinv
    rw [hf00] at h
    exact h
  have hψan : AnalyticAt ℝ ψ 0 := (hcd.contDiffAt_implicitFunction hpn hinv).analyticAt
  have hψc : ContinuousAt ψ 0 := hψan.continuousAt
  have hcos : ∀ s, Real.cos (ω * (s + T)) = Real.cos (ω * s) := cos_shift hω
  have hballN : Metric.eball (0 : ℝ →ᵇ ((X → ℝ) × ℝ)) r ∈ 𝓝 0 := Metric.eball_mem_nhds 0 hp.r_pos
  -- the points `(ε, ψ ε)` and `(ε, ψ ε (· + T))`
  have hc1 : ContinuousAt (fun ε : ℝ => ((ε, ψ ε) : ℝ × (ℝ →ᵇ (X → ℝ)))) 0 :=
    continuousAt_id.prodMk hψc
  have hc2 : ContinuousAt (fun ε : ℝ => ((ε, shiftCLM T (ψ ε)) : ℝ × (ℝ →ᵇ (X → ℝ)))) 0 :=
    continuousAt_id.prodMk ((shiftCLM T).continuous.continuousAt.comp hψc)
  have hp1 : ((0 : ℝ), ψ 0) = ((0 : ℝ), (0 : ℝ →ᵇ (X → ℝ))) := by rw [hψ0]
  have hp2 : ((0 : ℝ), shiftCLM T (ψ 0)) = ((0 : ℝ), (0 : ℝ →ᵇ (X → ℝ))) := by
    rw [hψ0, map_zero]
  have hball1 : ∀ᶠ ε in 𝓝 (0 : ℝ), embedCLM Vh ω (ε, ψ ε) ∈ Metric.eball 0 r := by
    have h := ((embedCLM (X := X) Vh ω).continuous.continuousAt.comp hc1).tendsto
    simp only [Function.comp_def, hp1, embedCLM_zero] at h
    exact h hballN
  have hball2 : ∀ᶠ ε in 𝓝 (0 : ℝ), embedCLM Vh ω (ε, shiftCLM T (ψ ε)) ∈ Metric.eball 0 r := by
    have h := ((embedCLM (X := X) Vh ω).continuous.continuousAt.comp hc2).tendsto
    simp only [Function.comp_def, hp2, embedCLM_zero] at h
    exact h hballN
  have hiff2 : ∀ᶠ ε in 𝓝 (0 : ℝ), (f (ε, shiftCLM T (ψ ε)) = 0 ↔ ψ ε = shiftCLM T (ψ ε)) := by
    have h := hc2.tendsto
    rw [hp2] at h
    exact h hiff
  -- existence, periodicity, equation
  have hsol : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ t, ψ ε (t + T) = ψ ε t) ∧
      ∀ t, HasDerivAt (ψ ε) (F (q0.1 + ψ ε t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ ψ ε t)) t := by
    filter_upwards [hψeq, hball1, hball2, hiff2] with ε h1 h2 h3 h4
    set y := ψ ε with hy
    set h : ℝ → X → ℝ := fun s => F (q0.1 + y s, q0.2 + ε * (Vh * Real.cos (ω * s))) +
      ε • (A0' *ᵥ y s) - A *ᵥ y s with hh
    have hhc : Continuous h := by
      have e := orbitRhs_apply hp A A0' Vh ω h2
      rw [hh, ← e]; exact BoundedContinuousFunction.continuous _
    have hyg : ∀ t, y t = green A Minv T h t := fun t => by
      have e : f (ε, y) t = 0 := by rw [h1]; rfl
      rw [hf, orbitEq_apply hp A A0' Minv hT Vh ω h2 t] at e
      exact sub_eq_zero.1 e
    have hshift : f (ε, shiftCLM T y) = 0 := by
      refine BoundedContinuousFunction.ext fun t => ?_
      rw [hf, orbitEq_apply hp A A0' Minv hT Vh ω h3 t]
      simp only [shiftCLM_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : (fun s => F (q0.1 + y (s + T), q0.2 + ε * (Vh * Real.cos (ω * s))) +
          ε • (A0' *ᵥ y (s + T)) - A *ᵥ y (s + T)) = fun s => h (s + T) := by
        funext s; simp only [hh, hcos]
      rw [e, ← green_shift A Minv T hhc t, ← hyg, sub_self]
    have hper : ∀ t, y (t + T) = y t := fun t => by
      have e := h4.1 hshift
      have := congrArg (fun g : ℝ →ᵇ (X → ℝ) => g t) e
      simp only [shiftCLM_apply] at this
      exact this.symm
    refine ⟨hper, fun t => ?_⟩
    have hhp : ∀ s, h (s + T) = h s := fun s => by simp only [hh, hper, hcos]
    have hd := green_hasDerivAt hL hR hhc hhp t
    have hyfun : (⇑y) = green A Minv T h := funext hyg
    rw [hyfun]
    refine hd.congr_deriv ?_
    rw [← hyg t]
    simp only [hh]
    abel
  refine ⟨ψ, hψan, hψ0, hsol, fun c => ?_, fun yp hpp hpd t => ?_⟩
  · -- uniqueness in the ball `‖y‖ ≤ c|ε|`
    have hball0 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ →ᵇ (X → ℝ))), embedCLM Vh ω q ∈ Metric.eball 0 r := by
      have h := ((embedCLM (X := X) Vh ω).continuous.tendsto ((0 : ℝ), (0 : ℝ →ᵇ (X → ℝ))))
      rw [embedCLM_zero] at h
      exact h hballN
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hiff.and hball0)
    have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * (|c| + 1) < δ := by
      have h : ContinuousAt (fun ε : ℝ => |ε| * (|c| + 1)) 0 := by fun_prop
      have h' := h.tendsto
      simp only [abs_zero, zero_mul] at h'
      exact h' (Iio_mem_nhds hδ)
    filter_upwards [hsmall] with ε hε y hyp hyb hyd
    have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
    have hcε : 0 ≤ c * |ε| := (norm_nonneg _).trans (hyb 0)
    set yb : ℝ →ᵇ (X → ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup y hyc (c * |ε|) hyb
      with hyb'
    have hyn : ‖yb‖ ≤ c * |ε| := norm_ofNormedAddCommGroup_le _ hcε _
    have hdist : dist ((ε, yb) : ℝ × (ℝ →ᵇ (X → ℝ))) ((0 : ℝ), (0 : ℝ →ᵇ (X → ℝ))) < δ := by
      rw [← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      have h1 : c * |ε| ≤ |c| * |ε| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
      refine lt_of_le_of_lt (max_le ?_ ?_) hε
      · nlinarith [abs_nonneg ε, abs_nonneg c]
      · nlinarith [abs_nonneg ε, abs_nonneg c]
    obtain ⟨hI, hB⟩ := hδ' hdist
    set h : ℝ → X → ℝ := fun s => F (q0.1 + y s, q0.2 + ε * (Vh * Real.cos (ω * s))) +
      ε • (A0' *ᵥ y s) - A *ᵥ y s with hh
    have hhc : Continuous h := by
      convert BoundedContinuousFunction.continuous
        ((liftSeries p).sum (embedCLM Vh ω (ε, yb)) + ε • mulBCF A0' yb - mulBCF A yb) using 1
      exact (orbitRhs_apply hp A A0' Vh ω hB).symm
    have hhp : ∀ s, h (s + T) = h s := fun s => by simp only [hh, hyp, hcos]
    have hyd' : ∀ t, HasDerivAt y (A *ᵥ y t + h t) t := fun t => by
      refine (hyd t).congr_deriv ?_
      simp only [hh]; abel
    have hf0 : f (ε, yb) = 0 := by
      refine BoundedContinuousFunction.ext fun t => ?_
      rw [hf, orbitEq_apply hp A A0' Minv hT Vh ω hB t]
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : (fun s => F (q0.1 + yb s, q0.2 + ε * (Vh * Real.cos (ω * s))) +
          ε • (A0' *ᵥ yb s) - A *ᵥ yb s) = h := rfl
      rw [e, ← periodic_eq_green hL hR hhc hhp hyd' hyp t]
      exact sub_self _
    have e := hI.1 hf0
    funext t
    rw [e]
    rfl
  · -- the first-order coefficient
    have hcomp1 := hdiff.hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℝ →ᵇ (X → ℝ)))
    have he1 := hcomp1.unique (hasFDerivAt_orbitEq_fst hp A A0' Minv hT Vh ω)
    have hder := (hcd.hasStrictFDerivAt_implicitFunction hpn hinv).hasFDerivAt
    rw [he2, ContinuousLinearMap.inverse_id, he1] at hder
    have hd := ((BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp (0 : ℝ) hder).hasDerivAt
    refine hd.congr_deriv ?_
    have hbc : Continuous (smB F q0 Vh ω) := by unfold smB; fun_prop
    have hbp : ∀ s, smB F q0 Vh ω (s + T) = smB F q0 Vh ω s := fun s => by
      simp only [smB, hcos]
    have e : ⇑(((fderiv ℝ F q0).compLeftContinuousBounded ℝ) ((embedCLM Vh ω)
        ((ContinuousLinearMap.inl ℝ ℝ (ℝ →ᵇ (X → ℝ))) 1))) = smB F q0 Vh ω :=
      funext fun t => drive_deriv_apply F q0 Vh ω t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, neg_neg,
      BoundedContinuousFunction.evalCLM_apply, ContinuousLinearMap.comp_neg]
    rw [greenCLM_apply, e]
    exact (periodic_eq_green hL hR hbc hbp hpd hpp t).symm

end Orbit

/-! ## The variational matrix along the orbit is a power series in `ε` -/

section Jacobian

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The matrix of a linear map of `ℝ^X`, as a continuous linear map. -/
def toMatrixCLM : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] Matrix X X ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix' : ((X → ℝ) →ₗ[ℝ] X → ℝ) ≃ₗ[ℝ] Matrix X X ℝ).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ)

/-- Restriction of a linear map on `ℝ^X × ℝ` to the state directions. -/
def precompInl : ((X → ℝ) × ℝ →L[ℝ] (X → ℝ)) →L[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ)) :=
  (ContinuousLinearMap.compL ℝ (X → ℝ) ((X → ℝ) × ℝ) (X → ℝ)).flip
    (ContinuousLinearMap.inl ℝ (X → ℝ) ℝ)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem jacX_eq (F : (X → ℝ) × ℝ → X → ℝ) :
    jacX F = fun q => precompInl (fderiv ℝ F q) := rfl

@[tmio T, powerlib_foundation] theorem matX_eq (F : (X → ℝ) × ℝ → X → ℝ) :
    matX F = fun q => toMatrixCLM (jacX F q) := rfl

/-- The partial Jacobian of an analytic field is analytic. -/
@[tmio T, powerlib_foundation] theorem analyticAt_matX {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) :
    AnalyticAt ℝ (jacX F) q0 ∧ AnalyticAt ℝ (matX F) q0 := by
  have hj : AnalyticAt ℝ (jacX F) q0 := by
    rw [jacX_eq]; exact precompInl.analyticAt _ |>.comp hF.fderiv
  refine ⟨hj, ?_⟩
  rw [matX_eq]; exact toMatrixCLM.analyticAt _ |>.comp hj

/-- `D(∂ₓF)(q₀)(v, s) = D_x(∂ₓF)(q₀) v + s D_w(∂ₓF)(q₀)`. -/
@[tmio T, powerlib_foundation] theorem fderiv_matX_apply {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hd : DifferentiableAt ℝ (jacX F) q0) (v : X → ℝ) (s : ℝ) :
    fderiv ℝ (matX F) q0 (v, s) = smDx F q0 v + s • smM1 F q0 := by
  have h : HasFDerivAt (matX F) (toMatrixCLM.comp (fderiv ℝ (jacX F) q0)) q0 := by
    rw [matX_eq]; exact toMatrixCLM.hasFDerivAt.comp q0 hd.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply,
    show ((v, s) : (X → ℝ) × ℝ) = (v, 0) + s • (0, 1) by ext <;> simp, map_add, map_smul,
    map_add, map_smul]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The variational matrix along the forced orbit is a power series in `ε`.** Under the
hypotheses of `analytic_orbit`, with `z` the first-order forced response
(`(jωI − A) z = V̂ ∂_wF(q₀)`, `A₁ = smA1 F q₀ V̂ z`), there are continuous `Rₙ` with
`‖Rₙ(t)‖ ≤ C rⁿ` such that for every `c` and every `ε` near `0`, along every `T`-periodic
solution with `‖y(t)‖ ≤ c|ε|`, `∂ₓF(x₀ + y, w₀ + ε V̂ cos ωt) + ε A₀' =
A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`BlockAveraging.physJR`): the Taylor coefficients
of the analytic map `ε ↦ ∂ₓF̂(ε, ψ(ε)) + ε A₀'` into the bounded continuous matrix functions. -/
@[tmio T, powerlib_foundation] theorem jacobian_series {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) (Vh : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * Complex.I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ)) :
    ∃ R : ℕ → ℝ → Matrix X X ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        ∀ t, smJ F q0 Vh ω A0' ε t (y t) = BlockAveraging.physJR (matX F q0) A0'
          (smA1 F q0 Vh z) (fun ε t => ∑' n, ε ^ n • R n t) ω ε t := by
  obtain ⟨ψ, hψan, hψ0, -, huniq, hder⟩ := analytic_orbit hF hF0 Vh hω A0' hL hR
  obtain ⟨-, -, -, -, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨hjan, hman⟩ := analyticAt_matX hF
  obtain ⟨pM, rM, hpM⟩ := hman
  -- the derivative of the orbit is the first-order response
  have hψd : HasDerivAt ψ (deriv ψ 0) 0 := hψan.differentiableAt.hasDerivAt
  have hψ1 : ∀ t, deriv ψ 0 t = harm z ω t := fun t => by
    have h1 := (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψd
    exact h1.unique (hder (harm z ω) hpp hpd t)
  -- the variational matrix along the orbit as a map into bounded continuous functions
  set Ac : ℝ →ᵇ Matrix X X ℝ := BoundedContinuousFunction.const ℝ A0' with hAc
  set J : ℝ → (ℝ →ᵇ Matrix X X ℝ) := fun ε =>
    (liftSeries pM).sum (embedCLM Vh ω (ε, ψ ε)) + ε • Ac with hJ
  have hemb : AnalyticAt ℝ (fun ε : ℝ => embedCLM (X := X) Vh ω (ε, ψ ε)) 0 :=
    ((embedCLM (X := X) Vh ω).analyticAt _).comp (analyticAt_id.prod hψan)
  have hemb0 : embedCLM (X := X) Vh ω ((0 : ℝ), ψ 0) = 0 := by rw [hψ0, embedCLM_zero]
  have hJan : AnalyticAt ℝ J 0 := by
    have h1 : AnalyticAt ℝ (liftSeries pM : FormalMultilinearSeries ℝ (ℝ →ᵇ ((X → ℝ) × ℝ))
        (ℝ →ᵇ Matrix X X ℝ)).sum 0 := analyticAt_liftSeries_sum hpM
    exact (h1.comp_of_eq hemb hemb0).add (analyticAt_id.smul analyticAt_const)
  have hball : ∀ᶠ ε in 𝓝 (0 : ℝ), embedCLM Vh ω (ε, ψ ε) ∈ Metric.eball 0 rM := by
    have h := hemb.continuousAt.tendsto
    rw [hemb0] at h
    exact h (Metric.eball_mem_nhds 0 hpM.r_pos)
  have hJpt : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, J ε t = smJ F q0 Vh ω A0' ε t (ψ ε t) := by
    filter_upwards [hball] with ε hε t
    simp only [hJ, hAc, coe_add, Pi.add_apply, coe_smul, const_apply]
    rw [liftSeries_sum_apply hpM hε, embedCLM_apply]
    rfl
  -- its derivative at `0`
  have hM := hasFDerivAt_liftSeries_sum (α := ℝ) hpM
  rw [← hemb0] at hM
  have hembd : HasDerivAt (fun ε : ℝ => embedCLM (X := X) Vh ω (ε, ψ ε))
      (embedCLM Vh ω ((1 : ℝ), deriv ψ 0)) 0 :=
    (embedCLM (X := X) Vh ω).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk hψd)
  have hJd0 := (hM.comp_hasDerivAt (0 : ℝ) hembd).add ((hasDerivAt_id (0 : ℝ)).smul_const Ac)
  have hJd : HasDerivAt J _ 0 := hJd0
  have hJ1 : ∀ t, deriv J 0 t = A0' + BlockAveraging.modX (smA1 F q0 Vh z) ω t := fun t => by
    rw [hJd.deriv]
    simp only [coe_add, Pi.add_apply, ContinuousLinearMap.compLeftContinuousBounded_apply,
      embedCLM_apply, one_smul, hAc, const_apply, one_mul]
    refine (congrArg (· + A0') (fderiv_matX_apply hjan.differentiableAt (deriv ψ 0 t)
      (Vh * Real.cos (ω * t)))).trans ?_
    rw [hψ1, ← hlink t, ForcedOrbit.smDu]
    abel
  have hJ0 : ∀ t, J 0 t = matX F q0 := fun t => by
    rw [hJpt.self_of_nhds t]
    simp [ForcedOrbit.smJ, hψ0]
  -- the power series of `J`
  obtain ⟨qJ, ρ, hq⟩ := hJan
  obtain ⟨s, hs0, hsρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  obtain ⟨C, hC0, hC⟩ := qJ.norm_le_div_pow_of_pos_of_lt_radius (by exact_mod_cast hs0)
    (hsρ.trans_le hq.r_le)
  have hc0 : ∀ t, qJ.coeff 0 t = matX F q0 := fun t => by
    rw [FormalMultilinearSeries.coeff, hq.hasFPowerSeriesAt.coeff_zero, hJ0]
  have hc1 : ∀ t, qJ.coeff 1 t = A0' + BlockAveraging.modX (smA1 F q0 Vh z) ω t := fun t => by
    rw [FormalMultilinearSeries.coeff, ← hJ1 t, hq.hasFPowerSeriesAt.deriv]
    rfl
  have hcb : ∀ n t, ‖qJ.coeff n t‖ ≤ C / (s : ℝ) ^ n := fun n t =>
    (norm_coe_le_norm _ t).trans (by
      rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]; exact hC n)
  refine ⟨fun n => qJ.coeff (n + 2), fun n => (qJ.coeff (n + 2)).continuous,
    ⟨C / (s : ℝ) ^ 2, (s : ℝ)⁻¹, by positivity, fun n t => ?_⟩, fun c => ?_⟩
  · refine (hcb (n + 2) t).trans (le_of_eq ?_)
    rw [pow_add, inv_pow]
    field_simp
  · have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < (s : ℝ) := by
      have h : ContinuousAt (fun ε : ℝ => |ε|) 0 := continuous_abs.continuousAt
      have h' := h.tendsto
      simp only [abs_zero] at h'
      exact h' (Iio_mem_nhds hs0')
    filter_upwards [huniq c, hJpt, hsmall] with ε h1 h2 h3 y hyp hyb hyd t
    rw [← h1 y hyp hyb hyd, ← h2 t]
    -- the series at `ε`
    have hmem : ε ∈ Metric.eball (0 : ℝ) ρ := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_trans ?_ hsρ
      rw [enorm_eq_nnnorm]
      exact_mod_cast (show ‖ε‖₊ < s from by
        rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs]; exact h3)
    have hsum := (hq.hasSum hmem).map (BoundedContinuousFunction.evalCLM ℝ t)
      (BoundedContinuousFunction.evalCLM ℝ t).continuous
    simp only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply, zero_add,
      qJ.apply_eq_pow_smul_coeff, coe_smul] at hsum
    have hsum2 := (hasSum_nat_add_iff' 2).2 hsum
    have hg : Summable fun n => ε ^ n • qJ.coeff (n + 2) t := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
        (show |ε| / s < 1 by rw [div_lt_one hs0']; exact h3)).mul_left (C / (s : ℝ) ^ 2))
        fun n => ?_
      rw [norm_smul, norm_pow, Real.norm_eq_abs]
      calc |ε| ^ n * ‖qJ.coeff (n + 2) t‖ ≤ |ε| ^ n * (C / (s : ℝ) ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left (hcb _ t) (by positivity)
        _ = C / (s : ℝ) ^ 2 * (|ε| / s) ^ n := by
            rw [pow_add, div_pow]; field_simp
    have hsum3 := hg.hasSum.const_smul (ε ^ 2)
    have e : (fun n => ε ^ (n + 2) • qJ.coeff (n + 2) t) =
        fun n => ε ^ 2 • (ε ^ n • qJ.coeff (n + 2) t) := by
      funext n; rw [smul_smul, ← pow_add, add_comm]
    rw [e] at hsum2
    have hu := hsum2.unique hsum3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
      pow_one, hc0, hc1] at hu
    rw [BlockAveraging.physJR, BlockAveraging.physJ, ← hu]
    abel

end Jacobian

end powerlib.ParametricResonance.ForcedOrbitAnalytic
