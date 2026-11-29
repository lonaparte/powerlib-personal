import theorem.ParametricResonance.ForcedOrbitAnalytic
import theorem.ParametricResonance.ForcedOrbitAllOrders
import theorem.ParametricResonance.SmoothForcedOrbitThird
import theorem.ParametricResonance.ForcedOrbitCriticalMultipliers

/-! # The forced orbit of an analytic field at every order, level L0

`SeriesAllOrders.orbit_all_orders` decides the forced orbit on the first-order boundary at every
order (the first nonvanishing coefficient `κₖ` of the critical exponent) when the variational
matrix along the orbit is a power series in `ε`; `ForcedOrbitAnalytic.jacobian_series` proves that
it is one for every analytic field. This file combines the two at the levels L1 (Floquet
multipliers of the variational equation of the actual forced orbit) and L0 (the nonlinear orbit),
identifies the first two coefficients with the decisive quantities of the second- and third-order
theory, and treats the flat case.

* The flat case (`physical_series_flat`): if every `κₖ` vanishes, the monodromy of
  `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` has the exact multiplier `−1` with a real
  eigenvector and no multiplier of modulus `> 1` for all small `ε > 0`
  (`SeriesAllOrders.frame_series_flat` in physical coordinates).
* The orbit at every order (`analytic_orbit_ball`, `analytic_orbit_all_orders_floquet`,
  `smooth_orbit_all_orders`): for `F` analytic at an equilibrium `q₀`, drive `w₀ + ε V̂ cos ωt`,
  state perturbation `ε A₀'`, real modal coordinates with the pair `±jω/2` and a stable block, on
  the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`: the forced orbit exists in a ball of
  radius `cε`, its variational matrix is the power series of `R`, and the first nonvanishing
  `κₖ = seriesKappa (physSeries P Q A_s ω A₀' A₁ R) T e^{TA_s} k` decides for all small `ε > 0`:
  `κₖ < 0` all Floquet multipliers inside the unit circle and the nonlinear orbit locally
  exponentially stable, `κₖ > 0` Floquet instability and the orbit unstable from every initial
  time; if all `κₖ` vanish, `−1` is an exact multiplier of the orbit for every small `ε > 0`.
* Uniqueness (`exists_interval_of_eventually_gt`, `coeff_eq_of_tsum_eq`,
  `jacobian_series_unique`): geometrically bounded power series agreeing on `(0, ε₁]` have equal
  coefficients, so `R`, and with it every `κₖ`, is determined by the field.
* The first coefficients (`eq_zero_of_norm_le_mul`, `jacobian_coeff_low`, `analytic_kappa_low`):
  `R₀ = A₂ = D_x(∂ₓF)(q₀) y₂ + B₂` and `R₁ = A₃ = D_x(∂ₓF)(q₀) y₃ + B₃` (the second- and
  third-order coefficients of the variational matrix, compared with
  `ForcedOrbitThird.orbit_variational_third` along the same orbits), so `κ₁ = −Δ/(2σ)` and, on
  `Δ = 0`, `κ₂ = −Δ₃/(2σT)` with `Δ`, `Δ₃` the quantities of
  `ForcedOrbitSecond.smooth_orbit_boundary` and `ForcedOrbitThird.smooth_orbit_boundary_third`.
  On `Δ = Δ₃ = 0` the first nonvanishing `κₖ`, `k ≥ 3`, decides the nonlinear orbit.

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`, sup norms) analytic at `q₀` (`AnalyticAt ℝ F q₀`),
  `F(q₀) = 0`; scalar input `w₀ + ε V̂ cos ωt`, `ω > 0`, `T = 2π/ω`; state perturbation `ε A₀'`;
  deviation coordinates `x = state − x₀`; real modal coordinates
  `Q ∂ₓF(q₀) P = diag(base(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`; `z` with
  `(jωI − ∂ₓF(q₀)) z = V̂ ∂_wF(q₀)`, `A₁ = smA1 F q₀ V̂ z`; the first-order boundary
  `|λ₁| = |g/2|`, `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`). Conclusions for all sufficiently
  small `ε > 0`; the constants and radii are not explicit.
* The coefficients `Rₙ` are the Taylor coefficients of the variational matrix along the orbit
  (an analytic map into bounded continuous matrix functions) and are determined by the identity
  in the statements (`jacobian_series_unique`); `R₀`, `R₁` are given in closed form by the
  second- and third-order data; `κₖ` for `k ≥ 3` is not reduced to closed form here.
* Solutions of the stability statements are integral curves on `[s, ∞)`, those of the instability
  statements on segments `[s, t]`. In the flat case the linearization decides neither stability
  nor instability.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/ForcedOrbitAllOrders.lean` (Scope: the
analytic forced orbit and "the level L0 statement … is not derived here") and of
`theorem/ParametricResonance/SmoothForcedOrbitThird.lean` (Model boundary: "`Δ₃ = 0` is not
decided (fourth order)"); `ForcedOrbitAnalytic.analytic_orbit`,
`ForcedOrbitAnalytic.jacobian_series`, `SeriesAllOrders.orbit_all_orders`,
`SeriesAllOrders.physical_series_frame`, `SeriesAllOrders.frame_series_flat`,
`SeriesAllOrders.physSeries_kappa_low`, `ForcedOrbitSecond.smooth_orbit_L0`,
`ForcedOrbitThird.orbit_variational_third`, `ForcedOrbitCritical.spectrum_conj_eq`; analytic
perturbation of a simple eigenvalue (Kato, *Perturbation Theory for Linear Operators*, Ch. II).

Results.
* `physical_series_flat` — the flat case in physical coordinates (with the private
  `physSeries_regular'`).
* `exists_interval_of_eventually`, `analytic_orbit_ball` — the orbit in a ball of radius `cε`.
* `analytic_orbit_all_orders_floquet` — level L1 at every order, and the flat case.
* `smooth_orbit_all_orders` — level L0 at every order.
* `eq_zero_of_norm_le_mul`, `jacobian_coeff_low` — `R₀ = A₂`, `R₁ = A₃`.
* `exists_interval_of_eventually_gt`, `coeff_eq_of_tsum_eq`, `jacobian_series_unique` — the
  coefficients `Rₙ` are unique.
* `analytic_kappa_low` — `κ₁ = −Δ/(2σ)`, and `κ₂ = −Δ₃/(2σT)` on `Δ = 0`.

Corrections.
None: an extension (every order of `ForcedOrbitSecond.smooth_orbit_boundary` and
`ForcedOrbitThird.smooth_orbit_boundary_third` for analytic fields).

Family and connection conclusions.
None: static evidence on analytic periodically forced ODEs (forced orbit, Floquet multipliers,
local exponential stability and instability).
-/

noncomputable section
namespace powerlib.ParametricResonance.SmoothAllOrders

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open ForcedOrbit (matX smB smN smJ smDx smM1 smDu smA1 smN_rhs exists_minv_of_modal)
open ForcedOrbitSecond (smooth_orbit_L0)
open BlockAveraging (expS physJR physLeft physRight shiftRe shiftIm)
open SeriesAllOrders (seriesKappa physSeries)
open TwoToOne (base left right)

/-! ## The flat case in physical coordinates -/

section Flat

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open RemainderSecond (frameConj) in
/-- The physical frame coefficients are continuous with a geometric bound (a copy of the private
step of `SeriesAllOrders.physical_series_all_orders`). -/
@[tmio T, powerlib_foundation] private theorem physSeries_regular' {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ}
    (hR : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) :
    (∀ n, Continuous (physSeries P Q As ω A0' A1 R n)) ∧ ∃ C', 0 ≤ C' ∧
      ∀ n t, ‖physSeries P Q As ω A0' A1 R n t‖ ≤ C' * max r 1 ^ n := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, hMF0, hMF⟩ := BlockAveraging.exists_bound_FzcB 0 0 ω hT.le As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  have hQRP : ∀ n, Continuous (fun t => Q * R n t * P) := fun n =>
    (continuous_const.matrix_mul (hR n)).matrix_mul continuous_const
  refine ⟨fun n => ?_, max MF (CP * (‖Q‖ * C * ‖P‖) * CP), by positivity, fun n t => ?_⟩
  · rcases n with _ | n
    · exact BlockAveraging.continuous_FzcB 0 0 ω T As _ _
    · exact RemainderSecond.continuous_frameConj ω T As (hQRP n)
  · have hr1 : 1 ≤ max r 1 := le_max_right _ _
    rcases n with _ | n
    · rw [pow_zero, mul_one]
      exact (hMF t).trans (le_max_left _ _)
    · have hb : ∀ s ∈ Set.Icc 0 T, ‖Q * R n s * P‖ ≤ ‖Q‖ * C * ‖P‖ * r ^ n := fun s _ =>
        calc ‖Q * R n s * P‖ ≤ ‖Q‖ * ‖R n s‖ * ‖P‖ :=
              (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ ‖Q‖ * (C * r ^ n) * ‖P‖ := by gcongr; exact hRb n s
          _ = ‖Q‖ * C * ‖P‖ * r ^ n := by ring
      have h := RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP hb t
      have hrn : r ^ n ≤ max r 1 ^ (n + 1) :=
        (pow_le_pow_left₀ hr (le_max_left r 1) n).trans
          (pow_le_pow_right₀ hr1 (Nat.le_succ n))
      calc ‖physSeries P Q As ω A0' A1 R (n + 1) t‖ ≤ CP * (‖Q‖ * C * ‖P‖ * r ^ n) * CP := h
        _ = CP * (‖Q‖ * C * ‖P‖) * CP * r ^ n := by ring
        _ ≤ max MF (CP * (‖Q‖ * C * ‖P‖) * CP) * max r 1 ^ (n + 1) :=
            mul_le_mul (le_max_right _ _) hrn (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
/-- **A flat critical exponent in physical coordinates.** Under the hypotheses of
`SeriesAllOrders.physical_series_all_orders`, if every coefficient
`κₖ = seriesKappa (physSeries P Q A_s ω A₀' A₁ R) T e^{TA_s} k` vanishes, then for all small
`ε > 0` the monodromy of `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` has the exact
multiplier `−1` with a real eigenvector and no multiplier of modulus `> 1`
(`SeriesAllOrders.frame_series_flat`). -/
@[tmio T, powerlib_foundation] theorem physical_series_flat {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (base 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ} (hR : ∀ n, Continuous (R n)) {C r : ℝ}
    (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hflat : ∀ k, seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
      (expS As (2 * Real.pi / ω)) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ v : X → ℝ, v ≠ 0 ∧ Periodic.monodromy (physJR A0c A0' A1
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε) (2 * Real.pi / ω) 0 *ᵥ v = -v) ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (physJR A0c A0' A1
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)),
        ‖μ‖ ≤ 1 := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨hFc, C', hC', hFb⟩ := physSeries_regular' hω P Q As A0' A1 hR hr hRb
  set ε₁ := 1 / (2 * (r + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hεr : ∀ ε, 0 < ε → ε ≤ ε₁ → |ε| * r < 1 := fun ε h0 h1 => by
    rw [abs_of_pos h0]
    have : ε * (2 * (r + 1)) ≤ 1 := by
      rw [hε₁, le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith
  set B := Q * A0' * P with hBd
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  have hshift := BlockAveraging.shift_conj P Q A0'
  have hpump := BlockAveraging.pump_conj P Q A1
  rw [← hBd] at hshift
  rw [← hAm] at hpump
  have hre : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re = shiftRe B := by
    rw [hshift]; simp
  have hn : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      shiftRe B ^ 2 + shiftIm B ^ 2 := by
    rw [hshift, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hF11 : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁ =
      slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
        (Element.pump Am.toBlocks₁₁ left right / 2) :=
    BlockAveraging.average_toBlocks₁₁_B 0 0 hω As Am B
  have hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁.det = 0 := by
    rw [hF11, det_slowFlowMatrix, hpump, ← hb, hn]; ring
  have htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁.trace < 0 := by
    rw [hF11, trace_slowFlowMatrix, ← hre]; linarith
  have hv := SeriesAllOrders.frame_series_flat (Φ := fun ε => Q * Periodic.monodromy
      (physJR A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε) T 0 * P) hFc hC'
    (by positivity : (0 : ℝ) ≤ max r 1) hFb hT hε₁0 hρ
    (fun ε h0 h1 => SeriesAllOrders.physical_series_frame hω hPQ hQP As hA0 A0' A1 hR hr hRb
      (hεr ε h0 h1)) hdet htr hflat
  have hPQM : ∀ M : Matrix X X ℝ, M = P * (Q * M * P) * Q := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
      Matrix.mul_one]
  filter_upwards [hv] with ε hε
  obtain ⟨⟨v, hv0, hvm⟩, -, hle⟩ := hε
  set M := Periodic.monodromy (physJR A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε) T 0
    with hM
  have hQPv : Q *ᵥ (P *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  refine ⟨⟨P *ᵥ v, fun h => hv0 ?_, ?_⟩, fun μ hμ => hle μ ?_⟩
  · rw [← hQPv, h, Matrix.mulVec_zero]
  · calc M *ᵥ (P *ᵥ v) = (P * (Q * M * P) * Q) *ᵥ (P *ᵥ v) := by rw [← hPQM]
      _ = P *ᵥ ((Q * M * P) *ᵥ (Q *ᵥ (P *ᵥ v))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = -(P *ᵥ v) := by rw [hQPv, hvm, Matrix.mulVec_neg]
  · rw [hPQM M, ForcedOrbitCritical.spectrum_conj_eq hPQ hQP] at hμ
    exact hμ

end Flat

/-! ## The forced orbit of an analytic field at every order -/

section Orbit

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A property holding near `0` holds on an interval `(0, ε₁]`. -/
@[tmio T, powerlib_foundation] theorem exists_interval_of_eventually {p : ℝ → Prop}
    (h : ∀ᶠ ε in 𝓝 (0 : ℝ), p ε) : ∃ ε₁, 0 < ε₁ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → p ε := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, by positivity, fun ε h0 h1 => hδ' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos h0]
  linarith

/-- The analytic forced orbit lies in a ball of radius `cε`. -/
@[tmio T, powerlib_foundation] theorem analytic_orbit_ball {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) (Vh : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
      (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (F (q0.1 + y t,
        q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t := by
  obtain ⟨ψ, hψan, hψ0, hsol, -, -⟩ :=
    ForcedOrbitAnalytic.analytic_orbit hF hF0 Vh hω A0' hL hR
  have hψd : HasDerivAt ψ (deriv ψ 0) 0 := hψan.differentiableAt.hasDerivAt
  have hlin := (hasDerivAt_iff_isLittleO.1 hψd).def one_pos
  refine ⟨‖deriv ψ 0‖ + 1, by positivity, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hsol.and hlin), self_mem_nhdsWithin] with ε ⟨⟨hp, hd⟩, hl⟩
    (hε : 0 < ε)
  refine ⟨ψ ε, hp, fun t => ?_, hd⟩
  rw [hψ0, sub_zero, sub_zero, one_mul, Real.norm_of_nonneg hε.le] at hl
  have h1 : ‖ψ ε‖ ≤ ‖ε • deriv ψ 0‖ + ε := by
    calc ‖ψ ε‖ = ‖(ψ ε - ε • deriv ψ 0) + ε • deriv ψ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖ψ ε - ε • deriv ψ 0‖ + ‖ε • deriv ψ 0‖ := norm_add_le _ _
      _ ≤ ε + ‖ε • deriv ψ 0‖ := by linarith
      _ = ‖ε • deriv ψ 0‖ + ε := by ring
  rw [norm_smul, Real.norm_of_nonneg hε.le] at h1
  refine (BoundedContinuousFunction.norm_coe_le_norm _ t).trans (h1.trans (le_of_eq ?_))
  ring

set_option maxHeartbeats 4000000 in
/-- **The forced orbit of an analytic field at every order, level L1.** `F` analytic at
`q₀ = (x₀, w₀)`, `F(q₀) = 0`, drive `w₀ + ε V̂ cos ωt`, state perturbation `ε A₀'`; real modal
coordinates `Q ∂ₓF(q₀) P = diag(base(0, ω/2), A_s)` with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`); `z` the
first-order forced response, `A₁ = smA1 F q₀ V̂ z`; the first-order boundary `|λ₁| = |g/2|`,
`Re λ₁ < 0`. Then the variational matrix along the forced orbit is the power series
`A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`ForcedOrbitAnalytic.jacobian_series`), the orbit
exists in a ball of radius `cε`, and with `κₖ = seriesKappa (physSeries P Q A_s ω A₀' A₁ R) T
e^{TA_s} k` the first nonvanishing `κₖ` decides for all small `ε > 0`: `κₖ < 0` every Floquet
multiplier of the variational equation inside the unit circle, `κₖ > 0` Floquet instability. If
every `κₖ` vanishes, `−1` is an exact multiplier (real eigenvector) and none has modulus `> 1`
(`SeriesAllOrders.orbit_all_orders`, `physical_series_flat`). -/
@[tmio T, powerlib_foundation] theorem analytic_orbit_all_orders_floquet
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * matX F q0 * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2) :
    ∃ R : ℕ → ℝ → Matrix X X ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' (smA1 F q0 Vh z)
          (fun ε t => ∑' n, ε ^ n • R n t) ω ε t) ∧
      ∃ c, 0 ≤ c ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (F (q0.1 + y t,
            q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
        (∀ k, (∀ j < k, seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R)
            (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) j = 0) →
          (seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
              (expS As (2 * Real.pi / ω)) k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
              (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (F (q0.1 + y t,
                q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) →
              ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
                (Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
                  (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
          (0 < seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
              (expS As (2 * Real.pi / ω)) k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
              (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (F (q0.1 + y t,
                q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) →
              Periodic.FloquetUnstable (fun t => smJ F q0 Vh ω A0' ε t (y t))
                (2 * Real.pi / ω))) ∧
        ((∀ k, seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
            (expS As (2 * Real.pi / ω)) k = 0) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
            (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (F (q0.1 + y t,
              q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) →
            (∃ v : X → ℝ, v ≠ 0 ∧ Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
              (2 * Real.pi / ω) 0 *ᵥ v = -v) ∧
            ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) := by
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ⟩ :=
    ForcedOrbitAnalytic.jacobian_series hF hF0 Vh hω A0' hL hR hz
  obtain ⟨c, hc, hex⟩ := analytic_orbit_ball hF hF0 Vh hω A0' hL hR
  obtain ⟨ε₁, hε₁, hJ⟩ := exists_interval_of_eventually (hRJ c)
  have hJ' : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (F (q0.1 + y t,
        q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t := fun ε h0 h1 y hyp hyb hyd =>
    hJ ε h0 h1 y hyp (fun t => by rw [abs_of_pos h0]; exact hyb t) hyd
  refine ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ, c, hc, hex, fun k hk => ?_, fun hflat => ?_⟩
  · exact SeriesAllOrders.orbit_all_orders hω
      (f := fun ε t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v))
      (Jf := smJ F q0 Vh ω A0') hε₁ hPQ hQP As hA0 A0' (smA1 F q0 Vh z) hRc hr hRb hJ' hs hbd
      hsr hk
  · have hv := physical_series_flat hω hPQ hQP As hA0 A0' (smA1 F q0 Vh z) hRc hr hRb hs hbd hsr
      hflat
    filter_upwards [hv, BlockAveraging.eventually_lt_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [funext (hJ' ε h0 h1.le y hy1 hy2 hy3)]
    exact hε

set_option maxHeartbeats 4000000 in
/-- **The nonlinear forced orbit of an analytic field at every order, level L0.** Under the
hypotheses of `analytic_orbit_all_orders_floquet` (on the first-order boundary `|λ₁| = |g/2|`,
`Re λ₁ < 0`; in particular on its degenerate part `Δ = 0`, where `κ₁ = 0`,
`analytic_kappa_low`), with `κₖ` the coefficients of the critical exponent of the power series
`R` of the variational matrix along the orbit: if `κ₁ = ⋯ = κ_{k−1} = 0` and `κₖ < 0`, for all
small `ε > 0` the forced periodic orbit `y` exists and is locally exponentially stable for the
nonlinear driven system; if `κₖ > 0`, it exists and is unstable from every initial time
(`ForcedOrbitSecond.smooth_orbit_L0`). If every `κₖ` vanishes, `−1` is an exact Floquet
multiplier of the orbit for every small `ε > 0` (real eigenvector, no multiplier of modulus `> 1`):
the linearization decides neither. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_all_orders
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * matX F q0 * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2) :
    ∃ R : ℕ → ℝ → Matrix X X ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' (smA1 F q0 Vh z)
          (fun ε t => ∑' n, ε ^ n • R n t) ω ε t) ∧
      ∃ c, 0 ≤ c ∧
        (∀ k, (∀ j < k, seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R)
            (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) j = 0) →
          (seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
              (expS As (2 * Real.pi / ω)) k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (F (q0.1 + y t,
                q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ),
                IsIntegralCurveOn x (fun t v => F (q0.1 + v,
                  q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v)) (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
              (expS As (2 * Real.pi / ω)) k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (F (q0.1 + y t,
                q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => F (q0.1 + v,
                  q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v)) (Icc s t) ∧
                ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖)) ∧
        ((∀ k, seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
            (expS As (2 * Real.pi / ω)) k = 0) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
            (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (F (q0.1 + y t,
              q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
            (∃ v : X → ℝ, v ≠ 0 ∧ Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
              (2 * Real.pi / ω) 0 *ᵥ v = -v) ∧
            ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) := by
  obtain ⟨R, hRc, hRb, hRJ, c, hc, hex, hverd, hflat⟩ :=
    analytic_orbit_all_orders_floquet hF hF0 hω hPQ hQP As hA0 hsr hz A0' hs hbd
  have hL0 := smooth_orbit_L0 (hF.contDiffAt (n := 3)) hF0 Vh hω A0' c
  refine ⟨R, hRc, hRb, hRJ, c, hc, fun k hk => ⟨fun hneg => ?_, fun hpos => ?_⟩, fun h0 => ?_⟩
  · filter_upwards [hex, (hverd k hk).1 hneg, hL0] with ε hεex hεst hεL0
    obtain ⟨y, hper, hbd', hode⟩ := hεex
    exact ⟨y, hper, hbd', hode, (hεL0 y hper hbd' hode).1 (hεst y hper hbd' hode)⟩
  · filter_upwards [hex, (hverd k hk).2 hpos, hL0] with ε hεex hεun hεL0
    obtain ⟨y, hper, hbd', hode⟩ := hεex
    exact ⟨y, hper, hbd', hode, (hεL0 y hper hbd' hode).2 (hεun y hper hbd' hode)⟩
  · filter_upwards [hex, hflat h0] with ε hεex hεfl
    obtain ⟨y, hper, hbd', hode⟩ := hεex
    exact ⟨y, hper, hbd', hode, hεfl y hper hbd' hode⟩

end Orbit

/-! ## The first coefficients are the second- and third-order data -/

section Low

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open ForcedOrbit (smooth_estimates smooth_link exists_bound_of_periodic_vec norm_prod_zero harm)
open ForcedOrbitSecond (smooth_h2_bound smooth_jac_lip smK smH2 smB2 continuous_smH2
  continuous_smB2 smH2_periodic)
open ForcedOrbitThird (smH3 smB3 smooth_h3_bound smooth_B3_bound continuous_smH3 smH3_periodic
  continuous_smB3)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A vector bounded by `K ε` for all small `ε > 0` vanishes. -/
@[tmio T, powerlib_foundation] theorem eq_zero_of_norm_le_mul {V : Type*}
    [NormedAddCommGroup V] {D : V} {K ε₃ : ℝ} (hε₃ : 0 < ε₃)
    (h : ∀ ε, 0 < ε → ε ≤ ε₃ → ‖D‖ ≤ K * ε) : D = 0 := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg D).trans (h ε₃ hε₃ le_rfl)
    exact nonneg_of_mul_nonneg_left this hε₃
  by_contra hD
  have hD0 : 0 < ‖D‖ := norm_pos_iff.2 hD
  set ε := min ε₃ (‖D‖ / (2 * (K + 1))) with hε
  have hε0 : 0 < ε := lt_min hε₃ (by positivity)
  have h1 := h ε hε0 (min_le_left _ _)
  have h2 : K * ε ≤ K * (‖D‖ / (2 * (K + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
  have h3 : K * (‖D‖ / (2 * (K + 1))) < ‖D‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

set_option maxHeartbeats 8000000 in
/-- **The first coefficients of the power series are the second- and third-order data.** For an
analytic field with the hypotheses of `ForcedOrbitAnalytic.jacobian_series` and `T`-periodic
second- and third-order forced responses `y₂`, `y₃` (`ẏ₂ = A y₂ + h₂`, `ẏ₃ = A y₃ + h₃`,
`ForcedOrbitSecond.smH2`, `ForcedOrbitThird.smH3`), every geometrically bounded `R` for which the
variational matrix along the small forced orbits is `A + ε(A₀' + Re{A₁ e^{jωt}}) +
ε² ∑ₙ εⁿ Rₙ(t)` has `R₀ = A₂ = D_x(∂ₓF)(q₀) y₂ + B₂` and `R₁ = A₃ = D_x(∂ₓF)(q₀) y₃ + B₃`: the
coefficients of `ForcedOrbitSecond.orbitMixed` and `RemainderThird.physThird` in
`ForcedOrbitThird.smooth_orbit_boundary_third_floquet` (comparison with the third-order
expansion `ForcedOrbitThird.orbit_variational_third` along the same orbits). -/
@[tmio T, powerlib_foundation] theorem jacobian_coeff_low {F : (X → ℝ) × ℝ → X → ℝ}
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
    {R : ℕ → ℝ → Matrix X X ℝ} {C r : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t) :
    R 0 = (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) ∧
      R 1 = (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) := by
  have hF5 : ContDiffAt ℝ 5 F q0 := hF.contDiffAt
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.contDiffAt
  have hF4 : ContDiffAt ℝ 4 F q0 := hF.contDiffAt
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  obtain ⟨K, ρ, ε0, -, KD, hK, hρ, hε0, -, hKD, hNc, hN0, hNL, hDx, hJc, -⟩ :=
    smooth_estimates hF3 hF0 Vh ω A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨r1, L1, hr1, hL1, hN2b⟩ := smooth_h2_bound hF3 hF0 Vh ω A0' z
  obtain ⟨r3, L3, hr3, hL3, hJLb⟩ := smooth_jac_lip hF3 Vh ω A0'
  obtain ⟨r4, L4, hr4, hL4, hN3b⟩ := smooth_h3_bound hF4 hF0 Vh ω A0' z y₂
  obtain ⟨r5, L5, hr5, hL5, hJ3b⟩ := smooth_B3_bound hF5 Vh ω A0' z y₂
  obtain ⟨Bh, hBh⟩ := exists_bound_of_periodic_vec (ForcedOrbit.continuous_harm z ω)
    (ForcedOrbit.harm_periodic z hω.ne') hT
  set Bk := max (max Bh |Vh|) 0 with hBkd
  have hBk0 : 0 ≤ Bk := le_max_right _ _
  have hBk : ∀ t, ‖smK z Vh ω t‖ ≤ Bk := fun t => by
    rw [smK, Prod.norm_def, Real.norm_eq_abs]
    refine max_le ((hBh t).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  obtain ⟨E0, hE0⟩ := exists_bound_of_periodic_vec hy₂c h₂yp hT
  set B2 := max E0 0 with hB2
  have hB2b : ∀ t, ‖y₂ t‖ ≤ B2 := fun t => (hE0 t).trans (le_max_left _ _)
  have hB20 : 0 ≤ B2 := le_max_right _ _
  set a := |Vh| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set ρ' := min ρ (r3 / 3) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by positivity)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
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
    have hρ'3 : ρ' ≤ r3 / 3 := min_le_right _ _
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
  have h := ForcedOrbitThird.orbit_variational_third hT hL hR hb hbp hK hρ'0 hε0'p hNc' hNp
    hN0' hNL' hpp hpd (continuous_smH2 F q0 Vh ω A0' z) (smH2_periodic F q0 Vh hω.ne' A0' z) hN₂
    h₂yp h₂d (continuous_smH3 F q0 Vh ω A0' z hy₂c) (smH3_periodic F q0 Vh hω.ne' A0' z h₂yp) hN₃
    h₃yp h₃d hKJ0 hKD hDx hJc' hJL hA₁ hA₂ (continuous_smB3 F q0 Vh ω z hy₂c) hJ₃
  simp only [smN_rhs] at h
  obtain ⟨c, ε1, CR, hc, hε1, R₄, -, hR₄b, hmain⟩ := h
  obtain ⟨ε₂, hε₂, hJ⟩ := exists_interval_of_eventually (hRJ c)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hRb 0 0)
  set ε₃ := min (min ε1 ε₂) (min 1 (1 / (2 * (r + 1)))) with hε₃
  have hε₃0 : 0 < ε₃ := lt_min (lt_min hε1 hε₂) (lt_min one_pos (by positivity))
  have hε₃1 : ε₃ ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₃2 : ε₃ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃3 : ε₃ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃4 : ε₃ ≤ 1 / (2 * (r + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set A₂ : ℝ → Matrix X X ℝ := fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t with hA₂d
  set A₃ : ℝ → Matrix X X ℝ := fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t with hA₃d
  set S₂ : ℝ → ℝ → Matrix X X ℝ := fun ε t => ∑' n, ε ^ n • R (n + 2) t with hS₂
  have key : ∀ t ε, 0 < ε → ε ≤ ε₃ →
      (A₂ t - R 0 t) + ε • (A₃ t - R 1 t) = ε ^ 2 • (S₂ ε t - R₄ ε t) ∧
        ‖S₂ ε t‖ ≤ 2 * C * r ^ 2 ∧ ‖R₄ ε t‖ ≤ CR := by
    intro t ε h0 h1
    have hεr : ε * r ≤ 1 / 2 := by
      have h := h1.trans hε₃4
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hεr' : |ε| * r < 1 := by rw [abs_of_pos h0]; linarith
    obtain ⟨⟨y, hyp, hyb, hyd⟩, hall⟩ := hmain ε h0 (h1.trans hε₃1)
    have E1 := congrFun (hall y hyp hyb hyd) t
    have E2 := hJ ε h0 (h1.trans hε₃2) y hyp (fun t => by rw [abs_of_pos h0]; exact hyb t) hyd t
    rw [physJR, BlockAveraging.physJ] at E2
    -- the series split
    have hg : Summable fun n => ε ^ n • R n t :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hεr').mul_left C)
        fun n => by
          rw [norm_smul, norm_pow, Real.norm_eq_abs]
          calc |ε| ^ n * ‖R n t‖ ≤ |ε| ^ n * (C * r ^ n) :=
                mul_le_mul_of_nonneg_left (hRb n t) (by positivity)
            _ = C * (|ε| * r) ^ n := by ring
    have hb2 : ∀ n, ‖ε ^ n • R (n + 2) t‖ ≤ C * r ^ 2 * (|ε| * r) ^ n := fun n => by
      rw [norm_smul, norm_pow, Real.norm_eq_abs]
      calc |ε| ^ n * ‖R (n + 2) t‖ ≤ |ε| ^ n * (C * r ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left (hRb _ t) (by positivity)
        _ = C * r ^ 2 * (|ε| * r) ^ n := by ring
    have hgeo := (hasSum_geometric_of_lt_one (by positivity) hεr').mul_left (C * r ^ 2)
    have hg2 : Summable fun n => ε ^ n • R (n + 2) t :=
      Summable.of_norm_bounded hgeo.summable hb2
    have hsplit : ∑' n, ε ^ n • R n t = R 0 t + ε • R 1 t + ε ^ 2 • S₂ ε t := by
      have h2 := (hasSum_nat_add_iff' 2).2 hg.hasSum
      have e : (fun n => ε ^ (n + 2) • R (n + 2) t) =
          fun n => ε ^ 2 • (ε ^ n • R (n + 2) t) := by
        funext n; rw [smul_smul, ← pow_add, add_comm]
      rw [e] at h2
      have hu := h2.unique (hg2.hasSum.const_smul (ε ^ 2))
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
        pow_one] at hu
      rw [hS₂]
      simp only
      rw [← hu]
      abel
    have hS₂b : ‖S₂ ε t‖ ≤ 2 * C * r ^ 2 := by
      refine (hg2.hasSum.norm_le_of_bounded hgeo hb2).trans ?_
      rw [abs_of_pos h0]
      have h1' : 0 < 1 - ε * r := by linarith
      rw [mul_inv_le_iff₀ h1']
      nlinarith [mul_nonneg hC0 (sq_nonneg r)]
    refine ⟨?_, hS₂b, hR₄b ε h0 (h1.trans hε₃1) t⟩
    rw [hsplit, ← hlink t] at E2
    have E := E1.symm.trans E2
    have hz2 : ε ^ 2 • ((A₂ t - R 0 t) + ε • (A₃ t - R 1 t) - ε ^ 2 • (S₂ ε t - R₄ ε t)) = 0 := by
      simp only [hA₂d, hA₃d]
      linear_combination (norm := module) E
    rcases smul_eq_zero.1 hz2 with h | h
    · exact absurd h (by positivity)
    · exact sub_eq_zero.1 h
  have h0eq : ∀ t, R 0 t = A₂ t := fun t => by
    refine (sub_eq_zero.1 (eq_zero_of_norm_le_mul (K := ‖A₃ t - R 1 t‖ + 2 * C * r ^ 2 + CR)
      hε₃0 fun ε h0 h1 => ?_)).symm
    obtain ⟨hk, hS, hR4⟩ := key t ε h0 h1
    have hε1' : ε ≤ 1 := h1.trans hε₃3
    rw [show A₂ t - R 0 t = ε ^ 2 • (S₂ ε t - R₄ ε t) - ε • (A₃ t - R 1 t) by
      rw [← hk]; abel]
    calc ‖ε ^ 2 • (S₂ ε t - R₄ ε t) - ε • (A₃ t - R 1 t)‖
        ≤ ‖ε ^ 2 • (S₂ ε t - R₄ ε t)‖ + ‖ε • (A₃ t - R 1 t)‖ := norm_sub_le _ _
      _ ≤ ε ^ 2 * (2 * C * r ^ 2 + CR) + ε * ‖A₃ t - R 1 t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg h0.le]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add hS hR4)
      _ ≤ (‖A₃ t - R 1 t‖ + 2 * C * r ^ 2 + CR) * ε := by
          have hCR : 0 ≤ CR := (norm_nonneg _).trans (hR₄b ε₃ hε₃0 hε₃1 0)
          have : ε ^ 2 * (2 * C * r ^ 2 + CR) ≤ ε * (2 * C * r ^ 2 + CR) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          nlinarith
  have h1eq : ∀ t, R 1 t = A₃ t := fun t => by
    refine (sub_eq_zero.1 (eq_zero_of_norm_le_mul (K := 2 * C * r ^ 2 + CR)
      hε₃0 fun ε h0 h1 => ?_)).symm
    obtain ⟨hk, hS, hR4⟩ := key t ε h0 h1
    rw [h0eq t, sub_self, zero_add] at hk
    have hk' : A₃ t - R 1 t = ε • (S₂ ε t - R₄ ε t) := by
      have h' : ε • (A₃ t - R 1 t - ε • (S₂ ε t - R₄ ε t)) = 0 := by
        rw [smul_sub, hk, smul_smul, ← pow_two, sub_self]
      rcases smul_eq_zero.1 h' with h | h
      · exact absurd h h0.ne'
      · exact sub_eq_zero.1 h
    rw [hk', norm_smul, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hS hR4)) h0.le
  exact ⟨funext h0eq, funext h1eq⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A property holding on a right neighbourhood of `0` holds on an interval `(0, ε₁]`. -/
@[tmio T, powerlib_foundation] theorem exists_interval_of_eventually_gt {p : ℝ → Prop}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε) : ∃ ε₁, 0 < ε₁ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → p ε := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_interval_of_eventually (eventually_nhdsWithin_iff.1 h)
  exact ⟨ε₁, hε₁, fun ε h0 h2 => h1 ε h0 h2 h0⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **Coefficients of power series in `ε` are unique**: two geometrically bounded series
`∑ₙ εⁿ aₙ`, `∑ₙ εⁿ bₙ` that agree for `0 < ε ≤ ε₁` have `aₙ = bₙ` (strong induction: after the
common first `m` terms, `aₘ − bₘ = −ε ∑ₙ εⁿ (aₙ₊ₘ₊₁ − bₙ₊ₘ₊₁) = O(ε)`). -/
@[tmio T, powerlib_foundation] theorem coeff_eq_of_tsum_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {a b : ℕ → V} {C r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ n, ‖a n‖ ≤ C * r ^ n)
    (hb : ∀ n, ‖b n‖ ≤ C * r ^ n) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (h : ∀ ε, 0 < ε → ε ≤ ε₁ → ∑' n, ε ^ n • a n = ∑' n, ε ^ n • b n) : a = b := by
  set D : ℕ → V := fun n => a n - b n with hD
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
  have hDb : ∀ n, ‖D n‖ ≤ 2 * C * r ^ n := fun n => by
    have := norm_sub_le (a n) (b n); simp only [hD]; linarith [ha n, hb n]
  set ε₂ := min ε₁ (1 / (2 * (r + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₁ (by positivity)
  have hsm : ∀ ε, 0 < ε → ε ≤ ε₂ → ∀ m, Summable (fun n => ε ^ n • D (n + m)) ∧
      ‖∑' n, ε ^ n • D (n + m)‖ ≤ 2 * C * r ^ m * 2 := by
    intro ε h0 h1 m
    have hεr : ε * r ≤ 1 / 2 := by
      have h' := h1.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h'
      nlinarith
    have hb' : ∀ n, ‖ε ^ n • D (n + m)‖ ≤ 2 * C * r ^ m * (ε * r) ^ n := fun n => by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg h0.le]
      calc ε ^ n * ‖D (n + m)‖ ≤ ε ^ n * (2 * C * r ^ (n + m)) :=
            mul_le_mul_of_nonneg_left (hDb _) (by positivity)
        _ = 2 * C * r ^ m * (ε * r) ^ n := by ring
    have hgeo := (hasSum_geometric_of_lt_one (by positivity) (by linarith : ε * r < 1)).mul_left
      (2 * C * r ^ m)
    have hs := Summable.of_norm_bounded hgeo.summable hb'
    refine ⟨hs, (hs.hasSum.norm_le_of_bounded hgeo hb').trans ?_⟩
    have h1' : 0 < 1 - ε * r := by linarith
    rw [mul_inv_le_iff₀ h1']
    nlinarith [mul_nonneg hC (pow_nonneg hr m)]
  have hzero : ∀ ε, 0 < ε → ε ≤ ε₂ → ∑' n, ε ^ n • D n = 0 := by
    intro ε h0 h1
    have ha' : Summable fun n => ε ^ n • a n := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
        (show ε * r < 1 by
          have h' := h1.trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at h'
          nlinarith)).mul_left C) fun n => ?_
      rw [norm_smul, norm_pow, Real.norm_of_nonneg h0.le]
      calc ε ^ n * ‖a n‖ ≤ ε ^ n * (C * r ^ n) := mul_le_mul_of_nonneg_left (ha n) (by positivity)
        _ = C * (ε * r) ^ n := by ring
    have hab : (fun n => ε ^ n • D n) = fun n => ε ^ n • a n - ε ^ n • b n := by
      funext n; simp only [hD, smul_sub]
    have hb'' : Summable fun n => ε ^ n • b n := by
      have e : (fun n => ε ^ n • b n) = fun n => ε ^ n • a n - ε ^ n • D n := by
        funext n; simp only [hD, smul_sub, sub_sub_cancel]
      rw [e]; exact ha'.sub (by simpa using (hsm ε h0 h1 0).1)
    rw [hab, ha'.tsum_sub hb'', h ε h0 (h1.trans (min_le_left _ _)), sub_self]
  suffices hm : ∀ m, D m = 0 from funext fun m => sub_eq_zero.1 (hm m)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    refine eq_zero_of_norm_le_mul (K := 2 * C * r ^ (m + 1) * 2) hε₂0 fun ε h0 h1 => ?_
    obtain ⟨hs0, -⟩ := hsm ε h0 h1 0
    obtain ⟨hsm', -⟩ := hsm ε h0 h1 m
    obtain ⟨-, hbd⟩ := hsm ε h0 h1 (m + 1)
    have hs0' : Summable fun n => ε ^ n • D n := by simpa using hs0
    -- the first `m` terms vanish
    have e1 := (hs0'.sum_add_tsum_nat_add m).symm
    rw [hzero ε h0 h1, Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.1 hi),
      smul_zero]), zero_add] at e1
    have e2 : (fun n => ε ^ (n + m) • D (n + m)) = fun n => ε ^ m • (ε ^ n • D (n + m)) := by
      funext n; rw [smul_smul, ← pow_add, add_comm m n]
    rw [e2, hsm'.tsum_const_smul] at e1
    have e3 : ∑' n, ε ^ n • D (n + m) = 0 := by
      rcases smul_eq_zero.1 e1.symm with h' | h'
      · exact absurd h' (pow_ne_zero _ h0.ne')
      · exact h'
    rw [hsm'.tsum_eq_zero_add] at e3
    have e4 : (fun n => ε ^ (n + 1) • D (n + 1 + m)) = fun n => ε • (ε ^ n • D (n + (m + 1))) := by
      funext n; rw [smul_smul, pow_succ, mul_comm, show n + 1 + m = n + (m + 1) by ring]
    have hsm1 : Summable fun n => ε ^ n • D (n + (m + 1)) := (hsm ε h0 h1 (m + 1)).1
    rw [e4, hsm1.tsum_const_smul, pow_zero, one_smul, zero_add] at e3
    rw [eq_neg_of_add_eq_zero_left e3, norm_neg, norm_smul, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd h0.le

/-- **The coefficients `Rₙ` are unique.** Two geometrically bounded families `R`, `R'` for which
the variational matrix along the small forced orbits of an analytic field is
`A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` coincide (`coeff_eq_of_tsum_eq` along the orbit of
`analytic_orbit_ball`): the coefficients `κₖ` of `analytic_orbit_all_orders_floquet` and
`smooth_orbit_all_orders` are determined by the field. -/
@[tmio T, powerlib_foundation] theorem jacobian_series_unique {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) (Vh : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) (A1 : Matrix X X ℂ)
    {R R' : ℕ → ℝ → Matrix X X ℝ} {C r C' r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) (hRb' : ∀ n t, ‖R' n t‖ ≤ C' * r' ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' A1
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t)
    (hRJ' : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' A1
        (fun ε t => ∑' n, ε ^ n • R' n t) ω ε t) : R = R' := by
  obtain ⟨c, -, hex⟩ := analytic_orbit_ball hF hF0 Vh hω A0' hL hR
  obtain ⟨ε₀, hε₀, hex'⟩ := exists_interval_of_eventually_gt hex
  obtain ⟨ε₁, hε₁, hJ⟩ := exists_interval_of_eventually (hRJ c)
  obtain ⟨ε₂, hε₂, hJ'⟩ := exists_interval_of_eventually (hRJ' c)
  set ε₃ := min ε₀ (min ε₁ ε₂) with hε₃
  have hε₃0 : 0 < ε₃ := lt_min hε₀ (lt_min hε₁ hε₂)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hRb 0 0)
  have hC' : 0 ≤ C' := by simpa using (norm_nonneg _).trans (hRb' 0 0)
  have hbd : ∀ (D s : ℝ), 0 ≤ s → D ≤ max C C' → s ≤ max r r' → ∀ n : ℕ,
      D * s ^ n ≤ max C C' * max r r' ^ n := fun D s hs hD hs' n =>
    mul_le_mul hD (pow_le_pow_left₀ hs hs' n) (by positivity) (le_max_of_le_left hC)
  funext n t
  have hS : ∀ ε, 0 < ε → ε ≤ ε₃ → ∑' n, ε ^ n • R n t = ∑' n, ε ^ n • R' n t := by
    intro ε h0 h1
    obtain ⟨y, hyp, hyb, hyd⟩ := hex' ε h0 (h1.trans (min_le_left _ _))
    have hyb' : ∀ t, ‖y t‖ ≤ c * |ε| := fun t => by rw [abs_of_pos h0]; exact hyb t
    have e1 := hJ ε h0 (h1.trans ((min_le_right _ _).trans (min_le_left _ _))) y hyp hyb' hyd t
    have e2 := hJ' ε h0 (h1.trans ((min_le_right _ _).trans (min_le_right _ _))) y hyp hyb' hyd t
    rw [e1, physJR, physJR, add_right_inj] at e2
    exact smul_right_injective (Matrix X X ℝ) (pow_ne_zero 2 h0.ne') e2
  have := coeff_eq_of_tsum_eq (a := fun n => R n t) (b := fun n => R' n t)
    (le_max_of_le_left hr : (0 : ℝ) ≤ max r r')
    (fun n => (hRb n t).trans (hbd C r hr (le_max_left _ _) (le_max_left _ _) n))
    (fun n => (hRb' n t).trans (hbd C' r' hr' (le_max_right _ _) (le_max_right _ _) n))
    hε₃0 hS
  exact congrFun this n

/-- **The first two coefficients of the critical exponent are `Δ` and `Δ₃`.** For an analytic
field on the first-order boundary data of `analytic_orbit_all_orders_floquet` (modal
coordinates, `σ = −Re λ₁ > 0`) with `T`-periodic second- and third-order responses `y₂`, `y₃`,
and any geometrically bounded `R` for which the variational matrix along the small forced orbits
is `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)`:
`κ₁ = −Δ/(2σ)` with `Δ = ForcedOrbitSecond.orbitMixed P Q A_s ω A₀' A₁ A₂` (the quantity of
`ForcedOrbitSecond.smooth_orbit_boundary_floquet`), and on `Δ = 0`, `κ₂ = −Δ₃/(2σT)` with
`Δ₃ = RemainderThird.physThird P Q A_s ω A₀' A₁ A₂ A₃` (the quantity of
`ForcedOrbitThird.smooth_orbit_boundary_third_floquet`). In particular `Δ = Δ₃ = 0` gives
`κ₁ = κ₂ = 0`: the orbit is decided by the first nonvanishing `κₖ`, `k ≥ 3`
(`smooth_orbit_all_orders`). -/
@[tmio T, powerlib_foundation] theorem analytic_kappa_low {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : AnalyticAt ℝ F q0) (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * matX F q0 * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (matX F q0 *ᵥ y₃ t + smH3 F q0 Vh ω A0' z y₂ t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    {R : ℕ → ℝ → Matrix X X ℝ} (hRc : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
        ε • (A0' *ᵥ y t)) t) →
      ∀ t, smJ F q0 Vh ω A0' ε t (y t) = physJR (matX F q0) A0' (smA1 F q0 Vh z)
        (fun ε t => ∑' n, ε ^ n • R n t) ω ε t) :
    seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω)) 1 =
      -(ForcedOrbitSecond.orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
          (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) /
        (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)) ∧
    (ForcedOrbitSecond.orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
        (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) = 0 →
      seriesKappa (physSeries P Q As ω A0' (smA1 F q0 Vh z) R) (2 * Real.pi / ω)
          (expS As (2 * Real.pi / ω)) 2 =
        -(RemainderThird.physThird P Q As ω A0' (smA1 F q0 Vh z)
            (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t)
            (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) /
          (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re *
            (2 * Real.pi / ω)))) := by
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨h0, h1⟩ := jacobian_coeff_low hF hF0 hω A0' hL hR hz h₂yp h₂d h₃yp h₃d hr hRb hRJ
  have h := SeriesAllOrders.physSeries_kappa_low hω P Q As A0' (smA1 F q0 Vh z) hRc hr hRb hs
  rw [h0, h1] at h
  exact h

end Low

end powerlib.ParametricResonance.SmoothAllOrders
