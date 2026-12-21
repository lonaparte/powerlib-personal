import theorem.Periodic.CriticalCycles

/-! # A pair of critical multipliers `e^{±iθ}` of a cycle: flows on `ℝ⁴` where they decide nothing

`theorem/Map/NeimarkSacker.lean` shows on planar maps that the multipliers `μ, μ̄` (`|μ| = 1`)
decide nothing and that `c₁ = 0` leaves it open. This module realizes both counterexamples by
periodic orbits of autonomous polynomial fields on `ℝ⁴ = ℂ²`,

  `ż₁ = J z₁ + (1 − |z₁|²) z₁`,  `ż₂ = ω J z₂ + c |z₂|^{2p} (1 − |z₂|²) z₂`  (`nsField ω c p`):

a planar cycle `|z₁| = 1` (`θ̇₁ = 1`, `ṡ₁ = 2 s₁ (1 − s₁)`) times a transverse rotation by `ω` with
the radial law `ṡ₂ = 2 c s₂^{p+1} (1 − s₂)` (`s = |z|²`). The cycle is `nsCycle(t) =
(cos t, sin t, 0, 0)`, of period `T = 2π`.

* **The multipliers** (`monodromy_nsField`, `fundMat_two_pi`): for every `c` and `p ≥ 1` the field
  has the derivative `varMat ω t` along the cycle (`J − 2 u uᵀ` on `z₁`, `ω J` on `z₂`,
  `hasFDerivAt_nsField`), the fundamental matrix is `diag(R(t) diag(e^{−2t}, 1), R(ω t))`
  (`hasDerivAt_fundMat`), and the monodromy is `diag(e^{−4π}, 1) ⊕ R(2πω)`: the multipliers
  `1`, `e^{−2T}` and `e^{±iθ}`, `θ = 2πω`, the same for every `c`.
* **`p = 1`, the cubic term `c |z₂|² z₂`** (the first Lyapunov coefficient of the transverse
  return map is `2π c`): `c < 0` orbitally stable and attracting (`orbit_stable_nsField`,
  `orbit_attracts_nsField`), `c > 0` orbitally unstable (`orbit_unstable_nsField`), `c = 0`
  orbitally stable and not attracting (`orbit_not_attracts_nsField_zero`).
* **`p = 2`, the quintic term `c |z₂|⁴ z₂`** (no cubic term, the first Lyapunov coefficient is
  `0`): the same theorems give opposite verdicts for `c = −1` and `c = 1`
  (`ns_cycles_undecided`, which collects the solution, the explicit monodromy and the verdicts for
  every `p`).
* The factor `1 − |z₂|²` keeps the solutions global: with `ż₂ = ω J z₂ + c |z₂|² z₂`, `c > 0`,
  every solution with `z₂(0) ≠ 0` blows up in finite time, so no solution on `[0, ∞)` leaves the
  cycle, and the orbital instability of the library (which quantifies over solutions on `[0, ∞)`)
  would fail; the factor changes the field only at order `|z₂|^{2p+3}`.

Scope.
* `ℝ⁴ = Fin 4 → ℝ` with the sup norm, solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`),
  orbital distance `Metric.infDist` to the cycle, multipliers through `Periodic.monodromy` of
  `Periodic.variationalMatrix`; the planar lemmas of `theorem/Periodic/CriticalCycles.lean`
  (the radial law, Lyapunov functions along solutions, existence from a bounded sublevel set).
* The return map is computed along every solution in
  `theorem/Periodic/NeimarkSackerCyclesReturn.lean` (`NeimarkSackerCyclesReturn.nsField_return`):
  the solution is back on the ray of `z₁(0)` at time `2π`, and
  `z₂ ↦ e^{iθ} z₂ (1 + 2π c |z₂|^{2p}) + O(|z₂|^{2p+3})`, so `ℓ₁ = 2π c` for `p = 1`. The
  algebraic rate `|z₂(t)|² ~ 1/(2|c| p t)^{1/p}` of the flow is
  `NeimarkSackerCyclesReturn.tendsto_mul_sqr_pow` (for planar maps in normal form,
  `theorem/Map/NeimarkSackerRate.lean`); along every solution of the field it is
  `NeimarkSackerCyclesRate.nsField_transverse_flow`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the Poincaré map
of a cycle), §4.7 (the Neimark–Sacker normal form); Hirsch, Smale and Devaney, *Differential
Equations, Dynamical Systems, and an Introduction to Chaos*, Ch. 8 (planar systems in polar
coordinates); the open item of `theorem/Map/NeimarkSacker.lean` (the counterexamples are planar
maps) and the wave-10 report (the flow realization of the complex-pair counterexamples).

Results.
* The fields and the cycle: `pr1`, `pr2`, `join`, `pr1_apply`, `pr2_apply`, `join_pr`,
  `pr1_join`, `pr2_join`, `nsField`, `nsCycle`, `nsCycle_periodic`, `hasDerivAt_nsCycle`,
  `isIntegralCurveOn_pr`, `isIntegralCurveOn_join`.
* The distance: `norm_pr1_le`, `norm_pr2_le`, `norm_join_le`, `norm_pr2_le_infDist`,
  `infDist_le`, `lt_of_infDist_lt`.
* The radial laws: `sq_norm_le_sqr`, `sqr_le`, `sqr_nonneg`, `sqr_le_of_nonpos`,
  `tendsto_sqr_of_neg`, `sqr_eq_of_zero`, `tendsto_sqr_cycle`.
* The verdicts: `orbit_stable_nsField`, `orbit_attracts_nsField`,
  `orbit_not_attracts_nsField_zero`, `orbit_unstable_nsField`, **`ns_cycles_undecided`**.
* The multipliers: `varMat`, `fundMat`, `hasFDerivAt_nsField`, `variationalMatrix_nsField`,
  `hasDerivAt_fundMat`, `norm_le_of_entries`, **`monodromy_nsField`**, `fundMat_two_pi`.

Corrections.
None: realizations of the planar counterexamples of `theorem/Map/NeimarkSacker.lean`. The
transverse law of the brief, `ż = (iθ/T) z + c |z|² z`, is used with the factor `1 − |z|²` (same
jet to order `2p + 1`), for global solutions.

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a cycle in `ℝ⁴`).
-/

noncomputable section
namespace powerlib.Periodic.NeimarkSackerCycles

open Set Matrix Function Filter Topology CriticalCycles
open scoped Matrix.Norms.Operator

/-! ## The fields on `ℝ⁴` and the cycle -/

/-- The first planar coordinate `z₁ = (x₀, x₁)` of `ℝ⁴`. -/
def pr1 : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj (![0, 1] i)

/-- The second planar coordinate `z₂ = (x₂, x₃)` of `ℝ⁴`. -/
def pr2 : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj (![2, 3] i)

/-- The point `(z₁, z₂)` of `ℝ⁴`. -/
def join (a b : Fin 2 → ℝ) : Fin 4 → ℝ := ![a 0, a 1, b 0, b 1]

@[simp, tmio T, powerlib_foundation] theorem pr1_apply (x : Fin 4 → ℝ) (i : Fin 2) :
    pr1 x i = x (![0, 1] i) := rfl

@[simp, tmio T, powerlib_foundation] theorem pr2_apply (x : Fin 4 → ℝ) (i : Fin 2) :
    pr2 x i = x (![2, 3] i) := rfl

@[tmio T, powerlib_foundation] theorem join_pr (x : Fin 4 → ℝ) : join (pr1 x) (pr2 x) = x := by
  funext i; fin_cases i <;> rfl

@[tmio T, powerlib_foundation] theorem pr1_join (a b : Fin 2 → ℝ) : pr1 (join a b) = a := by
  funext i; fin_cases i <;> rfl

@[tmio T, powerlib_foundation] theorem pr2_join (a b : Fin 2 → ℝ) : pr2 (join a b) = b := by
  funext i; fin_cases i <;> rfl

/-- **The fields** `ż₁ = J z₁ + (1 − |z₁|²) z₁`, `ż₂ = ω J z₂ + c |z₂|^{2p} (1 − |z₂|²) z₂` on
`ℝ⁴ = ℂ²`: a planar cycle `|z₁| = 1` (radial law `ṡ₁ = 2 s₁ (1 − s₁)`) times a transverse
rotation by `ω` with the radial law `ṡ₂ = 2 c s₂^{p+1} (1 − s₂)` (`p = 1`: the cubic term
`c |z₂|² z₂`; `p = 2`: the quintic term `c |z₂|⁴ z₂`, no cubic term). -/
def nsField (ω c : ℝ) (p : ℕ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  join (planarField (fun _ => 1) (fun s => 1 - s) (pr1 x))
    (planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s)) (pr2 x))

/-- The cycle `t ↦ (cos t, sin t, 0, 0)`, of period `2π`. -/
def nsCycle (t : ℝ) : Fin 4 → ℝ := join (unitCycle t) 0

@[tmio T, powerlib_foundation] theorem nsCycle_periodic : Periodic nsCycle (2 * Real.pi) :=
  fun t => by rw [nsCycle, nsCycle, unitCycle_periodic t]

@[tmio T, powerlib_foundation] theorem hasDerivAt_nsCycle (ω c : ℝ) (p : ℕ) (t : ℝ) :
    HasDerivAt nsCycle (nsField ω c p (nsCycle t)) t := by
  have h1 := hasDerivAt_unitCycle (ω := fun _ => 1) (g := fun s => 1 - s) rfl (by norm_num) t
  have h2 : planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s)) (0 : Fin 2 → ℝ) = 0 := by
    simp [planarField]
  have hv : nsField ω c p (nsCycle t) =
      join (planarField (fun _ => 1) (fun s => 1 - s) (unitCycle t)) 0 := by
    rw [nsField, nsCycle, pr1_join, pr2_join, h2]
  rw [hv]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hasDerivAt_pi.1 h1) 0
  · exact (hasDerivAt_pi.1 h1) 1
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- The components of a solution are solutions of the two planar fields. -/
@[tmio T, powerlib_foundation] theorem isIntegralCurveOn_pr {ω c : ℝ} {p : ℕ}
    {x : ℝ → Fin 4 → ℝ} (hx : IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0)) :
    IsIntegralCurveOn (fun t => pr1 (x t)) (fun _ => planarField (fun _ => 1) (fun s => 1 - s))
      (Ici 0) ∧
    IsIntegralCurveOn (fun t => pr2 (x t))
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := pr1.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    simp only [nsField, pr1_join] at this
    exact this
  · have := pr2.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    simp only [nsField, pr2_join] at this
    exact this

/-- Solutions of the two planar fields form a solution. -/
@[tmio T, powerlib_foundation] theorem isIntegralCurveOn_join {ω c : ℝ} {p : ℕ}
    {y₁ y₂ : ℝ → Fin 2 → ℝ}
    (h₁ : IsIntegralCurveOn y₁ (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0))
    (h₂ : IsIntegralCurveOn y₂
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0)) :
    IsIntegralCurveOn (fun t => join (y₁ t) (y₂ t)) (fun _ => nsField ω c p) (Ici 0) := by
  intro t ht
  show HasDerivWithinAt _ (nsField ω c p (join (y₁ t) (y₂ t))) _ _
  rw [nsField, pr1_join, pr2_join]
  refine hasDerivWithinAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hasDerivWithinAt_pi.1 (h₁ t ht)) 0
  · exact (hasDerivWithinAt_pi.1 (h₁ t ht)) 1
  · exact (hasDerivWithinAt_pi.1 (h₂ t ht)) 0
  · exact (hasDerivWithinAt_pi.1 (h₂ t ht)) 1

/-! ## The distance to the cycle -/

@[tmio T, powerlib_foundation] theorem norm_pr1_le (x : Fin 4 → ℝ) : ‖pr1 x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun _ => norm_le_pi_norm x _

@[tmio T, powerlib_foundation] theorem norm_pr2_le (x : Fin 4 → ℝ) : ‖pr2 x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun _ => norm_le_pi_norm x _

@[tmio T, powerlib_foundation] theorem norm_join_le (a b : Fin 2 → ℝ) :
    ‖join a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · exact (norm_le_pi_norm a 0).trans (le_add_of_nonneg_right (norm_nonneg b))
  · exact (norm_le_pi_norm a 1).trans (le_add_of_nonneg_right (norm_nonneg b))
  · exact (norm_le_pi_norm b 0).trans (le_add_of_nonneg_left (norm_nonneg a))
  · exact (norm_le_pi_norm b 1).trans (le_add_of_nonneg_left (norm_nonneg a))

/-- The transverse part is below the distance to the cycle. -/
@[tmio T, powerlib_foundation] theorem norm_pr2_le_infDist (x : Fin 4 → ℝ) :
    ‖pr2 x‖ ≤ Metric.infDist x (range nsCycle) := by
  refine (Metric.le_infDist (range_nonempty nsCycle)).2 ?_
  rintro _ ⟨t, rfl⟩
  have h : pr2 x = pr2 (x - nsCycle t) := by rw [map_sub, nsCycle, pr2_join, sub_zero]
  rw [h, dist_eq_norm]
  exact norm_pr2_le _

/-- The distance to the cycle is at most the planar distance of `z₁` to the circle plus `‖z₂‖`. -/
@[tmio T, powerlib_foundation] theorem infDist_le (x : Fin 4 → ℝ) :
    Metric.infDist x (range nsCycle) ≤
      Metric.infDist (pr1 x) (range unitCycle) + ‖pr2 x‖ := by
  have key : ∀ t, Metric.infDist x (range nsCycle) ≤ dist (pr1 x) (unitCycle t) + ‖pr2 x‖ := by
    intro t
    refine (Metric.infDist_le_dist_of_mem (mem_range_self t)).trans ?_
    rw [dist_eq_norm, dist_eq_norm, nsCycle]
    have : x - join (unitCycle t) 0 = join (pr1 x - unitCycle t) (pr2 x) := by
      funext i; fin_cases i <;> simp [join]
    rw [this]
    exact norm_join_le _ _
  have h : Metric.infDist x (range nsCycle) - ‖pr2 x‖ ≤
      Metric.infDist (pr1 x) (range unitCycle) := by
    refine (Metric.le_infDist (range_nonempty unitCycle)).2 fun y hy => ?_
    obtain ⟨t, rfl⟩ := hy
    linarith [key t]
  linarith

/-- A point within `δ` of the cycle has both components within `δ`. -/
@[tmio T, powerlib_foundation] theorem lt_of_infDist_lt {x : Fin 4 → ℝ} {δ : ℝ}
    (hx : Metric.infDist x (range nsCycle) < δ) :
    Metric.infDist (pr1 x) (range unitCycle) < δ ∧ ‖pr2 x‖ < δ := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (Metric.infDist_lt_iff (range_nonempty nsCycle)).1 hx
  rw [dist_eq_norm] at ht
  refine ⟨?_, (norm_pr2_le_infDist x).trans_lt hx⟩
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (mem_range_self t)) ?_
  rw [dist_eq_norm]
  have : pr1 x - unitCycle t = pr1 (x - nsCycle t) := by rw [map_sub, nsCycle, pr1_join]
  rw [this]
  exact (norm_pr1_le _).trans_lt ht

/-! ## The radial laws along the solutions -/

@[tmio T, powerlib_foundation] theorem sq_norm_le_sqr (z : Fin 2 → ℝ) : ‖z‖ ^ 2 ≤ sqr z := by
  have h : ‖z‖ ≤ Real.sqrt (sqr z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      simp only [sqr]; nlinarith [sq_nonneg (z 1)]
    · rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      simp only [sqr]; nlinarith [sq_nonneg (z 0)]
  have h0 : 0 ≤ sqr z := by simp only [sqr]; positivity
  calc ‖z‖ ^ 2 ≤ Real.sqrt (sqr z) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h 2
    _ = sqr z := Real.sq_sqrt h0

@[tmio T, powerlib_foundation] theorem sqr_le (z : Fin 2 → ℝ) : sqr z ≤ 2 * ‖z‖ ^ 2 := by
  have h0 : |z 0| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z 0
  have h1 : |z 1| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z 1
  have e0 : z 0 ^ 2 = |z 0| ^ 2 := (sq_abs _).symm
  have e1 : z 1 ^ 2 = |z 1| ^ 2 := (sq_abs _).symm
  simp only [sqr]
  rw [e0, e1]
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]

@[tmio T, powerlib_foundation] theorem sqr_nonneg (z : Fin 2 → ℝ) : 0 ≤ sqr z := by
  simp only [sqr]; positivity

/-- **The transverse law, `c ≤ 0`.** Along a solution of `ż₂ = ω J z₂ + c |z₂|^{2p} (1 − |z₂|²) z₂`
with `|z₂(0)|² < 1`, `|z₂|²` does not increase. -/
@[tmio T, powerlib_foundation] theorem sqr_le_of_nonpos {ω c : ℝ} {p : ℕ} (hc : c ≤ 0)
    {y : ℝ → Fin 2 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s)))
      (Ici 0)) (h0 : sqr (y 0) < 1) : ∀ t, 0 ≤ t → sqr (y t) ≤ sqr (y 0) := by
  refine le_of_deriv_nonpos_of_lt (φ := fun t => sqr (y t))
    (φ' := fun t => 2 * (c * sqr (y t) ^ p * (1 - sqr (y t))) * sqr (y t))
    ((contDiff_sqr.continuous).comp_continuousOn hy.continuousOn)
    (fun t ht => ((hasDerivWithinAt_sqr hy ht).mono (Ici_subset_Ici.2 ht))) (fun t _ ht => ?_) h0
  have hs := sqr_nonneg (y t)
  have : 0 ≤ sqr (y t) ^ p * (1 - sqr (y t)) * sqr (y t) :=
    mul_nonneg (mul_nonneg (pow_nonneg hs p) (by linarith)) hs
  nlinarith

/-- **The transverse law, `c < 0`: attraction.** `|z₂(t)|² → 0` when `|z₂(0)|² < 1`. -/
@[tmio T, powerlib_foundation] theorem tendsto_sqr_of_neg {ω c : ℝ} {p : ℕ} (hc : c < 0)
    {y : ℝ → Fin 2 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s)))
      (Ici 0)) (h0 : sqr (y 0) < 1) : Tendsto (fun t => sqr (y t)) atTop (𝓝 0) := by
  have hle := sqr_le_of_nonpos hc.le hy h0
  -- once below `ε` the law keeps it below
  have hstay : ∀ ε > 0, ∀ t₀, 0 ≤ t₀ → sqr (y t₀) < ε → ∀ t, t₀ ≤ t → sqr (y t) < ε := by
    intro ε _ t₀ ht₀ hε t ht
    have htail := isIntegralCurveOn_tail hy ht₀
    have h0' : sqr (y (0 + t₀)) < 1 := by simpa using (hle t₀ ht₀).trans_lt h0
    have := sqr_le_of_nonpos hc.le htail (by simpa using h0') (t - t₀) (by linarith)
    simp only [sub_add_cancel, zero_add] at this
    exact this.trans_lt hε
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hne
  push Not at hne
  -- `sqr ≥ ε` on `[0, ∞)`
  have hge : ∀ t, 0 ≤ t → ε ≤ sqr (y t) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨t₁, ht₁, hd⟩ := hne (t + 1)
    have := hstay ε hε t ht hlt t₁ (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sqr_nonneg _)] at hd
    linarith
  set κ := -c * ε ^ (p + 1) * (1 - sqr (y 0)) with hκ
  have hκ0 : 0 < κ := by
    have : 0 < 1 - sqr (y 0) := by linarith
    have : 0 < ε ^ (p + 1) := by positivity
    have : 0 < -c := by linarith
    positivity
  have hdec : ∀ t, 0 ≤ t → sqr (y t) + 2 * κ * t ≤ sqr (y 0) + 2 * κ * 0 := by
    refine le_of_deriv_nonpos_of_lt (c' := sqr (y 0) + 1) (φ := fun t => sqr (y t) + 2 * κ * t)
      (φ' := fun t => 2 * (c * sqr (y t) ^ p * (1 - sqr (y t))) * sqr (y t) + 2 * κ)
      (((contDiff_sqr.continuous).comp_continuousOn hy.continuousOn).add
        (continuous_const.mul continuous_id).continuousOn)
      (fun t ht => (((hasDerivWithinAt_sqr hy ht).mono (Ici_subset_Ici.2 ht)).fun_add
        (((hasDerivAt_id t).const_mul (2 * κ)).hasDerivWithinAt.congr_deriv (by ring))))
      (fun t ht _ => ?_) (by simp)
    have h1 := hge t ht
    have h2 := hle t ht
    have hs := sqr_nonneg (y t)
    have hpow : ε ^ (p + 1) ≤ sqr (y t) ^ (p + 1) := pow_le_pow_left₀ hε.le h1 _
    have h3 : 1 - sqr (y 0) ≤ 1 - sqr (y t) := by linarith
    have h4 : ε ^ (p + 1) * (1 - sqr (y 0)) ≤ sqr (y t) ^ (p + 1) * (1 - sqr (y t)) :=
      mul_le_mul hpow h3 (by linarith) (pow_nonneg hs _)
    have e : 2 * (c * sqr (y t) ^ p * (1 - sqr (y t))) * sqr (y t) =
        2 * c * (sqr (y t) ^ (p + 1) * (1 - sqr (y t))) := by ring
    rw [e, hκ]
    nlinarith
  have := hdec ((sqr (y 0) + 1) / (2 * κ))
    (div_nonneg (by linarith [sqr_nonneg (y 0)]) (by linarith))
  have hs := sqr_nonneg (y ((sqr (y 0) + 1) / (2 * κ)))
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * κ ≠ 0)] at this
  linarith

/-- **The transverse law, `c = 0`.** `|z₂|²` is constant along the rotation `ż₂ = ω J z₂`. -/
@[tmio T, powerlib_foundation] theorem sqr_eq_of_zero {ω : ℝ} {p : ℕ} {y : ℝ → Fin 2 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) (fun s => 0 * s ^ p * (1 - s)))
      (Ici 0)) : ∀ t, 0 ≤ t → sqr (y t) = sqr (y 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => sqr (y r)) 0 (Ici t) t := fun t ht => by
    have := (hasDerivWithinAt_sqr hy ht).mono (Ici_subset_Ici.2 ht)
    simpa using this
  have hcont : ContinuousOn (fun r => sqr (y r)) (Ici 0) :=
    (contDiff_sqr.continuous).comp_continuousOn hy.continuousOn
  have h1 := le_of_deriv_nonpos_of_lt (c' := sqr (y 0) + 1) (φ := fun r => sqr (y r))
    (φ' := fun _ => 0) hcont hd (fun _ _ _ => le_rfl) (by linarith)
  have h2 := le_of_deriv_nonpos_of_lt (c' := -sqr (y 0) + 1) (φ := fun r => -sqr (y r))
    (φ' := fun _ => 0) hcont.neg (fun t ht => by simpa using (hd t ht).fun_neg)
    (fun _ _ _ => le_rfl) (by linarith)
  intro t ht
  have e1 := h1 t ht
  have e2 := h2 t ht
  linarith

/-- **The cycle law.** Along a solution of `ż₁ = J z₁ + (1 − |z₁|²) z₁` with `| |z₁(0)|² − 1 | <
1/2`, `|z₁(t)|² → 1` (`V = (s − 1)²` has `V̇ = −4 s V ≤ −2 V`). -/
@[tmio T, powerlib_foundation] theorem tendsto_sqr_cycle {y : ℝ → Fin 2 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0))
    (h0 : |sqr (y 0) - 1| < 1 / 2) : Tendsto (fun t => sqr (y t)) atTop (𝓝 1) := by
  have hug : ∀ s : ℝ, (s - 1) * (1 - s) ≤ 0 := fun s => by nlinarith [sq_nonneg (s - 1)]
  have habs := abs_sqr_sub_one_le_of_solution hug hy
  have hhalf : ∀ t, 0 ≤ t → 1 / 2 ≤ sqr (y t) := fun t ht => by
    have := (habs t ht).trans_lt h0
    have := (abs_lt.mp this).1
    linarith
  -- `e^{2t} (s − 1)²` does not increase
  have hdec : ∀ t, 0 ≤ t → Real.exp (2 * t) * (sqr (y t) - 1) ^ 2 ≤
      Real.exp (2 * 0) * (sqr (y 0) - 1) ^ 2 := by
    refine le_of_deriv_nonpos_of_lt (c' := Real.exp (2 * 0) * (sqr (y 0) - 1) ^ 2 + 1)
      (φ := fun t => Real.exp (2 * t) * (sqr (y t) - 1) ^ 2)
      (φ' := fun t => 2 * Real.exp (2 * t) * (sqr (y t) - 1) ^ 2 +
        Real.exp (2 * t) * (2 * (sqr (y t) - 1) * (2 * (1 - sqr (y t)) * sqr (y t))))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((((contDiff_sqr.continuous).comp_continuousOn hy.continuousOn).sub
          continuousOn_const).pow 2))
      (fun t ht => ?_) (fun t ht _ => ?_) (by linarith)
    · have hs := (hasDerivWithinAt_sqr hy ht).mono (Ici_subset_Ici.2 ht)
      have he : HasDerivAt (fun r => Real.exp (2 * r)) (2 * Real.exp (2 * t)) t := by
        have := (Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
        exact this.congr_deriv (by simp [mul_comm])
      have h2 := (hs.sub_const 1).fun_pow 2
      have := he.hasDerivWithinAt.fun_mul h2
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    · have h1 := hhalf t ht
      have hE := Real.exp_pos (2 * t)
      have e : 2 * Real.exp (2 * t) * (sqr (y t) - 1) ^ 2 +
          Real.exp (2 * t) * (2 * (sqr (y t) - 1) * (2 * (1 - sqr (y t)) * sqr (y t))) =
          Real.exp (2 * t) * ((sqr (y t) - 1) ^ 2 * (2 - 4 * sqr (y t))) := by ring
      rw [e]
      refine mul_nonpos_of_nonneg_of_nonpos hE.le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_)
      linarith
  -- `(s − 1)² ≤ (s₀ − 1)² e^{−2t} → 0`
  have hsq : Tendsto (fun t => (sqr (y t) - 1) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => (sqr (y 0) - 1) ^ 2 * Real.exp (-(2 * t))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul ((sqr (y 0) - 1) ^ 2)
      simpa [Function.comp_def] using this
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hdec t ht
    rw [mul_zero, Real.exp_zero, one_mul] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact this
  have := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using this

/-! ## The verdicts -/

/-- **Orbital stability for `c ≤ 0`.** Every solution starting within `δ` of the cycle stays
within `ε`: `infDist ≤ | |z₁|² − 1 | + ‖z₂‖`, both of which do not grow. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_nsField {ω c : ℝ} {p : ℕ} (hc : c ≤ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
      Metric.infDist (x 0) (range nsCycle) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range nsCycle) < ε := by
  intro ε hε
  refine ⟨min (ε / 8) (1 / 12), by positivity, fun x hx h0 t ht => ?_⟩
  set δ := min (ε / 8) (1 / 12) with hδ
  have hδ1 : δ ≤ 1 / 12 := min_le_right _ _
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hδ0 : 0 < δ := by positivity
  obtain ⟨h₁, h₂⟩ := isIntegralCurveOn_pr hx
  obtain ⟨hd1, hd2⟩ := lt_of_infDist_lt h0
  have hs1 := abs_sqr_sub_one_lt_of_infDist (by linarith) hd1
  have hug : ∀ s : ℝ, (s - 1) * (1 - s) ≤ 0 := fun s => by nlinarith [sq_nonneg (s - 1)]
  have hz1 := abs_sqr_sub_one_le_of_solution hug h₁ t ht
  have hs20 : sqr (pr2 (x 0)) < 1 := by
    have := sqr_le (pr2 (x 0))
    nlinarith [norm_nonneg (pr2 (x 0))]
  have hz2 := sqr_le_of_nonpos hc h₂ hs20 t ht
  have hn2 : ‖pr2 (x t)‖ < 2 * δ := by
    have h1 := sq_norm_le_sqr (pr2 (x t))
    have h2 := sqr_le (pr2 (x 0))
    have h3 : ‖pr2 (x t)‖ ^ 2 < (2 * δ) ^ 2 := by
      have : ‖pr2 (x 0)‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hd2 (norm_nonneg _) two_ne_zero
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
  calc Metric.infDist (x t) (range nsCycle)
      ≤ Metric.infDist (pr1 (x t)) (range unitCycle) + ‖pr2 (x t)‖ := infDist_le _
    _ ≤ |sqr (pr1 (x t)) - 1| + ‖pr2 (x t)‖ := by
        gcongr; exact infDist_le_abs_sqr_sub_one _
    _ < 6 * δ + 2 * δ := add_lt_add_of_le_of_lt (hz1.trans hs1.le) hn2
    _ ≤ ε := by linarith

/-- **Attraction for `c < 0`.** Every solution starting within `1/12` of the cycle converges to it
(`|z₁|² → 1`, `|z₂|² → 0`). -/
@[tmio T, powerlib_foundation] theorem orbit_attracts_nsField {ω c : ℝ} {p : ℕ} (hc : c < 0) :
    ∃ c₀ > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
      Metric.infDist (x 0) (range nsCycle) < c₀ →
        Tendsto (fun t => Metric.infDist (x t) (range nsCycle)) atTop (𝓝 0) := by
  refine ⟨1 / 12, by norm_num, fun x hx h0 => ?_⟩
  obtain ⟨h₁, h₂⟩ := isIntegralCurveOn_pr hx
  obtain ⟨hd1, hd2⟩ := lt_of_infDist_lt h0
  have hs1 := abs_sqr_sub_one_lt_of_infDist (by norm_num) hd1
  have hs20 : sqr (pr2 (x 0)) < 1 := by
    have := sqr_le (pr2 (x 0))
    nlinarith [norm_nonneg (pr2 (x 0))]
  have hT1 := tendsto_sqr_cycle h₁ (by linarith)
  have hT2 := tendsto_sqr_of_neg hc h₂ hs20
  have hA : Tendsto (fun t => |sqr (pr1 (x t)) - 1|) atTop (𝓝 0) := by
    have := (hT1.sub_const 1).abs
    simpa using this
  have hB : Tendsto (fun t => Real.sqrt (sqr (pr2 (x t)))) atTop (𝓝 0) := by
    simpa using hT2.sqrt
  refine squeeze_zero (fun t => Metric.infDist_nonneg) (fun t => ?_) (by simpa using hA.add hB)
  refine (infDist_le _).trans (add_le_add (infDist_le_abs_sqr_sub_one _) ?_)
  rw [← Real.sqrt_sq (norm_nonneg (pr2 (x t)))]
  exact Real.sqrt_le_sqrt (sq_norm_le_sqr _)

/-- **No attraction for `c = 0`.** The solution `(cos t, sin t, η cos ωt, η sin ωt)` stays at
distance at least `η/2` from the cycle. -/
@[tmio T, powerlib_foundation] theorem orbit_not_attracts_nsField_zero {ω : ℝ} {p : ℕ} :
    ¬ ∃ c₀ > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => nsField ω 0 p) (Ici 0) →
      Metric.infDist (x 0) (range nsCycle) < c₀ →
        Tendsto (fun t => Metric.infDist (x t) (range nsCycle)) atTop (𝓝 0) := by
  rintro ⟨c₀, hc₀, hatt⟩
  set η := c₀ / 2 with hη
  have hη0 : 0 < η := by positivity
  set y₂ : ℝ → Fin 2 → ℝ := fun t => ![η * Real.cos (ω * t), η * Real.sin (ω * t)] with hy₂
  have hy₂I : IsIntegralCurveOn y₂
      (fun _ => planarField (fun _ => ω) (fun s => 0 * s ^ p * (1 - s))) (Ici 0) := by
    intro t _
    refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, planarField_apply_zero, zero_mul, add_zero, hy₂]
      have := ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul η
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    · simp only [Fin.mk_one, Fin.isValue, planarField_apply_one, zero_mul, add_zero, hy₂]
      have := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul η
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hy₁I : IsIntegralCurveOn unitCycle
      (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) :=
    fun t _ => (hasDerivAt_unitCycle (ω := fun _ => 1) (g := fun s => 1 - s) rfl (by norm_num)
      t).hasDerivWithinAt
  set x : ℝ → Fin 4 → ℝ := fun t => join (unitCycle t) (y₂ t) with hx
  have hxI : IsIntegralCurveOn x (fun _ => nsField ω 0 p) (Ici 0) :=
    isIntegralCurveOn_join hy₁I hy₂I
  have hpr2 : ∀ t, η / 2 ≤ ‖pr2 (x t)‖ := fun t => by
    rw [hx, pr2_join]
    have h := sq_norm_le_sqr (y₂ t)
    have hs : sqr (y₂ t) = η ^ 2 := by
      simp only [sqr, hy₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have h2 := sqr_le (y₂ t)
    rw [hs] at h2
    nlinarith [norm_nonneg (y₂ t)]
  have h0 : Metric.infDist (x 0) (range nsCycle) < c₀ := by
    refine (Metric.infDist_le_dist_of_mem (mem_range_self 0)).trans_lt ?_
    show dist (join (unitCycle 0) (y₂ 0)) (nsCycle 0) < c₀
    rw [dist_eq_norm, nsCycle]
    have : join (unitCycle 0) (y₂ 0) - join (unitCycle 0) 0 = join 0 (y₂ 0) := by
      funext i; fin_cases i <;> simp [join]
    rw [this]
    refine (norm_join_le _ _).trans_lt ?_
    have : ‖y₂ 0‖ ≤ η := by
      refine (pi_norm_le_iff_of_nonneg hη0.le).2 fun i => ?_
      fin_cases i <;> simp [hy₂, abs_of_pos hη0, hη0.le]
    simp only [norm_zero, zero_add]
    linarith
  have hlim := hatt x hxI h0
  have hge : ∀ t, η / 2 ≤ Metric.infDist (x t) (range nsCycle) := fun t =>
    (hpr2 t).trans (norm_pr2_le_infDist _)
  have := ge_of_tendsto' hlim hge
  linarith

/-- **Orbital instability for `c > 0`.** Solutions starting arbitrarily close to `(1, 0, 0, 0)`,
with `z₁` on the circle and `z₂ = (η, 0)`, reach the distance `1/2`: `|z₂|²` grows by at least
`c η^{2p+2}` per unit time while below `1/2`. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_nsField {ω c : ℝ} {p : ℕ} (hc : 0 < c) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) ∧
      ‖x 0 - nsCycle 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range nsCycle) := by
  refine ⟨1 / 2, by norm_num, fun δ hδ => ?_⟩
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  set G := planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s)) with hG
  set ξ : Fin 2 → ℝ := ![η, 0] with hξ
  have hsξ : sqr ξ = η ^ 2 := by simp [sqr, hξ]
  -- a solution of the transverse field, from the Lyapunov function `(1 − |z|²)²`
  have hVd : ∀ z, HasFDerivAt (fun y => (1 - sqr y) ^ 2) ((2 * (1 - sqr z) * -1) • sqrD z) z :=
    fun z => by
      have h := ((hasFDerivAt_sqr z).const_sub 1).pow 2
      refine h.congr_fderiv ?_
      ext w; simp
  have hdec : ∀ z, (1 - sqr z) ^ 2 < 1 → ((2 * (1 - sqr z) * -1) • sqrD z) (G z) ≤ 0 :=
    fun z _ => by
      rw [_root_.smul_apply, hG, sqrD_planarField, smul_eq_mul]
      have hs := sqr_nonneg z
      have : 0 ≤ sqr z ^ p * sqr z * (1 - sqr z) ^ 2 :=
        mul_nonneg (mul_nonneg (pow_nonneg hs p) hs) (sq_nonneg _)
      nlinarith
  have hR : ∀ z, (1 - sqr z) ^ 2 < 1 → ‖z‖ < 2 := fun z hz => by
    have : sqr z < 2 := by nlinarith [sq_nonneg (1 - sqr z)]
    exact norm_lt_two_of_sqr (by linarith)
  have hξV : (1 - sqr ξ) ^ 2 < 1 := by
    rw [hsξ]
    have : 0 < η ^ 2 := by positivity
    have : η ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  obtain ⟨y₂, hy₂0, hy₂⟩ := exists_solution_of_lyapunov (contDiff_planarField contDiff_const
    ((contDiff_const.mul (contDiff_id.pow p)).mul (contDiff_const.sub contDiff_id))) hVd hR hdec
    hξV
  have hle := lyapunov_le hy₂ hVd hdec (by rw [hy₂0]; exact hξV)
  have hy₁I : IsIntegralCurveOn unitCycle
      (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) :=
    fun t _ => (hasDerivAt_unitCycle (ω := fun _ => 1) (g := fun s => 1 - s) rfl (by norm_num)
      t).hasDerivWithinAt
  set x : ℝ → Fin 4 → ℝ := fun t => join (unitCycle t) (y₂ t) with hx
  have hxI : IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) :=
    isIntegralCurveOn_join hy₁I hy₂
  refine ⟨x, hxI, ?_, ?_⟩
  · show ‖join (unitCycle 0) (y₂ 0) - nsCycle 0‖ < δ
    rw [nsCycle, hy₂0]
    have : join (unitCycle 0) ξ - join (unitCycle 0) 0 = join 0 ξ := by
      funext i; fin_cases i <;> simp [join]
    rw [this]
    refine (norm_join_le _ _).trans_lt ?_
    have : ‖ξ‖ ≤ η := by
      refine (pi_norm_le_iff_of_nonneg hη0.le).2 fun i => ?_
      fin_cases i <;> simp [hξ, abs_of_pos hη0, hη0.le]
    simp only [norm_zero, zero_add]
    linarith
  -- `|z₂|²` reaches `1/2`
  by_contra hne
  push Not at hne
  have hbelow : ∀ t, 0 ≤ t → sqr (y₂ t) < 1 / 2 := by
    intro t ht
    by_contra hge
    push Not at hge
    have h1 := hne t ht
    have h2 : 1 / 2 ≤ ‖pr2 (x t)‖ := by
      rw [hx, pr2_join]
      have := sqr_le (y₂ t)
      nlinarith [norm_nonneg (y₂ t)]
    linarith [norm_pr2_le_infDist (x t)]
  have habove : ∀ t, 0 ≤ t → η ^ 2 ≤ sqr (y₂ t) := by
    intro t ht
    have h1 := hle t ht
    rw [hy₂0, hsξ] at h1
    have h2 := hbelow t ht
    have h3 : 0 ≤ 1 - η ^ 2 := by nlinarith
    have h4 : 0 ≤ 1 - sqr (y₂ t) := by linarith
    nlinarith [sq_nonneg (1 - sqr (y₂ t)), sq_nonneg (1 - η ^ 2)]
  set κ := c * (η ^ 2) ^ (p + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hgrow : ∀ t, 0 ≤ t → κ * t - sqr (y₂ t) ≤ κ * 0 - sqr (y₂ 0) := by
    refine le_of_deriv_nonpos_of_lt (c' := κ * 0 - sqr (y₂ 0) + 1)
      (φ := fun t => κ * t - sqr (y₂ t))
      (φ' := fun t => κ - 2 * (c * sqr (y₂ t) ^ p * (1 - sqr (y₂ t))) * sqr (y₂ t))
      ((continuous_const.mul continuous_id).continuousOn.sub
        ((contDiff_sqr.continuous).comp_continuousOn hy₂.continuousOn))
      (fun t ht => ((((hasDerivAt_id t).const_mul κ).hasDerivWithinAt.congr_deriv
        (by ring)).fun_sub ((hasDerivWithinAt_sqr hy₂ ht).mono (Ici_subset_Ici.2 ht))))
      (fun t ht _ => ?_) (by linarith)
    have h1 := habove t ht
    have h2 := hbelow t ht
    have hpow : (η ^ 2) ^ (p + 1) ≤ sqr (y₂ t) ^ (p + 1) := pow_le_pow_left₀ (by positivity) h1 _
    have e : 2 * (c * sqr (y₂ t) ^ p * (1 - sqr (y₂ t))) * sqr (y₂ t) =
        2 * c * (sqr (y₂ t) ^ (p + 1) * (1 - sqr (y₂ t))) := by ring
    rw [e, hκ]
    have h3 : (η ^ 2) ^ (p + 1) * (1 / 2) ≤ sqr (y₂ t) ^ (p + 1) * (1 - sqr (y₂ t)) :=
      mul_le_mul hpow (by linarith) (by norm_num) (pow_nonneg (sqr_nonneg _) _)
    nlinarith
  have := hgrow (1 / κ) (by positivity)
  have h2 := hbelow (1 / κ) (by positivity)
  have h3 := sqr_nonneg (y₂ 0)
  rw [mul_one_div_cancel hκ0.ne', mul_zero, zero_sub] at this
  linarith

/-! ## The multipliers `1, e^{−4π}, e^{±2πiω}` -/

/-- The variational matrix along the cycle: `J − 2 u uᵀ` on `z₁` (`u = (cos t, sin t)`), `ω J`
on `z₂`. -/
def varMat (ω t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * Real.cos t ^ 2, -1 - 2 * Real.cos t * Real.sin t, 0, 0;
    1 - 2 * Real.cos t * Real.sin t, -2 * Real.sin t ^ 2, 0, 0;
    0, 0, 0, -ω;
    0, 0, ω, 0]

/-- The fundamental matrix `Φ(t) = diag(R(t) diag(e^{−2t}, 1), R(ω t))`. -/
def fundMat (ω t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-2 * t) * Real.cos t, -Real.sin t, 0, 0;
    Real.exp (-2 * t) * Real.sin t, Real.cos t, 0, 0;
    0, 0, Real.cos (ω * t), -Real.sin (ω * t);
    0, 0, Real.sin (ω * t), Real.cos (ω * t)]

/-- **The derivative of the fields on the cycle.** For `p ≥ 1` the field has the derivative
`varMat ω t` at `nsCycle t`, for every `c`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_nsField {ω c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (t : ℝ) : HasFDerivAt (nsField ω c p)
      (Matrix.toLin' (varMat ω t)).toContinuousLinearMap (nsCycle t) := by
  set x₀ := nsCycle t with hx₀
  have hc : ∀ i : Fin 4, HasFDerivAt (fun x : Fin 4 → ℝ => x i)
      (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ) x₀ := fun i =>
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) i x₀
  have hfun : nsField ω c p = fun x => ![
      -x 1 + (1 - (x 0 ^ 2 + x 1 ^ 2)) * x 0,
      x 0 + (1 - (x 0 ^ 2 + x 1 ^ 2)) * x 1,
      ω * -x 3 + c * (x 2 ^ 2 + x 3 ^ 2) ^ p * (1 - (x 2 ^ 2 + x 3 ^ 2)) * x 2,
      ω * x 2 + c * (x 2 ^ 2 + x 3 ^ 2) ^ p * (1 - (x 2 ^ 2 + x 3 ^ 2)) * x 3] := by
    funext x
    funext i
    fin_cases i <;> simp [nsField, join, planarField_apply_zero, planarField_apply_one, sqr]
  have hx0 : x₀ 0 = Real.cos t := rfl
  have hx1 : x₀ 1 = Real.sin t := rfl
  have hx2 : x₀ 2 = 0 := rfl
  have hx3 : x₀ 3 = 0 := rfl
  rw [hfun]
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · have h := ((hc 1).neg).add ((((hc 0).pow 2).add ((hc 1).pow 2)).const_sub 1 |>.mul (hc 0))
    refine h.congr_fderiv ?_
    ext w
    simp [varMat, dotProduct, Fin.sum_univ_four, hx0, hx1]
    nlinarith [Real.cos_sq_add_sin_sq t]
  · have h := (hc 0).add ((((hc 0).pow 2).add ((hc 1).pow 2)).const_sub 1 |>.mul (hc 1))
    refine h.congr_fderiv ?_
    ext w
    simp [varMat, dotProduct, Fin.sum_univ_four, hx0, hx1]
    nlinarith [Real.cos_sq_add_sin_sq t]
  · have hs := (((hc 2).pow 2).add ((hc 3).pow 2))
    have h := ((hc 3).neg.const_mul ω).add
      ((((hs.pow p).const_mul c).mul (hs.const_sub 1)).mul (hc 2))
    refine h.congr_fderiv ?_
    ext w
    simp [varMat, dotProduct, Fin.sum_univ_four, hx2, hx3,
      zero_pow (by omega : p ≠ 0)]
  · have hs := (((hc 2).pow 2).add ((hc 3).pow 2))
    have h := ((hc 2).const_mul ω).add
      ((((hs.pow p).const_mul c).mul (hs.const_sub 1)).mul (hc 3))
    refine h.congr_fderiv ?_
    ext w
    simp [varMat, dotProduct, Fin.sum_univ_four, hx2, hx3,
      zero_pow (by omega : p ≠ 0)]

@[tmio T, powerlib_foundation] theorem variationalMatrix_nsField {ω c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (t : ℝ) : variationalMatrix (nsField ω c p) nsCycle t = varMat ω t := by
  rw [variationalMatrix_apply, (hasFDerivAt_nsField hp t).fderiv]
  exact LinearMap.toMatrix'_toLin' _

@[tmio T, powerlib_foundation] theorem hasDerivAt_fundMat (ω t : ℝ) :
    HasDerivAt (fundMat ω) (varMat ω t * fundMat ω t) t := by
  have he : HasDerivAt (fun r => Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t := by
    have := (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
    exact this.congr_deriv (by simp [mul_comm])
  have hcω : HasDerivAt (fun r => Real.cos (ω * r)) (-Real.sin (ω * t) * ω) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv
      (by simp)
  have hsω : HasDerivAt (fun r => Real.sin (ω * r)) (Real.cos (ω * t) * ω) t :=
    ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv
      (by simp)
  have hp := Real.cos_sq_add_sin_sq t
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [fundMat, varMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_mul, mul_zero, add_zero, zero_add] <;>
    first
    | exact (he.fun_mul (Real.hasDerivAt_cos t)).congr_deriv (by
        linear_combination (2 * Real.exp (-2 * t) * Real.cos t) * hp)
    | exact (he.fun_mul (Real.hasDerivAt_sin t)).congr_deriv (by
        linear_combination (2 * Real.exp (-2 * t) * Real.sin t) * hp)
    | exact (Real.hasDerivAt_sin t).fun_neg.congr_deriv (by ring)
    | exact (Real.hasDerivAt_cos t).congr_deriv (by ring)
    | exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
    | exact hcω.congr_deriv (by ring)
    | exact hsω.fun_neg.congr_deriv (by ring)
    | exact hsω.congr_deriv (by ring)

/-- An entry bound gives the operator norm bound `‖A‖ ≤ 4 B` for `4 × 4` matrices. -/
@[tmio T, powerlib_foundation] theorem norm_le_of_entries {A : Matrix (Fin 4) (Fin 4) ℝ} {B : ℝ}
    (hB : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 4 * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have h : (Finset.univ.sup fun i : Fin 4 => ∑ j : Fin 4, ‖A i j‖₊) ≤ (4 * B).toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    calc ∑ j : Fin 4, ((‖A i j‖₊ : NNReal) : ℝ) = ∑ j : Fin 4, ‖A i j‖ := by simp
      _ ≤ ∑ _j : Fin 4, B := Finset.sum_le_sum fun j _ => hB i j
      _ = 4 * B := by simp
  rw [Matrix.linfty_opNorm_def]
  calc (((Finset.univ.sup fun i : Fin 4 => ∑ j : Fin 4, ‖A i j‖₊) : NNReal) : ℝ)
      ≤ ((4 * B).toNNReal : ℝ) := NNReal.coe_le_coe.mpr h
    _ = 4 * B := Real.coe_toNNReal _ (by positivity)

/-- **The multipliers decide nothing.** For every `c` and `p ≥ 1`, the monodromy of the cycle
(period `2π`) is `diag(e^{−4π}, 1) ⊕ R(2π ω)`: the multipliers are the trivial `1`, `e^{−4π}`
inside the unit circle and the complex pair `e^{±2πiω}` on it, independent of `c`. -/
@[tmio T, powerlib_foundation] theorem monodromy_nsField {ω c : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    monodromy (variationalMatrix (nsField ω c p) nsCycle) (2 * Real.pi) 0 =
      fundMat ω (2 * Real.pi) := by
  have hA : variationalMatrix (nsField ω c p) nsCycle = varMat ω :=
    funext fun t => variationalMatrix_nsField hp t
  rw [hA, monodromy, zero_add]
  have hcont : Continuous (varMat ω) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [varMat] <;> fun_prop
  have hbd : ∀ t, ‖varMat ω t‖ ≤ 4 * (3 + |ω|) := fun t => norm_le_of_entries fun i j => by
    have hp := Real.cos_sq_add_sin_sq t
    have hω1 := le_abs_self ω
    have hω2 := neg_abs_le ω
    fin_cases i <;> fin_cases j <;> simp [varMat, Real.norm_eq_abs] <;>
      first
      | positivity
      | nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t), abs_nonneg ω]
      | (rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg (Real.cos t + Real.sin t), sq_nonneg (Real.cos t - Real.sin t),
            sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)])
  have hY : IsIntegralCurveOn (fundMat ω) (matField (varMat ω)) (Ici 0) :=
    fun t _ => (hasDerivAt_fundMat ω t).hasDerivWithinAt
  have h := transition_unique hcont hbd hY (2 * Real.pi) (by positivity)
  have h0 : fundMat ω 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fundMat]
  rw [h0, mul_one] at h
  exact h.symm

/-- The monodromy `fundMat ω (2π)` has the eigenvector `e₀` for `e^{−4π}`, `e₁` for `1`, and the
complex pair `e^{±2πiω}` on `z₂`: it is `R(2πω)` there. -/
@[tmio T, powerlib_foundation] theorem fundMat_two_pi (ω : ℝ) :
    fundMat ω (2 * Real.pi) = !![Real.exp (-(4 * Real.pi)), 0, 0, 0; 0, 1, 0, 0;
      0, 0, Real.cos (2 * Real.pi * ω), -Real.sin (2 * Real.pi * ω);
      0, 0, Real.sin (2 * Real.pi * ω), Real.cos (2 * Real.pi * ω)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fundMat, mul_comm ω]
  ring_nf

/-- **The multipliers decide nothing.** For every `ω`: `nsCycle` is a `2π`-periodic solution of
every field `nsField ω c p`; for `p ≥ 1` its monodromy is
`diag(e^{−4π}, 1) ⊕ R(2πω)` whatever `c` and `p` (the multipliers `1`, `e^{−4π}` and `e^{±2πiω}`);
and for every `p` the transverse coefficient `c = −1` gives an orbitally stable attracting cycle,
`c = 1` an orbitally unstable one, `c = 0` a stable cycle that does not attract. With `p = 2` (the
quintic transverse term, no cubic term) this realizes the vanishing first Lyapunov coefficient
with both verdicts; the Lyapunov coefficients of the return map (`2π c` at `p = 1`, `0` at
`p ≥ 2`) are not part of the statement (Scope). -/
@[tmio T, powerlib_foundation] theorem ns_cycles_undecided (ω : ℝ) :
    Periodic nsCycle (2 * Real.pi) ∧
    (∀ (c : ℝ) (p : ℕ) (t : ℝ), HasDerivAt nsCycle (nsField ω c p (nsCycle t)) t) ∧
    (∀ (c : ℝ) (p : ℕ), 1 ≤ p → monodromy (variationalMatrix (nsField ω c p) nsCycle)
      (2 * Real.pi) 0 = !![Real.exp (-(4 * Real.pi)), 0, 0, 0; 0, 1, 0, 0;
        0, 0, Real.cos (2 * Real.pi * ω), -Real.sin (2 * Real.pi * ω);
        0, 0, Real.sin (2 * Real.pi * ω), Real.cos (2 * Real.pi * ω)]) ∧
    (∀ p : ℕ, (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ,
        IsIntegralCurveOn x (fun _ => nsField ω (-1) p) (Ici 0) →
        Metric.infDist (x 0) (range nsCycle) < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range nsCycle) < ε) ∧
      ∃ c₀ > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => nsField ω (-1) p) (Ici 0) →
        Metric.infDist (x 0) (range nsCycle) < c₀ →
          Tendsto (fun t => Metric.infDist (x t) (range nsCycle)) atTop (𝓝 0)) ∧
    (∀ p : ℕ, ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => nsField ω 1 p) (Ici 0) ∧
        ‖x 0 - nsCycle 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range nsCycle)) ∧
    (∀ p : ℕ, (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ,
        IsIntegralCurveOn x (fun _ => nsField ω 0 p) (Ici 0) →
        Metric.infDist (x 0) (range nsCycle) < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range nsCycle) < ε) ∧
      ¬ ∃ c₀ > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => nsField ω 0 p) (Ici 0) →
        Metric.infDist (x 0) (range nsCycle) < c₀ →
          Tendsto (fun t => Metric.infDist (x t) (range nsCycle)) atTop (𝓝 0)) :=
  ⟨nsCycle_periodic, fun c p t => hasDerivAt_nsCycle ω c p t,
    fun _ _ hp => (monodromy_nsField hp).trans (fundMat_two_pi ω),
    fun _ => ⟨orbit_stable_nsField (by norm_num), orbit_attracts_nsField (by norm_num)⟩,
    fun _ => orbit_unstable_nsField one_pos,
    fun _ => ⟨orbit_stable_nsField le_rfl, orbit_not_attracts_nsField_zero⟩⟩

end powerlib.Periodic.NeimarkSackerCycles
