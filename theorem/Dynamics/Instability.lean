import theorem.Dynamics.Calculus
import theorem.Dynamics.Coordinates
import theorem.Dynamics.Locality
import theorem.Dynamics.Lyapunov

/-! # Instability criteria (foundation)

Chetaev-type instability criteria and obstructions to local asymptotic stability. Where the
Jacobian is not Hurwitz the linearization does not decide local asymptotic or Lyapunov stability;
these are the tools for the degenerate members of model families.

Scope.
* Autonomous continuous-time ODE `ẋ = f x` on `Dynamics.State n = EuclideanSpace ℝ (Fin n)`
  (`ℝⁿ = EuclideanSpace ℝ (Fin n)`, the library's segment semantics); no input, delay, switching
  or time variation. `V̇ x = fderiv ℝ V x (f x)`.
* Every statement is a generic implication about an arbitrary field and function, a foundation
  result.

Source: Khalil, *Nonlinear Systems*, 3rd ed., Theorem 4.3 (Chetaev) and Theorem 4.1, stated for
`C¹` fields on a domain; Hahn, *Stability of Motion*, Chetaev's method (exponential form, from
LeanForControl); needed by work-sync `theory/T-vsc-dc-voltage-control.md` §1.4.

Results.
* Chetaev for Lipschitz fields: `exists_lipschitzWith_eqOn` (a field Lipschitz on a set agrees
  there with a globally Lipschitz field: Mathlib's coordinatewise McShane extension
  `LipschitzOnWith.extend_pi`), `unstable_of_chetaev_lipschitzWith` (Chetaev's instability
  theorem in its classical, non-exponential form for a globally Lipschitz field, solutions from
  LeanForControl's Picard–Lindelöf through `Flow.forwardComplete_of_lipschitzWith`) and
  `unstable_of_chetaev_lipschitzOn` (a field Lipschitz on a neighbourhood of the point); they
  serve degenerate points where LeanForControl's exponential criterion does not apply.
* Classical forms for `C¹` fields: `unstable_of_chetaev` (a `C¹` field is Lipschitz near the
  point, `ContDiffAt.exists_lipschitzOnWith`); `unstable_of_lie_nonpos_of_lie_pos` (its variant
  on the sublevel set of a dissipated energy below the level of the point: fold points of
  dissipative mechanical systems); `not_localAsymptoticStable_of_lie_nonpos` (a function that
  does not increase along the field near the point and takes values below its value at the point
  arbitrarily close to it rules out local asymptotic stability: conserved energies, fold points
  with a monotone coordinate);
  `not_localAsymptoticStable_of_equilibria` (accumulating equilibria rule it out) and
  `not_localAsymptoticStable_of_line` (a half-line of equilibria through the point). The compact
  exit step is `false_of_lie_pos_on_compact` (`theorem/Dynamics/Lyapunov.lean`).
* LeanForControl's exponential Chetaev criterion is used directly
  (`NonlinearInstability.unstable_of_exponential_chetaev`: `2 α V ≤ V̇` near the base point, with
  `|V| ≤ C ‖x − x_eq‖²` and positive values of `V` accumulating at the base point).
* Fields that are `C¹` only on an open set `U` containing the point (typically power-balance fields
  with a `1/V_dc` factor, smooth on `V_dc > 0` only):
  `not_localAsymptoticStable_of_lie_nonpos_local`, `unstable_of_chetaev_local`,
  `unstable_of_lie_nonpos_of_lie_pos_local`, and two Chetaev templates on coordinates:
  `unstable_of_conserved_drive_local` (a conserved coordinate `x_i` drives `ẋ_j = g(x_i)`,
  `W = (x_j − x*_j) g(x_i)`) and `unstable_of_repelling_coord_local` (`(x_i − x*_i) ẋ_i > 0`,
  `W = (x_i − x*_i)²`). The field is replaced near the point by a globally
  `C¹` field (`exists_contDiff_ball`, a smooth bump) and the conclusions are transported back with
  the locality lemmas of `theorem/Dynamics/Locality.lean`.
* Hypotheses on a punctured neighbourhood (`∀ᶠ x in 𝓝[≠] x_eq`), as delivered by normal-form
  computations at a Hopf point or a saddle-node: `unstable_of_eventually_chetaev`,
  `not_localAsymptoticStable_of_eventually_lie_nonpos`, `unstable_of_eventually_lie_neg` (`Ė < 0`
  on a punctured neighbourhood of an equilibrium and `E < E(x*)` arbitrarily close to it: the
  saddle-node criterion).
* `not_localAsymptoticStable_of_linear_lie_nonpos`: a nonzero linear functional `ℓ` with
  `ℓ (f x) ≤ 0` near the point (a monotone linear coordinate: folds, lost restoring terms, lines
  of slow drift) rules out local asymptotic stability; no seed is needed.
* `not_globallyAsymptoticallyStable_of_equilibrium_ne`: a field with an equilibrium `y ≠ x` has
  no globally asymptotically stable point `x` (the constant solution at `y` does not converge to
  `x`); with `2π`-periodic fields this rules out global attraction of any selected point.

The Lyapunov (stability) counterparts are in `theorem/Dynamics/Lyapunov.lean`.
-/

noncomputable section
namespace powerlib.Dynamics

/-! ## Classical Chetaev criteria and obstructions to attraction -/

section ChetaevLipschitz

open Set Filter Topology Metric

variable {n : ℕ}

local notation "ℝⁿ" => State n

/-- A field Lipschitz on a set agrees there with a globally Lipschitz field (coordinatewise
McShane extension, `LipschitzOnWith.extend_pi`). -/
@[tmio T, powerlib_foundation] theorem exists_lipschitzWith_eqOn {f : ℝⁿ → ℝⁿ} {s : Set ℝⁿ}
    {K : NNReal} (hf : LipschitzOnWith K f s) :
    ∃ (G : ℝⁿ → ℝⁿ) (K' : NNReal), LipschitzWith K' G ∧ EqOn f G s := by
  have h1 : LipschitzOnWith (1 * K) (fun x => WithLp.ofLp (f x)) s :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n => ℝ)).comp_lipschitzOnWith hf
  obtain ⟨g, hg, hgf⟩ := h1.extend_pi
  refine ⟨fun x => WithLp.toLp 2 (g x), _,
    (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => ℝ)).comp hg, fun x hx => ?_⟩
  simp only
  rw [← hgf hx]

/-- **Chetaev's instability theorem for a globally Lipschitz field.** A `C¹` function `W` that is
positive at states arbitrarily close to the point and strictly increases along the field wherever
it is positive within distance `r` makes the point unstable. -/
@[tmio T, powerlib_foundation] theorem unstable_of_chetaev_lipschitzWith {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {W : ℝⁿ → ℝ} {K : NNReal} {r : ℝ} (hf : LipschitzWith K f)
    (hW : ContDiff ℝ 1 W) (hr : 0 < r) (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ 0 < W x)
    (hLie : ∀ x, ‖x - x_eq‖ ≤ r → 0 < W x → 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  intro hLS
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hLc : Continuous fun x => fderiv ℝ W x (f x) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply hf.continuous
  obtain ⟨δ, hδ, hb⟩ := hLS r hr
  obtain ⟨x₀, hx₀, hW₀⟩ := hseed δ hδ
  obtain ⟨φ, hφ0, hφ⟩ := Flow.forwardComplete_of_lipschitzWith hf 0 x₀
  have hin : ∀ t, 0 ≤ t → ‖φ t - x_eq‖ < r := fun t ht =>
    hb 0 t φ (hφ.mono Icc_subset_Ici_self) (by rw [hφ0]; exact hx₀) t ⟨ht, le_rfl⟩
  -- the solution keeps `W ≥ W x₀`
  have hkeep : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, W x₀ ≤ W (φ t) := by
    intro T hT
    have hc : ContinuousOn φ (Icc 0 T) := hφ.continuousOn.mono Icc_subset_Ici_self
    refine forall_mem_Icc_of_local_step (Ω := {x | W x₀ ≤ W x}) hc
      (isClosed_le continuous_const hW.continuous) (by simp [hφ0]) ?_
    intro s hs hsΩ
    have hpos : 0 < fderiv ℝ W (φ s) (f (φ s)) :=
      hLie _ (hin s hs.1).le (hW₀.trans_le hsΩ)
    obtain ⟨y, hsy, hyT, hy⟩ := exists_Icc_mem_of_isOpen hc
      (isOpen_lt continuous_const hLc) hs hpos
    have hseg : IsIntegralCurveOn φ (fun _ x => f x) (Icc s y) :=
      hφ.mono fun t ht => le_trans hs.1 ht.1
    have hanti := antitoneOn_V_comp_traj (V := fun x => -W x) hWd.neg hWd.continuous.neg
      (convex_Icc s y) hseg fun t ht => by
        have := hy t (interior_subset ht)
        show fderiv ℝ (fun x => -W x) (φ t) (f (φ t)) ≤ 0
        rw [fderiv_fun_neg]
        simpa using this.le
    refine ⟨y, hsy, fun t ht => ?_⟩
    have := hanti ⟨le_rfl, hsy.le⟩ (Ioo_subset_Icc_self ht) ht.1.le
    simp only [Function.comp_apply, neg_le_neg_iff] at this
    exact (show W x₀ ≤ W (φ s) from hsΩ).trans this
  -- `W` grows at a uniform rate on the compact set `{‖x − x_eq‖ ≤ r, W x ≥ W x₀}`
  have hKc : IsCompact {x | ‖x - x_eq‖ ≤ r ∧ W x₀ ≤ W x} := by
    refine (isCompact_closedBall x_eq r).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le (continuous_norm.comp (continuous_sub_right x_eq))
        continuous_const).inter (isClosed_le continuous_const hW.continuous)
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.1
  exact false_of_lie_pos_on_compact hKc hWd hLc.continuousOn
    (fun x hx => hLie x hx.1 (hW₀.trans_le hx.2)) hφ fun t ht =>
      ⟨(hin t ht).le, hkeep t ht t ⟨ht, le_rfl⟩⟩

/-- **Chetaev's instability theorem for a field Lipschitz near the point**: a `C¹` function
positive at states arbitrarily close to the point and strictly increasing along the field
wherever it is positive within distance `r`. The field is replaced by a globally Lipschitz field
that agrees with it near the point (`exists_lipschitzWith_eqOn`). -/
@[tmio T, powerlib_foundation] theorem unstable_of_chetaev_lipschitzOn {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {U : Set ℝⁿ} {K : NNReal} {W : ℝⁿ → ℝ} {r : ℝ} (hU : U ∈ 𝓝 x_eq)
    (hf : LipschitzOnWith K f U) (hW : ContDiff ℝ 1 W) (hr : 0 < r)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ 0 < W x)
    (hLie : ∀ x, ‖x - x_eq‖ ≤ r → 0 < W x → 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  obtain ⟨G, K', hG, hGf⟩ := exists_lipschitzWith_eqOn hf
  obtain ⟨σ, hσ, hσU⟩ := Metric.mem_nhds_iff.mp hU
  have hev : f =ᶠ[𝓝 x_eq] G := Filter.mem_of_superset hU fun x hx => hGf hx
  rw [unstable_congr_nhds hev]
  refine unstable_of_chetaev_lipschitzWith (r := min r (σ / 2)) hG hW
    (lt_min hr (half_pos hσ)) hseed fun x hx hWx => ?_
  have hxU : x ∈ U := hσU (by
    rw [mem_ball, dist_eq_norm]
    linarith [min_le_right r (σ / 2)])
  rw [← hGf hxU]
  exact hLie x (hx.trans (min_le_left _ _)) hWx

end ChetaevLipschitz

section Classical

open Set Filter Topology

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- A function that does not increase along the field near a point, and takes values below its
value at the point arbitrarily close to it, rules out local asymptotic stability of a `C¹`
field: a solution through such a state keeps the function below its value at the point. -/
@[tmio T, powerlib_foundation] theorem not_localAsymptoticStable_of_lie_nonpos {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {V : ℝⁿ → ℝ} {ρ : ℝ} (hf : ContDiff ℝ 1 f) (hV : Differentiable ℝ V)
    (hρ : 0 < ρ) (hLie : ∀ x, ‖x - x_eq‖ < ρ → fderiv ℝ V x (f x) ≤ 0)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ V x < V x_eq) :
    ¬ LocalAsymptoticStable f x_eq := by
  rintro ⟨hLS, c, hc, hconv⟩
  obtain ⟨δ₁, hδ₁, hex⟩ := exists_forward_of_lyapunovStable hf hLS one_pos
  obtain ⟨δ₂, hδ₂, hb⟩ := hLS ρ hρ
  obtain ⟨x, hx, hVx⟩ := hseed (min c (min δ₁ δ₂)) (lt_min hc (lt_min hδ₁ hδ₂))
  obtain ⟨φ, hφ0, hφ, -⟩ := hex 0 x (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlim : Tendsto φ atTop (𝓝 x_eq) :=
    hconv 0 φ hφ (by rw [hφ0]; exact hx.trans_le (min_le_left _ _))
  have hmono : ∀ t, 0 ≤ t → V (φ t) ≤ V x := by
    intro t ht
    have hseg : IsTrajectoryOn φ f 0 t := hφ.mono Icc_subset_Ici_self
    have hin : ∀ s ∈ Icc 0 t, ‖φ s - x_eq‖ < ρ := fun s hs =>
      hb 0 t φ hseg (by rw [hφ0]; exact hx.trans_le ((min_le_right _ _).trans
        (min_le_right _ _))) s hs
    have hanti := antitoneOn_V_comp_traj hV hV.continuous (convex_Icc 0 t) hseg
      (fun s hs => hLie _ (hin s (interior_subset hs)))
    have := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simpa [hφ0] using this
  have hlimV : Tendsto (fun t => V (φ t)) atTop (𝓝 (V x_eq)) :=
    (hV.continuous.tendsto x_eq).comp hlim
  have : V x_eq ≤ V x := le_of_tendsto hlimV (eventually_atTop.mpr ⟨0, hmono⟩)
  linarith

/-- Equilibria accumulating at a point rule out its local asymptotic stability: the constant
solution at a nearby equilibrium does not converge to the point. -/
@[tmio T, powerlib_foundation] theorem not_localAsymptoticStable_of_equilibria {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} (h : ∀ ε > 0, ∃ x, x ≠ x_eq ∧ ‖x - x_eq‖ < ε ∧ f x = 0) :
    ¬ LocalAsymptoticStable f x_eq := by
  rintro ⟨-, c, hc, hconv⟩
  obtain ⟨x, hne, hx, hfx⟩ := h c hc
  have hcurve : IsIntegralCurveOn (fun _ : ℝ => x) (fun _ y => f y) (Ici 0) := fun t _ => by
    simp only [hfx]
    exact hasDerivWithinAt_const _ _ _
  exact hne (tendsto_nhds_unique tendsto_const_nhds (hconv 0 _ hcurve hx))

/-- A half-line of equilibria `x* + t v` (`t > 0`, `v ≠ 0`) rules out local asymptotic stability
of `x*` (`not_localAsymptoticStable_of_equilibria`): a line of equilibria through the point, as
for a field that does not depend on one coordinate. -/
@[tmio T, powerlib_foundation] theorem not_localAsymptoticStable_of_line {f : ℝⁿ → ℝⁿ}
    {x_eq v : ℝⁿ} (hv : v ≠ 0) (hline : ∀ t : ℝ, 0 < t → f (x_eq + t • v) = 0) :
    ¬ LocalAsymptoticStable f x_eq := by
  refine not_localAsymptoticStable_of_equilibria fun ε hε => ?_
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht : 0 < ε / (2 * ‖v‖) := by positivity
  refine ⟨x_eq + (ε / (2 * ‖v‖)) • v, fun h => ?_, ?_, hline _ ht⟩
  · have h0 : (ε / (2 * ‖v‖)) • v = 0 := by simpa using h
    exact hv ((smul_eq_zero.mp h0).resolve_left ht.ne')
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
    linarith

/-- **Chetaev's instability theorem** (classical form). A `C¹` function `W` that is positive at
states arbitrarily close to the point and strictly increases along the field wherever it is
positive within distance `r` makes the point of a `C¹` field unstable. -/
@[tmio T, powerlib_foundation] theorem unstable_of_chetaev {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ} {W : ℝⁿ → ℝ}
    {r : ℝ} (hf : ContDiff ℝ 1 f) (hW : ContDiff ℝ 1 W) (hr : 0 < r)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ 0 < W x)
    (hLie : ∀ x, ‖x - x_eq‖ ≤ r → 0 < W x → 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  obtain ⟨K, U, hU, hfU⟩ := (hf.contDiffAt (x := x_eq)).exists_lipschitzOnWith
  exact unstable_of_chetaev_lipschitzOn hU hfU hW hr hseed hLie

/-- **Chetaev's theorem on a dissipated level set.** A `C¹` energy `E` that does not increase
along the field near the point and takes values below `E x*` arbitrarily close to it, together with
a `C¹` function `W` that strictly increases along the field wherever `E < E x*` near the point,
makes the point of a `C¹` field unstable: a solution started below the level of `x*` stays there,
and `W` grows at a uniform rate on the compact part of that sublevel near `x*`. -/
@[tmio T, powerlib_foundation] theorem unstable_of_lie_nonpos_of_lie_pos {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ}
    {E W : ℝⁿ → ℝ} {r : ℝ} (hf : ContDiff ℝ 1 f) (hE : ContDiff ℝ 1 E) (hW : ContDiff ℝ 1 W)
    (hr : 0 < r) (hELie : ∀ x, ‖x - x_eq‖ ≤ r → fderiv ℝ E x (f x) ≤ 0)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ E x < E x_eq)
    (hWLie : ∀ x, ‖x - x_eq‖ ≤ r → E x < E x_eq → 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  intro hLS
  have hEd : Differentiable ℝ E := hE.differentiable one_ne_zero
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hLc : Continuous fun x => fderiv ℝ W x (f x) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply hf.continuous
  obtain ⟨δ₁, hδ₁, hex⟩ := exists_forward_of_lyapunovStable hf hLS one_pos
  obtain ⟨δ₂, hδ₂, hb⟩ := hLS r hr
  obtain ⟨x₀, hx₀, hE₀⟩ := hseed (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  obtain ⟨φ, hφ0, hφ, -⟩ := hex 0 x₀ (hx₀.trans_le (min_le_left _ _))
  have hin : ∀ t, 0 ≤ t → ‖φ t - x_eq‖ < r := fun t ht =>
    hb 0 t φ (hφ.mono Icc_subset_Ici_self) (by rw [hφ0]; exact hx₀.trans_le (min_le_right _ _))
      t ⟨ht, le_rfl⟩
  have hlev : ∀ t, 0 ≤ t → E (φ t) ≤ E x₀ := by
    intro t ht
    have hanti := antitoneOn_V_comp_traj hEd hEd.continuous (convex_Icc 0 t)
      (hφ.mono Icc_subset_Ici_self) fun s hs => hELie _ (hin s (interior_subset hs).1).le
    have := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simpa [hφ0] using this
  have hKc : IsCompact {x | ‖x - x_eq‖ ≤ r ∧ E x ≤ E x₀} := by
    refine (isCompact_closedBall x_eq r).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le (continuous_norm.comp (continuous_sub_right x_eq)) continuous_const).inter
        (isClosed_le hE.continuous continuous_const)
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.1
  exact false_of_lie_pos_on_compact hKc hWd hLc.continuousOn
    (fun x hx => hWLie x hx.1 (hx.2.trans_lt hE₀)) hφ fun t ht => ⟨(hin t ht).le, hlev t ht⟩

end Classical

/-! ## Fields that are `C¹` only near the point -/

section Local

open Set Filter Topology Metric

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- A function that does not increase along a locally `C¹` field near a point, and takes values
below its value at the point arbitrarily close to it, rules out local asymptotic stability. -/
@[tmio T, powerlib_foundation] theorem not_localAsymptoticStable_of_lie_nonpos_local {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {U : Set ℝⁿ} {V : ℝⁿ → ℝ} {ρ : ℝ} (hU : IsOpen U) (hx : x_eq ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hV : Differentiable ℝ V) (hρ : 0 < ρ)
    (hLie : ∀ x ∈ U, ‖x - x_eq‖ < ρ → fderiv ℝ V x (f x) ≤ 0)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ V x < V x_eq) :
    ¬ LocalAsymptoticStable f x_eq := by
  obtain ⟨g, hg, hgf, σ, hσ, hball⟩ := exists_contDiff_ball hU hx hf
  intro h
  refine not_localAsymptoticStable_of_lie_nonpos (ρ := min ρ σ) hg hV (lt_min hρ hσ)
    (fun y hy => ?_) hseed (localAsymptoticStable_congr_nhds hgf h)
  obtain ⟨hgy, hyU⟩ := hball y (hy.trans_le (min_le_right _ _))
  rw [hgy]
  exact hLie y hyU (hy.trans_le (min_le_left _ _))

/-- **Chetaev's instability theorem** for a field that is `C¹` on an open neighbourhood `U` of the
point: a `C¹` function positive at states arbitrarily close to the point and strictly increasing
along the field wherever it is positive, within `U` and distance `r`. -/
@[tmio T, powerlib_foundation] theorem unstable_of_chetaev_local {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ}
    {U : Set ℝⁿ} {W : ℝⁿ → ℝ} {r : ℝ} (hU : IsOpen U) (hx : x_eq ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hW : ContDiff ℝ 1 W) (hr : 0 < r)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ 0 < W x)
    (hLie : ∀ x ∈ U, ‖x - x_eq‖ ≤ r → 0 < W x → 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  obtain ⟨g, hg, hgf, σ, hσ, hball⟩ := exists_contDiff_ball hU hx hf
  rw [unstable_congr_nhds hgf.symm]
  refine unstable_of_chetaev (r := min r (σ / 2)) hg hW (lt_min hr (by positivity)) hseed
    (fun y hy hWy => ?_)
  obtain ⟨hgy, hyU⟩ := hball y (hy.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  rw [hgy]
  exact hLie y hyU (hy.trans (min_le_left _ _)) hWy

/-- **Chetaev's theorem on a non-increasing level set**, for a field that is `C¹` on an open
neighbourhood `U` of the point: an energy `E` that does not increase along the field near the
point and takes values below `E x*` arbitrarily close to it, and a function `W` that strictly
increases wherever `E < E x*` near the point. -/
@[tmio T, powerlib_foundation] theorem unstable_of_lie_nonpos_of_lie_pos_local {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {U : Set ℝⁿ} {E W : ℝⁿ → ℝ} {r : ℝ} (hU : IsOpen U) (hx : x_eq ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hE : ContDiff ℝ 1 E) (hW : ContDiff ℝ 1 W) (hr : 0 < r)
    (hELie : ∀ x ∈ U, ‖x - x_eq‖ ≤ r → fderiv ℝ E x (f x) ≤ 0)
    (hseed : ∀ ε > 0, ∃ x, ‖x - x_eq‖ < ε ∧ E x < E x_eq)
    (hWLie : ∀ x ∈ U, ‖x - x_eq‖ ≤ r → E x < E x_eq → 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  obtain ⟨g, hg, hgf, σ, hσ, hball⟩ := exists_contDiff_ball hU hx hf
  rw [unstable_congr_nhds hgf.symm]
  have hmem : ∀ y, ‖y - x_eq‖ ≤ min r (σ / 2) → g y = f y ∧ y ∈ U := fun y hy =>
    hball y (hy.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  refine unstable_of_lie_nonpos_of_lie_pos (r := min r (σ / 2)) hg hE hW
    (lt_min hr (by positivity)) (fun y hy => ?_) hseed (fun y hy hEy => ?_)
  · obtain ⟨hgy, hyU⟩ := hmem y hy
    rw [hgy]
    exact hELie y hyU (hy.trans (min_le_left _ _))
  · obtain ⟨hgy, hyU⟩ := hmem y hy
    rw [hgy]
    exact hWLie y hyU (hy.trans (min_le_left _ _)) hEy

/-- **A conserved coordinate driving another** (Chetaev). If, on an open neighbourhood `U` of the
point where the field is `C¹`, the coordinate `x_i` is conserved (`ẋ_i = 0`) and drives another
coordinate through a `C¹` function, `ẋ_j = g(x_i)`, and `g` does not vanish at values arbitrarily
close to `x*_i`, the point is unstable: `W = (x_j − x*_j) g(x_i)` has `Ẇ = g(x_i)²` (a frozen
error with a drifting integrator). -/
@[tmio T, powerlib_foundation] theorem unstable_of_conserved_drive_local {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ}
    {U : Set ℝⁿ} {i j : Fin n} {g : ℝ → ℝ} (hU : IsOpen U) (hx : x_eq ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hij : i ≠ j) (hg : ContDiff ℝ 1 g)
    (hgne : ∀ ε > 0, ∃ s, |s - x_eq i| < ε ∧ g s ≠ 0)
    (hfi : ∀ x ∈ U, f x i = 0) (hfj : ∀ x ∈ U, f x j = g (x i)) :
    Unstable f x_eq := by
  refine unstable_of_chetaev_local (W := fun y : ℝⁿ => (y j - x_eq j) * g (y i)) (r := 1) hU hx hf
    (by fun_prop) one_pos (fun ε hε => ?_) fun x hxU _ hWx => ?_
  · obtain ⟨s, hs, hgs⟩ := hgne (ε / 2) (half_pos hε)
    have hδ : 0 < ε / (4 * (|g s| + 1)) := by positivity
    have hδg : ε / (4 * (|g s| + 1)) * |g s| < ε / 4 := by
      have h1 : ε / (4 * (|g s| + 1)) * (|g s| + 1) = ε / 4 := by field_simp
      nlinarith
    refine ⟨x_eq + EuclideanSpace.single i (s - x_eq i) +
      EuclideanSpace.single j (ε / (4 * (|g s| + 1)) * g s), ?_, ?_⟩
    · rw [add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [EuclideanSpace.single, EuclideanSpace.single, PiLp.norm_single, PiLp.norm_single,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      linarith
    · simp [hij, hij.symm]
      linarith [mul_pos hδ (mul_self_pos.mpr hgs)]
  · have hd : HasFDerivAt (fun y : ℝⁿ => (y j - x_eq j) * g (y i)) _ x :=
      ((hasFDerivAt_coord j x).sub_const (x_eq j)).mul
        (((hg.differentiable one_ne_zero) (x i)).hasDerivAt.comp_hasFDerivAt x
          (hasFDerivAt_coord i x))
    have hgx : g (x i) ≠ 0 := fun h => by simp [h] at hWx
    rw [hd.fderiv]
    simpa [hfi x hxU, hfj x hxU] using hgx

/-- **A repelling coordinate** (Chetaev with `W = (x_i − x*_i)²`). If, on an open neighbourhood
`U` of the point where the field is `C¹`, the coordinate `x_i` moves away from `x*_i` wherever it
differs from it, `(x_i − x*_i) ẋ_i > 0`, the point is unstable. -/
@[tmio T, powerlib_foundation] theorem unstable_of_repelling_coord_local {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {U : Set ℝⁿ} {i : Fin n} (hU : IsOpen U) (hx : x_eq ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hrep : ∀ x ∈ U, x i ≠ x_eq i → 0 < (x i - x_eq i) * f x i) :
    Unstable f x_eq := by
  refine unstable_of_chetaev_local (W := fun y : ℝⁿ => (y i - x_eq i) ^ 2) (r := 1) hU hx hf
    (by fun_prop) one_pos (fun ε hε => ⟨x_eq + EuclideanSpace.single i (ε / 2), ?_, ?_⟩)
    fun x hxU _ hWx => ?_
  · rw [add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  · simp
    positivity
  · have hd : HasFDerivAt (fun y : ℝⁿ => (y i - x_eq i) ^ 2) _ x :=
      ((hasFDerivAt_coord i x).sub_const (x_eq i)).pow 2
    have hne : x i ≠ x_eq i := fun h => by simp [h] at hWx
    have := hrep x hxU hne
    rw [hd.fderiv]
    simp
    nlinarith

end Local

/-! ## Criteria on a punctured neighbourhood -/

section Eventually

open Set Filter Topology Metric Asymptotics

variable {n : ℕ}
local notation "ℝⁿ" => State n

/-- States arbitrarily close to a point of a nontrivial Euclidean space with an eventual
punctured-neighbourhood property. -/
@[tmio T, powerlib_foundation] private theorem exists_near_of_eventually (hn : 0 < n)
    {x_eq : ℝⁿ} {P : ℝⁿ → Prop} (h : ∀ᶠ x in 𝓝[≠] x_eq, P x) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, ‖x - x_eq‖ < ε ∧ x ≠ x_eq ∧ P x := by
  obtain ⟨r, hr, hP⟩ := exists_radius_of_eventually h
  set e : ℝⁿ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1 with he
  have hen : ‖e‖ = 1 := by rw [he, EuclideanSpace.single, PiLp.norm_single, norm_one]
  set t := min ε r / 2 with ht
  have htpos : 0 < t := by positivity
  have hnorm : ‖(x_eq + t • e) - x_eq‖ = t := by
    rw [add_sub_cancel_left, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_pos htpos]
  have htε : t < ε := by
    have := min_le_left ε r
    linarith
  have htr : t < r := by
    have := min_le_right ε r
    linarith
  have hne : x_eq + t • e ≠ x_eq := fun h => by
    rw [h, sub_self, norm_zero] at hnorm
    linarith
  exact ⟨x_eq + t • e, by rw [hnorm]; exact htε, hne, hP _ (by rw [hnorm]; exact htr) hne⟩

/-- **Chetaev on a punctured neighbourhood.** A `C¹` function vanishing at the point, positive
with positive derivative along a `C¹` field on a punctured neighbourhood, makes the point
unstable. -/
@[tmio T, powerlib_foundation] theorem unstable_of_eventually_chetaev (hn : 0 < n) {f : ℝⁿ → ℝⁿ}
    {x_eq : ℝⁿ} {W : ℝⁿ → ℝ} (hf : ContDiff ℝ 1 f) (hW : ContDiff ℝ 1 W) (hW0 : W x_eq = 0)
    (hpos : ∀ᶠ x in 𝓝[≠] x_eq, 0 < W x) (hLie : ∀ᶠ x in 𝓝[≠] x_eq, 0 < fderiv ℝ W x (f x)) :
    Unstable f x_eq := by
  obtain ⟨r, hr, hball⟩ := exists_radius_of_eventually hLie
  refine unstable_of_chetaev hf hW (half_pos hr) (fun ε hε => ?_) (fun x hx hWx => ?_)
  · obtain ⟨x, hx, -, hWx⟩ := exists_near_of_eventually hn hpos ε hε
    exact ⟨x, hx, hWx⟩
  · have hne : x ≠ x_eq := fun h => by rw [h, hW0] at hWx; exact lt_irrefl 0 hWx
    exact hball x (by linarith) hne

/-- **No attraction from a non-increasing function with lower values nearby** (eventual form). -/
@[tmio T, powerlib_foundation] theorem not_localAsymptoticStable_of_eventually_lie_nonpos
    {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ} {V : ℝⁿ → ℝ} (hf : ContDiff ℝ 1 f) (hV : Differentiable ℝ V)
    (hLie : ∀ᶠ x in 𝓝 x_eq, fderiv ℝ V x (f x) ≤ 0) (hseed : ∃ᶠ x in 𝓝 x_eq, V x < V x_eq) :
    ¬ LocalAsymptoticStable f x_eq := by
  rw [Metric.eventually_nhds_iff] at hLie
  obtain ⟨ρ, hρ, hLieρ⟩ := hLie
  refine not_localAsymptoticStable_of_lie_nonpos hf hV hρ
    (fun x hx => hLieρ (by rwa [dist_eq_norm])) fun ε hε => ?_
  obtain ⟨x, hx, hVx⟩ := (hseed.and_eventually (Metric.ball_mem_nhds x_eq hε)).exists
  exact ⟨x, by rw [← dist_eq_norm]; exact hVx, hx⟩

/-- **A linear functional that does not increase along the field rules out attraction.** If
`ℓ ≠ 0` and `ℓ (f x) ≤ 0` near `x_eq`, a `C¹` field is not locally asymptotically stable at
`x_eq`: states with a smaller value of `ℓ` lie arbitrarily close and `ℓ` never increases back
(`not_localAsymptoticStable_of_eventually_lie_nonpos` with `V = ℓ`). -/
@[tmio T, powerlib_foundation] theorem not_localAsymptoticStable_of_linear_lie_nonpos
    {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ} (hf : ContDiff ℝ 1 f) {ℓ : ℝⁿ →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hlie : ∀ᶠ x in 𝓝 x_eq, ℓ (f x) ≤ 0) : ¬ LocalAsymptoticStable f x_eq := by
  obtain ⟨d, hd⟩ : ∃ d, ℓ d ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  refine not_localAsymptoticStable_of_eventually_lie_nonpos hf ℓ.differentiable
    (hlie.mono fun x hx => by rwa [ℓ.fderiv]) ?_
  have hz := frequently_of_forall_smul (-(ℓ d) • d)
    (P := fun z => ℓ (x_eq + z) < ℓ x_eq) fun t ht => by
      simp only [map_add, map_smul, smul_eq_mul, add_lt_iff_neg_left]
      nlinarith [sq_pos_of_ne_zero hd]
  rw [← map_add_left_nhds_zero x_eq]
  exact Filter.frequently_map.mpr hz

/-- **Instability from a strictly decreasing function with lower values nearby.** If a `C¹`
function decreases strictly along a `C¹` field on a punctured neighbourhood of an equilibrium and
takes values below its value at the equilibrium at states arbitrarily close to it, the equilibrium
is unstable (`Dynamics.unstable_of_lie_nonpos_of_lie_pos` with `W = −E`). -/
@[tmio T, powerlib_foundation] theorem unstable_of_eventually_lie_neg {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ}
    {E : ℝⁿ → ℝ} (hf : ContDiff ℝ 1 f) (hfx : f x_eq = 0) (hE : ContDiff ℝ 1 E)
    (hLie : ∀ᶠ x in 𝓝[≠] x_eq, fderiv ℝ E x (f x) < 0) (hseed : ∃ᶠ x in 𝓝 x_eq, E x < E x_eq) :
    Unstable f x_eq := by
  obtain ⟨r, hr, hball⟩ := exists_radius_of_eventually hLie
  have hLie0 : fderiv ℝ E x_eq (f x_eq) = 0 := by rw [hfx, map_zero]
  refine unstable_of_lie_nonpos_of_lie_pos (W := fun x => -E x) hf hE hE.neg (half_pos hr)
    (fun x hx => ?_) (fun ε hε => ?_) (fun x hx hEx => ?_)
  · by_cases hne : x = x_eq
    · rw [hne, hLie0]
    · exact (hball x (by linarith) hne).le
  · obtain ⟨x, hx, hEx⟩ := (hseed.and_eventually (Metric.ball_mem_nhds x_eq hε)).exists
    exact ⟨x, by rw [← dist_eq_norm]; exact hEx, hx⟩
  · have hne : x ≠ x_eq := fun h => by rw [h] at hEx; exact lt_irrefl _ hEx
    rw [fderiv_fun_neg]
    simp only [neg_apply, neg_pos]
    exact hball x (by linarith) hne

end Eventually

/-! ## Obstructions to global attraction -/

section Global

open Filter Topology

/-- A field with an equilibrium `y ≠ x` has no globally asymptotically stable point `x`: the
constant solution at `y` does not converge to `x`. Generic. -/
@[tmio T, powerlib_foundation] theorem not_globallyAsymptoticallyStable_of_equilibrium_ne {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : f y = 0) (hne : y ≠ x) : ¬ Flow.GloballyAsymptoticallyStable f x := by
  rintro ⟨-, -, -, hconv⟩
  have hc : IsIntegralCurveOn (fun _ : ℝ => y) (fun _ z => f z) (Set.Ici 0) := by
    intro t _
    show HasDerivWithinAt (fun _ => y) (f y) (Set.Ici 0) t
    rw [hy]
    exact hasDerivWithinAt_const t (Set.Ici 0) y
  exact hne (tendsto_nhds_unique tendsto_const_nhds (hconv 0 _ hc))

end Global

end powerlib.Dynamics
