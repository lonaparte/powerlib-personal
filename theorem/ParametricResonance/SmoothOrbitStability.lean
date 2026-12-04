import theorem.ParametricResonance.SmoothForcedOrbit
import theorem.Periodic.OrbitalStability

/-! # The forced orbit of a smooth field is exponentially stable when its multipliers are inside

`SmoothForcedOrbit` gives, for a `C³` field `F(x, w)` with the drive `w₀ + ε d(t)` and state
perturbation `εA₀'`, the forced orbit and the Floquet multipliers of its variational equation.
Composed with `Periodic.OrbitalStability`, the stable case becomes a statement about the
nonlinear solutions: every solution of the driven system that starts close to the orbit converges
to it exponentially.

Model boundary.
* The hypotheses of `smooth_orbit_floquet_stable_vec` (critical eigen-data with modal
  coordinates, `ρ(e^{TA_s}) < 1`), or its scalar form with the drive `V̂ cos 2Ωt`; deviation
  coordinates `x = state − x₀`; solutions are integral curves on `[s, ∞)`.
* The conclusion holds for all small `ε > 0`, with `δ`, `K`, `β` depending on `ε`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.2 (stability of the forced trajectory decided by its Floquet
multipliers).

Results.
* `smooth_orbit_exp_stable_vec` — the forced orbit exists and is locally exponentially stable for
  the nonlinear driven system (the multipliers give `ρ < 1` by
  `LTI.spectralRadius_lt_one_iff_eig`); `smooth_orbit_exp_stable` — the same for a scalar input
  driven by `V̂ cos 2Ωt`.

Corrections.
None: an extension (orbital stability of the actual forced orbit).

Family and connection conclusions.
None: static evidence on smooth periodically forced ODEs (local exponential stability).
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbit
open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockAveraging (expS physLeft physRight)

section Smooth

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- End-to-end with orbital stability: under the hypotheses of `smooth_orbit_floquet_stable_vec`,
for all small `ε > 0` the forced periodic orbit `y` exists and is locally exponentially stable for
the nonlinear driven system: every solution starting within `δ` of `y(s)` approaches `y` with
`‖x(t) − y(t)‖ ≤ K e^{−β(t − s)} ‖x(s) − y(s)‖` (deviation coordinates `x = state − x₀`). -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_exp_stable_vec
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = TwoToOne.modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ),
        IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v)) (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨c, hc, hex, hfl⟩ := smooth_orbit_floquet_stable_vec hF hF0 hΩ hd hdp hβ hG hmod hz A0'
    hs hg
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨-, ρ, ε0, -, -, -, hρ, hε0, -, -, -, -, -, -, hJc, -⟩ :=
    smooth_estimates_vec hF hF0 hd ha A0'
  obtain ⟨R, KL, hR, hKL, hdR, hl⟩ :=
    exists_lipschitz_ball (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  refine ⟨c, hc, ?_⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε0 ∧ c * ε ≤ ρ ∧ c * ε ≤ R / 3 ∧ ε * a ≤ R / 3 := by
    have hlim : Tendsto (fun ε : ℝ => (ε, c * ε, c * ε, ε * a)) (𝓝[>] 0)
        (𝓝 (0, 0, 0, 0)) := by
      have hcont : Continuous (fun ε : ℝ => (ε, c * ε, c * ε, ε * a)) := by fun_prop
      have h0 := hcont.tendsto 0
      simp only [mul_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hopen : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, 0, 0, 0),
        p.1 < ε0 ∧ p.2.1 < ρ ∧ p.2.2.1 < R / 3 ∧ p.2.2.2 < R / 3 := by
      refine ((continuous_fst.tendsto _).eventually (gt_mem_nhds hε0)).and
        (((continuous_fst.comp continuous_snd).tendsto _).eventually (gt_mem_nhds hρ) |>.and
        ((((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < R / 3))).and
        (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < R / 3)))))
    filter_upwards [hlim.eventually hopen] with ε hε
    exact ⟨hε.1.le, hε.2.1.le, hε.2.2.1.le, hε.2.2.2.le⟩
  filter_upwards [hex, hfl, hsmall, self_mem_nhdsWithin] with ε hεex hεfl ⟨hε0', hcρ, hcR, hVR⟩
    hεpos
  obtain ⟨y, hper, hbd, hode⟩ := hεex
  refine ⟨y, hper, hbd, hode, ?_⟩
  have hεpos' : 0 < ε := hεpos
  have hT : 0 < 2 * Real.pi / (2 * Ω) := by positivity
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hode t).continuousAt
  have hJcont : Continuous fun t => smJV F q0 d A0' ε t (y t) :=
    (hJc ε hεpos'.le hε0').comp_continuous (continuous_id.prodMk hyc) fun t =>
      Set.mk_mem_prod (Set.mem_univ _) (mem_closedBall_zero_iff.2 ((hbd t).trans hcρ))
  have hJp : Function.Periodic (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) := by
    intro t
    simp only [smJV, hper t, hdp t]
  have hsr' := (LTI.spectralRadius_lt_one_iff_eig _).2 (hεfl y hper hbd hode)
  have hpt : ∀ t (v : X → ℝ), ‖v - y t‖ ≤ R / 3 →
      ‖((q0.1 + v, q0.2 + ε • d t) : (X → ℝ) × W) - q0‖ ≤ 2 * R / 3 := by
    intro t v hv
    have h1 : ‖v‖ ≤ 2 * R / 3 := by
      have h2 : ‖v‖ ≤ ‖y t‖ + ‖v - y t‖ := by
        have := norm_add_le (y t) (v - y t); simpa using this
      linarith [hbd t]
    have h3 : ‖ε • d t‖ ≤ 2 * R / 3 := by
      rw [norm_smul, Real.norm_of_nonneg hεpos'.le]
      have := mul_le_mul_of_nonneg_left (ha t) hεpos'.le
      linarith
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    exact max_le h1 h3
  have hφ : Continuous fun p : ℝ × (X → ℝ) => ((q0.1 + p.2, q0.2 + ε • d p.1) : (X → ℝ) × W) :=
    (continuous_const.add continuous_snd).prodMk
      (continuous_const.add ((hd.comp continuous_fst).const_smul ε))
  have hGc : ContinuousOn (fun p : ℝ × (X → ℝ) =>
      F (q0.1 + p.2, q0.2 + ε • d p.1) + ε • (A0' *ᵥ p.2)) {p | ‖p.2 - y p.1‖ ≤ R / 3} := by
    intro p hp
    have hmem : ((q0.1 + p.2, q0.2 + ε • d p.1) : (X → ℝ) × W) ∈ closedBall q0 R := by
      rw [mem_closedBall, dist_eq_norm]; have := hpt p.1 p.2 hp; linarith
    refine ContinuousWithinAt.add ?_ ?_
    · exact (ContinuousAt.comp (g := F) (x := p) (f := fun p : ℝ × (X → ℝ) =>
        ((q0.1 + p.2, q0.2 + ε • d p.1) : (X → ℝ) × W)) (hdR _ hmem).continuousAt
        hφ.continuousAt).continuousWithinAt
    · exact (by fun_prop : Continuous fun p : ℝ × (X → ℝ) => ε • (A0' *ᵥ p.2)).continuousWithinAt
  have hRem : ∀ t (e : X → ℝ), ‖e‖ ≤ R / 3 →
      ‖(F (q0.1 + (y t + e), q0.2 + ε • d t) + ε • (A0' *ᵥ (y t + e))) -
        (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) -
        smJV F q0 d A0' ε t (y t) *ᵥ e‖ ≤ KL * ‖e‖ ^ 2 := by
    intro t e he
    set b : (X → ℝ) × W := (q0.1 + y t, q0.2 + ε • d t) with hbd'
    have hb : ‖b - q0‖ ≤ 2 * R / 3 := hpt t (y t) (by simp; positivity)
    have hsub : closedBall b ‖((e, (0 : W)) : (X → ℝ) × W)‖ ⊆ closedBall q0 R := by
      intro q hq
      rw [mem_closedBall, dist_eq_norm] at hq ⊢
      rw [norm_prod_zero] at hq
      have := norm_sub_le_norm_sub_add_norm_sub q b q0
      linarith
    have hq := quad_remainder hKL hdR hl hsub
    rw [norm_prod_zero] at hq
    have e1 : ((q0.1 + (y t + e), q0.2 + ε • d t) : (X → ℝ) × W) = b + (e, 0) := by
      rw [hbd']; ext <;> simp [add_assoc]
    have e2 : smJV F q0 d A0' ε t (y t) *ᵥ e = fderiv ℝ F b (e, 0) + ε • (A0' *ᵥ e) := by
      rw [smJV, Matrix.add_mulVec, Matrix.smul_mulVec, matX_mulVec]
    rw [e1, e2, Matrix.mulVec_add, smul_add]
    convert hq using 2
    abel
  exact Periodic.exp_stable_of_floquet hT hJcont hJp hsr' hode (by positivity) hKL hGc hRem

end Smooth

section Scalar

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- End-to-end with orbital stability for a scalar input driven by `V̂ cos 2Ωt`: under the
hypotheses of `smooth_orbit_floquet_stable`, for all small `ε > 0` the forced orbit is locally
exponentially stable for the nonlinear driven system. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_exp_stable {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {Vh Ω : ℝ} (hΩ : 0 < Ω)
    {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (smA1 F q0 Vh z *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
        ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ),
        IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
          ε • (A0' *ᵥ v)) (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨hd, hdp, hβ, hG⟩ := cos_drive F q0 Vh (by positivity : (2 * Ω) ≠ 0)
  exact smooth_orbit_exp_stable_vec hF hF0 hΩ hd hdp hβ hG hmod hz A0' hs hg

end Scalar

end powerlib.ParametricResonance.ForcedOrbit
