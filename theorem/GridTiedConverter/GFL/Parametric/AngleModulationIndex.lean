import theorem.GridTiedConverter.GFL.Parametric.PortModulation
import theorem.GridTiedConverter.GFL.Parametric.PLLBlock

/-! # GFL converter under a 2:1 grid-angle variation: relative dynamics, Hopf surface and the index

`GFL.Parametric.PortModulation` gives the Floquet multipliers of the forced orbit at a Hopf point
of the DVC mode, for every grid source. This module completes the remaining steps of the source's
argument:
* the relative dynamics about the forced trajectory (p. 19);
* the Hopf surface in closed form (`Criteria.quartic_hopf_iff`, `Criteria.quartic_hopf_freq` on
  the coefficients `a₃, …, a₀` of `D_GFL`);
* the instability index `ε𝒜_m` of pp. 26–27 as the hypothesis of the Floquet theorems;
* the structure of the modulation (pp. 24–25) and the decoupled limit `Γ = 0`.

Model boundary.
* The field `afield` of `GFL.Parametric.AngleModulation` in the absolute PLL angle, at the
  operating point `V₀ sin δ₀ = X_g i_{d0}`, under `θ_g = θ_{g0} + ε cos ω_p t`; for the index
  theorems the grid source `(v̂, θ̂)` of `GridModulation` (the angle source is `(0, 1)`).
* `relative_dynamics` assumes `A₀` Hurwitz (the forced orbit is then the unique small periodic
  solution); the index theorems assume the Hopf conditions of `AngleModulationHopf`.
* The decay and detuning of the perturbed mode are of order `ε`: `σ_m = −ε Re λ₁` and
  `Δ_m = ε Im λ₁` with `λ₁ = l A₀' r`. This is the distinguished limit in which the source's
  first-order averaging is exact; there `ε𝒜_m = |g_m|/(2|λ₁|)` for every `ε > 0`. A fixed
  decay `σ_m` (independent of `ε`) is outside this module: for it the source's `𝒜_m` is a
  statement about the averaged model only.

Source: slides "Hidden Instability of Grid-Following Converters Under Small Grid Angle
Variations" (KTH, 2026-11-27), pp. 19, 24–27.

Results.
* `smJ_eq_jac` — the variational matrix of the absolute-angle system is the source's `J_p` at
  `η = y − w e₁`, plus `εA₀'`.
* `relative_dynamics` — p. 19: about the forced orbit,
  `F(η_p + ξ) − F(η_p) = [A₀ + ε Re{A₁e^{jω_pt}}]ξ + O(ε²‖ξ‖ + ‖ξ‖²)`, with `A₁ = gA1(z⁽¹⁾(jω_p))`
  (`ForcedOrbit.field_orbit_expansion`).
* `orbit_gfl_index_stable`, `orbit_gfl_index_unstable` — p. 27 as Floquet theorems on the actual
  forced orbit of the grid source `(v̂, θ̂)`: `ε𝒜_m < 1` (with `Re λ₁ < 0`) gives all multipliers
  inside the unit circle and `ε𝒜_m > 1` gives parametric instability, for all small `ε > 0`
  (`orbit_gfl_chart_stable`, `orbit_gfl_chart_unstable` at the chart `Φ = id`, through the
  threshold arithmetic `norm_half_sq_lt_iff`, `lt_norm_half_sq_iff`). The rotating frame
  `q = c e^{jω_pt/2}` preserves the modulus (`Complex.norm_exp_ofReal_mul_I`), hence the growth
  rates.
* `delta_ratio_lt_one_iff` — p. 24: the `(3, 1)` angle part of the pump is the smaller one iff
  `|w₃₁| < tan²δ₀ |w_ik|`.
* `dvc_pll_gains_const` — p. 25: the DVC-to-PLL gains do not depend on the state, so the forced
  trajectory does not modulate them.
* `zc_decoupled` — with `Γ = X_g A₃₁ = 0`, `D_GFL = L_PLL · L_dc`
  (`DCLink.FourState.decoupled_of_Gamma_zero`) and the first-order angle response is the PLL
  transfer `z₁⁽¹⁾ = −s²/L_PLL(s)`; at no load `A₁ = 0` (`gA1_zc_noload`).

Corrections.
None. The source's criterion `ε𝒜_m ≶ 1` is proved for the actual system in the distinguished
limit above; for a decay `σ_m` of order one it remains a first-order averaging estimate.

Family and connection conclusions.
* The GFL index criterion is the same `|g/2| ≶ |λ₁|` criterion as the GFM theorems
  (`SmoothForcedOrbit`), applied to the DVC mode coupled to the PLL through `Γ`.
* With `Γ = 0` the GFL angle response reduces to the negative PLL sensitivity
  (`PLLBlock.transfer_pllBlock`), as the GFM droop response `1 − z_δ` is the loop sensitivity
  (`GFM.DroopCore.one_sub_forced_zero` in `DroopPump`).
-/

noncomputable section
namespace powerlib.GFL.Parametric.AngleModulation
open Complex Matrix Filter Topology Metric
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smJ smJV harm gridSrc)
open scoped Matrix.Norms.Operator

namespace Params
variable (p : Params)

/-- The variational matrix of the absolute-angle system is the source's GFL Jacobian `J_p` at the
deviation `η = y − w e₁`, plus `εA₀'`. -/
@[tmio M, powerlib_domain] theorem smJ_eq_jac {ω ε t : ℝ} (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    {y : Fin 4 → ℝ} (hy : 1 + y 2 ≠ 0) :
    smJ p.afield (p.xs, 0) 1 ω A0' ε t y =
      p.jac (p.xs + (y - (ε * Real.cos (ω * t)) • Pi.single 0 1)) + ε • A0' := by
  have hq : (p.xs + y, (0 : ℝ) + ε * (1 * Real.cos (ω * t))).1 2 ≠ 0 := by
    simpa [xs, add_comm] using hy
  simp only [ParametricResonance.ForcedOrbit.smJ, ParametricResonance.ForcedOrbit.smJV, smul_eq_mul]
  rw [p.matX_afield hq]
  simp [add_sub_assoc]

/-- The relative dynamics about the forced trajectory (p. 19): along the orbit,
`F(η_p + ξ) − F(η_p) = [A₀ + ε Re{A₁e^{jω_pt}}]ξ + O(ε²‖ξ‖ + ‖ξ‖²)`
(`ForcedOrbit.field_orbit_expansion` on the forced orbit of `orbit_angle`). -/
@[tmio M, powerlib_domain] theorem relative_dynamics
    (hs : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) (hA : LinearSystems.IsHurwitz p.A0) {ω : ℝ}
    (hω : 0 < ω) :
    ∃ c K L r ε3, 0 ≤ c ∧ 0 ≤ K ∧ 0 ≤ L ∧ 0 < r ∧ 0 < ε3 ∧ ∀ ε, 0 < ε → ε ≤ ε3 →
      (∃ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (p.afield (p.xs + y t, ε * Real.cos (ω * t))) t) ∧
      ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (p.afield (p.xs + y t, ε * Real.cos (ω * t))) t) →
        ∀ (t : ℝ) (ξ : Fin 4 → ℝ), ‖ξ‖ ≤ r →
          ‖p.afield (p.xs + y t + ξ, ε * Real.cos (ω * t)) -
              p.afield (p.xs + y t, ε * Real.cos (ω * t)) -
            (p.A0 + ε • TwoToOne.modReal (p.gA1 (p.zc (ω * I))) ω t) *ᵥ ξ‖ ≤
            K * ε ^ 2 * ‖ξ‖ + L * ‖ξ‖ ^ 2 := by
  obtain ⟨c, C, ε1, hc, hC, hε1, H⟩ := p.orbit_angle hs hA hω
  have hD : p.Dg (ω * I) ≠ 0 := by
    rw [← p.det_characteristicMatrix_A0 hs]
    exact Criteria.det_characteristicMatrix_ne_zero_of_isHurwitz hA (by simp)
  obtain ⟨K, L, r, ε2, hK, hL, hr, hε2, HR⟩ := ForcedOrbit.field_orbit_expansion
    (p.contDiffAt_afield (by simp [xs])) (p.afield_xs hs) hω.ne' (p.hz_afield hs hD) (C := C) hc
  refine ⟨c, K, L, r, min ε1 ε2, hc, hK, hL, hr, lt_min hε1 hε2, fun ε hε hε' => ?_⟩
  obtain ⟨hex, -, hexp⟩ := H ε hε (hε'.trans (min_le_left _ _))
  refine ⟨hex, fun y hy1 hy2 hy3 t ξ hξ => ?_⟩
  have hexp' : ‖y t - ε • harm (p.zc (ω * I) + Pi.single 0 1) ω t‖ ≤ C * ε ^ 2 := by
    have h := (hexp y hy1 hy2 hy3).2 t
    rw [harm_add_single, smul_add, smul_smul]
    convert h using 2
    abel
  have h := HR ε hε.le (hε'.trans (min_le_right _ _)) t (y t) ξ (hy2 t) hexp' hξ
  rw [p.matX_afield_xs hs, p.smA1_afield hs] at h
  simpa using h

end Params

/-- p. 24: the `(3, 1)` angle part is the smaller one exactly when `|w₃₁| < tan²δ₀ |w_ik|`. -/
@[tmio M, powerlib_domain] theorem delta_ratio_lt_one_iff {δ0 : ℝ} (hsn : Real.sin δ0 ≠ 0)
    (hcs : Real.cos δ0 ≠ 0) {z1 w31 w r1 rk : ℂ} (hz : z1 ≠ 0) (hw : w ≠ 0) (hr1 : r1 ≠ 0)
    (hrk : rk ≠ 0) :
    ‖(Real.cot δ0 : ℂ) * z1 * (star r1 / r1) * w31‖ /
        ‖(-(Real.tan δ0 : ℂ)) * z1 * (star rk / rk) * w‖ < 1 ↔
      ‖w31‖ < |Real.tan δ0| ^ 2 * ‖w‖ := by
  rw [delta_ratio hsn hcs hz hw hr1 hrk]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ht : |Real.tan δ0| = (|Real.cot δ0|)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, abs_div, abs_div, inv_div]
  have hct : 0 < |Real.cot δ0| := by
    rw [Real.cot_eq_cos_div_sin]; exact abs_pos.2 (div_ne_zero hcs hsn)
  rw [ht, div_lt_one hw', inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

namespace Params
variable (p : Params)

/-- p. 25: the DVC-to-PLL gains `∂(δ̇, ξ̇_PLL)/∂(v_dc, ξ_DVC)` are the same at every state, so the
periodic trajectory does not modulate them; `(3, 1)` is the `δ → v̇_dc` gain. -/
@[tmio M, powerlib_domain] theorem dvc_pll_gains_const (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    p.jac x 0 2 = p.A0 0 2 ∧ p.jac x 0 3 = p.A0 0 3 ∧ p.jac x 1 2 = p.A0 1 2 ∧
      p.jac x 1 3 = p.A0 1 3 ∧ p.gA1 z 0 2 = 0 ∧ p.gA1 z 0 3 = 0 ∧ p.gA1 z 1 2 = 0 ∧
      p.gA1 z 1 3 = 0 := by
  simp [jac, A0, gA1]

/-- p. 27 as a Floquet theorem, for the grid source `(v̂, θ̂)` (the angle source is `(0, 1)`): at
the Hopf point, with the decay and detuning `ελ₁` (`Re λ₁ < 0`), `ε𝒜_m = |g_m|/(2|λ₁|) < 1` gives,
for all small `ε > 0`, the forced orbit with all Floquet multipliers inside the unit circle. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_index_stable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    (v θ : ℂ) (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : (p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))).re < 0)
    (hidx : ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I)))‖ /
      (2 * ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖) < 1) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (w : Fin 4 → ℂ), w ≠ 0 →
          (Periodic.monodromy (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε t
            (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ w = μ • w → ‖μ‖ < 1 := by
  have hl1 : p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I)) ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have key : ∀ g l : ℂ, l ≠ 0 → ‖g‖ / (2 * ‖l‖) < 1 → ‖g / 2‖ ^ 2 < ‖l‖ ^ 2 := fun g l hl h => by
    have hn := norm_pos_iff.2 hl
    have := (norm_half_sq_lt_iff zero_le_one (‖l‖ ^ 2) g).2 (by
      rw [one_mul, Real.sqrt_sq (norm_nonneg _)]; rwa [div_lt_one (by positivity)] at h)
    simpa using this
  exact p.orbit_gfl_chart_stable hsd hΩ hC hki hL hA hB h3 hq (Φ := id) contDiffAt_id rfl
    (by rw [fderiv_id]; funext k; simp [ForcedOrbit.linCV]) A0' hs (key _ _ hl1 hidx)

/-- p. 27 as a Floquet theorem, for the grid source `(v̂, θ̂)`: `ε𝒜_m = |g_m|/(2|λ₁|) > 1` gives
parametric instability of the forced orbit for all small `ε > 0`. -/
@[tmio M, powerlib_domain] theorem orbit_gfl_index_unstable
    (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0) {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0)
    (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0) (hA : p.da1 = p.da3 * Ω ^ 2)
    (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3) (hq : 0 < p.da2 - Ω ^ 2)
    (v θ : ℂ) (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hl1 : p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I)) ≠ 0)
    (hidx : 1 < ‖p.gleft (Ω * I) ⬝ᵥ ((p.gA1 (v • p.zv (((2 * Ω : ℝ) : ℂ) * I) +
        θ • p.zc (((2 * Ω : ℝ) : ℂ) * I)) + v • p.A0V.map (algebraMap ℝ ℂ)) *ᵥ
        star (p.gright (Ω * I)))‖ /
      (2 * ‖p.gleft (Ω * I) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ p.gright (Ω * I))‖)) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y (p.gfield ((p.xs, 0).1 + y t, (p.xs, 0).2 +
          ε • harm (gridSrc v θ) (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable
          (fun t => smJV p.gfield (p.xs, 0) (harm (gridSrc v θ) (2 * Ω)) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) := by
  have key : ∀ g l : ℂ, l ≠ 0 → 1 < ‖g‖ / (2 * ‖l‖) → ‖l‖ ^ 2 < ‖g / 2‖ ^ 2 := fun g l hl h => by
    have hn := norm_pos_iff.2 hl
    have := (lt_norm_half_sq_iff zero_le_one (sq_nonneg ‖l‖) g).2 (by
      rw [one_mul, Real.sqrt_sq (norm_nonneg _)]; rwa [one_lt_div (by positivity)] at h)
    simpa using this
  exact p.orbit_gfl_chart_unstable hsd hΩ hC hki hL hA hB h3 hq (Φ := id) contDiffAt_id rfl
    (by rw [fderiv_id]; funext k; simp [ForcedOrbit.linCV]) A0' (key _ _ hl1 hidx)

/-- Without the PLL–DVC coupling (`Γ = 0`) the first-order angle response is the transfer of the
frozen PLL block, `z₁⁽¹⁾ = −s²/L_PLL(s)` (`PLLBlock.transfer_pllBlock`): the relative-angle
response is the negative PLL sensitivity. -/
@[tmio M, powerlib_domain] theorem zc_decoupled (hG : p.Gam = 0) {s : ℂ} (hL : p.Ldc s ≠ 0)
    (hP : PLL.loopPoly p.vd0 p.kp p.ki s ≠ 0) :
    p.zc s 0 = Linear.transfer (PLLBlock.pllBlock p.vd0 p.kp p.ki) s 0 0 := by
  rw [PLLBlock.transfer_pllBlock _ _ _ hP]
  have hD : p.Dg s = (s ^ 2 + p.kp * p.vd0 * s + p.ki * p.vd0) * p.Ldc s := by simp [Dg, hG]
  simp only [zc, Matrix.cons_val_zero, hD]
  simp only [PLL.loopPoly] at hP ⊢
  field_simp

end Params
end powerlib.GFL.Parametric.AngleModulation
