import theorem.GridTiedConverter.GFM.VoltageModulationQV
import theorem.PDE.Partial
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Grid-voltage amplitude modulation of the VSG with a lossless link

The unified framework of the source takes the grid angle as the excitation; there the angle enters
the network additively, so `A₁` comes only from the modulation along the forced trajectory and the
pump is proportional to `tan δ₀`. Here the grid-voltage magnitude
`V(t) = V₀ + ε Re{V̂ e^{jω_p t}}` is the excitation as well. The synchronizing coefficient
`K = E V cos δ/X` is proportional to `V`, so `G = ∂A/∂V ≠ 0`: the modulation acts directly on the
stiffness (a Mathieu-type excitation), on top of the curvature along the forced angle. The model
is the instance `P(δ, V) = E V sin δ/X` of the synchronizing core with an arbitrary power map
(`VoltageModulationQV`); this file gives its closed forms and compares voltage with grid-angle
modulation of the same core.

Model boundary.
* VSG core `(δ, Δω, P_f)` with constant EMF `E` (no Q–V droop) behind a quasi-static lossless
  reactance `X`, power measured at the EMF: `δ̇ = ω₀ Δω − θ̇_g`, `2H Δω̇ = P* − P_f − D Δω`,
  `Ṗ_f = ω_c (P(δ, V) − P_f)`, `P = E V sin δ/X`, with the grid-voltage magnitude `V` and the grid
  angle `θ_g` as inputs. Its linearization at `(δ₀, V₀)` is the core `core` (`partials`); droop
  is the same cubic core (`DroopTwoFilter`).
* The nonlinear model with its forced orbit and Floquet multipliers is
  `VoltageModulation.Core.orbit_smooth_stable` / `orbit_smooth_unstable` (`VoltageModulationSmooth`)
  for `c = core δ₀ V₀` and the power map `P`: `contDiff_P` and `partials` discharge its hypotheses
  on `P`, and the pump `c.gV` is `ghat_voltage`'s; with the Hopf point in the model parameters,
  `Model.orbit_voltage_stable` / `orbit_voltage_unstable` (`VoltageModulationModelOrbit`).
* Network sidebands (the `μ_p` terms of a dynamic link) are not included.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2 (framework:
`A₁ = Σ (∂A/∂x_l) z_l + G û`, `g_m = l_mᴴ A₁ r_m*`, `ε_crit = 4(σ_m/Ω_m)/ĝ_m`, `ĝ = 2|g|/Ω`),
§3 (VSG core), §5.2 (2:1 kinematic factor); the extension to voltage-amplitude excitation is new.

Results.
* `P`, `contDiff_P`, `core`, `partials` — the power map and its linearization
  `P_δ = E V₀ cos δ₀/X`, `P_V = E sin δ₀/X`, `P_δδ = −E V₀ sin δ₀/X`, `P_δV = E cos δ₀/X`.
* `lossless_kappa` — `κ₁ = 1`, `κ₂ = −tan² δ₀`: voltage forcing gives
  `ρ_V = (V̂/V₀)(1 + T tan² δ₀)`, `T = d₀/D(s)`, and angle forcing `ρ_θ = tan δ₀ S θ̂`
  (`Core.forcedθδ_eq`, `S = 1 − T`).
* At the Hopf point (`aω_c = Ω²`, `d₀ = d₂Ω²`, `β = Ω/d₂`, `t = tan² δ₀`): `ghat_voltage`
  (`ĝ_V² = v̂²((3 − t)² + 36β²)/((9 + 36β²)(1 + β²))`, from `Core.ghat_voltage`) and
  `ghat_angle` (`ĝ_θ² = θ̂² t (16 + 36β²)/((9 + 36β²)(1 + β²))`, from `Core.pump_angle_hopf`,
  `g_θ = w tan δ₀ θ̂ S(2jΩ)`). Per unit modulation the voltage pump is the stronger one iff
  `(3 − t)² + 36β² > t(16 + 36β²)` (for `β → 0`: `δ₀ ≲ 33°`; `voltage_vs_angle` in
  `VoltageModulationLossless`, with the `tan δ₀` forms `forcedVδ_eq`, `rho_forced`,
  `pump_angle_hopf` and the element weight `Core.weight_eq`).
* `noload` — at `δ₀ = 0` the angle pump vanishes and `ĝ_V² = v̂²/(1 + β²)`;
  `voltage_factor_pos` — the voltage pump vanishes only for `β = 0`, `tan² δ₀ = 3`.

Corrections.
None: an extension. Voltage-amplitude modulation at `ω_p ≈ 2Ω_m` excites the synchronizing mode
parametrically with `ε_crit = 4(σ_m/Ω_m)/ĝ_V` in relative amplitude, also at no load, where
grid-angle modulation does not pump this core.

Family and connection conclusions.
None: static evidence on the VSG/droop core (linearization, forced response, pump coefficient).
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
open Complex Matrix
open powerlib.ParametricResonance

/-- Parameters of the VSG synchronizing core `(δ, Δω, P_f)` with a quasi-static lossless link:
`δ̇ = ω₀ Δω − θ̇_g`, `2H Δω̇ = P* − P_f − D Δω`, `Ṗ_f = ω_c (E V sin δ/X − P_f)`. -/
structure Model where
  ω0 : ℝ
  H : ℝ
  D : ℝ
  ωc : ℝ
  E : ℝ
  X : ℝ

namespace Model

variable (p : Model)

/-- The power `P(δ, V) = E V sin δ/X` of the lossless link. -/
def P (q : ℝ × ℝ) : ℝ := p.E * q.2 * Real.sin q.1 / p.X

@[tmio M, powerlib_domain] theorem contDiff_P {n : WithTop ℕ∞} : ContDiff ℝ n p.P := by
  unfold P; fun_prop

/-- The synchronizing core of the model at `(δ₀, V₀)`. -/
def core (δ0 V0 : ℝ) : Core :=
  ⟨p.ω0, p.H, p.D, p.ωc, p.E * V0 * Real.cos δ0 / p.X, p.E * Real.sin δ0 / p.X,
    -(p.E * V0 * Real.sin δ0 / p.X), p.E * Real.cos δ0 / p.X⟩

/-- `core` is the linearization of the model: its coefficients are the partial derivatives of
`P` at `(δ₀, V₀)`. -/
@[tmio M, powerlib_domain] theorem partials (δ0 V0 : ℝ) :
    PDE.dx p.P (δ0, V0) = (p.core δ0 V0).Pδ ∧ fderiv ℝ p.P (δ0, V0) (0, 1) = (p.core δ0 V0).PV ∧
      fderiv ℝ (PDE.dx p.P) (δ0, V0) (1, 0) = (p.core δ0 V0).Pδδ ∧
      fderiv ℝ (PDE.dx p.P) (δ0, V0) (0, 1) = (p.core δ0 V0).PδV := by
  have hl : ∀ {G : ℝ × ℝ → ℝ} {q e : ℝ × ℝ} {d : ℝ}, DifferentiableAt ℝ G q →
      HasDerivAt (fun s : ℝ => G (q + s • e)) d 0 → fderiv ℝ G q e = d :=
    fun hG h => hG.lineDeriv_eq_fderiv.symm.trans (HasLineDerivAt.lineDeriv h)
  have hs : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hx : PDE.dx p.P = fun q => p.E * q.2 * Real.cos q.1 / p.X := by
    funext q
    refine hl ((p.contDiff_P (n := 1)).differentiable one_ne_zero q) ?_
    convert (((hs q.1 1).sin).const_mul (p.E * q.2)).div_const p.X using 1
    · funext s; simp [P]
    · simp
  refine ⟨by rw [hx]; rfl, hl ((p.contDiff_P (n := 1)).differentiable one_ne_zero _) ?_, ?_, ?_⟩
  · convert ((((hs V0 1).const_mul p.E).mul_const (Real.sin δ0))).div_const p.X using 1
    · funext s; simp [P]
    · simp [core]
  · rw [hx]
    refine hl (by fun_prop) ?_
    convert (((hs δ0 1).cos).const_mul (p.E * V0)).div_const p.X using 1
    · funext s; simp
    · simp [core]; ring
  · rw [hx]
    refine hl (by fun_prop) ?_
    convert (((hs V0 1).const_mul p.E).mul_const (Real.cos δ0)).div_const p.X using 1
    · funext s; simp
    · simp [core]

/-- Constant EMF, lossless link: `κ₁ = 1`, `κ₂ = −tan² δ₀`. -/
@[tmio M, powerlib_domain] theorem lossless_kappa {δ0 V0 : ℝ} (hE : p.E ≠ 0) (hX : p.X ≠ 0)
    (hV0 : V0 ≠ 0) (hc : Real.cos δ0 ≠ 0) :
    (p.core δ0 V0).κ1 V0 = 1 ∧ (p.core δ0 V0).κ2 V0 = -Real.tan δ0 ^ 2 := by
  constructor
  · simp only [Core.κ1, core]; field_simp
  · simp only [Core.κ2, core, Real.tan_eq_sin_div_cos]; field_simp

/-! ### Normalized pump strengths `ĝ = 2|g|/Ω` at the Hopf point -/

/-- Normalized pump strength of voltage-amplitude modulation, `v̂ = V̂/V₀`, `t = tan² δ₀`:
`ĝ_V² = v̂² ((3 − t)² + 36β²)/((9 + 36β²)(1 + β²))`. -/
@[tmio M, powerlib_domain] theorem ghat_voltage (δ0 V0 Ω V : ℝ) (hE : p.E ≠ 0)
    (hc : Real.cos δ0 ≠ 0) (hV0 : V0 ≠ 0) (hX : p.X ≠ 0) (hH : p.H ≠ 0) (hΩ : Ω ≠ 0)
    (hd2 : (p.core δ0 V0).d2 ≠ 0) (hH1 : (p.core δ0 V0).a * p.ωc = (Ω : ℂ) ^ 2)
    (hH2 : (p.core δ0 V0).d0 = ((p.core δ0 V0).a + p.ωc) * (Ω : ℂ) ^ 2) :
    (2 * ‖Element.pump ((p.core δ0 V0).A1 ((p.core δ0 V0).forcedVδ (2 * Ω * I) V) V)
        ((p.core δ0 V0).left (Ω * I)) ((p.core δ0 V0).right (Ω * I))‖ / Ω) ^ 2 =
      (V / V0) ^ 2 * ((3 - Real.tan δ0 ^ 2) ^ 2 + 36 * (Ω / (p.core δ0 V0).d2) ^ 2) /
        ((9 + 36 * (Ω / (p.core δ0 V0).d2) ^ 2) * (1 + (Ω / (p.core δ0 V0).d2) ^ 2)) := by
  have hPδ : (p.core δ0 V0).Pδ ≠ 0 := by
    simp only [core]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hE hV0) hc) hX
  obtain ⟨h1, h2⟩ := p.lossless_kappa hE hX hV0 hc
  rw [(p.core δ0 V0).ghat_voltage V0 Ω V hPδ hV0 hH hΩ hd2 hH1 hH2, h1, h2]
  ring

/-- Normalized pump strength of grid-angle modulation in the same core:
`ĝ_θ² = θ̂² t (16 + 36β²)/((9 + 36β²)(1 + β²))` (`|S(2jΩ)|² = 1 + 7/(9 + 36β²)`,
`ThirdOrder.normSq_hopfFactor`). -/
@[tmio M, powerlib_domain] theorem ghat_angle (δ0 V0 Ω θ : ℝ) (hE : p.E ≠ 0)
    (hc : Real.cos δ0 ≠ 0) (hV0 : V0 ≠ 0) (hX : p.X ≠ 0) (hΩ : Ω ≠ 0)
    (hd2 : (p.core δ0 V0).d2 ≠ 0) (hH1 : (p.core δ0 V0).a * p.ωc = (Ω : ℂ) ^ 2)
    (hH2 : (p.core δ0 V0).d0 = ((p.core δ0 V0).a + p.ωc) * (Ω : ℂ) ^ 2) :
    (2 * ‖Element.pump ((p.core δ0 V0).A1 ((p.core δ0 V0).forcedθδ (2 * Ω * I) θ) 0)
        ((p.core δ0 V0).left (Ω * I)) ((p.core δ0 V0).right (Ω * I))‖ / Ω) ^ 2 =
      θ ^ 2 * Real.tan δ0 ^ 2 * (16 + 36 * (Ω / (p.core δ0 V0).d2) ^ 2) /
        ((9 + 36 * (Ω / (p.core δ0 V0).d2) ^ 2) * (1 + (Ω / (p.core δ0 V0).d2) ^ 2)) := by
  have hPδ : (p.core δ0 V0).Pδ ≠ 0 := by
    simp only [core]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hE hV0) hc) hX
  have ht : -(p.core δ0 V0).Pδδ / (p.core δ0 V0).Pδ = Real.tan δ0 := by
    simp only [core, Real.tan_eq_sin_div_cos]; field_simp
  rw [(p.core δ0 V0).pump_angle_hopf Ω θ hPδ hΩ hd2 hH1 hH2, ht, div_pow, mul_pow,
    Complex.sq_norm]
  generalize Ω / (p.core δ0 V0).d2 = β
  have hb : Complex.normSq ((β : ℂ) + I) = 1 + β ^ 2 := by simp [Complex.normSq_apply]; ring
  rw [show (1 : ℂ) + (β : ℂ) ^ 2 = ((1 + β ^ 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [map_mul, map_div₀, ThirdOrder.normSq_hopfFactor, Complex.normSq_ofReal, hb]
  have : (0 : ℝ) < 9 + 36 * β ^ 2 := by positivity
  have : (0 : ℝ) < 1 + β ^ 2 := by positivity
  field_simp
  ring

/-- No load (`δ₀ = 0`): the angle pump vanishes in this core, the voltage pump does not:
`ĝ_V² = v̂²/(1 + β²)`, i.e. `ε_crit = 4 (σ/Ω) √(1 + β²)` in relative voltage amplitude — the
damped Mathieu threshold of a stiffness `K ∝ V` modulated with depth `v̂`. -/
@[tmio M, powerlib_domain] theorem noload (V0 Ω V θ : ℝ) (hE : p.E ≠ 0) (hV0 : V0 ≠ 0)
    (hX : p.X ≠ 0) (hH : p.H ≠ 0) (hΩ : Ω ≠ 0) (hd2 : (p.core 0 V0).d2 ≠ 0)
    (hH1 : (p.core 0 V0).a * p.ωc = (Ω : ℂ) ^ 2)
    (hH2 : (p.core 0 V0).d0 = ((p.core 0 V0).a + p.ωc) * (Ω : ℂ) ^ 2) :
    (2 * ‖Element.pump ((p.core 0 V0).A1 ((p.core 0 V0).forcedVδ (2 * Ω * I) V) V)
        ((p.core 0 V0).left (Ω * I)) ((p.core 0 V0).right (Ω * I))‖ / Ω) ^ 2 =
        (V / V0) ^ 2 / (1 + (Ω / (p.core 0 V0).d2) ^ 2) ∧
      Element.pump ((p.core 0 V0).A1 ((p.core 0 V0).forcedθδ (2 * Ω * I) θ) 0)
        ((p.core 0 V0).left (Ω * I)) ((p.core 0 V0).right (Ω * I)) = 0 := by
  have hc : Real.cos 0 ≠ 0 := by simp
  constructor
  · rw [p.ghat_voltage 0 V0 Ω V hE hc hV0 hX hH hΩ hd2 hH1 hH2, Real.tan_zero]
    have : (0 : ℝ) < 9 + 36 * (Ω / (p.core 0 V0).d2) ^ 2 := by positivity
    have : (0 : ℝ) < 1 + (Ω / (p.core 0 V0).d2) ^ 2 := by positivity
    field_simp
    ring
  · simp [Element.pump, Core.A1, core, mulVec, dotProduct, Fin.sum_univ_three]

/-- The voltage pump vanishes only when `β = 0` and `tan² δ₀ = 3` (`δ₀ = 60°`, where the direct
stiffness modulation and the curvature along the forced angle cancel). -/
@[tmio T, powerlib_foundation] theorem voltage_factor_pos (t β : ℝ) :
    0 < (3 - t) ^ 2 + 36 * β ^ 2 ↔ ¬(β = 0 ∧ t = 3) := by
  constructor
  · rintro h ⟨hβ, ht⟩
    rw [hβ, ht] at h
    norm_num at h
  · intro h
    by_contra h'
    rw [not_lt] at h'
    have h1 : (3 - t) ^ 2 = 0 := by nlinarith [sq_nonneg (3 - t), sq_nonneg β]
    have h2 : β ^ 2 = 0 := by nlinarith [sq_nonneg (3 - t), sq_nonneg β]
    exact h ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2,
      by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1; linarith⟩

end Model
end VoltageModulation
end powerlib.GFM
