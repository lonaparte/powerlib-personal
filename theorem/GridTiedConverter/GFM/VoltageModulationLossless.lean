import theorem.GridTiedConverter.GFM.VoltageModulation

/-! # Voltage and grid-angle modulation of the lossless-link VSG core in `tan δ₀` form

The constant-EMF VSG core behind a lossless reactance (`VoltageModulation.Model`) is the instance
`P(δ, V) = E V sin δ/X` of the synchronizing core `VoltageModulation.Core`. The core states its
forced responses, relative modulations and pumps in the partial derivatives of `P`; this file
evaluates them at the lossless map, where every ratio of partial derivatives is a power of
`tan δ₀`, and compares voltage with grid-angle modulation of the same model. It also identifies
the factor `−d₀/D'(λ)` of `Core.pump_eq` as the element weight of the modulable element.

Model boundary.
* `VoltageModulation.Model` at the operating point `(δ₀, V₀)` through its linearization
  `Model.core δ₀ V₀` (`Model.partials`): VSG core `(δ, Δω, P_f)` with constant EMF `E` behind a
  quasi-static lossless reactance `X`, grid-voltage magnitude `V` and grid angle `θ_g` as inputs.
* `Core.weight_eq` holds for every synchronizing core (arbitrary partial derivatives).

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2 (framework: `g_m = l_mᴴ A₁ r_m*`, `ĝ = 2|g|/Ω`), §3 (VSG core),
Table 4 (`w = −d₀/D'(λ)`), §5.2 (2:1 kinematic factor); the voltage excitation is new.

Results.
* `Core.weight_eq` — the element weight of `(P_f, δ)` is `w = u_{P_f} ω_c P_δ r_δ = −d₀/D'(λ)`
  (Table 4), the factor of `Core.pump_eq` (`g = w ρ`).
* `Model.forcedVδ_eq` — voltage forcing `z_δ = −T(s) tan δ₀ V̂/V₀`, `T = d₀/D(s)`.
* `Model.rho_forced` — `ρ_V = (V̂/V₀)(1 + T tan² δ₀)` (from `Core.rho_voltage` and
  `Model.lossless_kappa`) and `ρ_θ = tan δ₀ S θ̂`, `S = 1 − T`.
* `Model.pump_angle_hopf` — at the Hopf point (`a ω_c = Ω²`, `d₀ = d₂Ω²`, `β = Ω/d₂`)
  `g_θ = (jΩ/2) θ̂ tan δ₀ (4 + 6jβ)/((3 + 6jβ)(1 + jβ))` (from `Core.pump_angle_hopf`); the
  voltage pump in the same form is `Core.pump_voltage_hopf` with `Model.lossless_kappa`.
* `Model.voltage_vs_angle` — per unit modulation (`θ̂ = V̂/V₀ = x ≠ 0`) the voltage pump is the
  stronger one, `ĝ_θ < ĝ_V`, iff `t(16 + 36β²) < (3 − t)² + 36β²`, `t = tan² δ₀`
  (`Model.ghat_angle`, `Model.ghat_voltage`; for `β → 0`: `δ₀ ≲ 33°`).

Corrections.
None: the `tan δ₀` forms of the source's VSG core.

Family and connection conclusions.
None: static evidence on the VSG core (forced response, element weight, pump coefficient).
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
open Complex Matrix
open powerlib.ParametricResonance

namespace Core

variable (c : Core)

/-- Table 4: the element weight of the modulable element `(P_f, δ)` is
`w = u_{P_f} (ω_c P_δ) r_δ = −d₀/D'(λ)`, the factor of `pump_eq`. -/
@[tmio M, powerlib_domain] theorem weight_eq (s : ℂ) :
    Element.weight c.A0 (c.left s) (c.right s) 2 0 = -(c.d0 / c.charD s) := by
  simp [Element.weight, A0, A0r, left, right, d0]
  ring

end Core

namespace Model

variable (p : Model)

/-- `P_δ ≠ 0` at a Hopf point of the core: `d₀ = d₂Ω²` with `d₂ ≠ 0`, `Ω ≠ 0`. -/
@[tmio M, powerlib_domain] private theorem Pδ_ne_of_hopf {δ0 V0 Ω : ℝ} (hΩ : Ω ≠ 0)
    (hd2 : (p.core δ0 V0).d2 ≠ 0)
    (hH2 : (p.core δ0 V0).d0 = ((p.core δ0 V0).a + p.ωc) * (Ω : ℂ) ^ 2) :
    (p.core δ0 V0).Pδ ≠ 0 := by
  intro h
  have h0 : (p.core δ0 V0).d0 = 0 := by simp [Core.d0, h]
  rw [h0, show p.ωc = (p.core δ0 V0).ωc from rfl, Core.a_add_ωc] at hH2
  have hd : ((p.core δ0 V0).d2 : ℂ) ≠ 0 := by exact_mod_cast hd2
  have hΩc : (Ω : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hΩ)
  exact mul_ne_zero hd hΩc hH2.symm

/-- Voltage forcing of the lossless-link core: `z_δ = −T(s) tan δ₀ V̂/V₀`, `T = d₀/D(s)`. -/
@[tmio M, powerlib_domain] theorem forcedVδ_eq (δ0 V0 : ℝ) (s V : ℂ) (hc : Real.cos δ0 ≠ 0)
    (hV0 : V0 ≠ 0) :
    (p.core δ0 V0).forcedVδ s V =
      -((p.core δ0 V0).d0 / (p.core δ0 V0).charP s) * (Real.tan δ0 : ℂ) * (V / V0) := by
  have hcc : (Real.cos δ0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hVc : (V0 : ℂ) ≠ 0 := by exact_mod_cast hV0
  have hcc' : Complex.cos δ0 ≠ 0 := by rw [← ofReal_cos]; exact hcc
  simp only [Core.forcedVδ, Core.d0]
  generalize (p.core δ0 V0).charP s = P
  simp only [core, Real.tan_eq_sin_div_cos]
  push_cast
  field_simp

/-- The relative modulations of the synchronizing element of the lossless-link core:
`ρ_V = (P_δδ z_δ + P_δV V̂)/P_δ = (V̂/V₀)(1 + T tan² δ₀)` for voltage forcing (`Core.rho_voltage`
with `κ₁ = 1`, `κ₂ = −tan² δ₀`) and `ρ_θ = P_δδ z_δ/P_δ = tan δ₀ S θ̂` for grid-angle forcing,
`T = d₀/D(s)`, `S = 1 − T`. -/
@[tmio M, powerlib_domain] theorem rho_forced (δ0 V0 : ℝ) (s V θ : ℂ) (hE : p.E ≠ 0)
    (hX : p.X ≠ 0) (hV0 : V0 ≠ 0) (hc : Real.cos δ0 ≠ 0) (hH : p.H ≠ 0)
    (hs : (p.core δ0 V0).charP s ≠ 0) :
    ((p.core δ0 V0).Pδδ * (p.core δ0 V0).forcedVδ s V + (p.core δ0 V0).PδV * V) /
        (p.core δ0 V0).Pδ =
        V / V0 * (1 + (p.core δ0 V0).d0 / (p.core δ0 V0).charP s * (Real.tan δ0 : ℂ) ^ 2) ∧
      (p.core δ0 V0).Pδδ * (p.core δ0 V0).forcedθδ s θ / (p.core δ0 V0).Pδ =
        (Real.tan δ0 : ℂ) * (1 - (p.core δ0 V0).d0 / (p.core δ0 V0).charP s) * θ := by
  have hPδ : (p.core δ0 V0).Pδ ≠ 0 := by
    simp only [core]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hE hV0) hc) hX
  obtain ⟨h1, h2⟩ := p.lossless_kappa hE hX hV0 hc
  refine ⟨?_, ?_⟩
  · rw [(p.core δ0 V0).rho_voltage s V V0 hPδ hV0 hH, h1, h2]
    push_cast
    ring
  · have hEc : (p.E : ℂ) ≠ 0 := by exact_mod_cast hE
    have hXc : (p.X : ℂ) ≠ 0 := by exact_mod_cast hX
    have hVc : (V0 : ℂ) ≠ 0 := by exact_mod_cast hV0
    have hcc : (Real.cos δ0 : ℂ) ≠ 0 := by exact_mod_cast hc
    have hP : s * (s + (p.core δ0 V0).a) * (s + (p.core δ0 V0).ωc) =
        (p.core δ0 V0).charP s - (p.core δ0 V0).d0 := by simp [Core.charP]
    rw [Core.forcedθδ, hP]
    generalize (p.core δ0 V0).charP s = P at hs ⊢
    simp only [core, Real.tan_eq_sin_div_cos]
    push_cast
    field_simp

/-- Grid-angle modulation of the lossless-link core at the Hopf point (`a ω_c = Ω²`,
`d₀ = d₂Ω²`, `β = Ω/d₂`): `g_θ = (jΩ/2) θ̂ tan δ₀ (4 + 6jβ)/((3 + 6jβ)(1 + jβ))`
(`Core.pump_angle_hopf` with `−P_δδ/P_δ = tan δ₀`). -/
@[tmio M, powerlib_domain] theorem pump_angle_hopf (δ0 V0 Ω : ℝ) (θ : ℂ) (hΩ : Ω ≠ 0)
    (hd2 : (p.core δ0 V0).d2 ≠ 0) (hH1 : (p.core δ0 V0).a * p.ωc = (Ω : ℂ) ^ 2)
    (hH2 : (p.core δ0 V0).d0 = ((p.core δ0 V0).a + p.ωc) * (Ω : ℂ) ^ 2) :
    Element.pump ((p.core δ0 V0).A1 ((p.core δ0 V0).forcedθδ (2 * Ω * I) θ) 0)
        ((p.core δ0 V0).left (Ω * I)) ((p.core δ0 V0).right (Ω * I)) =
      Ω * I / 2 * θ * (Real.tan δ0 : ℂ) * (4 + 6 * ((Ω / (p.core δ0 V0).d2 : ℝ) : ℂ) * I) /
        ((3 + 6 * ((Ω / (p.core δ0 V0).d2 : ℝ) : ℂ) * I) *
          (1 + ((Ω / (p.core δ0 V0).d2 : ℝ) : ℂ) * I)) := by
  have hPδ := p.Pδ_ne_of_hopf hΩ hd2 hH2
  have ht : -(p.core δ0 V0).Pδδ / (p.core δ0 V0).Pδ = Real.tan δ0 := by
    have h := hPδ
    simp only [core] at h ⊢
    have hE : p.E ≠ 0 := fun h0 => h (by simp [h0])
    have hV : V0 ≠ 0 := fun h0 => h (by simp [h0])
    have hc : Real.cos δ0 ≠ 0 := fun h0 => h (by simp [h0])
    have hX : p.X ≠ 0 := fun h0 => h (by simp [h0])
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [(p.core δ0 V0).pump_angle_hopf Ω θ hPδ hΩ hd2 hH1 hH2, ht, ThirdOrder.hopfFactor]
  generalize Ω / (p.core δ0 V0).d2 = β
  have h1 : (1 : ℂ) + (β : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 : ℂ) + (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + β ^ 2 ≠ 0)
  have h3 : (3 : ℂ) + 6 * (β : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have key : ((β : ℂ) + I) / (1 + (β : ℂ) ^ 2) = I / (1 + β * I) := by
    rw [div_eq_div_iff h2 h1]
    linear_combination (β : ℂ) * I_sq
  calc _ = ((Ω / 2 : ℝ) : ℂ) * (Real.tan δ0 : ℂ) * θ * ((4 + 6 * (β : ℂ) * I) /
        (3 + 6 * (β : ℂ) * I)) * (((β : ℂ) + I) / (1 + (β : ℂ) ^ 2)) := by ring
    _ = _ := by
      rw [key]
      push_cast
      field_simp

/-- Per unit modulation (`θ̂ = V̂/V₀ = x ≠ 0`) the voltage pump of the lossless-link core is the
stronger one iff `t(16 + 36β²) < (3 − t)² + 36β²`, `t = tan² δ₀`, `β = Ω/d₂`
(`ghat_angle`, `ghat_voltage`). -/
@[tmio M, powerlib_domain] theorem voltage_vs_angle (δ0 V0 Ω x : ℝ) (hx : x ≠ 0) (hE : p.E ≠ 0)
    (hc : Real.cos δ0 ≠ 0) (hV0 : V0 ≠ 0) (hX : p.X ≠ 0) (hH : p.H ≠ 0) (hΩ : Ω ≠ 0)
    (hd2 : (p.core δ0 V0).d2 ≠ 0) (hH1 : (p.core δ0 V0).a * p.ωc = (Ω : ℂ) ^ 2)
    (hH2 : (p.core δ0 V0).d0 = ((p.core δ0 V0).a + p.ωc) * (Ω : ℂ) ^ 2) :
    (2 * ‖Element.pump ((p.core δ0 V0).A1 ((p.core δ0 V0).forcedθδ (2 * Ω * I) x) 0)
        ((p.core δ0 V0).left (Ω * I)) ((p.core δ0 V0).right (Ω * I))‖ / Ω) ^ 2 <
      (2 * ‖Element.pump ((p.core δ0 V0).A1 ((p.core δ0 V0).forcedVδ (2 * Ω * I) (x * V0))
        (x * V0)) ((p.core δ0 V0).left (Ω * I)) ((p.core δ0 V0).right (Ω * I))‖ / Ω) ^ 2 ↔
      Real.tan δ0 ^ 2 * (16 + 36 * (Ω / (p.core δ0 V0).d2) ^ 2) <
        (3 - Real.tan δ0 ^ 2) ^ 2 + 36 * (Ω / (p.core δ0 V0).d2) ^ 2 := by
  have hV := p.ghat_voltage δ0 V0 Ω (x * V0) hE hc hV0 hX hH hΩ hd2 hH1 hH2
  have hA := p.ghat_angle δ0 V0 Ω x hE hc hV0 hX hΩ hd2 hH1 hH2
  push_cast at hV
  rw [hV, hA, mul_div_cancel_right₀ x hV0]
  generalize Ω / (p.core δ0 V0).d2 = β
  have hd : (0 : ℝ) < (9 + 36 * β ^ 2) * (1 + β ^ 2) := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_right hd, mul_assoc, mul_lt_mul_iff_right₀ hx2]

end Model
end VoltageModulation
end powerlib.GFM
