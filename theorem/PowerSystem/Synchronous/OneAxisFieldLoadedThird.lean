import theorem.PowerSystem.Synchronous.OneAxisFieldLoaded

/-! # The loaded one-axis machine: the third-order jets of its field at the operating point

`OneAxisFieldLoaded.Loaded.orbit_at_threshold_third` decides the pumped loaded one-axis machine on
its threshold with `Q = 0` by the sign of `Δ₃ = RemainderThird.physThird … (D_x y₃ + B₃)`, where the
third-order response `y₃` solves `ẏ₃ = ∂ₓF(q₀) y₃ + h₃` with the forcing
`h₃ = ForcedOrbitThird.smH3 = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, (y₂, 0)] + A₀' y₂`
(`k = (Re{z e^{2jνt}}, V̂ cos 2νt)`, `y₂ = Loaded.y2`). This file gives the third-order jets of the
field that enter `h₃` in closed form in the machine data:
* the third derivative of the field at the operating point (`fderiv3_point`): with `h = (h_x, h_w)`,
  `D³F(q₀)[h, h, h] = (0, −(K₁δδ h₀³ + 3K₁δE h₀²h₂)/(2H), −K₄δδ h₀³/T'_{d0})`; the curvatures
  `K₁δδ = ∂²K₁/∂δ²`, `K₁δE = ∂²K₁/∂δ∂E'_q`, `K₄δδ = ∂²K₄/∂δ²` of `OneAxisFieldLoaded` are the only
  third-order data (the field is affine in `E'_q` and in `w`, and `K₁` is affine in `E'_q`); it is
  the derivative along the line `q₀ + s h` of `D²F(q₀ + s h)[h, h] = D_x(∂ₓF)(q₀ + s h) h_x h_x`
  (`PolynomialField.fderiv_line`, `PolynomialField.fderiv2_of_input_const`, `Loaded.smDx_field`);
* the third-order forcing (`smH3_point`): for every first-order response `z`, every frequency `ω`
  and every second-order orbit `y₂`, with `k = Re{z e^{jωt}}` and `y = y₂(t)`,
  `h₃ = (0, −(K₁δδ k₀³ + 3K₁δE k₀²k₂)/(12H) − (K₁δ k₀y₀ + K₁E (k₀y₂ + k₂y₀))/(2H) − D̂ y₁/(2H),
  −K₄δδ k₀³/(6T'_{d0}) − K₄δ k₀y₀/T'_{d0})`.

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` (`X'_d + X_e ≠ 0`, `X_q + X_e ≠ 0`,
  `H ≠ 0`, `T'_{d0} ≠ 0`; the jets need no Hopf condition).
* Only the jets entering `h₃` are given. Not covered: the third-order part of the Jacobian
  `B₃ = ForcedOrbitThird.smB3` (`⅙ D³(∂ₓF)(q₀)[k, k, k] + D²(∂ₓF)(q₀)[k, (y₂, 0)]`), `y₃` by
  harmonic balance (harmonics `0`, `2ν`, `4ν`, `6ν`) and `Δ₃` in closed form.

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoaded.lean` (Model
boundary: "Not covered: `Δ₃` … in closed form"); `ForcedOrbitThird.smH3`,
`PolynomialField.fderiv_line`, `PolynomialField.fderiv2_of_input_const`, `Loaded.smDx_field`,
`Loaded.smM1_field`, `Loaded.fderivW_field`, `Loaded.fderiv2_point`; P. Kundur, *Power System
Stability and Control* (1994) §12.3.

Results.
* `Loaded.fderiv3_point` — the third derivative of the field at the operating point.
* `Loaded.smH3_point` — the third-order forcing in closed form.

Corrections.
None: an extension (the third-order data of `OneAxisFieldLoaded`).

Family and connection conclusions.
None: derivatives of the machine field; no family membership is stated.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smDx harm)

namespace Loaded

variable (m : Loaded)

/-- **The third derivative of the field at the loaded operating point**:
`D³F(q₀)[h, h, h] = (0, −(K₁δδ h₀³ + 3K₁δE h₀²h₂)/(2H), −K₄δδ h₀³/T'_{d0})`, the derivative along
`q₀ + s h` of `D²F(q₀ + s h)[h, h] = D_x(∂ₓF)(q₀ + s h) h_x h_x`. -/
@[tmio M, powerlib_domain] theorem fderiv3_point (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (h : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ m.field)) m.point h h h =
      ![0, -((m.K1δδ * h.1 0 ^ 3 + 3 * m.K1δE * h.1 0 ^ 2 * h.1 2) / (2 * m.H)),
        -(m.K4δδ * h.1 0 ^ 3 / m.Td0)] := by
  have hF := m.contDiff_field ha hq (n := 3)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ m.field)) :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  set a := m.Xd' + m.Xe with ha'
  set g : ℝ → Fin 3 → ℝ := fun s => ![0,
      -((-((m.E0 + s * h.1 2) * m.V * Real.sin (m.δ0 + s * h.1 0) / a) +
          2 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * (m.δ0 + s * h.1 0)) /
            ((m.Xq + m.Xe) * a))) * h.1 0 ^ 2 +
        2 * (m.V * Real.cos (m.δ0 + s * h.1 0) / a) * h.1 0 * h.1 2) / (2 * m.H),
      -((m.Xd - m.Xd') * m.V * Real.cos (m.δ0 + s * h.1 0) / a * h.1 0 ^ 2 / m.Td0)] with hg
  -- the second derivative along the line
  have hline : ∀ s : ℝ, fderiv ℝ (fderiv ℝ m.field) (m.point + s • h) h h = g s := fun s => by
    rw [PolynomialField.fderiv2_of_input_const (hF.of_le (by norm_num)).contDiffAt
      (m.fderivW_field ha hq) h h, m.smM1_field ha hq hH hT, smul_zero, add_zero,
      m.smDx_field ha hq hH hT]
    funext i
    fin_cases i <;>
      simp [dxMat, hg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, point, ← ha']
    · field_simp; ring
    · field_simp
  have hδ : HasDerivAt (fun s : ℝ => m.δ0 + s * h.1 0) (h.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h.1 0)).const_add m.δ0
  have hE : HasDerivAt (fun s : ℝ => m.E0 + s * h.1 2) (h.1 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h.1 2)).const_add m.E0
  have hgd : HasDerivAt g (![0, -((m.K1δδ * h.1 0 ^ 3 + 3 * m.K1δE * h.1 0 ^ 2 * h.1 2) /
      (2 * m.H)), -(m.K4δδ * h.1 0 ^ 3 / m.Td0)]) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [hg] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have h1 := ((((hE.mul_const m.V).mul hδ.sin).div_const a).neg.add
        (((((hδ.const_mul 2).sin.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
          ((m.Xq + m.Xe) * a)).const_mul 2))).mul_const (h.1 0 ^ 2)
      have h2 := ((((hδ.cos.const_mul m.V).div_const a).const_mul 2).mul_const (h.1 0)).mul_const
        (h.1 2)
      convert ((h1.add h2).div_const (2 * m.H)).neg using 1
      · funext s; simp [hg]; ring
      · simp [K1δδ, K1δE, ← ha']
        field_simp
        ring
    · have h3 := ((((hδ.cos.const_mul ((m.Xd - m.Xd') * m.V)).div_const a).mul_const
        (h.1 0 ^ 2)).div_const m.Td0).neg
      convert h3 using 1
      · funext s; simp [hg]
      · simp [K4δδ, ← ha']
        field_simp
  refine PolynomialField.fderiv_line (hd2.differentiable one_ne_zero m.point)
    ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) h).comp
      (ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ)) h)) h ?_
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, hline] using hgd

/-- **The third-order forcing at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}` and `y = y₂(t)`, `h₃ = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, (y, 0)] + A₀' y =
(0, −(K₁δδ k₀³ + 3K₁δE k₀²k₂)/(12H) − (K₁δ k₀y₀ + K₁E (k₀y₂ + k₂y₀))/(2H) − D̂ y₁/(2H),
−K₄δδ k₀³/(6T'_{d0}) − K₄δ k₀y₀/T'_{d0})` (`fderiv3_point`, `Loaded.fderiv2_point`). -/
@[tmio M, powerlib_domain] theorem smH3_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (y₂ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ForcedOrbitThird.smH3 m.field m.point m.Vh ω m.shiftMatrix z y₂ t =
      ![0, -((m.K1δδ * harm z ω t 0 ^ 3 + 3 * m.K1δE * harm z ω t 0 ^ 2 * harm z ω t 2) /
          (12 * m.H)) -
          (m.K1δ * harm z ω t 0 * y₂ t 0 + m.K1E * (harm z ω t 0 * y₂ t 2 +
            harm z ω t 2 * y₂ t 0)) / (2 * m.H) - m.Dh * y₂ t 1 / (2 * m.H),
        -(m.K4δδ * harm z ω t 0 ^ 3 / (6 * m.Td0)) - m.K4δ * harm z ω t 0 * y₂ t 0 / m.Td0] := by
  rw [ForcedOrbitThird.smH3, m.fderiv3_point ha hq hH hT, m.fderiv2_point ha hq hH hT,
    m.smDx_point ha hq hH hT]
  funext i
  fin_cases i <;>
    simp [ForcedOrbitSecond.smK, shiftMatrix, dotProduct, Fin.sum_univ_three]
  · field_simp; ring
  · field_simp; ring

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
