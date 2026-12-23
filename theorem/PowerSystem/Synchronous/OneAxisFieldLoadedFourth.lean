import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedThird
import theorem.ParametricResonance.SmoothForcedOrbitFourth

/-! # The loaded one-axis machine: fourth-order jets, `h₄` and `B₄` in closed form

`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean` gives the third-order data of the
pumped loaded one-axis machine (`Loaded.fderiv3_point`, `Loaded.smH3_point`, `Loaded.smB3_point`)
and, through them, `κ₂` of its critical exponent. The coefficient `κ₃` needs the fourth-order data
`ForcedOrbitFourth.smH4` and `ForcedOrbitFourth.smB4`. This file gives them in closed form in the
machine data:
* the third derivative of the Jacobian at every point (`d3_mixed`):
  `D³(∂ₓF)(q)[g, h, c] = curv3Mat (q₀) (q₂) g_x h_x c_x`, the derivative along `g` of
  `D²(∂ₓF)(q)[h, c] = curvMat (q₀) (q₂) h_x c_x`
  (`OneAxis.Machine.toMatrix_fderiv2_jacX_inputField`);
* its fourth derivative at the operating point (`d4_point`): with
  `K₁δδδδ = ∂⁴K₁/∂δ⁴` (`K1δδδδ`), the only nonzero entries of `D⁴(∂ₓF)(q₀)[h, h, h, h]` are
  `(1,0) = −(K₁δδδδ h₀⁴ − 4K₁δE h₀³h₂)/(2H)`, `(1,2) = K₁δE h₀⁴/(2H)` and
  `(2,0) = K₄δδ h₀⁴/T'_{d0}`;
* the fourth derivative of the field at the operating point (`fderiv4_point`):
  `D⁴F(q₀)[h, h, h, h] = (0, −(K₁δδδ h₀⁴ − 4K₁E h₀³h₂)/(2H), K₄δ h₀⁴/T'_{d0})`; the field has a
  constant input direction, so its derivatives are those of `∂ₓF`
  (`ForcedOrbitFourth.fderiv4_of_input_const`);
* the fourth-order forcing (`smH4_point`): with `k = Re{z e^{jωt}}`, `y = y₂(t)`, `u = y₃(t)`,
  `h₄ = (0, −(K₁δδδ k₀⁴ − 4K₁E k₀³k₂)/(48H) − ((K₁δδ k₀² + 2K₁δE k₀k₂) y₀ + K₁δE k₀² y₂)/(4H)
  − ((K₁δ k₀ + K₁E k₂) u₀ + K₁E k₀ u₂)/(2H) − (K₁δ y₀² + 2K₁E y₀y₂)/(4H) − D̂ u₁/(2H),
  K₄δ k₀⁴/(24T'_{d0}) − K₄δδ k₀² y₀/(2T'_{d0}) − K₄δ k₀ u₀/T'_{d0} − K₄δ y₀²/(2T'_{d0}))`;
* the fourth-order part of the Jacobian (`smB4_point`): the only nonzero entries of `B₄` are
  `(1,0) = −(K₁δδδδ k₀⁴ − 4K₁δE k₀³k₂)/(48H) − ((K₁δδδ k₀² − 2K₁E k₀k₂) y₀ − K₁E k₀² y₂)/(4H)
  − ((K₁δδ k₀ + K₁δE k₂) u₀ + K₁δE k₀ u₂)/(2H) − (K₁δδ y₀² + 2K₁δE y₀y₂)/(4H)`,
  `(1,2) = K₁δE k₀⁴/(48H) + K₁E k₀² y₀/(4H) − K₁δE k₀ u₀/(2H) − K₁δE y₀²/(4H)` and
  `(2,0) = K₄δδ k₀⁴/(24T'_{d0}) + K₄δ k₀² y₀/(2T'_{d0}) − K₄δδ k₀ u₀/T'_{d0} −
  K₄δδ y₀²/(2T'_{d0})`.

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` (`X'_d + X_e ≠ 0`, `X_q + X_e ≠ 0`,
  `H ≠ 0`, `T'_{d0} ≠ 0`); every first-order response `z`, frequency `ω` and responses `y₂`,
  `y₃`.
* The harmonics of `h₄`, the fourth-order response `y₄` and the harmonics of `A₄` are in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedFourthResponse.lean`; `κ₃` in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThree.lean`.

Source: the open item "Item 3 (κ₃, κ₄)" of the closed forms of
`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean` (`κₖ` for `k ≥ 3` not in closed
form); `ForcedOrbitFourth.smH4`, `ForcedOrbitFourth.smB4`,
`ForcedOrbitFourth.fderiv3_of_input_const`, `ForcedOrbitFourth.fderiv4_of_input_const`,
`PolynomialField.fderiv_line`, `OneAxis.Machine.curvMat`,
`OneAxis.Machine.toMatrix_fderiv2_jacX_inputField`, `Loaded.fderiv2_point`, `Loaded.smDx_point`;
P. Kundur, *Power System Stability and Control* (1994) §12.3.

Results.
* `Loaded.K1δδδδ`, `Loaded.curv3Mat` — the fourth curvature of `K₁` and the third derivative of
  the Jacobian.
* `Loaded.d3_mixed` — `D³(∂ₓF)` at every point.
* `Loaded.d4_point` — `D⁴(∂ₓF)(q₀)[h, h, h, h]`.
* `Loaded.fderiv4_point` — the fourth derivative of the field at the operating point.
* `Loaded.smH4_point` — the fourth-order forcing in closed form.
* `Loaded.smB4_point` — the fourth-order part of the Jacobian in closed form.

Corrections.
None: an extension (the fourth-order data of `OneAxisFieldLoaded`).

Family and connection conclusions.
None: derivatives of the machine field; no family membership is stated.
-/

noncomputable section

set_option maxSynthPendingDepth 3
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smDx harm jacX matX)

namespace Loaded

variable (m : Loaded)

/-- `∂⁴K₁/∂δ⁴ = E₀V cos δ₀/(X'_d + X_e) − 16(X_q − X'_d)V² cos 2δ₀/((X_q + X_e)(X'_d + X_e))`. -/
def K1δδδδ : ℝ :=
  m.E0 * m.V * Real.cos m.δ0 / (m.Xd' + m.Xe) -
    16 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.cos (2 * m.δ0) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))

/-- `D³(∂ₓF)(q)[g, h, (y, ·)]` at a state with angle `δ` and EMF `E`: the derivative along `g` of
`curvMat δ E h y`. -/
def curv3Mat (δ E : ℝ) (g h y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -((((E * m.V * Real.sin δ / (m.Xd' + m.Xe) * g 0 - m.V * Real.cos δ / (m.Xd' + m.Xe) * g 2 -
        8 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * δ) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
          g 0) * h 0 - m.V * Real.cos δ / (m.Xd' + m.Xe) * g 0 * h 2) * y 0 -
        m.V * Real.cos δ / (m.Xd' + m.Xe) * g 0 * h 0 * y 2) / (2 * m.H)), 0,
      m.V * Real.cos δ / (m.Xd' + m.Xe) * g 0 * h 0 * y 0 / (2 * m.H);
    (m.Xd - m.Xd') * m.V * Real.cos δ / (m.Xd' + m.Xe) * g 0 * h 0 * y 0 / m.Td0, 0, 0]

/-- **The third derivative of the Jacobian at every point**:
`D³(∂ₓF)(q)[g, h, c] = curv3Mat (q₀) (q₂) g_x h_x c_x` (`PolynomialField.fderiv_line` along
`q + s g` of `OneAxis.Machine.toMatrix_fderiv2_jacX_inputField`). -/
@[tmio M, powerlib_domain] theorem d3_mixed (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (q g h c : (Fin 3 → ℝ) × ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))) q g h c :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      m.curv3Mat (q.1 0) (q.1 2) g.1 h.1 c.1 := by
  set y := c.1 with hy
  have hJ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (jacX m.field))) :=
    (((((m.machine 0).contDiff_inputField ha hq (n := 4)).fderiv_right (m := 3)
      (by norm_num)).clm_comp contDiff_const).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (by norm_num)
  have hδ : HasDerivAt (fun s : ℝ => q.1 0 + s * g.1 0) (g.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g.1 0)).const_add (q.1 0)
  have hE : HasDerivAt (fun s : ℝ => q.1 2 + s * g.1 2) (g.1 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g.1 2)).const_add (q.1 2)
  ext i j
  set Λ : ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
      ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single j 1)).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        c).comp (ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) × ℝ →L[ℝ]
          ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h))) with hΛ
  have e : ∀ s : ℝ, Λ (fderiv ℝ (fderiv ℝ (jacX m.field)) (q + s • g)) =
      (m.machine 0).curvMat (q.1 0 + s * g.1 0) (q.1 2 + s * g.1 2) h.1 y i j := fun s => by
    have := congrFun (congrFun ((m.machine 0).toMatrix_fderiv2_jacX_inputField ha hq hH hT
      (q + s • g) h c) i) j
    rw [LinearMap.toMatrix'_apply] at this
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  have hM : HasDerivAt
      (fun s => (m.machine 0).curvMat (q.1 0 + s * g.1 0) (q.1 2 + s * g.1 2) h.1 y i j)
      (m.curv3Mat (q.1 0) (q.1 2) g.1 h.1 y i j) 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, OneAxis.Machine.curvMat, machine, curv3Mat]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have hA := ((hE.mul_const m.V).mul hδ.cos).div_const (m.Xd' + m.Xe)
      have hB := (((hδ.const_mul 2).cos.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
        ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 4
      have hC := (hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)
      convert ((((((hA.neg.add hB).mul_const (h.1 0)).sub (hC.mul_const (h.1 2))).mul_const
        (y 0)).sub ((hC.mul_const (h.1 0)).mul_const (y 2))).div_const (2 * m.H)).neg using 1
      simp only [zero_mul, add_zero]; field_simp; ring
    · exact hasDerivAt_const _ _
    · have hC := (hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)
      convert ((hC.mul_const (h.1 0)).mul_const (y 0)).div_const (2 * m.H) using 1
      simp only [zero_mul, add_zero]; field_simp
    · have hC := (hδ.sin.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)
      convert ((hC.mul_const (h.1 0)).mul_const (y 0)).div_const m.Td0 using 1
      simp only [zero_mul, add_zero]; field_simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have h1 := PolynomialField.fderiv_line (hJ.differentiable one_ne_zero q) Λ g
    (w := m.curv3Mat (q.1 0) (q.1 2) g.1 h.1 y i j) (by simpa only [e] using hM)
  rw [LinearMap.toMatrix'_apply, ← h1]
  rfl

/-- **The fourth derivative of the Jacobian at the loaded operating point**: the only nonzero
entries of `D⁴(∂ₓF)(q₀)[h, h, h, h]` are `(1,0) = −(K₁δδδδ h₀⁴ − 4K₁δE h₀³h₂)/(2H)`,
`(1,2) = K₁δE h₀⁴/(2H)` and `(2,0) = K₄δδ h₀⁴/T'_{d0}` (`PolynomialField.fderiv_line` along
`q₀ + s h` of `d3_mixed`). -/
@[tmio M, powerlib_domain] theorem d4_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (h : (Fin 3 → ℝ) × ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))))
      m.point h h h h : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      !![0, 0, 0;
        -((m.K1δδδδ * h.1 0 ^ 4 - 4 * m.K1δE * h.1 0 ^ 3 * h.1 2) / (2 * m.H)), 0,
          m.K1δE * h.1 0 ^ 4 / (2 * m.H);
        m.K4δδ * h.1 0 ^ 4 / m.Td0, 0, 0] := by
  set k := h.1 with hk
  have hJ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field)))) :=
    ((((((m.machine 0).contDiff_inputField ha hq (n := 5)).fderiv_right (m := 4)
      (by norm_num)).clm_comp contDiff_const).fderiv_right (m := 3) (by norm_num)).fderiv_right
        (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hδ : HasDerivAt (fun s : ℝ => m.δ0 + s * k 0) (k 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 0)).const_add m.δ0
  have hE : HasDerivAt (fun s : ℝ => m.E0 + s * k 2) (k 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 2)).const_add m.E0
  ext i j
  set Λ : ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
      ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single j 1)).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        h).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) × ℝ →L[ℝ]
          ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h).comp (ContinuousLinearMap.apply ℝ
            ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
              ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h)))) with hΛ
  have e : ∀ s : ℝ, Λ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))) (m.point + s • h)) =
      m.curv3Mat (m.δ0 + s * k 0) (m.E0 + s * k 2) k k k i j := fun s => by
    have := congrFun (congrFun (m.d3_mixed ha hq hH hT (m.point + s • h) h h h) i) j
    rw [LinearMap.toMatrix'_apply] at this
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point,
      ← hk] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    rw [← this]
    rfl
  have hM : HasDerivAt (fun s => m.curv3Mat (m.δ0 + s * k 0) (m.E0 + s * k 2) k k k i j)
      ((!![0, 0, 0;
        -((m.K1δδδδ * k 0 ^ 4 - 4 * m.K1δE * k 0 ^ 3 * k 2) / (2 * m.H)), 0,
          m.K1δE * k 0 ^ 4 / (2 * m.H);
        m.K4δδ * k 0 ^ 4 / m.Td0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, curv3Mat]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have hA := ((hE.mul_const m.V).mul hδ.sin).div_const (m.Xd' + m.Xe)
      have hB := (hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)
      have hS := (((hδ.const_mul 2).sin.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
        ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 8
      convert ((((((((hA.mul_const (k 0)).sub (hB.mul_const (k 2))).sub
        (hS.mul_const (k 0))).mul_const (k 0)).sub ((hB.mul_const (k 0)).mul_const
          (k 2))).mul_const (k 0)).sub (((hB.mul_const (k 0)).mul_const (k 0)).mul_const
            (k 2))).div_const (2 * m.H)).neg using 1
      simp only [K1δδδδ, K1δE, zero_mul, add_zero]; field_simp; ring
    · exact hasDerivAt_const _ _
    · have hB := (hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)
      convert (((hB.mul_const (k 0)).mul_const (k 0)).mul_const (k 0)).div_const
        (2 * m.H) using 1
      simp only [K1δE, zero_mul, add_zero]; field_simp
    · have hB := (hδ.cos.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)
      convert (((hB.mul_const (k 0)).mul_const (k 0)).mul_const (k 0)).div_const
        m.Td0 using 1
      simp only [K4δδ, zero_mul, add_zero]; field_simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have h1 := PolynomialField.fderiv_line (hJ.differentiable one_ne_zero m.point) Λ h
    (by simpa only [e] using hM)
  rw [LinearMap.toMatrix'_apply, ← h1]
  rfl

/-- The second and third derivatives of the Jacobian at the operating point, applied to a
vector. -/
@[tmio M, powerlib_domain] private theorem jac_apply (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (a b c : (Fin 3 → ℝ) × ℝ)
    (v : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ (jacX m.field)) m.point a b v =
        (m.machine 0).curvMat m.δ0 m.E0 a.1 b.1 *ᵥ v ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))) m.point a b c v =
        m.curv3Mat m.δ0 m.E0 a.1 b.1 c.1 *ᵥ v := by
  constructor
  · have := congrArg (· *ᵥ v)
      ((m.machine 0).toMatrix_fderiv2_jacX_inputField ha hq hH hT m.point a b)
    simp only [LinearMap.toMatrix'_mulVec] at this
    exact this
  · have := congrArg (· *ᵥ v) (m.d3_mixed ha hq hH hT m.point a b c)
    simp only [LinearMap.toMatrix'_mulVec] at this
    exact this

/-- **The fourth derivative of the field at the loaded operating point**:
`D⁴F(q₀)[h, h, h, h] = (0, −(K₁δδδ h₀⁴ − 4K₁E h₀³h₂)/(2H), K₄δ h₀⁴/T'_{d0})`
(`ForcedOrbitFourth.fderiv4_of_input_const`, `d3_mixed`). -/
@[tmio M, powerlib_domain] theorem fderiv4_point (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (h : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ m.field))) m.point h h h h =
      ![0, -((m.K1δδδ * h.1 0 ^ 4 - 4 * m.K1E * h.1 0 ^ 3 * h.1 2) / (2 * m.H)),
        m.K4δ * h.1 0 ^ 4 / m.Td0] := by
  rw [ForcedOrbitFourth.fderiv4_of_input_const ((m.machine 0).contDiff_inputField ha hq)
      ((m.machine 0).fderivW_inputField ha hq),
    (m.jac_apply ha hq hH hT h h h h.1).2]
  funext i
  fin_cases i
  · simp [curv3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [curv3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, K1δδδ, K1E]
    field_simp
    ring
  · simp [curv3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, K4δ]
    field_simp

/-- **The fourth-order forcing at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}`, `y = y₂(t)`, `u = y₃(t)`, `h₄ = ¹⁄₂₄ D⁴F(q₀)[k, k, k, k] +
½ D³F(q₀)[k, k, (y, 0)] + D²F(q₀)[k, (u, 0)] + ½ D²F(q₀)[(y, 0), (y, 0)] + A₀' u` is
`(0, −(K₁δδδ k₀⁴ − 4K₁E k₀³k₂)/(48H) − ((K₁δδ k₀² + 2K₁δE k₀k₂) y₀ + K₁δE k₀² y₂)/(4H)
− ((K₁δ k₀ + K₁E k₂) u₀ + K₁E k₀ u₂)/(2H) − (K₁δ y₀² + 2K₁E y₀y₂)/(4H) − D̂ u₁/(2H),
K₄δ k₀⁴/(24T'_{d0}) − K₄δδ k₀² y₀/(2T'_{d0}) − K₄δ k₀ u₀/T'_{d0} − K₄δ y₀²/(2T'_{d0}))`. -/
@[tmio M, powerlib_domain] theorem smH4_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (y₂ y₃ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ForcedOrbitFourth.smH4 m.field m.point m.Vh ω m.shiftMatrix z y₂ y₃ t =
      ![0, -((m.K1δδδ * harm z ω t 0 ^ 4 - 4 * m.K1E * harm z ω t 0 ^ 3 * harm z ω t 2) /
          (48 * m.H)) -
          ((m.K1δδ * harm z ω t 0 ^ 2 + 2 * m.K1δE * harm z ω t 0 * harm z ω t 2) * y₂ t 0 +
            m.K1δE * harm z ω t 0 ^ 2 * y₂ t 2) / (4 * m.H) -
          ((m.K1δ * harm z ω t 0 + m.K1E * harm z ω t 2) * y₃ t 0 +
            m.K1E * harm z ω t 0 * y₃ t 2) / (2 * m.H) -
          (m.K1δ * y₂ t 0 ^ 2 + 2 * m.K1E * y₂ t 0 * y₂ t 2) / (4 * m.H) -
          m.Dh * y₃ t 1 / (2 * m.H),
        m.K4δ * harm z ω t 0 ^ 4 / (24 * m.Td0) -
          m.K4δδ * harm z ω t 0 ^ 2 * y₂ t 0 / (2 * m.Td0) -
          m.K4δ * harm z ω t 0 * y₃ t 0 / m.Td0 - m.K4δ * y₂ t 0 ^ 2 / (2 * m.Td0)] := by
  have hF := (m.machine 0).contDiff_inputField ha hq (n := 5)
  have hb := (m.machine 0).fderivW_inputField ha hq
  rw [ForcedOrbitFourth.smH4, ForcedOrbitFourth.fderiv4_of_input_const hF hb,
    ForcedOrbitFourth.fderiv3_of_input_const hF hb, m.fderiv2_point ha hq hH hT,
    m.fderiv2_point ha hq hH hT, (m.jac_apply ha hq hH hT _ _ _ _).2,
    (m.jac_apply ha hq hH hT _ _ (0, 0) _).1, m.smDx_point ha hq hH hT,
    m.smDx_point ha hq hH hT]
  funext i
  fin_cases i <;>
    simp [ForcedOrbitSecond.smK, curv3Mat, OneAxis.Machine.curvMat, machine, shiftMatrix,
      dotProduct, Fin.sum_univ_three, K1δδδ, K1δδ, K1δE, K4δδ, K1E, K4δ] <;>
    field_simp <;> ring

/-- **The fourth-order part of the Jacobian at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}`, `y = y₂(t)`, `u = y₃(t)`, the only nonzero entries of
`B₄ = ¹⁄₂₄ D⁴(∂ₓF)(q₀)[k, k, k, k] + ½ D³(∂ₓF)(q₀)[k, k, (y, 0)] + D²(∂ₓF)(q₀)[k, (u, 0)] +
½ D²(∂ₓF)(q₀)[(y, 0), (y, 0)]` are
`(1,0) = −(K₁δδδδ k₀⁴ − 4K₁δE k₀³k₂)/(48H) − ((K₁δδδ k₀² − 2K₁E k₀k₂) y₀ − K₁E k₀² y₂)/(4H)
− ((K₁δδ k₀ + K₁δE k₂) u₀ + K₁δE k₀ u₂)/(2H) − (K₁δδ y₀² + 2K₁δE y₀y₂)/(4H)`,
`(1,2) = K₁δE k₀⁴/(48H) + K₁E k₀² y₀/(4H) − K₁δE k₀ u₀/(2H) − K₁δE y₀²/(4H)` and
`(2,0) = K₄δδ k₀⁴/(24T'_{d0}) + K₄δ k₀² y₀/(2T'_{d0}) − K₄δδ k₀ u₀/T'_{d0} −
K₄δδ y₀²/(2T'_{d0})`. -/
@[tmio M, powerlib_domain] theorem smB4_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (y₂ y₃ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ForcedOrbitFourth.smB4 m.field m.point m.Vh ω z y₂ y₃ t =
      !![0, 0, 0;
        -((m.K1δδδδ * harm z ω t 0 ^ 4 - 4 * m.K1δE * harm z ω t 0 ^ 3 * harm z ω t 2) /
            (48 * m.H)) -
          ((m.K1δδδ * harm z ω t 0 ^ 2 - 2 * m.K1E * harm z ω t 0 * harm z ω t 2) * y₂ t 0 -
            m.K1E * harm z ω t 0 ^ 2 * y₂ t 2) / (4 * m.H) -
          ((m.K1δδ * harm z ω t 0 + m.K1δE * harm z ω t 2) * y₃ t 0 +
            m.K1δE * harm z ω t 0 * y₃ t 2) / (2 * m.H) -
          (m.K1δδ * y₂ t 0 ^ 2 + 2 * m.K1δE * y₂ t 0 * y₂ t 2) / (4 * m.H), 0,
          m.K1δE * harm z ω t 0 ^ 4 / (48 * m.H) + m.K1E * harm z ω t 0 ^ 2 * y₂ t 0 / (4 * m.H) -
            m.K1δE * harm z ω t 0 * y₃ t 0 / (2 * m.H) - m.K1δE * y₂ t 0 ^ 2 / (4 * m.H);
        m.K4δδ * harm z ω t 0 ^ 4 / (24 * m.Td0) +
          m.K4δ * harm z ω t 0 ^ 2 * y₂ t 0 / (2 * m.Td0) -
          m.K4δδ * harm z ω t 0 * y₃ t 0 / m.Td0 - m.K4δδ * y₂ t 0 ^ 2 / (2 * m.Td0), 0, 0] := by
  set h := ForcedOrbitSecond.smK z m.Vh ω t with hh
  have hk1 : h.1 = harm z ω t := rfl
  have h4 := m.d4_point ha hq hH hT h
  have h3 := m.d3_mixed ha hq hH hT m.point h h ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h2a := (m.machine 0).toMatrix_fderiv2_jacX_inputField ha hq hH hT m.point h
    ((y₃ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h2b := (m.machine 0).toMatrix_fderiv2_jacX_inputField ha hq hH hT m.point
    ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
    ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
  rw [ForcedOrbitFourth.smB4, ← hh]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, h4, h3, h2a, h2b]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curv3Mat, OneAxis.Machine.curvMat, machine, point, hk1, K1δδδδ, K1δδδ, K1δδ, K1δE,
      K4δδ, K1E, K4δ] <;>
    field_simp <;> ring

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
