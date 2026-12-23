import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedFourth
import theorem.ParametricResonance.SmoothForcedOrbitFifth

/-! # The loaded one-axis machine: fifth-order jets, `h₅` and `B₅` in closed form

`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedFourth.lean` gives the fourth-order data of
the pumped loaded one-axis machine (`Loaded.d3_mixed`, `Loaded.d4_point`, `Loaded.smH4_point`,
`Loaded.smB4_point`) and, through them, `κ₃` of its critical exponent. The coefficient `κ₄` needs
the fifth-order data `ForcedOrbitFifth.smH5` and `ForcedOrbitFifth.smB5`. This file gives them in
closed form in the machine data:
* the fourth derivative of the Jacobian at every point (`d4_mixed`):
  `D⁴(∂ₓF)(q)[f, g, h, c] = curv4Mat (q₀) (q₂) f_x g_x h_x c_x`, the derivative along `f` of
  `D³(∂ₓF)(q)[g, h, c] = curv3Mat (q₀) (q₂) g_x h_x c_x` (`Loaded.d3_mixed`);
* its fifth derivative at the operating point (`d5_point`): with
  `K₁δδδδδ = ∂⁵K₁/∂δ⁵` (`K1δδδδδ`), the only nonzero entries of `D⁵(∂ₓF)(q₀)[h, …, h]` are
  `(1,0) = −(K₁δδδδδ h₀⁵ + 5K₁E h₀⁴h₂)/(2H)`, `(1,2) = −K₁E h₀⁵/(2H)` and
  `(2,0) = −K₄δ h₀⁵/T'_{d0}`;
* the fifth derivative of the field at the operating point (`fderiv5_point`):
  `D⁵F(q₀)[h, …, h] = (0, −(K₁δδδδ h₀⁵ − 5K₁δE h₀⁴h₂)/(2H), K₄δδ h₀⁵/T'_{d0})`; the field has a
  constant input direction, so its derivatives are those of `∂ₓF`
  (`ForcedOrbitFifth.fderiv5_of_input_const`);
* the fifth-order forcing (`smH5_point`): with `k = Re{z e^{jωt}}`, `y = y₂(t)`, `u = y₃(t)`,
  `v = y₄(t)`, `h₅ = (0, (h₅)₁, (h₅)₂)` with
  `(h₅)₁ = −(K₁δδδδ k₀⁵ − 5K₁δE k₀⁴k₂)/(240H) − (K₁δδδ k₀³y₀ − K₁E(3k₀²k₂y₀ + k₀³y₂))/(12H)
  − (K₁δδ k₀²u₀ + K₁δE(2k₀k₂u₀ + k₀²u₂))/(4H) − (K₁δδ k₀y₀² + K₁δE(k₂y₀² + 2k₀y₀y₂))/(4H)
  − (K₁δ k₀v₀ + K₁E(k₂v₀ + k₀v₂))/(2H) − (K₁δ y₀u₀ + K₁E(y₂u₀ + y₀u₂))/(2H) − D̂ v₁/(2H)`,
  `(h₅)₂ = K₄δδ k₀⁵/(120T'_{d0}) + K₄δ k₀³y₀/(6T'_{d0}) − K₄δδ k₀²u₀/(2T'_{d0})
  − K₄δδ k₀y₀²/(2T'_{d0}) − K₄δ k₀v₀/T'_{d0} − K₄δ y₀u₀/T'_{d0}`;
* the fifth-order part of the Jacobian (`smB5_point`): the only nonzero entries of `B₅` are
  `(1,0) = −(K₁δδδδδ k₀⁵ + 5K₁E k₀⁴k₂)/(240H) − (K₁δδδδ k₀³y₀ − K₁δE(3k₀²k₂y₀ + k₀³y₂))/(12H)
  − (K₁δδδ k₀²u₀ − K₁E(2k₀k₂u₀ + k₀²u₂))/(4H) − (K₁δδδ k₀y₀² − K₁E(k₂y₀² + 2k₀y₀y₂))/(4H)
  − (K₁δδ k₀v₀ + K₁δE(k₂v₀ + k₀v₂))/(2H) − (K₁δδ y₀u₀ + K₁δE(y₂u₀ + y₀u₂))/(2H)`,
  `(1,2) = −K₁E k₀⁵/(240H) + K₁δE k₀³y₀/(12H) + K₁E k₀²u₀/(4H) + K₁E k₀y₀²/(4H)
  − K₁δE k₀v₀/(2H) − K₁δE y₀u₀/(2H)` and
  `(2,0) = −K₄δ k₀⁵/(120T'_{d0}) + K₄δδ k₀³y₀/(6T'_{d0}) + K₄δ k₀²u₀/(2T'_{d0})
  + K₄δ k₀y₀²/(2T'_{d0}) − K₄δδ k₀v₀/T'_{d0} − K₄δδ y₀u₀/T'_{d0}`.

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` (`X'_d + X_e ≠ 0`, `X_q + X_e ≠ 0`,
  `H ≠ 0`, `T'_{d0} ≠ 0`); every first-order response `z`, frequency `ω` and responses `y₂`,
  `y₃`, `y₄`.
* The harmonics of `h₅`, the fifth-order response `y₅` and the harmonics of `A₅` are in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedFifthResponse.lean`; `κ₄` in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaFour.lean`.

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThree.lean`
(`κ₄` needs `R₃`, fifth-order data); `ForcedOrbitFifth.smH5`, `ForcedOrbitFifth.smB5`,
`ForcedOrbitFifth.fderiv5_of_input_const`, `ForcedOrbitFourth.fderiv4_of_input_const`,
`ForcedOrbitFourth.fderiv3_of_input_const`, `PolynomialField.fderiv_line`, `Loaded.d3_mixed`,
`Loaded.d4_point`, `Loaded.d2_mixed`, `Loaded.fderiv2_point`, `Loaded.smDx_point`;
P. Kundur, *Power System Stability and Control* (1994) §12.3.

Results.
* `Loaded.K1δδδδδ`, `Loaded.curv4Mat` — the fifth curvature of `K₁` and the fourth derivative
  of the Jacobian.
* `Loaded.d4_mixed` — `D⁴(∂ₓF)` at every point.
* `Loaded.d5_point` — `D⁵(∂ₓF)(q₀)[h, …, h]`.
* `Loaded.fderiv5_point` — the fifth derivative of the field at the operating point.
* `Loaded.smH5_point` — the fifth-order forcing in closed form.
* `Loaded.smB5_point` — the fifth-order part of the Jacobian in closed form.

Corrections.
None: an extension (the fifth-order data of `OneAxisFieldLoaded`).

Family and connection conclusions.
None: derivatives of the machine field; no family membership is stated.
-/

noncomputable section

set_option maxSynthPendingDepth 4
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smDx harm jacX matX)

namespace Loaded

variable (m : Loaded)

/-- `∂⁵K₁/∂δ⁵ = −E₀V sin δ₀/(X'_d + X_e) + 32(X_q − X'_d)V² sin 2δ₀/((X_q + X_e)(X'_d + X_e))`. -/
def K1δδδδδ : ℝ :=
  -(m.E0 * m.V * Real.sin m.δ0 / (m.Xd' + m.Xe)) +
    32 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * m.δ0) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))

/-- `D⁴(∂ₓF)(q)[f, g, h, (y, ·)]` at a state with angle `δ` and EMF `E`: the derivative along
`f` of `curv3Mat δ E g h y`. -/
def curv4Mat (δ E : ℝ) (f g h y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -(((((f 2 * m.V * Real.sin δ + E * m.V * Real.cos δ * f 0) / (m.Xd' + m.Xe) * g 0 +
        m.V * Real.sin δ / (m.Xd' + m.Xe) * f 0 * g 2 -
        16 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.cos (2 * δ) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
          f 0 * g 0) * h 0 + m.V * Real.sin δ / (m.Xd' + m.Xe) * f 0 * g 0 * h 2) * y 0 +
        m.V * Real.sin δ / (m.Xd' + m.Xe) * f 0 * g 0 * h 0 * y 2) / (2 * m.H)), 0,
      -(m.V * Real.sin δ / (m.Xd' + m.Xe) * f 0 * g 0 * h 0 * y 0 / (2 * m.H));
    -((m.Xd - m.Xd') * m.V * Real.sin δ / (m.Xd' + m.Xe) * f 0 * g 0 * h 0 * y 0 / m.Td0), 0, 0]

/-- **The fourth derivative of the Jacobian at every point**:
`D⁴(∂ₓF)(q)[f, g, h, c] = curv4Mat (q₀) (q₂) f_x g_x h_x c_x` (`PolynomialField.fderiv_line`
along `q + s f` of `Loaded.d3_mixed`). -/
@[tmio M, powerlib_domain] theorem d4_mixed (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (q f g h c : (Fin 3 → ℝ) × ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field)))) q f g h c :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      m.curv4Mat (q.1 0) (q.1 2) f.1 g.1 h.1 c.1 := by
  set y := c.1 with hy
  have hJ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field)))) :=
    (((((m.contDiff_field ha hq (n := 5)).fderiv_right (m := 4) (by norm_num)).clm_comp
      contDiff_const).fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
        (by norm_num)).fderiv_right (by norm_num)
  have hδ : HasDerivAt (fun s : ℝ => q.1 0 + s * f.1 0) (f.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f.1 0)).const_add (q.1 0)
  have hE : HasDerivAt (fun s : ℝ => q.1 2 + s * f.1 2) (f.1 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f.1 2)).const_add (q.1 2)
  ext i j
  set Λ : ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
      ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single j 1)).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        c).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) × ℝ →L[ℝ]
          ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h).comp (ContinuousLinearMap.apply ℝ
            ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
              ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) g)))) with hΛ
  have e : ∀ s : ℝ, Λ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))) (q + s • f)) =
      m.curv3Mat (q.1 0 + s * f.1 0) (q.1 2 + s * f.1 2) g.1 h.1 y i j := fun s => by
    have := congrFun (congrFun (m.d3_mixed ha hq hH hT (q + s • f) g h c) i) j
    rw [LinearMap.toMatrix'_apply] at this
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  have hM : HasDerivAt
      (fun s => m.curv3Mat (q.1 0 + s * f.1 0) (q.1 2 + s * f.1 2) g.1 h.1 y i j)
      (m.curv4Mat (q.1 0) (q.1 2) f.1 g.1 h.1 y i j) 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, curv3Mat, curv4Mat]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have hA := ((hE.mul_const m.V).mul hδ.sin).div_const (m.Xd' + m.Xe)
      have hB := (hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)
      have hS := (((hδ.const_mul 2).sin.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
        ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 8
      convert ((((((((hA.mul_const (g.1 0)).sub (hB.mul_const (g.1 2))).sub
        (hS.mul_const (g.1 0))).mul_const (h.1 0)).sub ((hB.mul_const (g.1 0)).mul_const
          (h.1 2))).mul_const (y 0)).sub (((hB.mul_const (g.1 0)).mul_const (h.1 0)).mul_const
            (y 2))).div_const (2 * m.H)).neg using 1
      simp only [zero_mul, add_zero]; field_simp; ring
    · exact hasDerivAt_const _ _
    · have hB := (hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)
      convert (((hB.mul_const (g.1 0)).mul_const (h.1 0)).mul_const (y 0)).div_const
        (2 * m.H) using 1
      simp only [zero_mul, add_zero]; field_simp
    · have hB := (hδ.cos.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)
      convert (((hB.mul_const (g.1 0)).mul_const (h.1 0)).mul_const (y 0)).div_const
        m.Td0 using 1
      simp only [zero_mul, add_zero]; field_simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have h1 := PolynomialField.fderiv_line (hJ.differentiable one_ne_zero q) Λ f
    (w := m.curv4Mat (q.1 0) (q.1 2) f.1 g.1 h.1 y i j) (by simpa only [e] using hM)
  rw [LinearMap.toMatrix'_apply, ← h1]
  rfl

set_option maxHeartbeats 800000 in
/-- **The fifth derivative of the Jacobian at the loaded operating point**: the only nonzero
entries of `D⁵(∂ₓF)(q₀)[h, …, h]` are `(1,0) = −(K₁δδδδδ h₀⁵ + 5K₁E h₀⁴h₂)/(2H)`,
`(1,2) = −K₁E h₀⁵/(2H)` and `(2,0) = −K₄δ h₀⁵/T'_{d0}` (`PolynomialField.fderiv_line` along
`q₀ + s h` of `d4_mixed`). -/
@[tmio M, powerlib_domain] theorem d5_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (h : (Fin 3 → ℝ) × ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field)))))
      m.point h h h h h : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      !![0, 0, 0;
        -((m.K1δδδδδ * h.1 0 ^ 5 + 5 * m.K1E * h.1 0 ^ 4 * h.1 2) / (2 * m.H)), 0,
          -(m.K1E * h.1 0 ^ 5 / (2 * m.H));
        -(m.K4δ * h.1 0 ^ 5 / m.Td0), 0, 0] := by
  set k := h.1 with hk
  have hJ5 : ContDiff ℝ 5 (jacX m.field) :=
    ((m.contDiff_field ha hq (n := 6)).fderiv_right (m := 5) (by norm_num)).clm_comp
      contDiff_const
  have hJ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))))) :=
    (((hJ5.fderiv_right (m := 4) (by norm_num)).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hδ : HasDerivAt (fun s : ℝ => m.δ0 + s * k 0) (k 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 0)).const_add m.δ0
  have hE : HasDerivAt (fun s : ℝ => m.E0 + s * k 2) (k 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 2)).const_add m.E0
  ext i j
  set Λ : ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
      (Fin 3 → ℝ) × ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single j 1)).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        h).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) × ℝ →L[ℝ]
          ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h).comp ((ContinuousLinearMap.apply ℝ
            ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
              ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h).comp (ContinuousLinearMap.apply ℝ
                ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
                  ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h))))) with hΛ
  have e : ∀ s : ℝ,
      Λ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field)))) (m.point + s • h)) =
      m.curv4Mat (m.δ0 + s * k 0) (m.E0 + s * k 2) k k k k i j := fun s => by
    have := congrFun (congrFun (m.d4_mixed ha hq hH hT (m.point + s • h) h h h h) i) j
    rw [LinearMap.toMatrix'_apply] at this
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point,
      ← hk] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    rw [← this]
    rfl
  have hM : HasDerivAt (fun s => m.curv4Mat (m.δ0 + s * k 0) (m.E0 + s * k 2) k k k k i j)
      ((!![0, 0, 0;
        -((m.K1δδδδδ * k 0 ^ 5 + 5 * m.K1E * k 0 ^ 4 * k 2) / (2 * m.H)), 0,
          -(m.K1E * k 0 ^ 5 / (2 * m.H));
        -(m.K4δ * k 0 ^ 5 / m.Td0), 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, curv4Mat]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have hP := ((hδ.sin.const_mul (k 2 * m.V)).add
        (((hE.mul_const m.V).mul hδ.cos).mul_const (k 0))).div_const (m.Xd' + m.Xe)
      have hQ := (hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)
      have hS := (((hδ.const_mul 2).cos.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
        ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 16
      convert ((((((((hP.mul_const (k 0)).add ((hQ.mul_const (k 0)).mul_const (k 2))).sub
        ((hS.mul_const (k 0)).mul_const (k 0))).mul_const (k 0)).add
          (((hQ.mul_const (k 0)).mul_const (k 0)).mul_const (k 2))).mul_const (k 0)).add
            ((((hQ.mul_const (k 0)).mul_const (k 0)).mul_const (k 0)).mul_const
              (k 2))).div_const (2 * m.H)).neg using 1
      simp only [K1δδδδδ, K1E, zero_mul, add_zero]; field_simp; ring
    · exact hasDerivAt_const _ _
    · have hQ := (hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)
      convert ((((hQ.mul_const (k 0)).mul_const (k 0)).mul_const (k 0)).mul_const
        (k 0)).div_const (2 * m.H) |>.neg using 1
      simp only [K1E, zero_mul, add_zero]; field_simp
    · have hQ := (hδ.sin.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)
      convert ((((hQ.mul_const (k 0)).mul_const (k 0)).mul_const (k 0)).mul_const
        (k 0)).div_const m.Td0 |>.neg using 1
      simp only [K4δ, zero_mul, add_zero]; field_simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have h1 := PolynomialField.fderiv_line (hJ.differentiable one_ne_zero m.point) Λ h
    (by simpa only [e] using hM)
  rw [LinearMap.toMatrix'_apply, ← h1]
  rfl

/-- **The fifth derivative of the field at the loaded operating point**:
`D⁵F(q₀)[h, …, h] = (0, −(K₁δδδδ h₀⁵ − 5K₁δE h₀⁴h₂)/(2H), K₄δδ h₀⁵/T'_{d0})`
(`ForcedOrbitFifth.fderiv5_of_input_const`, `d4_point`). -/
@[tmio M, powerlib_domain] theorem fderiv5_point (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (h : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ m.field)))) m.point h h h h h =
      ![0, -((m.K1δδδδ * h.1 0 ^ 5 - 5 * m.K1δE * h.1 0 ^ 4 * h.1 2) / (2 * m.H)),
        m.K4δδ * h.1 0 ^ 5 / m.Td0] := by
  have h4 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field)))) m.point h h h h h.1 =
      !![0, 0, 0;
        -((m.K1δδδδ * h.1 0 ^ 4 - 4 * m.K1δE * h.1 0 ^ 3 * h.1 2) / (2 * m.H)), 0,
          m.K1δE * h.1 0 ^ 4 / (2 * m.H);
        m.K4δδ * h.1 0 ^ 4 / m.Td0, 0, 0] *ᵥ h.1 := by
    have := congrArg (· *ᵥ h.1) (m.d4_point ha hq hH hT h)
    simp only [LinearMap.toMatrix'_mulVec] at this
    exact this
  rw [ForcedOrbitFifth.fderiv5_of_input_const (m.contDiff_field ha hq) (m.fderivW_field ha hq), h4]
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp

/-- **The fifth-order forcing at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}`, `y = y₂(t)`, `u = y₃(t)`, `v = y₄(t)`, `h₅ = ¹⁄₁₂₀ D⁵F(q₀)[k⁵] +
⅙ D⁴F(q₀)[k, k, k, (y, 0)] + ½ D³F(q₀)[k, k, (u, 0)] + ½ D³F(q₀)[k, (y, 0), (y, 0)] +
D²F(q₀)[k, (v, 0)] + ½ D²F(q₀)[(y, 0), (u, 0)] + ½ D²F(q₀)[(u, 0), (y, 0)] + A₀' v` is
`(0, (h₅)₁, (h₅)₂)` with the components of the module header. -/
@[tmio M, powerlib_domain] theorem smH5_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (y₂ y₃ y₄ : ℝ → Fin 3 → ℝ)
    (t : ℝ) :
    ForcedOrbitFifth.smH5 m.field m.point m.Vh ω m.shiftMatrix z y₂ y₃ y₄ t =
      ![0, -((m.K1δδδδ * harm z ω t 0 ^ 5 - 5 * m.K1δE * harm z ω t 0 ^ 4 * harm z ω t 2) /
          (240 * m.H)) -
          (m.K1δδδ * harm z ω t 0 ^ 3 * y₂ t 0 - m.K1E * (3 * harm z ω t 0 ^ 2 * harm z ω t 2 *
            y₂ t 0 + harm z ω t 0 ^ 3 * y₂ t 2)) / (12 * m.H) -
          (m.K1δδ * harm z ω t 0 ^ 2 * y₃ t 0 + m.K1δE * (2 * harm z ω t 0 * harm z ω t 2 *
            y₃ t 0 + harm z ω t 0 ^ 2 * y₃ t 2)) / (4 * m.H) -
          (m.K1δδ * harm z ω t 0 * y₂ t 0 ^ 2 + m.K1δE * (harm z ω t 2 * y₂ t 0 ^ 2 +
            2 * harm z ω t 0 * y₂ t 0 * y₂ t 2)) / (4 * m.H) -
          (m.K1δ * harm z ω t 0 * y₄ t 0 + m.K1E * (harm z ω t 2 * y₄ t 0 +
            harm z ω t 0 * y₄ t 2)) / (2 * m.H) -
          (m.K1δ * y₂ t 0 * y₃ t 0 + m.K1E * (y₂ t 2 * y₃ t 0 + y₂ t 0 * y₃ t 2)) / (2 * m.H) -
          m.Dh * y₄ t 1 / (2 * m.H),
        m.K4δδ * harm z ω t 0 ^ 5 / (120 * m.Td0) +
          m.K4δ * harm z ω t 0 ^ 3 * y₂ t 0 / (6 * m.Td0) -
          m.K4δδ * harm z ω t 0 ^ 2 * y₃ t 0 / (2 * m.Td0) -
          m.K4δδ * harm z ω t 0 * y₂ t 0 ^ 2 / (2 * m.Td0) -
          m.K4δ * harm z ω t 0 * y₄ t 0 / m.Td0 - m.K4δ * y₂ t 0 * y₃ t 0 / m.Td0] := by
  have hF := m.contDiff_field ha hq (n := 6)
  have hb := m.fderivW_field ha hq
  have j2 : ∀ a b : (Fin 3 → ℝ) × ℝ, ∀ v, fderiv ℝ (fderiv ℝ (jacX m.field)) m.point a b v =
      m.curvMat m.δ0 m.E0 a.1 b.1 *ᵥ v := fun a b v => by
    have := congrArg (· *ᵥ v) (m.d2_mixed ha hq hH hT m.point a b)
    simp only [LinearMap.toMatrix'_mulVec] at this
    exact this
  have j3 : ∀ a b c : (Fin 3 → ℝ) × ℝ, ∀ v,
      fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))) m.point a b c v =
        m.curv3Mat m.δ0 m.E0 a.1 b.1 c.1 *ᵥ v := fun a b c v => by
    have := congrArg (· *ᵥ v) (m.d3_mixed ha hq hH hT m.point a b c)
    simp only [LinearMap.toMatrix'_mulVec] at this
    exact this
  rw [ForcedOrbitFifth.smH5, m.fderiv5_point ha hq hH hT]
  simp only [ForcedOrbitFourth.fderiv4_of_input_const (hF.of_le (by norm_num)) hb,
    ForcedOrbitFourth.fderiv3_of_input_const (hF.of_le (by norm_num)) hb,
    m.fderiv2_point ha hq hH hT, j2, j3, m.smDx_point ha hq hH hT]
  funext i
  fin_cases i <;>
    simp [ForcedOrbitSecond.smK, curv3Mat, curvMat, shiftMatrix, dotProduct, Fin.sum_univ_three,
      K1δδδδ, K1δδδ, K1δδ, K1δE, K4δδ, K1E, K4δ, K1δ] <;>
    field_simp <;> ring

/-- **The fifth-order part of the Jacobian at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}`, `y = y₂(t)`, `u = y₃(t)`, `v = y₄(t)`, the only nonzero entries of
`B₅ = ¹⁄₁₂₀ D⁵(∂ₓF)(q₀)[k⁵] + ⅙ D⁴(∂ₓF)(q₀)[k, k, k, (y, 0)] + ½ D³(∂ₓF)(q₀)[k, k, (u, 0)] +
½ D³(∂ₓF)(q₀)[k, (y, 0), (y, 0)] + D²(∂ₓF)(q₀)[k, (v, 0)] + ½ D²(∂ₓF)(q₀)[(y, 0), (u, 0)] +
½ D²(∂ₓF)(q₀)[(u, 0), (y, 0)]` are those of the module header. -/
@[tmio M, powerlib_domain] theorem smB5_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (y₂ y₃ y₄ : ℝ → Fin 3 → ℝ)
    (t : ℝ) :
    ForcedOrbitFifth.smB5 m.field m.point m.Vh ω z y₂ y₃ y₄ t =
      !![0, 0, 0;
        -((m.K1δδδδδ * harm z ω t 0 ^ 5 + 5 * m.K1E * harm z ω t 0 ^ 4 * harm z ω t 2) /
            (240 * m.H)) -
          (m.K1δδδδ * harm z ω t 0 ^ 3 * y₂ t 0 - m.K1δE * (3 * harm z ω t 0 ^ 2 *
            harm z ω t 2 * y₂ t 0 + harm z ω t 0 ^ 3 * y₂ t 2)) / (12 * m.H) -
          (m.K1δδδ * harm z ω t 0 ^ 2 * y₃ t 0 - m.K1E * (2 * harm z ω t 0 * harm z ω t 2 *
            y₃ t 0 + harm z ω t 0 ^ 2 * y₃ t 2)) / (4 * m.H) -
          (m.K1δδδ * harm z ω t 0 * y₂ t 0 ^ 2 - m.K1E * (harm z ω t 2 * y₂ t 0 ^ 2 +
            2 * harm z ω t 0 * y₂ t 0 * y₂ t 2)) / (4 * m.H) -
          (m.K1δδ * harm z ω t 0 * y₄ t 0 + m.K1δE * (harm z ω t 2 * y₄ t 0 +
            harm z ω t 0 * y₄ t 2)) / (2 * m.H) -
          (m.K1δδ * y₂ t 0 * y₃ t 0 + m.K1δE * (y₂ t 2 * y₃ t 0 + y₂ t 0 * y₃ t 2)) /
            (2 * m.H), 0,
          -(m.K1E * harm z ω t 0 ^ 5 / (240 * m.H)) +
            m.K1δE * harm z ω t 0 ^ 3 * y₂ t 0 / (12 * m.H) +
            m.K1E * harm z ω t 0 ^ 2 * y₃ t 0 / (4 * m.H) +
            m.K1E * harm z ω t 0 * y₂ t 0 ^ 2 / (4 * m.H) -
            m.K1δE * harm z ω t 0 * y₄ t 0 / (2 * m.H) - m.K1δE * y₂ t 0 * y₃ t 0 / (2 * m.H);
        -(m.K4δ * harm z ω t 0 ^ 5 / (120 * m.Td0)) +
          m.K4δδ * harm z ω t 0 ^ 3 * y₂ t 0 / (6 * m.Td0) +
          m.K4δ * harm z ω t 0 ^ 2 * y₃ t 0 / (2 * m.Td0) +
          m.K4δ * harm z ω t 0 * y₂ t 0 ^ 2 / (2 * m.Td0) -
          m.K4δδ * harm z ω t 0 * y₄ t 0 / m.Td0 - m.K4δδ * y₂ t 0 * y₃ t 0 / m.Td0, 0, 0] := by
  set h := ForcedOrbitSecond.smK z m.Vh ω t with hh
  have hk1 : h.1 = harm z ω t := rfl
  have h5 := m.d5_point ha hq hH hT h
  have h4 := m.d4_mixed ha hq hH hT m.point h h h ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h3a := m.d3_mixed ha hq hH hT m.point h h ((y₃ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h3b := m.d3_mixed ha hq hH hT m.point h ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
    ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h2a := m.d2_mixed ha hq hH hT m.point h ((y₄ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h2b := m.d2_mixed ha hq hH hT m.point ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
    ((y₃ t, 0) : (Fin 3 → ℝ) × ℝ)
  have h2c := m.d2_mixed ha hq hH hT m.point ((y₃ t, 0) : (Fin 3 → ℝ) × ℝ)
    ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
  rw [ForcedOrbitFifth.smB5, ← hh]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, h5, h4, h3a, h3b, h2a, h2b, h2c]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curv4Mat, curv3Mat, curvMat, point, hk1, K1δδδδδ, K1δδδδ, K1δδδ, K1δδ, K1δE, K4δδ, K1E,
      K4δ] <;>
    field_simp <;> ring

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
