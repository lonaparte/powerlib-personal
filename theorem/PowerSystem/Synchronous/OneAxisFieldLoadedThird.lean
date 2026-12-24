import theorem.PowerSystem.Synchronous.OneAxisFieldLoaded
import theorem.ParametricResonance.CoupledOrbitMixed

/-! # The loaded one-axis machine: third-order jets, `y₃` and `Δ₃` in harmonic closed form

`OneAxisFieldLoaded.Loaded.orbit_at_threshold_third` decides the pumped loaded one-axis machine on
its threshold with `Q = 0` by the sign of `Δ₃ = RemainderThird.physThird … (D_x y₃ + B₃)`, where the
third-order response `y₃` solves `ẏ₃ = ∂ₓF(q₀) y₃ + h₃` with the forcing
`h₃ = ForcedOrbitThird.smH3 = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, (y₂, 0)] + A₀' y₂`
(`k = (Re{z e^{2jνt}}, V̂ cos 2νt)`, `y₂ = Loaded.y2`) and
`B₃ = ForcedOrbitThird.smB3 = ⅙ D³(∂ₓF)(q₀)[k, k, k] + D²(∂ₓF)(q₀)[k, (y₂, 0)]`. This file gives
every piece in closed form in the machine data:
* the third derivative of the field at the operating point (`fderiv3_point`): with `h = (h_x, h_w)`,
  `D³F(q₀)[h, h, h] = (0, −(K₁δδ h₀³ + 3K₁δE h₀²h₂)/(2H), −K₄δδ h₀³/T'_{d0})`; the curvatures
  `K₁δδ = ∂²K₁/∂δ²`, `K₁δE = ∂²K₁/∂δ∂E'_q`, `K₄δδ = ∂²K₄/∂δ²` of `OneAxisFieldLoaded` are the only
  third-order data of the field (it is affine in `E'_q` and in `w`, and `K₁` is affine in `E'_q`);
  it is the derivative along the line `q₀ + s h` of `D²F(q₀ + s h)[h, h]`
  (`PolynomialField.fderiv_line`, `PolynomialField.fderiv2_of_input_const`, `Loaded.smDx_field`);
* the third-order forcing (`smH3_point`): for every first-order response `z`, every frequency `ω`
  and every second-order orbit `y₂`, with `k = Re{z e^{jωt}}` and `y = y₂(t)`,
  `h₃ = (0, −(K₁δδ k₀³ + 3K₁δE k₀²k₂)/(12H) − (K₁δ k₀y₀ + K₁E (k₀y₂ + k₂y₀))/(2H) − D̂ y₁/(2H),
  −K₄δδ k₀³/(6T'_{d0}) − K₄δ k₀y₀/T'_{d0})`;
* the third-order part of the Jacobian (`smB3_point`): with `K₁δδδ = ∂³K₁/∂δ³` (`K1δδδ`), the
  only nonzero entries of `B₃` are
  `(1,0) = −(K₁δδδ k₀³ − 3K₁E k₀²k₂)/(12H) − ((K₁δδ k₀ + K₁δE k₂) y₀ + K₁δE k₀ y₂)/(2H)`,
  `(1,2) = K₁E k₀³/(12H) − K₁δE k₀ y₀/(2H)` and `(2,0) = K₄δ k₀³/(6T'_{d0}) − K₄δδ k₀ y₀/T'_{d0}`
  (the mixed second derivative of the Jacobian is `curvMat`);
* harmonic balance at the Hopf point, `ω = 2ν`: `h₃ = h3c + Re{h3f e^{2jνt}} + Re{h3s e^{4jνt}}
  + Re{h3t e^{6jνt}}` (`smH3_harmonic`); the third-order response
  `y₃ = y3 = v₀ + Re{v₁ e^{2jνt}} + Re{v₂ e^{4jνt}} + Re{v₃ e^{6jνt}}`,
  `v_n = (2njνI − ∂ₓF(q₀))⁻¹ ĥ_n`, is a `π/ν`-periodic solution of `ẏ₃ = ∂ₓF(q₀) y₃ + h₃`
  (`third_order_response`); `A₃ = D_x(∂ₓF)(q₀) y₃ + B₃ = R3c + Re{R3f e^{2jνt}} +
  Re{R3s e^{4jνt}} + Re{R3t e^{6jνt}}` (`R3_harmonic`);
* `Δ₃` (`delta3_harmonic`): on the threshold with `Q = 0`, with `G = harmData` the graded harmonic
  recursion (`CoupledAllOrders.physCoupledN`, `L = 3`) of the harmonics `Rh` of `A₂` and `A₃`,
  `harmG G 0 = harmG G 1 = 0` and `Δ₃ = (π/ν)² harmG G 2`, `harmG G 2 = det G₂ + mixedDet(G₁, G₃)`
  — a finite determinant expression in the harmonic amplitudes above
  (`CoupledOrbitMixed.orbit_mixed_harmonic`, `CoupledOrbitMixed.trig_three`).

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` (`X'_d + X_e ≠ 0`, `X_q + X_e ≠ 0`,
  `H ≠ 0`, `T'_{d0} ≠ 0` for the jets; the Hopf point `hβ`, `hγ`, `σ > 0`, `ν > 0` for `y₃`; the
  hypotheses of `orbit_at_threshold_third` for `Δ₃`).
* `harmG G 2` as an explicit composition of modal amplitudes, with no recursion left:
  `Loaded.harmG_two_loaded` (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwo.lean`).
  Its expansion into one rational expression in the machine data: `Loaded.harmG_two_closed`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoClosed.lean`); its sign on the
  threshold with `Q = 0`: positive for `D₀ < 0`, `Loaded.harmG_two_pos`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoStable.lean`); for `D₀ > 0` the
  sign of the remainder `q₁ t x + q₀` (`Loaded.harmG_two_remainder`,
  `Loaded.orbit_at_threshold_third_remainder`), not constant
  (`Loaded.exists_threshold_harmG_two_sign`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoMixed.lean`) and positive for
  `σ ≥ 11/10 ν` (`Loaded.harmG_two_pos_region`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoRegion.lean`); where it vanishes,
  `κ₃ > 0` (`Loaded.kappa3_pos`).
* `w₀, w₁, w₂, v₀` in closed form: `Loaded.response_closed`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedResponse.lean`); `v₁`, `h3f`, `R3c`, `R3f`
  in closed form: `Loaded.v1_closed`, `Loaded.h3f_closed`, `Loaded.R3c_closed`,
  `Loaded.R3f_closed` (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThirdClosed.lean`).

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoaded.lean` (Model
boundary: "Not covered: `Δ₃` … in closed form"); `ForcedOrbitThird.smH3`, `ForcedOrbitThird.smB3`,
`PolynomialField.fderiv_line`, `PolynomialField.fderiv2_of_input_const`, `Loaded.smDx_field`,
`Loaded.smM1_field`, `Loaded.fderivW_field`, `Loaded.fderiv2_point`, `HopfThree.hopf_res`,
`CoupledOrbitMixed.orbit_mixed_harmonic`; P. Kundur, *Power System Stability and Control* (1994)
§12.3.

Results.
* `Loaded.fderiv3_point` — the third derivative of the field at the operating point.
* `Loaded.smH3_point` — the third-order forcing in closed form.
* `Loaded.smB3_point` — the third-order part of the Jacobian in closed form.
* `Loaded.d2_mixed` — the mixed second derivative of the Jacobian at every point.
* `Loaded.smH3_harmonic` — the harmonics `0`, `2ν`, `4ν`, `6ν` of the third-order forcing.
* `Loaded.third_order_response` — `y₃ = y3` by harmonic balance.
* `Loaded.R3_harmonic` — the harmonics of `A₃ = D_x(∂ₓF)(q₀) y₃ + B₃`.
* `Loaded.delta3_harmonic` — `harmG G 0 = harmG G 1 = 0` and `Δ₃ = (π/ν)² harmG G 2`.

Corrections.
None: an extension (the third-order data of `OneAxisFieldLoaded`).

Family and connection conclusions.
None: derivatives and harmonic data of the machine field; no family membership is stated.
-/

noncomputable section

set_option maxSynthPendingDepth 3
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smDx harm jacX matX smA1)
open powerlib.ParametricResonance.BlockAveraging (physLeft physRight modalP modalQ)
open powerlib.ParametricResonance.CoupledOrbitMixed (pumpRe_mul pumpRe_mul_two pumpRe_mul_mul
  pumpRe_add pumpRe_smul)
open Transform (complexSymm)

/-- `(ab c̄ + a b̄ c + ā b c)/4`: the `e^{jθ}` amplitude of
`Re{a e^{jθ}} Re{b e^{jθ}} Re{c e^{jθ}}`. -/
def cube1 (a b c : ℂ) : ℂ := (a * b * star c + a * star b * c + star a * b * c) / 4

/-- `abc/4`: the `e^{3jθ}` amplitude of `Re{a e^{jθ}} Re{b e^{jθ}} Re{c e^{jθ}}`. -/
def cube3 (a b c : ℂ) : ℂ := a * b * c / 4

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

/-- `∂³K₁/∂δ³ = E₀V sin δ₀/(X'_d + X_e) − 8(X_q − X'_d)V² sin 2δ₀/((X_q + X_e)(X'_d + X_e))`. -/
def K1δδδ : ℝ :=
  m.E0 * m.V * Real.sin m.δ0 / (m.Xd' + m.Xe) -
    8 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * m.δ0) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))

/-- `D²(∂ₓF)(q)[h, (y, ·)]` at a state with angle `δ` and EMF `E`: the derivative along `h` of
`D_x(∂ₓF)(q) y = dxMat δ E y`. -/
def curvMat (δ E : ℝ) (h y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -((((-(E * m.V * Real.cos δ / (m.Xd' + m.Xe)) +
        4 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.cos (2 * δ) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))) *
          h 0 - m.V * Real.sin δ / (m.Xd' + m.Xe) * h 2) * y 0 -
        m.V * Real.sin δ / (m.Xd' + m.Xe) * h 0 * y 2) / (2 * m.H)), 0,
      m.V * Real.sin δ / (m.Xd' + m.Xe) * h 0 * y 0 / (2 * m.H);
    (m.Xd - m.Xd') * m.V * Real.sin δ / (m.Xd' + m.Xe) * h 0 * y 0 / m.Td0, 0, 0]

/-- The mixed second derivative of the Jacobian at every point:
`D²(∂ₓF)(q)[h, c] = curvMat (q₀) (q₂) h_x c_x` (`PolynomialField.fderiv_line` along `q + s h`). -/
@[tmio M, powerlib_domain] theorem d2_mixed (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (q h c : (Fin 3 → ℝ) × ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (jacX m.field)) q h c :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      m.curvMat (q.1 0) (q.1 2) h.1 c.1 := by
  set y := c.1 with hy
  have hJ : ContDiff ℝ 1 (fderiv ℝ (jacX m.field)) :=
    (((m.contDiff_field ha hq (n := 3)).fderiv_right (m := 2) (by norm_num)).clm_comp
      contDiff_const).fderiv_right (by norm_num)
  have hδ : HasDerivAt (fun s : ℝ => q.1 0 + s * h.1 0) (h.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h.1 0)).const_add (q.1 0)
  have hE : HasDerivAt (fun s : ℝ => q.1 2 + s * h.1 2) (h.1 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h.1 2)).const_add (q.1 2)
  ext i j
  set Λ : ((Fin 3 → ℝ) × ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single j 1)).comp (ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        c)) with hΛ
  have e : ∀ s : ℝ, Λ (fderiv ℝ (jacX m.field) (q + s • h)) =
      m.dxMat (q.1 0 + s * h.1 0) (q.1 2 + s * h.1 2) y i j := fun s => by
    have := congrFun (congrFun (PolynomialField.toMatrix_fderiv_jacX m.field (q + s • h)
      c) i) j
    rw [m.smM1_field ha hq hH hT, smul_zero, add_zero, LinearMap.toMatrix'_apply] at this
    rw [m.smDx_field ha hq hH hT] at this
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  have hM : HasDerivAt (fun s => m.dxMat (q.1 0 + s * h.1 0) (q.1 2 + s * h.1 2) y i j)
      (m.curvMat (q.1 0) (q.1 2) h.1 y i j) 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, dxMat, curvMat]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have h1 := ((((hE.mul_const m.V).mul hδ.sin).div_const (m.Xd' + m.Xe)).neg.add
        ((((hδ.const_mul 2).sin.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
          ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 2)).mul_const (y 0)
      have h2 := ((hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)).mul_const (y 2)
      convert ((h1.add h2).const_mul (1 / (2 * m.H))).neg using 1
      simp only [zero_mul, add_zero]; field_simp; ring
    · exact hasDerivAt_const _ _
    · convert ((((hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)).div_const
        (2 * m.H)).mul_const (y 0)).neg using 1
      simp only [zero_mul, add_zero]; field_simp
    · convert ((((hδ.cos.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)).div_const
        m.Td0).mul_const (y 0)).neg using 1
      simp only [zero_mul, add_zero]; field_simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have h1 := PolynomialField.fderiv_line (hJ.differentiable one_ne_zero q) Λ h
    (w := m.curvMat (q.1 0) (q.1 2) h.1 y i j) (by simpa only [e] using hM)
  rw [LinearMap.toMatrix'_apply, ← h1]
  rfl

/-- **The third-order part of the Jacobian at the loaded operating point** in closed form. -/
@[tmio M, powerlib_domain] theorem smB3_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (y₂ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ForcedOrbitThird.smB3 m.field m.point m.Vh ω z y₂ t =
      !![0, 0, 0;
        -((m.K1δδδ * harm z ω t 0 ^ 3 - 3 * m.K1E * harm z ω t 0 ^ 2 * harm z ω t 2) /
            (12 * m.H)) - ((m.K1δδ * harm z ω t 0 + m.K1δE * harm z ω t 2) * y₂ t 0 +
            m.K1δE * harm z ω t 0 * y₂ t 2) / (2 * m.H), 0,
          m.K1E * harm z ω t 0 ^ 3 / (12 * m.H) - m.K1δE * harm z ω t 0 * y₂ t 0 / (2 * m.H);
        m.K4δ * harm z ω t 0 ^ 3 / (6 * m.Td0) - m.K4δδ * harm z ω t 0 * y₂ t 0 / m.Td0, 0,
          0] := by
  set h := ForcedOrbitSecond.smK z m.Vh ω t with hh
  set k := harm z ω t with hk
  have hk1 : h.1 = k := rfl
  have hJ : ContDiff ℝ 3 (jacX m.field) :=
    ((m.contDiff_field ha hq (n := 4)).fderiv_right (m := 3) (by norm_num)).clm_comp
      contDiff_const
  have hJ2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (jacX m.field))) :=
    (hJ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hδ : HasDerivAt (fun s : ℝ => m.δ0 + s * k 0) (k 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 0)).const_add m.δ0
  have hE : HasDerivAt (fun s : ℝ => m.E0 + s * k 2) (k 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 2)).const_add m.E0
  -- the third derivative along the line `q₀ + s h`
  have h3 : ∀ i j, LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX m.field))) m.point
      h h h : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) i j =
      (!![0, 0, 0;
        -((m.K1δδδ * k 0 ^ 3 - 3 * m.K1E * k 0 ^ 2 * k 2) / (2 * m.H)), 0,
          m.K1E * k 0 ^ 3 / (2 * m.H);
        m.K4δ * k 0 ^ 3 / m.Td0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    set Λ : ((Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ →L[ℝ]
        ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
        (Pi.single j 1)).comp ((ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
          h).comp (ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) × ℝ →L[ℝ]
            ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) h))) with hΛ
    have e : ∀ s : ℝ, Λ (fderiv ℝ (fderiv ℝ (jacX m.field)) (m.point + s • h)) =
        m.curvMat (m.δ0 + s * k 0) (m.E0 + s * k 2) k k i j := fun s => by
      have := congrFun (congrFun (m.d2_mixed ha hq hH hT (m.point + s • h) h h) i) j
      rw [LinearMap.toMatrix'_apply] at this
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point,
        hk1] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at this
      rw [← this]
      rfl
    have hd : HasDerivAt (fun s : ℝ => Λ (fderiv ℝ (fderiv ℝ (jacX m.field)) (m.point + s • h)))
        ((!![0, 0, 0;
          -((m.K1δδδ * k 0 ^ 3 - 3 * m.K1E * k 0 ^ 2 * k 2) / (2 * m.H)), 0,
            m.K1E * k 0 ^ 3 / (2 * m.H);
          m.K4δ * k 0 ^ 3 / m.Td0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 := by
      simp only [e]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, curvMat]
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · have hA := ((hE.mul_const m.V).mul hδ.cos).div_const (m.Xd' + m.Xe)
        have hB := (((hδ.const_mul 2).cos.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
          ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 4
        have hC := (hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)
        convert ((((((hA.neg.add hB).mul_const (k 0)).sub (hC.mul_const (k 2))).mul_const
          (k 0)).sub ((hC.mul_const (k 0)).mul_const (k 2))).div_const (2 * m.H)).neg using 1
        simp only [K1δδδ, K1E, zero_mul, add_zero]; field_simp; ring
      · exact hasDerivAt_const _ _
      · have hC := (hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)
        convert ((hC.mul_const (k 0)).mul_const (k 0)).div_const (2 * m.H) using 1
        simp only [K1E, zero_mul, add_zero]; field_simp
      · have hC := (hδ.sin.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)
        convert ((hC.mul_const (k 0)).mul_const (k 0)).div_const m.Td0 using 1
        simp only [K4δ, zero_mul, add_zero]; field_simp
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    have h1 := PolynomialField.fderiv_line (hJ2.differentiable one_ne_zero m.point) Λ h hd
    rw [LinearMap.toMatrix'_apply, ← h1]
    rfl
  have h2 := m.d2_mixed ha hq hH hT m.point h ((y₂ t, 0) : (Fin 3 → ℝ) × ℝ)
  rw [ForcedOrbitThird.smB3, ← hh, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, h2]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, h3 i j]
  fin_cases i <;> fin_cases j <;> simp [curvMat, point, hk1, K1δδ, K1δE, K4δδ] <;> field_simp <;>
    ring

/-- The constant part of `Re{a e^{2jνt}} y₂(t)_j`: `Re(a w̄₁ⱼ)/2`. -/
def kyC (a : ℂ) (j : Fin 3) : ℝ := (a * star (m.w1 j)).re / 2

/-- The `e^{2jνt}` amplitude of `Re{a e^{2jνt}} y₂(t)_j`: `w₀ⱼ a + ā w₂ⱼ/2`. -/
def kyF (a : ℂ) (j : Fin 3) : ℂ := (m.w0 j : ℂ) * a + star a * m.w2 j / 2

/-- The `e^{4jνt}` amplitude of `Re{a e^{2jνt}} y₂(t)_j`: `a w₁ⱼ/2`. -/
def kyS (a : ℂ) (j : Fin 3) : ℂ := a * m.w1 j / 2

/-- The `e^{6jνt}` amplitude of `Re{a e^{2jνt}} y₂(t)_j`: `a w₂ⱼ/2`. -/
def kyT (a : ℂ) (j : Fin 3) : ℂ := a * m.w2 j / 2

@[tmio M, powerlib_domain] private theorem harm_mul_y2 (a : ℂ) (j : Fin 3) (t : ℝ) :
    NormalForm.pumpRe a (2 * m.ν) t * m.y2 t j =
      m.kyC a j + NormalForm.pumpRe (m.kyF a j) (2 * m.ν) t +
        NormalForm.pumpRe (m.kyS a j) (2 * (2 * m.ν)) t +
        NormalForm.pumpRe (m.kyT a j) (3 * (2 * m.ν)) t := by
  have e : m.y2 t j = m.w0 j + NormalForm.pumpRe (m.w1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.w2 j) (2 * (2 * m.ν)) t := rfl
  have p1 := pumpRe_mul a (m.w1 j) (2 * m.ν) t
  have p2 := pumpRe_mul_two a (m.w2 j) (2 * m.ν) t
  rw [e, mul_add, mul_add, p1, p2]
  simp only [kyC, kyF, kyS, kyT, NormalForm.pumpRe, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
    Complex.div_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-- The constant part of the third-order forcing `h₃`. -/
def h3c : Fin 3 → ℝ :=
  ![0, -(m.K1δ / (2 * m.H)) * m.kyC (m.z 0) 0 -
      m.K1E / (2 * m.H) * (m.kyC (m.z 0) 2 + m.kyC (m.z 2) 0) - m.Dh / (2 * m.H) * m.w0 1,
    -(m.K4δ / m.Td0) * m.kyC (m.z 0) 0]

/-- The `e^{2jνt}` amplitude of the third-order forcing `h₃`. -/
def h3f : Fin 3 → ℂ :=
  ![0, (-(m.K1δδ / (12 * m.H))) • cube1 (m.z 0) (m.z 0) (m.z 0) +
      (-(m.K1δE / (4 * m.H))) • cube1 (m.z 0) (m.z 0) (m.z 2) +
      (-(m.K1δ / (2 * m.H))) • m.kyF (m.z 0) 0 +
      (-(m.K1E / (2 * m.H))) • (m.kyF (m.z 0) 2 + m.kyF (m.z 2) 0) +
      (-(m.Dh / (2 * m.H))) • m.w1 1,
    (-(m.K4δδ / (6 * m.Td0))) • cube1 (m.z 0) (m.z 0) (m.z 0) +
      (-(m.K4δ / m.Td0)) • m.kyF (m.z 0) 0]

/-- The `e^{4jνt}` amplitude of the third-order forcing `h₃`. -/
def h3s : Fin 3 → ℂ :=
  ![0, (-(m.K1δ / (2 * m.H))) • m.kyS (m.z 0) 0 +
      (-(m.K1E / (2 * m.H))) • (m.kyS (m.z 0) 2 + m.kyS (m.z 2) 0) +
      (-(m.Dh / (2 * m.H))) • m.w2 1,
    (-(m.K4δ / m.Td0)) • m.kyS (m.z 0) 0]

/-- The `e^{6jνt}` amplitude of the third-order forcing `h₃`. -/
def h3t : Fin 3 → ℂ :=
  ![0, (-(m.K1δδ / (12 * m.H))) • cube3 (m.z 0) (m.z 0) (m.z 0) +
      (-(m.K1δE / (4 * m.H))) • cube3 (m.z 0) (m.z 0) (m.z 2) +
      (-(m.K1δ / (2 * m.H))) • m.kyT (m.z 0) 0 +
      (-(m.K1E / (2 * m.H))) • (m.kyT (m.z 0) 2 + m.kyT (m.z 2) 0),
    (-(m.K4δδ / (6 * m.Td0))) • cube3 (m.z 0) (m.z 0) (m.z 0) +
      (-(m.K4δ / m.Td0)) • m.kyT (m.z 0) 0]

/-- **The harmonics of the third-order forcing**: `h₃(t) = h3c + Re{h3f e^{2jνt}} +
Re{h3s e^{4jνt}} + Re{h3t e^{6jνt}}`. -/
@[tmio M, powerlib_domain] theorem smH3_harmonic (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    ForcedOrbitThird.smH3 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t =
      m.h3c + harm m.h3f (2 * m.ν) t + harm m.h3s (2 * (2 * m.ν)) t +
        harm m.h3t (3 * (2 * m.ν)) t := by
  rw [m.smH3_point ha hq hH hT]
  have c1 : NormalForm.pumpRe (m.z 0) (2 * m.ν) t * NormalForm.pumpRe (m.z 0) (2 * m.ν) t *
      NormalForm.pumpRe (m.z 0) (2 * m.ν) t =
      NormalForm.pumpRe (cube1 (m.z 0) (m.z 0) (m.z 0)) (2 * m.ν) t +
        NormalForm.pumpRe (cube3 (m.z 0) (m.z 0) (m.z 0)) (3 * (2 * m.ν)) t :=
    pumpRe_mul_mul _ _ _ _ _
  have c2 : NormalForm.pumpRe (m.z 0) (2 * m.ν) t * NormalForm.pumpRe (m.z 0) (2 * m.ν) t *
      NormalForm.pumpRe (m.z 2) (2 * m.ν) t =
      NormalForm.pumpRe (cube1 (m.z 0) (m.z 0) (m.z 2)) (2 * m.ν) t +
        NormalForm.pumpRe (cube3 (m.z 0) (m.z 0) (m.z 2)) (3 * (2 * m.ν)) t :=
    pumpRe_mul_mul _ _ _ _ _
  have p00 := m.harm_mul_y2 (m.z 0) 0 t
  have p02 := m.harm_mul_y2 (m.z 0) 2 t
  have p20 := m.harm_mul_y2 (m.z 2) 0 t
  have e1 : m.y2 t 1 = m.w0 1 + NormalForm.pumpRe (m.w1 1) (2 * m.ν) t +
      NormalForm.pumpRe (m.w2 1) (2 * (2 * m.ν)) t := rfl
  have hh : ∀ (v : Fin 3 → ℂ) (ω : ℝ) (i : Fin 3), harm v ω t i = NormalForm.pumpRe (v i) ω t :=
    fun _ _ _ => rfl
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero, h3c, h3f, h3s,
      h3t, hh]
    simp [NormalForm.pumpRe]
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      h3c, h3f, h3s, h3t, hh, pumpRe_add, pumpRe_smul]
    linear_combination (-(m.K1δδ / (12 * m.H))) * c1 + (-(m.K1δE / (4 * m.H))) * c2 +
      (-(m.K1δ / (2 * m.H))) * p00 + (-(m.K1E / (2 * m.H))) * (p02 + p20) +
      (-(m.Dh / (2 * m.H))) * e1
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, h3c, h3f, h3s, h3t, hh, pumpRe_add, pumpRe_smul]
    linear_combination (-(m.K4δδ / (6 * m.Td0))) * c1 + (-(m.K4δ / m.Td0)) * p00

/-- The constant part `v₀ = −∂ₓF(q₀)⁻¹ h3c` of the third-order response. -/
def v0 : Fin 3 → ℝ := fun i => (m.res 0 (fun j => ((m.h3c j : ℝ) : ℂ)) i).re

/-- The fundamental `v₁ = (2jνI − ∂ₓF(q₀))⁻¹ h3f` of the third-order response. -/
def v1 : Fin 3 → ℂ := m.res (((2 * m.ν : ℝ) : ℂ) * I) m.h3f

/-- The second harmonic `v₂ = (4jνI − ∂ₓF(q₀))⁻¹ h3s` of the third-order response. -/
def v2 : Fin 3 → ℂ := m.res (((2 * (2 * m.ν) : ℝ) : ℂ) * I) m.h3s

/-- The third harmonic `v₃ = (6jνI − ∂ₓF(q₀))⁻¹ h3t` of the third-order response. -/
def v3 : Fin 3 → ℂ := m.res (((3 * (2 * m.ν) : ℝ) : ℂ) * I) m.h3t

/-- The third-order response
`y₃(t) = v₀ + Re{v₁ e^{2jνt}} + Re{v₂ e^{4jνt}} + Re{v₃ e^{6jνt}}`. -/
def y3 (t : ℝ) : Fin 3 → ℝ :=
  m.v0 + harm m.v1 (2 * m.ν) t + harm m.v2 (2 * (2 * m.ν)) t + harm m.v3 (3 * (2 * m.ν)) t

/-- **The third-order response by harmonic balance.** At the Hopf point, `y₃` is a
`π/ν`-periodic solution of `ẏ₃ = ∂ₓF(q₀) y₃ + h₃` (`smH3_harmonic`, `HopfThree.hopf_res`;
`p(s) = (s² + ν²)(s + σ)` vanishes at none of `0`, `2jν`, `4jν`, `6jν`); by
`orbit_at_threshold_third` it is the only one. -/
@[tmio M, powerlib_domain] theorem third_order_response (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    (∀ t, m.y3 (t + 2 * Real.pi / (2 * m.ν)) = m.y3 t) ∧
    ∀ t, HasDerivAt m.y3 (matX m.field m.point *ᵥ m.y3 t +
      ForcedOrbitThird.smH3 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t) t := by
  have hA := m.matX_point ha.ne' hq.ne' hH.ne' hT.ne'
  have hν2 : 0 < m.ν ^ 2 := by positivity
  have hc0 := m.hopfChar_ne hH hT ha hd hβ hγ hσ 0 (by simpa using hν2.ne)
  rw [Complex.ofReal_zero, zero_mul] at hc0
  have hc1 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * m.ν) (by nlinarith)
  have hc2 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * (2 * m.ν)) (by nlinarith)
  have hc3 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (3 * (2 * m.ν)) (by nlinarith)
  have k0 := HopfThree.hopf_res hc0 (fun j => ((m.h3c j : ℝ) : ℂ))
  rw [zero_smul, zero_sub] at k0
  have h₀ : matX m.field m.point *ᵥ m.v0 = -m.h3c := by
    rw [hA]
    funext i
    have hi := congrArg Complex.re (congrFun k0 i)
    simp only [Pi.neg_apply, Complex.neg_re, Complex.ofReal_re] at hi
    rw [Pi.neg_apply, ← hi]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v0, res]
  have h₁ : (((2 * m.ν : ℝ) : ℂ) * I) • m.v1 - (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ
      m.v1 = m.h3f := by rw [hA]; exact HopfThree.hopf_res hc1 _
  have h₂ : (((2 * (2 * m.ν) : ℝ) : ℂ) * I) • m.v2 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.v2 = m.h3s := by
    rw [hA]; exact HopfThree.hopf_res hc2 _
  have h₃ : (((3 * (2 * m.ν) : ℝ) : ℂ) * I) • m.v3 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.v3 = m.h3t := by
    rw [hA]; exact HopfThree.hopf_res hc3 _
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have e1 : 2 * m.ν * (t + 2 * Real.pi / (2 * m.ν)) = 2 * m.ν * t + 2 * Real.pi := by
      field_simp
    have e2 : 2 * (2 * m.ν) * (t + 2 * Real.pi / (2 * m.ν)) =
        2 * (2 * m.ν) * t + 2 * Real.pi + 2 * Real.pi := by field_simp; ring
    have e3 : 3 * (2 * m.ν) * (t + 2 * Real.pi / (2 * m.ν)) =
        3 * (2 * m.ν) * t + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by field_simp; ring
    funext i
    simp only [y3, harm, Pi.add_apply, e1, e2, e3, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have d1 := ForcedOrbit.harm_hasDerivAt h₁ t
    have d2 := ForcedOrbit.harm_hasDerivAt h₂ t
    have d3 := ForcedOrbit.harm_hasDerivAt h₃ t
    have h := (((hasDerivAt_const t m.v0).add d1).add d2).add d3
    refine h.congr_deriv ?_
    rw [m.smH3_harmonic ha.ne' hq.ne' hH.ne' hT.ne', y3, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, h₀]
    abel

/-- The harmonic amplitude of `A₃ = D_x(∂ₓF)(q₀) y₃ + B₃` built from the response amplitude `v`,
the cubic amplitudes `c₀₀₀`, `c₀₀₂` of `k₀³`, `k₀²k₂` and the product amplitudes `p₀₀`, `p₀₂`,
`p₂₀` of `k₀y₂,₀`, `k₀y₂,₂`, `k₂y₂,₀`. -/
def r3Mat (v : Fin 3 → ℂ) (c000 c002 p00 p02 p20 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
    (-(m.K1δ / (2 * m.H))) • v 0 + (-(m.K1E / (2 * m.H))) • v 2 +
      (-(m.K1δδδ / (12 * m.H))) • c000 + (m.K1E / (4 * m.H)) • c002 +
      (-(m.K1δδ / (2 * m.H))) • p00 + (-(m.K1δE / (2 * m.H))) • (p20 + p02), 0,
      (-(m.K1E / (2 * m.H))) • v 0 + (m.K1E / (12 * m.H)) • c000 +
        (-(m.K1δE / (2 * m.H))) • p00;
    (-(m.K4δ / m.Td0)) • v 0 + (m.K4δ / (6 * m.Td0)) • c000 + (-(m.K4δδ / m.Td0)) • p00, 0, 0]

/-- The constant part of `A₃ = D_x(∂ₓF)(q₀) y₃ + B₃`. -/
def R3c : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -(m.K1δ / (2 * m.H)) * m.v0 0 - m.K1E / (2 * m.H) * m.v0 2 -
      m.K1δδ / (2 * m.H) * m.kyC (m.z 0) 0 -
      m.K1δE / (2 * m.H) * (m.kyC (m.z 2) 0 + m.kyC (m.z 0) 2), 0,
      -(m.K1E / (2 * m.H)) * m.v0 0 - m.K1δE / (2 * m.H) * m.kyC (m.z 0) 0;
    -(m.K4δ / m.Td0) * m.v0 0 - m.K4δδ / m.Td0 * m.kyC (m.z 0) 0, 0, 0]

/-- The `e^{2jνt}` amplitude of `A₃`. -/
def R3f : Matrix (Fin 3) (Fin 3) ℂ :=
  m.r3Mat m.v1 (cube1 (m.z 0) (m.z 0) (m.z 0)) (cube1 (m.z 0) (m.z 0) (m.z 2))
    (m.kyF (m.z 0) 0) (m.kyF (m.z 0) 2) (m.kyF (m.z 2) 0)

/-- The `e^{4jνt}` amplitude of `A₃`. -/
def R3s : Matrix (Fin 3) (Fin 3) ℂ :=
  m.r3Mat m.v2 0 0 (m.kyS (m.z 0) 0) (m.kyS (m.z 0) 2) (m.kyS (m.z 2) 0)

/-- The `e^{6jνt}` amplitude of `A₃`. -/
def R3t : Matrix (Fin 3) (Fin 3) ℂ :=
  m.r3Mat m.v3 (cube3 (m.z 0) (m.z 0) (m.z 0)) (cube3 (m.z 0) (m.z 0) (m.z 2))
    (m.kyT (m.z 0) 0) (m.kyT (m.z 0) 2) (m.kyT (m.z 2) 0)

/-- **The harmonics of `A₃`**: `D_x(∂ₓF)(q₀) y₃ + B₃ = R3c + Re{R3f e^{2jνt}} + Re{R3s e^{4jνt}}
+ Re{R3t e^{6jνt}}` (`smDx_point`, `smB3_point`). -/
@[tmio M, powerlib_domain] theorem R3_harmonic (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    smDx m.field m.point (m.y3 t) +
        ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t =
      m.R3c + TwoToOne.modReal m.R3f (2 * m.ν) t + TwoToOne.modReal m.R3s (2 * (2 * m.ν)) t +
        TwoToOne.modReal m.R3t (3 * (2 * m.ν)) t := by
  rw [m.smDx_point ha hq hH hT, m.smB3_point ha hq hH hT]
  have c1 : NormalForm.pumpRe (m.z 0) (2 * m.ν) t * NormalForm.pumpRe (m.z 0) (2 * m.ν) t *
      NormalForm.pumpRe (m.z 0) (2 * m.ν) t =
      NormalForm.pumpRe (cube1 (m.z 0) (m.z 0) (m.z 0)) (2 * m.ν) t +
        NormalForm.pumpRe (cube3 (m.z 0) (m.z 0) (m.z 0)) (3 * (2 * m.ν)) t :=
    pumpRe_mul_mul _ _ _ _ _
  have c2 : NormalForm.pumpRe (m.z 0) (2 * m.ν) t * NormalForm.pumpRe (m.z 0) (2 * m.ν) t *
      NormalForm.pumpRe (m.z 2) (2 * m.ν) t =
      NormalForm.pumpRe (cube1 (m.z 0) (m.z 0) (m.z 2)) (2 * m.ν) t +
        NormalForm.pumpRe (cube3 (m.z 0) (m.z 0) (m.z 2)) (3 * (2 * m.ν)) t :=
    pumpRe_mul_mul _ _ _ _ _
  have p00 := m.harm_mul_y2 (m.z 0) 0 t
  have p02 := m.harm_mul_y2 (m.z 0) 2 t
  have p20 := m.harm_mul_y2 (m.z 2) 0 t
  have ey : ∀ j, m.y3 t j = m.v0 j + NormalForm.pumpRe (m.v1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.v2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.v3 j) (3 * (2 * m.ν)) t := fun _ => rfl
  have hh : ∀ (v : Fin 3 → ℂ) (ω : ℝ) (i : Fin 3), harm v ω t i = NormalForm.pumpRe (v i) ω t :=
    fun _ _ _ => rfl
  have hz : NormalForm.pumpRe 0 (2 * (2 * m.ν)) t = 0 := by simp [NormalForm.pumpRe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, TwoToOne.modReal, R3c, R3f, R3s, R3t, r3Mat, hh, ey,
      pumpRe_add, pumpRe_smul, hz]
  · simp [NormalForm.pumpRe]
  · simp [NormalForm.pumpRe]
  · simp [NormalForm.pumpRe]
  · linear_combination (-(m.K1δδδ / (12 * m.H))) * c1 + (m.K1E / (4 * m.H)) * c2 +
      (-(m.K1δδ / (2 * m.H))) * p00 + (-(m.K1δE / (2 * m.H))) * (p20 + p02)
  · simp [NormalForm.pumpRe]
  · linear_combination (m.K1E / (12 * m.H)) * c1 + (-(m.K1δE / (2 * m.H))) * p00
  · linear_combination (m.K4δ / (6 * m.Td0)) * c1 + (-(m.K4δδ / m.Td0)) * p00
  · simp [NormalForm.pumpRe]
  · simp [NormalForm.pumpRe]

/-- The harmonic data `R̂` of the remainders: grade `0` the harmonics of `A₂ = R2`
(`R2_harmonic`), grade `1` those of `A₃` (`R3_harmonic`), `|h| ≤ 3`
(`CoupledOrbitMixed.trigCoeffs`). -/
def Rh (n : ℕ) : ℤ → Matrix (Fin 3) (Fin 3) ℂ :=
  if n = 0 then CoupledOrbitMixed.trigCoeffs m.R2c m.R2f m.R2s 0
  else CoupledOrbitMixed.trigCoeffs m.R3c m.R3f m.R3s m.R3t

/-- The graded harmonic recursion of the loaded machine
(`CoupledAllOrders.physCoupledN` in its modal coordinates, `ω = 2ν`, `L = 3`). -/
def harmData : GradedHarmonic.GData (Fin 1) :=
  CoupledAllOrders.physCoupledN (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
    !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) 3 m.Rh

/-- **`Δ₃` of the loaded machine in harmonic closed form.** At the Hopf point, for `D̂ > 0` on the
threshold with `Q = 0` (the hypotheses of `orbit_at_threshold_third`): with the explicit
third-order response `y₃ = y3` (`third_order_response`) and the graded harmonic recursion
`G = harmData` of the harmonics of `A₂` and `A₃ = D_x(∂ₓF)(q₀) y₃ + B₃`,
`harmG G 0 = harmG G 1 = 0` and `Δ₃ = physThird P Q (−σ) 2ν A₀' A₁ A₂ A₃ = (π/ν)² harmG G 2`,
`harmG G 2 = det G₂ + mixedDet(G₁, G₃)` (`CoupledOrbitMixed.orbit_mixed_harmonic`,
`CoupledAllOrders.harmG_pairs`). -/
@[tmio M, powerlib_domain] theorem delta3_harmonic (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    CoupledThirdOrder.harmG m.harmData 0 = 0 ∧ CoupledThirdOrder.harmG m.harmData 1 = 0 ∧
    RemainderThird.physThird (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
        !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) m.R2
        (fun t => smDx m.field m.point (m.y3 t) +
          ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) =
      (2 * Real.pi / (2 * m.ν)) ^ 2 * CoupledThirdOrder.harmG m.harmData 2 := by
  -- the modal data of the machine (`eigen_data`, `BlockAveraging.modal_three`)
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := m.eigen_data hH hT ha hq hd hω hν hD0 hβ hγ
  obtain ⟨hQP, hPQ, hA0', hL, hR⟩ := BlockAveraging.modal_three hν.ne' hr hu hur hr3 hu3 hur3
  have hA0 : modalQ m.leftVec m.fieldLeft * matX m.field m.point *
      modalP m.rightVec m.fieldRight = fromBlocks (complexSymm 0 (2 * m.ν / 2)) 0 0
        !![-m.sigma] := by
    rw [hA0', mul_div_cancel_left₀ _ two_ne_zero]
  have hsr := ThreeStateThirdOrder.rho_one hν (neg_lt_zero.2 hσ)
  obtain ⟨hre, hnorm⟩ := m.shift_norm_sq hω.ne' hν.ne' hσ
  have hz := m.forced_response hH hT ha hq hd hν hβ hγ
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  -- the threshold `|g/2|² = |λ₁|²` from its closed form (`pump_norm_sq`, `thresholdSign_eq`)
  have hgap : ‖m.pump / 2‖ ^ 2 -
        (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) =
      (1 / m.tau ^ 2 + m.ν ^ 2) /
          (144 * m.ν ^ 6 * (m.ν ^ 2 + m.sigma ^ 2) * (4 * m.ν ^ 2 + m.sigma ^ 2)) *
        ((m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
            ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
              (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
              4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) -
          36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2) := by
    obtain ⟨-, -, hM⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
    have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by simp
    rw [norm_div, div_pow, m.pump_norm_sq hH hT ha hd hω hν hD0 hβ hγ hσ, hM, h2]
    have hν0 : m.ν ≠ 0 := hν.ne'
    have hH0 : m.H ≠ 0 := hH.ne'
    have h1 : m.ν ^ 2 + m.sigma ^ 2 ≠ 0 := by positivity
    have h3 : m.sigma ^ 2 + m.ν ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hthr : ‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by
    rw [← sub_eq_zero, hgap, hthr', sub_self, mul_zero]
  have hA1 := m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne' m.z
  have hs : (physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))).re < 0 := by
    rw [hL, hR, hre]
    have : 0 < (m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2) := by positivity
    have : 0 < m.Dh / (4 * m.H) := by positivity
    nlinarith
  have hbd : ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))‖ ^ 2 =
      ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ
        star (physRight (modalP m.rightVec m.fieldRight))) / 2‖ ^ 2 := by
    rw [hL, hR, hnorm, hA1]
    exact hthr.symm
  have hΔ := (m.orbit_at_threshold_third hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ).1
  -- the remainders as trigonometric polynomials of degree `3` in `2νt`
  have hm0 : ∀ t, TwoToOne.modReal (0 : Matrix (Fin 3) (Fin 3) ℂ) (3 * (2 * m.ν)) t = 0 :=
    fun t => by ext i j; simp [TwoToOne.modReal, NormalForm.pumpRe]
  have hR2e : m.R2 = fun t => m.R2c + TwoToOne.modReal m.R2f (2 * m.ν) t +
      TwoToOne.modReal m.R2s (2 * (2 * m.ν)) t +
      TwoToOne.modReal (0 : Matrix (Fin 3) (Fin 3) ℂ) (3 * (2 * m.ν)) t := by
    funext t; rw [hm0, add_zero, m.R2_harmonic]
  have hR3e : (fun t => smDx m.field m.point (m.y3 t) +
      ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) = fun t =>
        m.R3c + TwoToOne.modReal m.R3f (2 * m.ν) t + TwoToOne.modReal m.R3s (2 * (2 * m.ν)) t +
          TwoToOne.modReal m.R3t (3 * (2 * m.ν)) t :=
    funext (m.R3_harmonic ha.ne' hq.ne' hH.ne' hT.ne')
  have hR2c : Continuous m.R2 := by
    rw [hR2e]
    exact ((continuous_const.add (TwoToOne.continuous_modReal _ _)).add
      (TwoToOne.continuous_modReal _ _)).add (TwoToOne.continuous_modReal _ _)
  have hR3c : Continuous (fun t => smDx m.field m.point (m.y3 t) +
      ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) := by
    rw [hR3e]
    exact ((continuous_const.add (TwoToOne.continuous_modReal _ _)).add
      (TwoToOne.continuous_modReal _ _)).add (TwoToOne.continuous_modReal _ _)
  have hR2h : ∀ t, (m.R2 t).map (algebraMap ℝ ℂ) = ∑ h ∈ BlockAllOrdersHarmonic.hR 3,
      Complex.exp (I * (h : ℂ) * ((2 * m.ν : ℝ) : ℂ) * (t : ℂ)) • m.Rh 0 h := fun t => by
    rw [hR2e, CoupledOrbitMixed.trig_three]
    rfl
  have hR3h : ∀ t, (smDx m.field m.point (m.y3 t) +
      ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ BlockAllOrdersHarmonic.hR 3,
        Complex.exp (I * (h : ℂ) * ((2 * m.ν : ℝ) : ℂ) * (t : ℂ)) • m.Rh 1 h := fun t => by
    rw [congrFun hR3e t, CoupledOrbitMixed.trig_three]
    rfl
  obtain ⟨h0, hM, h3⟩ := CoupledOrbitMixed.orbit_mixed_harmonic hω2 hPQ hQP _ hA0 m.shiftMatrix
    (smA1 m.field m.point m.Vh m.z) hsr (by norm_num) hR2c hR3c hR2h hR3h hs hbd
  have hT0 : 2 * Real.pi / (2 * m.ν) ≠ 0 := by positivity
  have h1 : CoupledThirdOrder.harmG m.harmData 1 = 0 := by
    rw [hΔ] at hM
    exact (mul_eq_zero.mp hM.symm).resolve_left hT0
  exact ⟨h0, h1, h3 h1⟩

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
