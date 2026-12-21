import theorem.ParametricResonance.PolynomialFieldJets
import theorem.ParametricResonance.CoupledOrbitMixed

/-! # The fourth-order data of a smooth forced orbit

`ForcedOrbitThird.smH3` and `ForcedOrbitThird.smB3` are the third-order forcing and the
third-order part of the Jacobian along the forced orbit of a smooth field `F(x, w)` (equilibrium
`F(x₀, w₀) = 0`, drive `w₀ + εV̂ cos ωt`, state perturbation `εA₀'`); with them the variational
matrix along the orbit is `A + εA₁ + ε²A₂ + ε³A₃ + O(ε⁴)`. The coefficient `κ₃` of the critical
exponent needs the next order. This file gives the fourth-order data, in the first-order
displacement `k(t) = (Re{z e^{jωt}}, V̂ cos ωt)` (`ForcedOrbitSecond.smK`) and the state responses
`k₂ = (y₂(t), 0)`, `k₃ = (y₃(t), 0)`:
* the fourth-order forcing (`smH4`)
  `h₄ = ¹⁄₂₄ D⁴F(q₀)[k, k, k, k] + ½ D³F(q₀)[k, k, k₂] + D²F(q₀)[k, k₃] + ½ D²F(q₀)[k₂, k₂] +
  A₀'y₃`,
  the order-`ε⁴` term of `F(q₀ + εk + ε²k₂ + ε³k₃) + εA₀'(εy₁ + ε²y₂ + ε³y₃)` beyond the linear part
  (the derivatives of an analytic field are symmetric); `y₄` is its periodic response
  `ẏ₄ = ∂ₓF(q₀) y₄ + h₄`;
* the fourth-order part of the Jacobian (`smB4`)
  `B₄ = ¹⁄₂₄ D⁴(∂ₓF)(q₀)[k, k, k, k] + ½ D³(∂ₓF)(q₀)[k, k, k₂] + D²(∂ₓF)(q₀)[k, k₃] +
  ½ D²(∂ₓF)(q₀)[k₂, k₂]`, so that `A₄ = D_x(∂ₓF)(q₀) y₄ + B₄`;
* for a field whose input direction `∂_wF` is the same at every point (`fderiv3_of_input_const`,
  `fderiv4_of_input_const`): `D³F(q)[a, b, c] = D²(∂ₓF)(q)[a, b] c_x` and
  `D⁴F(q)[a, b, d, c] = D³(∂ₓF)(q)[a, b, d] c_x` at every point, so that the derivatives of `F`
  in `h₄` are those of `∂ₓF` (the higher-order versions of
  `PolynomialField.fderiv2_of_input_const`);
* the harmonic form of a real trigonometric polynomial of degree `4` (`trigCoeffs4`,
  `trig_four`), the form in which `CoupledAllOrders.coupled_kappa` takes the remainder grades
  (the degree-`4` version of `CoupledOrbitMixed.trig_three`).

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`), any base point `q₀`, any first-order response `z`
  and any responses `y₂`, `y₃`; the input-constant derivatives for `C⁵` fields with
  `∂_wF(q) = b` at every point.
* Only the data: the expansion of the forced orbit and of its variational matrix to order `ε⁴`
  with these data (the fourth-order analogue of `ForcedOrbitThird.smooth_h3_bound`,
  `ForcedOrbitThird.smooth_B3_bound`, and with it the identification `R₂ = A₄` of the third
  coefficient of the variational series through `JacobianApprox.jacobian_coeff_approx`) is not
  proved here.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/SmoothForcedOrbitAllOrders.lean` (Scope:
"`κₖ` for `k ≥ 3` is not reduced to closed form here"); `ForcedOrbitThird.smH3`,
`ForcedOrbitThird.smB3`, `PolynomialField.fderiv2_of_input_const`,
`PolynomialField.toMatrix_fderiv_jacX`, `PolynomialField.fderiv_line`,
`CoupledOrbitMixed.trig_three`; fourth-order perturbation of a forced periodic orbit
(Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 4–5).

Results.
* `smH4`, `smB4`, `continuous_smH4`, `smH4_periodic`, `continuous_smB4` — the fourth-order data.
* `fderiv3_of_input_const`, `fderiv4_of_input_const` — the third and fourth derivatives of a
  field with a constant input direction through those of `∂ₓF`.
* `trigCoeffs4`, `trig_four` — the harmonic form of a real trigonometric polynomial of degree `4`.

Corrections.
None: an extension (the fourth-order data after `ForcedOrbitThird.smH3`,
`ForcedOrbitThird.smB3`).

Family and connection conclusions.
None: data and derivatives of smooth periodically forced ODEs; no family membership is stated.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitFourth

set_option maxSynthPendingDepth 3

open Complex Matrix
open ForcedOrbit (jacX smDx smM1 continuous_toMatrix)
open ForcedOrbitSecond (smK continuous_smK smK_periodic)
open BlockAllOrdersHarmonic (hR)

section Data

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The fourth-order forcing along the third-order orbit:
`h₄(t) = ¹⁄₂₄ D⁴F(q₀)[k, k, k, k] + ½ D³F(q₀)[k, k, k₂] + D²F(q₀)[k, k₃] + ½ D²F(q₀)[k₂, k₂] +
A₀' y₃(t)`, `k = smK z V̂ ω t`, `k₂ = (y₂(t), 0)`, `k₃ = (y₃(t), 0)`. -/
def smH4 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ y₃ : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 (smK z Vh ω t) (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t) (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    fderiv ℝ (fderiv ℝ F) q0 (smK z Vh ω t) ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) + A0' *ᵥ y₃ t

/-- The fourth-order part of the Jacobian along the third-order orbit:
`B₄(t) = ¹⁄₂₄ D⁴(∂ₓF)(q₀)[k, k, k, k] + ½ D³(∂ₓF)(q₀)[k, k, k₂] + D²(∂ₓF)(q₀)[k, k₃] +
½ D²(∂ₓF)(q₀)[k₂, k₂]`. -/
def smB4 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (z : X → ℂ)
    (y₂ y₃ : ℝ → X → ℝ) (t : ℝ) : Matrix X X ℝ :=
  LinearMap.toMatrix' (((1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0
      (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t) (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    fderiv ℝ (fderiv ℝ (jacX F)) q0 (smK z Vh ω t) ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (jacX F)) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :
      (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem continuous_smH4 (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ) (z : X → ℂ) {y₂ y₃ : ℝ → X → ℝ}
    (hy₂ : Continuous y₂) (hy₃ : Continuous y₃) : Continuous (smH4 F q0 Vh ω A0' z y₂ y₃) := by
  have hk := continuous_smK z Vh ω
  have hk₂ : Continuous fun t => ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₂.prodMk continuous_const
  have hk₃ : Continuous fun t => ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₃.prodMk continuous_const
  have h1 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) :=
    (((((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0).continuous.comp hk).clm_apply
      hk).clm_apply hk).clm_apply hk)
  have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t)
      (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0).continuous.comp hk).clm_apply hk).clm_apply hk₂)
  have h3 : Continuous fun t => fderiv ℝ (fderiv ℝ F) q0 (smK z Vh ω t)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hk).clm_apply hk₃
  have h4 : Continuous fun t => fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hk₂).clm_apply hk₂
  have h5 : Continuous fun t => A0' *ᵥ y₃ t := continuous_const.matrix_mulVec hy₃
  exact ((((h1.const_smul (1 / 24 : ℝ)).add (h2.const_smul (1 / 2 : ℝ))).add h3).add
    (h4.const_smul (1 / 2 : ℝ))).add h5

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem smH4_periodic (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh : ℝ) {ω : ℝ} (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (z : X → ℂ)
    {y₂ y₃ : ℝ → X → ℝ} (hy₂ : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (hy₃ : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t) (t : ℝ) :
    smH4 F q0 Vh ω A0' z y₂ y₃ (t + 2 * Real.pi / ω) = smH4 F q0 Vh ω A0' z y₂ y₃ t := by
  rw [smH4, smH4, smK_periodic z Vh hω, hy₂, hy₃]

@[tmio T, powerlib_foundation] theorem continuous_smB4 (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (z : X → ℂ) {y₂ y₃ : ℝ → X → ℝ} (hy₂ : Continuous y₂)
    (hy₃ : Continuous y₃) : Continuous (smB4 F q0 Vh ω z y₂ y₃) := by
  have hk := continuous_smK z Vh ω
  have hk₂ : Continuous fun t => ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₂.prodMk continuous_const
  have hk₃ : Continuous fun t => ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₃.prodMk continuous_const
  have h1 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0
      (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) :=
    (((((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0).continuous.comp hk).clm_apply
      hk).clm_apply hk).clm_apply hk)
  have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t)
      (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0).continuous.comp hk).clm_apply
      hk).clm_apply hk₂)
  have h3 : Continuous fun t => fderiv ℝ (fderiv ℝ (jacX F)) q0 (smK z Vh ω t)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ (jacX F)) q0).continuous.comp hk).clm_apply hk₃
  have h4 : Continuous fun t => fderiv ℝ (fderiv ℝ (jacX F)) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ (jacX F)) q0).continuous.comp hk₂).clm_apply hk₂
  exact continuous_toMatrix.comp ((((h1.const_smul (1 / 24 : ℝ)).add
    (h2.const_smul (1 / 2 : ℝ))).add h3).add (h4.const_smul (1 / 2 : ℝ)))

/-- **The third derivative of a field with a constant input direction.** If `F` is `C⁵` and
`∂_wF(q) = b` at every point, then `D³F(q)[a, b', c] = D²(∂ₓF)(q)[a, b'] c_x` at every point
(`PolynomialField.fderiv2_of_input_const` at every point, differentiated along `a`). -/
@[tmio T, powerlib_foundation] theorem fderiv3_of_input_const {F : (X → ℝ) × ℝ → X → ℝ}
    (hF : ContDiff ℝ 5 F) {b : X → ℝ} (hb : ∀ q, fderiv ℝ F q (0, 1) = b)
    (q a b' c : (X → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q a b' c =
      fderiv ℝ (fderiv ℝ (jacX F)) q a b' c.1 := by
  have hJ : ContDiff ℝ 4 (jacX F) := (hF.fderiv_right (m := 4) (by norm_num)).clm_comp
    contDiff_const
  have h2 : ∀ q' a' c' : (X → ℝ) × ℝ, fderiv ℝ (fderiv ℝ F) q' a' c' =
      fderiv ℝ (jacX F) q' a' c'.1 := fun q' a' c' => by
    rw [PolynomialField.fderiv2_of_input_const (hF.of_le (by norm_num)).contDiffAt hb a' c',
      ← PolynomialField.toMatrix_fderiv_jacX, LinearMap.toMatrix'_mulVec]
    rfl
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 4) (by norm_num)).fderiv_right (by norm_num)
  have hdJ : ContDiff ℝ 1 (fderiv ℝ (jacX F)) := hJ.fderiv_right (by norm_num)
  set Λ' : ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] (X → ℝ) :=
    (ContinuousLinearMap.apply ℝ (X → ℝ) c.1).comp
      (ContinuousLinearMap.apply ℝ ((X → ℝ) →L[ℝ] (X → ℝ)) b') with hΛ'
  have hl : HasDerivAt (fun s : ℝ => q + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  have hd := (Λ'.hasFDerivAt.comp q
    ((hdJ.differentiable one_ne_zero) q).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine PolynomialField.fderiv_line ((hd2.differentiable one_ne_zero) q)
    ((ContinuousLinearMap.apply ℝ (X → ℝ) c).comp
      (ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ)) b')) a ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, h2]
  exact hd

/-- **The fourth derivative of a field with a constant input direction.** If `F` is `C⁵` and
`∂_wF(q) = b` at every point, then `D⁴F(q)[a, b', d, c] = D³(∂ₓF)(q)[a, b', d] c_x` at every
point (`fderiv3_of_input_const` at every point, differentiated along `a`). -/
@[tmio T, powerlib_foundation] theorem fderiv4_of_input_const {F : (X → ℝ) × ℝ → X → ℝ}
    (hF : ContDiff ℝ 5 F) {b : X → ℝ} (hb : ∀ q, fderiv ℝ F q (0, 1) = b)
    (q a b' d c : (X → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q a b' d c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q a b' d c.1 := by
  have hJ : ContDiff ℝ 4 (jacX F) := (hF.fderiv_right (m := 4) (by norm_num)).clm_comp
    contDiff_const
  have hd3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) :=
    ((hF.fderiv_right (m := 4) (by norm_num)).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (by norm_num)
  have hd2J : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (jacX F))) :=
    (hJ.fderiv_right (m := 3) (by norm_num)).fderiv_right (by norm_num)
  set Λ' : ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] (X → ℝ) :=
    (ContinuousLinearMap.apply ℝ (X → ℝ) c.1).comp
      ((ContinuousLinearMap.apply ℝ ((X → ℝ) →L[ℝ] (X → ℝ)) d).comp
        (ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) b')) with hΛ'
  have hl : HasDerivAt (fun s : ℝ => q + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  have hd := (Λ'.hasFDerivAt.comp q
    ((hd2J.differentiable one_ne_zero) q).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine PolynomialField.fderiv_line ((hd3.differentiable one_ne_zero) q)
    ((ContinuousLinearMap.apply ℝ (X → ℝ) c).comp
      ((ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ)) d).comp
        (ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ)) b'))) a ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, fderiv3_of_input_const hF hb]
  exact hd

end Data

/-! ## Real trigonometric polynomials of degree `4` -/

section Trig

variable {X : Type*}

/-- The harmonic coefficients `R̂_h` (`|h| ≤ 4`) of `c + Re{A e^{jωt}} + Re{B e^{2jωt}} +
Re{C e^{3jωt}} + Re{D e^{4jωt}}`: `R̂₀ = c`, `R̂_{±n}` the half amplitudes and their conjugates. -/
def trigCoeffs4 (c : Matrix X X ℝ) (A B C D : Matrix X X ℂ) (h : ℤ) : Matrix X X ℂ :=
  if h = 0 then c.map (algebraMap ℝ ℂ) else
  if h = 1 then (1 / 2 : ℂ) • A else if h = -1 then (1 / 2 : ℂ) • A.map star else
  if h = 2 then (1 / 2 : ℂ) • B else if h = -2 then (1 / 2 : ℂ) • B.map star else
  if h = 3 then (1 / 2 : ℂ) • C else if h = -3 then (1 / 2 : ℂ) • C.map star else
  if h = 4 then (1 / 2 : ℂ) • D else if h = -4 then (1 / 2 : ℂ) • D.map star else 0

/-- **A real trigonometric polynomial of degree `4` in `ωt` in the harmonic form of
`CoupledAllOrders.coupled_kappa`**: `c + Re{A e^{jωt}} + Re{B e^{2jωt}} + Re{C e^{3jωt}} +
Re{D e^{4jωt}} = ∑_{|h| ≤ 4} e^{jhωt} R̂_h` with `R̂ = trigCoeffs4 c A B C D`. -/
@[tmio T, powerlib_foundation] theorem trig_four (c : Matrix X X ℝ) (A B C D : Matrix X X ℂ)
    (ω t : ℝ) :
    (c + TwoToOne.modReal A ω t + TwoToOne.modReal B (2 * ω) t +
        TwoToOne.modReal C (3 * ω) t + TwoToOne.modReal D (4 * ω) t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR 4, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • trigCoeffs4 c A B C D h := by
  have hS : hR 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  have he : ∀ h : ℤ, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) =
      ((Real.cos (h * (ω * t)) : ℝ) : ℂ) + ((Real.sin (h * (ω * t)) : ℝ) : ℂ) * I := fun h => by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1; push_cast; ring
  have e2 : 2 * ω * t = 2 * (ω * t) := by ring
  have e3 : 3 * ω * t = 3 * (ω * t) := by ring
  have e4 : 4 * ω * t = 4 * (ω * t) := by ring
  rw [hS]
  ext i j
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, he, TwoToOne.modReal, NormalForm.pumpRe, e2, e3, e4, trigCoeffs4,
    Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, neg_mul, zero_mul, one_mul,
    Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg, ite_true, ite_false]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.coe_algebraMap,
      neg_mul, smul_eq_mul,
      Complex.normSq_ofNat] <;>
    ring_nf

end Trig

end powerlib.ParametricResonance.ForcedOrbitFourth
