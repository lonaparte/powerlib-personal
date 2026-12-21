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
* the harmonics of the products of degree `4` that make up `h₄` and `B₄` along a harmonic
  first-order displacement (`quart_harm`, `kky_harm`, `ku_harm`, `yy_harm`, through the Laurent
  form `pumpRe_laurent`);
* the harmonic form of a real trigonometric polynomial of degree `4` (`trigCoeffs4`,
  `trig_four`), the form in which `CoupledAllOrders.coupled_kappa` takes the remainder grades
  (the degree-`4` version of `CoupledOrbitMixed.trig_three`).

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`), any base point `q₀`, any first-order response `z`
  and any responses `y₂`, `y₃`; the input-constant derivatives for `C⁵` fields with
  `∂_wF(q) = b` at every point.
* Only the data: the expansion of the forced orbit and of its variational matrix to order `ε⁴`
  with these data (the fourth-order analogue of `ForcedOrbitThird.smooth_h3_bound`,
  `ForcedOrbitThird.smooth_B3_bound`) and with it the identification `R₂ = A₄` of the third
  coefficient of the variational series are in
  `theorem/ParametricResonance/SmoothForcedOrbitFourthBounds.lean`
  (`ForcedOrbitFourth.smooth_h4_bound`, `ForcedOrbitFourth.smooth_B4_bound`,
  `ForcedOrbitFourth.jacobian_coeff_four`).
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
* `pumpRe_laurent`, `pumpRe_laurent_four` — `Re{c e^{jkωt}}` as a Laurent polynomial in
  `e^{jωt}`.
* `tsum5`, `tsum5_add`, `tsum5_smul`, `tsum5_three` — real trigonometric polynomials of
  degree `4` by their one-sided amplitudes.
* `quartAmp`, `kkyAmp`, `kuAmp`, `yyAmp`, `quart_harm`, `kky_harm`, `ku_harm`, `yy_harm` — the
  harmonics of the products `k³k'`, `kk'y`, `ku`, `yy'` of harmonics `k`, `k'` of `ωt` and
  trigonometric polynomials `y`, `y'` of degree `2`, `u` of degree `3` (the products in
  `smH4` and `smB4` along a harmonic first-order displacement).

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

/-! ### Products of harmonics up to degree `4` -/

section Products

/-- **`Re{c e^{jkωt}}` as a Laurent polynomial in `E = e^{jωt}`**:
`Re{c e^{jkωt}} = (c Eᵏ + c̄ E⁻ᵏ)/2`. -/
@[tmio T, powerlib_foundation] theorem pumpRe_laurent (c : ℂ) (k : ℕ) (ω t : ℝ) :
    ((NormalForm.pumpRe c (k * ω) t : ℝ) : ℂ) =
      (c * Complex.exp ((ω * t : ℝ) * I) ^ k +
        star c * (Complex.exp ((ω * t : ℝ) * I) ^ k)⁻¹) / 2 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  have hs : star c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  simp only [NormalForm.pumpRe, hs]
  generalize c.re = x at hc
  generalize c.im = y at hc
  subst hc
  push_cast
  rw [Complex.cos, Complex.sin]
  have e1 : (k : ℂ) * ((ω : ℂ) * t * I) = k * ω * t * I := by ring
  have e2 : -((k : ℂ) * ω * t) * I = -(k * ω * t * I) := by ring
  rw [e1, e2]
  ring

/-- `pumpRe_laurent` at the harmonics `1, 2, 3, 4`. -/
@[tmio T, powerlib_foundation] theorem pumpRe_laurent_four (c : ℂ) (ω t : ℝ) :
    ((NormalForm.pumpRe c ω t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) + star c * (exp ((ω * t : ℝ) * I))⁻¹) / 2 ∧
    ((NormalForm.pumpRe c (2 * ω) t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) ^ 2 + star c * (exp ((ω * t : ℝ) * I) ^ 2)⁻¹) / 2 ∧
    ((NormalForm.pumpRe c (3 * ω) t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) ^ 3 + star c * (exp ((ω * t : ℝ) * I) ^ 3)⁻¹) / 2 ∧
    ((NormalForm.pumpRe c (4 * ω) t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) ^ 4 + star c * (exp ((ω * t : ℝ) * I) ^ 4)⁻¹) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using pumpRe_laurent c 1 ω t
  · simpa using pumpRe_laurent c 2 ω t
  · simpa using pumpRe_laurent c 3 ω t
  · simpa using pumpRe_laurent c 4 ω t

/-- The real trigonometric polynomial of degree `4` with one-sided amplitudes `A`:
`Re A₀ + Re{A₁ e^{jωt}} + Re{A₂ e^{2jωt}} + Re{A₃ e^{3jωt}} + Re{A₄ e^{4jωt}}`. -/
def tsum5 (A : Fin 5 → ℂ) (ω t : ℝ) : ℝ :=
  (A 0).re + NormalForm.pumpRe (A 1) ω t + NormalForm.pumpRe (A 2) (2 * ω) t +
    NormalForm.pumpRe (A 3) (3 * ω) t + NormalForm.pumpRe (A 4) (4 * ω) t

/-- `tsum5` is additive in the amplitudes. -/
@[tmio T, powerlib_foundation] theorem tsum5_add (A B : Fin 5 → ℂ) (ω t : ℝ) :
    tsum5 (A + B) ω t = tsum5 A ω t + tsum5 B ω t := by
  simp only [tsum5, NormalForm.pumpRe, Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

/-- `tsum5` is homogeneous under real scalars. -/
@[tmio T, powerlib_foundation] theorem tsum5_smul (r : ℝ) (A : Fin 5 → ℂ) (ω t : ℝ) :
    tsum5 (r • A) ω t = r * tsum5 A ω t := by
  simp only [tsum5, NormalForm.pumpRe, Pi.smul_apply, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

/-- A trigonometric polynomial of degree `3` in the form `tsum5`. -/
@[tmio T, powerlib_foundation] theorem tsum5_three (r : ℝ) (c₁ c₂ c₃ : ℂ) (ω t : ℝ) :
    tsum5 ![(r : ℂ), c₁, c₂, c₃, 0] ω t = r + NormalForm.pumpRe c₁ ω t +
      NormalForm.pumpRe c₂ (2 * ω) t + NormalForm.pumpRe c₃ (3 * ω) t := by
  simp [tsum5, NormalForm.pumpRe]

/-- The amplitudes of `Re{a e^{jωt}}³ Re{b e^{jωt}}`. -/
def quartAmp (a b : ℂ) : Fin 5 → ℂ :=
  ![3 / 16 * (a ^ (2 : ℕ) * star a * star b + a * star a ^ (2 : ℕ) * b), 0,
    (a ^ (3 : ℕ) * star b + 3 * a ^ (2 : ℕ) * star a * b) / 8, 0, a ^ (3 : ℕ) * b / 8]

/-- The amplitudes of `Re{a e^{jωt}} Re{b e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}})`. -/
def kkyAmp (a b : ℂ) (r : ℝ) (c₁ c₂ : ℂ) : Fin 5 → ℂ :=
  ![r * (a * star b + star a * b) / 4 + (a * b * star c₂ + star a * star b * c₂) / 8,
    (a * b * star c₁ + a * star b * c₁ + star a * b * c₁) / 4,
    r * a * b / 2 + (a * star b + star a * b) * c₂ / 4, a * b * c₁ / 4, a * b * c₂ / 4]

/-- The amplitudes of
`Re{a e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}} + Re{c₃ e^{3jωt}})`. -/
def kuAmp (a : ℂ) (r : ℝ) (c₁ c₂ c₃ : ℂ) : Fin 5 → ℂ :=
  ![(a * star c₁ + star a * c₁) / 4, r * a + star a * c₂ / 2, (a * c₁ + star a * c₃) / 2,
    a * c₂ / 2, a * c₃ / 2]

/-- The amplitudes of
`(r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}}) (s + Re{d₁ e^{jωt}} + Re{d₂ e^{2jωt}})`. -/
def yyAmp (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ : ℂ) : Fin 5 → ℂ :=
  ![r * s + (c₁ * star d₁ + star c₁ * d₁ + c₂ * star d₂ + star c₂ * d₂) / 4,
    c₁ * s + d₁ * r + (star c₁ * d₂ + c₂ * star d₁) / 2, c₂ * s + d₂ * r + c₁ * d₁ / 2,
    (c₁ * d₂ + c₂ * d₁) / 2, c₂ * d₂ / 2]

/-- **The harmonics of `Re{a e^{jωt}}³ Re{b e^{jωt}}`** (`quartAmp`). -/
@[tmio T, powerlib_foundation] theorem quart_harm (a b : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t ^ 3 * NormalForm.pumpRe b ω t = tsum5 (quartAmp a b) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, quartAmp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_pow, map_ofNat, map_zero,
    Complex.conj_conj]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} Re{b e^{jωt}} y(t)`** for `y` of degree `2` (`kkyAmp`). -/
@[tmio T, powerlib_foundation] theorem kky_harm (a b : ℂ) (r : ℝ) (c₁ c₂ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b ω t *
        (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) =
      tsum5 (kkyAmp a b r c₁ c₂) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, kkyAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} u(t)`** for `u` of degree `3` (`kuAmp`). -/
@[tmio T, powerlib_foundation] theorem ku_harm (a : ℂ) (r : ℝ) (c₁ c₂ c₃ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t +
        NormalForm.pumpRe c₃ (3 * ω) t) = tsum5 (kuAmp a r c₁ c₂ c₃) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, kuAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `y(t) y'(t)`** for `y`, `y'` of degree `2` (`yyAmp`). -/
@[tmio T, powerlib_foundation] theorem yy_harm (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ : ℂ)
    (ω t : ℝ) :
    (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) *
        (s + NormalForm.pumpRe d₁ ω t + NormalForm.pumpRe d₂ (2 * ω) t) =
      tsum5 (yyAmp r c₁ c₂ s d₁ d₂) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, yyAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

end Products

end powerlib.ParametricResonance.ForcedOrbitFourth
