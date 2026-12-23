import theorem.ParametricResonance.SmoothForcedOrbitFourth

/-! # The fifth-order data of a smooth forced orbit

`ForcedOrbitFourth.smH4` and `ForcedOrbitFourth.smB4` are the fourth-order forcing and the
fourth-order part of the Jacobian along the forced orbit of a smooth field `F(x, w)` (equilibrium
`F(x₀, w₀) = 0`, drive `w₀ + εV̂ cos ωt`, state perturbation `εA₀'`); with them the variational
matrix along the orbit is `A + εA₁ + ε²A₂ + ε³A₃ + ε⁴A₄ + O(ε⁵)`. The coefficient `κ₄` of the
critical exponent needs the next order. This file gives the fifth-order data, in the first-order
displacement `k(t) = (Re{z e^{jωt}}, V̂ cos ωt)` (`ForcedOrbitSecond.smK`) and the state responses
`k₂ = (y₂(t), 0)`, `k₃ = (y₃(t), 0)`, `k₄ = (y₄(t), 0)`:
* the fifth-order forcing (`smH5`)
  `h₅ = ¹⁄₁₂₀ D⁵F(q₀)[k, k, k, k, k] + ⅙ D⁴F(q₀)[k, k, k, k₂] + ½ D³F(q₀)[k, k, k₃] +
  ½ D³F(q₀)[k, k₂, k₂] + D²F(q₀)[k, k₄] + ½ D²F(q₀)[k₂, k₃] + ½ D²F(q₀)[k₃, k₂] + A₀'y₄`,
  the order-`ε⁵` term of `F(q₀ + εk + ε²k₂ + ε³k₃ + ε⁴k₄) + εA₀'(εy₁ + … + ε⁴y₄)` beyond the
  linear part, with the arguments in the order of the split Taylor expansion (no symmetry of the
  derivatives is used); `y₅` is its periodic response `ẏ₅ = ∂ₓF(q₀) y₅ + h₅`;
* the fifth-order part of the Jacobian (`smB5`), the same expression with `∂ₓF` in place of `F`
  and without `A₀'y₄`, so that `A₅ = D_x(∂ₓF)(q₀) y₅ + B₅`;
* for a field whose input direction `∂_wF` is the same at every point (`fderiv5_of_input_const`):
  `D⁵F(q)[a, b, d, e, c] = D⁴(∂ₓF)(q)[a, b, d, e] c_x` at every point (the next order of
  `ForcedOrbitFourth.fderiv4_of_input_const`);
* real trigonometric polynomials of degree `5` by their one-sided amplitudes (`tsum6`) and the
  harmonics of the products of degree `5` that make up `h₅` and `B₅` along a harmonic
  first-order displacement (`quint_harm`, `kkky_harm`, `kku_harm`, `kyy_harm`, `kv_harm`,
  `yu_harm`, through the Laurent form `ForcedOrbitFourth.pumpRe_laurent`);
* the harmonic form of a real trigonometric polynomial of degree `5` (`trigCoeffs5`,
  `trig_five`), the form in which `CoupledAllOrders.coupled_kappa` takes the remainder grades.

Scope.
* Generic: `F : ℝ^X × ℝ → ℝ^X` (finite `X`), any base point `q₀`, any first-order response `z`
  and any responses `y₂`, `y₃`, `y₄`; the input-constant derivative for `C⁶` fields with
  `∂_wF(q) = b` at every point.
* Only the data: the expansion of the forced orbit and of its variational matrix to order `ε⁵`
  and the identification `R₃ = A₅` of the fourth coefficient of the variational series are in
  `theorem/ParametricResonance/SmoothForcedOrbitFifthBounds.lean`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/SmoothForcedOrbitFourthBounds.lean` (Scope:
"`R₃` and higher are not identified here (they need the fifth-order data)");
`ForcedOrbitFourth.smH4`, `ForcedOrbitFourth.smB4`, `ForcedOrbitFourth.fderiv4_of_input_const`,
`ForcedOrbitFourth.trig_four`, `ForcedOrbitFourth.pumpRe_laurent`, `PolynomialField.fderiv_line`;
fifth-order perturbation of a forced periodic orbit (Nayfeh–Mook, *Nonlinear Oscillations*,
Ch. 4–5).

Results.
* `smH5`, `smB5`, `continuous_smH5`, `smH5_periodic`, `continuous_smB5` — the fifth-order data.
* `fderiv5_of_input_const` — the fifth derivative of a field with a constant input direction
  through the fourth derivative of `∂ₓF`.
* `trigCoeffs5`, `trig_five` — the harmonic form of a real trigonometric polynomial of degree `5`.
* `tsum6`, `tsum6_add`, `tsum6_smul`, `pad6`, `tsum6_pad` — real trigonometric polynomials of
  degree `5` by their one-sided amplitudes.
* `quintAmp`, `kkkyAmp`, `kkuAmp`, `kyyAmp`, `kvAmp`, `yuAmp`, `quint_harm`, `kkky_harm`,
  `kku_harm`, `kyy_harm`, `kv_harm`, `yu_harm` — the harmonics of the products `k⁴k'`, `kk'k''y`,
  `kk'u`, `kyy'`, `kv`, `yu` of harmonics `k`, `k'`, `k''` of `ωt` and trigonometric
  polynomials `y`, `y'` of degree `2`, `u` of degree `3`, `v` of degree `4`.

Corrections.
None: an extension (the fifth-order data after `ForcedOrbitFourth.smH4`,
`ForcedOrbitFourth.smB4`).

Family and connection conclusions.
None: data and derivatives of smooth periodically forced ODEs; no family membership is stated.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbitFifth

set_option maxSynthPendingDepth 4

open Complex Matrix
open ForcedOrbit (jacX smDx smM1 continuous_toMatrix)
open ForcedOrbitSecond (smK continuous_smK smK_periodic)
open BlockAllOrdersHarmonic (hR)
open ForcedOrbitFourth (tsum5 pumpRe_laurent pumpRe_laurent_four)

section Data

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The fifth-order forcing along the fourth-order orbit:
`h₅(t) = ¹⁄₁₂₀ D⁵F(q₀)[k⁵] + ⅙ D⁴F(q₀)[k, k, k, k₂] + ½ D³F(q₀)[k, k, k₃] +
½ D³F(q₀)[k, k₂, k₂] + D²F(q₀)[k, k₄] + ½ D²F(q₀)[k₂, k₃] + ½ D²F(q₀)[k₃, k₂] + A₀' y₄(t)`,
`k = smK z V̂ ω t`, `kᵢ = (yᵢ(t), 0)`. -/
def smH5 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ y₃ y₄ : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  (1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)))) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) +
    (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 (smK z Vh ω t) (smK z Vh ω t)
      (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t) (smK z Vh ω t)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    fderiv ℝ (fderiv ℝ F) q0 (smK z Vh ω t) ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) + A0' *ᵥ y₄ t

/-- The fifth-order part of the Jacobian along the fourth-order orbit: `smH5` with `∂ₓF` in place
of `F` and without the term `A₀' y₄`. -/
def smB5 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (z : X → ℂ)
    (y₂ y₃ y₄ : ℝ → X → ℝ) (t : ℝ) : Matrix X X ℝ :=
  LinearMap.toMatrix' (((1 / 120 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ
      (jacX F))))) q0 (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t)
      (smK z Vh ω t) +
    (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t) (smK z Vh ω t)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    fderiv ℝ (fderiv ℝ (jacX F)) q0 (smK z Vh ω t) ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (jacX F)) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (jacX F)) q0 ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :
      (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem continuous_smH5 (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ) (z : X → ℂ) {y₂ y₃ y₄ : ℝ → X → ℝ}
    (hy₂ : Continuous y₂) (hy₃ : Continuous y₃) (hy₄ : Continuous y₄) :
    Continuous (smH5 F q0 Vh ω A0' z y₂ y₃ y₄) := by
  have hk := continuous_smK z Vh ω
  have hk₂ : Continuous fun t => ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₂.prodMk continuous_const
  have hk₃ : Continuous fun t => ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₃.prodMk continuous_const
  have hk₄ : Continuous fun t => ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₄.prodMk continuous_const
  have h1 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)))) q0
      (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) :=
    ((((((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)))) q0).continuous.comp
      hk).clm_apply hk).clm_apply hk).clm_apply hk).clm_apply hk)
  have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0 (smK z Vh ω t)
      (smK z Vh ω t) (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    (((((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) q0).continuous.comp hk).clm_apply
      hk).clm_apply hk).clm_apply hk₂)
  have h3 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t)
      (smK z Vh ω t) ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0).continuous.comp hk).clm_apply hk).clm_apply hk₃)
  have h4 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0 (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q0).continuous.comp hk).clm_apply hk₂).clm_apply hk₂)
  have h5 : Continuous fun t => fderiv ℝ (fderiv ℝ F) q0 (smK z Vh ω t)
      ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hk).clm_apply hk₄
  have h6 : Continuous fun t => fderiv ℝ (fderiv ℝ F) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hk₂).clm_apply hk₃
  have h7 : Continuous fun t => fderiv ℝ (fderiv ℝ F) q0 ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hk₃).clm_apply hk₂
  have h8 : Continuous fun t => A0' *ᵥ y₄ t := continuous_const.matrix_mulVec hy₄
  exact (((((((h1.const_smul (1 / 120 : ℝ)).add (h2.const_smul (1 / 6 : ℝ))).add
    (h3.const_smul (1 / 2 : ℝ))).add (h4.const_smul (1 / 2 : ℝ))).add h5).add
    (h6.const_smul (1 / 2 : ℝ))).add (h7.const_smul (1 / 2 : ℝ))).add h8

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem smH5_periodic (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh : ℝ) {ω : ℝ} (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (z : X → ℂ)
    {y₂ y₃ y₄ : ℝ → X → ℝ} (hy₂ : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (hy₃ : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t) (hy₄ : ∀ t, y₄ (t + 2 * Real.pi / ω) = y₄ t)
    (t : ℝ) :
    smH5 F q0 Vh ω A0' z y₂ y₃ y₄ (t + 2 * Real.pi / ω) = smH5 F q0 Vh ω A0' z y₂ y₃ y₄ t := by
  rw [smH5, smH5, smK_periodic z Vh hω, hy₂, hy₃, hy₄]

@[tmio T, powerlib_foundation] theorem continuous_smB5 (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (z : X → ℂ) {y₂ y₃ y₄ : ℝ → X → ℝ} (hy₂ : Continuous y₂)
    (hy₃ : Continuous y₃) (hy₄ : Continuous y₄) : Continuous (smB5 F q0 Vh ω z y₂ y₃ y₄) := by
  have hk := continuous_smK z Vh ω
  have hk₂ : Continuous fun t => ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₂.prodMk continuous_const
  have hk₃ : Continuous fun t => ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₃.prodMk continuous_const
  have hk₄ : Continuous fun t => ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) := hy₄.prodMk continuous_const
  have h1 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))))
      q0 (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) :=
    ((((((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))))) q0).continuous.comp
      hk).clm_apply hk).clm_apply hk).clm_apply hk).clm_apply hk)
  have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0
      (smK z Vh ω t) (smK z Vh ω t) (smK z Vh ω t) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    (((((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q0).continuous.comp hk).clm_apply
      hk).clm_apply hk).clm_apply hk₂)
  have h3 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t)
      (smK z Vh ω t) ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0).continuous.comp hk).clm_apply
      hk).clm_apply hk₃)
  have h4 : Continuous fun t => fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0 (smK z Vh ω t)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((((fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F))) q0).continuous.comp hk).clm_apply
      hk₂).clm_apply hk₂)
  have h5 : Continuous fun t => fderiv ℝ (fderiv ℝ (jacX F)) q0 (smK z Vh ω t)
      ((y₄ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ (jacX F)) q0).continuous.comp hk).clm_apply hk₄
  have h6 : Continuous fun t => fderiv ℝ (fderiv ℝ (jacX F)) q0 ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ (jacX F)) q0).continuous.comp hk₂).clm_apply hk₃
  have h7 : Continuous fun t => fderiv ℝ (fderiv ℝ (jacX F)) q0 ((y₃ t, (0 : ℝ)) : (X → ℝ) × ℝ)
      ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ) :=
    ((fderiv ℝ (fderiv ℝ (jacX F)) q0).continuous.comp hk₃).clm_apply hk₂
  exact continuous_toMatrix.comp (((((((h1.const_smul (1 / 120 : ℝ)).add
    (h2.const_smul (1 / 6 : ℝ))).add (h3.const_smul (1 / 2 : ℝ))).add
    (h4.const_smul (1 / 2 : ℝ))).add h5).add (h6.const_smul (1 / 2 : ℝ))).add
    (h7.const_smul (1 / 2 : ℝ)))

/-- **The fifth derivative of a field with a constant input direction.** If `F` is `C⁶` and
`∂_wF(q) = b` at every point, then `D⁵F(q)[a, b', d, e, c] = D⁴(∂ₓF)(q)[a, b', d, e] c_x` at every
point (`ForcedOrbitFourth.fderiv4_of_input_const` at every point, differentiated along `a`). -/
@[tmio T, powerlib_foundation] theorem fderiv5_of_input_const {F : (X → ℝ) × ℝ → X → ℝ}
    (hF : ContDiff ℝ 6 F) {b : X → ℝ} (hb : ∀ q, fderiv ℝ F q (0, 1) = b)
    (q a b' d e c : (X → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)))) q a b' d e c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) q a b' d e c.1 := by
  have hJ : ContDiff ℝ 5 (jacX F) := (hF.fderiv_right (m := 5) (by norm_num)).clm_comp
    contDiff_const
  have hd4 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)))) :=
    (((hF.fderiv_right (m := 5) (by norm_num)).fderiv_right (m := 4) (by norm_num)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (by norm_num)
  have hd3J : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX F)))) :=
    ((hJ.fderiv_right (m := 4) (by norm_num)).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (by norm_num)
  set Λ' : ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ]
      (X → ℝ) :=
    (ContinuousLinearMap.apply ℝ (X → ℝ) c.1).comp
      ((ContinuousLinearMap.apply ℝ ((X → ℝ) →L[ℝ] (X → ℝ)) e).comp
        ((ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) d).comp
          (ContinuousLinearMap.apply ℝ
            ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) b'))) with hΛ'
  have hl : HasDerivAt (fun s : ℝ => q + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  have hd := (Λ'.hasFDerivAt.comp q
    ((hd3J.differentiable one_ne_zero) q).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine PolynomialField.fderiv_line ((hd4.differentiable one_ne_zero) q)
    ((ContinuousLinearMap.apply ℝ (X → ℝ) c).comp
      ((ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ)) e).comp
        ((ContinuousLinearMap.apply ℝ ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ)) d).comp
          (ContinuousLinearMap.apply ℝ
            ((X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ) × ℝ →L[ℝ] (X → ℝ)) b')))) a ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply,
    ForcedOrbitFourth.fderiv4_of_input_const (hF.of_le (by norm_num)) hb]
  exact hd

end Data

/-! ## Real trigonometric polynomials of degree `5` -/

section Trig

variable {X : Type*}

/-- The harmonic coefficients `R̂_h` (`|h| ≤ 5`) of `c + ∑_{n=1}^{5} Re{Aₙ e^{jnωt}}`:
`R̂₀ = c`, `R̂_{±n}` the half amplitudes and their conjugates. -/
def trigCoeffs5 (c : Matrix X X ℝ) (A B C D E : Matrix X X ℂ) (h : ℤ) : Matrix X X ℂ :=
  if h = 0 then c.map (algebraMap ℝ ℂ) else
  if h = 1 then (1 / 2 : ℂ) • A else if h = -1 then (1 / 2 : ℂ) • A.map star else
  if h = 2 then (1 / 2 : ℂ) • B else if h = -2 then (1 / 2 : ℂ) • B.map star else
  if h = 3 then (1 / 2 : ℂ) • C else if h = -3 then (1 / 2 : ℂ) • C.map star else
  if h = 4 then (1 / 2 : ℂ) • D else if h = -4 then (1 / 2 : ℂ) • D.map star else
  if h = 5 then (1 / 2 : ℂ) • E else if h = -5 then (1 / 2 : ℂ) • E.map star else 0

/-- **A real trigonometric polynomial of degree `5` in `ωt` in the harmonic form of
`CoupledAllOrders.coupled_kappa`**: `c + ∑_{n=1}^{5} Re{Aₙ e^{jnωt}} = ∑_{|h| ≤ 5} e^{jhωt} R̂_h`
with `R̂ = trigCoeffs5 c A₁ … A₅`. -/
@[tmio T, powerlib_foundation] theorem trig_five (c : Matrix X X ℝ) (A B C D E : Matrix X X ℂ)
    (ω t : ℝ) :
    (c + TwoToOne.modReal A ω t + TwoToOne.modReal B (2 * ω) t +
        TwoToOne.modReal C (3 * ω) t + TwoToOne.modReal D (4 * ω) t +
        TwoToOne.modReal E (5 * ω) t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR 5, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • trigCoeffs5 c A B C D E h := by
  have hS : hR 5 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by decide
  have he : ∀ h : ℤ, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) =
      ((Real.cos (h * (ω * t)) : ℝ) : ℂ) + ((Real.sin (h * (ω * t)) : ℝ) : ℂ) * I := fun h => by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1; push_cast; ring
  have e2 : 2 * ω * t = 2 * (ω * t) := by ring
  have e3 : 3 * ω * t = 3 * (ω * t) := by ring
  have e4 : 4 * ω * t = 4 * (ω * t) := by ring
  have e5 : 5 * ω * t = 5 * (ω * t) := by ring
  rw [hS]
  ext i j
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, he, TwoToOne.modReal, NormalForm.pumpRe, e2, e3, e4, e5, trigCoeffs5,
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

/-! ### Products of harmonics up to degree `5` -/

section Products

/-- The real trigonometric polynomial of degree `5` with one-sided amplitudes `A`:
`Re A₀ + ∑_{n=1}^{5} Re{Aₙ e^{jnωt}}`. -/
def tsum6 (A : Fin 6 → ℂ) (ω t : ℝ) : ℝ :=
  (A 0).re + NormalForm.pumpRe (A 1) ω t + NormalForm.pumpRe (A 2) (2 * ω) t +
    NormalForm.pumpRe (A 3) (3 * ω) t + NormalForm.pumpRe (A 4) (4 * ω) t +
    NormalForm.pumpRe (A 5) (5 * ω) t

/-- `tsum6` is additive in the amplitudes. -/
@[tmio T, powerlib_foundation] theorem tsum6_add (A B : Fin 6 → ℂ) (ω t : ℝ) :
    tsum6 (A + B) ω t = tsum6 A ω t + tsum6 B ω t := by
  simp only [tsum6, NormalForm.pumpRe, Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

/-- `tsum6` is homogeneous under real scalars. -/
@[tmio T, powerlib_foundation] theorem tsum6_smul (r : ℝ) (A : Fin 6 → ℂ) (ω t : ℝ) :
    tsum6 (r • A) ω t = r * tsum6 A ω t := by
  simp only [tsum6, NormalForm.pumpRe, Pi.smul_apply, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

/-- The amplitudes of degree `4` padded to degree `5`. -/
def pad6 (A : Fin 5 → ℂ) : Fin 6 → ℂ := ![A 0, A 1, A 2, A 3, A 4, 0]

/-- A trigonometric polynomial of degree `4` in the form `tsum6`. -/
@[tmio T, powerlib_foundation] theorem tsum6_pad (A : Fin 5 → ℂ) (ω t : ℝ) :
    tsum6 (pad6 A) ω t = tsum5 A ω t := by
  simp [tsum6, tsum5, pad6, NormalForm.pumpRe]

/-- The amplitudes of `Re{a e^{jωt}}⁴ Re{b e^{jωt}}`. -/
def quintAmp (a b : ℂ) : Fin 6 → ℂ :=
  ![0, (2 * a ^ (3 : ℕ) * star a * star b + 3 * a ^ (2 : ℕ) * star a ^ (2 : ℕ) * b) / 8, 0,
    (a ^ (4 : ℕ) * star b + 4 * a ^ (3 : ℕ) * star a * b) / 16, 0, a ^ (4 : ℕ) * b / 16]

/-- The amplitudes of
`Re{a e^{jωt}} Re{b e^{jωt}} Re{c e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}})`. -/
def kkkyAmp (a b c : ℂ) (r : ℝ) (c₁ c₂ : ℂ) : Fin 6 → ℂ :=
  ![(a * b * star c * star c₁ + a * c * star b * star c₁ + a * c₁ * star b * star c +
      b * c * star a * star c₁ + b * c₁ * star a * star c + c * c₁ * star a * star b) / 16,
    (a * b * c * star c₂ + 2 * r * (a * b * star c + a * c * star b + b * c * star a) +
      a * c₂ * star b * star c + b * c₂ * star a * star c + c * c₂ * star a * star b) / 8,
    (a * b * c * star c₁ + a * b * c₁ * star c + a * c * c₁ * star b +
      b * c * c₁ * star a) / 8,
    (2 * r * a * b * c + a * b * c₂ * star c + a * c * c₂ * star b + b * c * c₂ * star a) / 8,
    a * b * c * c₁ / 8, a * b * c * c₂ / 8]

/-- The amplitudes of
`Re{a e^{jωt}} Re{b e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}} + Re{c₃ e^{3jωt}})`. -/
def kkuAmp (a b : ℂ) (r : ℝ) (c₁ c₂ c₃ : ℂ) : Fin 6 → ℂ :=
  ![(a * b * star c₂ + 2 * r * (a * star b + star a * b) + star a * star b * c₂) / 8,
    (a * b * star c₁ + a * star b * c₁ + star a * b * c₁ + star a * star b * c₃) / 4,
    (2 * r * a * b + a * star b * c₂ + star a * b * c₂) / 4,
    (a * b * c₁ + a * star b * c₃ + star a * b * c₃) / 4, a * b * c₂ / 4, a * b * c₃ / 4]

/-- The amplitudes of `Re{a e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}})
(s + Re{d₁ e^{jωt}} + Re{d₂ e^{2jωt}})`. -/
def kyyAmp (a : ℂ) (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ : ℂ) : Fin 6 → ℂ :=
  ![(a * c₁ * star d₂ + a * d₁ * star c₂ + 2 * r * a * star d₁ + 2 * s * a * star c₁ +
      2 * s * star a * c₁ + star a * c₂ * star d₁ + 2 * r * star a * d₁ +
      star a * star c₁ * d₂) / 8,
    (a * c₁ * star d₁ + a * c₂ * star d₂ + a * star c₁ * d₁ + a * star c₂ * d₂ +
      4 * r * s * a + star a * c₁ * d₁ + 2 * s * star a * c₂ + 2 * r * star a * d₂) / 4,
    (2 * s * a * c₁ + a * c₂ * star d₁ + 2 * r * a * d₁ + a * star c₁ * d₂ +
      star a * c₁ * d₂ + star a * c₂ * d₁) / 4,
    (a * c₁ * d₁ + 2 * s * a * c₂ + 2 * r * a * d₂ + star a * c₂ * d₂) / 4,
    (a * c₁ * d₂ + a * c₂ * d₁) / 4, a * c₂ * d₂ / 4]

/-- The amplitudes of `Re{a e^{jωt}} (r + ∑_{n=1}^{4} Re{cₙ e^{jnωt}})`. -/
def kvAmp (a : ℂ) (r : ℝ) (c₁ c₂ c₃ c₄ : ℂ) : Fin 6 → ℂ :=
  ![(a * star c₁ + star a * c₁) / 4, (2 * r * a + star a * c₂) / 2, (a * c₁ + star a * c₃) / 2,
    (a * c₂ + star a * c₄) / 2, a * c₃ / 2, a * c₄ / 2]

/-- The amplitudes of `(r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}})
(s + Re{d₁ e^{jωt}} + Re{d₂ e^{2jωt}} + Re{d₃ e^{3jωt}})`. -/
def yuAmp (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ d₃ : ℂ) : Fin 6 → ℂ :=
  ![(c₁ * star d₁ + c₂ * star d₂ + star c₁ * d₁ + star c₂ * d₂ + 4 * r * s) / 4,
    (2 * s * c₁ + c₂ * star d₁ + 2 * r * d₁ + star c₁ * d₂ + star c₂ * d₃) / 2,
    (c₁ * d₁ + 2 * s * c₂ + 2 * r * d₂ + star c₁ * d₃) / 2,
    (c₁ * d₂ + c₂ * d₁ + 2 * r * d₃) / 2, (c₁ * d₃ + c₂ * d₂) / 2, c₂ * d₃ / 2]

/-- `ForcedOrbitFourth.pumpRe_laurent` at the harmonic `5`. -/
@[tmio T, powerlib_foundation] private theorem pumpRe_laurent_five (c : ℂ) (ω t : ℝ) :
    ((NormalForm.pumpRe c (5 * ω) t : ℝ) : ℂ) =
      (c * exp ((ω * t : ℝ) * I) ^ 5 + star c * (exp ((ω * t : ℝ) * I) ^ 5)⁻¹) / 2 := by
  simpa using pumpRe_laurent c 5 ω t

/-- **The harmonics of `Re{a e^{jωt}}⁴ Re{b e^{jωt}}`** (`quintAmp`). -/
@[tmio T, powerlib_foundation] theorem quint_harm (a b : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t ^ 4 * NormalForm.pumpRe b ω t = tsum6 (quintAmp a b) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  have l5 := fun c => pumpRe_laurent_five c ω t
  simp only [tsum6, quintAmp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.re_eq_add_conj, l1, l2, l3, l4, l5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_pow,
    map_ofNat, map_zero, Complex.conj_conj]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} Re{b e^{jωt}} Re{c e^{jωt}} y(t)`** for `y` of degree `2`
(`kkkyAmp`). -/
@[tmio T, powerlib_foundation] theorem kkky_harm (a b c : ℂ) (r : ℝ) (c₁ c₂ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b ω t * NormalForm.pumpRe c ω t *
        (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) =
      tsum6 (kkkyAmp a b c r c₁ c₂) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  have l5 := fun c => pumpRe_laurent_five c ω t
  simp only [tsum6, kkkyAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, l5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} Re{b e^{jωt}} u(t)`** for `u` of degree `3` (`kkuAmp`). -/
@[tmio T, powerlib_foundation] theorem kku_harm (a b : ℂ) (r : ℝ) (c₁ c₂ c₃ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b ω t *
        (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t +
          NormalForm.pumpRe c₃ (3 * ω) t) = tsum6 (kkuAmp a b r c₁ c₂ c₃) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  have l5 := fun c => pumpRe_laurent_five c ω t
  simp only [tsum6, kkuAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, l5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} y(t) y'(t)`** for `y`, `y'` of degree `2` (`kyyAmp`). -/
@[tmio T, powerlib_foundation] theorem kyy_harm (a : ℂ) (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ)
    (d₁ d₂ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t *
        (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) *
        (s + NormalForm.pumpRe d₁ ω t + NormalForm.pumpRe d₂ (2 * ω) t) =
      tsum6 (kyyAmp a r c₁ c₂ s d₁ d₂) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  have l5 := fun c => pumpRe_laurent_five c ω t
  simp only [tsum6, kyyAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, l5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} v(t)`** for `v` of degree `4` (`kvAmp`). -/
@[tmio T, powerlib_foundation] theorem kv_harm (a : ℂ) (r : ℝ) (c₁ c₂ c₃ c₄ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t +
        NormalForm.pumpRe c₃ (3 * ω) t + NormalForm.pumpRe c₄ (4 * ω) t) =
      tsum6 (kvAmp a r c₁ c₂ c₃ c₄) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  have l5 := fun c => pumpRe_laurent_five c ω t
  simp only [tsum6, kvAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, l5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `y(t) u(t)`** for `y` of degree `2` and `u` of degree `3` (`yuAmp`). -/
@[tmio T, powerlib_foundation] theorem yu_harm (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ d₃ : ℂ)
    (ω t : ℝ) :
    (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) *
        (s + NormalForm.pumpRe d₁ ω t + NormalForm.pumpRe d₂ (2 * ω) t +
          NormalForm.pumpRe d₃ (3 * ω) t) =
      tsum6 (yuAmp r c₁ c₂ s d₁ d₂ d₃) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  have l5 := fun c => pumpRe_laurent_five c ω t
  simp only [tsum6, yuAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, l5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

end Products

end powerlib.ParametricResonance.ForcedOrbitFifth
