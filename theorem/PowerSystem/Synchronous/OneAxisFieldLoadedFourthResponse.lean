import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedFourth

/-! # The loaded one-axis machine: the fourth-order response and the harmonics of `A₄`

`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedFourth.lean` gives the fourth-order forcing
`h₄` and the fourth-order part `B₄` of the Jacobian of the pumped loaded one-axis machine in
closed form (`Loaded.smH4_point`, `Loaded.smB4_point`). This file carries them through harmonic
balance at the Hopf point, with the pump at `ω = 2ν`, `k = Re{z e^{2jνt}}`, the second-order
response `y₂ = w₀ + Re{w₁ e^{2jνt}} + Re{w₂ e^{4jνt}}` (`Loaded.y2`) and the third-order
response `y₃ = v₀ + Re{v₁ e^{2jνt}} + Re{v₂ e^{4jνt}} + Re{v₃ e^{6jνt}}` (`Loaded.y3`):
* the harmonics of `h₄` (`smH4_harmonic`): `h₄(t) = Re ĥ₀ + ∑_{n=1}^{4} Re{ĥₙ e^{2jnνt}}`
  with `ĥₙ = h4 n`, a linear combination, with the machine constants, of the harmonic
  amplitudes of the products `k₀⁴`, `k₀³k₂` (`ForcedOrbitFourth.quartAmp`), `k₀²y₀`, `k₀k₂y₀`,
  `k₀²y₂` (`ForcedOrbitFourth.kkyAmp`), `k₀u₀`, `k₂u₀`, `k₀u₂` (`ForcedOrbitFourth.kuAmp`,
  `u = y₃`), `y₀²`, `y₀y₂` (`ForcedOrbitFourth.yyAmp`) and of `y₃,₁`;
* the fourth-order response (`fourth_order_response`): `y₄ = u₀ + ∑_{n=1}^{4} Re{uₙ e^{2jnνt}}`
  with `u₀ = −∂ₓF(q₀)⁻¹ Re ĥ₀`, `uₙ = (2jnνI − ∂ₓF(q₀))⁻¹ ĥₙ` is a `π/ν`-periodic solution of
  `ẏ₄ = ∂ₓF(q₀) y₄ + h₄`; its harmonics reach `8ν`;
* the harmonics of `A₄ = D_x(∂ₓF)(q₀) y₄ + B₄` (`R4_harmonic`):
  `A₄(t) = R4c + ∑_{n=1}^{4} Re{R̂ₙ e^{2jnνt}}`, `R̂ₙ = r4Mat n`, whose only nonzero entries
  `(1,0)`, `(1,2)`, `(2,0)` are the combinations `r4amp10`, `r4amp12`, `r4amp20` of the same
  product amplitudes and of the amplitudes of `y₄`.

Scope.
* The loaded one-axis machine at its Hopf point (the hypotheses of `Loaded.third_order_response`
  for the response; `X'_d + X_e ≠ 0`, `X_q + X_e ≠ 0`, `H ≠ 0`, `T'_{d0} ≠ 0` for the harmonics).
* The amplitudes are definitions in the machine data, not one expanded rational expression.

Source: `Loaded.smH4_point`, `Loaded.smB4_point`, `Loaded.smDx_point`, `Loaded.third_order_response`
(the construction of `y₄` is that of `y₃`); `ForcedOrbitFourth.quart_harm`,
`ForcedOrbitFourth.kky_harm`, `ForcedOrbitFourth.ku_harm`, `ForcedOrbitFourth.yy_harm`,
`HopfThree.hopf_res`, `ForcedOrbit.harm_hasDerivAt`; harmonic balance (Nayfeh–Mook,
*Nonlinear Oscillations*, Ch. 4).

Results.
* `Loaded.h4amp1`, `Loaded.h4amp2`, `Loaded.h4`, `Loaded.h4c` — the harmonics of `h₄`.
* `Loaded.smH4_harmonic` — `h₄` as a trigonometric polynomial of degree `4` in `2νt`.
* `Loaded.u0`, …, `Loaded.u4`, `Loaded.y4`, `Loaded.uamp`, `Loaded.tsum5_uamp` — the
  fourth-order response and its amplitudes.
* `Loaded.fourth_order_response` — `y₄` is a periodic solution of the fourth-order equation.
* `Loaded.r4amp10`, `Loaded.r4amp12`, `Loaded.r4amp20`, `Loaded.r4Mat`, `Loaded.R4c` — the
  harmonics of `A₄`.
* `Loaded.R4_harmonic` — `A₄` as a trigonometric polynomial of degree `4` in `2νt`.

Corrections.
None: an extension (the fourth-order harmonic balance of `OneAxisFieldLoaded`).

Family and connection conclusions.
None: harmonic balance of the machine field; no family membership is stated.
-/

noncomputable section

set_option maxSynthPendingDepth 3
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smDx harm jacX matX)
open powerlib.ParametricResonance.ForcedOrbitFourth (tsum5 tsum5_add tsum5_smul tsum5_three
  quartAmp kkyAmp kuAmp yyAmp quart_harm kky_harm ku_harm yy_harm)

namespace Loaded

variable (m : Loaded)

/-! ### The harmonics of `h₄` -/

/-- The amplitudes of `(h₄)₁` (`smH4_point`): the products `k₀⁴`, `k₀³k₂`, `k₀²y₀`, `k₀k₂y₀`,
`k₀²y₂`, `k₀u₀`, `k₂u₀`, `k₀u₂`, `y₀²`, `y₀y₂` and `u₁` with their coefficients. -/
def h4amp1 : Fin 5 → ℂ :=
  (-(m.K1δδδ / (48 * m.H))) • quartAmp (m.z 0) (m.z 0) +
    (m.K1E / (12 * m.H)) • quartAmp (m.z 0) (m.z 2) +
    (-(m.K1δδ / (4 * m.H))) • kkyAmp (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K1δE / (2 * m.H))) • kkyAmp (m.z 0) (m.z 2) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K1δE / (4 * m.H))) • kkyAmp (m.z 0) (m.z 0) (m.w0 2) (m.w1 2) (m.w2 2) +
    (-(m.K1δ / (2 * m.H))) • kuAmp (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1E / (2 * m.H))) • kuAmp (m.z 2) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1E / (2 * m.H))) • kuAmp (m.z 0) (m.v0 2) (m.v1 2) (m.v2 2) (m.v3 2) +
    (-(m.K1δ / (4 * m.H))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K1E / (2 * m.H))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 2) (m.w1 2) (m.w2 2) +
    (-(m.Dh / (2 * m.H))) • ![((m.v0 1 : ℝ) : ℂ), m.v1 1, m.v2 1, m.v3 1, 0]

/-- The amplitudes of `(h₄)₂` (`smH4_point`). -/
def h4amp2 : Fin 5 → ℂ :=
  (m.K4δ / (24 * m.Td0)) • quartAmp (m.z 0) (m.z 0) +
    (-(m.K4δδ / (2 * m.Td0))) • kkyAmp (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K4δ / m.Td0)) • kuAmp (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K4δ / (2 * m.Td0))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0) (m.w2 0)

/-- The `e^{2jnνt}` amplitude `ĥₙ` of the fourth-order forcing (`n ≥ 1`; `Re ĥ₀` is its mean). -/
def h4 (n : Fin 5) : Fin 3 → ℂ := ![0, m.h4amp1 n, m.h4amp2 n]

/-- The constant part `Re ĥ₀` of the fourth-order forcing. -/
def h4c : Fin 3 → ℝ := fun i => (m.h4 0 i).re

/-- **The harmonics of the fourth-order forcing**: `h₄(t) = h4c + ∑_{n=1}^{4} Re{ĥₙ e^{2jnνt}}`
(`smH4_point`, `ForcedOrbitFourth.quart_harm`, `ForcedOrbitFourth.kky_harm`,
`ForcedOrbitFourth.ku_harm`, `ForcedOrbitFourth.yy_harm`). -/
@[tmio M, powerlib_domain] theorem smH4_harmonic (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    ForcedOrbitFourth.smH4 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 m.y3 t =
      m.h4c + harm (m.h4 1) (2 * m.ν) t + harm (m.h4 2) (2 * (2 * m.ν)) t +
        harm (m.h4 3) (3 * (2 * m.ν)) t + harm (m.h4 4) (4 * (2 * m.ν)) t := by
  rw [m.smH4_point ha hq hH hT]
  have hk : ∀ i, harm m.z (2 * m.ν) t i = NormalForm.pumpRe (m.z i) (2 * m.ν) t := fun _ => rfl
  have hy : ∀ j, m.y2 t j = m.w0 j + NormalForm.pumpRe (m.w1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.w2 j) (2 * (2 * m.ν)) t := fun _ => rfl
  have hu : ∀ j, m.y3 t j = m.v0 j + NormalForm.pumpRe (m.v1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.v2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.v3 j) (3 * (2 * m.ν)) t := fun _ => rfl
  funext i
  fin_cases i
  · simp [h4c, h4, harm]
  · refine (?_ : _ = tsum5 m.h4amp1 (2 * m.ν) t).trans rfl
    simp only [h4amp1, tsum5_add, tsum5_smul, ← quart_harm, ← kky_harm, ← ku_harm, ← yy_harm,
      tsum5_three]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hk, hy, hu]
    ring
  · refine (?_ : _ = tsum5 m.h4amp2 (2 * m.ν) t).trans rfl
    simp only [h4amp2, tsum5_add, tsum5_smul, ← quart_harm, ← kky_harm, ← ku_harm, ← yy_harm]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hk, hy, hu]
    ring

/-! ### The fourth-order response -/

/-- The constant part `u₀ = −∂ₓF(q₀)⁻¹ h4c` of the fourth-order response. -/
def u0 : Fin 3 → ℝ := fun i => (m.res 0 (fun j => ((m.h4c j : ℝ) : ℂ)) i).re

/-- The fundamental `u₁ = (2jνI − ∂ₓF(q₀))⁻¹ ĥ₁` of the fourth-order response. -/
def u1 : Fin 3 → ℂ := m.res (((2 * m.ν : ℝ) : ℂ) * I) (m.h4 1)

/-- The second harmonic `u₂ = (4jνI − ∂ₓF(q₀))⁻¹ ĥ₂` of the fourth-order response. -/
def u2 : Fin 3 → ℂ := m.res (((2 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h4 2)

/-- The third harmonic `u₃ = (6jνI − ∂ₓF(q₀))⁻¹ ĥ₃` of the fourth-order response. -/
def u3 : Fin 3 → ℂ := m.res (((3 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h4 3)

/-- The fourth harmonic `u₄ = (8jνI − ∂ₓF(q₀))⁻¹ ĥ₄` of the fourth-order response. -/
def u4 : Fin 3 → ℂ := m.res (((4 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h4 4)

/-- The fourth-order response `y₄(t) = u₀ + ∑_{n=1}^{4} Re{uₙ e^{2jnνt}}`. -/
def y4 (t : ℝ) : Fin 3 → ℝ :=
  m.u0 + harm m.u1 (2 * m.ν) t + harm m.u2 (2 * (2 * m.ν)) t + harm m.u3 (3 * (2 * m.ν)) t +
    harm m.u4 (4 * (2 * m.ν)) t

/-- The amplitudes of the component `j` of `y₄`. -/
def uamp (j : Fin 3) : Fin 5 → ℂ := ![((m.u0 j : ℝ) : ℂ), m.u1 j, m.u2 j, m.u3 j, m.u4 j]

/-- The component `j` of `y₄` from its amplitudes `uamp j`. -/
@[tmio M, powerlib_domain] theorem tsum5_uamp (j : Fin 3) (t : ℝ) :
    tsum5 (m.uamp j) (2 * m.ν) t = m.y4 t j := by
  simp only [tsum5, uamp, y4, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.ofReal_re]
  rfl

/-- **The fourth-order response by harmonic balance.** At the Hopf point, `y₄` is a
`π/ν`-periodic solution of `ẏ₄ = ∂ₓF(q₀) y₄ + h₄` (`smH4_harmonic`, `HopfThree.hopf_res`;
`p(s) = (s² + ν²)(s + σ)` vanishes at none of `0`, `2jν`, `4jν`, `6jν`, `8jν`). -/
@[tmio M, powerlib_domain] theorem fourth_order_response (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    (∀ t, m.y4 (t + 2 * Real.pi / (2 * m.ν)) = m.y4 t) ∧
    ∀ t, HasDerivAt m.y4 (matX m.field m.point *ᵥ m.y4 t +
      ForcedOrbitFourth.smH4 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 m.y3 t) t := by
  have hA := m.matX_point ha.ne' hq.ne' hH.ne' hT.ne'
  have hν2 : 0 < m.ν ^ 2 := by positivity
  have hc0 := m.hopfChar_ne hH hT ha hd hβ hγ hσ 0 (by simpa using hν2.ne)
  rw [Complex.ofReal_zero, zero_mul] at hc0
  have hc1 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * m.ν) (by nlinarith)
  have hc2 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * (2 * m.ν)) (by nlinarith)
  have hc3 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (3 * (2 * m.ν)) (by nlinarith)
  have hc4 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (4 * (2 * m.ν)) (by nlinarith)
  have k0 := HopfThree.hopf_res hc0 (fun j => ((m.h4c j : ℝ) : ℂ))
  rw [zero_smul, zero_sub] at k0
  have h₀ : matX m.field m.point *ᵥ m.u0 = -m.h4c := by
    rw [hA]
    funext i
    have hi := congrArg Complex.re (congrFun k0 i)
    simp only [Pi.neg_apply, Complex.neg_re, Complex.ofReal_re] at hi
    rw [Pi.neg_apply, ← hi]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u0, res]
  have h₁ : (((2 * m.ν : ℝ) : ℂ) * I) • m.u1 - (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ
      m.u1 = m.h4 1 := by rw [hA]; exact HopfThree.hopf_res hc1 _
  have h₂ : (((2 * (2 * m.ν) : ℝ) : ℂ) * I) • m.u2 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.u2 = m.h4 2 := by
    rw [hA]; exact HopfThree.hopf_res hc2 _
  have h₃ : (((3 * (2 * m.ν) : ℝ) : ℂ) * I) • m.u3 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.u3 = m.h4 3 := by
    rw [hA]; exact HopfThree.hopf_res hc3 _
  have h₄ : (((4 * (2 * m.ν) : ℝ) : ℂ) * I) • m.u4 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.u4 = m.h4 4 := by
    rw [hA]; exact HopfThree.hopf_res hc4 _
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have e1 : 2 * m.ν * (t + 2 * Real.pi / (2 * m.ν)) = 2 * m.ν * t + 2 * Real.pi := by
      field_simp
    have e2 : 2 * (2 * m.ν) * (t + 2 * Real.pi / (2 * m.ν)) =
        2 * (2 * m.ν) * t + 2 * Real.pi + 2 * Real.pi := by field_simp; ring
    have e3 : 3 * (2 * m.ν) * (t + 2 * Real.pi / (2 * m.ν)) =
        3 * (2 * m.ν) * t + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by field_simp; ring
    have e4 : 4 * (2 * m.ν) * (t + 2 * Real.pi / (2 * m.ν)) =
        4 * (2 * m.ν) * t + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by
      field_simp; ring
    funext i
    simp only [y4, harm, Pi.add_apply, e1, e2, e3, e4, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have d1 := ForcedOrbit.harm_hasDerivAt h₁ t
    have d2 := ForcedOrbit.harm_hasDerivAt h₂ t
    have d3 := ForcedOrbit.harm_hasDerivAt h₃ t
    have d4 := ForcedOrbit.harm_hasDerivAt h₄ t
    have h := ((((hasDerivAt_const t m.u0).add d1).add d2).add d3).add d4
    refine h.congr_deriv ?_
    rw [m.smH4_harmonic ha.ne' hq.ne' hH.ne' hT.ne', y4, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_add, h₀]
    abel

/-! ### The harmonics of `A₄` -/

/-- The amplitudes of the entry `(1,0)` of `A₄ = D_x(∂ₓF)(q₀) y₄ + B₄` (`smDx_point`,
`smB4_point`). -/
def r4amp10 : Fin 5 → ℂ :=
  (-(m.K1δ / (2 * m.H))) • m.uamp 0 + (-(m.K1E / (2 * m.H))) • m.uamp 2 +
    (-(m.K1δδδδ / (48 * m.H))) • quartAmp (m.z 0) (m.z 0) +
    (m.K1δE / (12 * m.H)) • quartAmp (m.z 0) (m.z 2) +
    (-(m.K1δδδ / (4 * m.H))) • kkyAmp (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1E / (2 * m.H)) • kkyAmp (m.z 0) (m.z 2) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1E / (4 * m.H)) • kkyAmp (m.z 0) (m.z 0) (m.w0 2) (m.w1 2) (m.w2 2) +
    (-(m.K1δδ / (2 * m.H))) • kuAmp (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1δE / (2 * m.H))) • kuAmp (m.z 2) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1δE / (2 * m.H))) • kuAmp (m.z 0) (m.v0 2) (m.v1 2) (m.v2 2) (m.v3 2) +
    (-(m.K1δδ / (4 * m.H))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K1δE / (2 * m.H))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 2) (m.w1 2) (m.w2 2)

/-- The amplitudes of the entry `(1,2)` of `A₄`. -/
def r4amp12 : Fin 5 → ℂ :=
  (-(m.K1E / (2 * m.H))) • m.uamp 0 + (m.K1δE / (48 * m.H)) • quartAmp (m.z 0) (m.z 0) +
    (m.K1E / (4 * m.H)) • kkyAmp (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K1δE / (2 * m.H))) • kuAmp (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1δE / (4 * m.H))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0) (m.w2 0)

/-- The amplitudes of the entry `(2,0)` of `A₄`. -/
def r4amp20 : Fin 5 → ℂ :=
  (-(m.K4δ / m.Td0)) • m.uamp 0 + (m.K4δδ / (24 * m.Td0)) • quartAmp (m.z 0) (m.z 0) +
    (m.K4δ / (2 * m.Td0)) • kkyAmp (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K4δδ / m.Td0)) • kuAmp (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K4δδ / (2 * m.Td0))) • yyAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0) (m.w2 0)

/-- The `e^{2jnνt}` amplitude `R̂ₙ` of `A₄` (`n ≥ 1`; `Re R̂₀` is its mean). -/
def r4Mat (n : Fin 5) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; m.r4amp10 n, 0, m.r4amp12 n; m.r4amp20 n, 0, 0]

/-- The constant part `Re R̂₀` of `A₄`. -/
def R4c : Matrix (Fin 3) (Fin 3) ℝ := (m.r4Mat 0).map Complex.re

/-- **The harmonics of `A₄`**: `D_x(∂ₓF)(q₀) y₄ + B₄ = R4c + ∑_{n=1}^{4} Re{R̂ₙ e^{2jnνt}}`
(`smDx_point`, `smB4_point`). -/
@[tmio M, powerlib_domain] theorem R4_harmonic (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    smDx m.field m.point (m.y4 t) +
        ForcedOrbitFourth.smB4 m.field m.point m.Vh (2 * m.ν) m.z m.y2 m.y3 t =
      m.R4c + TwoToOne.modReal (m.r4Mat 1) (2 * m.ν) t +
        TwoToOne.modReal (m.r4Mat 2) (2 * (2 * m.ν)) t +
        TwoToOne.modReal (m.r4Mat 3) (3 * (2 * m.ν)) t +
        TwoToOne.modReal (m.r4Mat 4) (4 * (2 * m.ν)) t := by
  rw [m.smDx_point ha hq hH hT, m.smB4_point ha hq hH hT]
  have hk : ∀ i, harm m.z (2 * m.ν) t i = NormalForm.pumpRe (m.z i) (2 * m.ν) t := fun _ => rfl
  have hy : ∀ j, m.y2 t j = m.w0 j + NormalForm.pumpRe (m.w1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.w2 j) (2 * (2 * m.ν)) t := fun _ => rfl
  have hu : ∀ j, m.y3 t j = m.v0 j + NormalForm.pumpRe (m.v1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.v2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.v3 j) (3 * (2 * m.ν)) t := fun _ => rfl
  have hw : ∀ j, m.y4 t j = tsum5 (m.uamp j) (2 * m.ν) t := fun j => (m.tsum5_uamp j t).symm
  ext i j
  fin_cases i <;> fin_cases j
  · simp [R4c, r4Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · simp [R4c, r4Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · simp [R4c, r4Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · refine (?_ : _ = tsum5 m.r4amp10 (2 * m.ν) t).trans rfl
    simp only [r4amp10, tsum5_add, tsum5_smul, ← quart_harm, ← kky_harm, ← ku_harm, ← yy_harm]
    simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, hk, hy, hu, hw]
    ring
  · simp [R4c, r4Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · refine (?_ : _ = tsum5 m.r4amp12 (2 * m.ν) t).trans rfl
    simp only [r4amp12, tsum5_add, tsum5_smul, ← quart_harm, ← kky_harm, ← ku_harm, ← yy_harm]
    simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hk, hy, hu,
      hw]
    ring
  · refine (?_ : _ = tsum5 m.r4amp20 (2 * m.ν) t).trans rfl
    simp only [r4amp20, tsum5_add, tsum5_smul, ← quart_harm, ← kky_harm, ← ku_harm, ← yy_harm]
    simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead,
      Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hk, hy, hu, hw]
    ring
  · simp [R4c, r4Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · simp [R4c, r4Mat, TwoToOne.modReal, NormalForm.pumpRe]

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
