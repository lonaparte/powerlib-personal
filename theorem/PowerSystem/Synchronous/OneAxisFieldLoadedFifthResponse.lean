import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedFifth
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedFourthResponse

/-! # The loaded one-axis machine: the fifth-order response and the harmonics of `A₅`

`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedFifth.lean` gives the fifth-order forcing
`h₅` and the fifth-order part `B₅` of the Jacobian of the pumped loaded one-axis machine in
closed form (`Loaded.smH5_point`, `Loaded.smB5_point`). This file carries them through harmonic
balance at the Hopf point, with the pump at `ω = 2ν`, `k = Re{z e^{2jνt}}` and the responses
`y₂ = w₀ + ∑_{n ≤ 2} Re{wₙ e^{2jnνt}}` (`Loaded.y2`), `y₃ = v₀ + ∑_{n ≤ 3} Re{vₙ e^{2jnνt}}`
(`Loaded.y3`) and `y₄ = u₀ + ∑_{n ≤ 4} Re{uₙ e^{2jnνt}}` (`Loaded.y4`):
* the harmonics of `h₅` (`smH5_harmonic`): `h₅(t) = Re ĥ₀ + ∑_{n=1}^{5} Re{ĥₙ e^{2jnνt}}`
  with `ĥₙ = h5 n`, a linear combination, with the machine constants, of the harmonic
  amplitudes of the products `k₀⁵`, `k₀⁴k₂` (`ForcedOrbitFifth.quintAmp`), `k₀³y₀`, `k₀²k₂y₀`,
  `k₀³y₂` (`ForcedOrbitFifth.kkkyAmp`), `k₀²u₀`, `k₀k₂u₀`, `k₀²u₂` (`ForcedOrbitFifth.kkuAmp`,
  `u = y₃`), `k₀y₀²`, `k₂y₀²`, `k₀y₀y₂` (`ForcedOrbitFifth.kyyAmp`), `k₀v₀`, `k₂v₀`, `k₀v₂`
  (`ForcedOrbitFifth.kvAmp`, `v = y₄`), `y₀u₀`, `y₂u₀`, `y₀u₂` (`ForcedOrbitFifth.yuAmp`) and of
  `y₄,₁`;
* the fifth-order response (`fifth_order_response`): `y₅ = x₀ + ∑_{n=1}^{5} Re{xₙ e^{2jnνt}}`
  with `x₀ = −∂ₓF(q₀)⁻¹ Re ĥ₀`, `xₙ = (2jnνI − ∂ₓF(q₀))⁻¹ ĥₙ` is a `π/ν`-periodic solution of
  `ẏ₅ = ∂ₓF(q₀) y₅ + h₅`; its harmonics reach `10ν`;
* the harmonics of `A₅ = D_x(∂ₓF)(q₀) y₅ + B₅` (`R5_harmonic`):
  `A₅(t) = R5c + ∑_{n=1}^{5} Re{R̂ₙ e^{2jnνt}}`, `R̂ₙ = r5Mat n`, whose only nonzero entries
  `(1,0)`, `(1,2)`, `(2,0)` are the combinations `r5amp10`, `r5amp12`, `r5amp20` of the same
  product amplitudes and of the amplitudes of `y₅`.

Scope.
* The loaded one-axis machine at its Hopf point (the hypotheses of
  `Loaded.fourth_order_response` for the response; `X'_d + X_e ≠ 0`, `X_q + X_e ≠ 0`, `H ≠ 0`,
  `T'_{d0} ≠ 0` for the harmonics).
* The amplitudes are definitions in the machine data, not one expanded rational expression.

Source: `Loaded.smH5_point`, `Loaded.smB5_point`, `Loaded.smDx_point`,
`Loaded.fourth_order_response` (the construction of `y₅` is that of `y₄`);
`ForcedOrbitFifth.quint_harm`, `ForcedOrbitFifth.kkky_harm`, `ForcedOrbitFifth.kku_harm`,
`ForcedOrbitFifth.kyy_harm`, `ForcedOrbitFifth.kv_harm`, `ForcedOrbitFifth.yu_harm`,
`HopfThree.hopf_res`, `ForcedOrbit.harm_hasDerivAt`; harmonic balance (Nayfeh–Mook,
*Nonlinear Oscillations*, Ch. 4).

Results.
* `Loaded.h5amp1`, `Loaded.h5amp2`, `Loaded.h5`, `Loaded.h5c` — the harmonics of `h₅`.
* `Loaded.smH5_harmonic` — `h₅` as a trigonometric polynomial of degree `5` in `2νt`.
* `Loaded.x0`, …, `Loaded.x5`, `Loaded.y5`, `Loaded.xamp`, `Loaded.tsum6_xamp` — the
  fifth-order response and its amplitudes.
* `Loaded.fifth_order_response` — `y₅` is a periodic solution of the fifth-order equation.
* `Loaded.r5amp10`, `Loaded.r5amp12`, `Loaded.r5amp20`, `Loaded.r5Mat`, `Loaded.R5c` — the
  harmonics of `A₅`.
* `Loaded.R5_harmonic` — `A₅` as a trigonometric polynomial of degree `5` in `2νt`.

Corrections.
None: an extension (the fifth-order harmonic balance of `OneAxisFieldLoaded`).

Family and connection conclusions.
None: harmonic balance of the machine field; no family membership is stated.
-/

noncomputable section

set_option maxSynthPendingDepth 4
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smDx harm jacX matX)
open powerlib.ParametricResonance.ForcedOrbitFifth (tsum6 tsum6_add tsum6_smul tsum6_pad pad6
  quintAmp kkkyAmp kkuAmp kyyAmp kvAmp yuAmp quint_harm kkky_harm kku_harm kyy_harm kv_harm
  yu_harm)

namespace Loaded

variable (m : Loaded)

/-! ### The harmonics of `h₅` -/

/-- The amplitudes of `(h₅)₁` (`smH5_point`): the products of `k`, `y₂`, `y₃`, `y₄` and `y₄,₁`
with their coefficients. -/
def h5amp1 : Fin 6 → ℂ :=
  (-(m.K1δδδδ / (240 * m.H))) • quintAmp (m.z 0) (m.z 0) +
    (m.K1δE / (48 * m.H)) • quintAmp (m.z 0) (m.z 2) +
    (-(m.K1δδδ / (12 * m.H))) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1E / (4 * m.H)) • kkkyAmp (m.z 0) (m.z 0) (m.z 2) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1E / (12 * m.H)) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 2) (m.w1 2) (m.w2 2) +
    (-(m.K1δδ / (4 * m.H))) • kkuAmp (m.z 0) (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1δE / (2 * m.H))) • kkuAmp (m.z 0) (m.z 2) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K1δE / (4 * m.H))) • kkuAmp (m.z 0) (m.z 0) (m.v0 2) (m.v1 2) (m.v2 2) (m.v3 2) +
    (-(m.K1δδ / (4 * m.H))) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (-(m.K1δE / (4 * m.H))) • kyyAmp (m.z 2) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (-(m.K1δE / (2 * m.H))) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 2) (m.w1 2)
      (m.w2 2) +
    (-(m.K1δ / (2 * m.H))) • kvAmp (m.z 0) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K1E / (2 * m.H))) • kvAmp (m.z 2) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K1E / (2 * m.H))) • kvAmp (m.z 0) (m.u0 2) (m.u1 2) (m.u2 2) (m.u3 2) (m.u4 2) +
    (-(m.K1δ / (2 * m.H))) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 0) (m.v1 0) (m.v2 0)
      (m.v3 0) +
    (-(m.K1E / (2 * m.H))) • yuAmp (m.w0 2) (m.w1 2) (m.w2 2) (m.v0 0) (m.v1 0) (m.v2 0)
      (m.v3 0) +
    (-(m.K1E / (2 * m.H))) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 2) (m.v1 2) (m.v2 2)
      (m.v3 2) +
    (-(m.Dh / (2 * m.H))) • pad6 (m.uamp 1)

/-- The amplitudes of `(h₅)₂` (`smH5_point`). -/
def h5amp2 : Fin 6 → ℂ :=
  (m.K4δδ / (120 * m.Td0)) • quintAmp (m.z 0) (m.z 0) +
    (m.K4δ / (6 * m.Td0)) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (-(m.K4δδ / (2 * m.Td0))) • kkuAmp (m.z 0) (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (-(m.K4δδ / (2 * m.Td0))) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (-(m.K4δ / m.Td0)) • kvAmp (m.z 0) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K4δ / m.Td0)) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0)

/-- The `e^{2jnνt}` amplitude `ĥₙ` of the fifth-order forcing (`n ≥ 1`; `Re ĥ₀` is its mean). -/
def h5 (n : Fin 6) : Fin 3 → ℂ := ![0, m.h5amp1 n, m.h5amp2 n]

/-- The constant part `Re ĥ₀` of the fifth-order forcing. -/
def h5c : Fin 3 → ℝ := fun i => (m.h5 0 i).re

/-- **The harmonics of the fifth-order forcing**: `h₅(t) = h5c + ∑_{n=1}^{5} Re{ĥₙ e^{2jnνt}}`
(`smH5_point`, `ForcedOrbitFifth.quint_harm`, `ForcedOrbitFifth.kkky_harm`,
`ForcedOrbitFifth.kku_harm`, `ForcedOrbitFifth.kyy_harm`, `ForcedOrbitFifth.kv_harm`,
`ForcedOrbitFifth.yu_harm`). -/
@[tmio M, powerlib_domain] theorem smH5_harmonic (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    ForcedOrbitFifth.smH5 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 m.y3 m.y4 t =
      m.h5c + harm (m.h5 1) (2 * m.ν) t + harm (m.h5 2) (2 * (2 * m.ν)) t +
        harm (m.h5 3) (3 * (2 * m.ν)) t + harm (m.h5 4) (4 * (2 * m.ν)) t +
        harm (m.h5 5) (5 * (2 * m.ν)) t := by
  rw [m.smH5_point ha hq hH hT]
  have hk : ∀ i, harm m.z (2 * m.ν) t i = NormalForm.pumpRe (m.z i) (2 * m.ν) t := fun _ => rfl
  have hy : ∀ j, m.y2 t j = m.w0 j + NormalForm.pumpRe (m.w1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.w2 j) (2 * (2 * m.ν)) t := fun _ => rfl
  have hu : ∀ j, m.y3 t j = m.v0 j + NormalForm.pumpRe (m.v1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.v2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.v3 j) (3 * (2 * m.ν)) t := fun _ => rfl
  have hv : ∀ j, m.y4 t j = m.u0 j + NormalForm.pumpRe (m.u1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.u2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.u3 j) (3 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.u4 j) (4 * (2 * m.ν)) t := fun _ => rfl
  funext i
  fin_cases i
  · simp [h5c, h5, harm]
  · refine (?_ : _ = tsum6 m.h5amp1 (2 * m.ν) t).trans rfl
    simp only [h5amp1, tsum6_add, tsum6_smul, ← quint_harm, ← kkky_harm, ← kku_harm,
      ← kyy_harm, ← kv_harm, ← yu_harm, tsum6_pad, m.tsum5_uamp]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hk, hy, hu,
      hv]
    ring
  · refine (?_ : _ = tsum6 m.h5amp2 (2 * m.ν) t).trans rfl
    simp only [h5amp2, tsum6_add, tsum6_smul, ← quint_harm, ← kkky_harm, ← kku_harm,
      ← kyy_harm, ← kv_harm, ← yu_harm]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hk, hy, hu, hv]
    ring

/-! ### The fifth-order response -/

/-- The constant part `x₀ = −∂ₓF(q₀)⁻¹ h5c` of the fifth-order response. -/
def x0 : Fin 3 → ℝ := fun i => (m.res 0 (fun j => ((m.h5c j : ℝ) : ℂ)) i).re

/-- The fundamental `x₁ = (2jνI − ∂ₓF(q₀))⁻¹ ĥ₁` of the fifth-order response. -/
def x1 : Fin 3 → ℂ := m.res (((2 * m.ν : ℝ) : ℂ) * I) (m.h5 1)

/-- The second harmonic `x₂ = (4jνI − ∂ₓF(q₀))⁻¹ ĥ₂` of the fifth-order response. -/
def x2 : Fin 3 → ℂ := m.res (((2 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h5 2)

/-- The third harmonic `x₃ = (6jνI − ∂ₓF(q₀))⁻¹ ĥ₃` of the fifth-order response. -/
def x3 : Fin 3 → ℂ := m.res (((3 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h5 3)

/-- The fourth harmonic `x₄ = (8jνI − ∂ₓF(q₀))⁻¹ ĥ₄` of the fifth-order response. -/
def x4 : Fin 3 → ℂ := m.res (((4 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h5 4)

/-- The fifth harmonic `x₅ = (10jνI − ∂ₓF(q₀))⁻¹ ĥ₅` of the fifth-order response. -/
def x5 : Fin 3 → ℂ := m.res (((5 * (2 * m.ν) : ℝ) : ℂ) * I) (m.h5 5)

/-- The fifth-order response `y₅(t) = x₀ + ∑_{n=1}^{5} Re{xₙ e^{2jnνt}}`. -/
def y5 (t : ℝ) : Fin 3 → ℝ :=
  m.x0 + harm m.x1 (2 * m.ν) t + harm m.x2 (2 * (2 * m.ν)) t + harm m.x3 (3 * (2 * m.ν)) t +
    harm m.x4 (4 * (2 * m.ν)) t + harm m.x5 (5 * (2 * m.ν)) t

/-- The amplitudes of the component `j` of `y₅`. -/
def xamp (j : Fin 3) : Fin 6 → ℂ :=
  ![((m.x0 j : ℝ) : ℂ), m.x1 j, m.x2 j, m.x3 j, m.x4 j, m.x5 j]

/-- The component `j` of `y₅` from its amplitudes `xamp j`. -/
@[tmio M, powerlib_domain] theorem tsum6_xamp (j : Fin 3) (t : ℝ) :
    tsum6 (m.xamp j) (2 * m.ν) t = m.y5 t j := by
  simp only [tsum6, xamp, y5, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_re]
  rfl

/-- **The fifth-order response by harmonic balance.** At the Hopf point, `y₅` is a
`π/ν`-periodic solution of `ẏ₅ = ∂ₓF(q₀) y₅ + h₅` (`smH5_harmonic`, `HopfThree.hopf_res`;
`p(s) = (s² + ν²)(s + σ)` vanishes at none of `0`, `2jν`, …, `10jν`). -/
@[tmio M, powerlib_domain] theorem fifth_order_response (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    (∀ t, m.y5 (t + 2 * Real.pi / (2 * m.ν)) = m.y5 t) ∧
    ∀ t, HasDerivAt m.y5 (matX m.field m.point *ᵥ m.y5 t +
      ForcedOrbitFifth.smH5 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 m.y3 m.y4 t)
        t := by
  have hA := m.matX_point ha.ne' hq.ne' hH.ne' hT.ne'
  have hν2 : 0 < m.ν ^ 2 := by positivity
  have hc0 := m.hopfChar_ne hH hT ha hd hβ hγ hσ 0 (by simpa using hν2.ne)
  rw [Complex.ofReal_zero, zero_mul] at hc0
  have hc1 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * m.ν) (by nlinarith)
  have hc2 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * (2 * m.ν)) (by nlinarith)
  have hc3 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (3 * (2 * m.ν)) (by nlinarith)
  have hc4 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (4 * (2 * m.ν)) (by nlinarith)
  have hc5 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (5 * (2 * m.ν)) (by nlinarith)
  have k0 := HopfThree.hopf_res hc0 (fun j => ((m.h5c j : ℝ) : ℂ))
  rw [zero_smul, zero_sub] at k0
  have h₀ : matX m.field m.point *ᵥ m.x0 = -m.h5c := by
    rw [hA]
    funext i
    have hi := congrArg Complex.re (congrFun k0 i)
    simp only [Pi.neg_apply, Complex.neg_re, Complex.ofReal_re] at hi
    rw [Pi.neg_apply, ← hi]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, x0, res]
  have h₁ : (((2 * m.ν : ℝ) : ℂ) * I) • m.x1 - (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ
      m.x1 = m.h5 1 := by rw [hA]; exact HopfThree.hopf_res hc1 _
  have h₂ : (((2 * (2 * m.ν) : ℝ) : ℂ) * I) • m.x2 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.x2 = m.h5 2 := by
    rw [hA]; exact HopfThree.hopf_res hc2 _
  have h₃ : (((3 * (2 * m.ν) : ℝ) : ℂ) * I) • m.x3 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.x3 = m.h5 3 := by
    rw [hA]; exact HopfThree.hopf_res hc3 _
  have h₄ : (((4 * (2 * m.ν) : ℝ) : ℂ) * I) • m.x4 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.x4 = m.h5 4 := by
    rw [hA]; exact HopfThree.hopf_res hc4 _
  have h₅ : (((5 * (2 * m.ν) : ℝ) : ℂ) * I) • m.x5 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.x5 = m.h5 5 := by
    rw [hA]; exact HopfThree.hopf_res hc5 _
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
    have e5 : 5 * (2 * m.ν) * (t + 2 * Real.pi / (2 * m.ν)) =
        5 * (2 * m.ν) * t + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi +
          2 * Real.pi := by
      field_simp; ring
    funext i
    simp only [y5, harm, Pi.add_apply, e1, e2, e3, e4, e5, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · have d1 := ForcedOrbit.harm_hasDerivAt h₁ t
    have d2 := ForcedOrbit.harm_hasDerivAt h₂ t
    have d3 := ForcedOrbit.harm_hasDerivAt h₃ t
    have d4 := ForcedOrbit.harm_hasDerivAt h₄ t
    have d5 := ForcedOrbit.harm_hasDerivAt h₅ t
    have h := (((((hasDerivAt_const t m.x0).add d1).add d2).add d3).add d4).add d5
    refine h.congr_deriv ?_
    rw [m.smH5_harmonic ha.ne' hq.ne' hH.ne' hT.ne', y5, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, h₀]
    abel

/-! ### The harmonics of `A₅` -/

/-- The amplitudes of the entry `(1,0)` of `A₅ = D_x(∂ₓF)(q₀) y₅ + B₅` (`smDx_point`,
`smB5_point`). -/
def r5amp10 : Fin 6 → ℂ :=
  (-(m.K1δ / (2 * m.H))) • m.xamp 0 + (-(m.K1E / (2 * m.H))) • m.xamp 2 +
    (-(m.K1δδδδδ / (240 * m.H))) • quintAmp (m.z 0) (m.z 0) +
    (-(m.K1E / (48 * m.H))) • quintAmp (m.z 0) (m.z 2) +
    (-(m.K1δδδδ / (12 * m.H))) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1δE / (4 * m.H)) • kkkyAmp (m.z 0) (m.z 0) (m.z 2) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1δE / (12 * m.H)) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 2) (m.w1 2) (m.w2 2) +
    (-(m.K1δδδ / (4 * m.H))) • kkuAmp (m.z 0) (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (m.K1E / (2 * m.H)) • kkuAmp (m.z 0) (m.z 2) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (m.K1E / (4 * m.H)) • kkuAmp (m.z 0) (m.z 0) (m.v0 2) (m.v1 2) (m.v2 2) (m.v3 2) +
    (-(m.K1δδδ / (4 * m.H))) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (m.K1E / (4 * m.H)) • kyyAmp (m.z 2) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (m.K1E / (2 * m.H)) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 2) (m.w1 2)
      (m.w2 2) +
    (-(m.K1δδ / (2 * m.H))) • kvAmp (m.z 0) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K1δE / (2 * m.H))) • kvAmp (m.z 2) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K1δE / (2 * m.H))) • kvAmp (m.z 0) (m.u0 2) (m.u1 2) (m.u2 2) (m.u3 2) (m.u4 2) +
    (-(m.K1δδ / (2 * m.H))) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 0) (m.v1 0) (m.v2 0)
      (m.v3 0) +
    (-(m.K1δE / (2 * m.H))) • yuAmp (m.w0 2) (m.w1 2) (m.w2 2) (m.v0 0) (m.v1 0) (m.v2 0)
      (m.v3 0) +
    (-(m.K1δE / (2 * m.H))) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 2) (m.v1 2) (m.v2 2)
      (m.v3 2)

/-- The amplitudes of the entry `(1,2)` of `A₅`. -/
def r5amp12 : Fin 6 → ℂ :=
  (-(m.K1E / (2 * m.H))) • m.xamp 0 + (-(m.K1E / (240 * m.H))) • quintAmp (m.z 0) (m.z 0) +
    (m.K1δE / (12 * m.H)) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K1E / (4 * m.H)) • kkuAmp (m.z 0) (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (m.K1E / (4 * m.H)) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (-(m.K1δE / (2 * m.H))) • kvAmp (m.z 0) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K1δE / (2 * m.H))) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 0) (m.v1 0) (m.v2 0)
      (m.v3 0)

/-- The amplitudes of the entry `(2,0)` of `A₅`. -/
def r5amp20 : Fin 6 → ℂ :=
  (-(m.K4δ / m.Td0)) • m.xamp 0 + (-(m.K4δ / (120 * m.Td0))) • quintAmp (m.z 0) (m.z 0) +
    (m.K4δδ / (6 * m.Td0)) • kkkyAmp (m.z 0) (m.z 0) (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) +
    (m.K4δ / (2 * m.Td0)) • kkuAmp (m.z 0) (m.z 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0) +
    (m.K4δ / (2 * m.Td0)) • kyyAmp (m.z 0) (m.w0 0) (m.w1 0) (m.w2 0) (m.w0 0) (m.w1 0)
      (m.w2 0) +
    (-(m.K4δδ / m.Td0)) • kvAmp (m.z 0) (m.u0 0) (m.u1 0) (m.u2 0) (m.u3 0) (m.u4 0) +
    (-(m.K4δδ / m.Td0)) • yuAmp (m.w0 0) (m.w1 0) (m.w2 0) (m.v0 0) (m.v1 0) (m.v2 0) (m.v3 0)

/-- The `e^{2jnνt}` amplitude `R̂ₙ` of `A₅` (`n ≥ 1`; `Re R̂₀` is its mean). -/
def r5Mat (n : Fin 6) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; m.r5amp10 n, 0, m.r5amp12 n; m.r5amp20 n, 0, 0]

/-- The constant part `Re R̂₀` of `A₅`. -/
def R5c : Matrix (Fin 3) (Fin 3) ℝ := (m.r5Mat 0).map Complex.re

/-- **The harmonics of `A₅`**: `D_x(∂ₓF)(q₀) y₅ + B₅ = R5c + ∑_{n=1}^{5} Re{R̂ₙ e^{2jnνt}}`
(`smDx_point`, `smB5_point`). -/
@[tmio M, powerlib_domain] theorem R5_harmonic (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    smDx m.field m.point (m.y5 t) +
        ForcedOrbitFifth.smB5 m.field m.point m.Vh (2 * m.ν) m.z m.y2 m.y3 m.y4 t =
      m.R5c + TwoToOne.modReal (m.r5Mat 1) (2 * m.ν) t +
        TwoToOne.modReal (m.r5Mat 2) (2 * (2 * m.ν)) t +
        TwoToOne.modReal (m.r5Mat 3) (3 * (2 * m.ν)) t +
        TwoToOne.modReal (m.r5Mat 4) (4 * (2 * m.ν)) t +
        TwoToOne.modReal (m.r5Mat 5) (5 * (2 * m.ν)) t := by
  rw [m.smDx_point ha hq hH hT, m.smB5_point ha hq hH hT]
  have hk : ∀ i, harm m.z (2 * m.ν) t i = NormalForm.pumpRe (m.z i) (2 * m.ν) t := fun _ => rfl
  have hy : ∀ j, m.y2 t j = m.w0 j + NormalForm.pumpRe (m.w1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.w2 j) (2 * (2 * m.ν)) t := fun _ => rfl
  have hu : ∀ j, m.y3 t j = m.v0 j + NormalForm.pumpRe (m.v1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.v2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.v3 j) (3 * (2 * m.ν)) t := fun _ => rfl
  have hv : ∀ j, m.y4 t j = m.u0 j + NormalForm.pumpRe (m.u1 j) (2 * m.ν) t +
      NormalForm.pumpRe (m.u2 j) (2 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.u3 j) (3 * (2 * m.ν)) t +
      NormalForm.pumpRe (m.u4 j) (4 * (2 * m.ν)) t := fun _ => rfl
  have hw : ∀ j, m.y5 t j = tsum6 (m.xamp j) (2 * m.ν) t := fun j => (m.tsum6_xamp j t).symm
  ext i j
  fin_cases i <;> fin_cases j
  · simp [R5c, r5Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · simp [R5c, r5Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · simp [R5c, r5Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · refine (?_ : _ = tsum6 m.r5amp10 (2 * m.ν) t).trans rfl
    simp only [r5amp10, tsum6_add, tsum6_smul, ← quint_harm, ← kkky_harm, ← kku_harm,
      ← kyy_harm, ← kv_harm, ← yu_harm]
    simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, hk, hy, hu, hv, hw]
    ring
  · simp [R5c, r5Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · refine (?_ : _ = tsum6 m.r5amp12 (2 * m.ν) t).trans rfl
    simp only [r5amp12, tsum6_add, tsum6_smul, ← quint_harm, ← kkky_harm, ← kku_harm,
      ← kyy_harm, ← kv_harm, ← yu_harm]
    simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hk, hy, hu,
      hv, hw]
    ring
  · refine (?_ : _ = tsum6 m.r5amp20 (2 * m.ν) t).trans rfl
    simp only [r5amp20, tsum6_add, tsum6_smul, ← quint_harm, ← kkky_harm, ← kku_harm,
      ← kyy_harm, ← kv_harm, ← yu_harm]
    simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead,
      Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hk, hy, hu, hv, hw]
    ring
  · simp [R5c, r5Mat, TwoToOne.modReal, NormalForm.pumpRe]
  · simp [R5c, r5Mat, TwoToOne.modReal, NormalForm.pumpRe]

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
