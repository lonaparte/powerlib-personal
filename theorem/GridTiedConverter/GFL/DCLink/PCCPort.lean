import theorem.GridTiedConverter.GFL.DCLink.FourState
import theorem.ParametricResonance.AnglePump
import theorem.SpecialFunctions.PhasorPair

/-! # The GFL of the five-types document: SRF-PLL, DC-voltage PI and an ideal current loop at a
network port

The GFL block shared by the five GFM + GFL systems: a synchronous-reference-frame PLL, a
DC-voltage PI loop and an ideal current loop, written in absolute angles and driven by the
voltage `u₂` of the bus it injects into. At a frozen Thevenin source `u₂ = U e^{jφ} + (R + jX) I₂`
it is exactly the library's four-state DC-link model, the PLL–DC model `PLLDC.Params.field`
(`rows_eq_transport`); the five-types systems differ from it by the coupling: there `U e^{jφ}` is
the open-circuit voltage of a network that contains the GFM, so it moves with the GFM states.

Model boundary.
* State `x_l = (δ_l, x_p, v₂, x_dc)`, in this order: absolute PLL angle (referred to the grid
  frame of the network), PLL integrator, DC-link voltage (pu, nominal `1`), DC-voltage
  integrator; the port voltage `u₂ ∈ ℂ` is an input (`rows`). Continuous time.
* `I₂ = (i_d + j i_q) e^{jδ_l}` injected into the network (OUT of the converter, generator
  convention), `i_d = i_ff + k_pv (v₂ − 1) + k_iv x_dc`, constant `i_q` (`cur`, `idRef`);
  `ε = Im{u₂ e^{−jδ_l}}` (`pllErr`); `δ̇_l = k_p ε + k_i x_p`, `ẋ_p = ε`,
  `C₂ v̇₂ = I_src − Re{u₂ Ī₂}/v₂`, `ẋ_dc = v₂ − 1`. Ideal current loop (`i = i*`), no PWM, delay,
  limiter, filter or network dynamics. The field contains `1/v₂` (Lean's `x/0 = 0` at `v₂ = 0`);
  it is smooth where `v₂ ≠ 0` (`contDiffAt_rows`).
* Reading into the PLL–DC model (`PLLDC.Params`, `theorem/GridTiedConverter/GFL/DCLink/PLLDC/
  Basic.lean`): the PLL–DC model uses the PLL error angle `Δθ = δ_l − φ`, IN-positive currents
  (`i_d^{PLLDC} = −i_d`, `i_q0 = −i_q`, offset `i_d0 = −i_ff`), the integrator of `V_dc* − V_dc`
  (`ξ_v = −x_dc`, the flip `integratorFlip` of `GFL.DCLink.FourState`), and three-phase power with
  the factor `3/2`, which the per-unit model of the source does not carry: its DC link is
  `C_dc = (3/2) C₂` with `I₀ = (3/2) I_src` (`toPLLDC`). With `ω_s = ω_g = 1`, `V_dc* = 1`,
  `V_g = U` and the line `R + jX` this is exact for every state (`rows_eq_transport`). The
  four-state model `GFL.DCLink.FourState` is the case `R = 0`, `i_q = 0` with the grid itself as
  the Thevenin source (a stiff grid).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05), §1.1 (GFL 统一为
SRF-PLL + 直流电压 PI + 理想电流环) and Appendix B (`frame.py`, `gfl` and `gfl_rhs`).

Results.
* `Params`, `eAng`, `pllErr`, `Params.idRef`, `Params.cur`, `Params.rows` — the GFL block at a
  port.
* `shift_apply_zero`, `shift_apply_of_ne` — shifting the angle state `0` (of any state vector).
* `cur_shift`, `rows_shift` — rotating `δ_l` and `u₂` together leaves the rows unchanged
  (`SpecialFunctions.rot_mul_conj`); the injected current rotates with `δ_l`.
* `contDiffAt_rows` — smoothness in `(x_l, u₂)` where `v₂ ≠ 0`.
* `toPLLDC`, `thevenin_frame` (private), `rows_eq_transport` — at a frozen Thevenin source the
  rows are the PLL–DC field in the coordinates `(δ_l − φ, x_p, v₂, −x_dc)`.

Corrections.
None: the scripts and the text state the same GFL (`frame.py`, `gfl_rhs`, with `i_q` a parameter,
`−0.2` in the droop case). The text does not fix `i_q`.

Family and connection conclusions.
This module defines no family. The coupled GFL rows read, at a frozen Thevenin source, into the
PLL–DC model, whose family and conclusions are in `theorem/GridTiedConverter/GFL/DCLink/PLLDC/`
(`rows_eq_transport`, static evidence on the model).
-/

noncomputable section
namespace powerlib.GFL.DCLink.PCCPort
open Complex ComplexConjugate

/-- Parameters of the GFL block: PLL PI gains `k_p`, `k_i`; DC-voltage PI gains `k_pv`, `k_iv`;
DC-link capacitance `C₂`; DC source current `I_src`; current feed-forward `i_ff`; constant
q-axis current `i_q`. -/
structure Params where
  kp : ℝ
  ki : ℝ
  kpv : ℝ
  kiv : ℝ
  C2 : ℝ
  Isrc : ℝ
  iff : ℝ
  iq : ℝ

/-- The angle direction `(1, 0, 0, 0)` of the GFL state. -/
def eAng : Fin 4 → ℝ := Pi.single 0 1

/-- PLL error `ε = Im{u₂ e^{−jδ}}`: the q component of `u₂` in the frame of the angle `δ`. -/
def pllErr (δ : ℝ) (u2 : ℂ) : ℝ := (u2 * cexp (-(δ * I))).im

/-- Shifting the angle state `0` by `s`. -/
@[tmio T, powerlib_foundation] theorem shift_apply_zero {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℝ) :
    (x + s • (Pi.single 0 1 : Fin (m + 1) → ℝ)) 0 = x 0 + s := by
  simp

/-- Shifting the angle state `0` leaves the other states. -/
@[tmio T, powerlib_foundation] theorem shift_apply_of_ne {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℝ)
    {i : Fin (m + 1)} (h : i ≠ 0) : (x + s • (Pi.single 0 1 : Fin (m + 1) → ℝ)) i = x i := by
  simp [h]

namespace Params

variable (p : Params)

/-- d-axis current `i_d = i_ff + k_pv (v₂ − 1) + k_iv x_dc`. -/
def idRef (xl : Fin 4 → ℝ) : ℝ := p.iff + p.kpv * (xl 2 - 1) + p.kiv * xl 3

/-- Injected current `I₂ = (i_d + j i_q) e^{jδ_l}`. -/
def cur (xl : Fin 4 → ℝ) : ℂ := ((p.idRef xl : ℂ) + p.iq * I) * cexp (xl 0 * I)

/-- The GFL rows `(δ̇_l, ẋ_p, v̇₂, ẋ_dc)` at the port voltage `u₂`. -/
def rows (xl : Fin 4 → ℝ) (u2 : ℂ) : Fin 4 → ℝ :=
  ![p.kp * pllErr (xl 0) u2 + p.ki * xl 1, pllErr (xl 0) u2,
    (p.Isrc - (u2 * conj (p.cur xl)).re / xl 2) / p.C2, xl 2 - 1]

/-- The injected current rotates with the PLL angle. -/
@[tmio M, powerlib_domain] theorem cur_shift (xl : Fin 4 → ℝ) (s : ℝ) :
    p.cur (xl + s • eAng) = cexp (s * I) * p.cur xl := by
  have h0 : (xl + s • eAng) 0 = xl 0 + s := shift_apply_zero xl s
  have h2 : (xl + s • eAng) 2 = xl 2 := shift_apply_of_ne xl s (by decide)
  have h3 : (xl + s • eAng) 3 = xl 3 := shift_apply_of_ne xl s (by decide)
  simp only [cur, idRef, h3, h2, h0, ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Rotating the PLL angle and the port voltage together leaves the rows unchanged. -/
@[tmio M, powerlib_domain] theorem rows_shift (xl : Fin 4 → ℝ) (u2 : ℂ) (s : ℝ) :
    p.rows (xl + s • eAng) (cexp (s * I) * u2) = p.rows xl u2 := by
  have h0 : (xl + s • eAng) 0 = xl 0 + s := shift_apply_zero xl s
  have h1 : (xl + s • eAng) 1 = xl 1 := shift_apply_of_ne xl s (by decide)
  have h2 : (xl + s • eAng) 2 = xl 2 := shift_apply_of_ne xl s (by decide)
  have hc := SpecialFunctions.rot_mul_conj s
  have he : pllErr ((xl + s • eAng) 0) (cexp (s * I) * u2) = pllErr (xl 0) u2 := by
    have : cexp (s * I) * cexp (-(s * I)) = 1 := by rw [← Complex.exp_add]; simp
    rw [h0, pllErr, pllErr, ofReal_add, add_mul, neg_add, Complex.exp_add]
    congr 1
    linear_combination (u2 * cexp (-(xl 0 * I))) * this
  have hP : cexp (s * I) * u2 * conj (p.cur (xl + s • eAng)) = u2 * conj (p.cur xl) := by
    rw [cur_shift, map_mul]
    linear_combination (u2 * conj (p.cur xl)) * hc
  simp only [rows, he, hP, h1, h2]

/-- The rows are smooth in `(x_l, u₂)` where `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_rows {n : WithTop ℕ∞} {xl : Fin 4 → ℝ} {u2 : ℂ}
    (hv : xl 2 ≠ 0) :
    ContDiffAt ℝ n (fun q : (Fin 4 → ℝ) × ℂ => p.rows q.1 q.2) (xl, u2) := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [rows, pllErr, cur, idRef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    fun_prop (disch := exact hv)

/-! ### Reading into the PLL–DC model at a frozen Thevenin source -/

/-- The PLL–DC parameters of the block at the Thevenin source `U e^{jφ}` behind `R + jX`:
`ω_s = ω_g = 1`, `V_dc* = 1`, `V_g = U`, the line `R + jX` (`R`, inductance `X`, no capacitor),
IN-positive current offsets `i_d0 = −i_ff`, `i_q0 = −i_q`, and the three-phase power factor
`3/2` absorbed in the DC link, `C_dc = (3/2) C₂`, `I₀ = (3/2) I_src`. -/
def toPLLDC (U R X : ℝ) : PLLDC.Params where
  ωs := 1
  ωg := 1
  kp := p.kp
  ki := p.ki
  dcLink := ⟨0, 3 / 2 * p.C2, 0⟩
  I0 := 3 / 2 * p.Isrc
  VdcRef := 1
  kpv := p.kpv
  kiv := p.kiv
  Vg := U
  line := ⟨R, X, 0⟩
  iq0 := -p.iq
  id0 := -p.iff
  dcLink_lossless := rfl
  dcLink_noInd := rfl

/-- The port voltage in the frame of the PLL angle at a Thevenin source:
`u₂ e^{−jδ} = (U cos(δ − φ) + R i_d − X i_q) + j(−U sin(δ − φ) + X i_d + R i_q)`. -/
@[tmio M, powerlib_domain] private theorem thevenin_frame (U φ R X : ℝ) (xl : Fin 4 → ℝ) :
    ((U : ℂ) * cexp (φ * I) + ((R : ℂ) + X * I) * p.cur xl) * cexp (-(xl 0 * I)) =
      ((U * Real.cos (xl 0 - φ) + R * p.idRef xl - X * p.iq : ℝ) : ℂ) +
        ((-(U * Real.sin (xl 0 - φ)) + X * p.idRef xl + R * p.iq : ℝ) : ℂ) * I := by
  have h1 : cexp (xl 0 * I) * cexp (-(xl 0 * I)) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : cexp (φ * I) * cexp (-(xl 0 * I)) = cexp (((φ - xl 0 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : cexp (((φ - xl 0 : ℝ) : ℂ) * I) =
      Real.cos (xl 0 - φ) - Real.sin (xl 0 - φ) * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, show φ - xl 0 = -(xl 0 - φ) by ring,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  unfold cur
  simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_neg]
  linear_combination (U : ℂ) * h2 + (U : ℂ) * h3 +
    ((R : ℂ) + X * I) * ((p.idRef xl : ℂ) + p.iq * I) * h1 + (X * p.iq : ℂ) * I_sq

/-- **The GFL at a frozen Thevenin source is the PLL–DC model.** With `u₂ = U e^{jφ} + (R + jX) I₂`
the rows are, for every state, the PLL–DC field of `toPLLDC U R X` transported to the coordinates
`(δ_l, x_p, v₂, x_dc) = (Δθ + φ, x_pll, V_dc, −ξ_v)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem rows_eq_transport (U φ R X : ℝ) (xl : Fin 4 → ℝ) :
    p.rows xl ((U : ℂ) * cexp (φ * I) + ((R : ℂ) + X * I) * p.cur xl) =
      WithLp.ofLp (Dynamics.transportField integratorFlip (WithLp.toLp 2 ![φ, 0, 0, 0])
        (p.toPLLDC U R X).field (WithLp.toLp 2 xl)) := by
  have hw := p.thevenin_frame U φ R X xl
  have hP : (((U : ℂ) * cexp (φ * I) + ((R : ℂ) + X * I) * p.cur xl) * conj (p.cur xl)).re =
      (U * Real.cos (xl 0 - φ) + R * p.idRef xl - X * p.iq) * p.idRef xl +
        (-(U * Real.sin (xl 0 - φ)) + X * p.idRef xl + R * p.iq) * p.iq := by
    have : conj (p.cur xl) = cexp (-(xl 0 * I)) * ((p.idRef xl : ℂ) - p.iq * I) := by
      rw [cur, map_mul, ← Complex.exp_conj, map_add, map_mul, map_mul, conj_ofReal,
        conj_ofReal, conj_I, conj_ofReal, show (xl 0 : ℂ) * -I = -(xl 0 * I) by ring]
      ring
    rw [this, ← mul_assoc, hw]
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hq : pllErr (xl 0) ((U : ℂ) * cexp (φ * I) + ((R : ℂ) + X * I) * p.cur xl) =
      -(U * Real.sin (xl 0 - φ)) + X * p.idRef xl + R * p.iq := by
    rw [pllErr, hw]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  ext i
  fin_cases i <;>
    simp [rows, hq, hP, Dynamics.transportField, toPLLDC, PLLDC.Params.field,
      PLLDC.Params.vgq, PLLDC.Params.vgd, PLLDC.Params.idRef, PLLDC.Params.Rg,
      PLLDC.Params.Xg, PLLDC.Params.Cdc, Passive.SeriesRLC.reactance, idRef,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

end Params

end powerlib.GFL.DCLink.PCCPort
