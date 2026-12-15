import theorem.GridTiedConverter.GFM.FiveTypes
import theorem.GridTiedConverter.GFM.DroopVSM
import theorem.GridTiedConverter.GFM.VoltageModulationQVFilter
import theorem.GridTiedConverter.GFM.DVOCPump
import theorem.GridTiedConverter.GFM.Matching.MatchingPump
import theorem.GridTiedConverter.GFM.PSCOrbit

/-! # The five GFM + GFL systems: links to the library's GFM cores

Each of the five GFM blocks of `GFM.FiveTypes` contains a core the library already has: with the
other states, the grid input and the GFL frozen, the matching `(θ₁, v_f, v₁, i_s)` rows at a
fixed `q_f` are the matching core `MatchingCore.field`, the droop's `(δ_g, p_f)` rows are the
droop + LPF core `DroopVSM.droopField`, the VSG rows are the filtered dynamic Q–V core
`DynQV.qfieldf`, the dVOC's `(δ, v₁, x_I)` rows at `E = 1` are the dVOC core `DVOCCore.field`,
and the PSC's `(θ₁, p_f, ℓ_d, ℓ_q)` rows at a fixed AVR state are the real `PSCFull` field
`PSCFull.Model.rfield`. The port power of each core is the network power of the coupled system
(`portPower`, `portS`, `toCore`, `toFull`), with the GFL current frozen.

Model boundary.
* The coupled fields of `GFM.FiveTypes` (star network, GFL of `GFL.DCLink.PCCPort`, absolute
  angles, input `(V, θ_g)`); the links freeze the GFL state (droop, VSG) or the GFL current in the
  grid frame, `I₂ = Ĩ e^{jθ_g}` (dVOC), so that the port power is a static map as in the cores.
* Droop: `q_f`, the grid input `w` and `x_l` frozen; `K_R = 1/m_p`, `τ_p = 1/ω_c`, `ω_s = 0`,
  `P_ref = P*`, `P(θ) = Re S₁` (`Droop.Params.portPower`).
* VSG: `θ_g = 0` (the core's input is the voltage magnitude `V`), `x_l` frozen; `ω₀ = ω_b`,
  `D = D_p`, `τ = t_q`, `k_q = n_q`, `ω_q = ω_c`, `E* = V*`, `P + jQ = S₁(δ, E, V)`
  (`VSG.Params.portS`); the state order is `(δ, Δω, P_f, E, Q_f)` (`VSG.Params.swapEQ`).
* dVOC: `E = 1`, `I_in = P₀`; `p(Ψ) = Re{e^{jΨ} ī₁(e^{jΨ}, V, Ĩ)}` (`DVOC.Params.portPower`).
  The `E` row is not part of the core.
* Matching: `q_f`, the grid phasor `v_g` and the GFL current `I₂` frozen, `θ̇_g = 0`,
  `v₁ ≠ 0`. The core's static DC current `i_x(δ)` is the network part of `Re{e₁ī₁}/v₁`: the
  conductance `m_a² Re i₁(1, 0, 0)` is added to `G` and `i_x(θ) = m_a Re{e^{jθ} conj i₁(0, v_g,
  I₂)}` (`Matching.Params.toCore`), with `m_a = m_a(q_f)` frozen. Not covered: the `q_f` row
  (absent from the core), the motion of `m_a` with `q_f`, and the core's relative angle with the
  grid frequency as input (here `θ₁` is absolute and `θ_g` enters through `v_g`).
* PSC: the AVR state `x_v` frozen (constant `E = V* + k_vi x_v`; the core has no AVR row and no
  `|u_{b1}|` measurement), `v_g + Z_g I₂ = V e^{jψ}` frozen, `θ̇_g = 0`. The core's frame angle is
  `δ = θ₁ − ψ`; its impedances are `R_f = 0`, `R_g = Re(Z₁ + Z_g) − r_a`, `X = Im(Z₁ + Z_g)`,
  `X_g = Im(Z₁ + Z_g) − x_f` (`PSC.Params.toFull`); `R_g` may be negative (the core does not
  require a sign). Not covered: the `x_v` row and the complexified coordinates `(δ, p_f, ℓ, ℓ̄)`
  of `PSCFull.Model.field` (the link is to the real field `rfield`, which `PSCOrbit` relates to
  them).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05), Appendix A and
Appendix B (`models.py`); the cores: `Matching/MatchingPump`, `DroopVSM`,
`VoltageModulationQVFilter`, `DVOCPump`, `PSCFull`/`PSCOrbit`.

Results.
* `coupledField_inl` — the GFM rows of the coupled field on a split state.
* `Matching.Params.toCore`, `Matching.Params.rows_eq_core`.
* `Droop.Params.portPower`, `Droop.Params.toDroopVSM`, `Droop.Params.rows_eq_droopField`.
* `VSG.Params.portS`, `VSG.Params.swapEQ`, `VSG.Params.rows_eq_qfieldf`.
* `DVOC.Params.portPower`, `DVOC.Params.toCore`, `DVOC.Params.rows_eq_core`.
* `PSC.Params.toFull`, `PSC.Params.rows_eq_rfield`.

Corrections.
None: the links are exact identities of the fields under the stated freezing.

Family and connection conclusions.
None: static evidence (field identities). The cores' own conclusions apply to the frozen
subsystems only.
-/

noncomputable section
namespace powerlib.GFM.FiveTypes
open Complex ComplexConjugate

variable {k : ℕ}

/-- The GFM rows of the coupled field on a split state. -/
@[tmio M, powerlib_domain] theorem coupledField_inl (B : Block k) (c : Coupling)
    (xm : Fin k → ℝ) (xl : Fin 4 → ℝ) (w : Fin 2 → ℝ) (i : Fin k) :
    coupledField B c (Sum.elim xm xl, w) (Sum.inl i) =
      B.rows xm (c.net.i1 (B.emf xm) (gridPhasor w) (c.gfl.cur xl)) i := rfl

/-- The star-network current is affine in the EMF:
`i₁(e₁, v_g, I₂) = i₁(1, 0, 0) e₁ + i₁(0, v_g, I₂)`. -/
@[tmio M, powerlib_domain] private theorem i1_affine (n : StarNet) (e1 vg I2 : ℂ) :
    n.i1 e1 vg I2 = n.i1 1 0 0 * e1 + n.i1 0 vg I2 := by
  simp only [StarNet.i1, StarNet.upcc]; ring

/-! ### Matching: the matching core of `MatchingPump` -/

namespace Matching.Params

variable (p : Matching.Params)

/-- The matching core of `MatchingPump` seen by the `(θ₁, v_f, v₁, i_s)` rows at a frozen `q_f`,
grid phasor `v_g` and GFL current `I₂`: the conductance `G' = G + m_a² Re i₁(1, 0, 0)` and the
DC current `i_x(θ) = m_a Re{e^{jθ} conj i₁(0, v_g, I₂)}` (`m_a = m_a(q_f)`). -/
def toCore (c : Coupling) (qf : ℝ) (vg I2 : ℂ) : GFM.Matching.MatchingCore :=
  ⟨p.ωb, p.ωf, p.C1, p.G + p.ma qf ^ 2 * (c.net.i1 1 0 0).re, p.kdc, p.τ, p.Istar,
    fun θ => p.ma qf * (cexp (θ * I) * conj (c.net.i1 0 vg I2)).re⟩

/-- **The matching rows at a frozen `q_f` are the matching core.** With `q_f`, the grid phasor
`v_g` and the GFL current `I₂` frozen, and `v₁ ≠ 0`, the `(θ₁, v_f, v₁, i_s)` rows of the matching
block are `MatchingCore.field 0` (no grid-frequency input) of `toCore`: the network part of the
DC current `Re{e₁ī₁}/v₁` with `e₁ = m_a v₁ e^{jθ₁}` splits into the conductance
`m_a² Re i₁(1, 0, 0) v₁` and the angle-dependent `i_x(θ₁)`. -/
@[tmio M, powerlib_domain] theorem rows_eq_core (c : Coupling) (qf : ℝ) (vg I2 : ℂ)
    (x : Dynamics.State 4) (hv : x 2 ≠ 0) :
    (p.toCore c qf vg I2).field 0 x = WithLp.toLp 2 (fun i : Fin 4 =>
      p.rows ![x 0, x 1, x 2, x 3, qf] (c.net.i1 (p.emf ![x 0, x 1, x 2, x 3, qf]) vg I2)
        i.castSucc) := by
  have hP : (termPower 0 (p.emf ![x 0, x 1, x 2, x 3, qf])
      (c.net.i1 (p.emf ![x 0, x 1, x 2, x 3, qf]) vg I2)).re =
      p.ma qf ^ 2 * (c.net.i1 1 0 0).re * x 2 ^ 2 +
        p.ma qf * x 2 * (cexp (x 0 * I) * conj (c.net.i1 0 vg I2)).re := by
    have hr := SpecialFunctions.rot_mul_conj (x 0)
    rw [i1_affine, termPower]
    simp only [emf, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, sub_zero, map_add, map_mul,
      Complex.conj_ofReal]
    have e : ((p.ma qf * x 2 : ℝ) : ℂ) * cexp (x 0 * I) *
        (conj (c.net.i1 1 0 0) * (((p.ma qf * x 2 : ℝ) : ℂ) * conj (cexp (x 0 * I))) +
          conj (c.net.i1 0 vg I2)) =
        ((p.ma qf * x 2 : ℝ) : ℂ) ^ 2 * conj (c.net.i1 1 0 0) * (cexp (x 0 * I) *
          conj (cexp (x 0 * I))) +
        ((p.ma qf * x 2 : ℝ) : ℂ) * (cexp (x 0 * I) * conj (c.net.i1 0 vg I2)) := by ring
    rw [e, hr, mul_one, add_re, ← ofReal_pow, re_ofReal_mul, re_ofReal_mul, conj_re]
    ring
  ext i
  fin_cases i <;>
    simp [GFM.Matching.MatchingCore.field, toCore, rows, hP]
  field_simp
  ring

end Matching.Params

/-! ### Droop: the droop + LPF core of `DroopVSM` -/

namespace Droop.Params

variable (p : Droop.Params)

/-- The active power `P(θ) = Re S₁` seen by the droop at the angle `θ`, with `q_f`, the grid
input `w` and the GFL state `x_l` frozen. -/
def portPower (c : Coupling) (qf : ℝ) (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  (termPower (p.xf * I) (p.emf ![θ, 0, qf])
    (c.net.i1 (p.emf ![θ, 0, qf]) (gridPhasor w) (c.gfl.cur xl))).re

/-- The droop + LPF data of `DroopVSM`: `K_R = 1/m_p`, `τ_p = 1/ω_c`, `P_ref = P*`, `ω_s = 0`,
and the frozen power map `portPower`: the PSC loop `PSCCore.droopVSM` (`k = m_p`, `ω_f = ω_c`)
at `θ = 0`. -/
def toDroopVSM (c : Coupling) (qf : ℝ) (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) : DroopVSM :=
  (⟨p.mp, p.ωc, p.Ps, p.portPower c qf w xl⟩ : PSCCore).droopVSM 0

/-- **The `(δ_g, p_f)` rows are the droop + LPF core.** With `q_f`, the grid input and the GFL
state frozen, the first two rows of the coupled droop field are `DroopVSM.droopField` with
`K_R = 1/m_p`, `τ_p = 1/ω_c` and the port power `portPower`. -/
@[tmio M, powerlib_domain] theorem rows_eq_droopField (c : Coupling) (δ pf qf : ℝ)
    (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) :
    (p.toDroopVSM c qf w xl).droopField (PhasePlane.mk δ pf) =
      PhasePlane.mk (p.field c (Sum.elim ![δ, pf, qf] xl, w) (Sum.inl 0))
        (p.field c (Sum.elim ![δ, pf, qf] xl, w) (Sum.inl 1)) := by
  rw [DroopVSM.droopField, PhasePlane.mk_eq_iff]
  simp only [field, coupledField_inl, toDroopVSM, PSCCore.droopVSM, sub_zero, portPower, rows,
    emf, block, PhasePlane.mk_apply_zero, PhasePlane.mk_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_inv_eq_mul]
  constructor <;> ring

end Droop.Params

/-! ### VSG: the filtered dynamic Q–V core of `VoltageModulationQVFilter` -/

namespace VSG.Params

variable (p : VSG.Params)

/-- The port powers `P + jQ = S₁` seen by the VSG at `((δ, E), V)` with `θ_g = 0` and the GFL
state `x_l` frozen. -/
def portS (c : Coupling) (xl : Fin 4 → ℝ) (r : (ℝ × ℝ) × ℝ) : ℂ :=
  termPower (p.xf * I) ((r.1.2 : ℂ) * cexp (r.1.1 * I))
    (c.net.i1 ((r.1.2 : ℂ) * cexp (r.1.1 * I)) (r.2 : ℂ) (c.gfl.cur xl))

/-- The order `(δ, Δω, P_f, E, Q_f)` of the library's core from `(δ_v, Δω, p_f, q_f, E)`. -/
abbrev swapEQ : Equiv.Perm (Fin 5) := Equiv.swap 3 4

/-- **The VSG rows are the filtered dynamic Q–V core.** At `θ_g = 0`, with the GFL state frozen,
the VSG rows, read in the order `(δ, Δω, P_f, E, Q_f)`, are `DynQV.qfieldf` with `ω₀ = ω_b`,
`D = D_p`, `τ = t_q`, `k_q = n_q`, `ω_q = ω_c`, `E* = V*` and the port maps
`P = Re portS`, `Q = Im portS` (the other coefficients of `DynQV`, derivatives at a point, are
not used by the field; here those of `portCore` at `((0, 0), 0)`). -/
@[tmio M, powerlib_domain] theorem rows_eq_qfieldf (c : Coupling) (xm : Fin 5 → ℝ)
    (xl : Fin 4 → ℝ) (V : ℝ) :
    (fun i => p.field c (Sum.elim xm xl, ![V, 0]) (Sum.inl (swapEQ i))) =
      (VoltageModulation.DynQV.portCore p.ωb p.H p.Dp p.ωc p.tq p.nq
        (fun r => (p.portS c xl r).re) (fun r => (p.portS c xl r).im) ((0, 0), 0)).qfieldf p.ωc
        (fun r => (p.portS c xl r).re) (fun r => (p.portS c xl r).im) p.Ps p.Vs p.Qs
        (xm ∘ swapEQ, V) := by
  have hg : gridPhasor ![V, 0] = (V : ℂ) := by simp [gridPhasor]
  funext i
  fin_cases i <;>
    simp [field, coupledField_inl, rows, emf, block, portS, hg,
      VoltageModulation.DynQV.qfieldf, VoltageModulation.DynQV.portCore,
      VoltageModulation.DynQV.port, Equiv.swap_apply_of_ne_of_ne]
  ring

end VSG.Params

/-! ### dVOC: the dVOC core of `DVOCPump` -/

namespace DVOC.Params

variable (p : DVOC.Params)

/-- The port power `p(Ψ) = Re{e^{jΨ} ī₁}` of a unit EMF at the angle `Ψ` relative to the grid
voltage `V`, with the GFL current `Ĩ` frozen in the grid frame. -/
def portPower (c : Coupling) (V : ℝ) (Ic : ℂ) (Ψ : ℝ) : ℝ :=
  (termPower 0 (cexp (Ψ * I)) (c.net.i1 (cexp (Ψ * I)) V Ic)).re

/-- The dVOC core of `DVOCPump` with the port power `portPower`. -/
def toCore (c : Coupling) (V : ℝ) (Ic : ℂ) : DVOCCore :=
  ⟨p.η, p.C1, p.P0, p.kp1, p.ki1, portPower c V Ic⟩

/-- **The `(δ, v₁, x_I)` rows at `E = 1` are the dVOC core.** With the DC source `I_in = P₀`, the
amplitude frozen at `E = 1` and the GFL current frozen in the grid frame, `I₂ = Ĩ e^{jθ_g}`, the
`δ`, `v₁` and `x_I` rows of the dVOC block are `DVOCCore.field θ_g` with the port power
`p(δ − θ_g) = portPower`; the rotation of the network (`StarNet.i1_smul`) makes the power a
function of the relative angle. -/
@[tmio M, powerlib_domain] theorem rows_eq_core (c : Coupling) (hI : p.Iin = p.P0)
    (δ v xI θ V : ℝ) (Ic : ℂ) :
    (p.toCore c V Ic).field θ (Dynamics.mk3 δ v xI) =
      Dynamics.mk3
        (p.rows ![δ, 1, v, xI] (c.net.i1 (emf ![δ, 1, v, xI]) ((V : ℂ) * cexp (θ * I))
          (cexp (θ * I) * Ic)) 0)
        (p.rows ![δ, 1, v, xI] (c.net.i1 (emf ![δ, 1, v, xI]) ((V : ℂ) * cexp (θ * I))
          (cexp (θ * I) * Ic)) 2)
        (p.rows ![δ, 1, v, xI] (c.net.i1 (emf ![δ, 1, v, xI]) ((V : ℂ) * cexp (θ * I))
          (cexp (θ * I) * Ic)) 3) := by
  have he : emf ![δ, 1, v, xI] = cexp (θ * I) * cexp (((δ - θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; simp [emf]; ring_nf
  have hp : (termPower 0 (emf ![δ, 1, v, xI]) (c.net.i1 (emf ![δ, 1, v, xI])
      ((V : ℂ) * cexp (θ * I)) (cexp (θ * I) * Ic))).re = portPower c V Ic (δ - θ) := by
    rw [he, mul_comm (V : ℂ), StarNet.i1_smul, termPower_rot, portPower]
  apply Dynamics.state3_ext <;>
    simp only [DVOCCore.field, toCore, Dynamics.mk3_zero, Dynamics.mk3_one, Dynamics.mk3_two,
      rows, Pset, hp, hI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  ring

end DVOC.Params

/-! ### PSC: the real field of `PSCFull` (`PSCOrbit`) -/

namespace PSC.Params

variable (p : PSC.Params)

/-- The `PSCFull` model seen by the `(θ₁, p_f, ℓ_d, ℓ_q)` rows at a frozen AVR state `x_v`:
`k = k_psc`, `E = V* + k_vi x_v`, `R_f = 0`, `R_g = Re(Z₁ + Z_g) − r_a`, `X = Im(Z₁ + Z_g)`,
`X_g = Im(Z₁ + Z_g) − x_f` (the PCC of `PSCFull` is the terminal `u_{b1}` behind `r_a + jx_f`), the
grid magnitude `V` set by `PSCFull.Model.withV`. -/
def toFull (c : Coupling) (xv : ℝ) : PSCFull.Model :=
  ⟨p.kpsc, p.ωf, p.αd, p.ra, p.Vs + p.kvi * xv, 0, 0, (c.net.Z1 + c.net.Zg).re - p.ra,
    (c.net.Z1 + c.net.Zg).im, (c.net.Z1 + c.net.Zg).im - p.xf⟩

/-- **The PSC rows at a frozen AVR state are the `PSCFull` field.** Let the Thevenin source of
the network be `v_g + Z_g I₂ = V e^{jψ}` (grid phasor and GFL current frozen). With `x_v` frozen,
the `(θ₁, p_f, ℓ_d, ℓ_q)` rows of the PSC block at `ℓ = ℓ_d + jℓ_q` are the real field
`PSCFull.Model.rfield` of `toFull` at the frame angle `δ = θ₁ − ψ` and the magnitude `V`: the
network current and the terminal voltage are those of `PSCFull` rotated by `e^{jθ₁}`. -/
@[tmio M, powerlib_domain] theorem rows_eq_rfield (c : Coupling) (hZ1 : c.net.Z1 ≠ 0)
    (hZg : c.net.Zg ≠ 0) (hZ : c.net.Z1 + c.net.Zg ≠ 0) (xv : ℝ) {vg I2 : ℂ} {V ψ : ℝ}
    (hU : vg + c.net.Zg * I2 = V * cexp (ψ * I)) (θ pf ℓd ℓq : ℝ) :
    (p.toFull c xv).rfield p.Ps (![θ - ψ, pf, ℓd, ℓq], V) = fun i =>
      p.rows ![θ, pf, xv, ℓd, ℓq] (c.net.i1 (p.emf ![θ, pf, xv, ℓd, ℓq]) vg I2)
        (![0, 1, 3, 4] i) := by
  set M := (p.toFull c xv).withV V with hM
  set xm : Fin 5 → ℝ := ![θ, pf, xv, ℓd, ℓq] with hxm
  set i1 := c.net.i1 (p.emf xm) vg I2 with hi1
  set ℓ : ℂ := (ℓd : ℂ) + I * (ℓq : ℂ) with hℓ
  have hell : ell xm = ℓ := by simp [ell, hxm, hℓ]; ring
  have hZM : M.Z = c.net.Z1 + c.net.Zg := by
    apply Complex.ext <;> simp [hM, toFull, PSCFull.Model.withV, PSCFull.Model.Z,
      SpecialFunctions.imp]
  have hZgM : M.Zg = c.net.Z1 + c.net.Zg - ((p.ra : ℂ) + p.xf * I) := by
    apply Complex.ext <;> simp [hM, toFull, PSCFull.Model.withV, PSCFull.Model.Zg,
      SpecialFunctions.imp]
  have hrot : cexp (θ * I) * cexp (-(θ * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hφ : M.φ ((θ - ψ : ℝ) : ℂ) = V * cexp (ψ * I) * cexp (-(θ * I)) := by
    simp only [PSCFull.Model.φ, SpecialFunctions.phasorConj, hM, toFull, PSCFull.Model.withV,
      mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hE : M.E = p.Vs + p.kvi * xv := by simp [hM, toFull, PSCFull.Model.withV]
  have hra : M.ra = p.ra := by simp [hM, toFull, PSCFull.Model.withV]
  have h0 : xm 0 = θ := by simp [hxm]
  have h2 : xm 2 = xv := by simp [hxm]
  have hcur : M.cur ((θ - ψ : ℝ) : ℂ) ℓ = i1 * cexp (-(θ * I)) := by
    rw [hi1, c.net.i1_thevenin hZ1 hZg hZ, hU, PSCFull.Model.cur, hZM, hφ]
    rw [hE, hra, emf, hell, h0, h2, div_mul_eq_mul_div, sub_mul, mul_assoc _ (cexp (θ * I)),
      hrot, mul_one, mul_assoc]
  have hvolt : M.volt ((θ - ψ : ℝ) : ℂ) ℓ = p.ub1 xm i1 * cexp (-(θ * I)) := by
    have hZ' : M.Z ≠ 0 := hZM ▸ hZ
    have hφ' : M.φ ((θ - ψ : ℝ) : ℂ) = M.E + M.ra * ℓ - M.Z * M.cur ((θ - ψ : ℝ) : ℂ) ℓ := by
      rw [PSCFull.Model.cur]; field_simp; ring
    rw [PSCFull.Model.volt, hφ', hcur, hZgM, hZM, ub1, emf, hell, h0, h2, hE, hra]
    linear_combination (-(((p.Vs + p.kvi * xv : ℝ) : ℂ) + p.ra * ℓ)) * hrot
  have hc : conj (cexp (-(θ * I))) = cexp (θ * I) := by
    rw [← Complex.exp_conj]; simp
  have hS : termPower ((p.ra : ℂ) + p.xf * I) (p.emf xm) i1 =
      M.volt ((θ - ψ : ℝ) : ℂ) ℓ * conj (M.cur ((θ - ψ : ℝ) : ℂ) ℓ) := by
    rw [hvolt, hcur, termPower, map_mul, hc, ← ub1]
    linear_combination (-(p.ub1 xm i1 * conj i1)) * hrot
  have hD : p.ellDot xm i1 = (p.αd : ℂ) * (M.cur ((θ - ψ : ℝ) : ℂ) ℓ - ℓ) := by
    rw [ellDot, hcur, hell, h0]
  have hk : (p.toFull c xv).k = p.kpsc := rfl
  have hωf : (p.toFull c xv).ωf = p.ωf := rfl
  have hαd : (p.toFull c xv).αd = p.αd := rfl
  rw [hM, hℓ] at hS hD
  funext i
  fin_cases i
  · simp [PSCFull.Model.rfield, rows, hk, hxm]
  · show p.ωf * ((((p.toFull c xv).withV V).volt ((θ - ψ : ℝ) : ℂ) ((ℓd : ℂ) + I * (ℓq : ℂ)) *
        conj (((p.toFull c xv).withV V).cur ((θ - ψ : ℝ) : ℂ) ((ℓd : ℂ) + I * (ℓq : ℂ)))).re -
        pf) = p.rows xm i1 1
    rw [← hS]
    simp [rows, hxm]
  · simp only [PSCFull.Model.rfield, rows, hαd, hD]
    simp [hxm]
  · simp only [PSCFull.Model.rfield, rows, hαd, hD]
    simp [hxm]

end PSC.Params

end powerlib.GFM.FiveTypes
