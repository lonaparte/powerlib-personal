import theorem.GridTiedConverter.GFM.FiveTypes
import theorem.GridTiedConverter.GFM.DroopVSM
import theorem.GridTiedConverter.GFM.VoltageModulationQVFilter
import theorem.GridTiedConverter.GFM.DVOCPump

/-! # The five GFM + GFL systems: links to the library's GFM cores

Three of the five GFM blocks of `GFM.FiveTypes` contain a core the library already has: with the
other states, the grid input and the GFL frozen, the droop's `(δ_g, p_f)` rows are the droop +
LPF core `DroopVSM.droopField`, the VSG rows are the filtered dynamic Q–V core `DynQV.qfieldf`,
and the dVOC's `(δ, v₁, x_I)` rows at `E = 1` are the dVOC core `DVOCCore.field`. The port power
of each core is the network power of the coupled system (`portPower`, `portS`), with the GFL
current frozen.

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
* Matching and PSC: no link lemma; the differences are recorded in `GFM.FiveTypes`.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05), Appendix A and
Appendix B (`models.py`); the cores: `DroopVSM`, `VoltageModulationQVFilter`, `DVOCPump`.

Results.
* `coupledField_inl` — the GFM rows of the coupled field on a split state.
* `Droop.Params.portPower`, `Droop.Params.toDroopVSM`, `Droop.Params.rows_eq_droopField`.
* `VSG.Params.portS`, `VSG.Params.swapEQ`, `VSG.Params.rows_eq_qfieldf`.
* `DVOC.Params.portPower`, `DVOC.Params.toCore`, `DVOC.Params.rows_eq_core`.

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

/-! ### Droop: the droop + LPF core of `DroopVSM` -/

namespace Droop.Params

variable (p : Droop.Params)

/-- The active power `P(θ) = Re S₁` seen by the droop at the angle `θ`, with `q_f`, the grid
input `w` and the GFL state `x_l` frozen. -/
def portPower (c : Coupling) (qf : ℝ) (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  (termPower (p.xf * I) (p.emf ![θ, 0, qf])
    (c.net.i1 (p.emf ![θ, 0, qf]) (gridPhasor w) (c.gfl.cur xl))).re

/-- The droop + LPF data of `DroopVSM`: `K_R = 1/m_p`, `τ_p = 1/ω_c`, `P_ref = P*`, `ω_s = 0`,
and the frozen power map `portPower`. -/
def toDroopVSM (c : Coupling) (qf : ℝ) (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) : DroopVSM :=
  ⟨1 / p.mp, 1 / p.ωc, p.Ps, 0, p.portPower c qf w xl⟩

/-- **The `(δ_g, p_f)` rows are the droop + LPF core.** With `q_f`, the grid input and the GFL
state frozen, the first two rows of the coupled droop field are `DroopVSM.droopField` with
`K_R = 1/m_p`, `τ_p = 1/ω_c` and the port power `portPower`. -/
@[tmio M, powerlib_domain] theorem rows_eq_droopField (c : Coupling) (δ pf qf : ℝ)
    (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) :
    (p.toDroopVSM c qf w xl).droopField (PhasePlane.mk δ pf) =
      PhasePlane.mk (p.field c (Sum.elim ![δ, pf, qf] xl, w) (Sum.inl 0))
        (p.field c (Sum.elim ![δ, pf, qf] xl, w) (Sum.inl 1)) := by
  rw [DroopVSM.droopField, PhasePlane.mk_eq_iff]
  simp only [field, coupledField_inl, toDroopVSM, portPower, rows, emf, block,
    PhasePlane.mk_apply_zero, PhasePlane.mk_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_div,
    div_inv_eq_mul]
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

end powerlib.GFM.FiveTypes
