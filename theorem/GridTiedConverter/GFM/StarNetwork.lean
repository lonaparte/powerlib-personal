import theorem.ParametricResonance.AnglePump

/-! # The quasi-static star network of a GFM, a GFL and the grid

The network of the five-types document: the GFM EMF `e₁` behind `Z₁`, the grid `V e^{jθ_g}`
behind `Z_g`, both at the PCC, and the GFL current `I₂` injected at bus 2, which is connected to
the PCC through `Z_{l2}`. The source's formulas
`u_pcc = (e₁/Z₁ + V e^{jθ_g}/Z_g + I₂)/(1/Z₁ + 1/Z_g)`, `i₁ = (e₁ − u_pcc)/Z₁`,
`u₂ = u_pcc + Z_{l2} I₂` are the unique solution of the circuit's KCL and KVL
(`kcl_kvl_iff`); the GFM sees the Thevenin source `V e^{jθ_g} + Z_g I₂` behind `Z₁ + Z_g`
(`i1_thevenin`, through `PortDisturbance.port_thevenin`); the GFL sees the Thevenin source
`u_th(e₁, V e^{jθ_g})` behind `Z_th = Z₁Z_g/(Z₁ + Z_g) + Z_{l2}` (`u2_thevenin`); and the network
is complex linear, so a joint rotation of all sources rotates every network quantity
(`upcc_smul`, `i1_smul`, `u2_smul`).

Model boundary.
* Balanced three-phase, positive-sequence fundamental phasors in a common frame, quasi-static
  network (no electromagnetic dynamics of `Z₁`, `Z_g`, `Z_{l2}`), any complex impedances (the
  source's are reactances; `Z₁` of the PSC case contains `r_a`).
* Directions: `i₁` flows from the GFM into the PCC, `i_g` from the grid into the PCC, `I₂` from
  bus 2 into the PCC (an injected current). Sources `e₁`, `v_g = V e^{jθ_g}` and `I₂` are inputs of
  the network; their dynamics are in `GFM.FiveTypes`.
* The formulas need `Z₁ ≠ 0`, `Z_g ≠ 0` and `Z₁ + Z_g ≠ 0` (`1/Z₁ + 1/Z_g ≠ 0`); with Lean's
  `x/0 = 0` the definitions are total.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05), §1.1 (统一的降阶
框架, the star network and its three formulas) and Appendix B (`frame.py`, `network`).

Results.
* `StarNet`, `StarNet.upcc`, `StarNet.i1`, `StarNet.ig`, `StarNet.u2` — the network and its
  quantities.
* `kcl_kvl_iff` — `(u, i₁, i_g, u₂)` satisfy the branch laws of `Z₁`, `Z_g`, `Z_{l2}` and the KCL
  at the PCC iff they are the source's formulas.
* `i1_thevenin` — `i₁ = (e₁ − (v_g + Z_g I₂))/(Z₁ + Z_g)`.
* `uth`, `Zth`, `u2_thevenin` — `u₂ = u_th + Z_th I₂`.
* `upcc_smul`, `i1_smul`, `u2_smul` — complex linearity under a joint scaling of the sources.

Corrections.
None: the source's formulas are the KCL/KVL solution of the star circuit as stated.

Family and connection conclusions.
None: static identities of the quasi-static network (domain model identities).
-/

noncomputable section
namespace powerlib.GFM
open Complex

/-- The quasi-static star network: the GFM branch `Z₁` (filter and line) from `e₁` to the PCC,
the grid branch `Z_g`, and the GFL line `Z_{l2}` from bus 2 to the PCC. -/
structure StarNet where
  /-- GFM branch impedance. -/
  Z1 : ℂ
  /-- Grid impedance. -/
  Zg : ℂ
  /-- GFL line impedance. -/
  Zl2 : ℂ

namespace StarNet

variable (n : StarNet)

/-- PCC voltage `u_pcc = (e₁/Z₁ + v_g/Z_g + I₂)/(1/Z₁ + 1/Z_g)`. -/
def upcc (e1 vg I2 : ℂ) : ℂ := (e1 / n.Z1 + vg / n.Zg + I2) / (1 / n.Z1 + 1 / n.Zg)

/-- GFM current into the PCC, `i₁ = (e₁ − u_pcc)/Z₁`. -/
def i1 (e1 vg I2 : ℂ) : ℂ := (e1 - n.upcc e1 vg I2) / n.Z1

/-- Grid current into the PCC, `i_g = (v_g − u_pcc)/Z_g`. -/
def ig (e1 vg I2 : ℂ) : ℂ := (vg - n.upcc e1 vg I2) / n.Zg

/-- Voltage of bus 2, `u₂ = u_pcc + Z_{l2} I₂`. -/
def u2 (e1 vg I2 : ℂ) : ℂ := n.upcc e1 vg I2 + n.Zl2 * I2

/-- **KCL and KVL of the star circuit.** For nonzero `Z₁`, `Z_g` with `Z₁ + Z_g ≠ 0`: the PCC
voltage `u`, the branch currents `i` (GFM) and `j` (grid) into the PCC and the bus-2 voltage `v`
satisfy the branch laws `e₁ − u = Z₁ i`, `v_g − u = Z_g j`, `v − u = Z_{l2} I₂` and the KCL
`i + j + I₂ = 0` iff they are the source's formulas. -/
@[tmio M, powerlib_domain] theorem kcl_kvl_iff (hZ1 : n.Z1 ≠ 0) (hZg : n.Zg ≠ 0)
    (hZ : n.Z1 + n.Zg ≠ 0) {e1 vg I2 u i j v : ℂ} :
    (e1 - u = n.Z1 * i ∧ vg - u = n.Zg * j ∧ v - u = n.Zl2 * I2 ∧ i + j + I2 = 0) ↔
      (u = n.upcc e1 vg I2 ∧ i = n.i1 e1 vg I2 ∧ j = n.ig e1 vg I2 ∧ v = n.u2 e1 vg I2) := by
  have hY : 1 / n.Z1 + 1 / n.Zg ≠ 0 := by
    rw [div_add_div _ _ hZ1 hZg]
    exact div_ne_zero (by rwa [one_mul, mul_one, add_comm]) (mul_ne_zero hZ1 hZg)
  have hu : ∀ u : ℂ, u = n.upcc e1 vg I2 ↔
      (e1 - u) / n.Z1 + (vg - u) / n.Zg + I2 = 0 := fun u => by
    rw [upcc, eq_div_iff hY]
    constructor <;> intro h
    · field_simp
      field_simp at h
      linear_combination -h
    · field_simp at h
      field_simp
      linear_combination -h
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hi : i = (e1 - u) / n.Z1 := by rw [h1]; field_simp
    have hj : j = (vg - u) / n.Zg := by rw [h2]; field_simp
    have hU : u = n.upcc e1 vg I2 := (hu u).2 (by rw [← hi, ← hj, h4])
    refine ⟨hU, ?_, ?_, ?_⟩
    · rw [hi, i1, ← hU]
    · rw [hj, ig, ← hU]
    · rw [u2, ← hU]; linear_combination h3
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [i1]; field_simp
    · rw [ig]; field_simp
    · rw [u2]; ring
    · have h := (hu (n.upcc e1 vg I2)).1 rfl
      rw [i1, ig]
      linear_combination h

/-- The GFM sees the Thevenin source `v_g + Z_g I₂` behind `Z₁ + Z_g`
(`PortDisturbance.port_thevenin`). -/
@[tmio M, powerlib_domain] theorem i1_thevenin (hZ1 : n.Z1 ≠ 0) (hZg : n.Zg ≠ 0)
    (hZ : n.Z1 + n.Zg ≠ 0) (e1 vg I2 : ℂ) :
    n.i1 e1 vg I2 = (e1 - (vg + n.Zg * I2)) / (n.Z1 + n.Zg) := by
  obtain ⟨h1, h2, -, h4⟩ := (n.kcl_kvl_iff hZ1 hZg hZ (e1 := e1) (vg := vg) (I2 := I2)
    (u := n.upcc e1 vg I2) (i := n.i1 e1 vg I2) (j := n.ig e1 vg I2)
    (v := n.u2 e1 vg I2)).2 ⟨rfl, rfl, rfl, rfl⟩
  refine (ParametricResonance.PortDisturbance.port_thevenin hZ h1 ?_).1
  have hj : n.ig e1 vg I2 = -(n.i1 e1 vg I2 + I2) := by linear_combination h4
  rw [hj] at h2
  linear_combination -h2

/-- The open-circuit voltage of bus 2 seen from the GFL,
`u_th = (e₁/Z₁ + v_g/Z_g)/(1/Z₁ + 1/Z_g)`. -/
def uth (e1 vg : ℂ) : ℂ := (e1 / n.Z1 + vg / n.Zg) / (1 / n.Z1 + 1 / n.Zg)

/-- The Thevenin impedance seen from the GFL, `Z_th = 1/(1/Z₁ + 1/Z_g) + Z_{l2}`. -/
def Zth : ℂ := 1 / (1 / n.Z1 + 1 / n.Zg) + n.Zl2

/-- The GFL sees the Thevenin source `u_th` behind `Z_th`: `u₂ = u_th + Z_th I₂`. -/
@[tmio M, powerlib_domain] theorem u2_thevenin (e1 vg I2 : ℂ) :
    n.u2 e1 vg I2 = n.uth e1 vg + n.Zth * I2 := by
  simp only [u2, upcc, uth, Zth]
  ring

/-- Complex linearity: scaling every source by `c` scales the PCC voltage by `c`. -/
@[tmio M, powerlib_domain] theorem upcc_smul (c e1 vg I2 : ℂ) :
    n.upcc (c * e1) (c * vg) (c * I2) = c * n.upcc e1 vg I2 := by
  simp only [upcc]; ring

/-- Complex linearity of the GFM current. -/
@[tmio M, powerlib_domain] theorem i1_smul (c e1 vg I2 : ℂ) :
    n.i1 (c * e1) (c * vg) (c * I2) = c * n.i1 e1 vg I2 := by
  simp only [i1, upcc_smul]; ring

/-- Complex linearity of the bus-2 voltage. -/
@[tmio M, powerlib_domain] theorem u2_smul (c e1 vg I2 : ℂ) :
    n.u2 (c * e1) (c * vg) (c * I2) = c * n.u2 e1 vg I2 := by
  simp only [u2, upcc_smul]; ring

end StarNet

end powerlib.GFM
