import theorem.GridTiedConverter.GFM.StarNetwork
import theorem.GridTiedConverter.GFL.DCLink.PCCPort

/-! # The five GFM + GFL systems: coupled fields, rotation invariance and smoothness

The reduced models of the five-types document: a GFM block (matching, droop, VSG, dVOC, PSC)
and the GFL of `GFL.DCLink.PCCPort`, coupled through the quasi-static star network `StarNet`,
as fields `f(x, (V, θ_g))` on real states with absolute angles referred to the grid frame. A GFM
block is its EMF `e₁(x_m)` and its rows `f_m(x_m, i₁)` (`Block`); `coupledField` solves the network
for `i₁` and `u₂` and stacks the GFM rows and the GFL rows. Rotation invariance is proved once for
every block whose EMF rotates with its angle and whose rows are invariant under the joint rotation
(`coupledField_shift`); each model discharges these two conditions (`emf_shift`, `rows_shift`)
and gets `field_shift`, the hypothesis `hinv` of the generic angle-pump theorems
(`ForcedOrbit.fderivW_shift`: `∂f/∂θ_g = −A₀ e_ang`; `AnglePump.forced_angle`: the forced
response; `AnglePump.orbit_angle_stable`, `orbit_angle_unstable`: principal resonance;
`AnglePump.orbit_angle_combination_stable`, `orbit_angle_combination_unstable`: combination
resonance). `contDiffAt_field` is the smoothness hypothesis `hF` of the same theorems. Both are
discharged once for every block (`angle_principal`, `angle_combination`, through the eigen-data
versions `AnglePump.orbit_angle_eig`, `orbit_angle_combination_eig`), and each model has a
principal and a combination instance (`principal`, `combination`) whose only hypotheses are the
equilibrium, the nondegeneracy (`v₁ ≠ 0`, `E ≠ 0`, `v₂ ≠ 0`, `u_{b1} ≠ 0`) and the modal data
at the (numerical) operating point.

Model boundary.
* State `x = x_m ⊕ x_l : Fin k ⊕ Fin 4 → ℝ` (GFM states, then `(δ_l, x_p, v₂, x_dc)` of the GFL),
  input `w = (V, θ_g) : Fin 2 → ℝ` with the grid phasor `V e^{jθ_g}` (`gridPhasor`; the channels
  `uMag`, `uAng` of `ForcedOrbit.gridSrc`); the pump is `θ_g = ε cos ω_p t`, an additive input.
  Continuous time, balanced positive-sequence phasors, quasi-static network, ideal GFL current
  loop. Parameters are variables (`Params` of each model), not the calibrated values.
* The GFM blocks follow `models.py` (Appendix A), with `S₁ = u_{b1} ī₁` at the terminal behind the
  filter reactance (`termPower`), and `e_ang` the indicator of `θ₁`/`δ`/`δ_v`/`δ_g` and `δ_l`
  (`angDir`):
  - matching `[θ₁, v_f, v₁, i_s, q_f]`: `θ̇₁ = ω_b(v_f − 1)`, `v̇_f = ω_f(v₁ − v_f)`,
    `C₁v̇₁ = i_s − Gv₁ − Re{e₁ī₁}/v₁`, `τi̇_s = I* − k_dc(v₁ − 1) − i_s`, `q̇_f = ω_q(Im S₁ − q_f)`,
    `e₁ = m_a v₁ e^{jθ₁}`, `m_a = m_{a0} − n_q q_f` (source: `1.04 − 0.05 q_f`);
  - droop `[δ_g, p_f, q_f]`: `δ̇_g = m_p(P* − p_f)`, `ṗ_f = ω_c(Re S₁ − p_f)`,
    `q̇_f = ω_c(Im S₁ − q_f)`, `e₁ = [V* + n_q(Q* − q_f)] e^{jδ_g}`;
  - VSG `[δ_v, Δω, p_f, q_f, E]`: `δ̇_v = ω_bΔω`, `2HΔω̇ = P* − p_f − D_pΔω`, the two filters as
    for the droop, `t_qĖ = V* + n_q(Q* − q_f) − E`, `e₁ = E e^{jδ_v}`;
  - dVOC `[δ, E, v₁, x_I]`: `δ̇ = η(P* − p/E²)`, `Ė = −ηq/E + ηα(1 − E²)E`, `C₁v̇₁ = I_in − p/v₁`,
    `ẋ_I = v₁ − 1`, `P* = P₀ + k_{p1}(v₁ − 1) + k_{i1}x_I`, `p + jq = e₁ī₁`, `e₁ = E e^{jδ}`;
  - PSC `[θ₁, p_f, x_v, ℓ_d, ℓ_q]`: `θ̇₁ = k_psc(P* − p_f)`, `ṗ_f = ω_f(Re S₁ − p_f)`,
    `ẋ_v = V* − |u_{b1}|`, `ℓ̇ = α_d(i₁e^{−jθ₁} − ℓ)`, `e₁ = (E + r_aℓ)e^{jθ₁}`,
    `E = V* + k_vi x_v`,
    `u_{b1} = e₁ − (r_a + jx_f)i₁` (the network `Z₁` of this case contains `r_a`).
* The fields contain `1/v₁` (matching, dVOC), `1/E` (dVOC), `1/v₂` (GFL) and `|u_{b1}|` (PSC);
  with Lean's `x/0 = 0` they are total and they are smooth where these are nonzero
  (`contDiffAt_field`).
* Relation to the library's cores (the links are in `GFM.FiveTypesLinks`):
  - droop: the `(δ_g, p_f)` rows with `q_f`, the grid and the GFL frozen are `DroopVSM.droopField`
    with `K_R = 1/m_p`, `τ_p = 1/ω_c`. The library's `DroopTwoFilter`/`DroopPump` core has two
    power filters (measurement and droop low-pass) and no Q–V loop; this one has a single
    low-pass on `P` and on `Q` and a Q droop on the EMF amplitude.
  - VSG: at `θ_g = 0` with the GFL frozen the rows are `DynQV.qfieldf`
    (`VoltageModulationQVFilter`, the five-state VSG with a Q filter) in the order
    `(δ, Δω, P_f, E, Q_f)`, with `ω_q = ω_c`.
  - dVOC: at `E = 1`, `I_in = P₀`, with the GFL current frozen in the grid frame, the
    `(δ, v₁, x_I)` rows are `DVOCCore.field` (`DVOCPump`); this model keeps the amplitude `E`
    with the dVOC amplitude law, `p/E²` in the angle row and a separate `I_in`.
  - matching: `Matching/MatchingPump` uses the relative angle, the grid frequency as input and a
    static DC current `i_x(δ)`, and excludes `E = m_a v` and the `q_f` loop; here the EMF is
    `m_a v₁ e^{jθ₁}` with the `q_f`-dependent `m_a` and the `q_f` filter, the angle is absolute and
    the DC current is `Re{e₁ī₁}/v₁` through the network. At a frozen `q_f`, grid and GFL current
    the `(θ₁, v_f, v₁, i_s)` rows are `MatchingCore.field 0` with `G + m_a² Re i₁(1, 0, 0)` and
    `i_x(θ) = m_a Re{e^{jθ} conj i₁(0, v_g, I₂)}` (`Matching.Params.rows_eq_core`).
  - PSC: `PSCFull` works in the converter frame in complexified coordinates `(δ, p_f, ℓ, ℓ̄)`
    with a constant `E` (no AVR) and the angle input `−θ̇_g`; here the angle is absolute, `ℓ` is
    real `(ℓ_d, ℓ_q)`, and the AVR integrator `x_v` with `E = V* + k_vi x_v` and the `|u_{b1}|`
    measurement are added. At a frozen `x_v` and Thevenin source `V e^{jψ}` the
    `(θ₁, p_f, ℓ_d, ℓ_q)` rows are the real `PSCFull` field at `δ = θ₁ − ψ`
    (`PSC.Params.rows_eq_rfield`).
  - GFL: at a frozen GFM state the GFL rows are the PLL–DC model of `GFL.DCLink.FourState` at the
    Thevenin source `u_th(e₁, v_g)` behind `Z_th` (`gflRows_eq_transport`); in the coupled system
    that source moves with the GFM states and `θ_g` (PCC coupling, not a stiff grid).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05), §1.1 (统一的降阶
框架: star network, GFL, the pump as an additive input), §1.3 (GFM-row share of the coupling
coefficient), Appendix A (各类 GFM 的降阶方程), Appendix B (`frame.py`: `network`, `gfl`,
`gfl_rhs`, `System`; `models.py`: `f_matching`, `f_droop`, `f_vsg`, `f_dvoc`, `f_psc`).

Results.
* `gridPhasor`, `Block`, `Coupling`, `gfmPart`, `gflPart`, `i1At`, `u2At`, `coupledField`,
  `angDir` — the coupled field of a GFM block.
* `rot_mul_conj`, `termPower`, `termPower_rot`, `norm_rot`, `shift_apply_zero`,
  `shift_apply_of_ne` — rotations of the phasor quantities and of the angle state.
* `coupledField_shift` — rotation invariance of every coupled field whose block satisfies the
  two rotation conditions; `contDiffAt_coupledField` — smoothness from the block's smoothness and
  `v₂ ≠ 0`.
* `gflRows_eq_transport` — the GFL rows at a frozen GFM state are the PLL–DC model.
* `gfmRows`, `gflRows`, `gfmRows_compl`, `gfm_gfl_rowPart` — the GFM-row part and the GFL-row
  part of `g` add to `g`, and their shares to one (`AnglePump.rowShare`).
* For each model `Matching`, `Droop`, `VSG`, `DVOC`, `PSC`: `Params`, `emf`, `rows`, `block`,
  `field` (with `Matching.Params.ma`, `DVOC.Params.Pset`, `PSC.Params.ell`, `PSC.Params.ub1`,
  `PSC.Params.ellDot`), `emf_shift`, `rows_shift`, `field_shift` (rotation invariance),
  `contDiffAt_field` (smoothness).
* `angle_principal`, `angle_combination` — the principal and the combination resonance of the
  forced orbit of any coupled field under `θ_g = ε Re{θ̂ e^{jωt}}`, end to end from the block's
  rotation conditions and smoothness and the modal data (`AnglePump.orbit_angle_eig`,
  `AnglePump.orbit_angle_combination_eig`).
* For each model: `principal`, `combination` (e.g. `Matching.Params.principal`,
  `PSC.Params.combination`) — the two end-to-end statements with hypotheses equilibrium,
  nondegeneracy and modal data only.

Corrections.
None: the coupled fields are those of `models.py`; where the text and the scripts differ the
scripts are followed: the VSG's `S₁` is taken in the script behind `x_fv = x_f + 0.10` (the text
writes `x_f`); with the reactance a parameter both are this model. The matching script writes
`m_a = 1.04 + 0.05(0 − q_f)`, the text `1.04 − 0.05 q_f` (the same law).

Family and connection conclusions.
None: model definitions and static evidence (rotation invariance, smoothness, links to the cores);
no model family is defined. The behavioural statements are the generic theorems of `AnglePump`
applied to these fields (`angle_principal`, `angle_combination` and the per-model `principal`,
`combination`); the modal data at the operating points are numerical evidence of the source.
-/

noncomputable section
namespace powerlib.GFM.FiveTypes
open Complex ComplexConjugate
open powerlib.ParametricResonance.ForcedOrbit (uAng)
open powerlib.GFL.DCLink (PCCPort.Params PCCPort.eAng)

/-! ### The coupled field of a GFM block, the star network and the GFL -/

/-- The grid phasor `V e^{jθ_g}` of the input `w = (V, θ_g)`. -/
def gridPhasor (w : Fin 2 → ℝ) : ℂ := (w 0 : ℂ) * cexp (w 1 * I)

/-- A GFM block with `k` states: its EMF `e₁(x_m)`, its rows `f_m(x_m, i₁)` as functions of its
states and of the current `i₁` it delivers into the network, and the direction `ang` of its
absolute angle states. -/
structure Block (k : ℕ) where
  /-- The EMF behind `Z₁`. -/
  emf : (Fin k → ℝ) → ℂ
  /-- The GFM rows at the delivered current. -/
  rows : (Fin k → ℝ) → ℂ → Fin k → ℝ
  /-- The angle direction. -/
  ang : Fin k → ℝ

/-- The network and the GFL shared by the five systems. -/
structure Coupling where
  /-- The star network. -/
  net : StarNet
  /-- The GFL block. -/
  gfl : PCCPort.Params

variable {k : ℕ}

/-- The GFM states of a coupled state. -/
def gfmPart (x : Fin k ⊕ Fin 4 → ℝ) : Fin k → ℝ := fun i => x (Sum.inl i)

/-- The GFL states of a coupled state. -/
def gflPart (x : Fin k ⊕ Fin 4 → ℝ) : Fin 4 → ℝ := fun i => x (Sum.inr i)

/-- The GFM current `i₁` at the coupled state and the input. -/
def i1At (B : Block k) (c : Coupling) (q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) : ℂ :=
  c.net.i1 (B.emf (gfmPart q.1)) (gridPhasor q.2) (c.gfl.cur (gflPart q.1))

/-- The GFL port voltage `u₂` at the coupled state and the input. -/
def u2At (B : Block k) (c : Coupling) (q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) : ℂ :=
  c.net.u2 (B.emf (gfmPart q.1)) (gridPhasor q.2) (c.gfl.cur (gflPart q.1))

/-- The coupled field `f(x, (V, θ_g))`: the GFM rows at `i₁` and the GFL rows at `u₂`, with the
network solved quasi-statically (`StarNet`). -/
def coupledField (B : Block k) (c : Coupling) (q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    Fin k ⊕ Fin 4 → ℝ :=
  Sum.elim (B.rows (gfmPart q.1) (i1At B c q)) (c.gfl.rows (gflPart q.1) (u2At B c q))

/-- The indicator `e_ang` of the absolute angle states of the coupled system. -/
def angDir (B : Block k) : Fin k ⊕ Fin 4 → ℝ := Sum.elim B.ang PCCPort.eAng

/-- `e^{js} \overline{e^{js}} = 1`. -/
@[tmio T, powerlib_foundation] theorem rot_mul_conj (s : ℝ) :
    cexp (s * I) * conj (cexp (s * I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  exact Complex.exp_zero

/-- **Rotation invariance of the coupled field.** If the GFM EMF rotates with its angle states
and its rows are invariant under the joint rotation of its angles and of `i₁`, the coupled field
is invariant under the joint shift of every absolute angle state and of `θ_g`. -/
@[tmio M, powerlib_domain] theorem coupledField_shift (B : Block k) (c : Coupling)
    (hemf : ∀ xm (s : ℝ), B.emf (xm + s • B.ang) = cexp (s * I) * B.emf xm)
    (hrows : ∀ xm i (s : ℝ), B.rows (xm + s • B.ang) (cexp (s * I) * i) = B.rows xm i)
    (q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) :
    coupledField B c (q + s • (angDir B, uAng)) = coupledField B c q := by
  have hm : gfmPart (q + s • (angDir B, uAng)).1 = gfmPart q.1 + s • B.ang := by
    funext i; simp [gfmPart, angDir]
  have hl : gflPart (q + s • (angDir B, uAng)).1 = gflPart q.1 + s • PCCPort.eAng := by
    funext i; simp [gflPart, angDir]
  have hg : gridPhasor (q + s • (angDir B, uAng)).2 = cexp (s * I) * gridPhasor q.2 := by
    simp only [gridPhasor, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, uAng]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, add_zero,
      mul_one, ofReal_add, add_mul, Complex.exp_add]
    ring
  have hi : i1At B c (q + s • (angDir B, uAng)) = cexp (s * I) * i1At B c q := by
    rw [i1At, hm, hl, hg, hemf, PCCPort.Params.cur_shift, StarNet.i1_smul, i1At]
  have hu : u2At B c (q + s • (angDir B, uAng)) = cexp (s * I) * u2At B c q := by
    rw [u2At, hm, hl, hg, hemf, PCCPort.Params.cur_shift, StarNet.u2_smul, u2At]
  rw [coupledField, coupledField, hi, hu, hm, hl, hrows, PCCPort.Params.rows_shift]

/-- **Smoothness of the coupled field.** Where the GFM EMF and rows are `Cⁿ` and the DC-link
voltage of the GFL is nonzero, the coupled field is `Cⁿ`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_coupledField {n : WithTop ℕ∞} (B : Block k)
    (c : Coupling) {q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)}
    (hemf : ContDiffAt ℝ n B.emf (gfmPart q.1))
    (hrows : ContDiffAt ℝ n (fun p : (Fin k → ℝ) × ℂ => B.rows p.1 p.2) (gfmPart q.1, i1At B c q))
    (hv : q.1 (Sum.inr 2) ≠ 0) : ContDiffAt ℝ n (coupledField B c) q := by
  have hxm : ContDiff ℝ n (fun q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) => gfmPart q.1) := by
    unfold gfmPart; fun_prop
  have hxl : ContDiff ℝ n (fun q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) => gflPart q.1) := by
    unfold gflPart; fun_prop
  have hsrc : ContDiffAt ℝ n (fun q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) =>
      (B.emf (gfmPart q.1), gridPhasor q.2, c.gfl.cur (gflPart q.1))) q := by
    refine (hemf.comp q hxm.contDiffAt).prodMk (ContDiffAt.prodMk ?_ ?_)
    · unfold gridPhasor; fun_prop
    · unfold PCCPort.Params.cur PCCPort.Params.idRef gflPart; fun_prop
  have hnet : ∀ f : ℂ × ℂ × ℂ → ℂ, ContDiff ℝ n f →
      ContDiffAt ℝ n (fun q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) =>
        f (B.emf (gfmPart q.1), gridPhasor q.2, c.gfl.cur (gflPart q.1))) q :=
    fun f hf => hf.contDiffAt.comp q hsrc
  have hi1 : ContDiffAt ℝ n (i1At B c) q :=
    hnet (fun t => c.net.i1 t.1 t.2.1 t.2.2)
      (by unfold StarNet.i1 StarNet.upcc; fun_prop)
  have hu2 : ContDiffAt ℝ n (u2At B c) q :=
    hnet (fun t => c.net.u2 t.1 t.2.1 t.2.2)
      (by unfold StarNet.u2 StarNet.upcc; fun_prop)
  refine contDiffAt_pi.2 fun i => ?_
  rcases i with i | j
  · exact (contDiffAt_pi.1 hrows i).comp q (hxm.contDiffAt.prodMk hi1)
  · have h := c.gfl.contDiffAt_rows (n := n) (xl := gflPart q.1) (u2 := u2At B c q) hv
    exact (contDiffAt_pi.1 h j).comp q (hxl.contDiffAt.prodMk hu2)

/-- **Principal resonance of a coupled field, end to end.** `AnglePump.orbit_angle_eig` for the
coupled field of a block: the invariance `hinv` is `coupledField_shift` (from the two rotation
conditions of the block) and `|Fin k ⊕ Fin 4| = (k + 2) + 2`; the smoothness `hF` is
`contDiffAt_coupledField` (each model's `contDiffAt_field`). The remaining hypotheses are the
equilibrium `f(q₀) = 0` and the modal data at `q₀`: the eigenpair `(jΩ, r, u)` of `A₀ = ∂ₓf(q₀)`,
its geometric simplicity, every other eigenvalue in the open left half plane, the relative
response `(j2ΩI − A₀) z = −j2Ωθ̂ e_ang` and `A₀'`. Conclusion: under `θ_g = ε Re{θ̂ e^{j2Ωt}}`,
`Re λ₁ < 0` with `|g/2| < |λ₁|` gives a forced orbit with every Floquet multiplier inside the
unit circle, `|λ₁| < |g/2|` a Floquet-unstable one (`λ₁ = u A₀' r`, `g = u A₁ r̄`,
`A₁ = D_x(∂ₓf) z`). -/
@[tmio M, powerlib_domain] theorem angle_principal (B : Block k) (c : Coupling)
    (hemf : ∀ xm (s : ℝ), B.emf (xm + s • B.ang) = cexp (s * I) * B.emf xm)
    (hrows : ∀ xm i (s : ℝ), B.rows (xm + s • B.ang) (cexp (s * I) * i) = B.rows xm i)
    {q0 : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 (coupledField B c) q0) :
    type_of% (ParametricResonance.AnglePump.orbit_angle_eig (coupledField_shift B c hemf hrows)
      hF (m := k + 2) (by simp)) :=
  ParametricResonance.AnglePump.orbit_angle_eig (coupledField_shift B c hemf hrows) hF
    (m := k + 2) (by simp)

/-- **Combination resonance of a coupled field, end to end.**
`AnglePump.orbit_angle_combination_eig` for the coupled field of a block, with `hinv` from
`coupledField_shift` and `hF` from `contDiffAt_coupledField`. The remaining hypotheses are the
equilibrium and the modal data: eigenpairs `(jα_i, ρ_i, υ_i)` of `A₀`, their geometric
simplicity, every other eigenvalue in the open left half plane, `α₁ − α₂ = ω`,
`e^{jα₁T} ≠ e^{−jα₁T}`, the relative response at `ω`, `A₀'` and the slow-flow coefficients
`σ_l`, `σ_m`, `Δ`, `c₁`, `c₂` in eigen-data. Conclusion: the forced orbit exists; a Hurwitz slow
flow gives all Floquet multipliers inside the unit circle; a simple slow-flow eigenvalue with
`Re μ_s > 0` gives a multiplier `|μ| > 1` with an eigenvector `O(√ε)`-close to the line of
`w₁ρ₁ + w₂ρ₂`. -/
@[tmio M, powerlib_domain] theorem angle_combination (B : Block k) (c : Coupling)
    (hemf : ∀ xm (s : ℝ), B.emf (xm + s • B.ang) = cexp (s * I) * B.emf xm)
    (hrows : ∀ xm i (s : ℝ), B.rows (xm + s • B.ang) (cexp (s * I) * i) = B.rows xm i)
    {q0 : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 (coupledField B c) q0) :
    type_of% (ParametricResonance.AnglePump.orbit_angle_combination_eig
      (coupledField_shift B c hemf hrows) hF) :=
  ParametricResonance.AnglePump.orbit_angle_combination_eig (coupledField_shift B c hemf hrows) hF

/-- **The GFL rows at a frozen GFM state are the PLL–DC model.** The GFL sees the Thevenin source
`u_th(e₁, v_g)` behind `Z_th` (`StarNet.u2_thevenin`); writing `u_th = |u_th| e^{j arg u_th}`, its
rows are the PLL–DC field of `toPLLDC |u_th| (Re Z_th) (Im Z_th)` transported to the coordinates
`(δ_l − arg u_th, x_p, v₂, −x_dc)` (`PCCPort.Params.rows_eq_transport`). In the coupled system the
source moves with the GFM states and with `θ_g`; in the PLL–DC model it is constant. -/
@[tmio M, powerlib_domain] theorem gflRows_eq_transport (B : Block k) (c : Coupling)
    (q : (Fin k ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    (fun j => coupledField B c q (Sum.inr j)) =
      WithLp.ofLp (Dynamics.transportField GFL.DCLink.integratorFlip
        (WithLp.toLp 2 ![Complex.arg (c.net.uth (B.emf (gfmPart q.1)) (gridPhasor q.2)), 0, 0, 0])
        (c.gfl.toPLLDC ‖c.net.uth (B.emf (gfmPart q.1)) (gridPhasor q.2)‖ c.net.Zth.re
          c.net.Zth.im).field (WithLp.toLp 2 (gflPart q.1))) := by
  rw [← PCCPort.Params.rows_eq_transport, Complex.norm_mul_exp_arg_mul_I, Complex.re_add_im]
  show c.gfl.rows (gflPart q.1) (u2At B c q) = _
  rw [u2At, StarNet.u2_thevenin]

/-! ### GFM rows and GFL rows of a coupling coefficient -/

/-- The GFM rows of the coupled system. -/
def gfmRows (k : ℕ) : Finset (Fin k ⊕ Fin 4) := Finset.univ.map Function.Embedding.inl

/-- The GFL rows of the coupled system. -/
def gflRows (k : ℕ) : Finset (Fin k ⊕ Fin 4) := Finset.univ.map Function.Embedding.inr

/-- The GFL rows are the complement of the GFM rows. -/
@[tmio M, powerlib_domain] theorem gfmRows_compl : (gfmRows k)ᶜ = gflRows k := by
  ext i; rcases i with i | i <;> simp [gfmRows, gflRows]

/-- **GFM-row part and GFL-row part.** The coupling coefficient `g = u A₁ r̄` of the coupled
system is the GFM-row part plus the GFL-row part (`AnglePump.rowPart_add_compl`); where `g ≠ 0`
the GFM-row share and the GFL-row share add to one (`AnglePump.rowShare_add_compl`). -/
@[tmio M, powerlib_domain] theorem gfm_gfl_rowPart (A₁ : Matrix (Fin k ⊕ Fin 4) (Fin k ⊕ Fin 4) ℂ)
    (u r : Fin k ⊕ Fin 4 → ℂ) :
    ParametricResonance.AnglePump.rowPart A₁ u r (gfmRows k) +
        ParametricResonance.AnglePump.rowPart A₁ u r (gflRows k) =
      ParametricResonance.Element.pump A₁ u r ∧
      (ParametricResonance.Element.pump A₁ u r ≠ 0 →
        ParametricResonance.AnglePump.rowShare A₁ u r (gfmRows k) +
          ParametricResonance.AnglePump.rowShare A₁ u r (gflRows k) = 1) := by
  rw [← gfmRows_compl]
  exact ⟨ParametricResonance.AnglePump.rowPart_add_compl A₁ u r _,
    fun hg => ParametricResonance.AnglePump.rowShare_add_compl hg _⟩

/-! ### Terminal power and rotations -/

/-- The complex power `(e₁ − Z i₁) ī₁` at the terminal behind `Z` (`Z = 0`: at the EMF). -/
def termPower (Z e1 i1 : ℂ) : ℂ := (e1 - Z * i1) * conj i1

/-- The terminal power is invariant under a joint rotation of the EMF and the current. -/
@[tmio M, powerlib_domain] theorem termPower_rot (Z e1 i1 : ℂ) (s : ℝ) :
    termPower Z (cexp (s * I) * e1) (cexp (s * I) * i1) = termPower Z e1 i1 := by
  have h := rot_mul_conj s
  simp only [termPower, map_mul]
  linear_combination ((e1 - Z * i1) * conj i1) * h

/-- A rotation preserves the modulus. -/
@[tmio T, powerlib_foundation] theorem norm_rot (z : ℂ) (s : ℝ) : ‖cexp (s * I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Shifting the angle state `0` by `s`. -/
@[tmio T, powerlib_foundation] theorem shift_apply_zero {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℝ) :
    (x + s • (Pi.single 0 1 : Fin (m + 1) → ℝ)) 0 = x 0 + s := by
  simp

/-- Shifting the angle state `0` leaves the other states. -/
@[tmio T, powerlib_foundation] theorem shift_apply_of_ne {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℝ)
    {i : Fin (m + 1)} (h : i ≠ 0) : (x + s • (Pi.single 0 1 : Fin (m + 1) → ℝ)) i = x i := by
  simp [h]

/-! ### Matching -/

namespace Matching

/-- Parameters of the matching GFM: `ω_b`, the DC-voltage filter `ω_f`, the DC link `C₁`, `G`,
the DC source `I*`, `k_dc`, `τ`, the reactive-power filter `ω_q`, the filter reactance `x_f`, and
the modulation index law `m_a = m_{a0} − n_q q_f`. -/
structure Params where
  ωb : ℝ
  ωf : ℝ
  C1 : ℝ
  G : ℝ
  Istar : ℝ
  kdc : ℝ
  τ : ℝ
  ωq : ℝ
  xf : ℝ
  ma0 : ℝ
  nq : ℝ

namespace Params

variable (p : Params)

/-- The modulation index `m_a = m_{a0} − n_q q_f`. -/
def ma (qf : ℝ) : ℝ := p.ma0 - p.nq * qf

/-- `e₁ = m_a v₁ e^{jθ₁}` on `x_m = (θ₁, v_f, v₁, i_s, q_f)`. -/
def emf (xm : Fin 5 → ℝ) : ℂ := ((p.ma (xm 4) * xm 2 : ℝ) : ℂ) * cexp (xm 0 * I)

/-- The matching rows: `ω_b(v_f − 1)`, `ω_f(v₁ − v_f)`, `(i_s − G v₁ − Re{e₁ī₁}/v₁)/C₁`,
`(I* − k_dc(v₁ − 1) − i_s)/τ`, `ω_q(Im S₁ − q_f)`. -/
def rows (xm : Fin 5 → ℝ) (i1 : ℂ) : Fin 5 → ℝ :=
  ![p.ωb * (xm 1 - 1), p.ωf * (xm 2 - xm 1),
    (xm 3 - p.G * xm 2 - (termPower 0 (p.emf xm) i1).re / xm 2) / p.C1,
    (p.Istar - p.kdc * (xm 2 - 1) - xm 3) / p.τ,
    p.ωq * ((termPower (p.xf * I) (p.emf xm) i1).im - xm 4)]

/-- The matching block. -/
def block : Block 5 := ⟨p.emf, p.rows, Pi.single 0 1⟩

/-- The coupled matching + GFL field on `[θ₁, v_f, v₁, i_s, q_f] ⊕ [δ_l, x_p, v₂, x_dc]`. -/
def field (c : Coupling) : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) → Fin 5 ⊕ Fin 4 → ℝ :=
  coupledField p.block c

@[tmio M, powerlib_domain] theorem emf_shift (xm : Fin 5 → ℝ) (s : ℝ) :
    p.emf (xm + s • Pi.single 0 1) = cexp (s * I) * p.emf xm := by
  simp (disch := decide) only [emf, shift_apply_zero, shift_apply_of_ne,
    ofReal_add, add_mul, Complex.exp_add]
  ring

@[tmio M, powerlib_domain] theorem rows_shift (xm : Fin 5 → ℝ) (i : ℂ) (s : ℝ) :
    p.rows (xm + s • Pi.single 0 1) (cexp (s * I) * i) = p.rows xm i := by
  simp (disch := decide) only [rows, emf_shift, termPower_rot, shift_apply_of_ne, Fin.isValue]

/-- **Rotation invariance** of the coupled matching field. -/
@[tmio M, powerlib_domain] theorem field_shift (c : Coupling)
    (q : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) :
    p.field c (q + s • (angDir p.block, uAng)) = p.field c q :=
  coupledField_shift p.block c p.emf_shift p.rows_shift q s

/-- **Smoothness** of the coupled matching field where `v₁ ≠ 0` and `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_field {n : WithTop ℕ∞} (c : Coupling)
    {q : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv1 : q.1 (Sum.inl 2) ≠ 0)
    (hv2 : q.1 (Sum.inr 2) ≠ 0) : ContDiffAt ℝ n (p.field c) q := by
  refine contDiffAt_coupledField _ c (by unfold block emf ma; fun_prop) ?_ hv2
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [block, rows, emf, ma, termPower, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    fun_prop (disch := exact hv1)

/-- **Matching + GFL, principal resonance end to end** (`FiveTypes.angle_principal`): the
hypotheses are the equilibrium, `v₁ ≠ 0`, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem principal (c : Coupling)
    {q0 : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv1 : q0.1 (Sum.inl 2) ≠ 0)
    (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_principal p.block c p.emf_shift p.rows_shift
      (p.contDiffAt_field c hv1 hv2)) :=
  FiveTypes.angle_principal p.block c p.emf_shift p.rows_shift (p.contDiffAt_field c hv1 hv2)

/-- **Matching + GFL, combination resonance end to end** (`FiveTypes.angle_combination`): the
hypotheses are the equilibrium, `v₁ ≠ 0`, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem combination (c : Coupling)
    {q0 : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv1 : q0.1 (Sum.inl 2) ≠ 0)
    (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_combination p.block c p.emf_shift p.rows_shift
      (p.contDiffAt_field c hv1 hv2)) :=
  FiveTypes.angle_combination p.block c p.emf_shift p.rows_shift (p.contDiffAt_field c hv1 hv2)

end Params

end Matching

/-! ### Droop -/

namespace Droop

/-- Parameters of the droop GFM: `m_p`, the power filters `ω_c`, `V*`, `n_q`, `Q*`, `P*`, the
filter reactance `x_f`. -/
structure Params where
  mp : ℝ
  ωc : ℝ
  Vs : ℝ
  nq : ℝ
  Qs : ℝ
  Ps : ℝ
  xf : ℝ

namespace Params

variable (p : Params)

/-- `e₁ = [V* + n_q(Q* − q_f)] e^{jδ_g}` on `x_m = (δ_g, p_f, q_f)`. -/
def emf (xm : Fin 3 → ℝ) : ℂ := ((p.Vs + p.nq * (p.Qs - xm 2) : ℝ) : ℂ) * cexp (xm 0 * I)

/-- The droop rows: `m_p(P* − p_f)`, `ω_c(Re S₁ − p_f)`, `ω_c(Im S₁ − q_f)`. -/
def rows (xm : Fin 3 → ℝ) (i1 : ℂ) : Fin 3 → ℝ :=
  ![p.mp * (p.Ps - xm 1), p.ωc * ((termPower (p.xf * I) (p.emf xm) i1).re - xm 1),
    p.ωc * ((termPower (p.xf * I) (p.emf xm) i1).im - xm 2)]

/-- The droop block. -/
def block : Block 3 := ⟨p.emf, p.rows, Pi.single 0 1⟩

/-- The coupled droop + GFL field on `[δ_g, p_f, q_f] ⊕ [δ_l, x_p, v₂, x_dc]`. -/
def field (c : Coupling) : (Fin 3 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) → Fin 3 ⊕ Fin 4 → ℝ :=
  coupledField p.block c

@[tmio M, powerlib_domain] theorem emf_shift (xm : Fin 3 → ℝ) (s : ℝ) :
    p.emf (xm + s • Pi.single 0 1) = cexp (s * I) * p.emf xm := by
  simp (disch := decide) only [emf, shift_apply_zero, shift_apply_of_ne, ofReal_add,
    add_mul, Complex.exp_add]
  ring

@[tmio M, powerlib_domain] theorem rows_shift (xm : Fin 3 → ℝ) (i : ℂ) (s : ℝ) :
    p.rows (xm + s • Pi.single 0 1) (cexp (s * I) * i) = p.rows xm i := by
  simp (disch := decide) only [rows, emf_shift, termPower_rot, shift_apply_of_ne, Fin.isValue]

/-- **Rotation invariance** of the coupled droop field. -/
@[tmio M, powerlib_domain] theorem field_shift (c : Coupling)
    (q : (Fin 3 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) :
    p.field c (q + s • (angDir p.block, uAng)) = p.field c q :=
  coupledField_shift p.block c p.emf_shift p.rows_shift q s

/-- **Smoothness** of the coupled droop field where `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_field {n : WithTop ℕ∞} (c : Coupling)
    {q : (Fin 3 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv2 : q.1 (Sum.inr 2) ≠ 0) :
    ContDiffAt ℝ n (p.field c) q := by
  refine contDiffAt_coupledField _ c (by unfold block emf; fun_prop) ?_ hv2
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [block, rows, emf, termPower, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    fun_prop

/-- **Droop + GFL, principal resonance end to end** (`FiveTypes.angle_principal`): the
hypotheses are the equilibrium, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem principal (c : Coupling)
    {q0 : (Fin 3 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_principal p.block c p.emf_shift p.rows_shift
      (p.contDiffAt_field c hv2)) :=
  FiveTypes.angle_principal p.block c p.emf_shift p.rows_shift (p.contDiffAt_field c hv2)

/-- **Droop + GFL, combination resonance end to end** (`FiveTypes.angle_combination`): the
hypotheses are the equilibrium, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem combination (c : Coupling)
    {q0 : (Fin 3 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_combination p.block c p.emf_shift p.rows_shift
      (p.contDiffAt_field c hv2)) :=
  FiveTypes.angle_combination p.block c p.emf_shift p.rows_shift (p.contDiffAt_field c hv2)

end Params

end Droop

/-! ### VSG -/

namespace VSG

/-- Parameters of the VSG: `ω_b`, inertia `H`, damping `D_p`, the power filters `ω_c`, `n_q`,
the EMF lag `t_q`, `V*`, `P*`, `Q*`, the terminal reactance `x_f`. -/
structure Params where
  ωb : ℝ
  H : ℝ
  Dp : ℝ
  ωc : ℝ
  nq : ℝ
  tq : ℝ
  Vs : ℝ
  Ps : ℝ
  Qs : ℝ
  xf : ℝ

namespace Params

variable (p : Params)

/-- `e₁ = E e^{jδ_v}` on `x_m = (δ_v, Δω, p_f, q_f, E)`. -/
def emf (xm : Fin 5 → ℝ) : ℂ := (xm 4 : ℂ) * cexp (xm 0 * I)

/-- The VSG rows: `ω_b Δω`, `(P* − p_f − D_p Δω)/(2H)`, `ω_c(Re S₁ − p_f)`, `ω_c(Im S₁ − q_f)`,
`(V* + n_q(Q* − q_f) − E)/t_q`. -/
def rows (xm : Fin 5 → ℝ) (i1 : ℂ) : Fin 5 → ℝ :=
  ![p.ωb * xm 1, (p.Ps - xm 2 - p.Dp * xm 1) / (2 * p.H),
    p.ωc * ((termPower (p.xf * I) (emf xm) i1).re - xm 2),
    p.ωc * ((termPower (p.xf * I) (emf xm) i1).im - xm 3),
    (p.Vs + p.nq * (p.Qs - xm 3) - xm 4) / p.tq]

/-- The VSG block. -/
def block : Block 5 := ⟨emf, p.rows, Pi.single 0 1⟩

/-- The coupled VSG + GFL field on `[δ_v, Δω, p_f, q_f, E] ⊕ [δ_l, x_p, v₂, x_dc]`. -/
def field (c : Coupling) : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) → Fin 5 ⊕ Fin 4 → ℝ :=
  coupledField p.block c

@[tmio M, powerlib_domain] theorem emf_shift (xm : Fin 5 → ℝ) (s : ℝ) :
    emf (xm + s • Pi.single 0 1) = cexp (s * I) * emf xm := by
  simp (disch := decide) only [emf, shift_apply_zero, shift_apply_of_ne, ofReal_add,
    add_mul, Complex.exp_add]
  ring

@[tmio M, powerlib_domain] theorem rows_shift (xm : Fin 5 → ℝ) (i : ℂ) (s : ℝ) :
    p.rows (xm + s • Pi.single 0 1) (cexp (s * I) * i) = p.rows xm i := by
  simp (disch := decide) only [rows, emf_shift, termPower_rot, shift_apply_of_ne, Fin.isValue]

/-- **Rotation invariance** of the coupled VSG field. -/
@[tmio M, powerlib_domain] theorem field_shift (c : Coupling)
    (q : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) :
    p.field c (q + s • (angDir p.block, uAng)) = p.field c q :=
  coupledField_shift p.block c emf_shift p.rows_shift q s

/-- **Smoothness** of the coupled VSG field where `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_field {n : WithTop ℕ∞} (c : Coupling)
    {q : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv2 : q.1 (Sum.inr 2) ≠ 0) :
    ContDiffAt ℝ n (p.field c) q := by
  refine contDiffAt_coupledField _ c (by unfold block emf; fun_prop) ?_ hv2
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [block, rows, emf, termPower, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    fun_prop

/-- **VSG + GFL, principal resonance end to end** (`FiveTypes.angle_principal`): the
hypotheses are the equilibrium, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem principal (c : Coupling)
    {q0 : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_principal p.block c emf_shift p.rows_shift
      (p.contDiffAt_field c hv2)) :=
  FiveTypes.angle_principal p.block c emf_shift p.rows_shift (p.contDiffAt_field c hv2)

/-- **VSG + GFL, combination resonance end to end** (`FiveTypes.angle_combination`): the
hypotheses are the equilibrium, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem combination (c : Coupling)
    {q0 : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_combination p.block c emf_shift p.rows_shift
      (p.contDiffAt_field c hv2)) :=
  FiveTypes.angle_combination p.block c emf_shift p.rows_shift (p.contDiffAt_field c hv2)

end Params

end VSG

/-! ### dVOC with a single-stage DC link -/

namespace DVOC

/-- Parameters of the dVOC: `η`, `α`, `P₀`, the DC source `I_in`, the DC link `C₁`, the
DC-voltage PI gains `k_{p1}`, `k_{i1}`. -/
structure Params where
  η : ℝ
  α : ℝ
  P0 : ℝ
  Iin : ℝ
  C1 : ℝ
  kp1 : ℝ
  ki1 : ℝ

namespace Params

variable (p : Params)

/-- `e₁ = E e^{jδ}` on `x_m = (δ, E, v₁, x_I)`. -/
def emf (xm : Fin 4 → ℝ) : ℂ := (xm 1 : ℂ) * cexp (xm 0 * I)

/-- The power reference `P* = P₀ + k_{p1}(v₁ − 1) + k_{i1} x_I`. -/
def Pset (xm : Fin 4 → ℝ) : ℝ := p.P0 + p.kp1 * (xm 2 - 1) + p.ki1 * xm 3

/-- The dVOC rows with `p + jq = e₁ī₁`: `η(P* − p/E²)`, `−ηq/E + ηα(1 − E²)E`,
`(I_in − p/v₁)/C₁`, `v₁ − 1`. -/
def rows (xm : Fin 4 → ℝ) (i1 : ℂ) : Fin 4 → ℝ :=
  ![p.η * (p.Pset xm - (termPower 0 (emf xm) i1).re / xm 1 ^ 2),
    -(p.η * (termPower 0 (emf xm) i1).im) / xm 1 + p.η * p.α * (1 - xm 1 ^ 2) * xm 1,
    (p.Iin - (termPower 0 (emf xm) i1).re / xm 2) / p.C1, xm 2 - 1]

/-- The dVOC block. -/
def block : Block 4 := ⟨emf, p.rows, Pi.single 0 1⟩

/-- The coupled dVOC + GFL field on `[δ, E, v₁, x_I] ⊕ [δ_l, x_p, v₂, x_dc]`. -/
def field (c : Coupling) : (Fin 4 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) → Fin 4 ⊕ Fin 4 → ℝ :=
  coupledField p.block c

@[tmio M, powerlib_domain] theorem emf_shift (xm : Fin 4 → ℝ) (s : ℝ) :
    emf (xm + s • Pi.single 0 1) = cexp (s * I) * emf xm := by
  simp (disch := decide) only [emf, shift_apply_zero, shift_apply_of_ne, ofReal_add,
    add_mul, Complex.exp_add]
  ring

@[tmio M, powerlib_domain] theorem rows_shift (xm : Fin 4 → ℝ) (i : ℂ) (s : ℝ) :
    p.rows (xm + s • Pi.single 0 1) (cexp (s * I) * i) = p.rows xm i := by
  simp (disch := decide) only [rows, Pset, emf_shift, termPower_rot, shift_apply_of_ne,
    Fin.isValue]

/-- **Rotation invariance** of the coupled dVOC field. -/
@[tmio M, powerlib_domain] theorem field_shift (c : Coupling)
    (q : (Fin 4 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) :
    p.field c (q + s • (angDir p.block, uAng)) = p.field c q :=
  coupledField_shift p.block c emf_shift p.rows_shift q s

/-- **Smoothness** of the coupled dVOC field where `E ≠ 0`, `v₁ ≠ 0` and `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_field {n : WithTop ℕ∞} (c : Coupling)
    {q : (Fin 4 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hE : q.1 (Sum.inl 1) ≠ 0)
    (hv1 : q.1 (Sum.inl 2) ≠ 0) (hv2 : q.1 (Sum.inr 2) ≠ 0) : ContDiffAt ℝ n (p.field c) q := by
  have hE2 : q.1 (Sum.inl 1) ^ 2 ≠ 0 := pow_ne_zero 2 hE
  refine contDiffAt_coupledField _ c (by unfold block emf; fun_prop) ?_ hv2
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [block, rows, Pset, emf, termPower, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    fun_prop (disch := first | exact hE | exact hE2 | exact hv1)

/-- **DVOC + GFL, principal resonance end to end** (`FiveTypes.angle_principal`): the
hypotheses are the equilibrium, `E ≠ 0`, `v₁ ≠ 0`, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem principal (c : Coupling)
    {q0 : (Fin 4 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hE : q0.1 (Sum.inl 1) ≠ 0)
    (hv1 : q0.1 (Sum.inl 2) ≠ 0) (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_principal p.block c emf_shift p.rows_shift
      (p.contDiffAt_field c hE hv1 hv2)) :=
  FiveTypes.angle_principal p.block c emf_shift p.rows_shift (p.contDiffAt_field c hE hv1 hv2)

/-- **DVOC + GFL, combination resonance end to end** (`FiveTypes.angle_combination`): the
hypotheses are the equilibrium, `E ≠ 0`, `v₁ ≠ 0`, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem combination (c : Coupling)
    {q0 : (Fin 4 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hE : q0.1 (Sum.inl 1) ≠ 0)
    (hv1 : q0.1 (Sum.inl 2) ≠ 0) (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_combination p.block c emf_shift p.rows_shift
      (p.contDiffAt_field c hE hv1 hv2)) :=
  FiveTypes.angle_combination p.block c emf_shift p.rows_shift (p.contDiffAt_field c hE hv1 hv2)

end Params

end DVOC

/-! ### PSC with AVR and active damping -/

namespace PSC

/-- Parameters of the PSC: the synchronization gain `k_psc`, the power filter `ω_f`, the AVR
integral gain `k_vi`, the damping resistance `r_a`, the damping filter `α_d`, `V*`, `P*`, the
filter reactance `x_f`. -/
structure Params where
  kpsc : ℝ
  ωf : ℝ
  kvi : ℝ
  ra : ℝ
  αd : ℝ
  Vs : ℝ
  Ps : ℝ
  xf : ℝ

namespace Params

variable (p : Params)

/-- The damping state `ℓ = ℓ_d + jℓ_q`. -/
def ell (xm : Fin 5 → ℝ) : ℂ := (xm 3 : ℂ) + (xm 4 : ℂ) * I

/-- `e₁ = (E + r_a ℓ) e^{jθ₁}` with `E = V* + k_vi x_v`, on `x_m = (θ₁, p_f, x_v, ℓ_d, ℓ_q)`. -/
def emf (xm : Fin 5 → ℝ) : ℂ :=
  (((p.Vs + p.kvi * xm 2 : ℝ) : ℂ) + p.ra * ell xm) * cexp (xm 0 * I)

/-- The terminal voltage `u_{b1} = e₁ − (r_a + jx_f) i₁`. -/
def ub1 (xm : Fin 5 → ℝ) (i1 : ℂ) : ℂ := p.emf xm - ((p.ra : ℂ) + p.xf * I) * i1

/-- `ℓ̇ = α_d(i₁ e^{−jθ₁} − ℓ)`. -/
def ellDot (xm : Fin 5 → ℝ) (i1 : ℂ) : ℂ := p.αd * (i1 * cexp (-(xm 0 * I)) - ell xm)

/-- The PSC rows: `k_psc(P* − p_f)`, `ω_f(Re S₁ − p_f)`, `V* − |u_{b1}|`, `Re ℓ̇`, `Im ℓ̇`. -/
def rows (xm : Fin 5 → ℝ) (i1 : ℂ) : Fin 5 → ℝ :=
  ![p.kpsc * (p.Ps - xm 1), p.ωf * ((termPower ((p.ra : ℂ) + p.xf * I) (p.emf xm) i1).re - xm 1),
    p.Vs - ‖p.ub1 xm i1‖, (p.ellDot xm i1).re, (p.ellDot xm i1).im]

/-- The PSC block. -/
def block : Block 5 := ⟨p.emf, p.rows, Pi.single 0 1⟩

/-- The coupled PSC + GFL field on `[θ₁, p_f, x_v, ℓ_d, ℓ_q] ⊕ [δ_l, x_p, v₂, x_dc]`. -/
def field (c : Coupling) : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ) → Fin 5 ⊕ Fin 4 → ℝ :=
  coupledField p.block c

@[tmio M, powerlib_domain] theorem emf_shift (xm : Fin 5 → ℝ) (s : ℝ) :
    p.emf (xm + s • Pi.single 0 1) = cexp (s * I) * p.emf xm := by
  simp (disch := decide) only [emf, ell, shift_apply_zero, shift_apply_of_ne, ofReal_add,
    add_mul, Complex.exp_add]
  ring

@[tmio M, powerlib_domain] theorem rows_shift (xm : Fin 5 → ℝ) (i : ℂ) (s : ℝ) :
    p.rows (xm + s • Pi.single 0 1) (cexp (s * I) * i) = p.rows xm i := by
  have hu : p.ub1 (xm + s • Pi.single 0 1) (cexp (s * I) * i) = cexp (s * I) * p.ub1 xm i := by
    rw [ub1, ub1, emf_shift]; ring
  have hl : ell (xm + s • Pi.single 0 1) = ell xm := by
    simp (disch := decide) only [ell, shift_apply_of_ne]
  have hd : p.ellDot (xm + s • Pi.single 0 1) (cexp (s * I) * i) = p.ellDot xm i := by
    have h1 : cexp (s * I) * cexp (-(s * I)) = 1 := by rw [← Complex.exp_add]; simp
    simp only [ellDot, hl, shift_apply_zero, ofReal_add, add_mul, neg_add, Complex.exp_add]
    linear_combination p.αd * i * cexp (-(xm 0 * I)) * h1
  simp (disch := decide) only [rows, hu, hd, norm_rot, emf_shift, termPower_rot, shift_apply_of_ne,
    Fin.isValue]

/-- **Rotation invariance** of the coupled PSC field. -/
@[tmio M, powerlib_domain] theorem field_shift (c : Coupling)
    (q : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) :
    p.field c (q + s • (angDir p.block, uAng)) = p.field c q :=
  coupledField_shift p.block c p.emf_shift p.rows_shift q s

/-- **Smoothness** of the coupled PSC field where `u_{b1} ≠ 0` and `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem contDiffAt_field {n : WithTop ℕ∞} (c : Coupling)
    {q : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)}
    (hu : p.ub1 (gfmPart q.1) (i1At p.block c q) ≠ 0) (hv2 : q.1 (Sum.inr 2) ≠ 0) :
    ContDiffAt ℝ n (p.field c) q := by
  refine contDiffAt_coupledField _ c (by unfold block emf ell; fun_prop) ?_ hv2
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · simp only [block, rows, Fin.zero_eta, Matrix.cons_val]; fun_prop
  · simp only [block, rows, emf, ell, termPower, Fin.mk_one, Matrix.cons_val]; fun_prop
  · simp only [block, rows, Fin.reduceFinMk, Matrix.cons_val]
    have h : ContDiffAt ℝ n (fun r : (Fin 5 → ℝ) × ℂ => p.ub1 r.1 r.2)
        (gfmPart q.1, i1At p.block c q) := by
      simp only [ub1, emf, ell]; fun_prop
    exact contDiffAt_const.sub (h.norm ℝ hu)
  all_goals simp only [block, rows, ellDot, ell, Fin.reduceFinMk, Matrix.cons_val]; fun_prop

/-- **PSC + GFL, principal resonance end to end** (`FiveTypes.angle_principal`): the
hypotheses are the equilibrium, `u_{b1} ≠ 0`, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem principal (c : Coupling)
    {q0 : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hu : p.ub1 (gfmPart q0.1) (i1At p.block c q0) ≠ 0)
    (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_principal p.block c p.emf_shift p.rows_shift
      (p.contDiffAt_field c hu hv2)) :=
  FiveTypes.angle_principal p.block c p.emf_shift p.rows_shift (p.contDiffAt_field c hu hv2)

/-- **PSC + GFL, combination resonance end to end** (`FiveTypes.angle_combination`): the
hypotheses are the equilibrium, `u_{b1} ≠ 0`, `v₂ ≠ 0` and the modal data. -/
@[tmio M, powerlib_domain] theorem combination (c : Coupling)
    {q0 : (Fin 5 ⊕ Fin 4 → ℝ) × (Fin 2 → ℝ)} (hu : p.ub1 (gfmPart q0.1) (i1At p.block c q0) ≠ 0)
    (hv2 : q0.1 (Sum.inr 2) ≠ 0) :
    type_of% (FiveTypes.angle_combination p.block c p.emf_shift p.rows_shift
      (p.contDiffAt_field c hu hv2)) :=
  FiveTypes.angle_combination p.block c p.emf_shift p.rows_shift (p.contDiffAt_field c hu hv2)

end Params

end PSC

end powerlib.GFM.FiveTypes
