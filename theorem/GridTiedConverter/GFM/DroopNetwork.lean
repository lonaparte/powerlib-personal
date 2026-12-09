import theorem.GridTiedConverter.GFM.SeriesLink
import theorem.GridTiedConverter.GFM.NetworkLag
import theorem.ParametricResonance.ElementDecomposition

/-! # The droop core with a dynamic series link: the exact full-order sideband ratio (21)/(22)

The five-state droop core of the source's check 1 (`verification/check_droop_vsg.py`, port
measurement): states `(δ, p_m, p_f, i_d, i_q)`, grid angle `θ_g` as input, the series link with
its electromagnetic dynamics. The pump coefficient is derived exactly, in the same kernel form as
the active-damping PSC (`PSCFull`): the Park rotation of the EMF makes the power row and the
network rows pure rotations, and the pump reduces to the network transfers at `s₁ = jω`,
`s₂ = λ̄` and `λ`. For a lossless link this gives the exact full-order ratio and decides (22).

Model boundary.
* Grid frame: `(X/ω_b) i̇ = E e^{jδ} − V e^{jθ_g} − Z i`, `Z = R + jX` (`SeriesLink.net` with
  `v = 1`); port power
  `p = Re(E e^{jδ} ī)` (`SeriesLink.pw`, `SeriesLink.pw_real`); `δ̇ = m_p(P* − p_f)`,
  `ṗ_m = ω_m(p − p_m)`, `ṗ_f = ω₁(p_m − p_f)` (`field`); `E`, `V` constant. The EMF behind the
  link is the shared submodel `SeriesLink` (`Model` extends it; its amplitude `A` is `E`).
  Measurement at the PCC (the `x_up` terms) is not covered here (`DroopSideband` treats it in the
  first-order network model).
* Coordinates `(δ, p_m, p_f, i, ī)` with the complexified functions, which agree with the model
  on the real slice (`SeriesLink.pw_real`, `SeriesLink.nett_real`). `Coeffs.J` of `Model.coeffs`
  is the derivative of `Model.field` at the equilibrium currents (`Model.field_line`; the grid
  angle enters the current equation additively, `SeriesLink.hasDerivAt_net_θg`, so the Jacobian
  does not depend on `θ_g`). The entries of `Coeffs.A1` are those of the directional derivatives
  of the Jacobian entries along the forced response (`SeriesLink.line_pwδ`, `line_pwi`,
  `line_pwm`, and `line_netδ` with `z_v = 0`); this part is entrywise, not one theorem about
  `Model.field` (the four-state PSC has it, `PSCFull.Model.Jgen_line` in `PSCOrbit`). The passage
  to the real coordinates
  `(δ, p_m, p_f, i_d, i_q)` is the realification of `PSCFull.pump_realify` (stated there for four
  states and not restated here);
  the pump in the coordinates `(δ, p_m, p_f, i, ī)` is `Element.pumpBar` with the conjugate mode
  vector `r(λ̄)`.
* `ρ_eff := g/(u_{p_m} ω_m K)` with `K = E V cos δ₀/X` is the effective ratio of the source (its
  check compares `|g_full|/|g_qs|` with `|ρ_pred|/|ρ_qs|`).

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §5.4 ((21), the full-order form (22)
`ρ^eff = (tan(δ₀ + φ_R) S_m − jμ_p)/(1 − μ_p²)` with the sideband reactances `X(1 ± μ_p)`),
Appendix B, §8 ("droop 的边带项", "matching 的全阶形式": 2–15% deviations of (22)), and
`verification/check_droop_vsg.py`.

Results (generic core, `Coeffs`).
* `right_eig`, `left_eig`, `left_right` (`u_{p_m} = −m_p ω₁/D'(λ)`), `forced_eq`
  (`z_δ = −m_p ω₁ ω_m K_θ(s)/D(s)`, `D(s) = s(s + ω₁)(s + ω_m) + m_p ω₁ ω_m K(s)`).
* `pump_eq`, `pump_kernel` — `g = u_{p_m} ω_m [z_δ (P_δδ + H_q(λ) − H_q(s₁) − H_q(s₂)) − H_θ(s₁)]`.

Results (the model, `Model`).
* `field_line` — `Coeffs.J` of `coeffs δ₀` is the Jacobian of `field` at the equilibrium currents.
* `pump_kernel` — the kernel form holds for every link impedance (`Coeffs.pump_kernel` with the
  Park rotations of the port power, `SeriesLink.line_pwδ`).
* `Hq_eq` — `H_q` is minus the amplitude transfer of the link (`SeriesLink.tin`); for a lossless
  link `H_q(s) = −(E²/X) ω_b s/(s² + ω_b²)`, independent of the load (`SeriesLink.amp_lossless`).
* Lossless link: `−H_θ(jω) = (EV/X)(sin δ₀ − jμ cos δ₀)/(1 − μ²)` (`SeriesLink.angle_transfer`,
  `SeriesLink.volt_lossless`), `P_δδ = −p₀` (`SeriesLink.pw_lossless`); `pump_lossless` — exactly
  `ρ_eff = (tan δ₀ − jμ)/(1 − μ²) − z_δ (tan δ₀ + Q/K)`, `Q = −(H_q(λ) − H_q(jω) − H_q(λ̄))`.
* `hasDerivAt_K_zero` — `K'(0) = −K_d`, `K_d = 2E²RX²/(ω_b|Z|⁴)` (`NetworkLag.lagCoeff`): the lag
  `p ≈ Kδ − K_d δ̇` of §4.4 is the first Taylor term of the exact transfer.
* `exact_sub_report22` — exact minus (22) `= z_δ ((EV/X) sin δ₀ μ²/(1 − μ²) − Q)`;
  `kernel_hopf`, `report22_ne` — at no load and a Hopf mode `λ = jΩ`, `ω = 2Ω`, the kernel is
  `6j (E²/X) ω_b Ω³/((ω_b² − Ω²)(ω_b² − 4Ω²)) ≠ 0` and (22) is not exact.

Corrections.
* (22) is not the exact full-order ratio. In the exact ratio the factor `1/(1 − μ²)` multiplies
  `tan δ₀ − jμ` (the direct grid-angle term, whose two sidebands see `X(1 ± μ)`), while the
  forced-response term `−z_δ tan δ₀` keeps no such factor and acquires the network kernel `Q`
  (at a Hopf mode `Q ∝ Ω³`, `kernel_hopf`). (22) applies `1/(1 − μ²)` to the whole
  `S = 1 − z_δ`; the error is `z_δ (tan δ₀ μ²/(1 − μ²) − Q/K)` (`exact_sub_report22`), second
  order in `μ`, in line with the deviations of 2–15% the source reports at `μ_p ≈ 0.3`–`0.6`.
* (21) at the port, `ρ = S tan δ₀ − jμ_p`, is the first-order term of the exact ratio, with `S`
  the forced response of the dynamic model.

Family and connection conclusions.
None: static evidence on the droop core with a dynamic link (linearization, modulation,
eigentriple, pump coefficient).
-/

noncomputable section
namespace powerlib.GFM
namespace DroopNetwork
open Complex ComplexConjugate Matrix
open SpecialFunctions (line_phasor line_phasorConj phasor_mul_phasorConj)

/-! ## Generic linear algebra of the droop core with a dynamic network -/

/-- Equilibrium data in the coordinates `(δ, p_m, p_f, i, ī)`. -/
structure Coeffs where
  mp : ℂ
  ω1 : ℂ
  ωm : ℂ
  a : ℂ
  ab : ℂ
  e : ℂ
  eb : ℂ
  bi : ℂ
  bm : ℂ
  Pδ : ℂ
  Pi : ℂ
  Pm : ℂ
  Pδδ : ℂ
  Pδi : ℂ
  Pδm : ℂ

namespace Coeffs

variable (q : Coeffs)

/-- Network transfer from the angle to the current, `c(s) = a/(s + e)`. -/
def c (s : ℂ) : ℂ := q.a / (s + q.e)
def ct (s : ℂ) : ℂ := q.ab / (s + q.eb)
/-- Network transfer from the grid angle to the current, `d(s) = b_i/(s + e)`. -/
def d (s : ℂ) : ℂ := q.bi / (s + q.e)
def dt (s : ℂ) : ℂ := q.bm / (s + q.eb)
/-- Power per converter angle, `K(s) = P_δ + P_i c(s) + P_ī c̃(s)`. -/
def K (s : ℂ) : ℂ := q.Pδ + q.Pi * q.c s + q.Pm * q.ct s
/-- Power per grid angle, `K_θ(s) = P_i d(s) + P_ī d̃(s)`. -/
def Kθ (s : ℂ) : ℂ := q.Pi * q.d s + q.Pm * q.dt s
/-- Quadrature transfers `H_q(s) = j(P_i c − P_ī c̃)`, `H_θ(s) = j(P_i d − P_ī d̃)`. -/
def Hq (s : ℂ) : ℂ := I * (q.Pi * q.c s - q.Pm * q.ct s)
def Hθ (s : ℂ) : ℂ := I * (q.Pi * q.d s - q.Pm * q.dt s)
/-- `D(s) = s(s + ω₁)(s + ω_m) + m_p ω₁ ω_m K(s)`. -/
def D (s : ℂ) : ℂ := s * (s + q.ω1) * (s + q.ωm) + q.mp * q.ω1 * q.ωm * q.K s
/-- `D'(s)`. -/
def Dd (s : ℂ) : ℂ :=
  (s + q.ω1) * (s + q.ωm) + s * (s + q.ω1) + s * (s + q.ωm) -
    q.mp * q.ω1 * q.ωm * (q.Pi * q.c s / (s + q.e) + q.Pm * q.ct s / (s + q.eb))

def J : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, -q.mp, 0, 0;
    q.ωm * q.Pδ, -q.ωm, 0, q.ωm * q.Pi, q.ωm * q.Pm;
    0, q.ω1, -q.ω1, 0, 0;
    q.a, 0, 0, -q.e, 0;
    q.ab, 0, 0, 0, -q.eb]

def B : Fin 5 → ℂ := ![0, 0, 0, q.bi, q.bm]

/-- `A₁ = DJ[z]`: the stiffness entry, the two power entries of the currents and the two Park
rotations of the network rows. -/
def A1 (z : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0;
    q.ωm * (q.Pδδ * z 0 + q.Pδi * z 3 + q.Pδm * z 4), 0, 0, q.ωm * q.Pδi * z 0,
      q.ωm * q.Pδm * z 0;
    0, 0, 0, 0, 0;
    I * q.a * z 0, 0, 0, 0, 0;
    -I * q.ab * z 0, 0, 0, 0, 0]

def right (s : ℂ) : Fin 5 → ℂ :=
  ![1, -(s * (s + q.ω1)) / (q.mp * q.ω1), -s / q.mp, q.c s, q.ct s]

def left (s : ℂ) : Fin 5 → ℂ :=
  let upm := -(q.mp * q.ω1) / q.Dd s
  ![upm * (-((s + q.ω1) * (s + q.ωm)) / (q.mp * q.ω1)), upm, upm * ((s + q.ωm) / q.ω1),
    upm * (q.ωm * q.Pi / (s + q.e)), upm * (q.ωm * q.Pm / (s + q.eb))]

def forcedδ (s : ℂ) : ℂ := -(q.mp * q.ω1 * q.ωm * q.Kθ s) / q.D s

def forced (s : ℂ) : Fin 5 → ℂ :=
  ![q.forcedδ s, -(s * (s + q.ω1)) * q.forcedδ s / (q.mp * q.ω1), -s * q.forcedδ s / q.mp,
    q.c s * q.forcedδ s + q.d s, q.ct s * q.forcedδ s + q.dt s]

variable {q}

@[tmio T, powerlib_foundation] theorem right_eig {lam : ℂ} (hmp : q.mp ≠ 0) (hω1 : q.ω1 ≠ 0)
    (h1 : lam + q.e ≠ 0)
    (h2 : lam + q.eb ≠ 0) (hD : q.D lam = 0) :
    q.J *ᵥ q.right lam = lam • q.right lam := by
  have hD' : lam * (lam + q.ω1) * (lam + q.ωm) + q.mp * q.ω1 * q.ωm *
      (q.Pδ + q.Pi * q.c lam + q.Pm * q.ct lam) = 0 := hD
  have e1 : q.c lam * (lam + q.e) = q.a := by simp only [c]; field_simp
  have e2 : q.ct lam * (lam + q.eb) = q.ab := by simp only [ct]; field_simp
  funext i
  fin_cases i <;> simp [J, right, mulVec, dotProduct, Fin.sum_univ_five]
  · field_simp
  · field_simp
    linear_combination hD'
  · field_simp; ring
  · linear_combination -e1
  · linear_combination -e2

@[tmio T, powerlib_foundation] theorem left_eig {lam : ℂ} (hmp : q.mp ≠ 0) (hω1 : q.ω1 ≠ 0)
    (h1 : lam + q.e ≠ 0)
    (h2 : lam + q.eb ≠ 0) (hD : q.D lam = 0) :
    vecMul (q.left lam) q.J = lam • q.left lam := by
  have hD' : lam * (lam + q.ω1) * (lam + q.ωm) + q.mp * q.ω1 * q.ωm *
      (q.Pδ + q.Pi * (q.a / (lam + q.e)) + q.Pm * (q.ab / (lam + q.eb))) = 0 := hD
  simp only [left]
  generalize -(q.mp * q.ω1) / q.Dd lam = upm
  generalize hd1 : lam + q.e = d1 at h1 hD'
  generalize hd2 : lam + q.eb = d2 at h2 hD'
  have hD'' : lam * (lam + q.ω1) * (lam + q.ωm) * d1 * d2 + q.mp * q.ω1 * q.ωm *
      (q.Pδ * d1 * d2 + q.Pi * q.a * d2 + q.Pm * q.ab * d1) = 0 := by
    field_simp at hD'; linear_combination hD'
  funext i
  fin_cases i <;> simp [J, vecMul, dotProduct, Fin.sum_univ_five]
  · field_simp
    linear_combination upm * hD''
  · field_simp; ring
  · field_simp; ring
  · field_simp; rw [← hd1]; ring
  · field_simp; rw [← hd2]; ring

@[tmio T, powerlib_foundation] theorem left_right {lam : ℂ} (hmp : q.mp ≠ 0) (hω1 : q.ω1 ≠ 0)
    (h1 : lam + q.e ≠ 0)
    (h2 : lam + q.eb ≠ 0) (hDd : q.Dd lam ≠ 0) :
    q.left lam ⬝ᵥ q.right lam = 1 := by
  have hdef : q.Dd lam = (lam + q.ω1) * (lam + q.ωm) + lam * (lam + q.ω1) +
      lam * (lam + q.ωm) - q.mp * q.ω1 * q.ωm * (q.Pi * q.c lam / (lam + q.e) +
        q.Pm * q.ct lam / (lam + q.eb)) := rfl
  simp only [left, right, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  generalize q.Dd lam = DD at hDd hdef ⊢
  generalize q.c lam = c1 at hdef ⊢
  generalize q.ct lam = c2 at hdef ⊢
  generalize lam + q.e = d1 at h1 hdef ⊢
  generalize lam + q.eb = d2 at h2 hdef ⊢
  have hDD : DD * (d1 * d2) = ((lam + q.ω1) * (lam + q.ωm) + lam * (lam + q.ω1) +
      lam * (lam + q.ωm)) * d1 * d2 - q.mp * q.ω1 * q.ωm * (q.Pi * c1 * d2 + q.Pm * c2 * d1) := by
    rw [hdef]; field_simp
  field_simp
  linear_combination (-1 : ℂ) * hDD

@[tmio T, powerlib_foundation] theorem forced_eq {s : ℂ} (hmp : q.mp ≠ 0) (hω1 : q.ω1 ≠ 0)
    (hD : q.D s ≠ 0)
    (h1 : s + q.e ≠ 0) (h2 : s + q.eb ≠ 0) :
    (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - q.J) *ᵥ q.forced s = q.B := by
  have hDdef : q.D s = s * (s + q.ω1) * (s + q.ωm) + q.mp * q.ω1 * q.ωm * q.K s := rfl
  have hKdef : q.K s = q.Pδ + q.Pi * q.c s + q.Pm * q.ct s := rfl
  have hKθ : q.Kθ s = q.Pi * q.d s + q.Pm * q.dt s := rfl
  have e1 : q.c s * (s + q.e) = q.a := by simp only [c]; field_simp
  have e2 : q.ct s * (s + q.eb) = q.ab := by simp only [ct]; field_simp
  have e3 : q.d s * (s + q.e) = q.bi := by simp only [d]; field_simp
  have e4 : q.dt s * (s + q.eb) = q.bm := by simp only [dt]; field_simp
  funext i
  fin_cases i
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply]
    field_simp
    ring
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply, forcedδ]
    generalize q.D s = DD at hD hDdef ⊢
    rw [hKθ] at *
    field_simp
    rw [hDdef, hKdef]
    ring
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply]
    field_simp; ring
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply]
    linear_combination (q.forcedδ s) * e1 + e3
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply]
    linear_combination (q.forcedδ s) * e2 + e4

/-- The bracket of the angle part of the pump. -/
def G (s1 s2 lam : ℂ) : ℂ :=
  q.Pδδ + q.Pδi * (q.c s1 + q.c s2) + q.Pδm * (q.ct s1 + q.ct s2) +
    I * (q.Pi * q.c lam - q.Pm * q.ct lam)

/-- `g = u_{p_m} ω_m [z_δ G(s₁, s₂, λ) + P_δi d(s₁) + P_δī d̃(s₁)]`, `s₁ = jω`, `s₂ = λ̄`. -/
@[tmio T, powerlib_foundation] theorem pump_eq (s1 s2 lam : ℂ) :
    ParametricResonance.Element.pumpBar (q.A1 (q.forced s1)) (q.left lam) (q.right s2) =
      (-(q.mp * q.ω1) / q.Dd lam) * q.ωm *
        (q.forcedδ s1 * q.G s1 s2 lam + (q.Pδi * q.d s1 + q.Pδm * q.dt s1)) := by
  simp only [ParametricResonance.Element.pumpBar, A1, forced, left, right, G, c, ct, mulVec,
    dotProduct, Fin.sum_univ_five]
  simp
  ring

/-- Kernel form: with the Park rotations `P_δi = −jP_i`, `P_δī = jP_ī` of the port power,
`g = u_{p_m} ω_m [z_δ (P_δδ + H_q(λ) − H_q(s₁) − H_q(s₂)) − H_θ(s₁)]`. -/
@[tmio T, powerlib_foundation] theorem pump_kernel (hi : q.Pδi = -I * q.Pi) (hm : q.Pδm = I * q.Pm)
    (s1 s2 lam : ℂ) :
    ParametricResonance.Element.pumpBar (q.A1 (q.forced s1)) (q.left lam) (q.right s2) =
      (-(q.mp * q.ω1) / q.Dd lam) * q.ωm *
        (q.forcedδ s1 * (q.Pδδ + (q.Hq lam - q.Hq s1 - q.Hq s2)) - q.Hθ s1) := by
  rw [pump_eq, G, hi, hm]
  simp only [Hq, Hθ]
  ring

end Coeffs
/-! ## The model of the source -/

/-- Parameters of the droop core with a dynamic series link (the source's check 1, port
measurement): the link (`SeriesLink`, EMF amplitude `A = E`) and the droop gains. -/
structure Model extends SeriesLink where
  mp : ℝ
  ω1 : ℝ
  ωm : ℝ

namespace Model

variable (p : Model)

/-- The field in the coordinates `(δ, p_m, p_f, i, ī)`: the port power `SeriesLink.pw` and the
current equations `SeriesLink.net`, `SeriesLink.nett` with the constant EMF amplitude (`v = 1`). -/
def field (θ : ℂ) (Pref : ℝ) (x : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![p.mp * (Pref - x 2), p.ωm * (p.pw (x 0) (x 3) (x 4) - x 1), p.ω1 * (x 1 - x 2),
    p.net θ (x 0) 1 (x 3), p.nett θ (x 0) 1 (x 4)]

/-! ### Equilibrium and coefficients -/

/-- The coefficients of the linearized model at `δ₀` (grid angle `θ = 0`). -/
def coeffs (δ0 : ℂ) : Coeffs where
  mp := p.mp
  ω1 := p.ω1
  ωm := p.ωm
  a := p.an * (I * p.φ δ0)
  ab := p.an * (-I * p.φt δ0)
  e := p.an * p.Z
  eb := p.an * p.Zc
  bi := -(p.an * (p.V * I))
  bm := p.an * (p.V * I)
  Pδ := p.pwδ δ0 (p.i0 δ0) (p.m0 δ0)
  Pi := p.pwi δ0
  Pm := p.pwm δ0
  Pδδ := p.pwδδ δ0 (p.i0 δ0) (p.m0 δ0)
  Pδi := -I * p.pwi δ0
  Pδm := I * p.pwm δ0

/-- **The Jacobian is the derivative of the field.** At a state with the angle `δ₀` and the
equilibrium currents `i₀(δ₀)`, `ī₀(δ₀)` (grid angle `0`, any `p_m`, `p_f`), the derivative of
`field` along every complex direction `w` is `J w` for `J = (coeffs δ₀).J`: the entries of
`coeffs` are the partial derivatives of the link (`SpecialFunctions.line_phasor`,
`SpecialFunctions.line_phasorConj`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem field_line (Pref : ℝ) (δ0 y1 y2 : ℂ) (w : Fin 5 → ℂ) :
    HasDerivAt (fun t : ℂ => p.field 0 Pref (![δ0, y1, y2, p.i0 δ0, p.m0 δ0] + t • w))
      ((p.coeffs δ0).J *ᵥ w) 0 := by
  have hl : ∀ a z : ℂ, HasDerivAt (fun t : ℂ => a + t * z) z 0 := fun a z => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const z).const_add a
  have hφ : HasDerivAt (fun t : ℂ => p.φ (δ0 + t * w 0)) (I * p.φ δ0 * w 0) 0 := by
    simpa only [zero_mul, add_zero] using line_phasor p.A δ0 (w 0) 0
  have hφt : HasDerivAt (fun t : ℂ => p.φt (δ0 + t * w 0)) (-I * p.φt δ0 * w 0) 0 := by
    simpa only [zero_mul, add_zero] using line_phasorConj p.A δ0 (w 0) 0
  have hx : ∀ t : ℂ, ![δ0, y1, y2, p.i0 δ0, p.m0 δ0] + t • w =
      ![δ0 + t * w 0, y1 + t * w 1, y2 + t * w 2, p.i0 δ0 + t * w 3, p.m0 δ0 + t * w 4] := by
    intro t; funext i; fin_cases i <;> simp
  simp only [hx]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · have h := ((hl y2 (w 2)).const_sub (Pref : ℂ)).const_mul (p.mp : ℂ)
    convert h using 1
    · funext t; simp [field]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_five]
  · have h := (((((hφ.mul (hl (p.m0 δ0) (w 4))).add (hφt.mul (hl (p.i0 δ0) (w 3)))).div_const 2).sub
      (hl y1 (w 1))).const_mul (p.ωm : ℂ))
    convert h using 1
    · funext t; simp [field, SeriesLink.pw]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_five, SeriesLink.pwδ,
        SeriesLink.pwi, SeriesLink.pwm]
      ring
  · have h := ((hl y1 (w 1)).sub (hl y2 (w 2))).const_mul (p.ω1 : ℂ)
    convert h using 1
    · funext t; simp [field]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_five]; ring
  · have h := (((hφ.mul_const (1 : ℂ)).sub_const (p.V * exp (0 * I))).sub
      ((hl (p.i0 δ0) (w 3)).const_mul p.Z)).const_mul (p.an : ℂ)
    convert h using 1
    · funext t; simp [field, SeriesLink.net]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_five]; ring
  · have h := (((hφt.mul_const (1 : ℂ)).sub_const (p.V * exp (-(0 * I)))).sub
      ((hl (p.m0 δ0) (w 4)).const_mul p.Zc)).const_mul (p.an : ℂ)
    convert h using 1
    · funext t; simp [field, SeriesLink.nett]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_five]; ring

/-- The pump coefficient of the droop core with a dynamic network has the kernel form for every
network impedance (port measurement). -/
@[tmio M, powerlib_domain] theorem pump_kernel (δ0 s1 s2 lam : ℂ) :
    ParametricResonance.Element.pumpBar ((p.coeffs δ0).A1 ((p.coeffs δ0).forced s1))
        ((p.coeffs δ0).left lam)
        ((p.coeffs δ0).right s2) =
      (-(p.mp * p.ω1) / (p.coeffs δ0).Dd lam) * p.ωm *
        ((p.coeffs δ0).forcedδ s1 * ((p.coeffs δ0).Pδδ + ((p.coeffs δ0).Hq lam -
          (p.coeffs δ0).Hq s1 - (p.coeffs δ0).Hq s2)) - (p.coeffs δ0).Hθ s1) :=
  Coeffs.pump_kernel rfl rfl s1 s2 lam

/-- The quadrature transfer of the angle is minus the amplitude transfer of the link,
`H_q(s) = −SeriesLink.tin (a_n φ, a_n φ̃)(s)`: the network rows `a = j a_n φ`, `ã = −j a_n φ̃` are
the amplitude inputs rotated by `±j`. -/
@[tmio M, powerlib_domain] theorem Hq_eq (δ0 s : ℂ) :
    (p.coeffs δ0).Hq s = -p.tin (p.an * p.φ δ0) (p.an * p.φt δ0) δ0 s := by
  simp only [Coeffs.Hq, Coeffs.c, Coeffs.ct, coeffs, SeriesLink.tin]
  ring_nf
  rw [I_sq]
  ring

/-! ### Lossless link: the full-order sideband ratio -/

/-- The exact pump coefficient of the droop core with a dynamic lossless link (port measurement),
at the drive `s₁ = jω` and any `s₂`, `λ`:
`g = u_{p_m} ω_m [(EV/X) ω_b(ω_b sin δ₀ − jω cos δ₀)/(ω_b² − ω²)
− z_δ ((EV/X) sin δ₀ − (H_q(λ) − H_q(jω) − H_q(s₂)))]`: the direct term is the grid-angle
transfer (`SeriesLink.angle_transfer`, `SeriesLink.volt_lossless`, the sideband reactances
`X(1 ± μ)`), and `P_δδ = −EV sin δ₀/X` (`SeriesLink.pw_lossless`). -/
@[tmio M, powerlib_domain] theorem pump_lossless (δ0 ω : ℝ) (s2 lam : ℂ) (hR : p.R = 0)
    (hX : p.X ≠ 0) (hμ : ω ^ 2 ≠ p.ωb ^ 2) :
    ParametricResonance.Element.pumpBar ((p.coeffs δ0).A1 ((p.coeffs δ0).forced ((ω : ℂ) * I)))
        ((p.coeffs δ0).left lam) ((p.coeffs δ0).right s2) =
      (-(p.mp * p.ω1) / (p.coeffs δ0).Dd lam) * p.ωm *
        (((p.A * p.V / p.X : ℝ) : ℂ) * (p.ωb * (p.ωb * (Real.sin δ0 : ℂ) - I * ω * Real.cos δ0) /
            ((p.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) -
          (p.coeffs δ0).forcedδ ((ω : ℂ) * I) * (((p.A * p.V * Real.sin δ0 / p.X : ℝ) : ℂ) -
            ((p.coeffs δ0).Hq lam - (p.coeffs δ0).Hq ((ω : ℂ) * I) - (p.coeffs δ0).Hq s2))) := by
  have hθ : (p.coeffs δ0).Hθ ((ω : ℂ) * I) =
      p.tqu (-(p.an * (p.V * I))) (p.an * (p.V * I)) δ0 ((ω : ℂ) * I) := rfl
  rw [p.pump_kernel, show (p.coeffs δ0).Pδδ = p.pwδδ δ0 (p.i0 δ0) (p.m0 δ0) from rfl,
    (p.pw_lossless δ0 hR hX).1, hθ, (p.angle_transfer _ _).2,
    (p.volt_lossless δ0 ω hR hX hμ).1]
  push_cast
  ring

/-- Exact full-order ratio against (22): with `Q = −(H_q(λ) − H_q(jω) − H_q(λ̄))` and the
source's `K (tan δ₀ S − jμ)/(1 − μ²)` (`S = 1 − z_δ`, in the form
`(EV/X) ω_b (ω_b sin δ₀ (1 − z_δ) − jω cos δ₀)/(ω_b² − ω²)`), the exact bracket exceeds the
source's by `z_δ ((EV/X) sin δ₀ ω²/(ω_b² − ω²) − Q)`: the factor `1/(1 − μ²)` of (22) belongs to
the `1` of `S` only, and `Q` is the kernel of the network. -/
@[tmio T, powerlib_foundation] theorem exact_sub_report22 (E V X ωb ω sd cd : ℝ) (zδ Q : ℂ)
    (hμ : (ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2 ≠ 0) :
    (((E * V / X : ℝ) : ℂ) * (ωb * (ωb * (sd : ℂ) - I * ω * cd) / ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) -
        zδ * (((E * V * sd / X : ℝ) : ℂ) + Q)) -
      ((E * V / X : ℝ) : ℂ) * (ωb * (ωb * (sd : ℂ) * (1 - zδ) - I * ω * cd) /
        ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) =
      zδ * (((E * V * sd / X : ℝ) : ℂ) * ((ω : ℂ) ^ 2 / ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) - Q) := by
  push_cast
  field_simp
  ring

/-- (22) is not exact: at no load (`δ₀ = 0`), at a Hopf mode `λ = jΩ` driven at `ω = 2Ω`
(`0 < 2Ω < ω_b`), the network kernel is
`H_q(λ) − H_q(jω) − H_q(λ̄) = 6j (E²/X) ω_b Ω³/((ω_b² − Ω²)(ω_b² − 4Ω²)) ≠ 0`, so the exact
ratio differs from (22) by `z_δ` times this kernel (`H_q` is minus the lossless amplitude transfer
`SeriesLink.amp_lossless_imag`). -/
@[tmio M, powerlib_domain] theorem kernel_hopf (hR : p.R = 0) (hX : p.X ≠ 0) (hE : p.A ≠ 0)
    {Ω : ℝ} (hΩ : 0 < Ω) (hΩb : 2 * Ω < p.ωb) :
    (p.coeffs 0).Hq ((Ω : ℂ) * I) - (p.coeffs 0).Hq ((2 * Ω : ℝ) * I) -
        (p.coeffs 0).Hq (conj ((Ω : ℂ) * I)) =
      6 * I * ((p.A : ℂ) ^ 2 / p.X * p.ωb * (Ω : ℂ) ^ 3) /
        (((p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2) * ((p.ωb : ℂ) ^ 2 - 4 * (Ω : ℂ) ^ 2)) ∧
      6 * I * ((p.A : ℂ) ^ 2 / p.X * p.ωb * (Ω : ℂ) ^ 3) /
        (((p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2) * ((p.ωb : ℂ) ^ 2 - 4 * (Ω : ℂ) ^ 2)) ≠ 0 := by
  have hωb : 0 < p.ωb := by linarith
  have hc : conj ((Ω : ℂ) * I) = ((-Ω : ℝ) : ℂ) * I := by
    simp [map_mul, conj_ofReal, conj_I]
  have d1 : p.ωb ^ 2 - Ω ^ 2 ≠ 0 := by nlinarith
  have d2 : p.ωb ^ 2 - 4 * Ω ^ 2 ≠ 0 := by nlinarith
  rw [hc, p.Hq_eq, p.Hq_eq, p.Hq_eq,
    (p.amp_lossless_imag 0 Ω hR hX (by intro h; apply d1; rw [h]; ring)).1,
    (p.amp_lossless_imag 0 (2 * Ω) hR hX (by intro h; apply d2; rw [← h]; ring)).1,
    (p.amp_lossless_imag 0 (-Ω) hR hX (by intro h; apply d1; rw [← h]; ring)).1]
  have hXc : (p.X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hEc : (p.A : ℂ) ≠ 0 := by exact_mod_cast hE
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
  have hωc : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb.ne'
  have d1' : (p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast d1
  have d2' : (p.ωb : ℂ) ^ 2 - 4 * (Ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast d2
  have d2'' : (p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2 * 4 ≠ 0 := by rwa [mul_comm]
  refine ⟨?_, div_ne_zero (by simp [hEc, hXc, hωc, hΩc]) (mul_ne_zero d1' d2')⟩
  push_cast
  rw [show (2 * (Ω : ℂ)) ^ 2 = 4 * (Ω : ℂ) ^ 2 by ring, neg_sq]
  field_simp
  ring

/-- (22) is not exact: at no load, at a Hopf mode `λ = jΩ` driven at `ω = 2Ω < ω_b`, for every
nonzero forced response `z_δ`, the exact bracket of the pump differs from the source's (22). -/
@[tmio M, powerlib_domain] theorem report22_ne (hR : p.R = 0) (hX : p.X ≠ 0) (hE : p.A ≠ 0)
    {Ω : ℝ} (hΩ : 0 < Ω) (hΩb : 2 * Ω < p.ωb) (zδ : ℂ) (hz : zδ ≠ 0) :
    let Q := -((p.coeffs 0).Hq ((Ω : ℂ) * I) - (p.coeffs 0).Hq ((2 * Ω : ℝ) * I) -
      (p.coeffs 0).Hq (conj ((Ω : ℂ) * I)))
    (((p.A * p.V / p.X : ℝ) : ℂ) * (p.ωb * (p.ωb * (Real.sin 0 : ℂ) - I * (2 * Ω : ℝ) *
        Real.cos 0) / ((p.ωb : ℂ) ^ 2 - ((2 * Ω : ℝ) : ℂ) ^ 2)) -
        zδ * (((p.A * p.V * Real.sin 0 / p.X : ℝ) : ℂ) + Q)) ≠
      ((p.A * p.V / p.X : ℝ) : ℂ) * (p.ωb * (p.ωb * (Real.sin 0 : ℂ) * (1 - zδ) -
        I * (2 * Ω : ℝ) * Real.cos 0) / ((p.ωb : ℂ) ^ 2 - ((2 * Ω : ℝ) : ℂ) ^ 2)) := by
  intro Q
  have hωb : 0 < p.ωb := by linarith
  have hμ : (p.ωb : ℂ) ^ 2 - ((2 * Ω : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : p.ωb ^ 2 - (2 * Ω) ^ 2 ≠ 0 := by nlinarith
    exact_mod_cast this
  intro h
  have hd := exact_sub_report22 p.A p.V p.X p.ωb (2 * Ω) (Real.sin 0) (Real.cos 0) zδ Q hμ
  rw [h, sub_self] at hd
  simp only [Real.sin_zero, mul_zero, zero_div, ofReal_zero, zero_mul, zero_sub] at hd
  have hk := (p.kernel_hopf hR hX hE hΩ hΩb).2
  rw [← (p.kernel_hopf hR hX hE hΩ hΩb).1] at hk
  apply mul_ne_zero hz (neg_ne_zero.mpr (neg_ne_zero.mpr hk))
  simp only [Q] at hd ⊢
  linear_combination -hd

/-- The lag of §4.4 is the first Taylor coefficient of the exact network transfer: for every
link `Z = R + jX` (port measurement), `K'(0) = −2E²RX²/(ω_b |Z|⁴) = −K_d`, the lag coefficient of
`NetworkLag.lagCoeff`; hence `p ≈ K δ − K_d δ̇` is the first-order part of `K(s)`. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_K_zero (δ0 : ℝ) (hX : p.X ≠ 0) (hωb : p.ωb ≠ 0) :
    HasDerivAt (p.coeffs δ0).K (-((NetworkLag.lagCoeff p.A p.R p.X p.ωb : ℝ) : ℂ)) 0 := by
  have hXc : (p.X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hωc : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb
  have hZ : (p.R : ℂ) + p.X * I ≠ 0 := SpecialFunctions.add_mul_I_ne_zero hX
  have hZc : (p.R : ℂ) - p.X * I ≠ 0 := SpecialFunctions.sub_mul_I_ne_zero hX
  have ha : (p.an : ℂ) ≠ 0 := by simp only [SeriesLink.an]; push_cast; exact div_ne_zero hωc hXc
  have he : (p.an : ℂ) * p.Z ≠ 0 := mul_ne_zero ha hZ
  have heb : (p.an : ℂ) * p.Zc ≠ 0 := mul_ne_zero ha hZc
  have hc : ∀ (A ee : ℂ), ee ≠ 0 → HasDerivAt (fun s : ℂ => A / (s + ee)) (-(A / ee ^ 2)) 0 := by
    intro A ee hee
    have h := ((hasDerivAt_id (0 : ℂ)).add_const ee).inv (by simpa using hee) |>.const_mul A
    convert h using 1
    · funext s; simp [div_eq_mul_inv]
    · simp; ring
  have h1 := (hc ((p.coeffs δ0).a) (p.an * p.Z) he).const_mul ((p.coeffs δ0).Pi)
  have h2 := (hc ((p.coeffs δ0).ab) (p.an * p.Zc) heb).const_mul ((p.coeffs δ0).Pm)
  have h := (h1.add h2).const_add ((p.coeffs δ0).Pδ)
  have hV : p.φ δ0 * p.φt δ0 = (p.A : ℂ) ^ 2 :=
    phasor_mul_phasorConj p.A δ0
  convert h using 1
  · funext s; simp only [Coeffs.K, Coeffs.c, Coeffs.ct, coeffs, Pi.add_apply]; ring
  · simp only [coeffs, SeriesLink.pwi, SeriesLink.pwm, NetworkLag.lagCoeff, SeriesLink.an,
      SeriesLink.Z, SpecialFunctions.imp, SeriesLink.Zc]
    generalize p.φ δ0 = A at hV
    generalize p.φt δ0 = B at hV
    push_cast
    rw [show (p.A : ℂ) ^ 2 = A * B from hV.symm]
    have hN : ((p.R : ℂ) ^ 2 + (p.X : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < p.R ^ 2 + p.X ^ 2 := by positivity
      exact_mod_cast this.ne'
    rw [show (p.R : ℂ) ^ 2 + (p.X : ℂ) ^ 2 = ((p.R : ℂ) + p.X * I) * ((p.R : ℂ) - p.X * I) by
      ring_nf; rw [I_sq]; ring]
    field_simp
    ring_nf
    rw [I_sq]
    ring

end Model

end DroopNetwork
end powerlib.GFM
