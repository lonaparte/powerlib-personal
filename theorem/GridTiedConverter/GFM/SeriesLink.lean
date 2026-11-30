import theorem.SpecialFunctions.Elementary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The EMF–series-link port shared by the droop and matching cores with a dynamic network

An EMF of amplitude `A` behind a dynamic series link `Z = R + jX` against the grid voltage `V`, in
the frame of the base frequency `ω_b` and in the complex conjugate coordinates `(i, ī)`: the port
quantity `p = Re(A e^{jδ} ī)` (the port power of droop, the DC current of matching), its partial
derivatives and directional derivatives, the equilibrium currents, and the transfers of the
linearized current equations to the port quantity, with their closed forms for a lossless link
(the sideband reactances `X(1 ± μ)`). `DroopNetwork.Model` (amplitude `A = E`) and
`MatchingNetwork.Model` (amplitude `A = m_a`, the EMF being `m_a v e^{jθ}`) extend it.

Model boundary.
* Link `(X/ω_b) i̇ = φ(δ) v − V e^{jθ_g} − Z i` (`net`, `nett`; `Z`, `Zc` for `Z̄`,
  `an = ω_b/X`; the EMF `A v e^{jδ}` with `v` the DC voltage of matching, `v = 1` for droop),
  EMF factor `φ(δ) = A e^{jδ}` with its conjugate partner `φ̃(δ) = A e^{−jδ}` (complexified angle
  `δ`), port quantity `pw(δ, i, ī) = (φ ī + φ̃ i)/2`, which is `Re(φ ī)` on the real slice
  (`pw_real`); constant `A`, `V`, `R`, `X`, `ω_b`. Equilibrium currents at the angle `δ₀` and
  grid angle `0`: `i₀ = (φ(δ₀) − V)/Z` (`i0`, `m0`).
* The linearized current equations `(s + a_n Z) Δi = b`, `(s + a_n Z̄) Δī = b̃` with an input
  column `(b, b̃)` give the in-phase transfer `P_i Δi + P_ī Δī` (`tin`) and the quadrature transfer
  `j(P_i Δi − P_ī Δī)` (`tqu`) to the port quantity, `P_i = φ̃/2`, `P_ī = φ/2`. The inputs used by
  the cores: the EMF amplitude `(a_n φ, a_n φ̃)`, the grid angle `(−j a_n V, j a_n V)`, the grid
  voltage magnitude `(−a_n, −a_n)`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §3 (droop and matching cores with the link), §5 (network sidebands
`X(1 ± μ)`), Appendix B; `verification/check_droop_vsg.py`, `verification/check_matching.py`.

Results.
* `conj_φ`, `pw_real`; partial derivatives `hasDerivAt_φ`, `hasDerivAt_φt`, `hasDerivAt_pw_δ`,
  `hasDerivAt_pw_i`, `hasDerivAt_pw_m` (`pwδ`, `pwi`, `pwm`, `pwδδ`); the modulation as the
  directional derivative of the Jacobian entries, `line_pwδ`, `line_pwi`, `line_pwm` (the Park
  rotations `P_δi = −jP_i`, `P_δī = jP_ī`); `φ_mul_φt` (`φ φ̃ = A²`).
* The current equations: `nett_real`, `hasDerivAt_net_δ`, `hasDerivAt_net_v`, `hasDerivAt_net_i`,
  `hasDerivAt_net_θg` (the grid angle enters additively), `line_netδ`, `line_netv` (the Park
  rotation and the `E = A v` bilinearity of the network rows).
* `pwδ_eq` — `P_δ = (j(A² − Vφ)/Z̄ − j(A² − Vφ̃)/Z)/2` for every link.
* `tin_amp`, `tqu_amp` — the amplitude transfers of every link,
  `a_n A²/2 (1/(s + a_n Z) ± 1/(s + a_n Z̄))` (times `j` for `tqu`); `angle_transfer` — the
  grid-angle transfers are `V` times the voltage transfers, rotated by `j`.
* Lossless link (`R = 0`): `anZ_lossless` (`a_n Z = jω_b`), `φ_expand`, `sideband_ne`
  (`jx ± jω_b ≠ 0` for `x² ≠ ω_b²`), `pw_lossless` (`P_δδ = −AV sin δ₀/X`,
  `P_δ = −(A² − AV cos δ₀)/X`), `amp_lossless` (`(A²/X) ω_b s/(s² + ω_b²)` and
  `(A²/X) ω_b²/(s² + ω_b²)`, independent of the load), `amp_lossless_imag` (the same at `s = jx`),
  `volt_lossless` — at `s = jω`,
  `tin = (A/X) ω_b(ω_b sin δ₀ − jω cos δ₀)/(ω_b² − ω²)`,
  `−tqu = (A/X) ω_b(ω_b cos δ₀ + jω sin δ₀)/(ω_b² − ω²)` for the voltage input: the two sidebands
  see `X(1 ± μ)`, `μ = ω/ω_b`.

Corrections.
None: the shared network part of `DroopNetwork` and `MatchingNetwork`.

Family and connection conclusions.
None: static evidence on the link (derivatives, transfers).
-/

noncomputable section
namespace powerlib.GFM
open Complex ComplexConjugate

/-- An EMF of amplitude `A` behind the series link `R + jX` (base frequency `ω_b`) against the grid
voltage `V`. -/
structure SeriesLink where
  ωb : ℝ
  A : ℝ
  V : ℝ
  R : ℝ
  X : ℝ

namespace SeriesLink

variable (l : SeriesLink)

def Z : ℂ := (l.R : ℂ) + (l.X : ℂ) * I
def Zc : ℂ := (l.R : ℂ) - (l.X : ℂ) * I
/-- `ω_b/X`. -/
def an : ℝ := l.ωb / l.X
/-- EMF factor `A e^{jδ}` (complexified angle) and its conjugate partner `A e^{−jδ}`. -/
def φ (δ : ℂ) : ℂ := l.A * exp (δ * I)
def φt (δ : ℂ) : ℂ := l.A * exp (-(δ * I))
/-- Port quantity `p = (φ ī + φ̃ i)/2`. -/
def pw (δ i m : ℂ) : ℂ := (l.φ δ * m + l.φt δ * i) / 2

@[tmio M, powerlib_domain] theorem conj_φ (δ : ℝ) : conj (l.φ δ) = l.φt δ := by
  simp only [φ, φt, map_mul, conj_ofReal, ← Complex.exp_conj, conj_I]
  congr 2; ring

/-- On the real slice the port quantity is `Re(φ ī)`. -/
@[tmio M, powerlib_domain] theorem pw_real (δ : ℝ) (i : ℂ) :
    l.pw δ i (conj i) = ((l.φ δ * conj i).re : ℂ) := by
  rw [pw, ← l.conj_φ]
  apply Complex.ext
  all_goals (simp [Complex.mul_re, Complex.mul_im]; try ring)

/-! ### Partial derivatives -/

def pwδ (δ i m : ℂ) : ℂ := (I * l.φ δ * m - I * l.φt δ * i) / 2
def pwi (δ : ℂ) : ℂ := l.φt δ / 2
def pwm (δ : ℂ) : ℂ := l.φ δ / 2
def pwδδ (δ i m : ℂ) : ℂ := (-l.φ δ * m - l.φt δ * i) / 2

@[tmio M, powerlib_domain] theorem hasDerivAt_φ (δ : ℂ) : HasDerivAt l.φ (I * l.φ δ) δ := by
  have h := (((hasDerivAt_id δ).mul_const I).cexp).const_mul (l.A : ℂ)
  convert h using 1
  · funext x; simp [φ]
  · simp [φ]; ring

@[tmio M, powerlib_domain] theorem hasDerivAt_φt (δ : ℂ) : HasDerivAt l.φt (-I * l.φt δ) δ := by
  have h := (((hasDerivAt_id δ).mul_const I).neg.cexp).const_mul (l.A : ℂ)
  convert h using 1
  · funext x; simp [φt]
  · simp [φt]; ring

@[tmio M, powerlib_domain] theorem hasDerivAt_pw_δ (δ i m : ℂ) :
    HasDerivAt (fun δ => l.pw δ i m) (l.pwδ δ i m) δ := by
  have h := (((l.hasDerivAt_φ δ).mul_const m).add ((l.hasDerivAt_φt δ).mul_const i)).div_const 2
  convert h using 1
  · funext x; simp [pw]
  · simp only [pwδ]; ring

@[tmio M, powerlib_domain] theorem hasDerivAt_pw_i (δ i m : ℂ) :
    HasDerivAt (fun i => l.pw δ i m) (l.pwi δ) i := by
  have h := (((hasDerivAt_id i).const_mul (l.φt δ)).const_add (l.φ δ * m)).div_const 2
  convert h using 1
  · funext x; simp [pw]
  · simp [pwi]

@[tmio M, powerlib_domain] theorem hasDerivAt_pw_m (δ i m : ℂ) :
    HasDerivAt (fun m => l.pw δ i m) (l.pwm δ) m := by
  have h := (((hasDerivAt_id m).const_mul (l.φ δ)).add_const (l.φt δ * i)).div_const 2
  convert h using 1
  · funext x; simp [pw]
  · simp [pwm]

/-! ### The modulation as the directional derivative of the Jacobian -/

@[tmio M, powerlib_domain] theorem line_pwδ (δ i m zδ zi zm : ℂ) :
    HasDerivAt (fun t => l.pwδ (δ + t * zδ) (i + t * zi) (m + t * zm))
      (l.pwδδ δ i m * zδ + (-I * l.pwi δ) * zi + (I * l.pwm δ) * zm) 0 := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * zδ) zδ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zδ).const_add δ
  have hi : HasDerivAt (fun t : ℂ => i + t * zi) zi 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zi).const_add i
  have hm : HasDerivAt (fun t : ℂ => m + t * zm) zm 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zm).const_add m
  have hφ := (l.hasDerivAt_φ (δ + 0 * zδ)).comp (0 : ℂ) hL
  have hφt := (l.hasDerivAt_φt (δ + 0 * zδ)).comp (0 : ℂ) hL
  simp only [zero_mul, add_zero] at hφ hφt
  have h := ((((hφ.const_mul I).mul hm).sub ((hφt.const_mul I).mul hi))).div_const 2
  convert h using 1
  · funext t; simp [pwδ]
  · simp only [pwδδ, pwi, pwm, Function.comp_def]; ring_nf; rw [I_sq]; ring

@[tmio M, powerlib_domain] theorem line_pwi (δ zδ : ℂ) :
    HasDerivAt (fun t => l.pwi (δ + t * zδ)) (-I * l.pwi δ * zδ) 0 := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * zδ) zδ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zδ).const_add δ
  have h := ((l.hasDerivAt_φt (δ + 0 * zδ)).comp (0 : ℂ) hL).div_const 2
  simp only [zero_mul, add_zero] at h
  convert h using 1
  · funext t; simp [pwi]
  · simp only [pwi]; ring

@[tmio M, powerlib_domain] theorem line_pwm (δ zδ : ℂ) :
    HasDerivAt (fun t => l.pwm (δ + t * zδ)) (I * l.pwm δ * zδ) 0 := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * zδ) zδ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zδ).const_add δ
  have h := ((l.hasDerivAt_φ (δ + 0 * zδ)).comp (0 : ℂ) hL).div_const 2
  simp only [zero_mul, add_zero] at h
  convert h using 1
  · funext t; simp [pwm]
  · simp only [pwm]; ring

/-! ### The current equations -/

/-- Current dynamics of the link, `(X/ω_b) i̇ = φ(δ) v − V e^{jθ_g} − Z i` (the EMF `A v e^{jδ}`:
`v` is the DC voltage of matching, `v = 1` for droop), and its conjugate partner. -/
def net (θg δ v i : ℂ) : ℂ := l.an * (l.φ δ * v - l.V * exp (θg * I) - l.Z * i)
def nett (θg δ v m : ℂ) : ℂ := l.an * (l.φt δ * v - l.V * exp (-(θg * I)) - l.Zc * m)

/-- On the real slice the conjugate current equation is the conjugate of the current equation. -/
@[tmio M, powerlib_domain] theorem nett_real (θg δ v : ℝ) (i : ℂ) :
    l.nett θg δ v (conj i) = conj (l.net θg δ v i) := by
  simp only [nett, net, map_mul, map_sub, conj_ofReal, ← l.conj_φ, ← Complex.exp_conj, conj_I,
    Zc, Z, map_add, an]
  congr 3; simp; ring

@[tmio M, powerlib_domain] theorem hasDerivAt_net_δ (θg δ v i : ℂ) :
    HasDerivAt (fun δ => l.net θg δ v i) (l.an * (I * l.φ δ * v)) δ := by
  have h := ((((l.hasDerivAt_φ δ).mul_const v).sub_const (l.V * exp (θg * I))).sub_const
    (l.Z * i)).const_mul (l.an : ℂ)
  convert h using 1
  funext x; simp [net]

@[tmio M, powerlib_domain] theorem hasDerivAt_net_v (θg δ v i : ℂ) :
    HasDerivAt (fun v => l.net θg δ v i) (l.an * l.φ δ) v := by
  have h := ((((hasDerivAt_id v).const_mul (l.φ δ)).sub_const (l.V * exp (θg * I))).sub_const
    (l.Z * i)).const_mul (l.an : ℂ)
  convert h using 1
  · funext x; simp [net]
  · simp

@[tmio M, powerlib_domain] theorem hasDerivAt_net_i (θg δ v i : ℂ) :
    HasDerivAt (fun i => l.net θg δ v i) (-(l.an * l.Z)) i := by
  have h := (((hasDerivAt_id i).const_mul l.Z).const_sub (l.φ δ * v - l.V * exp (θg * I))).const_mul
    (l.an : ℂ)
  convert h using 1
  · funext x; simp [net]
  · ring

/-- The grid angle enters the current equation additively: `∂(i̇)/∂θ_g = −(ω_b/X) jV e^{jθ_g}`,
so the Jacobian does not depend on it. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_net_θg (θg δ v i : ℂ) :
    HasDerivAt (fun θg => l.net θg δ v i) (-(l.an * (l.V * (I * exp (θg * I))))) θg := by
  have h := ((((hasDerivAt_id θg).mul_const I).cexp.const_mul (l.V : ℂ)).const_sub
    (l.φ δ * v)).sub_const (l.Z * i) |>.const_mul (l.an : ℂ)
  convert h using 1
  · funext x; simp [net]
  · simp only [id]; ring

/-- `(A₁)_{i δ} = −(ω_b/X) φ z_δ + j (ω_b/X) φ z_v` at `v₀ = 1`: the Park rotation and the
`E = A v` bilinearity of the network row (`z_v = 0` for droop). -/
@[tmio M, powerlib_domain] theorem line_netδ (δ zδ zv : ℂ) :
    HasDerivAt (fun t => (l.an : ℂ) * (I * l.φ (δ + t * zδ) * (1 + t * zv)))
      (-((l.an : ℂ) * l.φ δ) * zδ + I * ((l.an : ℂ) * l.φ δ) * zv) 0 := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * zδ) zδ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zδ).const_add δ
  have hv : HasDerivAt (fun t : ℂ => 1 + t * zv) zv 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zv).const_add 1
  have hφ := (l.hasDerivAt_φ (δ + 0 * zδ)).comp (0 : ℂ) hL
  simp only [zero_mul, add_zero] at hφ
  have h := (((hφ.const_mul I).mul hv)).const_mul (l.an : ℂ)
  convert h using 1
  · funext t; simp
  · simp; ring_nf; rw [I_sq]; ring

@[tmio M, powerlib_domain] theorem line_netv (δ zδ : ℂ) :
    HasDerivAt (fun t => (l.an : ℂ) * l.φ (δ + t * zδ)) (I * ((l.an : ℂ) * l.φ δ) * zδ) 0 := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * zδ) zδ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const zδ).const_add δ
  have h := ((l.hasDerivAt_φ (δ + 0 * zδ)).comp (0 : ℂ) hL).const_mul (l.an : ℂ)
  simp only [zero_mul, add_zero] at h
  convert h using 1
  simp; ring

/-! ### Equilibrium and the transfers of the linearized link -/

/-- Equilibrium currents at the angle `δ₀` (grid angle `0`). -/
def i0 (δ0 : ℂ) : ℂ := (l.φ δ0 - l.V) / l.Z
def m0 (δ0 : ℂ) : ℂ := (l.φt δ0 - l.V) / l.Zc

/-- In-phase transfer of the input column `(b, b̃)` of the current equations to the port
quantity: `P_i b/(s + a_n Z) + P_ī b̃/(s + a_n Z̄)`. -/
def tin (b bt δ0 s : ℂ) : ℂ :=
  l.pwi δ0 * (b / (s + l.an * l.Z)) + l.pwm δ0 * (bt / (s + l.an * l.Zc))

/-- Quadrature transfer `j(P_i b/(s + a_n Z) − P_ī b̃/(s + a_n Z̄))`. -/
def tqu (b bt δ0 s : ℂ) : ℂ :=
  I * (l.pwi δ0 * (b / (s + l.an * l.Z)) - l.pwm δ0 * (bt / (s + l.an * l.Zc)))

@[tmio M, powerlib_domain] theorem φ_mul_φt (δ : ℂ) : l.φ δ * l.φt δ = (l.A : ℂ) ^ 2 := by
  simp only [φ, φt]
  rw [show (l.A : ℂ) * exp (δ * I) * (l.A * exp (-(δ * I))) =
    (l.A : ℂ) ^ 2 * (exp (δ * I) * exp (-(δ * I))) by ring, ← Complex.exp_add]
  simp

/-- The Park element of every link: `P_δ = (j(A² − Vφ)/Z̄ − j(A² − Vφ̃)/Z)/2`. -/
@[tmio M, powerlib_domain] theorem pwδ_eq (δ0 : ℂ) :
    l.pwδ δ0 (l.i0 δ0) (l.m0 δ0) =
      (I * (l.A ^ 2 - l.V * l.φ δ0) / l.Zc - I * (l.A ^ 2 - l.V * l.φt δ0) / l.Z) / 2 := by
  have hV := l.φ_mul_φt δ0
  simp only [pwδ, i0, m0]
  linear_combination (I / (2 * l.Zc) - I / (2 * l.Z)) * hV

/-- The amplitude transfers of every link:
`tin = a_n A²/2 (1/(s + a_n Z) + 1/(s + a_n Z̄))`. -/
@[tmio M, powerlib_domain] theorem tin_amp (δ0 s : ℂ) :
    l.tin (l.an * l.φ δ0) (l.an * l.φt δ0) δ0 s =
      l.an * l.A ^ 2 / 2 * (1 / (s + l.an * l.Z) + 1 / (s + l.an * l.Zc)) := by
  have hV := l.φ_mul_φt δ0
  simp only [tin, pwi, pwm]
  linear_combination ((l.an : ℂ) / 2 * (1 / (s + l.an * l.Z) + 1 / (s + l.an * l.Zc))) * hV

/-- `tqu = j a_n A²/2 (1/(s + a_n Z) − 1/(s + a_n Z̄))`. -/
@[tmio M, powerlib_domain] theorem tqu_amp (δ0 s : ℂ) :
    l.tqu (l.an * l.φ δ0) (l.an * l.φt δ0) δ0 s =
      I * (l.an * l.A ^ 2 / 2) * (1 / (s + l.an * l.Z) - 1 / (s + l.an * l.Zc)) := by
  have hV := l.φ_mul_φt δ0
  simp only [tqu, pwi, pwm]
  linear_combination (I * (l.an : ℂ) / 2 * (1 / (s + l.an * l.Z) - 1 / (s + l.an * l.Zc))) * hV

/-- The grid angle enters the current equations through `−jV` and `jV`: its transfers are `V`
times the voltage-magnitude transfers (input `(−a_n, −a_n)`), rotated by `j`. -/
@[tmio M, powerlib_domain] theorem angle_transfer (δ0 s : ℂ) :
    l.tin (-(l.an * (l.V * I))) (l.an * (l.V * I)) δ0 s = l.V * l.tqu (-l.an) (-l.an) δ0 s ∧
      l.tqu (-(l.an * (l.V * I))) (l.an * (l.V * I)) δ0 s =
        -(l.V * l.tin (-l.an) (-l.an) δ0 s) := by
  simp only [tin, tqu]
  constructor
  · ring
  · ring_nf; rw [I_sq]; ring

/-! ### Lossless link -/

@[tmio M, powerlib_domain] theorem anZ_lossless (hR : l.R = 0) (hX : l.X ≠ 0) :
    (l.an : ℂ) * l.Z = l.ωb * I ∧ (l.an : ℂ) * l.Zc = -(l.ωb * I) := by
  have hXc : (l.X : ℂ) ≠ 0 := by exact_mod_cast hX
  simp only [an, Z, Zc, hR]
  push_cast
  constructor <;> (field_simp; ring)

@[tmio M, powerlib_domain] theorem φ_expand (δ0 : ℝ) :
    l.φ δ0 = l.A * ((Real.cos δ0 : ℂ) + Real.sin δ0 * I) ∧
      l.φt δ0 = l.A * ((Real.cos δ0 : ℂ) - Real.sin δ0 * I) := by
  constructor
  · simp only [φ]; rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  · simp only [φt]; rw [← neg_mul, ← Complex.cos_sub_sin_I, ← ofReal_cos, ← ofReal_sin]

/-- Off the base frequency the sideband factors do not vanish: `jx ± jω_b ≠ 0` for `x² ≠ ω_b²`. -/
@[tmio M, powerlib_domain] theorem sideband_ne {x : ℝ} (hx : x ^ 2 ≠ l.ωb ^ 2) :
    (x : ℂ) * I + l.ωb * I ≠ 0 ∧ (x : ℂ) * I - l.ωb * I ≠ 0 := by
  constructor
  · rw [show (x : ℂ) * I + l.ωb * I = ((0 : ℝ) : ℂ) + ((x + l.ωb : ℝ) : ℂ) * I by push_cast; ring]
    refine SpecialFunctions.add_mul_I_ne_zero fun h => hx ?_
    rw [show x = -l.ωb by linarith]; ring
  · rw [show (x : ℂ) * I - l.ωb * I = ((0 : ℝ) : ℂ) + ((x - l.ωb : ℝ) : ℂ) * I by push_cast; ring]
    refine SpecialFunctions.add_mul_I_ne_zero fun h => hx ?_
    rw [show x = l.ωb by linarith]

/-- Lossless link: the curvature `P_δδ = −AV sin δ₀/X` and the Park element
`P_δ = −(A² − AV cos δ₀)/X` at the equilibrium. -/
@[tmio M, powerlib_domain] theorem pw_lossless (δ0 : ℝ) (hR : l.R = 0) (hX : l.X ≠ 0) :
    l.pwδδ δ0 (l.i0 δ0) (l.m0 δ0) = ((-(l.A * l.V * Real.sin δ0 / l.X)) : ℝ) ∧
      l.pwδ δ0 (l.i0 δ0) (l.m0 δ0) = ((-(l.A ^ 2 - l.A * l.V * Real.cos δ0) / l.X) : ℝ) := by
  have hXc : (l.X : ℂ) ≠ 0 := by exact_mod_cast hX
  obtain ⟨hφ, hφt⟩ := l.φ_expand δ0
  have hsc := Real.cos_sq_add_sin_sq δ0
  simp only [pwδδ, pwδ, i0, m0, Z, Zc, hR, hφ, hφt]
  generalize Real.cos δ0 = c at *
  generalize Real.sin δ0 = sn at *
  have hsc' : (c : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
  constructor
  · push_cast
    field_simp
    ring_nf
  · push_cast
    field_simp
    ring_nf
    simp only [I_sq, I_pow_four]
    linear_combination (-2 * (l.A : ℂ) ^ 2 * (l.X : ℂ) ^ 2) * hsc'

/-- Lossless link: the amplitude transfers `tin = (A²/X) ω_b s/(s² + ω_b²)` and
`tqu = (A²/X) ω_b²/(s² + ω_b²)`, independent of the load. -/
@[tmio M, powerlib_domain] theorem amp_lossless (δ0 s : ℂ) (hR : l.R = 0) (hX : l.X ≠ 0)
    (h1 : s + l.ωb * I ≠ 0) (h2 : s - l.ωb * I ≠ 0) :
    l.tin (l.an * l.φ δ0) (l.an * l.φt δ0) δ0 s =
        (l.A : ℂ) ^ 2 / l.X * l.ωb * s / (s ^ 2 + (l.ωb : ℂ) ^ 2) ∧
      l.tqu (l.an * l.φ δ0) (l.an * l.φt δ0) δ0 s =
        (l.A : ℂ) ^ 2 / l.X * (l.ωb : ℂ) ^ 2 / (s ^ 2 + (l.ωb : ℂ) ^ 2) := by
  have hXc : (l.X : ℂ) ≠ 0 := by exact_mod_cast hX
  obtain ⟨e1, e2⟩ := l.anZ_lossless hR hX
  have hs : s ^ 2 + (l.ωb : ℂ) ^ 2 = (s + l.ωb * I) * (s - l.ωb * I) := by
    ring_nf; rw [I_sq]; ring
  rw [l.tin_amp, l.tqu_amp, e1, e2, show s + -((l.ωb : ℂ) * I) = s - l.ωb * I by ring, hs]
  have hsum : (s + l.ωb * I) + (s - l.ωb * I) = 2 * s := by ring
  have hdiff : (s + l.ωb * I) - (s - l.ωb * I) = 2 * (l.ωb * I) := by ring
  generalize s + l.ωb * I = u1 at h1 hsum hdiff ⊢
  generalize s - l.ωb * I = u2 at h2 hsum hdiff ⊢
  simp only [an]
  push_cast
  constructor
  · field_simp
    linear_combination ((l.A : ℂ) ^ 2 * l.ωb) * hsum
  · field_simp
    linear_combination (-(I * (l.A : ℂ) ^ 2 * l.ωb)) * hdiff +
      (-2 * (l.A : ℂ) ^ 2 * (l.ωb : ℂ) ^ 2) * I_sq

/-- `amp_lossless` on the imaginary axis `s = jx`, `x² ≠ ω_b²`:
`tin = (A²/X) ω_b jx/(ω_b² − x²)`, `tqu = (A²/X) ω_b²/(ω_b² − x²)`. -/
@[tmio M, powerlib_domain] theorem amp_lossless_imag (δ0 : ℂ) (x : ℝ) (hR : l.R = 0)
    (hX : l.X ≠ 0) (hx : x ^ 2 ≠ l.ωb ^ 2) :
    l.tin (l.an * l.φ δ0) (l.an * l.φt δ0) δ0 ((x : ℂ) * I) =
        (l.A : ℂ) ^ 2 / l.X * l.ωb * ((x : ℂ) * I) / ((l.ωb : ℂ) ^ 2 - (x : ℂ) ^ 2) ∧
      l.tqu (l.an * l.φ δ0) (l.an * l.φt δ0) δ0 ((x : ℂ) * I) =
        (l.A : ℂ) ^ 2 / l.X * (l.ωb : ℂ) ^ 2 / ((l.ωb : ℂ) ^ 2 - (x : ℂ) ^ 2) := by
  obtain ⟨h1, h2⟩ := l.sideband_ne hx
  have e : ((x : ℂ) * I) ^ 2 + (l.ωb : ℂ) ^ 2 = (l.ωb : ℂ) ^ 2 - (x : ℂ) ^ 2 := by
    ring_nf; rw [I_sq]; ring
  rw [← e]
  exact l.amp_lossless δ0 _ hR hX h1 h2

/-- Lossless link, the voltage-magnitude input `(−a_n, −a_n)` at `s = jω`:
`tin = (A/X) ω_b(ω_b sin δ₀ − jω cos δ₀)/(ω_b² − ω²)` and
`−tqu = (A/X) ω_b(ω_b cos δ₀ + jω sin δ₀)/(ω_b² − ω²)`: the sidebands see `X(1 ± μ)`. -/
@[tmio M, powerlib_domain] theorem volt_lossless (δ0 ω : ℝ) (hR : l.R = 0) (hX : l.X ≠ 0)
    (hμ : ω ^ 2 ≠ l.ωb ^ 2) :
    l.tin (-l.an) (-l.an) δ0 ((ω : ℂ) * I) = ((l.A / l.X : ℝ) : ℂ) *
        (l.ωb * (l.ωb * (Real.sin δ0 : ℂ) - I * ω * Real.cos δ0) / ((l.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) ∧
      -l.tqu (-l.an) (-l.an) δ0 ((ω : ℂ) * I) = ((l.A / l.X : ℝ) : ℂ) *
        (l.ωb * (l.ωb * (Real.cos δ0 : ℂ) + I * ω * Real.sin δ0) /
          ((l.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) := by
  have hXc : (l.X : ℂ) ≠ 0 := by exact_mod_cast hX
  obtain ⟨e1, e2⟩ := l.anZ_lossless hR hX
  obtain ⟨hφ, hφt⟩ := l.φ_expand δ0
  obtain ⟨s1, s2⟩ := l.sideband_ne hμ
  have h1 : (ω : ℂ) + l.ωb ≠ 0 := fun h => s1 (by linear_combination I * h)
  have h2 : (ω : ℂ) - l.ωb ≠ 0 := fun h => s2 (by linear_combination I * h)
  have hD : (l.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2 ≠ 0 := by
    rw [show (l.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2 = -(((ω : ℂ) + l.ωb) * ((ω : ℂ) - l.ωb)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h1 h2)
  have hd1 : (ω : ℂ) * I + l.ωb * I = ((ω + l.ωb : ℝ) : ℂ) * I := by push_cast; ring
  have hd2 : (ω : ℂ) * I + -(l.ωb * I) = ((ω - l.ωb : ℝ) : ℂ) * I := by push_cast; ring
  have han : (l.an : ℂ) = ((l.ωb / l.X : ℝ) : ℂ) := by simp [an]
  simp only [tin, tqu, pwi, pwm, e1, e2, hφ, hφt]
  rw [hd1, hd2]
  simp only [han]
  generalize Real.cos δ0 = c
  generalize Real.sin δ0 = sn
  push_cast
  constructor
  · field_simp
    linear_combination (2 * (l.A : ℂ) * c * ω * l.ωb * ((ω : ℂ) - l.ωb) * ((ω : ℂ) + l.ωb)) * I_sq
  · field_simp
    ring

end SeriesLink
end powerlib.GFM
