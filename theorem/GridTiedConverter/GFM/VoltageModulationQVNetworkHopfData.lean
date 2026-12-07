import theorem.GridTiedConverter.GFM.VoltageModulationQVNetwork

/-! # Dynamic Q–V loop behind a dynamic line: the sextic and the closed-form eigenvectors

Definitions of the closed-form spectral data of the six-state Jacobian `njac` of
`VoltageModulationQVNetwork`, used by `VoltageModulationQVNetworkHopf` (which states and proves
the results; see its header for the derivation).

Scope.
* The field `nfield` of `VoltageModulationQVNetwork` at any state `x = (δ, Δω, P_f, E, i_d, i_q)`;
  line `R + jX` with base frequency `ω_b`, Laplace variable `s`.
* The current in the EMF frame, `w = cos δ i_d + sin δ i_q`, `y = sin δ i_d − cos δ i_q`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2, §5; the dynamic Q–V loop
with a dynamic line is new (as `VoltageModulationQVNetworkHopf`).

Results.
* `npδ_eq_neg_mul_nqE`, `nqδ_eq_mul_npE` — the angle sensitivities at fixed current are the
  `E`-sensitivities rotated: `p_δ = −E q_E`, `q_δ = E p_E`.
* `nρ`, `nΔ`, `nT`, `nΛ`, `nN`, `ncharP`, `ncharPd` — the sextic
  `P(s) = (2Hs + D)s(s + ω_c)Λ(s) + ω₀ω_c N(s)` and its derivative.
* `nr3`, `nw`, `ny`, `nright` — the right eigenvector of a root of `P`.
* `nu3`, `nψ`, `nφ`, `nlv`, `nleft` — the left eigenvector (unnormalized, `u₂ = 1`, and normalized
  by `−ω₀Λ/P'`).

Corrections.
None: definitions.

Family and connection conclusions.
None: definitions and static identities of the dynamic Q–V core with a dynamic line.
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace DynQV
open Complex Matrix Filter Topology

variable (c : DynQV) (R X ωb : ℝ)

/-- `∂P/∂δ = −E ∂Q/∂E` at fixed line current. -/
@[powerlib_foundation] theorem npδ_eq_neg_mul_nqE (x : Fin 6 → ℝ) :
    npδ x = -x 3 * nqE x := by
  simp only [npδ, nqE]
  ring

/-- `∂Q/∂δ = E ∂P/∂E` at fixed line current. -/
@[powerlib_foundation] theorem nqδ_eq_mul_npE (x : Fin 6 → ℝ) :
    nqδ x = x 3 * npE x := by
  rfl

/-- `ρ(s) = R ω_b + s X`, the line operator `ω_b (R + sX/ω_b)` along `e^{st}`. -/
def nρ (s : ℂ) : ℂ := R * ωb + s * X
/-- `Δ(s) = ρ(s)² + X²ω_b²`, the determinant of the line operator in the EMF frame. -/
def nΔ (s : ℂ) : ℂ := nρ R X ωb s ^ 2 + X ^ 2 * ωb ^ 2
/-- `T(s) = τs + 1 + k_q q_E`, the Q–V loop factor at fixed current. -/
def nT (x : Fin 6 → ℝ) (s : ℂ) : ℂ := c.τ * s + 1 + c.kq * nqE x
/-- `Λ(s) = T(s)Δ(s) + k_q E X ω_b²`, the Q–V loop closed through the line. -/
def nΛ (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  c.nT x s * nΔ R X ωb s + c.kq * x 3 * X * ωb ^ 2
/-- `N(s)`, the network part of the sextic (the power response through the Q–V loop and the
line). -/
def nN (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  (npδ x * c.nT x s - c.kq * npE x * nqδ x) * nΔ R X ωb s +
    x 3 ^ 2 * X * ωb ^ 2 * c.nT x s +
    c.kq * x 3 * (x 3 * npE x - nqδ x) * ωb * nρ R X ωb s +
    c.kq * x 3 * (npδ x * X + x 3 ^ 2) * ωb ^ 2
/-- The sextic `P(s) = (2Hs + D)s(s + ω_c)Λ(s) + ω₀ω_c N(s)`, `det nM(s)` (`nM_det`). -/
def ncharP (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  (2 * c.H * s + c.D) * s * (s + c.ωc) * c.nΛ R X ωb x s +
    c.ω0 * c.ωc * c.nN R X ωb x s
/-- `P'(s)`, the derivative of the sextic in `s` (`hasDerivAt_ncharP`). -/
def ncharPd (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  (2 * c.H * s * (s + c.ωc) + (2 * c.H * s + c.D) * (2 * s + c.ωc)) *
      c.nΛ R X ωb x s +
    (2 * c.H * s + c.D) * s * (s + c.ωc) *
      (c.τ * nΔ R X ωb s + c.nT x s * (2 * X * nρ R X ωb s)) +
    c.ω0 * c.ωc * (npδ x * c.τ * nΔ R X ωb s +
      (npδ x * c.nT x s - c.kq * npE x * nqδ x) * (2 * X * nρ R X ωb s) +
      x 3 ^ 2 * X * ωb ^ 2 * c.τ +
      c.kq * x 3 * (x 3 * npE x - nqδ x) * ωb * X)

/-- The `ΔE` component `r₃` of the right eigenvector (`r₀ = 1`). -/
def nr3 (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  -(c.kq * (nqδ x * nΔ R X ωb s - x 3 ^ 2 * ωb * nρ R X ωb s)) /
    c.nΛ R X ωb x s
/-- The current component `w` (EMF frame) of the right eigenvector. -/
def nw (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  ωb * (nρ R X ωb s * c.nr3 R X ωb x s + X * x 3 * ωb) / nΔ R X ωb s
/-- The current component `y` (EMF frame) of the right eigenvector. -/
def ny (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  ωb * (X * ωb * c.nr3 R X ωb x s - nρ R X ωb s * x 3) / nΔ R X ωb s
/-- The right eigenvector `r = (1, s/ω₀, −(2Hs + D)s/ω₀, r₃, cos δ w + sin δ y,
sin δ w − cos δ y)` of a root `s` of `P` (`nright_eig`). -/
def nright (x : Fin 6 → ℝ) (s : ℂ) : Fin 6 → ℂ :=
  ![1, s / c.ω0, -(2 * c.H * s + c.D) * s / c.ω0, c.nr3 R X ωb x s,
    Real.cos (x 0) * c.nw R X ωb x s + Real.sin (x 0) * c.ny R X ωb x s,
    Real.sin (x 0) * c.nw R X ωb x s - Real.cos (x 0) * c.ny R X ωb x s]

/-- The `ΔE` component `u₃` of the unnormalized left eigenvector (`u₂ = 1`). -/
def nu3 (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  c.τ * c.ωc * (npE x * nΔ R X ωb s + x 3 * ωb * nρ R X ωb s) /
    c.nΛ R X ωb x s
/-- The current component `ψ` (EMF frame) of the unnormalized left eigenvector. -/
def nψ (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  X * (nρ R X ωb s * (c.ωc * x 3) -
    X * ωb * (c.kq * x 3 / c.τ * c.nu3 R X ωb x s)) / nΔ R X ωb s
/-- The current component `φ` (EMF frame) of the unnormalized left eigenvector. -/
def nφ (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  X * (X * ωb * (c.ωc * x 3) +
    nρ R X ωb s * (c.kq * x 3 / c.τ * c.nu3 R X ωb x s)) / nΔ R X ωb s
/-- The unnormalized left eigenvector (`u₂ = 1`) of a root `s` of `P` (`nlv_eig`). -/
def nlv (x : Fin 6 → ℝ) (s : ℂ) : Fin 6 → ℂ :=
  ![-(s + c.ωc) * (2 * c.H * s + c.D) / c.ω0, -(2 * c.H * (s + c.ωc)), 1,
    c.nu3 R X ωb x s,
    Real.cos (x 0) * c.nψ R X ωb x s - Real.sin (x 0) * c.nφ R X ωb x s,
    Real.sin (x 0) * c.nψ R X ωb x s + Real.cos (x 0) * c.nφ R X ωb x s]
/-- The normalized left eigenvector `u = (−ω₀Λ/P') nlv`, `u r = 1` (`nleft_nright`). -/
def nleft (x : Fin 6 → ℝ) (s : ℂ) : Fin 6 → ℂ :=
  (-(c.ω0 : ℂ) * c.nΛ R X ωb x s / c.ncharPd R X ωb x s) • c.nlv R X ωb x s

end DynQV
end VoltageModulation
end powerlib.GFM
