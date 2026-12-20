import theorem.GridTiedConverter.GFM.VoltageModulationQVNetwork

/-! # Dynamic Q–V loop behind a dynamic line: eigen-data, part `Data`

Part `Data` of the proof split of `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`; see its
header for the model boundary and the literature.

Results
* `npδ_eq_neg_mul_nqE` — `npδ x = -x 3 * nqE x`
* `nqδ_eq_mul_npE` — `nqδ x = x 3 * npE x`
* `nρ` — definition
* `nΔ` — definition
* `nT` — definition
* `nΛ` — definition
* `nN` — definition
* `ncharP` — definition
* `ncharPd` — definition
* `nr3` — definition
* `nw` — definition
* `ny` — definition
* `nright` — definition
* `nu3` — definition
* `nψ` — definition
* `nφ` — definition
* `nlv` — definition
* `nleft` — definition

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`.
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace DynQV
open Complex Matrix Filter Topology

variable (c : DynQV) (R X ωb : ℝ)

@[powerlib_foundation] theorem npδ_eq_neg_mul_nqE (x : Fin 6 → ℝ) :
    npδ x = -x 3 * nqE x := by
  simp only [npδ, nqE]
  ring

@[powerlib_foundation] theorem nqδ_eq_mul_npE (x : Fin 6 → ℝ) :
    nqδ x = x 3 * npE x := by
  rfl

def nρ (s : ℂ) : ℂ := R * ωb + s * X
def nΔ (s : ℂ) : ℂ := nρ R X ωb s ^ 2 + X ^ 2 * ωb ^ 2
def nT (x : Fin 6 → ℝ) (s : ℂ) : ℂ := c.τ * s + 1 + c.kq * nqE x
def nΛ (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  c.nT x s * nΔ R X ωb s + c.kq * x 3 * X * ωb ^ 2
def nN (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  (npδ x * c.nT x s - c.kq * npE x * nqδ x) * nΔ R X ωb s +
    x 3 ^ 2 * X * ωb ^ 2 * c.nT x s +
    c.kq * x 3 * (x 3 * npE x - nqδ x) * ωb * nρ R X ωb s +
    c.kq * x 3 * (npδ x * X + x 3 ^ 2) * ωb ^ 2
def ncharP (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  (2 * c.H * s + c.D) * s * (s + c.ωc) * c.nΛ R X ωb x s +
    c.ω0 * c.ωc * c.nN R X ωb x s
def ncharPd (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  (2 * c.H * s * (s + c.ωc) + (2 * c.H * s + c.D) * (2 * s + c.ωc)) *
      c.nΛ R X ωb x s +
    (2 * c.H * s + c.D) * s * (s + c.ωc) *
      (c.τ * nΔ R X ωb s + c.nT x s * (2 * X * nρ R X ωb s)) +
    c.ω0 * c.ωc * (npδ x * c.τ * nΔ R X ωb s +
      (npδ x * c.nT x s - c.kq * npE x * nqδ x) * (2 * X * nρ R X ωb s) +
      x 3 ^ 2 * X * ωb ^ 2 * c.τ +
      c.kq * x 3 * (x 3 * npE x - nqδ x) * ωb * X)

def nr3 (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  -(c.kq * (nqδ x * nΔ R X ωb s - x 3 ^ 2 * ωb * nρ R X ωb s)) /
    c.nΛ R X ωb x s
def nw (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  ωb * (nρ R X ωb s * c.nr3 R X ωb x s + X * x 3 * ωb) / nΔ R X ωb s
def ny (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  ωb * (X * ωb * c.nr3 R X ωb x s - nρ R X ωb s * x 3) / nΔ R X ωb s
def nright (x : Fin 6 → ℝ) (s : ℂ) : Fin 6 → ℂ :=
  ![1, s / c.ω0, -(2 * c.H * s + c.D) * s / c.ω0, c.nr3 R X ωb x s,
    Real.cos (x 0) * c.nw R X ωb x s + Real.sin (x 0) * c.ny R X ωb x s,
    Real.sin (x 0) * c.nw R X ωb x s - Real.cos (x 0) * c.ny R X ωb x s]

def nu3 (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  c.τ * c.ωc * (npE x * nΔ R X ωb s + x 3 * ωb * nρ R X ωb s) /
    c.nΛ R X ωb x s
def nψ (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  X * (nρ R X ωb s * (c.ωc * x 3) -
    X * ωb * (c.kq * x 3 / c.τ * c.nu3 R X ωb x s)) / nΔ R X ωb s
def nφ (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  X * (X * ωb * (c.ωc * x 3) +
    nρ R X ωb s * (c.kq * x 3 / c.τ * c.nu3 R X ωb x s)) / nΔ R X ωb s
def nlv (x : Fin 6 → ℝ) (s : ℂ) : Fin 6 → ℂ :=
  ![-(s + c.ωc) * (2 * c.H * s + c.D) / c.ω0, -(2 * c.H * (s + c.ωc)), 1,
    c.nu3 R X ωb x s,
    Real.cos (x 0) * c.nψ R X ωb x s - Real.sin (x 0) * c.nφ R X ωb x s,
    Real.sin (x 0) * c.nψ R X ωb x s + Real.cos (x 0) * c.nφ R X ωb x s]
def nleft (x : Fin 6 → ℝ) (s : ℂ) : Fin 6 → ℂ :=
  (-(c.ω0 : ℂ) * c.nΛ R X ωb x s / c.ncharPd R X ωb x s) • c.nlv R X ωb x s

end DynQV
end VoltageModulation
end powerlib.GFM
