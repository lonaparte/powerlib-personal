import theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopfLineAlgebra

/-! # Dynamic Q–V loop behind a dynamic line: eigen-data, part `Polynomial`

Part `Polynomial` of the proof split of
`theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`; see its
header for the model boundary and the literature.

Results
* `nA` — definition
* `nAd` — definition
* `nΛd` — definition
* `nNd` — definition
* `nlvNrightScalar` — definition
* `nlvNrightCoeff` — definition
* `ncharP_components` — identity `c.ncharP … = …`
* `ncharPd_components` — identity `c.ncharPd … = …`
* `nN_compact` — identity `c.nN … = …`
* `nNd_compact` — identity `c.nNd … = …`
* `nswing_nlv_closed` — identity `c. … = …`
* `nnetwork_nlv_closed` — identity `c.nu3 … = …`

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

/-- The swing factor `A(s) = (2Hs + D)s(s + ω_c)` of the sextic. -/
def nA (s : ℂ) : ℂ := (2 * c.H * s + c.D) * s * (s + c.ωc)

/-- `A'(s)`, the derivative of `nA` in `s`. -/
def nAd (s : ℂ) : ℂ :=
  2 * c.H * s * (s + c.ωc) + (2 * c.H * s + c.D) * (2 * s + c.ωc)

/-- `Λ'(s) = τΔ(s) + T(s)·2Xρ(s)`, the derivative of `nΛ` in `s`. -/
def nΛd (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  c.τ * nΔ R X ωb s + c.nT x s * (2 * X * nρ R X ωb s)

/-- `N'(s)`, the derivative of `nN` in `s`. -/
def nNd (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  npδ x * c.τ * nΔ R X ωb s +
    (npδ x * c.nT x s - c.kq * npE x * nqδ x) * (2 * X * nρ R X ωb s) +
    x 3 ^ 2 * X * ωb ^ 2 * c.τ +
    c.kq * x 3 * (x 3 * npE x - nqδ x) * ωb * X

/-- `nlv ⬝ r` with the rotation by `δ` removed from the current part (`nrotation_pair`): the
swing part, `u₃r₃` and the line part `ψw − φy`. -/
def nlvNrightScalar (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
    (-(c.ωc : ℂ) + -s) * (2 * c.H * s + c.D) / c.ω0 +
          -(2 * c.H * (s + c.ωc) * (s / c.ω0)) +
        (-(c.D : ℂ) + -(2 * c.H * s)) * s / c.ω0 +
      c.nu3 R X ωb x s * c.nr3 R X ωb x s +
      (c.nψ R X ωb x s * c.nw R X ωb x s -
        c.nφ R X ωb x s * c.ny R X ωb x s)

/-- The coefficient `Λ'/(ω₀Λ²)` of `P` in `nlvNrightScalar` (`nlv_nright_polynomial`). -/
def nlvNrightCoeff (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  c.nΛd R X ωb x s / (c.ω0 * c.nΛ R X ωb x s ^ 2)

/-- `P = AΛ + ω₀ω_c N`. -/
@[powerlib_foundation] theorem ncharP_components (x : Fin 6 → ℝ) (s : ℂ) :
    c.ncharP R X ωb x s =
      c.nA s * c.nΛ R X ωb x s + c.ω0 * c.ωc * c.nN R X ωb x s := by
  rfl

/-- `P' = A'Λ + AΛ' + ω₀ω_c N'`. -/
@[powerlib_foundation] theorem ncharPd_components (x : Fin 6 → ℝ) (s : ℂ) :
    c.ncharPd R X ωb x s =
      c.nAd s * c.nΛ R X ωb x s + c.nA s * c.nΛd R X ωb x s +
        c.ω0 * c.ωc * c.nNd R X ωb x s := by
  rfl

/-- `N` through `p_δ = −E q_E`, `q_δ = E p_E`. -/
@[powerlib_foundation] theorem nN_compact (x : Fin 6 → ℝ) (s : ℂ) :
    c.nN R X ωb x s =
      -(x 3) * (nqE x * c.nT x s + c.kq * npE x ^ 2) * nΔ R X ωb s +
        x 3 ^ 2 * X * ωb ^ 2 * c.nT x s +
        c.kq * x 3 ^ 2 * (x 3 - X * nqE x) * ωb ^ 2 := by
  simp only [nN, npδ_eq_neg_mul_nqE, nqδ_eq_mul_npE]
  push_cast
  ring

/-- `N'` through `p_δ = −E q_E`, `q_δ = E p_E`. -/
@[powerlib_foundation] theorem nNd_compact (x : Fin 6 → ℝ) (s : ℂ) :
    c.nNd R X ωb x s =
      -(x 3) * nqE x * c.τ * nΔ R X ωb s -
        x 3 * (nqE x * c.nT x s + c.kq * npE x ^ 2) *
          (2 * X * nρ R X ωb s) +
        x 3 ^ 2 * X * ωb ^ 2 * c.τ := by
  simp only [nNd, npδ_eq_neg_mul_nqE, nqδ_eq_mul_npE]
  push_cast
  ring

/-- The swing part of `nlvNrightScalar` is `−A'/ω₀`. -/
@[powerlib_foundation] theorem nswing_nlv_closed
    {s : ℂ} (hω0 : c.ω0 ≠ 0) :
    (-(c.ωc : ℂ) + -s) * (2 * c.H * s + c.D) / c.ω0 +
          -(2 * c.H * (s + c.ωc) * (s / c.ω0)) +
        (-(c.D : ℂ) + -(2 * c.H * s)) * s / c.ω0 = -c.nAd s / c.ω0 := by
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  simp only [nAd]
  field_simp
  ring

/-- The network part of `nlvNrightScalar`: `u₃r₃ + (ψw − φy) = −ω_c N'/Λ + ω_c Λ' N/Λ²`. -/
@[powerlib_foundation] theorem nnetwork_nlv_closed
    (x : Fin 6 → ℝ) {s : ℂ} (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nu3 R X ωb x s * c.nr3 R X ωb x s + c.nlinePairClosed R X ωb x s =
      -(c.ωc * c.nNd R X ωb x s / c.nΛ R X ωb x s) +
        c.ωc * c.nΛd R X ωb x s * c.nN R X ωb x s /
          c.nΛ R X ωb x s ^ 2 := by
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  rw [c.nN_compact R X ωb x s, c.nNd_compact R X ωb x s]
  simp only [nu3, nr3, nlinePairClosed, nΛd, nqδ_eq_mul_npE]
  push_cast
  field_simp
  simp only [nΛ, nΔ]
  ring

end DynQV
end VoltageModulation
end powerlib.GFM
