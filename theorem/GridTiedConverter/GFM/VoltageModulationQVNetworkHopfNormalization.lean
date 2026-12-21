import theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopfPolynomialIdentity

/-! # Dynamic Q–V loop behind a dynamic line: eigen-data, part `Normalization`

Part `Normalization` of the proof split of
`theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`; see its
header for the model boundary and the literature.

Results
* `nlv_nright` — identity `c.nlv … = …`
* `nleft_nright` — `c.nleft R X ωb x s ⬝ᵥ c.nright R X ωb x s = 1`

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

/-- At a root of `P`, `nlvNrightScalar = −P'/(ω₀Λ)`. -/
@[powerlib_foundation] private theorem nlv_nright_scalar
    (x : Fin 6 → ℝ) {s : ℂ} (hω0 : c.ω0 ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0)
    (hP : c.ncharP R X ωb x s = 0) :
    c.nlvNrightScalar R X ωb x s =
      -c.ncharPd R X ωb x s / (c.ω0 * c.nΛ R X ωb x s) := by
  rw [c.nlv_nright_polynomial R X ωb x hω0 hτ hΔ hΛ, hP, mul_zero, add_zero]

/-- At a root `s` of the sextic `P`, `nlv ⬝ r = −P'(s)/(ω₀Λ(s))`. -/
@[tmio M, powerlib_domain] theorem nlv_nright (x : Fin 6 → ℝ) {s : ℂ} (hω0 : c.ω0 ≠ 0)
    (hτ : c.τ ≠ 0) (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0)
    (hP : c.ncharP R X ωb x s = 0) :
    c.nlv R X ωb x s ⬝ᵥ c.nright R X ωb x s =
      -(c.ncharPd R X ωb x s) / (c.ω0 * c.nΛ R X ωb x s) := by
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nlv, nright, dotProduct, Fin.sum_univ_six]
  rw [add_assoc, nrotation_pair]
  exact c.nlv_nright_scalar R X ωb x hω0 hτ hΔ hΛ hP

/-- At a simple root `s` of the sextic `P` (`P'(s) ≠ 0`), `nleft ⬝ r = 1`. -/
@[tmio M, powerlib_domain] theorem nleft_nright (x : Fin 6 → ℝ) {s : ℂ} (hω0 : c.ω0 ≠ 0)
    (hτ : c.τ ≠ 0) (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0)
    (hP : c.ncharP R X ωb x s = 0) (hd : c.ncharPd R X ωb x s ≠ 0) :
    c.nleft R X ωb x s ⬝ᵥ c.nright R X ωb x s = 1 := by
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  rw [nleft, smul_dotProduct, c.nlv_nright R X ωb x hω0 hτ hΔ hΛ hP, smul_eq_mul]
  field_simp

end DynQV
end VoltageModulation
end powerlib.GFM
