import theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopfPolynomial

/-! # Dynamic Q–V loop behind a dynamic line: eigen-data, part `PolynomialIdentity`

Part `PolynomialIdentity` of the proof split of
`theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopf`; see its
header for the model boundary and the literature.

Results
* `nlv_nright_polynomial` — identity `c.nlvNrightScalar … = …`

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

/-- `nlvNrightScalar = −P'/(ω₀Λ) + (Λ'/(ω₀Λ²)) P` for every `s` with `Δ(s), Λ(s) ≠ 0`. -/
@[powerlib_foundation] theorem nlv_nright_polynomial
    (x : Fin 6 → ℝ) {s : ℂ} (hω0 : c.ω0 ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nlvNrightScalar R X ωb x s =
      -c.ncharPd R X ωb x s / (c.ω0 * c.nΛ R X ωb x s) +
        c.nlvNrightCoeff R X ωb x s * c.ncharP R X ωb x s := by
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  simp only [nlvNrightScalar]
  rw [c.nline_pair_closed R X ωb x hΔ]
  rw [c.nswing_nlv_closed hω0, add_assoc,
    c.nnetwork_nlv_closed R X ωb x hτ hΔ hΛ]
  rw [c.ncharP_components R X ωb x s, c.ncharPd_components R X ωb x s]
  simp only [nlvNrightCoeff]
  field_simp
  ring

end DynQV
end VoltageModulation
end powerlib.GFM
