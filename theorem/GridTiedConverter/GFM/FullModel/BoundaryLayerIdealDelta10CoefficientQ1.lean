import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ

/-! # The last boundary-layer determinant of the ideal design, part `CoefficientQ1`

Part `CoefficientQ1` of the proof split of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`. The identity
`Δ₁₀ = k_i q · IdealLevel.delta10R` of the ideal design (`IdealLevel.quinticBilharz10_eq`) is
checked by the kernel with the reflective polynomial-identity check `poly_rfl` of
`theorem/Dynamics/PolyIdentity.lean`, split into files: the parts of `delta10R` (`Data*`), the
Horner form `quintic10H` of the Bilharz determinant and its coefficients `quintic10Q1` …
`quintic10Q7` in powers of `q` (`Form`, `QuinticQ*`), the staged identities that evaluate these
coefficients at the coefficients of the fast block (`Q2Stage*`, `Q3Stage*`, `Q4Stage*`, `*Target`,
`Coefficient*`) and their assembly (`Identity`, `Params`).

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; see its
header for the model boundary and the literature.

Results
* `quintic10Q1_physical` — identity `quintic10Q1 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio M, powerlib_domain] theorem quintic10Q1_physical (kp ki ρ r w c P : ℝ) :
    quintic10Q1 (kp + ρ + r) (2 * w) (kp * r + kp * P + ρ * r - w ^ (2:ℕ) + ki + c) (kp * w + 2 * ρ * w + r * w) (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c) (kp) (kp * w * P + ρ * r * w + ki * w) (ki * r * P) (kp * r + ki) (ki * w * P) (kp * w) (ki * r) (ki * w) = ki * delta10Q0 kp ki ρ r w c P := by
  simp only [quintic10Q1, delta10Q0, delta10R0Q0, delta10R1Q0, delta10R2Q0, delta10R3Q0, delta10R4Q0, delta10R5Q0]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
