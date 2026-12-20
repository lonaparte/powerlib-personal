import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q4Stage5

/-! # The last boundary-layer determinant of the ideal design: the last stage of `quintic10Q4`

Part `Q4Target` of the proof split of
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
* `quintic10Q4_stage5_target` — identity `quintic10Q4Stage5 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio T, powerlib_foundation] theorem quintic10Q4_stage5_target (kp ki ρ r w c P : ℝ) :
    quintic10Q4Stage5 (kp) (ki) (ρ) (r) (w) (c) (P) = ki * delta10Q3 kp ki ρ r w c P := by
  simp only [quintic10Q4Stage5, delta10Q3, delta10R1Q3, delta10R3Q3, delta10R5Q3,
    delta10R6Q3, delta10R7Q3]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
