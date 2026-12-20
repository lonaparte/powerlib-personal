import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q2Stage5Root

/-! # The last boundary-layer determinant of the ideal design: the last stage of `quintic10Q2`

Part `Q2Target` of the proof split of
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
* `quintic10Q2_stage5_root_target` —
  `quintic10Q2Stage5Root kp ki ρ r w c P = ki * delta10Q1 kp ki ρ r w c P`
* `quintic10Q2_stage5_target` — `quintic10Q2Stage5 kp ki ρ r w c P = ki * delta10Q1 kp ki ρ r w c P`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio M, powerlib_domain] theorem quintic10Q2_stage5_root_target (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage5Root kp ki ρ r w c P = ki * delta10Q1 kp ki ρ r w c P := by
  simp only [quintic10Q2Stage5Root, quintic10Q2Stage5RootR0, quintic10Q2Stage5RootR1,
    quintic10Q2Stage5RootR2, quintic10Q2Stage5RootR3, quintic10Q2Stage5RootR4,
    quintic10Q2Stage5RootR5, quintic10Q2Stage5RootR6, quintic10Q2Stage5RootR7,
    quintic10Q2Stage5RootR8, quintic10Q2Stage5RootR9, delta10Q1, delta10R0Q1,
    delta10R1Q1, delta10R2Q1,
    delta10R4Q1, delta10R5Q1, delta10R6Q1, delta10R7Q1]
  poly_rfl

@[tmio M, powerlib_domain] theorem quintic10Q2_stage5_target (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage5 kp ki ρ r w c P = ki * delta10Q1 kp ki ρ r w c P := by
  rw [quintic10Q2_stage5_normalized, quintic10Q2_stage5_root_target]

end powerlib.GFM.FullModel.IdealLevel.Internal
