import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q2Stage5Merge

/-! # The last boundary-layer determinant of the ideal design, part `Q2Stage5Root`

Part `Q2Stage5Root` of the proof split of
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
* `quintic10Q2Stage5Root` — definition
* `quintic10Q2_stage5_normalized` —
  `quintic10Q2Stage5 kp ki ρ r w c P = quintic10Q2Stage5Root kp ki ρ r w c P`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q2Stage5Root (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
(
quintic10Q2Stage5RootR0 (kp) (ki) (ρ) (r) (w) (c) (P) +
r * quintic10Q2Stage5RootR1 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (2:ℕ) * quintic10Q2Stage5RootR2 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (3:ℕ) * quintic10Q2Stage5RootR3 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (4:ℕ) * quintic10Q2Stage5RootR4 (kp) (ki) (ρ) (r) (w) (c) (P)))) +
(
(
r ^ (5:ℕ) * quintic10Q2Stage5RootR5 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (6:ℕ) * quintic10Q2Stage5RootR6 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (7:ℕ) * quintic10Q2Stage5RootR7 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (8:ℕ) * quintic10Q2Stage5RootR8 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (9:ℕ) * quintic10Q2Stage5RootR9 (kp) (ki) (ρ) (r) (w) (c) (P)))))

@[tmio T, powerlib_foundation] theorem quintic10Q2_stage5_normalized (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage5 kp ki ρ r w c P = quintic10Q2Stage5Root kp ki ρ r w c P := by
  simp only [quintic10Q2Stage5, quintic10Q2Stage5C0, quintic10Q2Stage5C1,
    quintic10Q2Stage5C2, quintic10Q2Stage5C3, quintic10Q2Stage5Root]
  have h0 := quintic10Q2Stage5RootR0_eq kp ki ρ r w c P
  have h1 := quintic10Q2Stage5RootR1_eq kp ki ρ r w c P
  have h2 := quintic10Q2Stage5RootR2_eq kp ki ρ r w c P
  have h3 := quintic10Q2Stage5RootR3_eq kp ki ρ r w c P
  have h4 := quintic10Q2Stage5RootR4_eq kp ki ρ r w c P
  have h5 := quintic10Q2Stage5RootR5_eq kp ki ρ r w c P
  have h6 := quintic10Q2Stage5RootR6_eq kp ki ρ r w c P
  have h7 := quintic10Q2Stage5RootR7_eq kp ki ρ r w c P
  have h8 := quintic10Q2Stage5RootR8_eq kp ki ρ r w c P
  have h9 := quintic10Q2Stage5RootR9_eq kp ki ρ r w c P
  linear_combination h0 + r * h1 + r ^ (2:ℕ) * h2 + r ^ (3:ℕ) * h3 + r ^ (4:ℕ) * h4 + r ^ (5:ℕ) * h5 + r ^ (6:ℕ) * h6 + r ^ (7:ℕ) * h7 + r ^ (8:ℕ) * h8 + r ^ (9:ℕ) * h9

end powerlib.GFM.FullModel.IdealLevel.Internal
