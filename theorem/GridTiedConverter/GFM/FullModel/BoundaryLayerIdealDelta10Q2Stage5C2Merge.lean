import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q2Stage5C2MergeB

/-! # The last boundary-layer determinant of the ideal design, part `Q2Stage5C2Merge`

Part `Q2Stage5C2Merge` of the proof split of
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
* `quintic10Q2Stage5C2` — definition
* `quintic10Q2Stage5C2_eq` — identity `quintic10Q2Stage5C2X0 … = …`
* `quintic10Q2_stage5_chunk2` — identity `quintic10Q2Stage4C2 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q2Stage5C2 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
(
quintic10Q2Stage5C2R0 (kp) (ki) (ρ) (r) (w) (c) (P) +
r * quintic10Q2Stage5C2R1 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (2:ℕ) * quintic10Q2Stage5C2R2 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (3:ℕ) * quintic10Q2Stage5C2R3 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (4:ℕ) * quintic10Q2Stage5C2R4 (kp) (ki) (ρ) (r) (w) (c) (P)))) +
(
(
r ^ (5:ℕ) * quintic10Q2Stage5C2R5 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (6:ℕ) * quintic10Q2Stage5C2R6 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (7:ℕ) * quintic10Q2Stage5C2R7 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (8:ℕ) * quintic10Q2Stage5C2R8 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (9:ℕ) * quintic10Q2Stage5C2R9 (kp) (ki) (ρ) (r) (w) (c) (P)))))

@[tmio T, powerlib_foundation] theorem quintic10Q2Stage5C2_eq (kp ki ρ r w c P : ℝ) :
    (quintic10Q2Stage5C2X0 (kp) (ki) (ρ) (r) (w) (c) (P) + quintic10Q2Stage5C2X1 (kp) (ki) (ρ) (r) (w) (c) (P)) + (quintic10Q2Stage5C2X2 (kp) (ki) (ρ) (r) (w) (c) (P) + quintic10Q2Stage5C2X3 (kp) (ki) (ρ) (r) (w) (c) (P)) = quintic10Q2Stage5C2 (kp) (ki) (ρ) (r) (w) (c) (P) := by
  simp only [quintic10Q2Stage5C2X0, quintic10Q2Stage5C2X1,
    quintic10Q2Stage5C2X2, quintic10Q2Stage5C2X3, quintic10Q2Stage5C2]
  have h0 := quintic10Q2Stage5C2R0_eq kp ki ρ r w c P
  have h1 := quintic10Q2Stage5C2R1_eq kp ki ρ r w c P
  have h2 := quintic10Q2Stage5C2R2_eq kp ki ρ r w c P
  have h3 := quintic10Q2Stage5C2R3_eq kp ki ρ r w c P
  have h4 := quintic10Q2Stage5C2R4_eq kp ki ρ r w c P
  have h5 := quintic10Q2Stage5C2R5_eq kp ki ρ r w c P
  have h6 := quintic10Q2Stage5C2R6_eq kp ki ρ r w c P
  have h7 := quintic10Q2Stage5C2R7_eq kp ki ρ r w c P
  have h8 := quintic10Q2Stage5C2R8_eq kp ki ρ r w c P
  have h9 := quintic10Q2Stage5C2R9_eq kp ki ρ r w c P
  linear_combination h0 + r * h1 + r ^ (2:ℕ) * h2 + r ^ (3:ℕ) * h3 +
    r ^ (4:ℕ) * h4 + r ^ (5:ℕ) * h5 + r ^ (6:ℕ) * h6 + r ^ (7:ℕ) * h7 +
    r ^ (8:ℕ) * h8 + r ^ (9:ℕ) * h9

@[tmio T, powerlib_foundation] theorem quintic10Q2_stage5_chunk2 (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage4C2 (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c) kp ki ρ r w c P = quintic10Q2Stage5C2 (kp) (ki) (ρ) (r) (w) (c) (P) := by
  simp only [quintic10Q2Stage4C2]
  rw [quintic10Q2_stage5_chunk2_x0, quintic10Q2_stage5_chunk2_x1,
    quintic10Q2_stage5_chunk2_x2, quintic10Q2_stage5_chunk2_x3,
    quintic10Q2Stage5C2_eq]

end powerlib.GFM.FullModel.IdealLevel.Internal
