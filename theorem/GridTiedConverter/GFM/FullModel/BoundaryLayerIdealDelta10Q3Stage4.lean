import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q3Stage4B

/-! # The last boundary-layer determinant of the ideal design, part `Q3Stage4`

Part `Q3Stage4` of the proof split of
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
* `quintic10Q3Stage4` — definition
* `quintic10Q3_stage4` — identity `quintic10Q3Stage3 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q3Stage4 (x2 kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
quintic10Q3Stage4C0 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) +
quintic10Q3Stage4C1 (x2) (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
quintic10Q3Stage4C2 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) +
(
quintic10Q3Stage4C3 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) +
quintic10Q3Stage4C4 (x2) (kp) (ki) (ρ) (r) (w) (c) (P))))

@[tmio T, powerlib_foundation] theorem quintic10Q3_stage4 (x2 kp ki ρ r w c P : ℝ) :
    quintic10Q3Stage3 (kp * r + kp * P + ρ * r - w ^ (2:ℕ) + ki + c)
      (x2) (kp) (ki) (ρ) (r) (w) (c) (P) = quintic10Q3Stage4 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) := by
  simp only [quintic10Q3Stage3, quintic10Q3Stage4]
  rw [quintic10Q3_stage4_chunk0, quintic10Q3_stage4_chunk1, quintic10Q3_stage4_chunk2, quintic10Q3_stage4_chunk3, quintic10Q3_stage4_chunk4]

end powerlib.GFM.FullModel.IdealLevel.Internal
