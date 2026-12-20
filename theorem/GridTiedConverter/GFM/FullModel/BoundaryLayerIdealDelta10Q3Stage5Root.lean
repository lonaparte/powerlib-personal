import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q3Stage5MergeHigh

/-! # The last boundary-layer determinant of the ideal design, part `Q3Stage5Root`

Part `Q3Stage5Root` of the proof split of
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
* `quintic10Q3Stage5Root` — definition
* `quintic10Q3_stage5_root` — identity `quintic10Q3Stage4 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q3Stage5Root (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
(
quintic10Q3Stage5RootR0 (kp) (ki) (ρ) (r) (w) (c) (P) +
r * quintic10Q3Stage5RootR1 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (2:ℕ) * quintic10Q3Stage5RootR2 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (3:ℕ) * quintic10Q3Stage5RootR3 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (4:ℕ) * quintic10Q3Stage5RootR4 (kp) (ki) (ρ) (r) (w) (c) (P)))) +
(
(
r ^ (5:ℕ) * quintic10Q3Stage5RootR5 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (6:ℕ) * quintic10Q3Stage5RootR6 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (7:ℕ) * quintic10Q3Stage5RootR7 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (8:ℕ) * quintic10Q3Stage5RootR8 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (9:ℕ) * quintic10Q3Stage5RootR9 (kp) (ki) (ρ) (r) (w) (c) (P)))))

@[tmio T, powerlib_foundation] theorem quintic10Q3_stage5_root (kp ki ρ r w c P : ℝ) :
    quintic10Q3Stage4 (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c)
      (kp) (ki) (ρ) (r) (w) (c) (P) = quintic10Q3Stage5Root (kp) (ki) (ρ) (r) (w) (c) (P) := by
  simp only [quintic10Q3Stage4]
  rw [quintic10Q3_stage5_chunk0, quintic10Q3_stage5_chunk1, quintic10Q3_stage5_chunk2, quintic10Q3_stage5_chunk3, quintic10Q3_stage5_chunk4]
  have h0 := quintic10Q3_stage5_merge_r0 kp ki ρ r w c P
  have h1 := quintic10Q3_stage5_merge_r1 kp ki ρ r w c P
  have h2 := quintic10Q3_stage5_merge_r2 kp ki ρ r w c P
  have h3 := quintic10Q3_stage5_merge_r3 kp ki ρ r w c P
  have h4 := quintic10Q3_stage5_merge_r4 kp ki ρ r w c P
  have h5 := quintic10Q3_stage5_merge_r5 kp ki ρ r w c P
  have h6 := quintic10Q3_stage5_merge_r6 kp ki ρ r w c P
  have h7 := quintic10Q3_stage5_merge_r7 kp ki ρ r w c P
  have h8 := quintic10Q3_stage5_merge_r8 kp ki ρ r w c P
  have h9 := quintic10Q3_stage5_merge_r9 kp ki ρ r w c P
  simp only [quintic10Q3Stage5C0, quintic10Q3Stage5C1, quintic10Q3Stage5C2, quintic10Q3Stage5C3, quintic10Q3Stage5C4, quintic10Q3Stage5Root]
  linear_combination h0 + r * h1 + r ^ (2:ℕ) * h2 + r ^ (3:ℕ) * h3 + r ^ (4:ℕ) * h4 + r ^ (5:ℕ) * h5 + r ^ (6:ℕ) * h6 + r ^ (7:ℕ) * h7 + r ^ (8:ℕ) * h8 + r ^ (9:ℕ) * h9

end powerlib.GFM.FullModel.IdealLevel.Internal
