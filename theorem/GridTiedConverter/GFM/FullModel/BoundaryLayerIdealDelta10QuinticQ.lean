import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ7

/-! # The last boundary-layer determinant of the ideal design: the Horner form in powers of `q`

Part `QuinticQ` of the proof split of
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
* `quintic10H_qPolynomial` — identity `quintic10H … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio T, powerlib_foundation] theorem quintic10H_qPolynomial (x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 q : ℝ) :
    quintic10H x4 y4 x3 y3 (x2 + q * a2) y2 (x1 + q * a1) (y1 + q * b1)
      (q * a0) (q * b0) = (
(
q * quintic10Q1 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
(
q ^ (2:ℕ) * quintic10Q2 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
q ^ (3:ℕ) * quintic10Q3 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0)) +
(
(
q ^ (4:ℕ) * quintic10Q4 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
q ^ (5:ℕ) * quintic10Q5 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0) +
(
q ^ (6:ℕ) * quintic10Q6 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
q ^ (7:ℕ) * quintic10Q7 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0))) := by
  simp only [quintic10H, quintic10Q1, quintic10Q2, quintic10Q3, quintic10Q4, quintic10Q5,
    quintic10Q6, quintic10Q7]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
