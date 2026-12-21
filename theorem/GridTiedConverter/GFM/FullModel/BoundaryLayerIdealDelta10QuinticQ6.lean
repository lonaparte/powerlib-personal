import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ5

/-! # The last boundary-layer determinant of the ideal design, part `QuinticQ6`

Part `QuinticQ6` of the proof split of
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
* `quintic10Q6` — definition

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q6 (x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 : ℝ) : ℝ :=
  (
(
(
(
(
(-2) * x4 ^ (2:ℕ) * a2 ^ (3:ℕ) * a1 * b0 ^ (2:ℕ) +
(
(2) * x4 ^ (2:ℕ) * a2 ^ (2:ℕ) * a1 ^ (3:ℕ) * a0 +
(2) * x4 ^ (2:ℕ) * a2 ^ (2:ℕ) * a1 ^ (2:ℕ) * b1 * b0)) +
(
x4 * y4 ^ (2:ℕ) * a2 ^ (4:ℕ) * b0 ^ (2:ℕ) +
(
-(x4 * y4 ^ (2:ℕ) * a2 ^ (3:ℕ) * a1 ^ (2:ℕ) * a0) +
-(x4 * y4 ^ (2:ℕ) * a2 ^ (3:ℕ) * a1 * b1 * b0)))) +
(
(
x4 * y4 * a2 ^ (3:ℕ) * b1 * b0 ^ (2:ℕ) +
(
-(x4 * y4 * a2 ^ (2:ℕ) * a1 ^ (2:ℕ) * b1 * a0) +
-(x4 * y4 * a2 ^ (2:ℕ) * a1 * b1 ^ (2:ℕ) * b0))) +
(
(2) * x4 * x3 * a2 ^ (4:ℕ) * b0 ^ (2:ℕ) +
(
(-2) * x4 * x3 * a2 ^ (3:ℕ) * a1 ^ (2:ℕ) * a0 +
(-2) * x4 * x3 * a2 ^ (3:ℕ) * a1 * b1 * b0)))) +
(
(
(
(5) * x4 * a2 ^ (3:ℕ) * a0 * b0 ^ (2:ℕ) +
(
(-4) * x4 * a2 ^ (2:ℕ) * a1 ^ (2:ℕ) * a0 ^ (2:ℕ) +
(-3) * x4 * a2 ^ (2:ℕ) * a1 * b1 * a0 * b0)) +
(
(5) * x4 * a2 ^ (2:ℕ) * b1 ^ (2:ℕ) * b0 ^ (2:ℕ) +
(
(-4) * x4 * a2 * a1 ^ (2:ℕ) * b1 ^ (2:ℕ) * a0 +
(-4) * x4 * a2 * a1 * b1 ^ (3:ℕ) * b0))) +
(
(
-(y4 * y3 * a2 ^ (4:ℕ) * b0 ^ (2:ℕ)) +
(
y4 * y3 * a2 ^ (3:ℕ) * a1 ^ (2:ℕ) * a0 +
y4 * y3 * a2 ^ (3:ℕ) * a1 * b1 * b0)) +
(
(-2) * y4 * a2 ^ (3:ℕ) * a0 ^ (2:ℕ) * b0 +
(
(-3) * y4 * a2 ^ (2:ℕ) * a1 * b1 * a0 ^ (2:ℕ) +
(-4) * y4 * a2 ^ (2:ℕ) * b1 ^ (2:ℕ) * a0 * b0))))) +
(
(
(
(
-(y4 * a2 * a1 * b1 ^ (3:ℕ) * a0) +
(
-(y4 * a2 * b1 ^ (4:ℕ) * b0) +
(-2) * x3 * a2 ^ (3:ℕ) * a1 * a0 ^ (2:ℕ))) +
(
(-3) * x3 * a2 ^ (3:ℕ) * b1 * a0 * b0 +
(
-(x3 * a2 ^ (2:ℕ) * a1 * b1 ^ (2:ℕ) * a0) +
-(x3 * a2 ^ (2:ℕ) * b1 ^ (3:ℕ) * b0)))) +
(
(
-(y3 * a2 ^ (3:ℕ) * a1 * a0 * b0) +
(
(-5) * y3 * a2 ^ (3:ℕ) * b1 * b0 ^ (2:ℕ) +
(4) * y3 * a2 ^ (2:ℕ) * a1 ^ (2:ℕ) * b1 * a0)) +
(
(4) * y3 * a2 ^ (2:ℕ) * a1 * b1 ^ (2:ℕ) * b0 +
(
(-5) * x2 * a2 ^ (4:ℕ) * b0 ^ (2:ℕ) +
(4) * x2 * a2 ^ (3:ℕ) * a1 ^ (2:ℕ) * a0)))) +
(
(
(
(4) * x2 * a2 ^ (3:ℕ) * a1 * b1 * b0 +
(
(2) * a2 ^ (4:ℕ) * y2 * a0 * b0 +
(2) * a2 ^ (4:ℕ) * x1 * a1 * a0)) +
(
a2 ^ (4:ℕ) * x1 * b1 * b0 +
(
a2 ^ (4:ℕ) * a1 * y1 * b0 +
a2 ^ (3:ℕ) * y2 * a1 * b1 * a0))) +
(
(
a2 ^ (3:ℕ) * y2 * b1 ^ (2:ℕ) * b0 +
(
(2) * a2 ^ (2:ℕ) * a1 * a0 ^ (3:ℕ) +
(5) * a2 ^ (2:ℕ) * b1 * a0 ^ (2:ℕ) * b0)) +
(
(
(4) * a2 * a1 * b1 ^ (2:ℕ) * a0 ^ (2:ℕ) +
(5) * a2 * b1 ^ (3:ℕ) * a0 * b0) +
(
a1 * b1 ^ (4:ℕ) * a0 +
b1 ^ (5:ℕ) * b0))))))

end powerlib.GFM.FullModel.IdealLevel.Internal
