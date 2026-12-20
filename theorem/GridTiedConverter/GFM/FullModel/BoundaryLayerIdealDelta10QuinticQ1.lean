import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Form

/-! # The last boundary-layer determinant of the ideal design, part `QuinticQ1`

Part `QuinticQ1` of the proof split of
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
* `quintic10Q1` — definition

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q1 (x4 y4 x3 y3 x2 _a2 y2 x1 _a1 y1 _b1 a0 b0 : ℝ) : ℝ :=
  (
(
(
(
(
(
(
x4 ^ (4:ℕ) * x1 ^ (4:ℕ) * a0 +
x4 ^ (4:ℕ) * x1 ^ (3:ℕ) * y1 * b0) +
(
(3) * x4 ^ (3:ℕ) * y4 * x1 ^ (3:ℕ) * y1 * a0 +
(3) * x4 ^ (3:ℕ) * y4 * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0)) +
(
(
(-2) * x4 ^ (3:ℕ) * x3 * x2 * x1 ^ (3:ℕ) * a0 +
(-2) * x4 ^ (3:ℕ) * x3 * x2 * x1 ^ (2:ℕ) * y1 * b0) +
(
(-3) * x4 ^ (3:ℕ) * x3 * y2 * x1 ^ (2:ℕ) * y1 * a0 +
(
(-3) * x4 ^ (3:ℕ) * x3 * y2 * x1 * y1 ^ (2:ℕ) * b0 +
x4 ^ (3:ℕ) * y3 * y2 * x1 ^ (3:ℕ) * a0)))) +
(
(
(
x4 ^ (3:ℕ) * y3 * y2 * x1 ^ (2:ℕ) * y1 * b0 +
-(x4 ^ (3:ℕ) * x2 * y2 ^ (2:ℕ) * x1 ^ (2:ℕ) * a0)) +
(
-(x4 ^ (3:ℕ) * x2 * y2 ^ (2:ℕ) * x1 * y1 * b0) +
(
-(x4 ^ (3:ℕ) * y2 ^ (3:ℕ) * x1 * y1 * a0) +
-(x4 ^ (3:ℕ) * y2 ^ (3:ℕ) * y1 ^ (2:ℕ) * b0)))) +
(
(
(3) * x4 ^ (2:ℕ) * y4 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * a0 +
(3) * x4 ^ (2:ℕ) * y4 ^ (2:ℕ) * x1 * y1 ^ (3:ℕ) * b0) +
(
-(x4 ^ (2:ℕ) * y4 * x3 * x2 * x1 ^ (2:ℕ) * y1 * a0) +
(
-(x4 ^ (2:ℕ) * y4 * x3 * x2 * x1 * y1 ^ (2:ℕ) * b0) +
(-3) * x4 ^ (2:ℕ) * y4 * x3 * y2 * x1 * y1 ^ (2:ℕ) * a0))))) +
(
(
(
(
(-3) * x4 ^ (2:ℕ) * y4 * x3 * y2 * y1 ^ (3:ℕ) * b0 +
(-3) * x4 ^ (2:ℕ) * y4 * y3 * x2 * x1 ^ (3:ℕ) * a0) +
(
(-3) * x4 ^ (2:ℕ) * y4 * y3 * x2 * x1 ^ (2:ℕ) * y1 * b0 +
-(x4 ^ (2:ℕ) * y4 * y3 * y2 * x1 ^ (2:ℕ) * y1 * a0))) +
(
(
-(x4 ^ (2:ℕ) * y4 * y3 * y2 * x1 * y1 ^ (2:ℕ) * b0) +
(2) * x4 ^ (2:ℕ) * y4 * x2 ^ (2:ℕ) * y2 * x1 ^ (2:ℕ) * a0) +
(
(2) * x4 ^ (2:ℕ) * y4 * x2 ^ (2:ℕ) * y2 * x1 * y1 * b0 +
(
(2) * x4 ^ (2:ℕ) * y4 * x2 * y2 ^ (2:ℕ) * x1 * y1 * a0 +
(2) * x4 ^ (2:ℕ) * y4 * x2 * y2 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0)))) +
(
(
(
-(x4 ^ (2:ℕ) * x3 ^ (3:ℕ) * x1 * y1 ^ (2:ℕ) * a0) +
-(x4 ^ (2:ℕ) * x3 ^ (3:ℕ) * y1 ^ (3:ℕ) * b0)) +
(
(2) * x4 ^ (2:ℕ) * x3 ^ (2:ℕ) * y3 * x1 ^ (2:ℕ) * y1 * a0 +
(
(2) * x4 ^ (2:ℕ) * x3 ^ (2:ℕ) * y3 * x1 * y1 ^ (2:ℕ) * b0 +
x4 ^ (2:ℕ) * x3 ^ (2:ℕ) * x2 ^ (2:ℕ) * x1 ^ (2:ℕ) * a0))) +
(
(
x4 ^ (2:ℕ) * x3 ^ (2:ℕ) * x2 ^ (2:ℕ) * x1 * y1 * b0 +
x4 ^ (2:ℕ) * x3 ^ (2:ℕ) * x2 * y2 * x1 * y1 * a0) +
(
x4 ^ (2:ℕ) * x3 ^ (2:ℕ) * x2 * y2 * y1 ^ (2:ℕ) * b0 +
(
-(x4 ^ (2:ℕ) * x3 * y3 ^ (2:ℕ) * x1 ^ (3:ℕ) * a0) +
-(x4 ^ (2:ℕ) * x3 * y3 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 * b0))))))) +
(
(
(
(
(
x4 ^ (2:ℕ) * x3 * y3 * x2 * y2 * x1 ^ (2:ℕ) * a0 +
x4 ^ (2:ℕ) * x3 * y3 * x2 * y2 * x1 * y1 * b0) +
(
x4 ^ (2:ℕ) * x3 * y3 * y2 ^ (2:ℕ) * x1 * y1 * a0 +
x4 ^ (2:ℕ) * x3 * y3 * y2 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0)) +
(
(
(3) * x4 ^ (2:ℕ) * x3 * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * a0 +
(3) * x4 ^ (2:ℕ) * x3 * x1 * y1 ^ (3:ℕ) * b0) +
(
(-4) * x4 ^ (2:ℕ) * y3 * x1 ^ (3:ℕ) * y1 * a0 +
(
(-4) * x4 ^ (2:ℕ) * y3 * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0 +
(2) * x4 ^ (2:ℕ) * x2 ^ (2:ℕ) * x1 ^ (3:ℕ) * a0)))) +
(
(
(
(2) * x4 ^ (2:ℕ) * x2 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 * b0 +
(5) * x4 ^ (2:ℕ) * x2 * y2 * x1 ^ (2:ℕ) * y1 * a0) +
(
(5) * x4 ^ (2:ℕ) * x2 * y2 * x1 * y1 ^ (2:ℕ) * b0 +
(
(3) * x4 ^ (2:ℕ) * y2 ^ (2:ℕ) * x1 * y1 ^ (2:ℕ) * a0 +
(3) * x4 ^ (2:ℕ) * y2 ^ (2:ℕ) * y1 ^ (3:ℕ) * b0))) +
(
(
x4 * y4 ^ (3:ℕ) * x1 * y1 ^ (3:ℕ) * a0 +
x4 * y4 ^ (3:ℕ) * y1 ^ (4:ℕ) * b0) +
(
x4 * y4 ^ (2:ℕ) * x3 * x2 * x1 * y1 ^ (2:ℕ) * a0 +
(
x4 * y4 ^ (2:ℕ) * x3 * x2 * y1 ^ (3:ℕ) * b0 +
(-3) * x4 * y4 ^ (2:ℕ) * y3 * x2 * x1 ^ (2:ℕ) * y1 * a0))))) +
(
(
(
(
(-3) * x4 * y4 ^ (2:ℕ) * y3 * x2 * x1 * y1 ^ (2:ℕ) * b0 +
(-2) * x4 * y4 ^ (2:ℕ) * y3 * y2 * x1 * y1 ^ (2:ℕ) * a0) +
(
(-2) * x4 * y4 ^ (2:ℕ) * y3 * y2 * y1 ^ (3:ℕ) * b0 +
-(x4 * y4 ^ (2:ℕ) * x2 ^ (3:ℕ) * x1 ^ (2:ℕ) * a0))) +
(
(
-(x4 * y4 ^ (2:ℕ) * x2 ^ (3:ℕ) * x1 * y1 * b0) +
-(x4 * y4 ^ (2:ℕ) * x2 ^ (2:ℕ) * y2 * x1 * y1 * a0)) +
(
-(x4 * y4 ^ (2:ℕ) * x2 ^ (2:ℕ) * y2 * y1 ^ (2:ℕ) * b0) +
(
-(x4 * y4 * x3 ^ (2:ℕ) * y3 * x1 * y1 ^ (2:ℕ) * a0) +
-(x4 * y4 * x3 ^ (2:ℕ) * y3 * y1 ^ (3:ℕ) * b0))))) +
(
(
(
(2) * x4 * y4 * x3 * y3 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 * a0 +
(2) * x4 * y4 * x3 * y3 ^ (2:ℕ) * x1 * y1 ^ (2:ℕ) * b0) +
(
x4 * y4 * x3 * y3 * x2 ^ (2:ℕ) * x1 ^ (2:ℕ) * a0 +
(
x4 * y4 * x3 * y3 * x2 ^ (2:ℕ) * x1 * y1 * b0 +
x4 * y4 * x3 * y3 * x2 * y2 * x1 * y1 * a0))) +
(
(
x4 * y4 * x3 * y3 * x2 * y2 * y1 ^ (2:ℕ) * b0 +
(3) * x4 * y4 * x3 * x1 * y1 ^ (3:ℕ) * a0) +
(
(3) * x4 * y4 * x3 * y1 ^ (4:ℕ) * b0 +
(
-(x4 * y4 * y3 ^ (3:ℕ) * x1 ^ (3:ℕ) * a0) +
-(x4 * y4 * y3 ^ (3:ℕ) * x1 ^ (2:ℕ) * y1 * b0)))))))) +
(
(
(
(
(
(
x4 * y4 * y3 ^ (2:ℕ) * x2 * y2 * x1 ^ (2:ℕ) * a0 +
x4 * y4 * y3 ^ (2:ℕ) * x2 * y2 * x1 * y1 * b0) +
(
x4 * y4 * y3 ^ (2:ℕ) * y2 ^ (2:ℕ) * x1 * y1 * a0 +
x4 * y4 * y3 ^ (2:ℕ) * y2 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0)) +
(
(
(-5) * x4 * y4 * y3 * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * a0 +
(-5) * x4 * y4 * y3 * x1 * y1 ^ (3:ℕ) * b0) +
(
-(x4 * y4 * x2 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 * a0) +
(
-(x4 * y4 * x2 ^ (2:ℕ) * x1 * y1 ^ (2:ℕ) * b0) +
-(x4 * y4 * x2 * y2 * x1 * y1 ^ (2:ℕ) * a0))))) +
(
(
(
-(x4 * y4 * x2 * y2 * y1 ^ (3:ℕ) * b0) +
(2) * x4 * x3 ^ (2:ℕ) * x2 * x1 * y1 ^ (2:ℕ) * a0) +
(
(2) * x4 * x3 ^ (2:ℕ) * x2 * y1 ^ (3:ℕ) * b0 +
(
(-4) * x4 * x3 * y3 * x2 * x1 ^ (2:ℕ) * y1 * a0 +
(-4) * x4 * x3 * y3 * x2 * x1 * y1 ^ (2:ℕ) * b0))) +
(
(
x4 * x3 * y3 * y2 * x1 * y1 ^ (2:ℕ) * a0 +
x4 * x3 * y3 * y2 * y1 ^ (3:ℕ) * b0) +
(
(-2) * x4 * x3 * x2 ^ (3:ℕ) * x1 ^ (2:ℕ) * a0 +
(
(-2) * x4 * x3 * x2 ^ (3:ℕ) * x1 * y1 * b0 +
(-2) * x4 * x3 * x2 ^ (2:ℕ) * y2 * x1 * y1 * a0))))) +
(
(
(
(
(-2) * x4 * x3 * x2 ^ (2:ℕ) * y2 * y1 ^ (2:ℕ) * b0 +
(4) * x4 * y3 ^ (2:ℕ) * x2 * x1 ^ (3:ℕ) * a0) +
(
(4) * x4 * y3 ^ (2:ℕ) * x2 * x1 ^ (2:ℕ) * y1 * b0 +
x4 * y3 ^ (2:ℕ) * y2 * x1 ^ (2:ℕ) * y1 * a0)) +
(
(
x4 * y3 ^ (2:ℕ) * y2 * x1 * y1 ^ (2:ℕ) * b0 +
(-3) * x4 * y3 * x2 ^ (2:ℕ) * y2 * x1 ^ (2:ℕ) * a0) +
(
(-3) * x4 * y3 * x2 ^ (2:ℕ) * y2 * x1 * y1 * b0 +
(
(-3) * x4 * y3 * x2 * y2 ^ (2:ℕ) * x1 * y1 * a0 +
(-3) * x4 * y3 * x2 * y2 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0)))) +
(
(
(
(-4) * x4 * x2 * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * a0 +
(-4) * x4 * x2 * x1 * y1 ^ (3:ℕ) * b0) +
(
(-3) * x4 * y2 * x1 * y1 ^ (3:ℕ) * a0 +
(
(-3) * x4 * y2 * y1 ^ (4:ℕ) * b0 +
-(y4 ^ (2:ℕ) * y3 * x1 * y1 ^ (3:ℕ) * a0)))) +
(
(
-(y4 ^ (2:ℕ) * y3 * y1 ^ (4:ℕ) * b0) +
-(y4 * x3 * y3 * x2 * x1 * y1 ^ (2:ℕ) * a0)) +
(
-(y4 * x3 * y3 * x2 * y1 ^ (3:ℕ) * b0) +
(
(3) * y4 * y3 ^ (2:ℕ) * x2 * x1 ^ (2:ℕ) * y1 * a0 +
(3) * y4 * y3 ^ (2:ℕ) * x2 * x1 * y1 ^ (2:ℕ) * b0)))))) +
(
(
(
(
(
(2) * y4 * y3 ^ (2:ℕ) * y2 * x1 * y1 ^ (2:ℕ) * a0 +
(2) * y4 * y3 ^ (2:ℕ) * y2 * y1 ^ (3:ℕ) * b0) +
(
y4 * y3 * x2 ^ (3:ℕ) * x1 ^ (2:ℕ) * a0 +
y4 * y3 * x2 ^ (3:ℕ) * x1 * y1 * b0)) +
(
(
y4 * y3 * x2 ^ (2:ℕ) * y2 * x1 * y1 * a0 +
y4 * y3 * x2 ^ (2:ℕ) * y2 * y1 ^ (2:ℕ) * b0) +
(
-(y4 * x2 * x1 * y1 ^ (3:ℕ) * a0) +
(
-(y4 * x2 * y1 ^ (4:ℕ) * b0) +
x3 ^ (2:ℕ) * y3 ^ (2:ℕ) * x1 * y1 ^ (2:ℕ) * a0)))) +
(
(
(
x3 ^ (2:ℕ) * y3 ^ (2:ℕ) * y1 ^ (3:ℕ) * b0 +
(-2) * x3 * y3 ^ (3:ℕ) * x1 ^ (2:ℕ) * y1 * a0) +
(
(-2) * x3 * y3 ^ (3:ℕ) * x1 * y1 ^ (2:ℕ) * b0 +
(
-(x3 * y3 ^ (2:ℕ) * x2 ^ (2:ℕ) * x1 ^ (2:ℕ) * a0) +
-(x3 * y3 ^ (2:ℕ) * x2 ^ (2:ℕ) * x1 * y1 * b0)))) +
(
(
-(x3 * y3 ^ (2:ℕ) * x2 * y2 * x1 * y1 * a0) +
-(x3 * y3 ^ (2:ℕ) * x2 * y2 * y1 ^ (2:ℕ) * b0)) +
(
(-2) * x3 * y3 * x1 * y1 ^ (3:ℕ) * a0 +
(
(-2) * x3 * y3 * y1 ^ (4:ℕ) * b0 +
-(x3 * x2 ^ (2:ℕ) * x1 * y1 ^ (2:ℕ) * a0)))))) +
(
(
(
(
-(x3 * x2 ^ (2:ℕ) * y1 ^ (3:ℕ) * b0) +
y3 ^ (4:ℕ) * x1 ^ (3:ℕ) * a0) +
(
y3 ^ (4:ℕ) * x1 ^ (2:ℕ) * y1 * b0 +
-(y3 ^ (3:ℕ) * x2 * y2 * x1 ^ (2:ℕ) * a0))) +
(
(
-(y3 ^ (3:ℕ) * x2 * y2 * x1 * y1 * b0) +
-(y3 ^ (3:ℕ) * y2 ^ (2:ℕ) * x1 * y1 * a0)) +
(
-(y3 ^ (3:ℕ) * y2 ^ (2:ℕ) * y1 ^ (2:ℕ) * b0) +
(
(2) * y3 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 ^ (2:ℕ) * a0 +
(2) * y3 ^ (2:ℕ) * x1 * y1 ^ (3:ℕ) * b0)))) +
(
(
(
(4) * y3 * x2 ^ (2:ℕ) * x1 ^ (2:ℕ) * y1 * a0 +
(4) * y3 * x2 ^ (2:ℕ) * x1 * y1 ^ (2:ℕ) * b0) +
(
(3) * y3 * x2 * y2 * x1 * y1 ^ (2:ℕ) * a0 +
(
(3) * y3 * x2 * y2 * y1 ^ (3:ℕ) * b0 +
x2 ^ (4:ℕ) * x1 ^ (2:ℕ) * a0))) +
(
(
x2 ^ (4:ℕ) * x1 * y1 * b0 +
x2 ^ (3:ℕ) * y2 * x1 * y1 * a0) +
(
x2 ^ (3:ℕ) * y2 * y1 ^ (2:ℕ) * b0 +
(
x1 * y1 ^ (4:ℕ) * a0 +
y1 ^ (5:ℕ) * b0))))))))

end powerlib.GFM.FullModel.IdealLevel.Internal
