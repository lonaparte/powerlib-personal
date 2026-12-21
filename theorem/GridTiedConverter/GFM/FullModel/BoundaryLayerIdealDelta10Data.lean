import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Data7

/-! # The last boundary-layer determinant of the ideal design, part `Data`

Part `Data` of the proof split of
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
* `delta10R` — definition
* `delta10Q0` — definition
* `delta10Q1` — definition
* `delta10Q2` — definition
* `delta10Q3` — definition
* `delta10Q4` — definition
* `delta10Q5` — definition
* `delta10Q6` — definition
* `delta10R_qPolynomial` — identity `delta10R … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel

def delta10R (kp ki ρ r w c P q : ℝ) : ℝ :=
  delta10R_0 kp ki ρ r w c P q +
    delta10R_1 kp ki ρ r w c P q +
    delta10R_2 kp ki ρ r w c P q +
    delta10R_3 kp ki ρ r w c P q +
    delta10R_4 kp ki ρ r w c P q +
    delta10R_5 kp ki ρ r w c P q +
    delta10R_6 kp ki ρ r w c P q +
    delta10R_7 kp ki ρ r w c P q

namespace Internal

def delta10Q0 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
delta10R0Q0 kp ki ρ r w c P +
(
delta10R1Q0 kp ki ρ r w c P +
delta10R2Q0 kp ki ρ r w c P)) +
(
delta10R3Q0 kp ki ρ r w c P +
(
delta10R4Q0 kp ki ρ r w c P +
delta10R5Q0 kp ki ρ r w c P)))

def delta10Q1 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
delta10R0Q1 kp ki ρ r w c P +
(
delta10R1Q1 kp ki ρ r w c P +
delta10R2Q1 kp ki ρ r w c P)) +
(
(
delta10R4Q1 kp ki ρ r w c P +
delta10R5Q1 kp ki ρ r w c P) +
(
delta10R6Q1 kp ki ρ r w c P +
delta10R7Q1 kp ki ρ r w c P)))

def delta10Q2 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
(
delta10R0Q2 kp ki ρ r w c P +
delta10R1Q2 kp ki ρ r w c P) +
(
delta10R2Q2 kp ki ρ r w c P +
delta10R3Q2 kp ki ρ r w c P)) +
(
(
delta10R4Q2 kp ki ρ r w c P +
delta10R5Q2 kp ki ρ r w c P) +
(
delta10R6Q2 kp ki ρ r w c P +
delta10R7Q2 kp ki ρ r w c P)))

def delta10Q3 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
delta10R1Q3 kp ki ρ r w c P +
delta10R3Q3 kp ki ρ r w c P) +
(
delta10R5Q3 kp ki ρ r w c P +
(
delta10R6Q3 kp ki ρ r w c P +
delta10R7Q3 kp ki ρ r w c P)))

def delta10Q4 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
delta10R3Q4 kp ki ρ r w c P +
(
delta10R5Q4 kp ki ρ r w c P +
delta10R7Q4 kp ki ρ r w c P))

def delta10Q5 (kp ki ρ r w c P : ℝ) : ℝ :=
  (
delta10R5Q5 kp ki ρ r w c P +
delta10R7Q5 kp ki ρ r w c P)

def delta10Q6 (kp ki ρ r w c P : ℝ) : ℝ :=
  delta10R7Q6 kp ki ρ r w c P

@[tmio T, powerlib_foundation] theorem delta10R_qPolynomial (kp ki ρ r w c P q : ℝ) :
    delta10R kp ki ρ r w c P q = (
(
Internal.delta10Q0 kp ki ρ r w c P +
(
q * Internal.delta10Q1 kp ki ρ r w c P +
q ^ (2:ℕ) * Internal.delta10Q2 kp ki ρ r w c P)) +
(
(
q ^ (3:ℕ) * Internal.delta10Q3 kp ki ρ r w c P +
q ^ (4:ℕ) * Internal.delta10Q4 kp ki ρ r w c P) +
(
q ^ (5:ℕ) * Internal.delta10Q5 kp ki ρ r w c P +
q ^ (6:ℕ) * Internal.delta10Q6 kp ki ρ r w c P))) := by
  simp only [delta10R, delta10R_0, delta10R_1, delta10R_2, delta10R_3, delta10R_4,
    delta10R_5, delta10R_6, delta10R_7, delta10Q0, delta10Q1, delta10Q2, delta10Q3,
    delta10Q4, delta10Q5, delta10Q6]
  ring

end Internal

end powerlib.GFM.FullModel.IdealLevel
