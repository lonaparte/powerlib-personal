import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10CoefficientQ7

/-! # The last boundary-layer determinant of the ideal design: the identity `Δ₁₀ = k_i q · delta10R`

Part `Identity` of the proof split of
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
* `quinticBilharz10_eq` — identity `Criteria.quinticBilharz10 … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`; the model
  boundary is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10`.
-/

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel

@[tmio M, powerlib_domain] theorem quinticBilharz10_eq (kp ki ρ r w c P q : ℝ) :
    Criteria.quinticBilharz10 (FastLevel.coeffs kp ki ρ r w c P 0 q 0 0 0 4)
      (FastLevel.coeffs kp ki ρ r w c P 0 q 0 0 0 3)
      (FastLevel.coeffs kp ki ρ r w c P 0 q 0 0 0 2)
      (FastLevel.coeffs kp ki ρ r w c P 0 q 0 0 0 1)
      (FastLevel.coeffs kp ki ρ r w c P 0 q 0 0 0 0) =
      ki * q * delta10R kp ki ρ r w c P q := by
  simp only [Criteria.quinticBilharz10, FastLevel.coeffs, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, zero_add]
  rw [Internal.quintic10_H]
  have hx0 : ki * r * q = q * (ki * r) := by ring
  have hy0 : ki * w * q = q * (ki * w) := by ring
  have hx1 : kp * r * q + ki * r * P + ki * q = ki * r * P + q * (kp * r + ki) := by ring
  have hy1 : kp * w * q + ki * w * P = ki * w * P + q * (kp * w) := by ring
  have hx2 : kp * r * P - ρ * w ^ (2:ℕ) + kp * q + ki * r + ki * P + ρ * c =
      (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c) + q * kp := by ring
  rw [hx0, hy0, hx1, hy1, hx2, Internal.quintic10H_qPolynomial,
    Internal.quintic10Q1_physical, Internal.quintic10Q2_physical,
    Internal.quintic10Q3_physical, Internal.quintic10Q4_physical,
    Internal.quintic10Q5_physical, Internal.quintic10Q6_physical,
    Internal.quintic10Q7_physical, Internal.delta10R_qPolynomial]
  ring

end powerlib.GFM.FullModel.IdealLevel
