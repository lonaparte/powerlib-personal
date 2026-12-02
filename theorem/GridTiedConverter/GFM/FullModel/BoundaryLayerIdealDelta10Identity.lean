import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10CoefficientQ7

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
