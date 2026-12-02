import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio M, powerlib_domain] theorem quintic10Q1_physical (kp ki ρ r w c P : ℝ) :
    quintic10Q1 (kp + ρ + r) (2 * w) (kp * r + kp * P + ρ * r - w ^ (2:ℕ) + ki + c) (kp * w + 2 * ρ * w + r * w) (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c) (kp) (kp * w * P + ρ * r * w + ki * w) (ki * r * P) (kp * r + ki) (ki * w * P) (kp * w) (ki * r) (ki * w) = ki * delta10Q0 kp ki ρ r w c P := by
  simp only [quintic10Q1, delta10Q0, delta10R0Q0, delta10R1Q0, delta10R2Q0, delta10R3Q0, delta10R4Q0, delta10R5Q0]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
