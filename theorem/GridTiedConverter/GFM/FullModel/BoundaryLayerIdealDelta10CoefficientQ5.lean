import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10CoefficientQ4
import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ5

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio M, powerlib_domain] theorem quintic10Q5_physical (kp ki ρ r w c P : ℝ) :
    quintic10Q5 (kp + ρ + r) (2 * w) (kp * r + kp * P + ρ * r - w ^ (2:ℕ) + ki + c) (kp * w + 2 * ρ * w + r * w) (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c) (kp) (kp * w * P + ρ * r * w + ki * w) (ki * r * P) (kp * r + ki) (ki * w * P) (kp * w) (ki * r) (ki * w) = ki * delta10Q4 kp ki ρ r w c P := by
  simp only [quintic10Q5, delta10Q4, delta10R3Q4, delta10R5Q4, delta10R7Q4]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
