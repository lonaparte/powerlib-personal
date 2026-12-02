import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q3Target
import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10CoefficientQ2

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio M, powerlib_domain] theorem quintic10Q3_physical (kp ki ρ r w c P : ℝ) :
    quintic10Q3 (kp + ρ + r) (2 * w) (kp * r + kp * P + ρ * r - w ^ (2:ℕ) + ki + c) (kp * w + 2 * ρ * w + r * w) (kp * r * P - ρ * w ^ (2:ℕ) + ki * r + ki * P + ρ * c) (kp) (kp * w * P + ρ * r * w + ki * w) (ki * r * P) (kp * r + ki) (ki * w * P) (kp * w) (ki * r) (ki * w) = ki * delta10Q2 kp ki ρ r w c P := by
  rw [quintic10Q3_stage0, quintic10Q3_stage1, quintic10Q3_stage2,
    quintic10Q3_stage3, quintic10Q3_stage4, quintic10Q3_stage5_root,
    quintic10Q3_stage5_target]

end powerlib.GFM.FullModel.IdealLevel.Internal
