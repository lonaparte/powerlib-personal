import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q4Stage5

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio T, powerlib_foundation] theorem quintic10Q4_stage5_target (kp ki ρ r w c P : ℝ) :
    quintic10Q4Stage5 (kp) (ki) (ρ) (r) (w) (c) (P) = ki * delta10Q3 kp ki ρ r w c P := by
  simp only [quintic10Q4Stage5, delta10Q3, delta10R1Q3, delta10R3Q3, delta10R5Q3,
    delta10R6Q3, delta10R7Q3]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
