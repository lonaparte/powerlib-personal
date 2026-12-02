import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q2Stage5Root

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio M, powerlib_domain] theorem quintic10Q2_stage5_root_target (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage5Root kp ki ρ r w c P = ki * delta10Q1 kp ki ρ r w c P := by
  simp only [quintic10Q2Stage5Root, quintic10Q2Stage5RootR0, quintic10Q2Stage5RootR1,
    quintic10Q2Stage5RootR2, quintic10Q2Stage5RootR3, quintic10Q2Stage5RootR4,
    quintic10Q2Stage5RootR5, quintic10Q2Stage5RootR6, quintic10Q2Stage5RootR7,
    quintic10Q2Stage5RootR8, quintic10Q2Stage5RootR9, delta10Q1, delta10R0Q1,
    delta10R1Q1, delta10R2Q1,
    delta10R4Q1, delta10R5Q1, delta10R6Q1, delta10R7Q1]
  poly_rfl

@[tmio M, powerlib_domain] theorem quintic10Q2_stage5_target (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage5 kp ki ρ r w c P = ki * delta10Q1 kp ki ρ r w c P := by
  rw [quintic10Q2_stage5_normalized, quintic10Q2_stage5_root_target]

end powerlib.GFM.FullModel.IdealLevel.Internal
