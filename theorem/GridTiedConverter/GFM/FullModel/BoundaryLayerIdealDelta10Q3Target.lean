import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q3Stage5Root

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio T, powerlib_foundation] theorem quintic10Q3_stage5_target (kp ki ρ r w c P : ℝ) :
    quintic10Q3Stage5Root (kp) (ki) (ρ) (r) (w) (c) (P) = ki * delta10Q2 kp ki ρ r w c P := by
  simp only [quintic10Q3Stage5Root, quintic10Q3Stage5RootR0, quintic10Q3Stage5RootR1, quintic10Q3Stage5RootR2, quintic10Q3Stage5RootR3, quintic10Q3Stage5RootR4, quintic10Q3Stage5RootR5, quintic10Q3Stage5RootR6, quintic10Q3Stage5RootR7, quintic10Q3Stage5RootR8, quintic10Q3Stage5RootR9, delta10Q2, delta10R0Q2, delta10R1Q2, delta10R2Q2, delta10R3Q2, delta10R4Q2, delta10R5Q2, delta10R6Q2, delta10R7Q2]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
