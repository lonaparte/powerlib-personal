import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q3Stage4B

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q3Stage4 (x2 kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
quintic10Q3Stage4C0 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) +
quintic10Q3Stage4C1 (x2) (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
quintic10Q3Stage4C2 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) +
(
quintic10Q3Stage4C3 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) +
quintic10Q3Stage4C4 (x2) (kp) (ki) (ρ) (r) (w) (c) (P))))

@[tmio T, powerlib_foundation] theorem quintic10Q3_stage4 (x2 kp ki ρ r w c P : ℝ) :
    quintic10Q3Stage3 (kp * r + kp * P + ρ * r - w ^ (2:ℕ) + ki + c)
      (x2) (kp) (ki) (ρ) (r) (w) (c) (P) = quintic10Q3Stage4 (x2) (kp) (ki) (ρ) (r) (w) (c) (P) := by
  simp only [quintic10Q3Stage3, quintic10Q3Stage4]
  rw [quintic10Q3_stage4_chunk0, quintic10Q3_stage4_chunk1, quintic10Q3_stage4_chunk2, quintic10Q3_stage4_chunk3, quintic10Q3_stage4_chunk4]

end powerlib.GFM.FullModel.IdealLevel.Internal
