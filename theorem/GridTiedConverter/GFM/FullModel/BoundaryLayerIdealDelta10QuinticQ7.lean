import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ6

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q7 (x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 : ℝ) : ℝ :=
  (
-(a2 ^ (5:ℕ) * b0 ^ (2:ℕ)) +
(
a2 ^ (4:ℕ) * a1 ^ (2:ℕ) * a0 +
a2 ^ (4:ℕ) * a1 * b1 * b0))

end powerlib.GFM.FullModel.IdealLevel.Internal
