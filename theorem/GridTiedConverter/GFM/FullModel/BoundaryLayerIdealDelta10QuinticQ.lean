import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10QuinticQ7

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

@[tmio T, powerlib_foundation] theorem quintic10H_qPolynomial (x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 q : ℝ) :
    quintic10H x4 y4 x3 y3 (x2 + q * a2) y2 (x1 + q * a1) (y1 + q * b1)
      (q * a0) (q * b0) = (
(
q * quintic10Q1 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
(
q ^ (2:ℕ) * quintic10Q2 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
q ^ (3:ℕ) * quintic10Q3 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0)) +
(
(
q ^ (4:ℕ) * quintic10Q4 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
q ^ (5:ℕ) * quintic10Q5 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0) +
(
q ^ (6:ℕ) * quintic10Q6 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0 +
q ^ (7:ℕ) * quintic10Q7 x4 y4 x3 y3 x2 a2 y2 x1 a1 y1 b1 a0 b0))) := by
  simp only [quintic10H, quintic10Q1, quintic10Q2, quintic10Q3, quintic10Q4, quintic10Q5,
    quintic10Q6, quintic10Q7]
  poly_rfl

end powerlib.GFM.FullModel.IdealLevel.Internal
