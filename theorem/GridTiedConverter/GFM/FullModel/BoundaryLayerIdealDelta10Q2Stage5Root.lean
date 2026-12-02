import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Q2Stage5Merge

noncomputable section
namespace powerlib.GFM.FullModel.IdealLevel.Internal

def quintic10Q2Stage5Root (kp ki ρ r w c P : ℝ) : ℝ :=
  (
(
(
quintic10Q2Stage5RootR0 (kp) (ki) (ρ) (r) (w) (c) (P) +
r * quintic10Q2Stage5RootR1 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (2:ℕ) * quintic10Q2Stage5RootR2 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (3:ℕ) * quintic10Q2Stage5RootR3 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (4:ℕ) * quintic10Q2Stage5RootR4 (kp) (ki) (ρ) (r) (w) (c) (P)))) +
(
(
r ^ (5:ℕ) * quintic10Q2Stage5RootR5 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (6:ℕ) * quintic10Q2Stage5RootR6 (kp) (ki) (ρ) (r) (w) (c) (P)) +
(
r ^ (7:ℕ) * quintic10Q2Stage5RootR7 (kp) (ki) (ρ) (r) (w) (c) (P) +
(
r ^ (8:ℕ) * quintic10Q2Stage5RootR8 (kp) (ki) (ρ) (r) (w) (c) (P) +
r ^ (9:ℕ) * quintic10Q2Stage5RootR9 (kp) (ki) (ρ) (r) (w) (c) (P)))))

@[tmio T, powerlib_foundation] theorem quintic10Q2_stage5_normalized (kp ki ρ r w c P : ℝ) :
    quintic10Q2Stage5 kp ki ρ r w c P = quintic10Q2Stage5Root kp ki ρ r w c P := by
  simp only [quintic10Q2Stage5, quintic10Q2Stage5C0, quintic10Q2Stage5C1,
    quintic10Q2Stage5C2, quintic10Q2Stage5C3, quintic10Q2Stage5Root]
  have h0 := quintic10Q2Stage5RootR0_eq kp ki ρ r w c P
  have h1 := quintic10Q2Stage5RootR1_eq kp ki ρ r w c P
  have h2 := quintic10Q2Stage5RootR2_eq kp ki ρ r w c P
  have h3 := quintic10Q2Stage5RootR3_eq kp ki ρ r w c P
  have h4 := quintic10Q2Stage5RootR4_eq kp ki ρ r w c P
  have h5 := quintic10Q2Stage5RootR5_eq kp ki ρ r w c P
  have h6 := quintic10Q2Stage5RootR6_eq kp ki ρ r w c P
  have h7 := quintic10Q2Stage5RootR7_eq kp ki ρ r w c P
  have h8 := quintic10Q2Stage5RootR8_eq kp ki ρ r w c P
  have h9 := quintic10Q2Stage5RootR9_eq kp ki ρ r w c P
  linear_combination h0 + r * h1 + r ^ (2:ℕ) * h2 + r ^ (3:ℕ) * h3 + r ^ (4:ℕ) * h4 + r ^ (5:ℕ) * h5 + r ^ (6:ℕ) * h6 + r ^ (7:ℕ) * h7 + r ^ (8:ℕ) * h8 + r ^ (9:ℕ) * h9

end powerlib.GFM.FullModel.IdealLevel.Internal
