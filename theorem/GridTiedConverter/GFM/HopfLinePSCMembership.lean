import theorem.GridTiedConverter.GFM.HopfLinePSCFold

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
open Internal


/-! ## The degenerate set of the fold and Hopf laws -/

/-- The degenerate balanced points of power synchronization on the line still undecided: the
fold points `K = 0` (`a₀ = 0`, a zero eigenvalue) with `a₁ ≥ 0` and a pair of imaginary
eigenvalues or a triple zero (`a₂ = 0`, i.e. `K_p Q = 2σ`: zero–Hopf), and the Bautin-type points
of the Hopf boundary (`a₂ a₁ = a₀`, `a₁, a₀ > 0`, `𝔅_P = 0`). The other fold points, the
Bogdanov–Takens gain `K_p D_line = 1` included, are decided
(`Line.PSC.mem_den_unstable_of_fold_of_coeff2_ne`); off this set the membership is complete
(`theorem/GridTiedConverter/GFM/LinePSCMembership.lean`). -/
def Model.Degenerate (m : Model) : Prop :=
  Meets m .balanced ∧ ((m.K = 0 ∧ 0 ≤ m.g.coeff1 m.Q ∧ m.g.coeff2 m.Q = 0) ∨
    (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
      0 < m.g.coeff0 m.Q ∧ bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift = 0))

end PSC
end powerlib.GFM.Line
