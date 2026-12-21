import theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial

/-! # The VSM with a power filter on a dynamic line: models at the operating point

Part `Model` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`. Sections: models at
the operating point; the quintic at the operating point.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `toLossy` — The lossy three-state parameters of the quasi-static reduction.
* `reducedField_eq_lossy` — **Quasi-static reduction**: the slow rows on the quasi-steady set are
  the lossy three-state field `GFM.VSMLPFLossy ⟨M, D, ω_c, P_ref, c₀, A, α⟩`.
* `Model.jac` — The Jacobian at the operating point `(δ*, 0, P_ref, i_s(δ*))`.
* `Model.reducedJac` — The reduced three-state Jacobian: the lossless `GFM.VSMLPF` Jacobian of the
  reading of the lossy model at `δ* − α`.
* `Model.trace_jac` — **Sum rule**: `tr J = tr J_reduced + tr J_line`.
* `Model.det_jac` — **Product rule**: `det J = det J_reduced · det J_line` (`L ≠ 0`, `|Z|² > 0`).
* `coeff4` … `coeff0` (5 definitions; e.g. `coeff4`: Monic coefficient of `s⁴`:
  `a₄ = 2σ + D/M + ω_c`.)
* `det_characteristicMatrix_quintic` — The monic characteristic polynomial of the Jacobian at any
  state, expanded: `s⁵ + a₄ s⁴ + a₃ s³ + a₂(Q_e) s² + a₁(Q_e) s + a₀(Q_e)`.
* `Model.Q` — Reactive power `Q = Q(δ*)` at the operating point.
* `Model.K` — Synchronizing coefficient `K = P'(δ*) = A cos(δ* − α)` at the operating point.
* `Model.fderiv_point` — `fderiv ℝ m.g.field m.point = Matrix.toEuclideanCLM (n`
* `Model.det_characteristicMatrix` — The monic characteristic polynomial at the operating point.
* `Model.coeff0_eq` — At the operating point the constant coefficient is `ω_c ρ K/M`
  (`VSM.Model.coeff0_eq` of the four-state model with the same data).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSMLPF

variable (g : VSMLPF)

@[tmio M, powerlib_domain] private theorem trace_jacobian (δ id iq : ℝ) :
    (g.jacobian δ id iq).trace = -(g.D / g.M + g.ωc) - 2 * g.σ := by
  simp [jacobian, Matrix.trace, Fin.sum_univ_five, Network.σ]; ring

@[tmio M, powerlib_domain] private theorem det_jacobian (δ id iq : ℝ) :
    (g.jacobian δ id iq).det =
      -((g.ωc * g.E ^ 2 * g.X / (g.L ^ 2 * g.M)) - g.ωc * g.reactive δ id iq / g.M * g.ρ) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_apply]
  simp [jacobian, Fin.succAbove, Fin.lt_def, Network.ρ, Network.σ]
  linear_combination (-(g.ωc * g.E ^ 2 * g.X / (g.L ^ 2 * g.M))) * Real.sin_sq_add_cos_sq δ

/-! ## Models at the operating point -/

/-- The lossy three-state parameters of the quasi-static reduction. -/
def toLossy : powerlib.GFM.VSMLPFLossy := ⟨g.M, g.D, g.ωc, g.Pref, g.c0, g.A, g.α⟩

/-- **Quasi-static reduction**: the slow rows on the quasi-steady set are the lossy three-state
field `GFM.VSMLPFLossy ⟨M, D, ω_c, P_ref, c₀, A, α⟩`. -/
@[tmio M, powerlib_domain] theorem reducedField_eq_lossy (hZ : 0 < g.absSq) :
    g.reducedField = g.toLossy.field := by
  funext y
  ext i
  fin_cases i
  · simp [reducedField, qss, powerlib.GFM.VSMLPFLossy.field, toLossy]
  · simp [reducedField, qss, powerlib.GFM.VSMLPFLossy.field, toLossy]
  · have hP := g.qssPower_eq_polar hZ (y 0)
    show g.ωc * (g.power (y 0) (g.is (y 0)).re (g.is (y 0)).im - y 2) =
      g.ωc * (g.c0 + g.A * Real.sin (y 0 - g.α) - y 2)
    rw [← hP]; rfl

/-- The Jacobian at the operating point `(δ*, 0, P_ref, i_s(δ*))`. -/
def Model.jac (m : Model) : Matrix (Fin 5) (Fin 5) ℝ :=
  m.g.jacobian m.δ (m.g.is m.δ).re (m.g.is m.δ).im

/-- The reduced three-state Jacobian: the lossless `GFM.VSMLPF` Jacobian of the reading of the
lossy model at `δ* − α`. -/
def Model.reducedJac (m : Model) : Matrix (Fin 3) (Fin 3) ℝ :=
  m.g.toLossy.toVSMLPF.jacobian (m.δ - m.g.α)

/-- **Sum rule**: `tr J = tr J_reduced + tr J_line`. -/
@[tmio M, powerlib_domain] theorem Model.trace_jac (m : Model) :
    m.jac.trace = m.reducedJac.trace + m.g.lineJacobian.trace := by
  rw [Model.jac, trace_jacobian, Model.reducedJac, powerlib.GFM.VSMLPF.trace_jacobian,
    Network.trace_lineJacobian]
  simp [toLossy, powerlib.GFM.VSMLPFLossy.toVSMLPF]; ring

/-- **Product rule**: `det J = det J_reduced · det J_line` (`L ≠ 0`, `|Z|² > 0`). -/
@[tmio M, powerlib_domain] theorem Model.det_jac (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) :
    m.jac.det = m.reducedJac.det * m.g.lineJacobian.det := by
  have h1 := m.g.syncCoeff_add_qssReactive hZ m.δ
  have h2 := m.g.κ_mul_ρ hL hZ.ne'
  rw [Model.jac, det_jacobian, Model.reducedJac, powerlib.GFM.VSMLPF.det_jacobian,
    Network.det_lineJacobian]
  simp only [toLossy, powerlib.GFM.VSMLPFLossy.toVSMLPF]
  have hK : m.g.A * Real.cos (m.δ - m.g.α) = m.g.κ - m.g.qssReactive m.δ := by
    rw [← h1, Network.syncCoeff]; ring
  change _ = -(m.g.ωc * (m.g.A * Real.cos (m.δ - m.g.α))) / m.g.M * m.g.ρ
  rw [hK, show m.g.reactive m.δ (m.g.is m.δ).re (m.g.is m.δ).im = m.g.qssReactive m.δ from rfl]
  have e : m.g.ωc * m.g.E ^ 2 * m.g.X / (m.g.L ^ 2 * m.g.M) = m.g.ωc * (m.g.κ * m.g.ρ) / m.g.M :=
    by rw [h2]; ring
  rw [e]; ring

/-! ## The quintic at the operating point -/

/-- Monic coefficient of `s⁴`: `a₄ = 2σ + D/M + ω_c`. -/
def coeff4 : ℝ := 2 * g.σ + (g.D / g.M + g.ωc)

/-- Monic coefficient of `s³`: `a₃ = ρ + 2σ (D/M + ω_c) + D ω_c/M`. -/
def coeff3 : ℝ := g.ρ + 2 * g.σ * (g.D / g.M + g.ωc) + g.D * g.ωc / g.M

/-- Monic coefficient of `s²` at reactive power `Q`: `a₂ = (D/M + ω_c) ρ + 2σ D ω_c/M − ω_c Q/M`.
-/
def coeff2 (Q : ℝ) : ℝ :=
  (g.D / g.M + g.ωc) * g.ρ + 2 * g.σ * (g.D * g.ωc / g.M) - g.ωc * Q / g.M

/-- Monic coefficient of `s` at reactive power `Q`: `a₁ = ω_c (Dρ − 2σQ)/M`, `ω_c` times that of
the four-state model (`VSM.coeff1`). -/
def coeff1 (Q : ℝ) : ℝ := g.ωc * g.toVSM.coeff1 Q

/-- Monic constant coefficient at reactive power `Q`: `a₀ = ω_c (E² X/L² − Qρ)/M`, `ω_c` times that
of the four-state model (`VSM.coeff0`). -/
def coeff0 (Q : ℝ) : ℝ := g.ωc * g.toVSM.coeff0 Q

/-- The monic characteristic polynomial of the Jacobian at any state, expanded:
`s⁵ + a₄ s⁴ + a₃ s³ + a₂(Q_e) s² + a₁(Q_e) s + a₀(Q_e)`. -/
@[tmio M, powerlib_domain] theorem det_characteristicMatrix_quintic (δ id iq : ℝ) (s : ℂ) :
    (Linear.characteristicMatrix (g.jacobian δ id iq) s).det =
      s ^ 5 + (g.coeff4 : ℂ) * s ^ 4 + (g.coeff3 : ℂ) * s ^ 3 +
        (g.coeff2 (g.reactive δ id iq) : ℂ) * s ^ 2 + (g.coeff1 (g.reactive δ id iq) : ℂ) * s +
          (g.coeff0 (g.reactive δ id iq) : ℂ) := by
  rw [det_characteristicMatrix]
  simp only [coeff4, coeff3, coeff2, coeff1, coeff0, VSM.coeff1, VSM.coeff0]
  push_cast
  ring

/-- Reactive power `Q = Q(δ*)` at the operating point. -/
def Model.Q (m : Model) : ℝ := m.g.qssReactive m.δ

/-- Synchronizing coefficient `K = P'(δ*) = A cos(δ* − α)` at the operating point. -/
def Model.K (m : Model) : ℝ := m.g.syncCoeff m.δ

@[tmio M, powerlib_domain] theorem Model.fderiv_point (m : Model) :
    fderiv ℝ m.g.field m.point = Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) m.jac := by
  rw [m.g.fderiv_field]
  simp [Model.point, qss, Model.jac]

/-- The monic characteristic polynomial at the operating point. -/
@[tmio M, powerlib_domain] theorem Model.det_characteristicMatrix (m : Model) (s : ℂ) :
    (Linear.characteristicMatrix m.jac s).det =
      s ^ 5 + (m.g.coeff4 : ℂ) * s ^ 4 + (m.g.coeff3 : ℂ) * s ^ 3 + (m.g.coeff2 m.Q : ℂ) * s ^ 2 +
        (m.g.coeff1 m.Q : ℂ) * s + (m.g.coeff0 m.Q : ℂ) :=
  m.g.det_characteristicMatrix_quintic _ _ _ s

/-- At the operating point the constant coefficient is `ω_c ρ K/M`
(`VSM.Model.coeff0_eq` of the four-state model with the same data). -/
@[tmio M, powerlib_domain] theorem Model.coeff0_eq (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) : m.g.coeff0 m.Q = m.g.ωc * (m.g.ρ * m.K / m.g.M) := by
  have h := VSM.Model.coeff0_eq ⟨m.g.toVSM, m.δ⟩ hL hZ
  rw [coeff0]
  exact congrArg (m.g.ωc * ·) h

end VSMLPF

end powerlib.GFM.Line
