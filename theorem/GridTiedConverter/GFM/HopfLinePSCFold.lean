import theorem.GridTiedConverter.GFM.HopfLinePSCUnitLine

/-! # Hopf and fold points of power synchronization on a dynamic line: the fold: a saddle-node point

Part `Fold` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`. Sections: the fold: a
saddle-node point.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `Model.foldQ` — The tangent `(1, i_s'(δ*))` of the quasi-steady set at the operating point,
  `i_s'(δ) = j E e^{jδ}/(R + jX)`: the right null vector at a fold.
* `Model.foldP` — The left null vector at a fold, normalised against `Line.PSC.Model.foldQ` by
  `1 − K_p D_line` (`D_line = 2E²RXL/|Z|⁴`, `Line.Network.Dline`):
  `p = (1, K_p E L (X sin δ* − R cos δ*)/|Z|², −K_p E L (X cos δ* + R sin δ*)/|Z|²)` divided by
  `1 − K_p D_line`.
* `Model.foldPu` — The left null vector at a fold before normalisation:
  `p_u = (1, K_p E L (X sin δ* − R cos δ*)/|Z|², −K_p E L (X cos δ* + R sin δ*)/|Z|²)`;
  `Line.PSC.Model.foldP = p_u/(1 − K_p D_line)`.
* `Model.coeff_fold` — **The reactive power and the coefficient `a₁` at a fold**: for `L ≠ 0`,
  `|Z|² > 0` and `K = 0`, `Q = E² X/|Z|²` (`Line.Network.κ`) and `a₁ = ρ (1 − K_p D_line)`
  (`ρ = σ² + ω₀²`).
* `Model.jac_mulVec_foldQ` — **The tangent is a right null vector at a fold**: for `L ≠ 0`,
  `|Z|² > 0` and `K = 0`, `J q = 0` for `q = Line.PSC.Model.foldQ` (at every angle).
* `Model.vecMul_foldPu_jac` — **The unnormalised left null vector at a fold**: for `L ≠ 0`,
  `|Z|² > 0` and `K = 0`, `p_uᵀ J = 0` for `p_u = Line.PSC.Model.foldPu` (at every angle).
* `Model.isNullPair_fold` — **The null pair of a fold**: at a physical model with `K = 0` and
  `K_p D_line ≠ 1`, the tangent `q = (1, i_s'(δ*))` (`Line.PSC.Model.foldQ`) and
  `p = Line.PSC.Model.foldP` are a normalised null pair of the Jacobian at the operating point
  (`J q = 0`, `pᵀ J = 0`, `⟨p, q⟩ = 1`).
* `Model.inner_foldPu_bilin` — **The quadratic form of the fold**: for `L ≠ 0` and `|Z|² > 0`,
  `⟨p_u, B(q, q)⟩ = K_p (P(δ*) − c₀)` for the tangent `q = Line.PSC.Model.foldQ` and
  `p_u = Line.PSC.Model.foldPu`, `c₀ = E² R/|Z|²` (at every angle).
* `Model.foldCoeff_fold` — **The fold coefficient**: for `L ≠ 0`, `|Z|² > 0` and `K_p D_line ≠ 1`,
  Kuznetsov's quadratic coefficient `a = ½ ⟨p, B(q, q)⟩` of the tangent `q = Line.PSC.Model.foldQ`
  and `p = Line.PSC.Model.foldP` is `a = K_p (P(δ*) − c₀)/(2 (1 − K_p D_line))`, `c₀ = E² R/|Z|²`
  (at every angle; at a fold `K = 0` it is the coefficient of the saddle-node).
* `Model.charpoly_fold` — **The characteristic polynomial at a fold**: for `L ≠ 0`, `|Z|² > 0` and
  `K = 0` (`a₀ = 0`), `det(sI − J) = s (s² + a₂ s + a₁)`.
* `Model.foldCoeff_fold_ne_zero` — **The fold coefficient vanishes nowhere on the fold** off the
  Bogdanov–Takens gain: at a physical model with `K = 0` and `K_p D_line ≠ 1`,
  `a = K_p (P(δ*) − c₀)/(2 (1 − K_p D_line)) ≠ 0` (`P(δ*) − c₀ = ± A`, `A = E V/|Z|`).
* `fold_ρ_pos` — `0 < m.g.ρ`
* `mem_den_unstable_of_fold` — **The fold is a saddle-node**
  (`Dynamics.CenterManifold.unstable_of_foldCoeff_ne_zero_of_charpoly`): a balanced physical model
  at a fold `K = 0` whose other two eigenvalues are stable (`a₁, a₂ > 0`) is unstable.
* `mem_den_unstable_of_fold_of_ne` — **The fold decided off its degenerate set**: a balanced
  physical model at a fold `K = 0` with `a₁ ≠ 0` (off the Bogdanov–Takens gain `K_p D_line = 1`) and
  `a₂ ≠ 0` (off the zero–Hopf points `K_p κ = 2σ`) is unstable: a strict Routh violation
  (`Line.PSC.mem_den_unstable`), or the saddle-node law (`Line.PSC.mem_den_unstable_of_fold`).
* `Model.btChain` — The second Jordan vector at the Bogdanov–Takens gain, `q₁ = (0, w)`,
  `w = −j L E e^{jδ*}/(R + jX)²`:
  `w = L E ((R² − X²) sin δ* − 2RX cos δ*, −((R² − X²) cos δ* + 2RX sin δ*))/|Z|⁴`.
* `Model.btLeft` — The left null vector at the Bogdanov–Takens gain, normalised against
  `Line.PSC.Model.btChain`: `p₁ = (ρ/a₂) p_u` (`p_u = Line.PSC.Model.foldPu`).
* `Model.jac_mulVec_btChain` — **The Jordan chain at the Bogdanov–Takens gain**: for `L ≠ 0`,
  `|Z|² > 0` and `K_p D_line = 1`, `J q₁ = q₀` for `q₁ = Line.PSC.Model.btChain`,
  `q₀ = Line.PSC.Model.foldQ` (at every angle; the first row is `K_p D_line = 1`).
* `Model.foldPu_dot_btChain_eq` — `⟨p_u, q₁⟩ = K_p E² L² X (3R² − X²)/|Z|⁶` at every angle.
* `Model.foldPu_dot_btChain` — **The normalisation at the Bogdanov–Takens point**: at a fold `K = 0`
  with `K_p D_line = 1` (`L ≠ 0`, `|Z|² > 0`), `ρ ⟨p_u, q₁⟩ = a₂ = (3R² − X²)/(2RL)`: the chain
  normalises exactly when the third eigenvalue `−a₂` is not zero.
* `Model.eq_smul_foldQ_of_mulVec_eq_zero` — **The kernel is one-dimensional**: for `L ≠ 0` and
  `|Z|² > 0` every null vector of the Jacobian is a multiple of the tangent `Line.PSC.Model.foldQ`
  (the line rows alone; at every angle).
* `Model.exists_isBTChain_of_bt` — **The Bogdanov–Takens chain**: at a physical fold `K = 0` with
  the gain `K_p D_line = 1` and `a₂ ≠ 0`, `q₀ = Line.PSC.Model.foldQ`, `q₁ = Line.PSC.Model.btChain`
  and `p₁ = Line.PSC.Model.btLeft` complete to a normalised chain (`IsBTChain.exists_of_left`).
* `Model.coeffA_bt` — **The Bogdanov–Takens coefficient `a`**: for `L ≠ 0` and `|Z|² > 0`,
  `a = ½ ⟨p₁, B(q₀, q₀)⟩ = K_p ρ (P(δ*) − c₀)/(2 a₂)` for `q₀ = Line.PSC.Model.foldQ`,
  `p₁ = Line.PSC.Model.btLeft`.
* `mem_den_unstable_of_bt` — **The Bogdanov–Takens point is unstable** (the cusp,
  `NormalForm.BogdanovTakens.IsBTChain.unstable_of_coeffA_ne_zero`): a balanced physical model at a
  fold `K = 0` with the gain `K_p D_line = 1` and `a₂ > 0` (`det(sI − J) = s² (s + a₂)`) is
  unstable.
* `mem_den_unstable_of_fold_of_coeff2_ne` — **The fold decided off the zero–Hopf points**: a
  balanced physical model at a fold `K = 0` with `a₂ ≠ 0` is unstable: off the Bogdanov–Takens gain
  (`a₁ ≠ 0`) `Line.PSC.mem_den_unstable_of_fold_of_ne`; at it (`a₁ = 0`, `K_p D_line = 1`) a strict
  Routh violation (`a₂ < 0`, `Line.PSC.mem_den_unstable`) or the cusp (`a₂ > 0`,
  `Line.PSC.mem_den_unstable_of_bt`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

/-! ## The fold: a saddle-node point -/

section Fold

open scoped RealInnerProductSpace
open powerlib.NormalForm.BogdanovTakens (IsNullPair foldCoeff isNullPair_toEuclideanCLM_iff
  IsBTChain coeffA)

/-- The tangent `(1, i_s'(δ*))` of the quasi-steady set at the operating point,
`i_s'(δ) = j E e^{jδ}/(R + jX)` (`Network.isRateD`, `Network.isRateQ`): the right null vector at
a fold. -/
def Model.foldQ (m : Model) : Fin 3 → ℝ := ![1, m.g.isRateD m.δ, m.g.isRateQ m.δ]

/-- The left null vector at a fold, normalised against `Line.PSC.Model.foldQ` by
`1 − K_p D_line` (`D_line = 2E²RXL/|Z|⁴`, `Line.Network.Dline`):
`p = (1, K_p E L (X sin δ* − R cos δ*)/|Z|², −K_p E L (X cos δ* + R sin δ*)/|Z|²)` divided by
`1 − K_p D_line`. -/
def Model.foldP (m : Model) : Fin 3 → ℝ :=
  (1 - m.g.Kp * m.g.Dline)⁻¹ • ![1,
    m.g.Kp * m.g.E * m.g.L * (m.g.X * Real.sin m.δ - m.g.R * Real.cos m.δ) / m.g.absSq,
    -(m.g.Kp * m.g.E * m.g.L * (m.g.X * Real.cos m.δ + m.g.R * Real.sin m.δ) / m.g.absSq)]

/-- The left null vector at a fold before normalisation:
`p_u = (1, K_p E L (X sin δ* − R cos δ*)/|Z|², −K_p E L (X cos δ* + R sin δ*)/|Z|²)`;
`Line.PSC.Model.foldP = p_u/(1 − K_p D_line)`. -/
def Model.foldPu (m : Model) : Fin 3 → ℝ :=
  ![1, m.g.Kp * m.g.E * m.g.L * (m.g.X * Real.sin m.δ - m.g.R * Real.cos m.δ) / m.g.absSq,
    -(m.g.Kp * m.g.E * m.g.L * (m.g.X * Real.cos m.δ + m.g.R * Real.sin m.δ) / m.g.absSq)]

@[tmio M, powerlib_domain] private theorem fold_fderiv (m : Model) :
    fderiv ℝ m.field 0 = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) m.jac := by
  rw [show m.field = fun z => m.g.field (z + m.point) from rfl, fderiv_comp_add_right,
    zero_add, m.fderiv_point]

@[tmio M, powerlib_domain] private theorem fold_Q {m : Model} (hZ : 0 < m.g.absSq)
    (hK : m.K = 0) : m.Q = m.g.E ^ 2 * m.g.X / m.g.absSq := by
  have h := m.g.syncCoeff_add_qssReactive hZ m.δ
  rw [show m.g.syncCoeff m.δ = m.K from rfl, hK, zero_add] at h
  rw [Model.Q, h, Network.κ]

/-- **The reactive power and the coefficient `a₁` at a fold**: for `L ≠ 0`, `|Z|² > 0` and
`K = 0`, `Q = E² X/|Z|²` (`Line.Network.κ`) and `a₁ = ρ (1 − K_p D_line)` (`ρ = σ² + ω₀²`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.coeff_fold (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hK : m.K = 0) :
    m.Q = m.g.κ ∧ m.g.coeff1 m.Q = m.g.ρ * (1 - m.g.Kp * m.g.Dline) := by
  have hQ := fold_Q hZ hK
  refine ⟨by rw [hQ, Network.κ], ?_⟩
  have hρ : m.g.ρ = m.g.absSq / m.g.L ^ 2 := by
    simp only [Network.ρ, Network.σ, Network.absSq]; field_simp
  have hZ' := hZ.ne'
  rw [coeff1, hQ, hρ, Network.Dline, Network.σ]
  field_simp

/-- **The tangent is a right null vector at a fold**: for `L ≠ 0`, `|Z|² > 0` and `K = 0`,
`J q = 0` for `q = Line.PSC.Model.foldQ` (at every angle). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.jac_mulVec_foldQ {m : Model} (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hK : m.K = 0) : m.jac *ᵥ m.foldQ = 0 := by
  have hZ' := hZ.ne'
  have hQ := fold_Q hZ hK
  have hX : m.g.X = m.g.ω0 * m.g.L := rfl
  have hcs := Real.cos_sq_add_sin_sq m.δ
  have hA : m.g.absSq = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 := by rw [Network.absSq, hX]
  rw [m.jac_eq hL]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Model.foldQ,
      Network.isRateD, Network.isRateQ, hQ, hX] <;>
    field_simp
  · linear_combination (-(m.g.Kp * m.g.E ^ 2 * m.g.ω0 * m.g.L)) * hcs
  · linear_combination (-(m.g.E * Real.sin m.δ)) * hA
  · linear_combination (m.g.E * Real.cos m.δ) * hA

/-- **The unnormalised left null vector at a fold**: for `L ≠ 0`, `|Z|² > 0` and `K = 0`,
`p_uᵀ J = 0` for `p_u = Line.PSC.Model.foldPu` (at every angle). Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem Model.vecMul_foldPu_jac {m : Model} (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hK : m.K = 0) : m.foldPu ᵥ* m.jac = 0 := by
  have hZ' := hZ.ne'
  have hQ := fold_Q hZ hK
  have hX : m.g.X = m.g.ω0 * m.g.L := rfl
  have hcs := Real.cos_sq_add_sin_sq m.δ
  have hA : m.g.absSq = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 := by rw [Network.absSq, hX]
  rw [m.jac_eq hL]
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Model.foldPu, hQ, hX] <;>
    field_simp
  · linear_combination (-(m.g.Kp * m.g.E ^ 2 * m.g.ω0 * m.g.L)) * hcs
  · linear_combination (-(m.g.Kp * m.g.E * Real.cos m.δ)) * hA
  · linear_combination (-(m.g.Kp * m.g.E * Real.sin m.δ)) * hA

/-- **The null pair of a fold**: at a physical model with `K = 0` and `K_p D_line ≠ 1`, the
tangent `q = (1, i_s'(δ*))` (`Line.PSC.Model.foldQ`) and `p = Line.PSC.Model.foldP` are a
normalised null pair of the Jacobian at the operating point (`J q = 0`, `pᵀ J = 0`,
`⟨p, q⟩ = 1`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.isNullPair_fold {m : Model} (hp : Meets m .physical)
    (hK : m.K = 0) (hD : m.g.Kp * m.g.Dline ≠ 1) :
    IsNullPair (fderiv ℝ m.field 0) (WithLp.toLp 2 m.foldQ) (WithLp.toLp 2 m.foldP) := by
  obtain ⟨hN, -⟩ := hp
  have hL := hN.L.ne'
  have hZ := hN.absSq_pos
  have hX : m.g.X = m.g.ω0 * m.g.L := rfl
  have hcs := Real.cos_sq_add_sin_sq m.δ
  have hDD : 1 - m.g.Kp * m.g.Dline ≠ 0 := sub_ne_zero.mpr (Ne.symm hD)
  have hA : m.g.absSq = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 := by rw [Network.absSq, hX]
  have hZ' := hZ.ne'
  rw [fold_fderiv, isNullPair_toEuclideanCLM_iff]
  refine ⟨m.jac_mulVec_foldQ hL hZ hK, ?_, ?_⟩
  · rw [show m.foldP = (1 - m.g.Kp * m.g.Dline)⁻¹ • m.foldPu from rfl, Matrix.smul_vecMul,
      m.vecMul_foldPu_jac hL hZ hK, smul_zero]
  · simp only [dotProduct, Fin.sum_univ_three, Model.foldP, Model.foldQ, Network.isRateD,
      Network.isRateQ, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hX]
    have hDl : m.g.Dline * m.g.absSq ^ 2 = 2 * m.g.E ^ 2 * m.g.R * (m.g.ω0 * m.g.L) * m.g.L := by
      rw [Network.Dline, hX]; field_simp
    field_simp
    linear_combination m.g.Kp * hDl -
      (2 * m.g.Kp * m.g.E ^ 2 * m.g.L ^ 2 * m.g.ω0 * m.g.R) * hcs

@[tmio M, powerlib_domain] private theorem fold_fderiv2 (m : Model) (u : State 3) (r : Fin 3) :
    (fderiv ℝ (fderiv ℝ m.field) 0 u u r : ℂ) = bilinC m.field 0 (toC u) (toC u) r := by
  rw [bilinC_toC, iteratedFDeriv_two_apply]
  simp

/-- **The quadratic form of the fold**: for `L ≠ 0` and `|Z|² > 0`,
`⟨p_u, B(q, q)⟩ = K_p (P(δ*) − c₀)` for the tangent `q = Line.PSC.Model.foldQ` and
`p_u = Line.PSC.Model.foldPu`, `c₀ = E² R/|Z|²` (at every angle). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.inner_foldPu_bilin (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) :
    ⟪WithLp.toLp 2 m.foldPu, fderiv ℝ (fderiv ℝ m.field) 0 (WithLp.toLp 2 m.foldQ)
      (WithLp.toLp 2 m.foldQ)⟫ = m.g.Kp * (m.g.qssPower m.δ - m.g.c0) := by
  have hZ' := hZ.ne'
  have hcs := Real.cos_sq_add_sin_sq m.δ
  have v0 := fold_fderiv2 m (WithLp.toLp 2 m.foldQ) 0
  have v1 := fold_fderiv2 m (WithLp.toLp 2 m.foldQ) 1
  have v2 := fold_fderiv2 m (WithLp.toLp 2 m.foldQ) 2
  rw [m.bilinC_field] at v0 v1 v2
  generalize fderiv ℝ (fderiv ℝ m.field) 0 (WithLp.toLp 2 m.foldQ) (WithLp.toLp 2 m.foldQ) = v
    at v0 v1 v2 ⊢
  simp only [toC, Model.foldQ, Network.isRateD, Network.isRateQ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at v0 v1 v2
  have e0 : v 0 = m.g.Kp * m.g.qssPower m.δ +
      m.g.Kp * m.g.E * Real.sin m.δ * (2 * (m.g.E * (m.g.X * Real.cos m.δ -
        m.g.R * Real.sin m.δ) / m.g.absSq)) -
      m.g.Kp * m.g.E * Real.cos m.δ * (2 * (m.g.E * (m.g.X * Real.sin m.δ +
        m.g.R * Real.cos m.δ) / m.g.absSq)) := by
    apply Complex.ofReal_injective; rw [v0]; push_cast; ring
  have e1 : v 1 = -(m.g.E / m.g.L * Real.cos m.δ) := by
    apply Complex.ofReal_injective; rw [v1]; push_cast; ring
  have e2 : v 2 = -(m.g.E / m.g.L * Real.sin m.δ) := by
    apply Complex.ofReal_injective; rw [v2]; push_cast; ring
  simp only [Model.foldPu, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, e0, e1, e2]
  rw [Network.c0]
  field_simp
  linear_combination (-(m.g.Kp * m.g.E ^ 2 * m.g.R)) * hcs

/-- **The fold coefficient**: for `L ≠ 0`, `|Z|² > 0` and `K_p D_line ≠ 1`, Kuznetsov's quadratic
coefficient `a = ½ ⟨p, B(q, q)⟩` of the tangent `q = Line.PSC.Model.foldQ` and
`p = Line.PSC.Model.foldP` is `a = K_p (P(δ*) − c₀)/(2 (1 − K_p D_line))`, `c₀ = E² R/|Z|²` (at
every angle; at a fold `K = 0` it is the coefficient of the saddle-node). Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem Model.foldCoeff_fold (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hD : m.g.Kp * m.g.Dline ≠ 1) :
    foldCoeff m.field 0 (WithLp.toLp 2 m.foldQ) (WithLp.toLp 2 m.foldP) =
      m.g.Kp * (m.g.qssPower m.δ - m.g.c0) / (2 * (1 - m.g.Kp * m.g.Dline)) := by
  have hDD : 1 - m.g.Kp * m.g.Dline ≠ 0 := sub_ne_zero.mpr (Ne.symm hD)
  rw [foldCoeff, show m.foldP = (1 - m.g.Kp * m.g.Dline)⁻¹ • m.foldPu from rfl,
    WithLp.toLp_smul, real_inner_smul_left, m.inner_foldPu_bilin hL hZ]
  field_simp

/-- **The characteristic polynomial at a fold**: for `L ≠ 0`, `|Z|² > 0` and `K = 0` (`a₀ = 0`),
`det(sI − J) = s (s² + a₂ s + a₁)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.charpoly_fold (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hK : m.K = 0) :
    (jacobianC m.field 0).charpoly =
      X * (X ^ 2 + C ((m.g.coeff2 m.Q : ℝ) : ℂ) * X + C ((m.g.coeff1 m.Q : ℝ) : ℂ)) := by
  have h0 : m.g.coeff0 m.Q = 0 := by rw [m.coeff0_eq hL hZ, hK]; simp
  refine Polynomial.funext fun s => ?_
  rw [m.jacobianC_field, ← Linear.det_characteristicMatrix_eq_eval, m.det_characteristicMatrix,
    h0]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
  push_cast
  ring

@[tmio M, powerlib_domain] private theorem fold_P_sub_c0_ne {m : Model} (hp : Meets m .physical)
    (hK : m.K = 0) : m.g.qssPower m.δ - m.g.c0 ≠ 0 := by
  have hZ := hp.1.absSq_pos
  have hA : m.g.A ≠ 0 :=
    div_ne_zero (mul_pos hp.1.E hp.1.V).ne' (Real.sqrt_pos.mpr hZ).ne'
  have hcos : Real.cos (m.δ - m.g.α) = 0 :=
    (mul_eq_zero.mp (show m.g.A * Real.cos (m.δ - m.g.α) = 0 from hK)).resolve_left hA
  have h : 0 < (m.g.qssPower m.δ - m.g.c0) ^ 2 := by
    rw [m.g.qssPower_eq_polar hZ, add_sub_cancel_left, mul_pow,
      show Real.sin (m.δ - m.g.α) ^ 2 = 1 by
        nlinarith [Real.sin_sq_add_cos_sq (m.δ - m.g.α)], mul_one]
    positivity
  intro h0
  rw [h0] at h
  simp at h

/-- **The fold coefficient vanishes nowhere on the fold** off the Bogdanov–Takens gain: at a
physical model with `K = 0` and `K_p D_line ≠ 1`,
`a = K_p (P(δ*) − c₀)/(2 (1 − K_p D_line)) ≠ 0` (`P(δ*) − c₀ = ± A`, `A = E V/|Z|`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.foldCoeff_fold_ne_zero {m : Model}
    (hp : Meets m .physical) (hK : m.K = 0) (hD : m.g.Kp * m.g.Dline ≠ 1) :
    foldCoeff m.field 0 (WithLp.toLp 2 m.foldQ) (WithLp.toLp 2 m.foldP) ≠ 0 := by
  rw [m.foldCoeff_fold hp.1.L.ne' hp.1.absSq_pos hD]
  exact div_ne_zero (mul_ne_zero hp.2.ne' (fold_P_sub_c0_ne hp hK))
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hD)))

namespace Internal

@[tmio M, powerlib_domain] theorem fold_ρ_pos {m : Model} (hp : Meets m .physical) :
    0 < m.g.ρ := by
  have : m.g.ρ = m.g.absSq / m.g.L ^ 2 := by
    simp only [Network.ρ, Network.σ, Network.absSq]; field_simp [hp.1.L.ne']
  rw [this]; exact div_pos hp.1.absSq_pos (pow_pos hp.1.L 2)

end Internal
open Internal

/-- **The fold is a saddle-node**
(`Dynamics.CenterManifold.unstable_of_foldCoeff_ne_zero_of_charpoly`): a balanced physical
model at a fold `K = 0` whose other two eigenvalues are stable (`a₁, a₂ > 0`) is unstable. Its
fold coefficient `a = K_p (P_ref − c₀)/(2 (1 − K_p D_line))` (`Line.PSC.Model.foldCoeff_fold`)
never vanishes there: `P_ref − c₀ = ± A ≠ 0` at a fold, and `a₁ = ρ (1 − K_p D_line) > 0`
(`Line.PSC.Model.coeff_fold`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_fold (m : Model) (hp : Meets m .physical)
    (hb : Meets m .balanced) (hK : m.K = 0) (h1 : 0 < m.g.coeff1 m.Q)
    (h2 : 0 < m.g.coeff2 m.Q) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  change Unstable m.field 0
  have hL := hp.1.L.ne'
  have hZ := hp.1.absSq_pos
  have hD : m.g.Kp * m.g.Dline ≠ 1 := by
    intro hD
    rw [(m.coeff_fold hL hZ hK).2, hD, sub_self, mul_zero] at h1
    exact lt_irrefl 0 h1
  have hF : ContDiff ℝ 2 m.field := (m.g.contDiff_field (k := 2)).comp
    (contDiff_id.add contDiff_const)
  have hF0 : m.field 0 = 0 := by
    show m.g.field (0 + m.point) = 0
    rw [zero_add]
    exact (m.field_point_eq_zero_iff hp.2.ne' hL hZ.ne').mpr hb
  refine Dynamics.CenterManifold.unstable_of_foldCoeff_ne_zero_of_charpoly hF hF0
    (m.isNullPair_fold hp hK hD) (m.charpoly_fold hL hZ hK) ?_ ?_
  · intro s hs
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hs
    exact (Criteria.quadratic_roots_re_neg_iff _ _).mpr ⟨h2, h1⟩ s hs
  · exact m.foldCoeff_fold_ne_zero hp hK hD

/-- **The fold decided off its degenerate set**: a balanced physical model at a fold `K = 0`
with `a₁ ≠ 0` (off the Bogdanov–Takens gain `K_p D_line = 1`) and `a₂ ≠ 0` (off the zero–Hopf
points `K_p κ = 2σ`) is unstable: a strict Routh violation (`Line.PSC.mem_den_unstable`), or the
saddle-node law (`Line.PSC.mem_den_unstable_of_fold`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_fold_of_ne (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : m.K = 0)
    (h1 : m.g.coeff1 m.Q ≠ 0) (h2 : m.g.coeff2 m.Q ≠ 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  rcases h1.lt_or_gt with h1 | h1
  · exact mem_den_unstable m hp hb (Or.inr (Or.inl h1))
  rcases h2.lt_or_gt with h2 | h2
  · exact mem_den_unstable m hp hb (Or.inl h2)
  exact mem_den_unstable_of_fold m hp hb hK h1 h2

/-! ### The Bogdanov–Takens gain `K_p D_line = 1` -/

/-- The second Jordan vector at the Bogdanov–Takens gain, `q₁ = (0, w)`,
`w = −j L E e^{jδ*}/(R + jX)²`:
`w = L E ((R² − X²) sin δ* − 2RX cos δ*, −((R² − X²) cos δ* + 2RX sin δ*))/|Z|⁴`. -/
def Model.btChain (m : Model) : Fin 3 → ℝ :=
  ![0, m.g.L * m.g.E * ((m.g.R ^ 2 - m.g.X ^ 2) * Real.sin m.δ -
      2 * m.g.R * m.g.X * Real.cos m.δ) / m.g.absSq ^ 2,
    -(m.g.L * m.g.E * ((m.g.R ^ 2 - m.g.X ^ 2) * Real.cos m.δ +
      2 * m.g.R * m.g.X * Real.sin m.δ) / m.g.absSq ^ 2)]

/-- The left null vector at the Bogdanov–Takens gain, normalised against
`Line.PSC.Model.btChain`: `p₁ = (ρ/a₂) p_u` (`p_u = Line.PSC.Model.foldPu`). -/
def Model.btLeft (m : Model) : Fin 3 → ℝ := (m.g.ρ / m.g.coeff2 m.Q) • m.foldPu

/-- **The Jordan chain at the Bogdanov–Takens gain**: for `L ≠ 0`, `|Z|² > 0` and
`K_p D_line = 1`, `J q₁ = q₀` for `q₁ = Line.PSC.Model.btChain`, `q₀ = Line.PSC.Model.foldQ` (at
every angle; the first row is `K_p D_line = 1`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.jac_mulVec_btChain {m : Model} (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hD : m.g.Kp * m.g.Dline = 1) : m.jac *ᵥ m.btChain = m.foldQ := by
  have hZ' := hZ.ne'
  have hX : m.g.X = m.g.ω0 * m.g.L := rfl
  have hcs := Real.cos_sq_add_sin_sq m.δ
  have hA : m.g.absSq = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 := by rw [Network.absSq, hX]
  have hDl : m.g.Dline * m.g.absSq ^ 2 = 2 * m.g.E ^ 2 * m.g.R * (m.g.ω0 * m.g.L) * m.g.L := by
    rw [Network.Dline, hX]; field_simp
  rw [m.jac_eq hL]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Model.btChain,
    Model.foldQ, Network.isRateD, Network.isRateQ, hX] <;> field_simp
  · linear_combination (2 * m.g.Kp * m.g.E ^ 2 * m.g.L ^ 2 * m.g.R * m.g.ω0) * hcs -
      m.g.Kp * hDl + m.g.absSq ^ 2 * hD
  · linear_combination (m.g.E * m.g.R * Real.sin m.δ - m.g.E * m.g.L * m.g.ω0 * Real.cos m.δ) *
      hA
  · linear_combination (-(m.g.E * m.g.ω0 * m.g.L * Real.sin m.δ) -
      m.g.E * m.g.R * Real.cos m.δ) * hA

/-- `⟨p_u, q₁⟩ = K_p E² L² X (3R² − X²)/|Z|⁶` at every angle. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.foldPu_dot_btChain_eq (m : Model)
    (hZ : 0 < m.g.absSq) :
    m.foldPu ⬝ᵥ m.btChain = m.g.Kp * m.g.E ^ 2 * m.g.L ^ 2 * m.g.X *
      (3 * m.g.R ^ 2 - m.g.X ^ 2) / m.g.absSq ^ 3 := by
  have hZ' := hZ.ne'
  have hcs := Real.cos_sq_add_sin_sq m.δ
  simp only [dotProduct, Fin.sum_univ_three, Model.foldPu, Model.btChain, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  linear_combination (3 * m.g.Kp * m.g.E ^ 2 * m.g.L ^ 2 * m.g.X * m.g.R ^ 2 -
    m.g.Kp * m.g.E ^ 2 * m.g.L ^ 2 * m.g.X ^ 3) * hcs

/-- **The normalisation at the Bogdanov–Takens point**: at a fold `K = 0` with
`K_p D_line = 1` (`L ≠ 0`, `|Z|² > 0`), `ρ ⟨p_u, q₁⟩ = a₂ = (3R² − X²)/(2RL)`: the chain normalises
exactly when the third eigenvalue `−a₂` is not zero. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.foldPu_dot_btChain {m : Model} (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) (hK : m.K = 0) (hD : m.g.Kp * m.g.Dline = 1) :
    m.g.ρ * (m.foldPu ⬝ᵥ m.btChain) = m.g.coeff2 m.Q := by
  have hZ' := hZ.ne'
  have hQ := fold_Q hZ hK
  have hA : m.g.absSq = m.g.R ^ 2 + m.g.X ^ 2 := rfl
  have hDl : m.g.Dline * m.g.absSq ^ 2 = 2 * m.g.E ^ 2 * m.g.R * m.g.X * m.g.L := by
    rw [Network.Dline]; field_simp
  have hρ : m.g.ρ = m.g.absSq / m.g.L ^ 2 := by
    simp only [Network.ρ, Network.σ, Network.absSq]; field_simp
  rw [m.foldPu_dot_btChain_eq hZ, coeff2, hQ, hρ, Network.σ]
  field_simp
  linear_combination (m.g.L * m.g.Kp * m.g.E ^ 2 * m.g.X) * hA - 2 * m.g.R * m.g.Kp * hDl +
    2 * m.g.R * m.g.absSq ^ 2 * hD

/-- **The kernel is one-dimensional**: for `L ≠ 0` and `|Z|² > 0` every null vector of the
Jacobian is a multiple of the tangent `Line.PSC.Model.foldQ` (the line rows alone; at every
angle). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.eq_smul_foldQ_of_mulVec_eq_zero (m : Model)
    (hL : m.g.L ≠ 0) (hZ : 0 < m.g.absSq) {v : Fin 3 → ℝ} (hv : m.jac *ᵥ v = 0) :
    v = v 0 • m.foldQ := by
  have hZ' := hZ.ne'
  have hX : m.g.X = m.g.ω0 * m.g.L := rfl
  have hA : m.g.absSq = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 := by rw [Network.absSq, hX]
  have h1 : (m.jac *ᵥ v) 1 = 0 := by rw [hv]; rfl
  have h2 : (m.jac *ᵥ v) 2 = 0 := by rw [hv]; rfl
  rw [m.jac_eq hL] at h1 h2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
  field_simp at h1 h2
  funext i
  fin_cases i
  · show v 0 = v 0 * 1
    ring
  · show v 1 = v 0 * (m.g.E * (m.g.X * Real.cos m.δ - m.g.R * Real.sin m.δ) / m.g.absSq)
    field_simp
    rw [hX, hA]
    linear_combination (-m.g.R) * h1 + (-(m.g.L * m.g.ω0)) * h2
  · show v 2 = v 0 * (m.g.E * (m.g.X * Real.sin m.δ + m.g.R * Real.cos m.δ) / m.g.absSq)
    field_simp
    rw [hX, hA]
    linear_combination (m.g.L * m.g.ω0) * h1 + (-m.g.R) * h2

/-- **The Bogdanov–Takens chain**: at a physical fold `K = 0` with the gain `K_p D_line = 1` and
`a₂ ≠ 0`, `q₀ = Line.PSC.Model.foldQ`, `q₁ = Line.PSC.Model.btChain` and
`p₁ = Line.PSC.Model.btLeft` complete to a normalised chain (`IsBTChain.exists_of_left`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.exists_isBTChain_of_bt {m : Model}
    (hp : Meets m .physical) (hK : m.K = 0) (hD : m.g.Kp * m.g.Dline = 1)
    (h2 : m.g.coeff2 m.Q ≠ 0) :
    ∃ p₀ : State 3, IsBTChain (fderiv ℝ m.field 0) (WithLp.toLp 2 m.foldQ)
      (WithLp.toLp 2 m.btChain) p₀ (WithLp.toLp 2 m.btLeft) := by
  have hL := hp.1.L.ne'
  have hZ := hp.1.absSq_pos
  have hin : ∀ a b : Fin 3 → ℝ, ⟪(WithLp.toLp 2 a : State 3), WithLp.toLp 2 b⟫ = a ⬝ᵥ b :=
    fun a b => by rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  rw [fold_fderiv]
  refine NormalForm.BogdanovTakens.IsBTChain.exists_of_left ?_ ?_ (fun v hv => ?_)
    (fun v => ?_) ?_
  · rw [Matrix.toEuclideanCLM_toLp, m.jac_mulVec_foldQ hL hZ hK]; rfl
  · rw [Matrix.toEuclideanCLM_toLp, m.jac_mulVec_btChain hL hZ hD]
  · have hv' : m.jac *ᵥ (WithLp.ofLp v) = 0 := by
      have := congrArg WithLp.ofLp hv
      simpa [Matrix.ofLp_toEuclideanCLM] using this
    have he := m.eq_smul_foldQ_of_mulVec_eq_zero hL hZ hv'
    refine ⟨v 0, ?_⟩
    ext i
    have := congrFun he i
    simpa using this
  · rw [Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec, Model.btLeft, Matrix.smul_vecMul,
      m.vecMul_foldPu_jac hL hZ hK, smul_zero, zero_dotProduct]
  · rw [hin, Model.btLeft, smul_dotProduct, smul_eq_mul, div_mul_eq_mul_div,
      m.foldPu_dot_btChain hL hZ hK hD, div_self h2]

/-- **The Bogdanov–Takens coefficient `a`**: for `L ≠ 0` and `|Z|² > 0`,
`a = ½ ⟨p₁, B(q₀, q₀)⟩ = K_p ρ (P(δ*) − c₀)/(2 a₂)` for `q₀ = Line.PSC.Model.foldQ`,
`p₁ = Line.PSC.Model.btLeft`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.coeffA_bt (m : Model) (hL : m.g.L ≠ 0)
    (hZ : 0 < m.g.absSq) :
    coeffA m.field 0 (WithLp.toLp 2 m.foldQ) (WithLp.toLp 2 m.btLeft) =
      m.g.Kp * m.g.ρ * (m.g.qssPower m.δ - m.g.c0) / (2 * m.g.coeff2 m.Q) := by
  rw [coeffA, foldCoeff, Model.btLeft, WithLp.toLp_smul, real_inner_smul_left,
    m.inner_foldPu_bilin hL hZ]
  ring

/-- **The Bogdanov–Takens point is unstable** (the cusp,
`NormalForm.BogdanovTakens.IsBTChain.unstable_of_coeffA_ne_zero`): a balanced physical model at a
fold `K = 0` with the gain `K_p D_line = 1` and `a₂ > 0` (`det(sI − J) = s² (s + a₂)`) is
unstable. Its coefficient `a = K_p ρ (P(δ*) − c₀)/(2 a₂)` (`Line.PSC.Model.coeffA_bt`) never
vanishes there (`P(δ*) − c₀ = ± A`): no codimension-three point `a = 0`; the chain degenerates
only at `a₂ = 0` (`X² = 3R²`, a triple zero). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_bt (m : Model) (hp : Meets m .physical)
    (hb : Meets m .balanced) (hK : m.K = 0) (hD : m.g.Kp * m.g.Dline = 1)
    (h2 : 0 < m.g.coeff2 m.Q) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  change Unstable m.field 0
  have hL := hp.1.L.ne'
  have hZ := hp.1.absSq_pos
  obtain ⟨p₀, hch⟩ := m.exists_isBTChain_of_bt hp hK hD h2.ne'
  have hF : ContDiff ℝ 2 m.field := (m.g.contDiff_field (k := 2)).comp
    (contDiff_id.add contDiff_const)
  have hF0 : m.field 0 = 0 := by
    show m.g.field (0 + m.point) = 0
    rw [zero_add]
    exact (m.field_point_eq_zero_iff hp.2.ne' hL hZ.ne').mpr hb
  have hker : ∀ v, fderiv ℝ m.field 0 v = 0 → ∃ s : ℝ, v = s • WithLp.toLp 2 m.foldQ := by
    intro v hv
    rw [fold_fderiv] at hv
    have hv' : m.jac *ᵥ (WithLp.ofLp v) = 0 := by
      have := congrArg WithLp.ofLp hv
      simpa [Matrix.ofLp_toEuclideanCLM] using this
    have he := m.eq_smul_foldQ_of_mulVec_eq_zero hL hZ hv'
    refine ⟨v 0, ?_⟩
    ext i
    have := congrFun he i
    simpa using this
  have h1 : m.g.coeff1 m.Q = 0 := by rw [(m.coeff_fold hL hZ hK).2, hD, sub_self, mul_zero]
  have hchar : (cmat (fderiv ℝ m.field 0)).charpoly =
      X ^ 2 * (X + C ((m.g.coeff2 m.Q : ℝ) : ℂ)) := by
    have h := m.charpoly_fold hL hZ hK
    rw [h1] at h
    rw [show cmat (fderiv ℝ m.field 0) = jacobianC m.field 0 from rfl, h]
    simp
    ring
  have hr : ∀ s : ℂ, (X + C ((m.g.coeff2 m.Q : ℝ) : ℂ)).eval s = 0 → s.re < 0 := by
    intro s hs
    simp only [eval_add, eval_X, eval_C] at hs
    have : s = -((m.g.coeff2 m.Q : ℝ) : ℂ) := by linear_combination hs
    rw [this]; simp [h2]
  refine hch.unstable_of_coeffA_ne_zero hF hF0 hker hchar hr ?_
  rw [m.coeffA_bt hL hZ]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hp.2.ne' (fold_ρ_pos hp).ne')
    (fold_P_sub_c0_ne hp hK)) (mul_ne_zero two_ne_zero h2.ne')

/-- **The fold decided off the zero–Hopf points**: a balanced physical model at a fold `K = 0`
with `a₂ ≠ 0` is unstable: off the Bogdanov–Takens gain (`a₁ ≠ 0`)
`Line.PSC.mem_den_unstable_of_fold_of_ne`; at it (`a₁ = 0`, `K_p D_line = 1`) a strict Routh
violation (`a₂ < 0`, `Line.PSC.mem_den_unstable`) or the cusp (`a₂ > 0`,
`Line.PSC.mem_den_unstable_of_bt`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_fold_of_coeff2_ne (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : m.K = 0)
    (h2 : m.g.coeff2 m.Q ≠ 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  by_cases h1 : m.g.coeff1 m.Q = 0
  swap
  · exact mem_den_unstable_of_fold_of_ne m hp hb hK h1 h2
  rcases h2.lt_or_gt with h2 | h2
  · exact mem_den_unstable m hp hb (Or.inl h2)
  have hD : m.g.Kp * m.g.Dline = 1 := by
    rw [(m.coeff_fold hp.1.L.ne' hp.1.absSq_pos hK).2] at h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (fold_ρ_pos hp).ne')).symm
  exact mem_den_unstable_of_bt m hp hb hK hD h2

end Fold

end PSC
end powerlib.GFM.Line
