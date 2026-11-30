import theorem.GridTiedConverter.GFM.Line.VSM
import theorem.GridTiedConverter.GFM.VSMLPFLossy
import theorem.Criteria.Routh5

/-! # The VSM with a power filter on a dynamic line: quintic family, filter, fast-line limit

The five-state VSM + power filter (droop + LPF) of
`theorem/GridTiedConverter/GFM/Line/Model.lean` linearized at its operating point: its
characteristic polynomial from the `fderiv` Jacobian, its quintic Routh–Hurwitz conditions as the
model family `Line.VSMLPF.family`, the sum and product rules against the reduced three-state
model, and the comparison with the quasi-static (phasor) reduction, the lossy three-state family
`GFM.VSMLPFLossy.family` (`theorem/GridTiedConverter/GFM/VSMLPFLossy.lean`): the reduced model can
be stable while the full model is unstable. Then the power filter of the reduced model as a
second time scale: the values of the reduced characteristic cubic at `−ω_c`, `−D/M` and
`−(ω_c + D/M)`, and the location of its real root. Last, the fast-line limit of the four-state
VSM on the line (`Line.VSM.family`): its exact boundary in the damping is `D_line (1 + O(ε²))`.

Model boundary.
* State `(δ, ω, P_f, i_d, i_q) : State 5`, grid dq frame at `ω₀`, export-positive active power,
  the field `Line.VSMLPF.field` (`δ̇ = ω`, `M ω̇ = P_ref − P_f − D ω`, `Ṗ_f = ω_c (P_e − P_f)`,
  `L i̇ = E e^{jδ} − V − (R + jX) i`); its boundary is that of
  `theorem/GridTiedConverter/GFM/Line/Model.lean` (constant `E`, R–L line, no inner loops, PLL,
  delay, PWM, LC filter).
* A model `Line.VSMLPF.Model` is a parameter set with a selected angle `δ*`, read at the operating
  point `(δ*, 0, P_ref, i_s(δ*))`; `Q = Q(δ*)`, `K = K(δ*) = P'(δ*)`, `σ = R/L`,
  `ρ = σ² + (X/L)²`. Its quasi-static reduction is the lossy three-state model `GFM.VSMLPFLossy`
  of the same data about the same angle (`VSMLPF.Model.toLossy`); on a lossless line the
  three-state `GFM.VSMLPF` of `theorem/GridTiedConverter/GFM/VSMLPF.lean` with `K = K₀ cos δ`.
* The last section reads four-state models `Line.VSM.Model` (field `Line.VSM.field`, boundary of
  `theorem/GridTiedConverter/GFM/Line/VSM.lean`) on lines of time scale `ε = 1/ω₀` with `E, V, R`,
  the reactance `X` (hence the power curve, `K`, `Q`) and the set-point fixed: `L = ε X`,
  `ω₀ = 1/ε` (`VSM.Model.atScale`); `ε → 0⁺` only, for `R, X, M > 0`, `E ≠ 0`, `K > 0`.
* Level: local exponential stability / instability of the operating point by linearization
  (Routh–Hurwitz, degrees five and four) and its converse; static evidence on the reduced model
  (filter limits); the first two orders of the four-state boundary (`Asymptotics.IsBigO`); no
  global or transient claim.

Source: study note `gfm/t4-timescale/REPORT.md` ("Exact linear structure", (c) mechanisms 1 and
3, (d)) and its scripts `t4_02_charpoly.py`, `t4_04_vsm_boundary.py`, `t4_06_lpf_boundary.py`,
`t4_07_filter_timescale.py` (discovery evidence only); the quintic Routh–Hurwitz criterion
(`theorem/Criteria/Routh5.lean`). Scaffold of the comparison with the reduced model:
`theorem/GridTiedConverter/GFM/Line/LineReduction.agda`.

Results.
* `VSMLPF.det_characteristicMatrix`, `VSMLPF.characteristic_polynomial`: at every state
  `M det(sI − J) = (M s³ + (D + M ω_c) s² + D ω_c s − ω_c Q_e)(s² + 2σ s + ρ) + ω_c E² X/L²`;
  expanded (`VSMLPF.det_characteristicMatrix_quintic`) the monic quintic with coefficients
  `a₄ = 2σ + D/M + ω_c`, `a₃ = ρ + 2σ (D/M + ω_c) + D ω_c/M`,
  `a₂ = (D/M + ω_c) ρ + 2σ D ω_c/M − ω_c Q/M` and `a₁`, `a₀` equal to `ω_c` times those of the
  four-state model (`VSMLPF.coeff4` … `VSMLPF.coeff0`); at the operating point
  (`VSMLPF.Model.det_characteristicMatrix`) `a₀ = ω_c ρ K/M` (`VSMLPF.Model.coeff0_eq`).
* Sum and product rules (`VSMLPF.Model.trace_jac`, `VSMLPF.Model.det_jac`): the trace and the
  determinant of the five-state Jacobian at the operating point are those of the reduced
  three-state Jacobian (`GFM.VSMLPF.jacobian` of the lossless parameters at `δ* − α`) and of the
  uncoupled line block, added and multiplied.
* `VSMLPF.reducedField_eq_lossy`: the slow rows on the quasi-steady set are the lossy three-state
  field `GFM.VSMLPFLossy ⟨M, D, ω_c, P_ref, c₀, A, α⟩` (lossless line:
  `VSMLPF.reducedField_eq_vsmlpf` of the model module).
* Filter limits of the reduced model (`filter_charPoly_values`):
  `p(−ω_c) = p(−D/M) = ω_c K`, `p(−(ω_c + D/M)) = ω_c (K − D ω_c − D²/M)` for
  `p(s) = M det(sI − J)`; hence (`filter_real_root`) for `M, D, ω_c, K > 0` and the stable side
  `K < D ω_c + D²/M` the cubic has a real root `λ ∈ (−(ω_c + D/M), −max(ω_c, D/M))` (faster than
  both limits) and the complementary pair has real-part sum `−b` with `0 < b < min(ω_c, D/M)`:
  the slow pair is less damped than both limits (swing `ω_c → ∞`, droop + LPF `M → 0`).
* Fast-line limit of the four-state boundary: with `D_line(ε) = ε · 2 E² R X²/|Z|⁴`
  (`VSM.Model.DlineAt`, the line damping of the scaled model, `VSM.Model.atScale_Dline`) there
  are `C, ε₀ > 0` such that for `ε ∈ (0, ε₀)` every damping `D ≥ D_line(ε)(1 + C ε²)` meets the
  quartic Routh conditions and every positive `D ≤ D_line(ε)(1 − C ε²)` strictly violates them
  (`VSM.Model.exists_routh_sandwich`); hence the critical damping `VSM.Model.Dcrit` (infimum of
  the positive dampings meeting them) has `D_crit/D_line − 1 = O(ε²)` as `ε → 0⁺`
  (`VSM.Model.isBigO_Dcrit`).
* Second order of the fast-line limit: with the study's coefficient
  `c₂ = 2 (K/M)(1 − r²)/(1 + r²)²`, `r = R/X` (`VSM.Model.DcritCoeff`), every positive
  `D ≥ D_line(ε)(1 + c₂ ε² + C ε⁴)` meets the quartic Routh conditions and every positive
  `D ≤ D_line(ε)(1 + c₂ ε² − C ε⁴)` strictly violates them for `ε ∈ (0, ε₀)`
  (`VSM.Model.exists_routh_sandwich_two`; the first-order sandwich is its corollary), so
  `D_crit/D_line − 1 − c₂ ε² = O(ε⁴)` (`VSM.Model.isBigO_Dcrit_sub`): on a fast line the
  critical damping exceeds `D_line` when `R < X` and falls below it when `R > X`.
* Hopf points of the five-state model (`theorem/GridTiedConverter/GFM/HopfLineLPF.lean`): the
  family laws `VSMLPF.mem_den_unstable_of_firstLyapunov_pos`,
  `VSMLPF.mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg`, a supercritical and a
  subcritical witness and the non-exactness of the local asymptotic and instability translations.
  On the zero-current slice `δ* = 0`, `V = E`: the closed form of `ℓ₁`, its sign law and the
  complete local asymptotic membership (`theorem/GridTiedConverter/GFM/HopfLineLPFSlice.lean`).
  Not decided: a closed form of `ℓ₁` for all parameters (the exact real-part numerator in the
  frame rotated with `δ*` has thousands of terms before the Gröbner reduction modulo the two
  frequency relations; the four-state and the PSC laws are in
  `theorem/GridTiedConverter/GFM/HopfLyapunovCurrent.lean` and
  `theorem/GridTiedConverter/GFM/HopfLinePSC.lean`).
* The fold `K = 0` of the five-state model (`theorem/GridTiedConverter/GFM/LineVSMLPFFold.lean`):
  the null pair, the fold coefficient `(P(δ*) − c₀)/(2 (D − D_line))` (nonzero off
  `D = D_line`), `det(sI − J) = s (s⁴ + a₄ s³ + a₃ s² + a₂ s + a₁)`; its zero–Hopf points
  `Δ₃ = 0`, `a₁ ≠ 0` are decided in `theorem/GridTiedConverter/GFM/LineVSMLPFZeroHopf.lean`
  (`a(a − c) > 0` everywhere, unstable), so the undecided fold points
  `Line.VSMLPF.Model.FoldDegenerate` are only the codimension-two points at the
  Bogdanov–Takens damping `D = D_line` with a triple zero (`a₂ = 0`) or a double zero with a
  Hopf pair (`a₂ = a₄ a₃`), none on the lossless line.
* Hopf cycles along the damping and the inverse inertia
  (`theorem/GridTiedConverter/GFM/LineVSMLPFHopfCycle.lean`): both families, their transversality
  coefficients in closed form on the zero-current slice (`sign τ_D = −sign 𝔗`, no fixed sign;
  `sign τ_M = sign 𝔍`; never both zero) and at both witnesses; the cycles at every slice Hopf
  point with `ℓ₁ ≠ 0` are private evidence (uniqueness and orbital stability not proved).

Family and connection conclusions.
* `Line.VSMLPF.family`: static requirements `balanced` (`P(δ*) = P_ref`), `physical`
  (`Network.Physical`, `M, D, ω_c > 0`), `routh` (the quintic Routh–Hurwitz conditions
  `Criteria.QuinticRouth`, Hurwitz determinants `Δ₁, …, Δ₅ > 0`, of the monic characteristic
  polynomial at the operating point) and `destabilizing` (their strict violation
  `Criteria.QuinticRouthViolation`). The local sentences translate into
  `{balanced, physical, routh}`, instability into `{balanced, physical, destabilizing}`, passivity
  into nothing (exact), the remaining sentences into the whole, inconsistent, language
  (`VSMLPF.realize_univ`); `VSMLPF.chain_le_semantics` proves soundness
  (`VSMLPF.mem_den_locallyExponentiallyStable`, `VSMLPF.mem_den_unstable`). Within `physical` the
  local exponential translation is exact (`VSMLPF.exactUnder_locallyExponentiallyStable`,
  converse linearization).
* `VSMLPF.mem_den_locallyExponentiallyStable_iff`: the exact boundary, for a balanced physical
  model: local exponential stability iff `K > 0` and `Δ₂, Δ₃, Δ₄ > 0` (`Δ₁ = a₄ > 0` always,
  `Δ₅ = a₀ Δ₄`). `VSMLPF.mem_den_unstable_of_K_neg`: `K < 0` makes `a₀ = ω_c ρ K/M` negative,
  so the full model is unstable whenever its reduction is a saddle. At the fold `K = 0`
  (`theorem/GridTiedConverter/GFM/LineVSMLPFFold.lean`): `VSMLPF.mem_den_unstable_of_fold` and
  `VSMLPF.mem_den_unstable_of_fold_of_ne` (unstable for `a₁ ≠ 0`, `Δ₃ ≠ 0`: a saddle-node);
  off `VSMLPF.Model.FoldDegenerate` every fold point is unstable
  (`VSMLPF.mem_den_unstable_of_fold_of_not_foldDegenerate`,
  `theorem/GridTiedConverter/GFM/LineVSMLPFZeroHopf.lean`).
* The phasor model is stable but the full model unstable (connection of `Line.VSMLPF.family` and
  `GFM.VSMLPFLossy.family` through `VSMLPF.Model.toLossy`, scaffold
  `theorem/GridTiedConverter/GFM/Line/LineReduction.agda`): every balanced physical model whose
  reduction meets `0 < K < D ω_c + D²/M` and whose quintic conditions are strictly violated
  (`VSMLPF.lossy_stable_full_unstable_of_violation`). On the lossy line
  `E = V = R = L = ω₀ = M = ω_c = 1` at zero load the boundary witnesses `VSMLPF.lowDamping`
  (`D = 1/2`: reduced stable, full unstable with `Δ₄ = −233/8`,
  `VSMLPF.lowDamping_lossy_stable_full_unstable`) and `VSMLPF.highDamping` (`D = 1`: the full model
  stable, `VSMLPF.highDamping_stable`).
* Four-state fast-line limit (in `Line.VSM.family`, `VSM.Model.atScale_mem_den_sandwich`): for a
  balanced physical model with `R > 0` and `K > 0`, on every line of time scale `ε ∈ (0, ε₀)` the
  model is locally exponentially stable for `D ≥ D_line(ε)(1 + C ε²)` and unstable for positive
  `D ≤ D_line(ε)(1 − C ε²)` (its swing reduction is stable for every `D > 0`,
  `Synchronous.Swing.mem_den_locallyExponentiallyStable`).
-/
noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSMLPF

variable (g : VSMLPF)

/-! ## The five-state characteristic polynomial -/

/-- The monic characteristic polynomial of the Jacobian at any state, in product form. -/
@[tmio M, powerlib_domain] theorem det_characteristicMatrix (δ id iq : ℝ) (s : ℂ) :
    (Linear.characteristicMatrix (g.jacobian δ id iq) s).det =
      (s ^ 3 + ((g.D / g.M + g.ωc : ℝ) : ℂ) * s ^ 2 + ((g.D * g.ωc / g.M : ℝ) : ℂ) * s -
          ((g.ωc * g.reactive δ id iq / g.M : ℝ) : ℂ)) *
        (s ^ 2 + ((2 * g.σ : ℝ) : ℂ) * s + (g.ρ : ℂ)) +
          ((g.ωc * g.E ^ 2 * g.X / (g.L ^ 2 * g.M) : ℝ) : ℂ) := by
  simp only [Linear.characteristicMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.submatrix_apply]
  simp [jacobian, Linear.complexify, Fin.succAbove, Fin.lt_def, Network.ρ,
    Network.σ]
  linear_combination ((g.ωc : ℂ) * (g.E : ℂ) ^ 2 * (g.X : ℂ) / ((g.L : ℂ) ^ 2 * (g.M : ℂ))) *
    Complex.sin_sq_add_cos_sq (δ : ℂ)

/-- **Characteristic polynomial**: at every state
`M det(sI − J) = (M s³ + (D + M ω_c) s² + D ω_c s − ω_c Q_e)(s² + 2σ s + ρ) + ω_c E² X/L²`. -/
@[tmio M, powerlib_domain] theorem characteristic_polynomial (hM : g.M ≠ 0) (δ id iq : ℝ)
    (s : ℂ) :
    (g.M : ℂ) * (Linear.characteristicMatrix (g.jacobian δ id iq) s).det =
      ((g.M : ℂ) * s ^ 3 + ((g.D + g.M * g.ωc : ℝ) : ℂ) * s ^ 2 + ((g.D * g.ωc : ℝ) : ℂ) * s -
          ((g.ωc * g.reactive δ id iq : ℝ) : ℂ)) *
        (s ^ 2 + ((2 * g.σ : ℝ) : ℂ) * s + (g.ρ : ℂ)) +
          ((g.ωc * g.E ^ 2 * g.X / g.L ^ 2 : ℝ) : ℂ) := by
  rw [det_characteristicMatrix]
  have hM' : (g.M : ℂ) ≠ 0 := by exact_mod_cast hM
  push_cast
  field_simp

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

/-! ## The family -/

/-- Static requirements on VSM + power-filter models on the line. -/
inductive Requirement
  /-- Power balance at the selected angle: `P(δ*) = P_ref`. -/
  | balanced
  /-- Physical network (`Network.Physical`), positive inertia, damping and filter bandwidth. -/
  | physical
  /-- The quintic Routh–Hurwitz conditions of the monic characteristic polynomial at the
  operating point. -/
  | routh
  /-- A strict violation of a quintic Routh–Hurwitz sign condition. -/
  | destabilizing

/-- The quintic Routh–Hurwitz conditions `Δ₁, …, Δ₅ > 0` at the operating point. -/
def Model.Routh (m : Model) : Prop :=
  Criteria.QuinticRouth m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q) (m.g.coeff0 m.Q)

/-- Their strict violation: a negative coefficient or a negative Hurwitz determinant
`Δ₂`, `Δ₃`, `Δ₄`. -/
def Model.RouthViolation (m : Model) : Prop :=
  Criteria.QuinticRouthViolation m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
    (m.g.coeff0 m.Q)

/-- Satisfaction of a requirement by a model. -/
def Meets (m : Model) : Requirement → Prop
  | .balanced => m.g.qssPower m.δ = m.g.Pref
  | .physical => m.g.Physical ∧ 0 < m.g.M ∧ 0 < m.g.D ∧ 0 < m.g.ωc
  | .routh => m.Routh
  | .destabilizing => m.RouthViolation

/-- The translation of the sentences: the local ones into balance, physical parameters and the
Routh conditions; instability into balance, physical parameters and a strict violation;
passivity into nothing; every other sentence into the whole, inconsistent, language. -/
abbrev translate : Sentence → Set Requirement :=
  Spectral.localTable {.balanced, .physical, .routh} {.balanced, .physical, .routh}
    {.balanced, .physical, .destabilizing} ∅

/-- The VSM + power-filter-on-line family. -/
def family : Family Model Requirement 5 0 :=
  ⟨fun m => Port.System.autonomous m.field, Meets, translate⟩

@[tmio M, powerlib_domain] theorem family_isAutonomous : family.IsAutonomous Model.field :=
  fun _ => rfl

@[tmio TM, powerlib_domain] private theorem mem_den_flow_iff {m : Model} {P : Flow.Property} :
    m ∈ family.den (.flow P) ↔ P.holds m.g.field m.point :=
  Spectral.mem_den_flow_iff_shift (f := fun m : Model => m.g.field) (pt := Model.point)
    family_isAutonomous

@[tmio M, powerlib_domain] private theorem equilibrium_of {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) : m.g.field m.point = 0 :=
  (m.field_point_eq_zero_iff hp.2.1.ne' hp.2.2.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mpr hb

/-- Balance, physical parameters and the quintic Routh conditions place a model in local
exponential stability (the Jacobian at the operating point is Hurwitz,
`Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyExponentiallyStable (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hr : m.Routh) :
    connection% (m ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold TMIO.Statement
  rw [mem_den_flow_iff]
  exact hurwitz_linearization_locally_exponentially_stable m.jac m.g.contDiff_field
    (equilibrium_of hp hb) m.fderiv_point
    ((Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic _
      m.det_characteristicMatrix).mpr hr)

/-- Balance, physical parameters and a strict quintic Routh violation place a model in
instability (a characteristic root in the open right half plane). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable (m : Model) (hp : Meets m .physical)
    (hb : Meets m .balanced) (hv : m.RouthViolation) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  rw [mem_den_flow_iff]
  exact unstable_of_exists_complex_eigenvalue_re_pos m.jac m.g.contDiff_field
    (equilibrium_of hp hb) m.fderiv_point
    (Criteria.exists_eigenvalue_re_pos_of_det_characteristicMatrix_quintic_violation _
      m.det_characteristicMatrix hv)

/-- The whole requirement language is inconsistent: the quintic Routh conditions exclude their
strict violation (`Criteria.not_quinticRouthViolation_of_quinticRouth`). -/
@[tmio M, powerlib_domain] theorem realize_univ :
    connection% (TMIO.realize Meets Set.univ = ∅) := by
  unfold powerlib.TMIO.Statement
  exact Spectral.realize_univ_eq_empty_of_forall fun m h =>
    Criteria.not_quinticRouthViolation_of_quinticRouth (h .routh) (h .destabilizing)

/-- Every translation of the VSM + power-filter-on-line family is sound: the quintic Routh
conditions prove the local sentences, a strict violation proves instability, and passivity holds
without requirement. -/
@[tmio TM, powerlib_domain] theorem chain_le_semantics :
    connection% (∀ P, family.chain P ≤ family.semantics P) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.chain_le_semantics_of_localTable_same (fun _ => rfl) realize_univ
    (fun m hm => ?_) (fun m hm => ?_) family_isAutonomous.den_passive
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_locallyExponentiallyStable m (hm .physical (by simp))
      (hm .balanced (by simp)) (hm .routh (by simp))
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_unstable m (hm .physical (by simp)) (hm .balanced (by simp))
      (hm .destabilizing (by simp))

/-- Within physical parameters the local exponential translation is exact: local exponential
stability of the operating point forces an equilibrium (a balanced angle) whose Jacobian is
Hurwitz, i.e. meets the quintic Routh conditions (converse linearization). -/
@[tmio TM, powerlib_domain] theorem exactUnder_locallyExponentiallyStable :
    connection% (family.ExactUnder {.physical} (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.exactUnder_les_of_jacobian (fun m P => mem_den_flow_iff) {.physical}
    Model.jac (fun m _ hm => ?_) (fun m _ => m.g.contDiff_field) (fun m _ => m.fderiv_point)
    fun m hI heq hH => ?_
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_locallyExponentiallyStable m
      (hm .physical (by simp [family, translate, Spectral.table]))
      (hm .balanced (by simp [family, translate, Spectral.table]))
      (hm .routh (by simp [family, translate, Spectral.table]))
  have hp : Meets m .physical := (TMIO.mem_realize _ _ _).mp hI .physical rfl
  have hb : Meets m .balanced :=
    (m.field_point_eq_zero_iff hp.2.1.ne' hp.2.2.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mp heq
  have hr : m.Routh :=
    (Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic _ m.det_characteristicMatrix).mp hH
  rw [(connection_proof% TMIO.mem_realize)]
  rintro q (rfl | rfl | rfl)
  · exact hb
  · exact hp
  · exact hr

/-! ## The exact Routh boundary -/

@[tmio M, powerlib_domain] private theorem ρ_pos {m : Model} (hp : Meets m .physical) :
    0 < m.g.ρ := by
  have : m.g.ρ = m.g.absSq / m.g.L ^ 2 := by
    simp only [Network.ρ, Network.σ, Network.absSq]; field_simp [hp.1.L.ne']
  rw [this]; exact div_pos hp.1.absSq_pos (pow_pos hp.1.L 2)

@[tmio M, powerlib_domain] private theorem routh_iff {m : Model} (hp : Meets m .physical) :
    m.Routh ↔ 0 < m.K ∧ 0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) ∧
      0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
        (m.g.coeff0 m.Q) ∧
      0 < Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
        (m.g.coeff0 m.Q) := by
  obtain ⟨hN, hM, hD, hω⟩ := hp
  have hρ := ρ_pos (m := m) ⟨hN, hM, hD, hω⟩
  have hσ : 0 ≤ m.g.σ := div_nonneg hN.R hN.L.le
  have h4 : 0 < m.g.coeff4 := by unfold coeff4; positivity
  have e0 := m.coeff0_eq hN.L.ne' hN.absSq_pos
  have hc : 0 < m.g.ωc * (m.g.ρ / m.g.M) := by positivity
  have e0' : m.g.coeff0 m.Q = m.g.ωc * (m.g.ρ / m.g.M) * m.K := by rw [e0]; ring
  unfold Model.Routh Criteria.QuinticRouth Criteria.quinticHurwitzDet5
  rw [e0']
  constructor
  · rintro ⟨-, h2, h3, h4', h5⟩
    refine ⟨?_, h2, h3, h4'⟩
    have : 0 < m.g.ωc * (m.g.ρ / m.g.M) * m.K := pos_of_mul_pos_left h5 h4'.le
    exact pos_of_mul_pos_right this hc.le
  · rintro ⟨hK, h2, h3, h4'⟩
    exact ⟨h4, h2, h3, h4', mul_pos (mul_pos hc hK) h4'⟩

/-- **Exact quintic boundary**: a balanced model with physical parameters is locally
exponentially stable iff `K > 0` and the Hurwitz determinants `Δ₂, Δ₃, Δ₄` of the monic
characteristic polynomial at the operating point are positive (`Δ₁ = 2σ + D/M + ω_c > 0`
always; `Δ₅ = a₀ Δ₄` with `a₀ = ω_c ρ K/M`; exactness
`VSMLPF.exactUnder_locallyExponentiallyStable`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyExponentiallyStable_iff (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) :
    connection% (m ∈ family.den (.flow .locallyExponentiallyStable) ↔
      0 < m.K ∧ 0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) ∧
        0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
          (m.g.coeff0 m.Q) ∧
        0 < Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
          (m.g.coeff0 m.Q)) := by
  have hex := exactUnder_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hex ⊢
  rw [← routh_iff hp]
  constructor
  · intro hs
    have hm := (Spectral.exactUnder_iff_forall.mp hex m
      ((TMIO.mem_realize _ _ _).mpr fun q hq => by
        rw [Set.mem_singleton_iff.mp hq]; exact hp)).mpr hs
    exact (TMIO.mem_realize _ _ _).mp hm .routh (by simp [family, translate, Spectral.table])
  · exact mem_den_locallyExponentiallyStable m hp hb

/-- **No reverse disagreement on the saddle side**: a negative synchronizing coefficient makes
the constant coefficient `ω_c ρ K/M` negative, so a balanced physical model with `K < 0` is
unstable (as is its quasi-static reduction). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_K_neg (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : m.K < 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  refine mem_den_unstable m hp hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  rw [m.coeff0_eq hp.1.L.ne' hp.1.absSq_pos]
  exact mul_neg_of_pos_of_neg hp.2.2.2
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (ρ_pos hp) hK) hp.2.1)

/-! ## The phasor model stable, the full model unstable -/

/-- The quasi-static reduction of a model: the lossy three-state model `GFM.VSMLPFLossy` of the
same data about the same angle (`VSMLPF.reducedField_eq_lossy`). -/
def Model.toLossy (m : Model) : powerlib.GFM.VSMLPFLossy.Model := ⟨m.g.toLossy, m.δ⟩

/-- The quasi-static reduction is locally exponentially stable when the angle is balanced, the
parameters physical and `0 < K < D ω_c + D²/M` (the lossless reading,
`GFM.VSMLPFLossy.den_eq_preimage`, and `GFM.VSMLPF.mem_den_locallyExponentiallyStable`). -/
@[tmio TM, powerlib_domain] private theorem toLossy_mem_den_locallyExponentiallyStable
    (m : Model) (hp : Meets m .physical) (hb : Meets m .balanced) (hK : 0 < m.K)
    (hf : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) :
    m.toLossy ∈ powerlib.GFM.VSMLPFLossy.family.den (.flow .locallyExponentiallyStable) := by
  have hden := powerlib.GFM.VSMLPFLossy.den_eq_preimage
  unfold powerlib.TMIO.Statement at hden
  rw [hden, Set.mem_preimage]
  have hv := powerlib.GFM.VSMLPF.mem_den_locallyExponentiallyStable m.toLossy.toVSMLPF hp.2.1
    hp.2.2.1 hp.2.2.2 ?_ hK hf
  · unfold powerlib.TMIO.Statement at hv
    exact hv
  · change m.g.A * Real.sin (m.δ - m.g.α) = m.g.Pref - m.g.c0
    have hP := m.g.qssPower_eq_polar hp.1.absSq_pos m.δ
    have hb' : m.g.qssPower m.δ = m.g.Pref := hb
    linarith

/-- **Phasor model stable, full model unstable**: a balanced model with physical parameters whose
quasi-static reduction meets `0 < K < D ω_c + D²/M` and whose quintic Routh conditions are
strictly violated has a locally exponentially stable reduction (the lossy three-state model
`GFM.VSMLPFLossy`, `VSMLPF.Model.toLossy`) and is itself unstable. -/
@[tmio TM, powerlib_domain] theorem lossy_stable_full_unstable_of_violation (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : 0 < m.K)
    (hf : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) (hv : m.RouthViolation) :
    connection% (m.toLossy ∈
        powerlib.GFM.VSMLPFLossy.family.den (.flow .locallyExponentiallyStable) ∧
      m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  exact ⟨toLossy_mem_den_locallyExponentiallyStable m hp hb hK hf, mem_den_unstable m hp hb hv⟩

/-- The lossy line `E = V = R = L = ω₀ = 1` (`X = 1`, `|Z|² = 2`) with `M = 1`, damping `D`,
filter bandwidth `ω_c` and zero set-point, read at `δ* = 0`: the zero-load point, current
`i_s(0) = 0`, `Q = 0`, `K = κ = 1/2`, `σ = 1`, `ρ = 2`. -/
def lossyWitness (D ωc : ℝ) : Model := ⟨⟨⟨⟨1, 1, 1, 1, 1⟩, 1, D, 0⟩, ωc⟩, 0⟩

/-- The witness below the boundary, `D = 1/2`, `ω_c = 1`. -/
def lowDamping : Model := lossyWitness (1 / 2) 1

/-- The witness above the boundary, `D = 1`, `ω_c = 1`. -/
def highDamping : Model := lossyWitness 1 1

@[tmio M, powerlib_domain] private theorem lossyWitness_physical {D ωc : ℝ} (hD : 0 < D)
    (hω : 0 < ωc) : Meets (lossyWitness D ωc) .physical :=
  ⟨⟨by norm_num [lossyWitness], by norm_num [lossyWitness], by norm_num [lossyWitness],
    by norm_num [lossyWitness], by norm_num [lossyWitness]⟩, by norm_num [lossyWitness], hD, hω⟩

@[tmio M, powerlib_domain] private theorem lossyWitness_is (D ωc : ℝ) :
    (lossyWitness D ωc).g.is 0 = 0 := by
  simp [Network.is, lossyWitness]

@[tmio M, powerlib_domain] private theorem lossyWitness_balanced (D ωc : ℝ) :
    Meets (lossyWitness D ωc) .balanced := by
  change (lossyWitness D ωc).g.qssPower 0 = 0
  simp [Network.qssPower, lossyWitness_is, Network.power_eq]

@[tmio M, powerlib_domain] private theorem lossyWitness_Q (D ωc : ℝ) :
    (lossyWitness D ωc).Q = 0 := by
  change (lossyWitness D ωc).g.qssReactive 0 = 0
  simp [Network.qssReactive, lossyWitness_is, Network.reactive_eq]

@[tmio M, powerlib_domain] private theorem lossyWitness_K (D ωc : ℝ) :
    (lossyWitness D ωc).K = 1 / 2 := by
  have hZ : 0 < (lossyWitness D ωc).g.absSq := by
    norm_num [Network.absSq, Network.X, lossyWitness]
  have h := (lossyWitness D ωc).g.syncCoeff_add_qssReactive hZ 0
  have hQ : (lossyWitness D ωc).g.qssReactive 0 = 0 := lossyWitness_Q D ωc
  change (lossyWitness D ωc).g.syncCoeff 0 = 1 / 2
  rw [hQ, add_zero] at h
  rw [h]; norm_num [Network.κ, Network.absSq, Network.X, lossyWitness]

/-- **Boundary witness below the boundary**: at `D = 1/2`, `ω_c = 1` the quasi-static reduction
(`K = 1/2 < D ω_c + D²/M = 3/4`) is locally exponentially stable while the full model is unstable
(`Δ₄ = −233/8`). -/
@[tmio TM, powerlib_domain] theorem lowDamping_lossy_stable_full_unstable :
    connection% (lowDamping.toLossy ∈
        powerlib.GFM.VSMLPFLossy.family.den (.flow .locallyExponentiallyStable) ∧
      lowDamping ∈ family.den (.flow .unstable)) := by
  have hK : lowDamping.K = 1 / 2 := lossyWitness_K _ _
  refine lossy_stable_full_unstable_of_violation lowDamping
    (lossyWitness_physical (by norm_num) (by norm_num)) (lossyWitness_balanced _ _)
    (by rw [hK]; norm_num) (by rw [hK]; norm_num [lowDamping, lossyWitness]) ?_
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
  rw [lowDamping, lossyWitness_Q]
  norm_num [coeff4, coeff3, coeff2, coeff1, coeff0, VSM.coeff1, VSM.coeff0,
    Criteria.quinticHurwitzDet4, Criteria.quinticHurwitzDet3, Criteria.quinticHurwitzDet2,
    Network.ρ, Network.σ, Network.X, lossyWitness]

/-- **Boundary witness above the boundary**: at `D = 1`, `ω_c = 1` the full model is locally
exponentially stable (`Δ₁, …, Δ₅ = 4, 22, 104, 61, 61`). -/
@[tmio TM, powerlib_domain] theorem highDamping_stable :
    connection% (highDamping ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold TMIO.Statement
  refine mem_den_locallyExponentiallyStable highDamping
    (lossyWitness_physical (by norm_num) (by norm_num)) (lossyWitness_balanced 1 1) ?_
  rw [Model.Routh, highDamping, lossyWitness_Q]
  norm_num [coeff4, coeff3, coeff2, coeff1, coeff0, VSM.coeff1, VSM.coeff0, Criteria.QuinticRouth,
    Criteria.quinticHurwitzDet5, Criteria.quinticHurwitzDet4, Criteria.quinticHurwitzDet3,
    Criteria.quinticHurwitzDet2, Network.ρ, Network.σ, Network.X, lossyWitness]

end VSMLPF

end powerlib.GFM.Line
