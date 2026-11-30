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

end VSMLPF

end powerlib.GFM.Line
