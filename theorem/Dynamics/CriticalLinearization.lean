import theorem.Flow.Certificate
import theorem.Dynamics.State
import theorem.Dynamics.Instability
import theorem.Dynamics.ConverseLinearization
import theorem.PH.Nonlinear

/-! # Linearization is inconclusive at `σ = 0`

A pair of systems with the same equilibrium and the same (zero) Jacobian whose nonlinear
stability differs: a negative result for every criterion that depends only on the Jacobian. The
pair is the case `S = 0` of the rotated cubic fields `ẋ = S x + κ ‖x‖² x` with skew `S`: one
linearization `S` (eigenvalues on the imaginary axis), stable for `κ < 0`, unstable for `κ > 0`.

Scope.
* Generic counterexample fields, no model family; all results are foundation support.
  Global asymptotic stability is `powerlib.Flow.GloballyAsymptoticallyStable`; instability and
  local exponential stability are LeanForControl's `Unstable`, `LocallyExponentiallyStable`.
* Fields on `ℝⁿ = State n`; the rotated fields take any real `n × n` matrix `S` (skew-symmetric
  `Sᵀ = −S` for the stability statements).

Source: work-sync `theory/T-small-signal-stability.md` §1.6: "`σ_i = 0` 是临界情形——线性分析
不结论"; the rotated pairs are the flow examples of `theorem/Periodic/CriticalMultiplier.lean`
(critical Floquet multipliers: an equilibrium with linearization `S` read as a periodic solution).

Results.
* `cubicField c x = (c ‖x‖²) x` on `ℝⁿ` (`n ≥ 1`); for `n = 1` this is `ẋ = c x³`. Both fields
  are `C¹`, vanish at `0`, and have Jacobian `0` at `0` (every eigenvalue has real part `0`):
  `cubicField_zero`, `cubicField_contDiff`, `cubicField_jacobian`; `cubic_neg_strictLyapunov`
  (`‖x‖²` is a strict global Lyapunov function for `c = −1`).
* Rotated cubic fields: `rotCubicField S κ x = S x + κ ‖x‖² x`, `contDiff_rotCubicField` (`C^k`
  for every `k`), `hasFDerivAt_rotCubicField` (the linearization at `0` is `S` whatever `κ`),
  `rotCubicField_zero` (`S = 0` is `cubicField κ`), `inner_op_self_of_skew`,
  `lie_norm_sq_rotCubicField` (`d‖x‖²/dt = 2κ‖x‖⁴` for skew `S`),
  `rotCubic_globallyAsymptoticallyStable` (`Sᵀ = −S`, `κ < 0`; strict Lyapunov function `‖x‖²`),
  `rotCubic_unstable` (`κ > 0`; Chetaev function `‖x‖²`),
  `rotCubic_not_locallyExponentiallyStable` (`S` not Hurwitz).
* `c = −1`: the origin is globally asymptotically stable (`cubic_neg_globallyAsymptoticallyStable`);
  `c = +1`: the origin is unstable (`cubic_pos_unstable`); both are the case `S = 0` of the
  rotated laws.
* `linearization_inconclusive` packages both: no criterion that depends only on the Jacobian
  at the equilibrium can decide stability when the spectrum lies on the imaginary axis.
-/

noncomputable section
namespace powerlib.Dynamics
open powerlib.Dynamics (State)
open Filter Topology
open scoped RealInnerProductSpace Matrix

variable {n : ℕ}

/-- `ẋ = c ‖x‖² x`. -/
def cubicField (c : ℝ) (x : State n) : State n := (c * ‖x‖ ^ 2) • x

@[tmio T, powerlib_foundation] theorem cubicField_zero (c : ℝ) : cubicField c (0 : State n) = 0 := by
  simp [cubicField]

@[tmio T, powerlib_foundation] theorem cubicField_contDiff (c : ℝ) : ContDiff ℝ 1 (cubicField (n := n) c) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).smul contDiff_id

/-- The Jacobian at the origin is the zero matrix. -/
@[tmio T, powerlib_foundation] theorem cubicField_jacobian (c : ℝ) :
    fderiv ℝ (cubicField (n := n) c) 0 = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) 0 := by
  have hg : HasFDerivAt (fun x : State n => c * ‖x‖ ^ 2)
      (fderiv ℝ (fun x : State n => c * ‖x‖ ^ 2) 0) 0 :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ) :
      ContDiff ℝ 1 (fun x : State n => c * ‖x‖ ^ 2)).differentiable one_ne_zero 0).hasFDerivAt
  have h := hg.smul (hasFDerivAt_id (0 : State n))
  rw [map_zero]
  have h0 : HasFDerivAt (cubicField (n := n) c) (0 : State n →L[ℝ] State n) 0 := by
    have hfun : cubicField (n := n) c = fun y => (c * ‖y‖ ^ 2) • id y := rfl
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v
    simp
  exact h0.fderiv

/-- `‖x‖²` is a strict global Lyapunov function for `ẋ = −‖x‖² x`. -/
@[tmio T, powerlib_foundation] theorem cubic_neg_strictLyapunov :
    _root_.IsStrictLyapunovFunction (cubicField (n := n) (-1)) (fun x => ‖x‖ ^ 2) 0 :=
  Flow.isStrictLyapunovFunction_norm_sq (cubicField_zero _) fun x hx => by
    rw [cubicField, inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith [pow_pos this 4]

/-! ## Rotated cubic fields: one linearization `S`, opposite fates -/

/-- `ẋ = S x + κ ‖x‖² x`: the linear part `S` plus the cubic field `cubicField κ`. With a
skew-symmetric `S` the linear part rotates and the cubic part alone moves `‖x‖`. -/
def rotCubicField (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (x : State n) : State n :=
  Linear.op S x + cubicField κ x

/-- The field is smooth (indeed `C^k` for every `k`, a polynomial). -/
@[tmio T, powerlib_foundation] theorem contDiff_rotCubicField (S : Matrix (Fin n) (Fin n) ℝ)
    (κ : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (rotCubicField S κ) :=
  (Linear.op S).contDiff.add ((contDiff_const.mul (contDiff_norm_sq ℝ)).smul contDiff_id)

/-- With `S = 0` the rotated field is the cubic field. -/
@[tmio T, powerlib_foundation] theorem rotCubicField_zero (κ : ℝ) :
    rotCubicField (0 : Matrix (Fin n) (Fin n) ℝ) κ = cubicField κ := by
  funext x
  simp [rotCubicField]

/-- The linearization at the equilibrium `0` is `S`, whatever the cubic coefficient `κ`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_rotCubicField (S : Matrix (Fin n) (Fin n) ℝ)
    (κ : ℝ) : HasFDerivAt (rotCubicField S κ) (Linear.op S) 0 := by
  have h1 : HasFDerivAt (cubicField (n := n) κ) (0 : State n →L[ℝ] State n) 0 := by
    have hd := ((cubicField_contDiff (n := n) κ).differentiable one_ne_zero 0).hasFDerivAt
    rwa [cubicField_jacobian, map_zero] at hd
  have h := (Linear.op S).hasFDerivAt.add h1
  rw [add_zero] at h
  exact h

/-- A skew-symmetric matrix does no work: `⟪x, S x⟫ = 0` for `Sᵀ = −S`
(`PH.dotProduct_mulVec_self_eq_zero_of_skew` read through `Linear.op`). -/
@[tmio T, powerlib_foundation] theorem inner_op_self_of_skew {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = -S) (x : State n) : ⟪x, Linear.op S x⟫ = 0 := by
  rw [Linear.op, Matrix.inner_toEuclideanCLM]
  exact PH.dotProduct_mulVec_self_eq_zero_of_skew hS x.ofLp

/-- Along `ẋ = S x + κ ‖x‖² x` with skew `S`, `d‖x‖²/dt = 2κ ‖x‖⁴`. -/
@[tmio T, powerlib_foundation] theorem lie_norm_sq_rotCubicField {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = -S) (κ : ℝ) (x : State n) :
    fderiv ℝ (fun y : State n => ‖y‖ ^ 2) x (rotCubicField S κ x) = 2 * κ * ‖x‖ ^ 4 := by
  rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  simp [rotCubicField, cubicField, inner_add_right, inner_smul_right, inner_op_self_of_skew hS]
  ring

/-- **Stable member: `κ < 0`.** With skew `S` the origin of `ẋ = S x + κ ‖x‖² x` is globally
asymptotically stable (strict Lyapunov function `‖x‖²`, the one of `cubic_neg_strictLyapunov`). -/
@[tmio T, powerlib_foundation] theorem rotCubic_globallyAsymptoticallyStable
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = -S) {κ : ℝ} (hκ : κ < 0) (hn : 0 < n) :
    Flow.GloballyAsymptoticallyStable (rotCubicField S κ) 0 := by
  have hL := cubic_neg_strictLyapunov (n := n)
  refine Flow.globallyAsymptoticallyStable_of_strictLyapunov hn (contDiff_rotCubicField S κ)
    ⟨hL.hcont, hL.hV_c1, hL.hzero, hL.hpos, ?_, fun x hx => ?_, hL.hbounded_sublevel⟩
  · simp [rotCubicField, cubicField]
  · rw [lie_norm_sq_rotCubicField hS]
    have := pow_pos (norm_pos_iff.mpr hx) 4
    nlinarith

/-- **Unstable member: `κ > 0`.** With skew `S` the origin of `ẋ = S x + κ ‖x‖² x` is unstable
(Chetaev function `‖x‖²`, `unstable_of_eventually_chetaev`). -/
@[tmio T, powerlib_foundation] theorem rotCubic_unstable {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = -S) {κ : ℝ} (hκ : 0 < κ) (hn : 0 < n) : Unstable (rotCubicField S κ) 0 := by
  refine unstable_of_eventually_chetaev hn (contDiff_rotCubicField S κ)
    (contDiff_norm_sq ℝ) (by simp) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    exact pow_pos (norm_pos_iff.mpr hx) 2
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [lie_norm_sq_rotCubicField hS]
    have := pow_pos (norm_pos_iff.mpr hx) 4
    positivity

/-- **Never exponentially stable.** If the linear part `S` is not Hurwitz (for skew `S`, always),
the origin of `ẋ = S x + κ ‖x‖² x` is not locally exponentially stable, for every `κ`
(converse linearization, `isHurwitz_of_locallyExponentiallyStable`). -/
@[tmio T, powerlib_foundation] theorem rotCubic_not_locallyExponentiallyStable
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : ¬ LinearSystems.IsHurwitz S) (κ : ℝ) :
    ¬ LocallyExponentiallyStable (rotCubicField S κ) 0 := fun h =>
  hS (isHurwitz_of_locallyExponentiallyStable S (contDiff_rotCubicField S κ)
    (hasFDerivAt_rotCubicField S κ).fderiv h)

/-! ## The zero-Jacobian pair (`S = 0`) -/

/-- `ẋ = −‖x‖² x` (for `n = 1`, `ẋ = −x³`): the origin is globally asymptotically stable
(`rotCubic_globallyAsymptoticallyStable` at `S = 0`). -/
@[tmio T, powerlib_foundation] theorem cubic_neg_globallyAsymptoticallyStable (hn : 0 < n) :
    Flow.GloballyAsymptoticallyStable (cubicField (n := n) (-1)) 0 := by
  rw [← rotCubicField_zero]
  exact rotCubic_globallyAsymptoticallyStable (by simp) (by norm_num) hn

/-- `ẋ = ‖x‖² x` (for `n = 1`, `ẋ = x³`): the origin is unstable (`rotCubic_unstable` at
`S = 0`). -/
@[tmio T, powerlib_foundation] theorem cubic_pos_unstable (hn : 0 < n) :
    Unstable (cubicField (n := n) 1) 0 := by
  rw [← rotCubicField_zero]
  exact rotCubic_unstable (by simp) one_pos hn

/-- Two `C¹` systems with the same equilibrium and the same Jacobian (the zero matrix, all
eigenvalues with zero real part), one globally asymptotically stable and one unstable. -/
@[tmio T, powerlib_foundation] theorem linearization_inconclusive (hn : 0 < n) :
    ∃ f g : State n → State n, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ f 0 = 0 ∧ g 0 = 0 ∧
      fderiv ℝ f 0 = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) 0 ∧
      fderiv ℝ g 0 = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) 0 ∧
      Flow.GloballyAsymptoticallyStable f 0 ∧ Unstable g 0 :=
  ⟨cubicField (-1), cubicField 1, cubicField_contDiff _, cubicField_contDiff _,
    cubicField_zero _, cubicField_zero _, cubicField_jacobian _, cubicField_jacobian _,
    cubic_neg_globallyAsymptoticallyStable hn, cubic_pos_unstable hn⟩

end powerlib.Dynamics
