import dependencies.Mathlib
import dependencies.LeanForControl
import theorem.Attributes
import theorem.Dynamics.VariationOfConstants
import theorem.LinearAlgebra.LyapunovODE

/-! # Periodic linear time-varying systems: transition and monodromy matrices

The transition matrix of a bounded linear time-varying system (LeanForControl's Peano–Baker
state-transition matrix), its monodromy matrix for a periodic state matrix, and the independence
of the Floquet multipliers from the initial time.

Scope.
* The linear time-varying system `ẋ = A(t) x` with a continuous real state matrix
  `A : ℝ → Matrix X X ℝ` that is uniformly bounded, `‖A t‖ ≤ M` (operator `L∞` norm,
  `Matrix.Norms.Operator`; vectors carry the sup norm). Every `T`-periodic continuous `A`, like
  every continuous periodic function into a normed group, is uniformly bounded
  (`exists_bound_of_periodic`; uniformly for a parameter in a compact interval:
  `exists_bound_of_periodic_param`).
* No model family; every statement is generic in the state matrix `A`.
* One transition matrix. `transition A t s` is an abbreviation of LeanForControl's Peano–Baker
  state-transition matrix `LinearSystems.stateTransitionMatrix A t s`
  (`LinearSystems/Solutions/CtsLTV.lean`, imported through `dependencies/LeanForControl.lean`),
  the matrix of the variation-of-constants formula of
  `theorem/Dynamics/VariationOfConstants.lean`. Its upstream laws (continuous `A`, a bound on the
  segment, implied by `‖A t‖ ≤ M`) apply to `transition` directly: `Φ(s, s) = I`
  (`LinearSystems.stateTransitionMatrix_self`), `Φ(t, s) Φ(s, τ) = Φ(t, τ)` for `s` between `τ`
  and `t` (`LinearSystems.stateTransitionMatrix_comp`), and `∂_t Φ(t, s) = A(t) Φ(t, s)` on all
  of `ℝ` (`Dynamics.stm_hasDerivAt`). The statements below use forward times `t ≥ s`.

Source: work-sync theory/T-harmonic-linearization.md §1.6 (monodromy `Φ(T, 0)`, multipliers);
projects/basin-guard/notes/concepts/guard-object.md §1, §5; projects/vsc-parametric-oscillation/
references/gfm-driven-gfl-parametric-resonance/notes/concepts/coupled-parametric-resonance.md §2
(`Φ' = J Φ`, `Φ(0) = I`).

Results.
* `transition_unique`, `trajectory_eq` — every forward matrix or vector solution is
  `Φ(t, s) C`, resp. `Φ(t, s) x(s)` (upstream uniqueness `stateTransitionMatrix_mul_unique`,
  `stateTransitionMatrix_mulVec_unique` on `[s, t]`).
* `transition_frame` — change of frame: `Ψ' + Ψ F = A Ψ` on `[0, T]` and `Ψ(0) = I` give
  `Φ_A(T, 0) = Ψ(T) Φ_F(T, 0)`.
* `norm_transition_le` — `‖Φ(t, s)‖ ≤ ‖I‖ e^{M (t - s)}` (Peano–Baker term bounds).
* `transition_add_period` — `Φ(t + T, s + T) = Φ(t, s)` for a `T`-periodic `A` (any real
  period); `transition_add_period_of_periodic` — the same for continuous `A`, `T > 0`, with the
  bound discharged by periodicity.
* `monodromy`, `transition_add_nat_mul_period`, `monodromy_add_int_mul` —
  `monodromy A T s = Φ(s + T, s)`; `Φ(s + nT, s) = M_s^n`; `M_{s + kT} = M_s`.
* `charpoly_monodromy`, `spectrum_monodromy` — the characteristic polynomial and the complex
  spectrum (Floquet multipliers) of `M_s` do not depend on the initial time `s`
  (`M_0 = Q P`, `M_s = P Q` with `P = Φ(s, 0)`, `Q = Φ(T, s)`).
* `hasDerivAt_transition_right` — the adjoint equation `∂_s Φ(t, s) = −Φ(t, s) A(s)`;
  `continuous_transition_right`, `hasDerivAt_transition_right_mulVec`,
  `contDiff_transition_right_mulVec`, `contDiff_transition_right_mul_apply` (the noise kernel
  `s ↦ Φ(t, s) B` is `C¹`); from the fundamental-matrix laws of
  `theorem/LinearAlgebra/LyapunovODE.lean`.
* `transition_preserves`, `map_preserves`, `monodromy_preserves` — a Hamiltonian `A(t)`
  (`A(t)ᵀ J + J A(t) = 0`) gives `Φ(t, s)ᵀ J Φ(t, s) = J`; complexified, `Φᴴ (κJ) Φ = κJ` for
  every `κ ∈ ℂ`, in particular the Krein form `−jJ` for the monodromy.
-/

noncomputable section
namespace powerlib.Periodic

open Set Matrix Function
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The linear matrix field `Y ↦ A(t) Y`. -/
def matField (A : ℝ → Matrix X X ℝ) (t : ℝ) (Y : Matrix X X ℝ) : Matrix X X ℝ := A t * Y

/-- The linear vector field `x ↦ A(t) x`. -/
def vecField (A : ℝ → Matrix X X ℝ) (t : ℝ) (x : X → ℝ) : X → ℝ := A t *ᵥ x

/-- State-transition matrix `Φ(t, s)` of `ẋ = A(t) x`: LeanForControl's Peano–Baker series. -/
abbrev transition (A : ℝ → Matrix X X ℝ) (t s : ℝ) : Matrix X X ℝ :=
  LinearSystems.stateTransitionMatrix A t s

/-- One-period (monodromy) matrix from the initial time `s`. -/
def monodromy (A : ℝ → Matrix X X ℝ) (T s : ℝ) : Matrix X X ℝ := transition A (s + T) s

variable {A : ℝ → Matrix X X ℝ} {M : ℝ}

/-! ## Bounds -/

@[tmio T, powerlib_foundation] theorem vecField_lipschitz (hM : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    LipschitzWith (Real.toNNReal M) (vecField A t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, vecField, vecField, ← Matrix.mulVec_sub, Real.coe_toNNReal']
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right ((hM t).trans (le_max_left _ _)) (norm_nonneg _))

/-- A continuous periodic function (period `T > 0`) into a normed group, for instance a state
matrix, is uniformly bounded (Mathlib's `Function.Periodic.isBounded_of_continuous`). -/
@[tmio T, powerlib_foundation] theorem exists_bound_of_periodic {E : Type*}
    [SeminormedAddCommGroup E] {f : ℝ → E} {T : ℝ} (hf : Continuous f) (hP : Periodic f T)
    (hT : 0 < T) : ∃ M, ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hP.isBounded_of_continuous hT.ne' hf)
  exact ⟨M, fun t => hM _ (mem_range_self t)⟩

/-- A continuous function of a parameter and of time, `T`-periodic in time (`T > 0`), is bounded
uniformly for the parameter in a compact interval `[a, b]`. -/
@[tmio T, powerlib_foundation] theorem exists_bound_of_periodic_param {E : Type*}
    [SeminormedAddCommGroup E] {f : ℝ → ℝ → E} {T : ℝ} (a b : ℝ)
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (hP : ∀ ε t, f ε (t + T) = f ε t)
    (hT : 0 < T) : ∃ K, ∀ ε ∈ Icc a b, ∀ t, ‖f ε t‖ ≤ K := by
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := (0 : ℝ))
    (b := T))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨K, fun ε hε t => ?_⟩
  obtain ⟨s, hs, hts⟩ := Function.Periodic.exists_mem_Ico₀ (f := f ε) (hP ε) hT t
  rw [hts]
  exact hK (ε, s) ⟨hε, Ico_subset_Icc_self hs⟩

/-! ## Uniqueness and growth -/

/-- Every forward matrix solution of `Ẏ = A(t) Y` with `Y(s) = C` is `Φ(t, s) C`. -/
@[tmio T, powerlib_foundation] theorem transition_unique (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {s : ℝ} {Y : ℝ → Matrix X X ℝ} (hY : IsIntegralCurveOn Y (matField A) (Ici s)) :
    ∀ t, s ≤ t → Y t = transition A t s * Y s := by
  intro t hst
  have hYs : IsIntegralCurveOn Y (matField A) (uIcc s t) :=
    hY.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Ici_self)
  exact LinearSystems.stateTransitionMatrix_mul_unique hA (fun r _ => hM r) (Y s)
    (hYs.isIntegralSolution (hA.continuousOn.mul hYs.continuousOn)) hYs.continuousOn t
    right_mem_uIcc

/-- Change of frame (gauge transformation): if `Ψ` is differentiable on `[0, T]` with
`Ψ' + Ψ F = A Ψ` there and `Ψ(0) = I`, then `Φ_A(T, 0) = Ψ(T) Φ_F(T, 0)` (`Ψ Φ_F(·, 0)` solves
`Ẏ = A Y`, uniqueness on `[0, T]`). -/
@[tmio T, powerlib_foundation] theorem transition_frame {F Ψ Ψ' : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T)
    (hΨ : ∀ t ∈ Icc 0 T, HasDerivAt Ψ (Ψ' t) t)
    (hframe : ∀ t ∈ Icc 0 T, Ψ' t + Ψ t * F t = A t * Ψ t) (h0 : Ψ 0 = 1) :
    transition A T 0 = Ψ T * transition F T 0 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  have hY : IsIntegralCurveOn (fun t => Ψ t * transition F t 0) (matField A) (uIcc 0 T) := by
    intro r hr
    rw [uIcc_of_le hT] at hr
    refine (((hΨ r hr).mul (Dynamics.stm_hasDerivAt hF r 0)).congr_deriv ?_).hasDerivWithinAt
    rw [matField, ← Matrix.mul_assoc, ← Matrix.add_mul, hframe r hr, Matrix.mul_assoc]
  have hu := LinearSystems.stateTransitionMatrix_mul_unique hA (M := B)
    (fun r hr => by rw [uIcc_of_le hT] at hr; exact hB r hr) _
    (hY.isIntegralSolution (hA.continuousOn.mul hY.continuousOn)) hY.continuousOn T
    right_mem_uIcc
  simpa [h0, LinearSystems.stateTransitionMatrix_self] using hu.symm

/-- Every forward vector solution of `ẋ = A(t) x` is `x(t) = Φ(t, s) x(s)`. -/
@[tmio T, powerlib_foundation] theorem trajectory_eq (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {s : ℝ} {x : ℝ → X → ℝ} (hx : IsIntegralCurveOn x (vecField A) (Ici s)) :
    ∀ t, s ≤ t → x t = transition A t s *ᵥ x s := by
  intro t hst
  have hxs : IsIntegralCurveOn x (vecField A) (uIcc s t) :=
    hx.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Ici_self)
  exact LinearSystems.stateTransitionMatrix_mulVec_unique hA (fun r _ => hM r) (x s)
    (hxs.isIntegralSolution ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      (hA.continuousOn.prodMk hxs.continuousOn))) hxs.continuousOn t right_mem_uIcc

/-- Growth bound `‖Φ(t, s)‖ ≤ ‖I‖ e^{M (t - s)}`: the Peano–Baker terms are bounded by the
exponential series (LeanForControl `norm_peanoBakerTerm_le`). -/
@[tmio T, powerlib_foundation] theorem norm_transition_le (hM : ∀ t, ‖A t‖ ≤ M) {s t : ℝ}
    (hst : s ≤ t) :
    ‖transition A t s‖ ≤ ‖(1 : Matrix X X ℝ)‖ * Real.exp (Real.toNNReal M * (t - s)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [Real.coe_toNNReal _ hM0, ← abs_of_nonneg (sub_nonneg.2 hst), Real.exp_eq_exp_ℝ]
  exact tsum_of_norm_bounded
    ((NormedSpace.expSeries_div_hasSum_exp (M * |t - s|)).mul_left ‖(1 : Matrix X X ℝ)‖)
    fun k => (LinearSystems.norm_peanoBakerTerm_le (fun r _ => hM r) k t right_mem_uIcc).trans_eq
      (mul_div_assoc _ _ _)

/-! ## Periodicity -/

/-- `Φ(t + T, s + T) = Φ(t, s)` for a `T`-periodic state matrix (any real period `T`). -/
@[tmio T, powerlib_foundation] theorem transition_add_period (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {T : ℝ} (hP : Periodic A T) {s t : ℝ} (hst : s ≤ t) :
    transition A (t + T) (s + T) = transition A t s := by
  have hY : IsIntegralCurveOn (fun r => transition A (r + T) (s + T)) (matField A) (Ici s) :=
    fun r _ => by
      simpa only [matField, hP r] using
        ((Dynamics.stm_hasDerivAt hA (r + T) (s + T)).comp_add_const r T).hasDerivWithinAt
  simpa [LinearSystems.stateTransitionMatrix_self] using transition_unique hA hM hY t hst

/-- `Φ(t + T, s + T) = Φ(t, s)` for a continuous `T`-periodic state matrix, `T > 0` (the bound
of `transition_add_period` follows from periodicity, `exists_bound_of_periodic`). -/
@[tmio T, powerlib_foundation] theorem transition_add_period_of_periodic (hA : Continuous A)
    {T : ℝ} (hP : Periodic A T) (hT : 0 < T) (s t : ℝ) (hst : s ≤ t) :
    transition A (t + T) (s + T) = transition A t s := by
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hA hP hT
  exact transition_add_period hA hM hP hst

@[tmio T, powerlib_foundation] theorem monodromy_add_period (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {T c : ℝ} (hT : 0 ≤ T) (hP : Periodic A c) (s : ℝ) :
    monodromy A T (s + c) = monodromy A T s := by
  rw [monodromy, monodromy, show s + c + T = s + T + c by ring]
  exact transition_add_period hA hM hP (by linarith)

@[tmio T, powerlib_foundation] theorem monodromy_add_int_mul (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) (hP : Periodic A T) (s : ℝ) (k : ℤ) :
    monodromy A T (s + k * T) = monodromy A T s :=
  monodromy_add_period hA hM hT (hP.int_mul k) s

/-- `Φ(s + n T, s) = (monodromy A T s)^n`. -/
@[tmio T, powerlib_foundation] theorem transition_add_nat_mul_period (hA : Continuous A)
    (hM : ∀ t, ‖A t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) (hP : Periodic A T) (s : ℝ) (n : ℕ) :
    transition A (s + n * T) s = monodromy A T s ^ n := by
  induction n with
  | zero => simp [LinearSystems.stateTransitionMatrix_self]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n * T := mul_nonneg (Nat.cast_nonneg n) hT
    have hshift : transition A (s + T + n * T) (s + n * T) = transition A (s + T) s :=
      transition_add_period hA hM (hP.nat_mul n) (by linarith)
    rw [pow_succ', ← ih, monodromy, ← hshift,
      show s + ((n + 1 : ℕ) : ℝ) * T = s + T + n * T by push_cast; ring]
    exact (LinearSystems.stateTransitionMatrix_comp hA (fun r _ => hM r)
      (mem_uIcc_of_le (by linarith) (by linarith))).symm

/-- On `[0, T]`: `M_0 = Q P` and `M_s = P Q` with `P = Φ(s, 0)`, `Q = Φ(T, s)`. -/
@[tmio T, powerlib_foundation] theorem monodromy_eq_mul_swap (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {T : ℝ} (hP : Periodic A T) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    monodromy A T 0 = transition A T s * transition A s 0 ∧
      monodromy A T s = transition A s 0 * transition A T s := by
  constructor
  · rw [monodromy, zero_add]
    exact (LinearSystems.stateTransitionMatrix_comp hA (fun r _ => hM r)
      (mem_uIcc_of_le hs0 hsT)).symm
  · have hshift : transition A (s + T) (0 + T) = transition A s 0 :=
      transition_add_period hA hM hP hs0
    rw [zero_add] at hshift
    rw [monodromy, ← hshift]
    exact (LinearSystems.stateTransitionMatrix_comp hA (fun r _ => hM r)
      (mem_uIcc_of_le hsT (by linarith))).symm

/-- The characteristic polynomial of the monodromy matrix does not depend on the initial
time. -/
@[tmio T, powerlib_foundation] theorem charpoly_monodromy (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) (hP : Periodic A T) (s : ℝ) :
    (monodromy A T s).charpoly = (monodromy A T 0).charpoly := by
  rcases hT.eq_or_lt with hT0 | hTpos
  · subst hT0
    simp [monodromy, LinearSystems.stateTransitionMatrix_self]
  · set k : ℤ := ⌊s / T⌋
    set s' : ℝ := s - k * T
    have hs'0 : 0 ≤ s' := by
      have := Int.floor_le (s / T)
      have h2 : (k : ℝ) * T ≤ s := by
        calc (k : ℝ) * T ≤ s / T * T := mul_le_mul_of_nonneg_right this hTpos.le
          _ = s := by field_simp
      simp only [s']; linarith
    have hs'T : s' ≤ T := by
      have := Int.lt_floor_add_one (s / T)
      have h2 : s < ((k : ℝ) + 1) * T := by
        calc s = s / T * T := by field_simp
          _ < ((k : ℝ) + 1) * T := mul_lt_mul_of_pos_right this hTpos
      simp only [s']; nlinarith
    have hred : monodromy A T s = monodromy A T s' := by
      have := monodromy_add_int_mul hA hM hT hP s' k
      rwa [show s' + k * T = s by simp [s']] at this
    obtain ⟨h0, hs⟩ := monodromy_eq_mul_swap hA hM hP hs'0 hs'T
    rw [hred, hs, h0, Matrix.charpoly_mul_comm]

/-- The Floquet multipliers (complex spectrum of the complexified monodromy matrix) do not
depend on the initial time. -/
@[tmio T, powerlib_foundation] theorem spectrum_monodromy (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) (hP : Periodic A T) (s : ℝ) :
    spectrum ℂ ((monodromy A T s).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_map, Matrix.charpoly_map, charpoly_monodromy hA hM hT hP s]

/-! ## Form preservation -/

/-- **Form preservation.** If every `A(t)` is Hamiltonian for the real form `J`
(`A(t)ᵀ J + J A(t) = 0`), the state-transition matrix preserves it: `Φ(t, s)ᵀ J Φ(t, s) = J`
(`d/dt (Φᵀ J Φ) = Φᵀ (Aᵀ J + J A) Φ = 0`). -/
@[tmio T, powerlib_foundation] theorem transition_preserves (hA : Continuous A)
    {J : Matrix X X ℝ} (hH : ∀ t, (A t)ᵀ * J + J * A t = 0) (t s : ℝ) :
    (transition A t s)ᵀ * J * transition A t s = J := by
  set L : Matrix X X ℝ →L[ℝ] Matrix X X ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv X X ℝ ℝ).toLinearMap with hL
  set f : ℝ → Matrix X X ℝ := fun z => (transition A z s)ᵀ * J * transition A z s with hf
  have hd : ∀ z, HasDerivAt f 0 z := by
    intro z
    have h1 := Dynamics.stm_hasDerivAt hA z s
    have h2 : HasDerivAt (fun w => (transition A w s)ᵀ) ((A z * transition A z s)ᵀ) z :=
      L.hasFDerivAt.comp_hasDerivAt z h1
    have h3 : HasDerivAt f ((A z * transition A z s)ᵀ * J * transition A z s +
        (transition A z s)ᵀ * J * (A z * transition A z s)) z :=
      (h2.mul_const J).mul h1
    refine h3.congr_deriv ?_
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_add, ← Matrix.mul_assoc (A z)ᵀ, ← Matrix.mul_assoc J, ← Matrix.add_mul, hH,
      Matrix.zero_mul, Matrix.mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) t s
  simp only [hf] at hc
  rw [hc]
  simp [transition, LinearSystems.stateTransitionMatrix_self]

omit [DecidableEq X] in
/-- A real `Φ` preserving the real form `J` (`Φᵀ J Φ = J`), complexified, preserves every complex
multiple `κJ`: `Φᴴ (κJ) Φ = κJ` (the Krein form `−jJ` is `κ = −j`). -/
@[tmio T, powerlib_foundation] theorem map_preserves {Φ J : Matrix X X ℝ} (h : Φᵀ * J * Φ = J)
    (κ : ℂ) :
    (Φ.map (algebraMap ℝ ℂ))ᴴ * (κ • J.map (algebraMap ℝ ℂ)) * Φ.map (algebraMap ℝ ℂ) =
      κ • J.map (algebraMap ℝ ℂ) := by
  have e : (Φ.map (algebraMap ℝ ℂ))ᴴ = Φᵀ.map (algebraMap ℝ ℂ) := by
    ext i j; simp [conjTranspose_apply]
  rw [e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, h]

/-- The complexified monodromy of a real Hamiltonian system preserves `G = −jJ`. -/
@[tmio T, powerlib_foundation] theorem monodromy_preserves (hA : Continuous A) {J : Matrix X X ℝ}
    (hH : ∀ t, (A t)ᵀ * J + J * A t = 0) (T : ℝ) :
    ((monodromy A T 0).map (algebraMap ℝ ℂ))ᴴ * ((-Complex.I) • J.map (algebraMap ℝ ℂ)) *
        (monodromy A T 0).map (algebraMap ℝ ℂ) = (-Complex.I) • J.map (algebraMap ℝ ℂ) :=
  map_preserves (transition_preserves hA hH (0 + T) 0) _

/-! ## The transition matrix in its second argument -/

/-- **The adjoint equation**: `∂_s Φ(t, s) = −Φ(t, s) A(s)` at every `s`, for continuous `A`
(`LinearAlgebra.hasDerivAt_fund_snd` for the Peano–Baker matrix). -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_transition_right (hA : Continuous A)
    (t s : ℝ) :
    HasDerivAt (fun z => transition A t z) (-(transition A t s * A s)) s :=
  LinearAlgebra.hasDerivAt_fund_snd hA (Dynamics.stm_hasDerivAt hA)
    LinearSystems.stateTransitionMatrix_self t s

/-- `s ↦ Φ(t, s)` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_transition_right (hA : Continuous A) (t : ℝ) :
    Continuous fun z => transition A t z :=
  LinearAlgebra.fund_continuous_snd hA (Dynamics.stm_hasDerivAt hA)
    LinearSystems.stateTransitionMatrix_self t

/-- `∂_s (Φ(t, s) v) = −Φ(t, s) A(s) v`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_transition_right_mulVec (hA : Continuous A)
    (t : ℝ) (v : X → ℝ) (s : ℝ) :
    HasDerivAt (fun z => transition A t z *ᵥ v) (-((transition A t s * A s) *ᵥ v)) s := by
  set L : Matrix X X ℝ →L[ℝ] (X → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip v) with hL
  have hL_apply : ∀ N : Matrix X X ℝ, L N = N *ᵥ v := fun N => rfl
  have h := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_transition_right hA t s)
  convert h using 1
  · funext q
    exact (hL_apply _).symm
  · exact (Matrix.neg_mulVec _ _).symm

/-- The noise kernel `s ↦ Φ(t, s) v` is `C¹`. -/
@[tmio T, powerlib_foundation] theorem contDiff_transition_right_mulVec (hA : Continuous A)
    (t : ℝ) (v : X → ℝ) : ContDiff ℝ 1 fun z => transition A t z *ᵥ v := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_transition_right_mulVec hA t v s).differentiableAt, ?_⟩
  have hd : deriv (fun z => transition A t z *ᵥ v) = fun s => -((transition A t s * A s) *ᵥ v) :=
    funext fun s => (hasDerivAt_transition_right_mulVec hA t v s).deriv
  rw [hd]
  exact (((continuous_transition_right hA t).matrix_mul hA).matrix_mulVec continuous_const).neg

/-- The entries `s ↦ (Φ(t, s) B)_{ij}` of the noise kernel are `C¹`
(`LinearAlgebra.contDiff_fund_snd_mul_apply` for the Peano–Baker matrix). -/
@[tmio T, powerlib_foundation] theorem contDiff_transition_right_mul_apply {ι : Type*}
    (hA : Continuous A) (t : ℝ) (B : Matrix X ι ℝ) (i : X) (j : ι) :
    ContDiff ℝ 1 fun z => (transition A t z * B) i j :=
  LinearAlgebra.contDiff_fund_snd_mul_apply hA (Dynamics.stm_hasDerivAt hA)
    LinearSystems.stateTransitionMatrix_self t B i j

end powerlib.Periodic
