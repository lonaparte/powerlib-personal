import theorem.ParametricResonance.CombinationAveraging
import theorem.ParametricResonance.StableHurwitz
import theorem.ParametricResonance.NetworkOscillator

/-! # Detuned combination resonance at Floquet level, eigen-data and the unstable mode

`CombinationAveraging` proves the combination-resonance slow flow at Floquet level with the pump
exactly resonant, `ω = α₁ − α₂`, and with the modal coordinates `P`, `Q` as hypotheses. This file
removes both restrictions, proves that the unstable Floquet eigenvector converges, and applies the
result to the paper's network.
* **Pump-frequency offset.** For `ω_p = ω + εa` the time scaling `t = (ω/ω_p) s` maps the system
  pumped at `ω_p`, over its period `2π/ω_p`, to the system pumped at `ω`, over `2π/ω`, with `A₀'`
  replaced by `A₀' − (a/ω) A₀` and an `O(ε²)` remainder. The monodromy matrices are equal
  (`monodromy_detuned`). In the slow flow the offset adds `a` to the detuning, `Δ ↦ Δ + a`, and
  leaves `σ_l`, `σ_m` unchanged (`detuned_slow`).
* **Modal coordinates from the eigen-data.** `modal_of_eig` builds `P`, `Q`, `A_s` from the
  critical right eigenvectors (`r_l`, `r̄_m` for the sum resonance), the left eigenvectors and a
  real basis of the invariant complement.
* **The unstable mode.** For a simple unstable root of the slow flow with eigenvector `(α, β)`, the
  normalized unstable Floquet eigenvector is within `C√ε` of the line of `α r_l + β r̄_m`.
* **The paper.** For the network oscillator this gives the paper's Theorem 1 at Floquet level
  (the direction `|a| < a_lm` ⇒ unstable) and its Appendix C. The converse direction is
  `KreinGroups.paper_thm1_stable`.

Model boundary.
* **System.** `ẋ = (A₀ + ε(A₀' + Re{A₁ e^{j(ω + εa)t}}) + ε²R_ε(t))x` (`BlockAveraging.physJ`):
  `A₀` real with critical pairs `±jα₁`, `±jα₂` exactly resonant with `ω = α₁ − α₂ > 0`, `c ≠ c̄`;
  `R_ε` continuous and bounded for `ε ∈ (0, ε₁]`; the offset `a` fixed while `ε → 0`. The
  eigenvalues `jα_i` are geometrically simple wherever eigen-data are used.
* **Non-critical part.**
  * Stability (`detuned_stable`, `detuned_tip_stable`, `eig_detuned_stable`) needs it stable at
    `ε = 0`: `ρ(e^{TA_s}) < 1`, in eigen-data every other eigenvalue of `A₀` in `Re μ < 0`.
  * Instability (`detuned_unstable`, `eig_detuned_unstable`, `paper_*`) needs only the
    non-resonance `c ∉ σ(e^{TA_s})`, in eigen-data `e^{μT} ≠ c` for every other eigenvalue `μ` of
    `A₀`. Undamped further modes are allowed.
* **Damped paper network, stability: proved in `KreinGroupsDamped`.** In the source (§3,
  `prop:slow`) and in the paper the damping is `O(ε)` and enters `A₀'`. Every eigenvalue `±jΩ_k`
  of `A₀ = stateMatrix L 0` is then on the imaginary axis, so for `n > 2` nodes
  `ρ(e^{TA_s}) = 1` and the stability theorems of this file do not apply (for `n = 2` the block
  `A_s` is empty and they do). The multi-cluster step (the `2n` critical multipliers grouped by
  their resonances, each group with its own first-order block, all blocks Hurwitz giving
  `|μ| < 1`) is `KreinGroupsDamped.detuned_classes_hurwitz`; the damped network at the sum
  resonance is `KreinGroupsDamped.paper_damped_stable` (single modes) and
  `KreinGroupsDamped.paper_cluster_stable` (clusters).
* **Undamped paper network outside the tongue: proved in `KreinGroups`.** For `|a| > a_lm` the
  undamped slow flow has the distinct roots `±(j/2)√(a² − a_lm²)` on the imaginary axis
  (`prop:tongue` (b)), and the pair `r_l`, `r̄_m` has opposite Krein signs
  (`KreinStrongStability.kreinQ_neutral`). `KreinGroups.paper_thm1_stable` proves that every
  multiplier lies on the unit circle and the powers are bounded for all small `ε`, with any
  number of further undamped modes and a non-resonance on the sums `Ω_k + Ω_k'`. The proof
  takes one invariant Riccati graph per multiplier group. On the sum pair's graph the `2 × 2`
  monodromy block preserves a nondegenerate form and has `|tr| < 2`
  (`KreinGroups.norm_trace_lt_two`), so its two eigenvalues are distinct and unimodular. At
  `|a| = a_lm` (double root `0`, a nonzero nilpotent slow flow,
  `AveragingUndecided.paper_boundary_nilpotent`) nothing is claimed: first-order data does not
  decide there (`AveragingUndecided.undecided`).
* **The unstable mode** is stated for the monodromy eigenvector `v`, the initial value of the
  Floquet solution `y(t) = Φ_ε(t, 0) v`. The time profile of §9,
  `y(t) ≈ Re{α r_l e^{j(Ω_l + Δ/2)t} + β r̄_m e^{−j(Ω_m + Δ/2)t}} e^{Re μ₊ t}`, needs in addition
  the uniform estimate `‖Φ_ε(t, 0) − e^{tA₀}‖ ≤ Cε` on `[0, T]`, which is not stated. The rate
  `√ε` comes from the `O(√ε)` residual of `CombinationAveraging.modal_unstable`. The root must be
  simple (`μ_s ≠ tr M − μ_s`); at a double root the eigenvector need not converge.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05):
* §2 Definition `def:modes` (modal coordinates from right and left eigenvectors);
* §3 Proposition `prop:slow` (the test curve `ω_p = ω₀ + aε`, the detuning `Δ`, the slow flow
  (G10));
* §4 Proposition `prop:tongue` (b), (d) (undamped tongue; tongue tip (`eq:tip`)) and Corollary
  `cor:thm1` (along `ω_p = Ω_l + Ω_m + aε`, unstable iff `|a| < a_lm`);
* §9 (不稳定模态: the unstable mode in `span{r_l, r̄_m}`) and the last row of `tab:concl` (§10).
It restates at Floquet level Chikmagalur & Bamieh, arXiv:2406.11117v1: Theorem 1 (eqs. (14),
(30)), §III-D eq. (33), Appendix A (the test curve `ω(ε) = ω₀ + aε`, eqs. (54), (79)–(82)),
Appendix C (the unstable mode) and §V (the unstable mode as an open question, Fig. 10).

Results.
* **Time scaling.** `transition_comp_mul` (`Φ_{cA(c·)}(T, 0) = Φ_A(cT, 0)`), `modReal_congr`,
  `continuous_physJ`, the remainder `detunedRem`, `physJ_detuned`, `monodromy_detuned`,
  `detunedRem_bound`.
* **Detuned slow flow and Floquet level in modal coordinates.** `detuned_slow`;
  `detuned_stable` (slow flow Hurwitz ⇒ all multipliers inside the unit circle);
  `detuned_tip_stable` (damping `σ_l, σ_m > 0`, amplitude below the tongue tip
  `Combination.tipEps`: stable for every offset `a`); `detuned_unstable` (a root `Re μ_s > 0` ⇒ a
  multiplier `|μ| > 1`).
* **The unstable mode.** `exists_near_eig` (an approximate eigenvector of a `2 × 2` matrix at a
  simple eigenvalue is near an exact one), `line_of_ne_zero`, `mulVec_sumElim_zero`,
  `eigvec_near` (the Floquet eigenvector is within `C√ε` of the line of `α P_{·,1} + β P_{·,2}`).
* **Modal coordinates from eigen-data.** `critQ_mul_critP_eq_zero`, `modal_of_eig`
  (`ForcedOrbit.exists_compl_basis`), `alpha_facts`, `simple_star`, `nonres_of_eig` (spectral
  mapping `MatrixAlgebra.exists_eigenpair_of_mem_spectrum_exp`), `hurwitz_of_eig`.
* **End-to-end in eigen-data.** `eig_detuned_stable`, `eig_detuned_unstable` (with the converging
  unstable mode).
* **The paper's network** (`NetworkOscillator.stateMatrix`, `modMatrix`, `modeVec`).
  `paper_unstable_mode` (§9 and paper Appendix C at Floquet level: the unstable eigenvector tends
  to the line of `α r_l + β r̄_m`); `paper_thm1_unstable` (paper Theorem 1: `|a| < a_lm` ⇒ Floquet
  unstable for all small `ε > 0`).
* **Generalized for this file.** In `CombinationAveraging`, `modal_unstable`,
  `combination_unstable` and `krein_sum_unstable` need only the non-resonance `c ∉ σ(e^{TA_s})`
  (`modal_diag`, `modal_resolvent_at`, `exists_bound_of_injective`, `nonres_of_spectralRadius`),
  and `sum_coeff_eq`, `diff_coeff_eq` factor the cluster coefficients. In `StableBasis`,
  `ForcedOrbit.exists_compl_basis` handles any real critical block.

Corrections.
* (i) `cor:thm1`, "不稳定当且仅当 `|a| < a_lm`": at Floquet level the direction `|a| < a_lm` ⇒
  unstable holds by averaging (`paper_thm1_unstable`). For `|a| ≥ a_lm` the undamped slow flow is
  not Hurwitz but neutral (`NetworkOscillator.sum_tongue`), so the converse needs strong
  stability. It holds for `|a| > a_lm` under a non-resonance on the sums `Ω_k + Ω_k'`
  (`KreinGroups.paper_thm1_stable`; `KreinGroups`, `Corrections.` (i), on why that hypothesis is
  needed). Nothing is claimed at `|a| = a_lm`, where first-order averaging cannot decide
  (`AveragingUndecided.paper_boundary_nilpotent`, `AveragingUndecided.undecided`).
* (ii) Hypotheses that the paper's Theorem 1 does not list: `Ω_l²`, `Ω_m²` geometrically simple
  eigenvalues of `L` (the source notes this, `cor:thm1`; `prop:cluster` removes it only for the
  slow flow), and no other frequency resonant with the cluster: `e^{μT} ≠ e^{jΩ_lT}`,
  `T = 2π/(Ω_l + Ω_m)`, for every eigenvalue `μ = ±jΩ_k` of `A₀` other than `jΩ_l`, `−jΩ_m`.
* (iii) §9 and the paper's §V open question: the unstable Floquet eigenvector converges to the
  line of `α r_l + β r̄_m`, at the rate `√ε`, for a simple root of the slow flow
  (`paper_unstable_mode`). The direction `(α, β)` is the slow-flow eigenvector, not only some
  vector of `span{r_l, r̄_m}`. `paper_unstable_mode` needs no `Pᵀ = P`; only the tongue formula
  `a_lm` does.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers, foundation). The paper's
network enters only through `NetworkOscillator.stateMatrix`, `modMatrix` and `modeVec`.
-/

noncomputable section
namespace powerlib.ParametricResonance.CombinationDetuned
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (expS physJ)
open TwoToOne (modReal)
open Combination (slowMatrix charFun)
open CombinationAveraging (modalForm)
open BlockAveraging (critP critQ)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Time scaling of a state-transition matrix: `Φ_{cA(c·)}(T, 0) = Φ_A(cT, 0)`. -/
@[tmio T, powerlib_foundation] theorem transition_comp_mul {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Periodic.transition (fun s => c • A (c * s)) T 0 = Periodic.transition A (c * T) 0 := by
  have hB : Continuous fun s => c • A (c * s) :=
    (hA.comp (continuous_const.mul continuous_id)).const_smul c
  obtain ⟨B, hBd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hB.continuousOn
  have hY : IsIntegralCurveOn (fun s => Periodic.transition A (c * s) 0)
      (Periodic.matField fun s => c • A (c * s)) (uIcc 0 T) := by
    intro r _
    have h := HasDerivAt.scomp r (Dynamics.stm_hasDerivAt hA (c * r) 0)
      ((hasDerivAt_id r).const_mul c)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [Periodic.matField, mul_one, smul_mul_assoc]
  have hu := LinearSystems.stateTransitionMatrix_mul_unique hB (M := B)
    (fun r hr => by rw [uIcc_of_le hT] at hr; exact hBd r hr) _
    (hY.isIntegralSolution (hB.continuousOn.mul hY.continuousOn)) hY.continuousOn T
    right_mem_uIcc
  simpa [LinearSystems.stateTransitionMatrix_self] using hu.symm

omit [Fintype X] [DecidableEq X] in
/-- `Re{A e^{jωt}}` depends on `ωt` only. -/
@[tmio T, powerlib_foundation] theorem modReal_congr (A : Matrix X X ℂ) {ω₁ t₁ ω₂ t₂ : ℝ}
    (h : ω₁ * t₁ = ω₂ * t₂) : modReal A ω₁ t₁ = modReal A ω₂ t₂ := by
  funext i j
  simp only [modReal, NormalForm.pumpRe, h]

/-- The `O(ε²)` remainder of the detuned system after the time scaling `t = (ω/(ω + εa)) s`:
`(a²/(ω(ω + εa))) A₀c − (a/(ω + εa))(A₀' + Re{A₁ e^{jωs}}) + (ω/(ω + εa)) R_ε(ωs/(ω + εa))`. -/
def detunedRem (A0c A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ)
    (ω a ε s : ℝ) : Matrix X X ℝ :=
  (a ^ 2 / (ω * (ω + ε * a))) • A0c - (a / (ω + ε * a)) • (A0' + modReal A1 ω s) +
    (ω / (ω + ε * a)) • Rm ε (ω / (ω + ε * a) * s)

omit [Fintype X] [DecidableEq X] in
/-- The time scaling `t = (ω/(ω + εa)) s` turns the system pumped at `ω + εa` into the system
pumped at `ω` with `A₀'` replaced by `A₀' − (a/ω) A₀c` and the remainder `detunedRem`. -/
@[tmio T, powerlib_foundation] theorem physJ_detuned (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ω a ε : ℝ} (hω : ω ≠ 0)
    (hp : ω + ε * a ≠ 0) (s : ℝ) :
    (ω / (ω + ε * a)) • physJ A0c A0' A1 Rm (ω + ε * a) ε (ω / (ω + ε * a) * s) =
      physJ A0c (A0' - (a / ω) • A0c) A1 (detunedRem A0c A0' A1 Rm ω a) ω ε s := by
  have hm : modReal A1 (ω + ε * a) (ω / (ω + ε * a) * s) = modReal A1 ω s :=
    modReal_congr A1 (by field_simp)
  simp only [physJ, detunedRem, hm]
  set M := A0' + modReal A1 ω s
  have e : A0' - (a / ω) • A0c + modReal A1 ω s = M - (a / ω) • A0c := by
    simp only [M]; abel
  rw [e]
  match_scalars <;> field_simp <;> ring

omit [Fintype X] [DecidableEq X] in
/-- The physical variational matrix is continuous in time. -/
@[tmio T, powerlib_foundation] theorem continuous_physJ (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {Rm : ℝ → ℝ → Matrix X X ℝ} (ω : ℝ) {ε : ℝ}
    (hRc : Continuous (Rm ε)) : Continuous (physJ A0c A0' A1 Rm ω ε) := by
  have h := TwoToOne.continuous_modReal A1 ω
  unfold physJ
  fun_prop

/-- **Time scaling of the detuned monodromy.** The monodromy of the system pumped at
`ω + εa` over its period `2π/(ω + εa)` equals the monodromy over `2π/ω` of the system pumped at
the exact resonance `ω`, with `A₀' − (a/ω) A₀c` and the remainder `detunedRem`: the Floquet
multipliers are unchanged by the scaling. -/
@[tmio T, powerlib_foundation] theorem monodromy_detuned (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ω a ε : ℝ} (hω : 0 < ω)
    (hp : 0 < ω + ε * a) (hRc : Continuous (Rm ε)) :
    Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε) (2 * Real.pi / (ω + ε * a)) 0 =
      Periodic.monodromy (physJ A0c (A0' - (a / ω) • A0c) A1 (detunedRem A0c A0' A1 Rm ω a) ω ε)
        (2 * Real.pi / ω) 0 := by
  have e : physJ A0c (A0' - (a / ω) • A0c) A1 (detunedRem A0c A0' A1 Rm ω a) ω ε =
      fun s => (ω / (ω + ε * a)) • physJ A0c A0' A1 Rm (ω + ε * a) ε (ω / (ω + ε * a) * s) :=
    funext fun s => (physJ_detuned A0c A0' A1 Rm hω.ne' hp.ne' s).symm
  simp only [Periodic.monodromy, zero_add]
  rw [e, transition_comp_mul (continuous_physJ A0c A0' A1 _ hRc) _ (by positivity)]
  congr 1
  field_simp

/-- The remainder `detunedRem` is continuous and uniformly bounded for small `ε`, where also
`ω + εa > 0`. -/
@[tmio T, powerlib_foundation] theorem detunedRem_bound (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {Rm : ℝ → ℝ → Matrix X X ℝ} {ω ε1 CR : ℝ} (hω : 0 < ω) (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) :
    ∃ ε2 C2, 0 < ε2 ∧ (∀ ε, 0 < ε → ε ≤ ε2 → ω / 2 ≤ ω + ε * a ∧ ε ≤ ε1) ∧
      (∀ ε, 0 < ε → ε ≤ ε2 → Continuous (detunedRem A0c A0' A1 Rm ω a ε)) ∧
      (∀ ε, 0 < ε → ε ≤ ε2 → ∀ t, ‖detunedRem A0c A0' A1 Rm ω a ε t‖ ≤ C2) := by
  obtain ⟨M1, hM1⟩ := Periodic.exists_bound_of_periodic (TwoToOne.continuous_modReal A1 ω)
    (TwoToOne.periodic_modReal A1 hω.ne') (by positivity)
  have hpos : ∀ ε, 0 < ε → ε ≤ min ε1 (ω / (2 * (|a| + 1))) → ω / 2 ≤ ω + ε * a ∧ ε ≤ ε1 := by
    intro ε hε hle
    refine ⟨?_, hle.trans (min_le_left _ _)⟩
    have h1 : ε * (2 * (|a| + 1)) ≤ ω := by
      have := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
      linarith
    have h2 : -(ε * |a|) ≤ ε * a := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le a) hε.le
    nlinarith [abs_nonneg a]
  refine ⟨min ε1 (ω / (2 * (|a| + 1))), 2 * a ^ 2 / ω ^ 2 * ‖A0c‖ +
    2 * |a| / ω * (‖A0'‖ + max M1 0) + 2 * max CR 0, lt_min hε1 (by positivity), hpos,
    fun ε hε hle => ?_, fun ε hε hle t => ?_⟩
  · have hc := hRc ε hε (hpos ε hε hle).2
    have h1 : Continuous fun s => A0' + modReal A1 ω s :=
      continuous_const.add (TwoToOne.continuous_modReal A1 ω)
    have h2 : Continuous fun s => Rm ε (ω / (ω + ε * a) * s) :=
      hc.comp (continuous_const.mul continuous_id)
    unfold detunedRem
    exact (continuous_const.sub (h1.const_smul (a / (ω + ε * a)))).add
      (h2.const_smul (ω / (ω + ε * a)))
  · obtain ⟨hp, hε1'⟩ := hpos ε hε hle
    have hp0 : 0 < ω + ε * a := by linarith
    have hM : ‖modReal A1 ω t‖ ≤ max M1 0 := (hM1 t).trans (le_max_left _ _)
    have hR : ‖Rm ε (ω / (ω + ε * a) * t)‖ ≤ max CR 0 :=
      (hRb ε hε hε1' _).trans (le_max_left _ _)
    have k1 : ‖a ^ 2 / (ω * (ω + ε * a))‖ ≤ 2 * a ^ 2 / ω ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) hω.le]
    have k2 : ‖a / (ω + ε * a)‖ ≤ 2 * |a| / ω := by
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hp0.le,
        div_le_div_iff₀ hp0 hω]
      nlinarith [abs_nonneg a]
    have k3 : ‖ω / (ω + ε * a)‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hp0]
      linarith
    unfold detunedRem
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right k1 (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul k2 ((norm_add_le _ _).trans (add_le_add le_rfl hM)) (norm_nonneg _)
        (by positivity)
    · rw [norm_smul]; exact mul_le_mul k3 hR (norm_nonneg _) (by positivity)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The detuning term `−(a/ω) A₀c` shifts the cluster entries of `Q A₀' P` by `−j(a/ω)α_i`. -/
@[tmio T, powerlib_foundation] private theorem detuned_entry
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) (A0' : Matrix X X ℝ) (a ω : ℝ)
    (i : Fin 2) :
    (Q * (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) (Sum.inl i) (Sum.inl i) =
      (Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl i) (Sum.inl i) - ((a / ω * α i : ℝ) : ℂ) * I := by
  have e : (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) =
      A0'.map (algebraMap ℝ ℂ) - ((a / ω : ℝ) : ℂ) • A0c.map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hA, Matrix.sub_apply,
    Matrix.smul_apply]
  simp [modalForm]
  ring

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The slow-flow data after the time scaling: `σ_l`, `σ_m` are unchanged and the detuning of
`A₀' − (a/ω) A₀c` is `Δ + a` (`α₁ − α₂ = ω`). -/
@[tmio T, powerlib_foundation] theorem detuned_slow
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ} (hω : ω ≠ 0)
    (hα : α 0 - α 1 = ω) (A0' : Matrix X X ℝ) (a : ℝ) :
    (∀ i, ((Q * (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) (Sum.inl i) (Sum.inl i)).re =
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl i) (Sum.inl i)).re) ∧
    ((Q * (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
        ((Q * (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im =
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
        ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im + a := by
  refine ⟨fun i => by rw [detuned_entry hA]; simp, ?_⟩
  rw [detuned_entry hA, detuned_entry hA]
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
  field_simp
  linear_combination a * hα


/-- **Detuned combination resonance, stability.** Modal coordinates of `A₀c` as in
`CombinationAveraging.combination_stable`, exactly resonant at `ω = α₁ − α₂`, pumped at
`ω + εa`: if the slow flow `charFun σ_l σ_m (Δ + a) (c₁c₂/4)` is Hurwitz (`Δ` the detuning of
`A₀'`), every Floquet multiplier of `A₀c + ε(A₀' + Re{A₁ e^{j(ω + εa)t}}) + ε²R_ε(t)` lies inside
the unit circle for all small `ε > 0` (`monodromy_detuned`, `detuned_entry`). -/
@[tmio T, powerlib_foundation] theorem detuned_stable
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * A1 * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    (hH : ∀ μ, charFun σl σm (Δ + a) (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 → μ.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε) (2 * Real.pi / (ω + ε * a))
        0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨ε2, C2, hε2, hpos, hRc', hRb'⟩ := detunedRem_bound A0c A0' A1 hω hε1 hRc hRb a
  have h := CombinationAveraging.combination_stable hPQ hQP hA hω hα hcc hρ
    (A0' - (a / ω) • A0c) A1 _ hε2 hRc' hRb' (σl := σl) (σm := σm) (Δ := Δ + a)
    (by rw [(detuned_slow hA hω.ne' hα A0' a).1 0, hσl])
    (by rw [(detuned_slow hA hω.ne' hα A0' a).1 1, hσm])
    (by rw [(detuned_slow hA hω.ne' hα A0' a).2, hΔ]) hc₁ hc₂ hH
  filter_upwards [h, Ioo_mem_nhdsGT hε2] with ε hε ⟨h0, h1⟩
  have hp : 0 < ω + ε * a := by linarith [(hpos ε h0 h1.le).1]
  rw [monodromy_detuned A0c A0' A1 Rm hω hp (hRc ε h0 (hpos ε h0 h1.le).2)]
  exact hε

/-- **Detuned combination resonance with damping: below the tongue tip, stable for every
detuning.** With positive first-order damping `σ_l, σ_m > 0` and a modulation `h A₁` with
`|h| < tipEps σ_l σ_m (c₁c₂)` (Proposition `prop:tongue` (d), `|K| + Re K > 0`), the slow flow is
Hurwitz for every detuning (`Combination.charFun_hurwitz_of_abs_lt_tipEps`), so for every pump
offset `a` every Floquet multiplier lies inside the unit circle for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem detuned_tip_stable
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {σl σm : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hl : 0 < σl) (hm : 0 < σm) {c₁ c₂ : ℂ} (hc₁ : c₁ = (Q * A1 * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    (hK : 0 < ‖c₁ * c₂‖ + (c₁ * c₂).re) {h : ℝ} (hh : |h| < Combination.tipEps σl σm (c₁ * c₂)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ A0c A0' ((h : ℂ) • A1) Rm (ω + ε * a) ε)
        (2 * Real.pi / (ω + ε * a)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hH := Combination.charFun_hurwitz_of_abs_lt_tipEps hl hm hK hh
    (((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im + a)
  have hm1 : ((h : ℂ) • A1).map (starRingEnd ℂ) = (h : ℂ) • A1.map (starRingEnd ℂ) := by
    ext i j; simp
  refine detuned_stable hPQ hQP hA hω hα hcc hρ A0' _ Rm hε1 hRc hRb a hσl hσm rfl
    (c₁ := (h : ℂ) * c₁) (c₂ := (h : ℂ) * c₂)
    (by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hc₁, smul_eq_mul])
    (by rw [hm1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hc₂, smul_eq_mul])
    fun μ hμ => hH μ ?_
  rw [← hμ]
  congr 1
  push_cast
  ring

/-- **Detuned combination resonance, instability, with the unstable eigenvector.** Under the
hypotheses of `detuned_stable` with `ρ(e^{TA_s}) < 1` weakened to the non-resonance
`c ∉ σ(e^{TA_s})`: a root `Re μ_s > 0` of the slow flow `charFun σ_l σ_m (Δ + a) (c₁c₂/4)` gives,
for all small `ε > 0`, a Floquet multiplier `|μ| > 1` of the system pumped at `ω + εa` with the
eigenvector `P w`, `‖w_rest‖ ≤ C_v ε ‖w_cluster‖` and
`‖(M − μ_s) w_cluster‖ ≤ C_v √ε ‖w_cluster‖`, `M = slowMatrix σ_l σ_m (Δ + a) 1 c₁ c₂`. -/
@[tmio T, powerlib_foundation] theorem detuned_unstable
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hnr : ∀ v, (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ v =
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I) • v → v = 0)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * A1 * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    {μs : ℂ} (hμs : charFun σl σm (Δ + a) (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μs = 0)
    (hre : 0 < μs.re) :
    ∃ Cv : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (w : Fin 2 ⊕ (Fin 2 ⊕ Y) → ℂ), 1 < ‖μ‖ ∧
      w ∘ Sum.inl ≠ 0 ∧ ‖w ∘ Sum.inr‖ ≤ Cv * ε * ‖w ∘ Sum.inl‖ ∧
      ‖(slowMatrix σl σm (Δ + a) 1 c₁ c₂ - μs • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        (w ∘ Sum.inl)‖ ≤ Cv * √ε * ‖w ∘ Sum.inl‖ ∧
      (Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε) (2 * Real.pi / (ω + ε * a))
        0).map (algebraMap ℝ ℂ) *ᵥ (P *ᵥ w) = μ • (P *ᵥ w) := by
  obtain ⟨ε2, C2, hε2, hpos, hRc', hRb'⟩ := detunedRem_bound A0c A0' A1 hω hε1 hRc hRb a
  obtain ⟨Cv, h⟩ := CombinationAveraging.combination_unstable hPQ hQP hA hω hα hcc hnr
    (A0' - (a / ω) • A0c) A1 _ hε2 hRc' hRb' (σl := σl) (σm := σm) (Δ := Δ + a)
    (by rw [(detuned_slow hA hω.ne' hα A0' a).1 0, hσl])
    (by rw [(detuned_slow hA hω.ne' hα A0' a).1 1, hσm])
    (by rw [(detuned_slow hA hω.ne' hα A0' a).2, hΔ]) hc₁ hc₂ hμs hre
  refine ⟨Cv, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT hε2] with ε hε ⟨h0, h1⟩
  have hp : 0 < ω + ε * a := by linarith [(hpos ε h0 h1.le).1]
  rw [monodromy_detuned A0c A0' A1 Rm hω hp (hRc ε h0 (hpos ε h0 h1.le).2)]
  exact hε

/-! ### Convergence of the unstable Floquet eigenvector (item 3) -/

/-- Cayley–Hamilton for a `2 × 2` matrix with the eigenvalue `λ`: `(S − λ)(S − λ') = 0` with
`λ' = tr S − λ` (`Criteria.sq_eq_trace_smul_sub_det_smul_fin_two`, `det S = λλ'`). -/
@[tmio T, powerlib_foundation] private theorem sub_mul_sub_trace {S : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : ℂ} (hlam : (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (S - (S.trace - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  rw [Matrix.det_fin_two] at hlam
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero] at hlam
  have hd : S.det = lam * (S.trace - lam) := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    linear_combination hlam
  have hCH : S * S = S.trace • S - S.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← sq, Criteria.sq_eq_trace_smul_sub_det_smul_fin_two]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hCH, hd]
  module

/-- An approximate eigenvector of a `2 × 2` matrix for a simple eigenvalue `λ` (`λ ≠ λ' = tr S − λ`)
is close to an exact one: `k = (S − λ') w/(λ − λ')` has `(S − λ) k = 0` and
`‖w − k‖ = ‖(S − λ) w‖/|λ − λ'|`. -/
@[tmio T, powerlib_foundation] theorem exists_near_eig {S : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ}
    (hlam : (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) (hs : lam ≠ S.trace - lam)
    (w : Fin 2 → ℂ) :
    ∃ k, (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ k = 0 ∧
      ‖w - k‖ = ‖lam - (S.trace - lam)‖⁻¹ * ‖(S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w‖ := by
  have hd : lam - (S.trace - lam) ≠ 0 := sub_ne_zero.2 hs
  refine ⟨(lam - (S.trace - lam))⁻¹ • ((S - (S.trace - lam) • 1) *ᵥ w), ?_, ?_⟩
  · rw [mulVec_smul, mulVec_mulVec, sub_mul_sub_trace hlam, zero_mulVec, smul_zero]
  · have e : w - (lam - (S.trace - lam))⁻¹ • ((S - (S.trace - lam) • 1) *ᵥ w) =
        (-(lam - (S.trace - lam))⁻¹) • ((S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w) := by
      funext i
      simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, norm_smul, norm_neg, norm_inv]

/-- The kernel of a nonzero singular `2 × 2` matrix is a line: two kernel vectors `k`, `e ≠ 0`
are proportional. -/
@[tmio T, powerlib_foundation] theorem line_of_ne_zero {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N ≠ 0)
    {k e : Fin 2 → ℂ} (hk : N *ᵥ k = 0) (he : N *ᵥ e = 0) (he0 : e ≠ 0) :
    ∃ γ : ℂ, k = γ • e := by
  have hk0 := congrFun hk 0
  have hk1 := congrFun hk 1
  have he0' := congrFun he 0
  have he1 := congrFun he 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hk0 hk1 he0' he1
  have hx : k 0 * e 1 = k 1 * e 0 := by
    by_contra hne
    have h' : k 0 * e 1 - k 1 * e 0 ≠ 0 := sub_ne_zero.2 hne
    apply hN
    ext i j
    fin_cases i <;> fin_cases j
    · have : N 0 0 * (k 0 * e 1 - k 1 * e 0) = 0 := by linear_combination e 1 * hk0 - k 1 * he0'
      exact (mul_eq_zero.1 this).resolve_right h'
    · have : N 0 1 * (k 0 * e 1 - k 1 * e 0) = 0 := by linear_combination k 0 * he0' - e 0 * hk0
      exact (mul_eq_zero.1 this).resolve_right h'
    · have : N 1 0 * (k 0 * e 1 - k 1 * e 0) = 0 := by linear_combination e 1 * hk1 - k 1 * he1
      exact (mul_eq_zero.1 this).resolve_right h'
    · have : N 1 1 * (k 0 * e 1 - k 1 * e 0) = 0 := by linear_combination k 0 * he1 - e 0 * hk1
      exact (mul_eq_zero.1 this).resolve_right h'
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := fun h1 => he0 (by funext i; fin_cases i <;> simp [h0, h1])
    refine ⟨k 1 / e 1, funext fun i => ?_⟩
    fin_cases i
    · have : k 0 * e 1 = 0 := by rw [hx, h0, mul_zero]
      simp [h0, (mul_eq_zero.1 this).resolve_right h1]
    · simp [h1]
  · refine ⟨k 0 / e 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -hx

omit [Fintype X] [DecidableEq X] in
/-- `P (e, 0) = e₀ P_{·,1} + e₁ P_{·,2}`: the cluster vector of the amplitudes `e`. -/
@[tmio T, powerlib_foundation] theorem mulVec_sumElim_zero {Z : Type*} [Fintype Z]
    (P : Matrix X (Fin 2 ⊕ Z) ℂ) (e : Fin 2 → ℂ) :
    P *ᵥ Sum.elim e 0 = e 0 • (fun x => P x (Sum.inl 0)) + e 1 • (fun x => P x (Sum.inl 1)) := by
  funext x
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, mul_comm]

omit [DecidableEq X] in
/-- **The Floquet eigenvector converges to the slow-flow eigenvector** (§9, paper Appendix C).
For a simple eigenvalue `λ` of the `2 × 2` slow-flow matrix `S` (`λ ≠ tr S − λ`) with eigenvector
`e = (α, β)`, every vector `P w` whose amplitudes satisfy the conclusions of
`CombinationAveraging.modal_unstable` (`‖w_rest‖ ≤ C_v ε ‖w_cluster‖`,
`‖(S − λ) w_cluster‖ ≤ C_v √ε ‖w_cluster‖`) is within `C √ε ‖P w‖` of a multiple of
`α P_{·,1} + β P_{·,2}` (`exists_near_eig`, `line_of_ne_zero`): normalized, it tends to the line of
`α r_l + β r̄_m` as `ε → 0`. -/
@[tmio T, powerlib_foundation] theorem eigvec_near {Z : Type*} [Fintype Z] [DecidableEq Z]
    {P : Matrix X (Fin 2 ⊕ Z) ℂ} {Q : Matrix (Fin 2 ⊕ Z) X ℂ} (hQP : Q * P = 1)
    {S : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ} (hs : lam ≠ S.trace - lam) {e : Fin 2 → ℂ}
    (he : S *ᵥ e = lam • e) (he0 : e ≠ 0) (Cv : ℝ) :
    ∃ C, ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ w : Fin 2 ⊕ Z → ℂ,
      ‖w ∘ Sum.inr‖ ≤ Cv * ε * ‖w ∘ Sum.inl‖ →
      ‖(S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (w ∘ Sum.inl)‖ ≤
        Cv * √ε * ‖w ∘ Sum.inl‖ →
      ∃ γ : ℂ, ‖P *ᵥ w - γ • (e 0 • (fun x => P x (Sum.inl 0)) +
        e 1 • (fun x => P x (Sum.inl 1)))‖ ≤ C * √ε * ‖P *ᵥ w‖ := by
  have he' : (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ e = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
  have hlam : (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨e, he0, he'⟩
  have hN : S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h0
    apply hs
    rw [sub_eq_zero.1 h0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    ring
  set δ := ‖lam - (S.trace - lam)‖⁻¹ with hδ
  refine ⟨‖P‖ * (δ * |Cv| + |Cv|) * ‖Q‖, fun ε hε hε1 w h1 h2 => ?_⟩
  set u := w ∘ Sum.inl
  obtain ⟨k, hk, hku⟩ := exists_near_eig hlam hs u
  obtain ⟨γ, rfl⟩ := line_of_ne_zero hN hk he' he0
  refine ⟨γ, ?_⟩
  have hsq : ε ≤ √ε := by
    have := Real.sqrt_le_one.2 hε1
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε).symm
      _ ≤ √ε * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = √ε := mul_one _
  have hw : w = Sum.elim u (w ∘ Sum.inr) := (Sum.elim_comp_inl_inr w).symm
  have hdiff : P *ᵥ w - γ • (e 0 • (fun x => P x (Sum.inl 0)) +
      e 1 • (fun x => P x (Sum.inl 1))) = P *ᵥ Sum.elim (u - γ • e) (w ∘ Sum.inr) := by
    rw [← mulVec_sumElim_zero, ← mulVec_smul, ← mulVec_sub]
    congr 1
    conv_lhs => rw [hw]
    funext x
    rcases x with i | i <;> simp
  have hnorm : ‖Sum.elim (u - γ • e) (w ∘ Sum.inr)‖ ≤ ‖u - γ • e‖ + ‖w ∘ Sum.inr‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rcases x with i | i
    · exact (norm_le_pi_norm (u - γ • e) i).trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact (norm_le_pi_norm (w ∘ Sum.inr) i).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hu : ‖u‖ ≤ ‖Q‖ * ‖P *ᵥ w‖ := by
    calc ‖u‖ ≤ ‖w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
          norm_le_pi_norm w (Sum.inl i)
      _ = ‖Q *ᵥ (P *ᵥ w)‖ := by rw [mulVec_mulVec, hQP, one_mulVec]
      _ ≤ ‖Q‖ * ‖P *ᵥ w‖ := linfty_opNorm_mulVec _ _
  have hδ0 : 0 ≤ δ := by positivity
  have hA : ‖u - γ • e‖ ≤ δ * |Cv| * √ε * ‖u‖ := by
    rw [hku]
    calc δ * ‖(S - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ u‖ ≤ δ * (Cv * √ε * ‖u‖) :=
          mul_le_mul_of_nonneg_left h2 hδ0
      _ ≤ δ * (|Cv| * √ε * ‖u‖) := by gcongr; exact le_abs_self Cv
      _ = _ := by ring
  have hB : ‖w ∘ Sum.inr‖ ≤ |Cv| * √ε * ‖u‖ :=
    h1.trans (by gcongr; exact le_abs_self Cv)
  rw [hdiff]
  calc ‖P *ᵥ Sum.elim (u - γ • e) (w ∘ Sum.inr)‖ ≤ ‖P‖ * ‖Sum.elim (u - γ • e) (w ∘ Sum.inr)‖ :=
        linfty_opNorm_mulVec _ _
    _ ≤ ‖P‖ * ((δ * |Cv| + |Cv|) * √ε * ‖u‖) := by
        gcongr
        refine hnorm.trans ?_
        linarith
    _ ≤ ‖P‖ * ((δ * |Cv| + |Cv|) * √ε * (‖Q‖ * ‖P *ᵥ w‖)) := by gcongr
    _ = ‖P‖ * (δ * |Cv| + |Cv|) * ‖Q‖ * √ε * ‖P *ᵥ w‖ := by ring

/-! ### Modal coordinates from the eigen-data (item 2) -/

omit [DecidableEq X] in
/-- `[2 Re u; 2 Im u][Re r, −Im r] = 0` from `u r = 0` and `u r̄ = 0`: the real form of the
biorthogonality of two different critical pairs. -/
@[tmio T, powerlib_foundation] theorem critQ_mul_critP_eq_zero {u r : X → ℂ} (h1 : u ⬝ᵥ r = 0)
    (h2 : u ⬝ᵥ star r = 0) : critQ u * critP r = 0 := by
  have h3 := congrArg Complex.re h1
  have h4 := congrArg Complex.im h1
  have h5 := congrArg Complex.re h2
  have h6 := congrArg Complex.im h2
  simp only [dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re,
    Complex.zero_im, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add] at h3 h4 h5 h6
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [critQ, critP, Matrix.mul_apply, mul_assoc, ← Finset.mul_sum] <;> linarith

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem of_mul_of_apply {ι κ : Type*} [Fintype ι]
    [Fintype κ] (f : ι → X → ℂ) (g : κ → X → ℂ) (i : ι) (j : κ) :
    ((Matrix.of fun i x => f i x) * Matrix.of fun x j => g j x) i j = f i ⬝ᵥ g j := by
  simp [Matrix.mul_apply, dotProduct]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem star_vecMul_map {Z : Type*} [Fintype Z]
    (u : X → ℂ) (W : Matrix X Z ℝ) :
    star u ᵥ* W.map (algebraMap ℝ ℂ) = star (u ᵥ* W.map (algebraMap ℝ ℂ)) := by
  funext k
  simp [vecMul, dotProduct]

/-- **Modal coordinates from the eigen-data.** A real `A` with two critical pairs `±jα₁`, `±jα₂`
(distinct and nonzero: `α₁ ≠ α₂`, `α₁ + α₂ ≠ 0`, `α_i ≠ 0`), right eigenvectors `ρ_i`, left
eigenvectors `υ_i` with `υ_i ρ_i = 1`, has complex modal coordinates
`P = [ρ₁, ρ₂ | ρ̄₁, ρ̄₂ | W]`, `Q = [υ₁; υ₂; ῡ₁; ῡ₂; W']` with `P Q = Q P = I` and
`Q A P = modalForm α A_s`, `A_s = W' A W` (`ForcedOrbit.exists_compl_basis` with the two real
critical blocks, `BlockAveraging.crit_real`, `critQ_mul_critP_eq_zero`). Every eigenpair of `A_s`
is an eigenpair of `A` annihilated by the four critical rows. -/
@[tmio T, powerlib_foundation] theorem modal_of_eig {A : Matrix X X ℝ} {α : Fin 2 → ℝ}
    (h01 : α 0 ≠ α 1) (hs : α 0 + α 1 ≠ 0) (hα : ∀ i, α i ≠ 0) {ρ υ : Fin 2 → X → ℂ}
    (hr : ∀ i, A.map (algebraMap ℝ ℂ) *ᵥ ρ i = ((α i : ℂ) * I) • ρ i)
    (hu : ∀ i, υ i ᵥ* A.map (algebraMap ℝ ℂ) = ((α i : ℂ) * I) • υ i)
    (hur : ∀ i, υ i ⬝ᵥ ρ i = 1) :
    ∃ (m : ℕ) (P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Fin m)) ℂ) (Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin m)) X ℂ)
      (As : Matrix (Fin m) (Fin m) ℝ), P * Q = 1 ∧ Q * P = 1 ∧
      Q * A.map (algebraMap ℝ ℂ) * P = modalForm α As ∧
      (∀ i, (fun x => P x (Sum.inl i)) = ρ i) ∧ (∀ i, Q (Sum.inl i) = υ i) ∧
      ∀ (μ : ℂ) (w : Fin m → ℂ), w ≠ 0 → As.map (algebraMap ℝ ℂ) *ᵥ w = μ • w →
        ∃ v : X → ℂ, v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
          ∀ i, υ i ⬝ᵥ v = 0 ∧ star (υ i) ⬝ᵥ v = 0 := by
  have hne : ∀ i j, α i ≠ α j → ((α i : ℂ) * I) ≠ (α j : ℂ) * I := fun i j h e =>
    h (by simpa using congrArg Complex.im e)
  have hoff : ∀ i j, i ≠ j → υ i ⬝ᵥ ρ j = 0 := fun i j hij =>
    Element.dotProduct_eq_zero_of_eig (hu i) (hr j) (hne i j (by
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]))
  have hrs : ∀ j, A.map (algebraMap ℝ ℂ) *ᵥ star (ρ j) = (-((α j : ℂ) * I)) • star (ρ j) :=
    fun j => by
      rw [Modal.complexify_mulVec_star, hr j, star_smul]
      congr 1
      simp
  have hconj : ∀ i j, υ i ⬝ᵥ star (ρ j) = 0 := fun i j =>
    Element.dotProduct_eq_zero_of_eig (hu i) (hrs j) (by
      intro e
      have h := congrArg Complex.im e
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        neg_im] at h
      fin_cases i <;> fin_cases j
      · exact hα 0 (by simp at h ⊢; linarith)
      · exact hs (by simp at h ⊢; linarith)
      · exact hs (by simp at h ⊢; linarith)
      · exact hα 1 (by simp at h ⊢; linarith))
  -- the real critical blocks
  obtain ⟨hQP0, hQA0, -⟩ := BlockAveraging.crit_real (hα 0) (hr 0) (hu 0) (hur 0)
  obtain ⟨hQP1, hQA1, -⟩ := BlockAveraging.crit_real (hα 1) (hr 1) (hu 1) (hur 1)
  set Pc := Matrix.fromCols (critP (ρ 0)) (critP (ρ 1)) with hPc
  set Qc := Matrix.fromRows (critQ (υ 0)) (critQ (υ 1)) with hQc
  have hQP : Qc * Pc = 1 := by
    rw [hPc, hQc, Matrix.fromRows_mul_fromCols, hQP0, hQP1,
      critQ_mul_critP_eq_zero (hoff 0 1 (by decide)) (hconj 0 1),
      critQ_mul_critP_eq_zero (hoff 1 0 (by decide)) (hconj 1 0), Matrix.fromBlocks_one]
  have hQA : Qc * A = Matrix.fromBlocks (Transform.complexSymm 0 (α 0)) 0 0
      (Transform.complexSymm 0 (α 1)) * Qc := by
    rw [hQc, Matrix.fromRows_mul, hQA0, hQA1, Matrix.fromBlocks_mul_fromRows]
    simp
  have h4 : 4 ≤ Fintype.card X := by
    have h := Matrix.rank_mul_le_left Qc Pc
    rw [hQP, Matrix.rank_one] at h
    simpa using h.trans (Matrix.rank_le_card_width Qc)
  obtain ⟨W, W', hW, hWW, hQW, hWP⟩ := ForcedOrbit.exists_compl_basis hQP hQA
    (m := Fintype.card X - 4) (by simp; omega)
  rw [hQc, Matrix.fromRows_mul, ← Matrix.fromRows_zero, Matrix.fromRows_inj.eq_iff] at hQW
  rw [hPc, Matrix.mul_fromCols, ← Matrix.fromCols_zero, Matrix.fromCols_inj.eq_iff] at hWP
  have huW : ∀ i, υ i ᵥ* W.map (algebraMap ℝ ℂ) = 0 := fun i => by
    fin_cases i
    · exact ForcedOrbit.vecMul_eq_zero_of_critQ hQW.1
    · exact ForcedOrbit.vecMul_eq_zero_of_critQ hQW.2
  have hWr : ∀ i, W'.map (algebraMap ℝ ℂ) *ᵥ ρ i = 0 := fun i => by
    fin_cases i
    · exact ForcedOrbit.mulVec_eq_zero_of_critP hWP.1
    · exact ForcedOrbit.mulVec_eq_zero_of_critP hWP.2
  have huWs : ∀ i, star (υ i) ᵥ* W.map (algebraMap ℝ ℂ) = 0 := fun i => by
    rw [star_vecMul_map, huW, star_zero]
  have hWrs : ∀ i, W'.map (algebraMap ℝ ℂ) *ᵥ star (ρ i) = 0 := fun i => by
    rw [Modal.complexify_mulVec_star, hWr, star_zero]
  -- the complex modal coordinates
  set Wc := W.map (algebraMap ℝ ℂ) with hWc
  set Wc' := W'.map (algebraMap ℝ ℂ) with hWc'
  set C0 : Matrix X (Fin 2) ℂ := Matrix.of fun x j => ρ j x
  set C1 : Matrix X (Fin 2) ℂ := Matrix.of fun x j => star (ρ j) x
  set R0 : Matrix (Fin 2) X ℂ := Matrix.of fun i x => υ i x
  set R1 : Matrix (Fin 2) X ℂ := Matrix.of fun i x => star (υ i) x
  set P := Matrix.fromCols C0 (Matrix.fromCols C1 Wc) with hP
  set Q := Matrix.fromRows R0 (Matrix.fromRows R1 Wc') with hQ
  have e00 : R0 * C0 = 1 := by
    ext i j
    rw [of_mul_of_apply]
    fin_cases i <;> fin_cases j <;> simp [hur, hoff]
  have e01 : R0 * C1 = 0 := by
    ext i j; rw [of_mul_of_apply, hconj]; rfl
  have e10 : R1 * C0 = 0 := by
    ext i j
    rw [of_mul_of_apply, ← star_star (ρ j), star_dotProduct_star, dotProduct_comm, hconj]
    simp
  have e11 : R1 * C1 = 1 := by
    ext i j
    rw [of_mul_of_apply, star_dotProduct_star, dotProduct_comm]
    fin_cases i <;> fin_cases j <;> simp [hur, hoff]
  have eW0 : R0 * Wc = 0 := by
    ext i k
    have := congrFun (huW i) k
    simpa [R0, Matrix.mul_apply, vecMul, dotProduct] using this
  have eW1 : R1 * Wc = 0 := by
    ext i k
    have := congrFun (huWs i) k
    simpa [R1, Matrix.mul_apply, vecMul, dotProduct] using this
  have eW0' : Wc' * C0 = 0 := by
    ext k j
    have := congrFun (hWr j) k
    simpa [C0, Matrix.mul_apply, mulVec, dotProduct] using this
  have eW1' : Wc' * C1 = 0 := by
    ext k j
    have := congrFun (hWrs j) k
    simpa [C1, Matrix.mul_apply, mulVec, dotProduct] using this
  have eWW : Wc' * Wc = 1 := by
    rw [hWc, hWc', ← Matrix.map_mul, hWW, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQP' : Q * P = 1 := by
    rw [hQ, hP, Matrix.fromRows_mul_fromCols, Matrix.mul_fromCols, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols, e00, e01, e10, e11, eW0, eW1, eW0', eW1', eWW,
      Matrix.fromBlocks_one, Matrix.fromCols_zero, Matrix.fromRows_zero, Matrix.fromBlocks_one]
  have hcard : Fintype.card (Fin 2 ⊕ (Fin 2 ⊕ Fin (Fintype.card X - 4))) = Fintype.card X := by
    simp; omega
  have hPQ' : P * Q = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 hQP'
  have hAW : A.map (algebraMap ℝ ℂ) * Wc = Wc * (W' * A * W).map (algebraMap ℝ ℂ) := by
    rw [hWc, ← Matrix.map_mul, hW, Matrix.map_mul]
  have hAC0 : A.map (algebraMap ℝ ℂ) * C0 = C0 * diagonal fun i => (α i : ℂ) * I := by
    ext x j
    have := congrFun (hr j) x
    simp only [Matrix.mul_diagonal]
    simpa [C0, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using this
  have hAC1 : A.map (algebraMap ℝ ℂ) * C1 = C1 * diagonal fun i => -((α i : ℂ) * I) := by
    ext x j
    have := congrFun (hrs j) x
    simp only [Matrix.mul_diagonal]
    simpa [C1, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using this
  have hAP : A.map (algebraMap ℝ ℂ) * P = P * modalForm α (W' * A * W) := by
    rw [hP, modalForm, Matrix.mul_fromCols, Matrix.mul_fromCols, hAC0, hAC1, hAW,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromBlocks]
    simp
  refine ⟨Fintype.card X - 4, P, Q, W' * A * W, hPQ', hQP', ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP', Matrix.one_mul]
  · funext x; simp [hP, C0]
  · funext x; simp [hQ, R0]
  · intro μ w hw hμ
    refine ⟨Wc *ᵥ w, fun h0 => hw ?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [← one_mulVec w, ← eWW, ← mulVec_mulVec, h0, mulVec_zero]
    · rw [mulVec_mulVec, hAW, ← mulVec_mulVec, hμ, mulVec_smul]
    · rw [dotProduct_mulVec, huW, zero_dotProduct]
    · rw [dotProduct_mulVec, huWs, zero_dotProduct]

/-- The resonance `α₁ − α₂ = ω > 0` and the non-real cluster multiplier `c ≠ c̄` force the four
critical eigenvalues `±jα₁`, `±jα₂` to be distinct and nonzero. -/
@[tmio T, powerlib_foundation] theorem alpha_facts {α : Fin 2 → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I)) :
    α 0 ≠ α 1 ∧ α 0 + α 1 ≠ 0 ∧ ∀ i, α i ≠ 0 := by
  have hres := CombinationAveraging.exp_resonant hω.ne' (n := 1) (α := α)
    (by rw [hα, Int.cast_one, one_mul])
  refine ⟨fun h => by linarith, fun h => hcc ?_, fun i => ?_⟩
  · rw [← hres 1, show α 1 = -α 0 by linarith]
    push_cast
    ring_nf
  · intro h0
    fin_cases i
    · apply hcc
      simp only [Fin.zero_eta, Fin.isValue] at h0
      simp [h0]
    · have h1 := hres 1
      simp only [Fin.mk_one, Fin.isValue] at h0
      rw [h0, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
      apply hcc
      rw [Complex.exp_neg, ← h1, inv_one]

omit [DecidableEq X] in
/-- Geometric simplicity carries over to the conjugate eigenvalue of a real matrix: if every
eigenvector of `jβ` is a multiple of `r` (with coefficient `u v`), every eigenvector of `−jβ` is
the multiple `(ū v) r̄`. -/
@[tmio T, powerlib_foundation] theorem simple_star {A : Matrix X X ℝ} {β : ℝ} {u r : X → ℂ}
    (h : ∀ v, A.map (algebraMap ℝ ℂ) *ᵥ v = ((β : ℂ) * I) • v → v = (u ⬝ᵥ v) • r) :
    ∀ v, A.map (algebraMap ℝ ℂ) *ᵥ v = (-((β : ℂ) * I)) • v → v = (star u ⬝ᵥ v) • star r := by
  intro v hv
  have hs : A.map (algebraMap ℝ ℂ) *ᵥ star v = ((β : ℂ) * I) • star v := by
    rw [Modal.complexify_mulVec_star, hv, star_smul]
    congr 1
    simp
  have h1 := congrArg star (h _ hs)
  rw [star_star, star_smul] at h1
  have h2 : star (u ⬝ᵥ star v) = star u ⬝ᵥ v := by
    rw [← star_dotProduct_star, star_star, dotProduct_comm]
  rw [← h2]
  exact h1

omit [DecidableEq X] in
/-- **Non-resonance of the stable block from the eigen-data.** If every eigenpair of `A_s` is an
eigenpair of `A` annihilated by the critical rows (`modal_of_eig`), the eigenvalues `jα_i` are
geometrically simple, and no other eigenvalue `μ` of `A` is resonant with the cluster,
`e^{μT} ≠ c`, then `c ∉ σ(e^{TA_s})` (spectral mapping,
`MatrixAlgebra.exists_eigenpair_of_mem_spectrum_exp`). -/
@[tmio T, powerlib_foundation] theorem nonres_of_eig {m : ℕ} {A : Matrix X X ℝ}
    {As : Matrix (Fin m) (Fin m) ℝ} {α : Fin 2 → ℝ} {ρ υ : Fin 2 → X → ℂ}
    (htr : ∀ (μ : ℂ) (w : Fin m → ℂ), w ≠ 0 → As.map (algebraMap ℝ ℂ) *ᵥ w = μ • w →
      ∃ v : X → ℂ, v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
        ∀ i, υ i ⬝ᵥ v = 0 ∧ star (υ i) ⬝ᵥ v = 0)
    (hsimple : ∀ i (v : X → ℂ), A.map (algebraMap ℝ ℂ) *ᵥ v = ((α i : ℂ) * I) • v →
      v = (υ i ⬝ᵥ v) • ρ i)
    {T : ℝ} (hT : T ≠ 0) {c : ℂ}
    (hnr : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (α 0 : ℂ) * I → μ ≠ (α 1 : ℂ) * I → Complex.exp (μ * T) ≠ c) :
    ∀ w, (expS As T).map (algebraMap ℝ ℂ) *ᵥ w = c • w → w = 0 := by
  intro w hw
  by_contra hw0
  have hmem : c ∈ spectrum ℂ (NormedSpace.exp ((T : ℂ) • As.map (algebraMap ℝ ℂ))) := by
    rw [← Periodic.map_exp_smul]
    exact LTI.mem_spectrum_iff_exists_eigvec.2 ⟨w, hw0, hw⟩
  obtain ⟨μ, u, hu0, hu, hc⟩ := MatrixAlgebra.exists_eigenpair_of_mem_spectrum_exp _ hmem
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hu' : As.map (algebraMap ℝ ℂ) *ᵥ u = (μ / T) • u := by
    rw [smul_mulVec] at hu
    calc As.map (algebraMap ℝ ℂ) *ᵥ u = (T : ℂ)⁻¹ • ((T : ℂ) • (As.map (algebraMap ℝ ℂ) *ᵥ u)) := by
          rw [smul_smul, inv_mul_cancel₀ hT', one_smul]
      _ = (μ / T) • u := by rw [hu, smul_smul, div_eq_inv_mul]
  obtain ⟨v, hv0, hv, hvυ⟩ := htr _ u hu0 hu'
  have hexp : Complex.exp (μ / T * T) = c := by rw [div_mul_cancel₀ _ hT', hc]
  by_cases h0 : μ / T = (α 0 : ℂ) * I
  · apply hv0
    rw [hsimple 0 v (h0 ▸ hv), (hvυ 0).1, zero_smul]
  by_cases h1 : μ / T = (α 1 : ℂ) * I
  · apply hv0
    rw [hsimple 1 v (h1 ▸ hv), (hvυ 1).1, zero_smul]
  exact hnr _ v hv0 hv h0 h1 hexp

omit [DecidableEq X] in
/-- **A Hurwitz stable block from the eigen-data.** With the transfer of `modal_of_eig`,
geometrically simple `jα_i`, and every other eigenvalue of `A` in the open left half plane, the
block `A_s` is Hurwitz. -/
@[tmio T, powerlib_foundation] theorem hurwitz_of_eig {m : ℕ} {A : Matrix X X ℝ}
    {As : Matrix (Fin m) (Fin m) ℝ} {α : Fin 2 → ℝ} {ρ υ : Fin 2 → X → ℂ}
    (htr : ∀ (μ : ℂ) (w : Fin m → ℂ), w ≠ 0 → As.map (algebraMap ℝ ℂ) *ᵥ w = μ • w →
      ∃ v : X → ℂ, v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
        ∀ i, υ i ⬝ᵥ v = 0 ∧ star (υ i) ⬝ᵥ v = 0)
    (hsimple : ∀ i (v : X → ℂ), A.map (algebraMap ℝ ℂ) *ᵥ v = ((α i : ℂ) * I) • v →
      v = (υ i ⬝ᵥ v) • ρ i)
    (hstab : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      (∀ i, μ ≠ (α i : ℂ) * I ∧ μ ≠ -((α i : ℂ) * I)) → μ.re < 0) :
    LinearSystems.IsHurwitz As := by
  intro μ w hw hμ
  obtain ⟨v, hv0, hv, hvυ⟩ := htr μ w hw hμ
  have key : ∀ i, μ ≠ (α i : ℂ) * I ∧ μ ≠ -((α i : ℂ) * I) := fun i => by
    refine ⟨fun h => hv0 ?_, fun h => hv0 ?_⟩
    · rw [hsimple i v (h ▸ hv), (hvυ i).1, zero_smul]
    · rw [simple_star (hsimple i) v (h ▸ hv), (hvυ i).2, zero_smul]
  simpa using hstab μ v hv0 hv key

/-- **End-to-end in eigen-data, stability.** A real `A₀c` with the critical pairs `±jα₁`, `±jα₂`
(right eigenvectors `ρ_i`, left `υ_i`, `υ_i ρ_i = 1`, `jα_i` geometrically simple), every other
eigenvalue in the open left half plane, the resonance `α₁ − α₂ = ω` with `c ≠ c̄`, pumped at
`ω + εa`: if the slow flow `charFun σ_l σ_m (Δ + a) (c₁c₂/4)` is Hurwitz, with
`σ_i = −Re υ_i A₀' ρ_i`, `Δ = Im υ₂ A₀' ρ₂ − Im υ₁ A₀' ρ₁`, `c₁ = υ₁ A₁ ρ₂`, `c₂ = υ₂ Ā₁ ρ₁`, every
Floquet multiplier lies inside the unit circle for all small `ε > 0` (`modal_of_eig`,
`hurwitz_of_eig`, `detuned_stable`). -/
@[tmio T, powerlib_foundation] theorem eig_detuned_stable {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {ρ υ : Fin 2 → X → ℂ} (hr : ∀ i, A0c.map (algebraMap ℝ ℂ) *ᵥ ρ i = ((α i : ℂ) * I) • ρ i)
    (hu : ∀ i, υ i ᵥ* A0c.map (algebraMap ℝ ℂ) = ((α i : ℂ) * I) • υ i)
    (hur : ∀ i, υ i ⬝ᵥ ρ i = 1)
    (hsimple : ∀ i (v : X → ℂ), A0c.map (algebraMap ℝ ℂ) *ᵥ v = ((α i : ℂ) * I) • v →
      v = (υ i ⬝ᵥ v) • ρ i)
    (hstab : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A0c.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      (∀ i, μ ≠ (α i : ℂ) * I ∧ μ ≠ -((α i : ℂ) * I)) → μ.re < 0) {ω : ℝ} (hω : 0 < ω)
    (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -(υ 0 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 0)).re)
    (hσm : σm = -(υ 1 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 1)).re)
    (hΔ : Δ = (υ 1 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 1)).im -
      (υ 0 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = υ 0 ⬝ᵥ (A1 *ᵥ ρ 1)) (hc₂ : c₂ = υ 1 ⬝ᵥ (A1.map (starRingEnd ℂ) *ᵥ ρ 0))
    (hH : ∀ μ, charFun σl σm (Δ + a) (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 → μ.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε) (2 * Real.pi / (ω + ε * a))
        0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨h01, hs, hα0⟩ := alpha_facts hω hα hcc
  obtain ⟨m, P, Q, As, hPQ, hQP, hA, hPc, hQr, htr⟩ := modal_of_eig h01 hs hα0 hr hu hur
  have hρ := LTI.spectralRadius_exp_lt_one_of_isHurwitz (hurwitz_of_eig htr hsimple hstab)
    (show 0 < 2 * Real.pi / ω by positivity)
  have e : ∀ (M : Matrix X X ℂ) (i j : Fin 2), (Q * M * P) (Sum.inl i) (Sum.inl j) =
      υ i ⬝ᵥ (M *ᵥ ρ j) := fun M i j => by
    rw [CombinationAveraging.mul_mul_apply_vec, hQr, hPc]
  exact detuned_stable hPQ hQP hA hω hα hcc hρ A0' A1 Rm hε1 hRc hRb a
    (by rw [e]; exact hσl) (by rw [e]; exact hσm) (by rw [e, e]; exact hΔ) (by rw [e]; exact hc₁)
    (by rw [e]; exact hc₂) hH

/-- **End-to-end in eigen-data, instability and the unstable mode.** As `eig_detuned_stable`,
with the left-half-plane condition replaced by the non-resonance of the other eigenvalues
(`e^{μT} ≠ c` for every eigenvalue `μ ≠ jα₁, jα₂` of `A₀c`, `T = 2π/ω`; undamped further modes
are allowed): if `μ_s` is a simple eigenvalue (`μ_s ≠ −σ_l − σ_m − μ_s`) of the slow-flow matrix
`M = slowMatrix σ_l σ_m (Δ + a) 1 c₁ c₂` with `Re μ_s > 0` and eigenvector `e = (α, β)`, then
there is `C` such that for all small `ε > 0` the system pumped at `ω + εa` has a Floquet
multiplier `|μ| > 1` whose eigenvector `v` satisfies `‖v − γ(α ρ₁ + β ρ₂)‖ ≤ C √ε ‖v‖` for some
`γ`: the normalized Floquet eigenvector converges to the line of `α ρ₁ + β ρ₂`
(`detuned_unstable`, `eigvec_near`). -/
@[tmio T, powerlib_foundation] theorem eig_detuned_unstable {A0c : Matrix X X ℝ}
    {α : Fin 2 → ℝ} {ρ υ : Fin 2 → X → ℂ}
    (hr : ∀ i, A0c.map (algebraMap ℝ ℂ) *ᵥ ρ i = ((α i : ℂ) * I) • ρ i)
    (hu : ∀ i, υ i ᵥ* A0c.map (algebraMap ℝ ℂ) = ((α i : ℂ) * I) • υ i)
    (hur : ∀ i, υ i ⬝ᵥ ρ i = 1)
    (hsimple : ∀ i (v : X → ℂ), A0c.map (algebraMap ℝ ℂ) *ᵥ v = ((α i : ℂ) * I) • v →
      v = (υ i ⬝ᵥ v) • ρ i) {ω : ℝ} (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hnr : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A0c.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (α 0 : ℂ) * I → μ ≠ (α 1 : ℂ) * I →
      Complex.exp (μ * ((2 * Real.pi / ω : ℝ) : ℂ)) ≠
        Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -(υ 0 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 0)).re)
    (hσm : σm = -(υ 1 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 1)).re)
    (hΔ : Δ = (υ 1 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 1)).im -
      (υ 0 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = υ 0 ⬝ᵥ (A1 *ᵥ ρ 1)) (hc₂ : c₂ = υ 1 ⬝ᵥ (A1.map (starRingEnd ℂ) *ᵥ ρ 0))
    {μs : ℂ} (hre : 0 < μs.re) (hsimp : μs ≠ -((σl + σm : ℝ) : ℂ) - μs) {e : Fin 2 → ℂ}
    (he : slowMatrix σl σm (Δ + a) 1 c₁ c₂ *ᵥ e = μs • e) (he0 : e ≠ 0) :
    ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (v : X → ℂ) (γ : ℂ), 1 < ‖μ‖ ∧ v ≠ 0 ∧
      (Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε) (2 * Real.pi / (ω + ε * a))
        0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
      ‖v - γ • (e 0 • ρ 0 + e 1 • ρ 1)‖ ≤ C * √ε * ‖v‖ := by
  obtain ⟨h01, hs, hα0⟩ := alpha_facts hω hα hcc
  obtain ⟨m, P, Q, As, hPQ, hQP, hA, hPc, hQr, htr⟩ := modal_of_eig h01 hs hα0 hr hu hur
  have hnr' := nonres_of_eig htr hsimple (show 2 * Real.pi / ω ≠ 0 by positivity) hnr
  have e' : ∀ (M : Matrix X X ℂ) (i j : Fin 2), (Q * M * P) (Sum.inl i) (Sum.inl j) =
      υ i ⬝ᵥ (M *ᵥ ρ j) := fun M i j => by
    rw [CombinationAveraging.mul_mul_apply_vec, hQr, hPc]
  have hμs : charFun σl σm (Δ + a) (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μs = 0 :=
    (Combination.slowMatrix_eigen_iff _ _ _ _ _ _ _).1 ⟨e, he0, he⟩
  obtain ⟨Cv, h⟩ := detuned_unstable hPQ hQP hA hω hα hcc hnr' A0' A1 Rm hε1 hRc hRb a
    (by rw [e']; exact hσl) (by rw [e']; exact hσm) (by rw [e', e']; exact hΔ)
    (by rw [e']; exact hc₁) (by rw [e']; exact hc₂) hμs hre
  have htr2 : (slowMatrix σl σm (Δ + a) 1 c₁ c₂).trace = -((σl + σm : ℝ) : ℂ) := by
    simp [slowMatrix, Matrix.trace_fin_two]
    ring
  obtain ⟨C, hC⟩ := eigvec_near hQP (S := slowMatrix σl σm (Δ + a) 1 c₁ c₂)
    (by rw [htr2]; exact hsimp) he he0 Cv
  refine ⟨C, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
  obtain ⟨μ, w, hμ, hw0, hwr, hwc, heig⟩ := hε
  obtain ⟨γ, hγ⟩ := hC ε h0.le h1.le w hwr hwc
  refine ⟨μ, P *ᵥ w, γ, hμ, fun h0 => hw0 ?_, heig, ?_⟩
  · have : w = 0 := by rw [← one_mulVec w, ← hQP, ← mulVec_mulVec, h0, mulVec_zero]
    rw [this]; rfl
  · simpa only [hPc] using hγ

/-! ### The paper's Theorem 1 at Floquet level (network oscillator) -/

section Paper

open NetworkOscillator (stateMatrix modMatrix modeVec)
open Krein (kreinLeft)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A mode `jΩ` of `A₀ = [[0, I], [−L, 0]]` (`r = [v; jΩ v]`) is geometrically simple when `Ω²` is
a geometrically simple eigenvalue of `L`, with the Krein row `l = rᴴ J/(2jΩ)` as coefficient. -/
@[tmio T, powerlib_foundation] private theorem paper_simple {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {Ω : ℝ} (hΩ : Ω ≠ 0) {v : n → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hLv : Linear.complexify L *ᵥ v = (Ω : ℂ) ^ 2 • v)
    (hs : ∀ x, Linear.complexify L *ᵥ x = (Ω : ℂ) ^ 2 • x → x = (star v ⬝ᵥ x) • v) :
    ∀ y, (stateMatrix L 0).map (algebraMap ℝ ℂ) *ᵥ y = ((Ω : ℂ) * I) • y →
      y = (kreinLeft (-Matrix.J n ℂ) (modeVec Ω v) ⬝ᵥ y) • modeVec Ω v := by
  intro y hy
  rw [← Sum.elim_comp_inl_inr y] at hy
  obtain ⟨hz, hx⟩ := (NetworkOscillator.stateMatrix_eig_iff L 0 _ _ _).1 hy
  set x := y ∘ Sum.inl with hxdef
  have hLx : Linear.complexify L *ᵥ x = (Ω : ℂ) ^ 2 • x := by
    have h0 : Linear.complexify (0 : Matrix n n ℝ) = 0 := by ext; simp
    rw [h0, zero_mulVec, smul_zero, add_zero] at hx
    rw [eq_neg_of_add_eq_zero_right hx, ← neg_smul]
    congr 1
    rw [mul_pow, I_sq]
    ring
  set κ := star v ⬝ᵥ x
  have hx' : x = κ • v := hs _ hLx
  have hyr : y = κ • modeVec Ω v := by
    rw [← Sum.elim_comp_inl_inr y, hz, ← hxdef, hx', modeVec]
    funext i
    rcases i with i | i <;> simp [mul_left_comm]
  have h1 : kreinLeft (-Matrix.J n ℂ) (modeVec Ω v) ⬝ᵥ modeVec Ω v = 1 := by
    rw [(NetworkOscillator.kreinLeft_modeVec hL hv hLv Ω v).2.1, hv, mul_one]
    have : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
    field_simp
    ring
  rw [hyr, dotProduct_smul, h1, smul_eq_mul, mul_one]

/-- The sum-resonance cluster multiplier of the paper modes is not real: for `0 < Ω_l ≠ Ω_m`,
`e^{jΩ_l T} ≠ e^{−jΩ_l T}`, `T = 2π/(Ω_l + Ω_m)`. -/
@[tmio T, powerlib_foundation] private theorem paper_cc {Ωl Ωm : ℝ} (hl : 0 < Ωl) (hm : 0 < Ωm)
    (hlm : Ωl ≠ Ωm) :
    Complex.exp (-((Ωl * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I)) ≠
      Complex.exp ((Ωl * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hk
  simp only [neg_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
    add_im, intCast_re, intCast_im, zero_mul, re_ofNat, im_ofNat] at him
  have hpos : 0 < Ωl + Ωm := by linarith
  have hre2 : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
  have hk' : (k : ℝ) * (Ωl + Ωm) = -(2 * Ωl) := by
    field_simp at him
    rw [hre2] at him
    nlinarith [Real.pi_pos]
  have h1 : (k : ℝ) < 0 := by nlinarith
  have h2 : (-2 : ℝ) < k := by nlinarith
  have h1' : k < 0 := by exact_mod_cast h1
  have h2' : -2 < k := by exact_mod_cast h2
  have hk1 : k = -1 := by omega
  subst hk1
  apply hlm
  push_cast at hk'
  linarith

/-- **Paper, §9 at Floquet level: the unstable mode.** The network `φ̈ + (L + εP cos ω_p t)φ = 0`
(`A₀ = stateMatrix L 0`, `A₁ = modMatrix P`, `Lᵀ = L`, `Pᵀ = P`) pumped along
`ω_p = Ω_l + Ω_m + εa` near the sum resonance of two modes `L v = Ω² v` (`0 < Ω_l ≠ Ω_m`, unit
`v`, `Ω_l²`, `Ω_m²` geometrically simple), with no other Floquet exponent resonant with the
cluster (`e^{μT} ≠ e^{jΩ_l T}` for every other `μ` with `(μ² + L)x = 0`, `T = 2π/(Ω_l + Ω_m)`).
For every root `Re μ_s > 0` of the slow flow `M = slowMatrix 0 0 a 1 g_lm ḡ_ml`
(`g_lm = (j/(2Ω_l)) v_lᴴ P v̄_m`) with eigenvector `(α, β)`, for all small `ε > 0` some Floquet
multiplier `|μ| > 1` has an eigenvector `y` with `‖y − γ(α r_l + β r̄_m)‖ ≤ C √ε ‖y‖`,
`r = [v; jΩ v]`: the unstable mode tends to `span{α r_l + β r̄_m}` (`eig_detuned_unstable`). -/
@[tmio T, powerlib_foundation] theorem paper_unstable_mode {L : Matrix n n ℝ} (hL : Lᵀ = L)
    (P : Matrix n n ℂ) {Ωl Ωm : ℝ} (hl : 0 < Ωl) (hm : 0 < Ωm) (hlm : Ωl ≠ Ωm)
    {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1) (hvm : star vm ⬝ᵥ vm = 1)
    (hLl : Linear.complexify L *ᵥ vl = (Ωl : ℂ) ^ 2 • vl)
    (hLm : Linear.complexify L *ᵥ vm = (Ωm : ℂ) ^ 2 • vm)
    (hsl : ∀ x, Linear.complexify L *ᵥ x = (Ωl : ℂ) ^ 2 • x → x = (star vl ⬝ᵥ x) • vl)
    (hsm : ∀ x, Linear.complexify L *ᵥ x = (Ωm : ℂ) ^ 2 • x → x = (star vm ⬝ᵥ x) • vm)
    (hnr : ∀ (μ : ℂ) (x : n → ℂ), x ≠ 0 → Linear.complexify L *ᵥ x = (-μ ^ 2) • x →
      μ ≠ (Ωl : ℂ) * I → μ ≠ -((Ωm : ℂ) * I) →
      Complex.exp (μ * ((2 * Real.pi / (Ωl + Ωm) : ℝ) : ℂ)) ≠
        Complex.exp ((Ωl * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I))
    (a : ℝ) {μs : ℂ} (hre : 0 < μs.re) {e : Fin 2 → ℂ}
    (he : slowMatrix 0 0 a 1 (I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ star vm)))
      (starRingEnd ℂ (I / (2 * Ωm) * (star vm ⬝ᵥ (P *ᵥ star vl)))) *ᵥ e = μs • e)
    (he0 : e ≠ 0) :
    ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (y : n ⊕ n → ℂ) (γ : ℂ), 1 < ‖μ‖ ∧ y ≠ 0 ∧
      (Periodic.monodromy (physJ (stateMatrix L 0) 0 (modMatrix P) (fun _ _ => 0)
        (Ωl + Ωm + ε * a) ε) (2 * Real.pi / (Ωl + Ωm + ε * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y =
          μ • y ∧
      ‖y - γ • (e 0 • modeVec Ωl vl + e 1 • star (modeVec Ωm vm))‖ ≤ C * √ε * ‖y‖ := by
  set A := stateMatrix L 0
  set rl := modeVec Ωl vl
  set rm := modeVec Ωm vm
  set J := -Matrix.J n ℂ
  have hkl := NetworkOscillator.kreinLeft_modeVec hL hvl hLl Ωl vl
  have hkm := NetworkOscillator.kreinLeft_modeVec hL hvm hLm Ωm vm
  have hAl : A.map (algebraMap ℝ ℂ) *ᵥ rl = ((Ωl : ℂ) * I) • rl :=
    NetworkOscillator.stateMatrix_mulVec_modeVec hLl
  have hAm : A.map (algebraMap ℝ ℂ) *ᵥ rm = ((Ωm : ℂ) * I) • rm :=
    NetworkOscillator.stateMatrix_mulVec_modeVec hLm
  have hneg : ((-Ωm : ℝ) : ℂ) * I = -((Ωm : ℂ) * I) := by push_cast; ring
  have hconjI : ∀ x : ℝ, star ((x : ℂ) * I) = -((x : ℂ) * I) := fun x => by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hll : kreinLeft J rl ⬝ᵥ rl = 1 := by
    rw [hkl.2.1, hvl, mul_one]
    have : (Ωl : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp
    ring
  have hmm : kreinLeft J rm ⬝ᵥ rm = 1 := by
    rw [hkm.2.1, hvm, mul_one]
    have : (Ωm : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring
  have hr : ∀ i, A.map (algebraMap ℝ ℂ) *ᵥ (![rl, star rm] : Fin 2 → n ⊕ n → ℂ) i =
      ((((![Ωl, -Ωm] : Fin 2 → ℝ) i : ℝ) : ℂ) * I) • (![rl, star rm] : Fin 2 → n ⊕ n → ℂ) i := by
    refine Fin.forall_fin_two.2 ⟨by simpa using hAl, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Modal.complexify_mulVec_star, hAm, star_smul, hconjI, hneg]
  have hu : ∀ i, (![kreinLeft J rl, star (kreinLeft J rm)] : Fin 2 → n ⊕ n → ℂ) i ᵥ*
      A.map (algebraMap ℝ ℂ) = ((((![Ωl, -Ωm] : Fin 2 → ℝ) i : ℝ) : ℂ) * I) •
        (![kreinLeft J rl, star (kreinLeft J rm)] : Fin 2 → n ⊕ n → ℂ) i := by
    refine Fin.forall_fin_two.2 ⟨hkl.1, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [star_vecMul_map, show A.map (algebraMap ℝ ℂ) = Linear.complexify A from rfl, hkm.1,
      star_smul, hconjI, hneg]
  have hur : ∀ i, (![kreinLeft J rl, star (kreinLeft J rm)] : Fin 2 → n ⊕ n → ℂ) i ⬝ᵥ
      (![rl, star rm] : Fin 2 → n ⊕ n → ℂ) i = 1 := by
    refine Fin.forall_fin_two.2 ⟨by simpa using hll, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [star_dotProduct_star, dotProduct_comm, hmm, star_one]
  have hsimple : ∀ i (v : n ⊕ n → ℂ), A.map (algebraMap ℝ ℂ) *ᵥ v =
      ((((![Ωl, -Ωm] : Fin 2 → ℝ) i : ℝ) : ℂ) * I) • v →
      v = ((![kreinLeft J rl, star (kreinLeft J rm)] : Fin 2 → n ⊕ n → ℂ) i ⬝ᵥ v) •
        (![rl, star rm] : Fin 2 → n ⊕ n → ℂ) i := by
    refine Fin.forall_fin_two.2 ⟨by simpa using paper_simple hL hl.ne' hvl hLl hsl, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hneg]
    exact simple_star (paper_simple hL hm.ne' hvm hLm hsm)
  have hnr' : ∀ (μ : ℂ) (v : n ⊕ n → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (((![Ωl, -Ωm] : Fin 2 → ℝ) 0 : ℝ) : ℂ) * I →
      μ ≠ (((![Ωl, -Ωm] : Fin 2 → ℝ) 1 : ℝ) : ℂ) * I →
      Complex.exp (μ * ((2 * Real.pi / (Ωl + Ωm) : ℝ) : ℂ)) ≠
        Complex.exp (((![Ωl, -Ωm] : Fin 2 → ℝ) 0 * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) := by
    intro μ v hv0 hv h0 h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hneg] at h0 h1 ⊢
    rw [← Sum.elim_comp_inl_inr v] at hv
    obtain ⟨hz, hx⟩ := (NetworkOscillator.stateMatrix_eig_iff L 0 _ _ _).1 hv
    have h00 : Linear.complexify (0 : Matrix n n ℝ) = 0 := by ext; simp
    rw [h00, zero_mulVec, smul_zero, add_zero] at hx
    refine hnr μ (v ∘ Sum.inl) (fun hx0 => hv0 ?_) ?_ h0 h1
    · rw [← Sum.elim_comp_inl_inr v, hz, hx0, smul_zero]
      funext i; rcases i with i | i <;> rfl
    · rw [eq_neg_of_add_eq_zero_right hx, neg_smul]
  have hc1 : I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ star vm)) =
      (![kreinLeft J rl, star (kreinLeft J rm)] : Fin 2 → n ⊕ n → ℂ) 0 ⬝ᵥ
        (modMatrix P *ᵥ (![rl, star rm] : Fin 2 → n ⊕ n → ℂ) 1) :=
    (NetworkOscillator.pump_modeVec hvl P Ωm vm).1.symm
  have hc2 : starRingEnd ℂ (I / (2 * Ωm) * (star vm ⬝ᵥ (P *ᵥ star vl))) =
      (![kreinLeft J rl, star (kreinLeft J rm)] : Fin 2 → n ⊕ n → ℂ) 1 ⬝ᵥ
        ((modMatrix P).map (starRingEnd ℂ) *ᵥ (![rl, star rm] : Fin 2 → n ⊕ n → ℂ) 0) := by
    rw [← (NetworkOscillator.pump_modeVec hvm P Ωl vl).1, Combination.conj_pump]
    rfl
  have hsimp : μs ≠ -(((0 : ℝ) + 0 : ℝ) : ℂ) - μs := fun h => by
    have h2 := congrArg Complex.re h
    simp at h2
    linarith
  obtain ⟨C, hC⟩ := eig_detuned_unstable hr hu hur hsimple (ω := Ωl + Ωm) (by linarith)
    (by simp) (by simpa using paper_cc hl hm hlm) hnr' 0 (modMatrix P) (fun _ _ => 0) one_pos
    (fun _ _ _ => continuous_const) (CR := 0) (fun _ _ _ _ => by simp) a (σl := 0) (σm := 0)
    (Δ := 0) (by simp) (by simp) (by simp) hc1 hc2 hre hsimp (by rwa [zero_add]) he0
  refine ⟨C, hC.mono fun ε hε => ?_⟩
  simpa using hε

/-- **Paper Theorem 1 (`cor:thm1`, (14), (30), (33), (82)) at Floquet level.** Under the
hypotheses of `paper_unstable_mode` and `Pᵀ = P`, along `ω_p = Ω_l + Ω_m + εa` with
`|a| < a_lm = |v_lᵀ P̄ v_m|/(2√(Ω_lΩ_m))` the network is Floquet unstable for all small `ε > 0`:
the slow flow has a root `Re μ_s > 0` inside the tongue (`NetworkOscillator.sum_tongue`), and its
eigenvector gives the unstable multiplier. -/
@[tmio T, powerlib_foundation] theorem paper_thm1_unstable {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {P : Matrix n n ℂ} (hP : Pᵀ = P) {Ωl Ωm : ℝ} (hl : 0 < Ωl) (hm : 0 < Ωm) (hlm : Ωl ≠ Ωm)
    {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1) (hvm : star vm ⬝ᵥ vm = 1)
    (hLl : Linear.complexify L *ᵥ vl = (Ωl : ℂ) ^ 2 • vl)
    (hLm : Linear.complexify L *ᵥ vm = (Ωm : ℂ) ^ 2 • vm)
    (hsl : ∀ x, Linear.complexify L *ᵥ x = (Ωl : ℂ) ^ 2 • x → x = (star vl ⬝ᵥ x) • vl)
    (hsm : ∀ x, Linear.complexify L *ᵥ x = (Ωm : ℂ) ^ 2 • x → x = (star vm ⬝ᵥ x) • vm)
    (hnr : ∀ (μ : ℂ) (x : n → ℂ), x ≠ 0 → Linear.complexify L *ᵥ x = (-μ ^ 2) • x →
      μ ≠ (Ωl : ℂ) * I → μ ≠ -((Ωm : ℂ) * I) →
      Complex.exp (μ * ((2 * Real.pi / (Ωl + Ωm) : ℝ) : ℂ)) ≠
        Complex.exp ((Ωl * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I))
    {a : ℝ} (ha : |a| < ‖vl ⬝ᵥ (P.map (starRingEnd ℂ) *ᵥ vm)‖ / (2 * √(Ωl * Ωm))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (physJ (stateMatrix L 0) 0 (modMatrix P) (fun _ _ => 0) (Ωl + Ωm + ε * a) ε)
      (2 * Real.pi / (Ωl + Ωm + ε * a)) := by
  obtain ⟨μs, hμs, hre⟩ := (NetworkOscillator.sum_tongue hP hvl hvm one_ne_zero a).2 ha
  have hK : Combination.sumK (modMatrix P) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl vl))
      (modeVec Ωl vl) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) =
      I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ star vm)) *
        starRingEnd ℂ (I / (2 * Ωm) * (star vm ⬝ᵥ (P *ᵥ star vl))) := by
    rw [Combination.sumK, (NetworkOscillator.pump_modeVec hvl P Ωm vm).1,
      (NetworkOscillator.pump_modeVec hvm P Ωl vl).1]
  rw [mul_one, hK] at hμs
  obtain ⟨e, he0, he⟩ := (Combination.slowMatrix_eigen_iff 0 0 a 1 _ _ μs).2 hμs
  obtain ⟨C, hC⟩ := paper_unstable_mode hL P hl hm hlm hvl hvm hLl hLm hsl hsm hnr a hre he he0
  filter_upwards [hC] with ε hε
  obtain ⟨μ, y, γ, hμ, hy0, hy, -⟩ := hε
  exact ⟨μ, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨y, hy0, hy⟩, hμ⟩

end Paper

end powerlib.ParametricResonance.CombinationDetuned
