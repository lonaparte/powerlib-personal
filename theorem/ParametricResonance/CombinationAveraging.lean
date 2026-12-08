import theorem.ParametricResonance.BlockAveragingPhysical
import theorem.ParametricResonance.KreinSelection

/-! # Combination resonance at Floquet level: the sum and difference slow flows

`BlockAveraging` justifies the principal (2:1) slow flow at Floquet level. This file does the same
for the combination resonances of two critical modes. For `A(t) = A₀ + εF(t) + ε²R_ε(t)` with
`A₀` real, simple critical eigenvalues `±jα₁`, `±jα₂`, a stable remainder and the resonance
`α₁ − α₂ ∈ ωℤ` (`T = 2π/ω`), the four critical multipliers collide in two conjugate pairs, at
`c = e^{jα₁T} = e^{jα₂T}` and at `c̄`. The first-order average `S̄` of the pair at `c`
(`slowAvg`) is the slow flow (G10) of the source. If `S̄` is Hurwitz, every Floquet multiplier is
inside the unit circle; if `S̄` has an eigenvalue with `Re λ > 0`, some multiplier is outside, with
its eigenvector localized on the two cluster modes. Both hold for all small `ε > 0`.

For a single harmonic `F(t) = A₀' + Re{A₁ e^{jωt}}`, `S̄` is the N12 slow flow `slowMatrix`:
* sum resonance: `α = (Ω_l, −Ω_m)`, amplitudes `(a_l, ā_m)`, `c₁c₂ = K⁺_lm`;
* difference resonance: `α = (Ω_l, Ω_m)`, amplitudes `(a_l, a_m)`, `c₁c₂ = K⁻_lm`.

With the Krein selection rule this gives, at Floquet level: the sum resonance destabilizes inside
its tongue, while the difference resonance with any positive damping does not.

Scope.
* **System.** Linear time-periodic systems `ẋ = (A₀ + εF(t) + ε²R_ε(t))x` on any finite state
  space `X`.
  * `F` is continuous. Only `[0, T]` is used (`monodromy_exp_frame`); no periodicity is needed.
  * `R_ε` is continuous with `‖R_ε(t)‖ ≤ C_R` for `ε ∈ (0, ε₁]`.
* **Modal coordinates.** Complex `P`, `Q = P⁻¹` are hypotheses, with
  `Q A₀ P = modalForm α A_s = diag(jα₁, jα₂ | −jα₁, −jα₂ | A_s)`.
  * Columns of `P`: `r_l, r̄_m, r̄_l, r_m` (sum) or `r_l, r_m, r̄_l, r̄_m` (difference), then a
    basis of the stable complement.
  * Rows of `Q`: the dual left eigenvectors.
  * `CombinationDetuned.modal_of_eig` constructs `P`, `Q` from the eigen-data.
  * The stable block enters the stability statements through `ρ(e^{TA_s}) < 1`, and the
    instability statements only through the non-resonance `c ∉ σ(e^{TA_s})`
    (`modal_resolvent_at`).
* **Resonance and non-resonance.** Resonance: `e^{jα₁T} = e^{jα₂T} = c` (`exp_resonant`).
  Non-resonance: `c ≠ c̄`, i.e. `e^{jα₁T} ≠ e^{−jα₁T}`. Given the resonance, this one condition
  covers all three non-resonance conditions of the stage: `e^{jΩ_lT} ≠ e^{−jΩ_lT}`,
  `e^{jΩ_mT} ≠ e^{−jΩ_mT}`, and the other combination not resonant.
* **Principal case.** The principal resonance is the excluded case `c = c̄ = −1` (a single real
  cluster). It is `BlockAveraging.averagingN_*` and `BlockAveragingPhysical.physical_*`, not
  restated here. Both share the cluster estimate `BlockAveraging.cluster_stable`, and
  `BlockAveraging.block_stable` is its case `c = −1`.
* **Detuning.** Damping and detuning enter through `A₀'` (`σ_i = −Re(Q A₀' P)_ii`,
  `Δ = Im(Q A₀' P)₂₂ − Im(Q A₀' P)₁₁`); the pump frequency `ω` is exactly resonant with `A₀`.
  The source's pump-frequency offset `ω_p − ω₀ = aε` reduces to this form by the time scaling
  `t ↦ (ω_p/ω₀)t`, which adds `−(a/ω₀)A₀` to `A₀'` and an `O(ε²)` remainder. That reduction is
  `CombinationDetuned.physJ_detuned` and `CombinationDetuned.monodromy_detuned`, with the Floquet
  statements `CombinationDetuned.detuned_stable`, `detuned_unstable`.
* **General modulation.** For general `k` and a general continuous `F`, the entries of `S̄` are
  the diagonal averages of `Q F P` and the `∓k`-th Fourier coefficients of its off-diagonal
  entries (`slowAvg`, `modal_stable`, `modal_unstable`). The closed form `slowAvg_single` is for
  a single harmonic, `k = 1`.
* **Hamiltonian hypotheses.** (H1)–(H4) enter the end-to-end corollaries only through:
  * the Krein form of the cluster rows of `Q`, `l_ᴴ = r_ᴴ J/(js)` (Lemma `lem:krein`:
    `Krein.vecMul_kreinLeft`, `Krein.kreinLeft_dotProduct`);
  * a modulation `A₁ = J P̂` with `P̂ᵀ = P̂`.
  A Hamiltonian `A₀ = JH` has no stable remainder; for it, the stable block is empty (`Y` empty,
  four states, where `ρ = 0`).

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05):
* §3 Proposition `prop:slow` ((G10) and the sum and difference rows of its table), and the remark
  after it ("和频、差频的版本尚未形式化");
* §4 Proposition `prop:tongue` (b) and Corollaries `cor:thm1`, `cor:diff`;
* §5 Proposition `prop:krein` ((G13)) and its (H4) sentence "和频 `K⁺ > 0` 可失稳，差频 `K⁻ < 0`
  不失稳";
* §9 (不稳定模态: the unstable mode lies in `span{r_l, r̄_m}`).
At Floquet level it restates Chikmagalur & Bamieh, arXiv:2406.11117v1:
* Appendix A (multiple scales, eqs. (54)–(82); the difference type, eqs. (73)–(75));
* Theorem 1 (eqs. (14), (30), (82));
* Appendix C (the unstable mode).

Results.
* **Cluster lemmas, complex `c`, `|c| = 1`.**
  * `BlockAveraging.cluster_stable`: stability.
  * `cluster_unstable`: instability with the eigenvector. A Riccati decoupling `exists_riccati`
    (Banach fixed point) makes the graph of `Y` invariant (`mulVec_graph`) and lifts an
    eigenvector of the `2 × 2` block (`mulVec_of_riccati`); every eigenvalue of the whole matrix
    is one of `P + QY` or of `S − YQ` (`riccati_eig_cases`). Some
    eigenvalue is close to `c(1 + εTλ)` (`exists_eig_norm_gt`; `exists_eig_near`, for any size
    `k`: some eigenvalue `z₁` of `A` has `|z − z₁|ᵏ ≤ |det(z − A)|`), and its eigenvector is an
    approximate eigenvector of `S̄` (`residual_of_eig`).
  * Resolvent bounds: `resolvent_le_of_pow` (`‖E^m‖ < 1` gives a bound outside the unit disc),
    `resolvent_fromBlocks` (`diag(aI, E)`), `resolvent_perturb`.
* **Monodromy in the frame `e^{tA₀}`.** `monodromy_exp_frame`:
  `Φ_ε(T) = e^{TA₀}(I + ε∫₀ᵀ e^{−sA₀}F e^{sA₀}) + O(ε²)` (`Periodic.transition_frame`,
  `Averaging.monodromy_expansion_pert`). Also `exp_fromBlocks_zero`, and the generic lemmas
  `BlockAveraging.exp_conj` and `Periodic.map_exp_smul`.
* **Modal coordinates.**
  * Definitions: `modalForm`, `slowAvg`.
  * `exp_modalForm`, `modal_expS`, `modal_average`: the cluster block of the modal average is
    `T S̄`.
  * For any modal index type (used by `KreinGroups`): `exp_diagonal_apply`, `map_expS_conj`
    (`Q e^{tA₀} P = e^{t Q A₀ P}`), `modal_integral_apply` (an entry of
    `Q (∫₀ᵀ e^{−sA₀}F e^{sA₀}) P` in modal coordinates).
  * `modal_blocks`: `Q Φ_ε(T) P` has blocks `c(I + εT S̄) + O(ε²)`, `O(ε)`, `O(ε)` and
    `diag(c̄ I, e^{TA_s}) + O(ε)`.
* **Floquet level, modal coordinates.**
  * `modal_diag` (`|c| = 1`, `D₀ = diag(c̄ I, e^{TA_s})`), `modal_resolvent` (the resolvent of
    `D₀` away from `c̄`, from `ρ(e^{TA_s}) < 1`), `modal_resolvent_at` (the resolvent of `D₀` at
    `c`, from `c ≠ c̄` and `c ∉ σ(e^{TA_s})`), `exists_bound_of_injective`,
    `nonres_of_spectralRadius`.
  * `modal_stable`: `S̄` Hurwitz gives all multipliers inside the unit circle. The case
    `|μ − c̄| < |c − c̄|/2` goes through the conjugate eigenvalue (`Modal.complexify_mulVec_star`).
  * `modal_unstable`: `Re λ > 0` gives a multiplier `|μ| > 1` with eigenvector `P w`, where
    `‖w_rest‖ ≤ C_v ε ‖w_cluster‖` and `‖(S̄ − λ)w_cluster‖ ≤ C_v √ε ‖w_cluster‖`.
* **Single harmonic.**
  * `integral_harm`, `map_modReal`, `avg_single`, `avg_entry_single` (one entry of the modal
    average for a single harmonic, any modal index type), `slowAvg_single_apply`.
  * `slowAvg_single`: `S̄ = slowMatrix σ_l σ_m Δ 1 c₁ c₂ + jφ I`, with `c₁ = (Q A₁ P)₁₂` and
    `c₂ = (Q Ā₁ P)₂₁`.
  * `det_slowMatrix_add`: the eigenvalues are the roots of `charFun`
    (`Combination.slowMatrix_eigen_iff`).
  * `exp_resonant`, `conj_exp_mul_I`.
  * `combination_stable`: the slow flow `charFun σ_l σ_m Δ (c₁c₂/4)` Hurwitz gives Floquet
    stability of `BlockAveraging.physJ`.
  * `combination_unstable`: a root `Re μ_s > 0` gives Floquet instability; the unstable
    eigenvector is in `span{r_l, r̄_m}` (sum) or `span{r_l, r_m}` (difference) up to `O(ε)`, and
    its amplitudes `(α, β)` satisfy `‖(M − μ_s)(α, β)‖ ≤ C_v √ε ‖(α, β)‖`.
  * `floquetUnstable_of_eig`.
* **Modal coefficients.** `mul_mul_apply_vec` (an entry of `Q M P`); `sum_coeff_eq`,
  `diff_coeff_eq` (`(Q A₁ P)_ab (Q Ā₁ P)_ba = K⁺`, resp. `K⁻`, for Krein rows and eigenvector
  columns at any pair of modal indices `a`, `b`).
* **End-to-end with N3** (cluster rows in Krein form, `A₁ = J P̂`, `P̂ᵀ = P̂`).
  * `krein_sum_unstable`: with no damping (H3), inside the tongue `|Δ| < √K⁺`,
    `K⁺ = |r_lᵀ P̄̂ r_m|²/(s_l s_m)`, the sum resonance is Floquet unstable for small `ε`
    (`Krein.sumK_kreinLeft`, `Combination.undamped_unstable_iff_real`).
  * `explicit_pump`, `krein_sum_unstable_explicit` (the converse of Krein–Gel'fand–Lidskii): for
    nonzero `r_l`, `r_m`, `P̂ = r_l r_mᵀ + r_m r_lᵀ` is symmetric with
    `r_lᵀ conj(P̂) r_m = ‖r_l‖²‖r_m‖² + |r_lᴴ r_m|² ≠ 0`, so with equal Krein signs `s_l s_m > 0`
    (a Krein-indefinite sum collision) `A₁ = J P̂` destabilizes inside a nonempty tongue.
  * `krein_diff_stable`: with equal Krein signs (H4) and any positive damping, the difference
    resonance is Floquet stable for small `ε`, for every detuning and every modulation amplitude:
    `K⁻ ≤ 0` (`Krein.diffK_kreinLeft`, `Combination.charFun_hurwitz_of_norm_add_re_eq_zero`).
* **Generalized for this file.**
  * `BlockAveraging.quad_lower` (complex coefficients); `BlockAveraging.opNorm_le_of_mulVec`
    (any normed field); `BlockAveraging.norm_submatrix_le` and `norm_toBlocks_le` (any
    seminormed group).
  * `Averaging.det_add_sub_le` (any normed field).
  * `BlockAveraging.exp_conj` (rectangular `P`, `Q`, any `RCLike` field; `expS_conj` is now its
    instance).
  * `Periodic.map_exp_smul`, factored out of `Periodic.monodromy_const_mulVec_eigen`.

Corrections.
None: the sum and difference slow flows (G10) are justified at Floquet level as stated, for all
small `ε > 0`. Precisions added:
* (i) `cor:diff`, "差频处一阶意义下不会失稳", is a first-order statement. Under (H3), every root of
  the difference slow flow has `Re μ = 0` (`Krein.selection_same_sign`), and first-order averaging
  then decides nothing about the Floquet multipliers. At Floquet level, "the difference resonance
  cannot destabilize" is proved with any positive first-order damping (`krein_diff_stable`). The
  strong stability of the undamped Hamiltonian case (Krein–Gel'fand–Lidskii) is
  `KreinStrongStability.krein_strong_stable` (two colliding modes, no other modes) and
  `KreinGroups.krein_strong_stable_modes` (any number of modes; the `n`-node network:
  `KreinGroups.paper_strong_stable`).
* (ii) "和频 `K⁺ > 0` 可失稳" needs no separate Krein-sign hypothesis: the tongue `|Δ| < √K⁺` is
  nonempty only if `K⁺ > 0` (`krein_sum_unstable`).
* (iii) §9: proved that the unstable Floquet eigenvector lies in `span{r_l, r̄_m} + O(ε)`, with
  amplitudes `(α, β)` that are an `O(√ε)`-approximate eigenvector of the slow-flow matrix for the
  unstable root. For a simple root, the convergence of the normalized eigenvector to the slow-flow
  eigenvector is `CombinationDetuned.eigvec_near`, `eig_detuned_unstable` and
  `paper_unstable_mode`.
* (iv) The non-resonance conditions of the source reduce, given the resonance, to the single
  condition `c ≠ c̄`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers, foundation). The network
embedding (H1)–(H4) enters only through the Krein rows and the Hamiltonian modulation.
-/

noncomputable section
namespace powerlib.ParametricResonance.CombinationAveraging
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (expS clampT)
open TwoToOne (modReal)
open Combination (slowMatrix charFun sumK diffK)
open Krein (kreinQ kreinLeft)

/-! ### Block matrices near `diag(c(I + εT S̄), S)`: resolvents and an eigenvalue beyond the
unit circle -/

variable {Z W : Type*} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- A contracting power `‖E^m‖ < 1` bounds the resolvent of `E` uniformly outside the open unit
disc: `‖w‖ ≤ K ‖(μ − E) w‖` for `|μ| ≥ 1` (`(μ^m − E^m) = G(μ)(μ − E)`, `Commute.geom_sum₂_mul`).
-/
@[tmio T, powerlib_foundation] theorem resolvent_le_of_pow {E : Matrix Z Z ℂ} {m : ℕ}
    (hE : ‖E ^ m‖ < 1) :
    ∃ K, 0 ≤ K ∧ ∀ μ : ℂ, 1 ≤ ‖μ‖ → ∀ w : Z → ℂ,
      ‖w‖ ≤ K * ‖(μ • (1 : Matrix Z Z ℂ) - E) *ᵥ w‖ := by
  set Sg := ∑ i ∈ Finset.range m, ‖E ^ (m - 1 - i)‖ with hSg
  have hq : 0 < 1 - ‖E ^ m‖ := by linarith
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨Sg / (1 - ‖E ^ m‖), by positivity, fun μ hμ w => ?_⟩
  set x := (μ • (1 : Matrix Z Z ℂ) - E) *ᵥ w with hx
  set G := ∑ i ∈ Finset.range m, μ ^ i • E ^ (m - 1 - i) with hGdef
  have hG : G * (μ • (1 : Matrix Z Z ℂ) - E) = μ ^ m • (1 : Matrix Z Z ℂ) - E ^ m := by
    have h := (Commute.smul_left (Commute.one_left E) μ).geom_sum₂_mul m
    rw [smul_pow, one_pow] at h
    rw [← h, hGdef]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, one_pow, smul_one_mul]
  have hw : μ ^ m • w = E ^ m *ᵥ w + G *ᵥ x := by
    rw [hx, mulVec_mulVec, hG, sub_mulVec, smul_mulVec, one_mulVec]
    abel
  have hGn : ‖G‖ ≤ ‖μ‖ ^ m * Sg := by
    refine (norm_sum_le _ _).trans ?_
    rw [hSg, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hμ (Finset.mem_range.mp hi).le)
      (norm_nonneg _)
  have h1 : ‖μ‖ ^ m * ‖w‖ ≤ ‖E ^ m‖ * ‖w‖ + ‖μ‖ ^ m * Sg * ‖x‖ := by
    have h := norm_add_le (E ^ m *ᵥ w) (G *ᵥ x)
    rw [← hw, norm_smul, norm_pow] at h
    refine h.trans (add_le_add (linfty_opNorm_mulVec _ _) ?_)
    exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hGn (norm_nonneg _))
  have hpow : 1 ≤ ‖μ‖ ^ m := one_le_pow₀ hμ
  have h2 : ‖E ^ m‖ * ‖w‖ ≤ ‖μ‖ ^ m * (‖E ^ m‖ * ‖w‖) :=
    le_mul_of_one_le_left (by positivity) hpow
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  have h3 : ‖μ‖ ^ m * ((1 - ‖E ^ m‖) * ‖w‖) ≤ ‖μ‖ ^ m * (Sg * ‖x‖) := by nlinarith
  have := le_of_mul_le_mul_left h3 (by positivity)
  linarith

/-- **Block decoupling.** For `M = [[P, Q], [R, S]]` with `P = cI + O(δ)`, `Q, R = O(δ)`,
`S = S₀ + O(δ)` and a resolvent bound `K` of `S₀` at `c`, the Riccati equation
`R + S Y = Y (P + Q Y)` has a solution `‖Y‖ ≤ 2Kδ` when `6Kδ ≤ 1` (Banach fixed point of
`Y ↦ (c − S₀)⁻¹(R + (S − S₀)Y − Y(P − c) − Y Q Y)`): the graph of `Y` is invariant. -/
@[tmio T, powerlib_foundation] theorem exists_riccati {P : Matrix W W ℂ} {Q : Matrix W Z ℂ}
    {R : Matrix Z W ℂ} {S S0 : Matrix Z Z ℂ} {c : ℂ} {K δ : ℝ} (hK : 0 ≤ K)
    (hres : ∀ w : Z → ℂ, ‖w‖ ≤ K * ‖(c • (1 : Matrix Z Z ℂ) - S0) *ᵥ w‖)
    (hP : ‖P - c • (1 : Matrix W W ℂ)‖ ≤ δ) (hQ : ‖Q‖ ≤ δ) (hR : ‖R‖ ≤ δ) (hS : ‖S - S0‖ ≤ δ)
    (hδ : 6 * K * δ ≤ 1) :
    ∃ Y : Matrix Z W ℂ, ‖Y‖ ≤ 2 * K * δ ∧ R + S * Y = Y * (P + Q * Y) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hQ
  set A0 := c • (1 : Matrix Z Z ℂ) - S0 with hA0
  have hinj : ∀ w, A0 *ᵥ w = 0 → w = 0 := fun w hw => by
    have := hres w
    rw [hw, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hdet : IsUnit A0.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hw0 (hinj w hw)
  set L := A0⁻¹ with hLdef
  have hAL : A0 * L = 1 := Matrix.mul_nonsing_inv A0 hdet
  have hL : ‖L‖ ≤ K := BlockAveraging.opNorm_le_of_mulVec hK fun x => by
    have := hres (L *ᵥ x)
    rwa [mulVec_mulVec, hAL, one_mulVec] at this
  set ρ := 2 * K * δ with hρdef
  have hKδ : K * δ ≤ 1 / 6 := by linarith
  have hρ : ρ ≤ 1 / 3 := by rw [hρdef]; linarith
  have hρ0 : 0 ≤ ρ := by positivity
  set Γ : Matrix Z W ℂ → Matrix Z W ℂ :=
    fun Y => L * (R + (S - S0) * Y - Y * (P - c • (1 : Matrix W W ℂ)) - Y * Q * Y) with hΓ
  have hmaps : ∀ Y : Matrix Z W ℂ, ‖Y‖ ≤ ρ → ‖Γ Y‖ ≤ ρ := fun Y hY => by
    have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
    have e1 : ‖(S - S0) * Y‖ ≤ δ * ρ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul hS hY (norm_nonneg _) hδ0)
    have e2 : ‖Y * (P - c • (1 : Matrix W W ℂ))‖ ≤ ρ * δ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul hY hP (norm_nonneg _) hρ0)
    have e3 : ‖Y * Q * Y‖ ≤ ρ * δ * ρ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_mul _ _).trans
        (mul_le_mul hY hQ (norm_nonneg _) hρ0)) hY (norm_nonneg _) (by positivity))
    have e4 : ‖R + (S - S0) * Y - Y * (P - c • (1 : Matrix W W ℂ)) - Y * Q * Y‖ ≤
        δ + δ * ρ + ρ * δ + ρ * δ * ρ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ e3)
      refine (norm_sub_le _ _).trans (add_le_add ?_ e2)
      exact (norm_add_le _ _).trans (add_le_add hR e1)
    refine (linfty_opNorm_mul _ _).trans ((mul_le_mul hL e4 (norm_nonneg _) hK).trans ?_)
    have e5 : K * (δ + δ * ρ + ρ * δ + ρ * δ * ρ) = K * δ * (1 + 2 * ρ + ρ ^ 2) := by ring
    rw [e5]
    calc K * δ * (1 + 2 * ρ + ρ ^ 2) ≤ K * δ * 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hK hδ0)
      _ = ρ := by rw [hρdef]; ring
  have hlip : ∀ Y Y' : Matrix Z W ℂ, ‖Y‖ ≤ ρ → ‖Y'‖ ≤ ρ →
      ‖Γ Y - Γ Y'‖ ≤ 1 / 2 * ‖Y - Y'‖ := fun Y Y' hY hY' => by
    have heq : Γ Y - Γ Y' = L * ((S - S0) * (Y - Y') - (Y - Y') * (P - c • 1) -
        ((Y - Y') * Q * Y + Y' * Q * (Y - Y'))) := by
      simp only [hΓ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add]
      abel
    rw [heq]
    set d := ‖Y - Y'‖
    have e1 : ‖(S - S0) * (Y - Y')‖ ≤ δ * d :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    have e2 : ‖(Y - Y') * (P - c • (1 : Matrix W W ℂ))‖ ≤ d * δ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
    have e3 : ‖(Y - Y') * Q * Y‖ ≤ d * δ * ρ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))) hY (norm_nonneg _) (by positivity))
    have e4 : ‖Y' * Q * (Y - Y')‖ ≤ ρ * δ * d :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_mul _ _).trans
        (mul_le_mul hY' hQ (norm_nonneg _) hρ0)) le_rfl (norm_nonneg _) (by positivity))
    have e5 : ‖(S - S0) * (Y - Y') - (Y - Y') * (P - c • 1) -
        ((Y - Y') * Q * Y + Y' * Q * (Y - Y'))‖ ≤ δ * d + d * δ + (d * δ * ρ + ρ * δ * d) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add e3 e4)))
      exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    refine (linfty_opNorm_mul _ _).trans ((mul_le_mul hL e5 (norm_nonneg _) hK).trans ?_)
    have hd : 0 ≤ d := norm_nonneg _
    have : K * δ * (2 + 2 * ρ) ≤ 1 / 2 := by nlinarith [mul_nonneg hK hδ0]
    nlinarith [mul_nonneg (mul_nonneg hK hδ0) hd]
  have : CompleteSpace (Metric.closedBall (0 : Matrix Z W ℂ) ρ) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : Matrix Z W ℂ) ρ) :=
    ⟨⟨0, Metric.mem_closedBall_self hρ0⟩⟩
  let f : Metric.closedBall (0 : Matrix Z W ℂ) ρ → Metric.closedBall (0 : Matrix Z W ℂ) ρ :=
    fun Y => ⟨Γ Y, mem_closedBall_zero_iff.mpr (hmaps Y (mem_closedBall_zero_iff.mp Y.2))⟩
  have hf : ContractingWith (1 / 2 : NNReal) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hlip a b (mem_closedBall_zero_iff.mp a.2) (mem_closedBall_zero_iff.mp b.2)
  obtain ⟨Y, hYm, hfix⟩ : ∃ Y : Matrix Z W ℂ, ‖Y‖ ≤ ρ ∧ Γ Y = Y :=
    ⟨_, mem_closedBall_zero_iff.mp (ContractingWith.fixedPoint f hf).2,
      congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hf)⟩
  refine ⟨Y, hYm, ?_⟩
  have hX : R + (S - S0) * Y - Y * (P - c • 1) - Y * Q * Y = A0 * Y := by
    conv_rhs => rw [← hfix]
    rw [hΓ, ← Matrix.mul_assoc, hAL, Matrix.one_mul]
  rw [hA0] at hX
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one] at hX
  rw [Matrix.mul_add, ← Matrix.mul_assoc]
  calc R + S * Y = (R + (S * Y - S0 * Y) - (Y * P - c • Y) - Y * Q * Y) + S0 * Y + Y * P -
        c • Y + Y * Q * Y := by abel
    _ = _ := by rw [hX]; abel

omit [DecidableEq Z] [DecidableEq W] in
/-- **The Riccati graph is invariant.** If `Y` solves the Riccati equation
`R + S Y = Y (P + Q Y)`, then `[[P, Q], [R, S]]` maps the graph vector `(w, Y w)` to the graph
vector of `(P + Q Y) w`. -/
@[tmio T, powerlib_foundation] theorem mulVec_graph {P : Matrix W W ℂ} {Q : Matrix W Z ℂ}
    {R : Matrix Z W ℂ} {S : Matrix Z Z ℂ} {Y : Matrix Z W ℂ} (hY : R + S * Y = Y * (P + Q * Y))
    (w : W → ℂ) :
    fromBlocks P Q R S *ᵥ Sum.elim w (Y *ᵥ w) =
      Sum.elim ((P + Q * Y) *ᵥ w) (Y *ᵥ ((P + Q * Y) *ᵥ w)) := by
  rw [fromBlocks_mulVec]
  have h1 : P *ᵥ w + Q *ᵥ (Y *ᵥ w) = (P + Q * Y) *ᵥ w := by
    rw [mulVec_mulVec, ← add_mulVec]
  have h2 : R *ᵥ w + S *ᵥ (Y *ᵥ w) = Y *ᵥ ((P + Q * Y) *ᵥ w) := by
    rw [mulVec_mulVec, ← add_mulVec, hY, ← mulVec_mulVec]
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr, h1, h2]

omit [DecidableEq Z] [DecidableEq W] in
/-- An eigenvector `w` of `P + Q Y` lifts to the eigenvector `(w, Y w)` of `[[P, Q], [R, S]]` when
`Y` solves the Riccati equation (`mulVec_graph`). -/
@[tmio T, powerlib_foundation] theorem mulVec_of_riccati {P : Matrix W W ℂ} {Q : Matrix W Z ℂ}
    {R : Matrix Z W ℂ} {S : Matrix Z Z ℂ} {Y : Matrix Z W ℂ} (hY : R + S * Y = Y * (P + Q * Y))
    {μ : ℂ} {w : W → ℂ} (hw : (P + Q * Y) *ᵥ w = μ • w) :
    fromBlocks P Q R S *ᵥ Sum.elim w (Y *ᵥ w) = μ • Sum.elim w (Y *ᵥ w) := by
  rw [mulVec_graph hY, hw, mulVec_smul]
  ext x
  cases x <;> rfl

omit [DecidableEq Z] [DecidableEq W] in
/-- **Every eigenvalue comes from one of the two Riccati blocks.** If `Y` solves
`R + S Y = Y (P + Q Y)`, an eigenvalue `μ` of `[[P, Q], [R, S]]` is an eigenvalue of `P + Q Y`
or of `S − Y Q`: with `u = w₂ − Y w₁`, `(S − Y Q) u = μ u`, and `u = 0` puts `w` on the graph. -/
@[tmio T, powerlib_foundation] theorem riccati_eig_cases {P : Matrix W W ℂ} {Q : Matrix W Z ℂ}
    {R : Matrix Z W ℂ} {S : Matrix Z Z ℂ} {Y : Matrix Z W ℂ} (hY : R + S * Y = Y * (P + Q * Y))
    {μ : ℂ} {w : W ⊕ Z → ℂ} (hw0 : w ≠ 0) (hw : fromBlocks P Q R S *ᵥ w = μ • w) :
    (∃ u : W → ℂ, u ≠ 0 ∧ (P + Q * Y) *ᵥ u = μ • u) ∨
      ∃ u : Z → ℂ, u ≠ 0 ∧ (S - Y * Q) *ᵥ u = μ • u := by
  have h1 : P *ᵥ (w ∘ Sum.inl) + Q *ᵥ (w ∘ Sum.inr) = μ • (w ∘ Sum.inl) := by
    have := congrArg (fun x => x ∘ Sum.inl) hw
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl] at this
    exact this
  have h2 : R *ᵥ (w ∘ Sum.inl) + S *ᵥ (w ∘ Sum.inr) = μ • (w ∘ Sum.inr) := by
    have := congrArg (fun x => x ∘ Sum.inr) hw
    simp only [fromBlocks_mulVec, Sum.elim_comp_inr] at this
    exact this
  by_cases hu : w ∘ Sum.inr - Y *ᵥ (w ∘ Sum.inl) = 0
  · have hw2 : w ∘ Sum.inr = Y *ᵥ (w ∘ Sum.inl) := sub_eq_zero.1 hu
    refine Or.inl ⟨w ∘ Sum.inl, fun h0 => hw0 ?_, ?_⟩
    · funext x
      rcases x with i | z
      · exact congrFun h0 i
      · have := congrFun hw2 z
        rw [h0, mulVec_zero] at this
        exact this
    · rw [add_mulVec, ← mulVec_mulVec, ← hw2, h1]
  · refine Or.inr ⟨_, hu, ?_⟩
    have hR : R *ᵥ (w ∘ Sum.inl) = (Y * (P + Q * Y) - S * Y) *ᵥ (w ∘ Sum.inl) := by
      rw [← hY, add_sub_cancel_right]
    have h2' : S *ᵥ (w ∘ Sum.inr) = μ • (w ∘ Sum.inr) - R *ᵥ (w ∘ Sum.inl) := by
      rw [← h2]; abel
    have h1' : Q *ᵥ (w ∘ Sum.inr) = μ • (w ∘ Sum.inl) - P *ᵥ (w ∘ Sum.inl) := by
      rw [← h1]; abel
    rw [sub_mulVec, mulVec_sub, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, h2', h1', hR]
    simp only [sub_mulVec, Matrix.mul_add, add_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul,
      smul_sub]
    abel

omit [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] in
/-- `aᵏ ≤ |∏ (z − r)|` over a multiset of `k` points `r`, each at distance `≥ a ≥ 0` from `z`. -/
@[tmio T, powerlib_foundation] private theorem pow_le_norm_prod (s : Multiset ℂ) (z : ℂ) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ r ∈ s, a ≤ ‖z - r‖) :
    a ^ Multiset.card s ≤ ‖(s.map (fun r => z - r)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul (h r (Multiset.mem_cons_self r s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (by positivity) (norm_nonneg _)

omit [Fintype Z] [DecidableEq Z] in
/-- Some eigenvalue `z₁` of a square matrix `A` of size `k ≥ 1` satisfies
`|z − z₁|ᵏ ≤ |det(z − A)|`: the characteristic polynomial splits over `ℂ`, and `z₁` is its root
nearest to `z`. -/
@[tmio T, powerlib_foundation] theorem exists_eig_near [Nonempty W] (A : Matrix W W ℂ) (z : ℂ) :
    ∃ z₁ : ℂ, (z₁ • (1 : Matrix W W ℂ) - A).det = 0 ∧
      ‖z - z₁‖ ^ Fintype.card W ≤ ‖(z • (1 : Matrix W W ℂ) - A).det‖ := by
  have hev : ∀ x : ℂ, (x • (1 : Matrix W W ℂ) - A).det = A.charpoly.eval x := fun x => by
    rw [eval_charpoly, smul_one_eq_diagonal]; rfl
  have hprod : A.charpoly =
      (A.charpoly.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have hcard : Multiset.card A.charpoly.roots = Fintype.card W := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hne : A.charpoly.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    rw [h, Multiset.card_zero] at hcard
    exact Fintype.card_ne_zero hcard.symm
  obtain ⟨z₁, hz₁, hmin⟩ := A.charpoly.roots.toFinset.exists_min_image (fun r => ‖z - r‖) hne
  rw [Multiset.mem_toFinset] at hz₁
  refine ⟨z₁, by rw [hev]; exact Polynomial.isRoot_of_mem_roots hz₁, ?_⟩
  rw [hev, hprod, Polynomial.eval_multiset_prod, Multiset.map_map, ← hcard]
  have : (fun r => Polynomial.eval z (Polynomial.X - Polynomial.C r)) = fun r => z - r := by
    funext r; simp
  rw [Function.comp_def, this]
  exact pow_le_norm_prod _ z (norm_nonneg _) fun r hr => hmin r (Multiset.mem_toFinset.2 hr)

/-- A `2 × 2` matrix `c(I + εT M) + O(ε²)` (`|c| = 1`) has an eigenvalue `z₁` of modulus `> 1`
when `M` has an eigenvalue `λ` with `Re λ > 0` and `ε` is small: `exists_eig_near` at
`z = c(1 + εTλ)`, where `det(z − P) = O(ε³)` (`Averaging.det_add_sub_le`), so
`|z − z₁|² = O(ε³)`. -/
@[tmio T, powerlib_foundation] theorem exists_eig_norm_gt {T ε G1 : ℝ} (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {Sl : Matrix (Fin 2) (Fin 2) ℂ} {lam c : ℂ}
    (hlam : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sl).det = 0) (hre : 0 < lam.re)
    (hc : ‖c‖ = 1) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ‖P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)‖ ≤ G1 * ε ^ 2)
    (hsmall : (4 * (T * (‖lam‖ + ‖Sl‖)) * G1 + 2 * G1 ^ 2) * ε < (T * lam.re) ^ 2) :
    ∃ z₁ : ℂ, (z₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P).det = 0 ∧ 1 < ‖z₁‖ ∧
      ‖c * (1 + ((ε * T : ℝ) : ℂ) * lam) - z₁‖ ^ 2 ≤
        (4 * (T * (‖lam‖ + ‖Sl‖)) * G1 + 2 * G1 ^ 2) * ε ^ 3 := by
  have hG10 : 0 ≤ G1 := by
    have := (norm_nonneg _).trans hP
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set a0 := T * (‖lam‖ + ‖Sl‖) with ha0
  set z := c * (1 + ((ε * T : ℝ) : ℂ) * lam) with hz
  set E2 := P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl) with hE2
  have hA : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P =
      (c * ((ε * T : ℝ) : ℂ)) • (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sl) + -E2 := by
    rw [hz, hE2]
    module
  have hdet0 :
      ((c * ((ε * T : ℝ) : ℂ)) • (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sl)).det = 0 := by
    rw [det_smul, hlam, mul_zero]
  have hentry : ∀ i j, ‖((c * ((ε * T : ℝ) : ℂ)) •
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sl)) i j‖ ≤ a0 * ε := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, hc, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ‖lam * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - Sl i j‖ ≤ ‖lam‖ + ‖Sl‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (LTI.entry_le_opNorm Sl i j))
      rw [norm_mul]
      have : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      exact mul_le_of_le_one_right (norm_nonneg _) this
    calc ε * T * ‖lam * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - Sl i j‖ ≤
        ε * T * (‖lam‖ + ‖Sl‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a0 * ε := by rw [ha0]; ring
  have hdz : ‖(z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P).det‖ ≤
      (4 * a0 * G1 + 2 * G1 ^ 2) * ε ^ 3 := by
    rw [hA]
    have h := Averaging.det_add_sub_le _ (-E2) (a := a0 * ε) (x := G1 * ε ^ 2) hentry
      (fun i j => (LTI.entry_le_opNorm _ i j).trans ((norm_neg E2).le.trans hP))
    rw [hdet0, sub_zero] at h
    refine h.trans ?_
    have h4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (sq_nonneg G1))
    calc 4 * (a0 * ε) * (G1 * ε ^ 2) + 2 * (G1 * ε ^ 2) ^ 2 =
        4 * a0 * G1 * ε ^ 3 + 2 * G1 ^ 2 * ε ^ 4 := by ring
      _ ≤ 4 * a0 * G1 * ε ^ 3 + 2 * G1 ^ 2 * ε ^ 3 := by linarith only [h5]
      _ = (4 * a0 * G1 + 2 * G1 ^ 2) * ε ^ 3 := by ring
  obtain ⟨z1, hz1, hzz⟩ := exists_eig_near P z
  rw [Fintype.card_fin] at hzz
  have hlt : ‖z - z1‖ < ε * T * lam.re := by
    have h1 : ‖z - z1‖ ^ 2 < (ε * T * lam.re) ^ 2 := by
      refine (hzz.trans hdz).trans_lt ?_
      calc (4 * a0 * G1 + 2 * G1 ^ 2) * ε ^ 3 = ((4 * a0 * G1 + 2 * G1 ^ 2) * ε) * ε ^ 2 := by
            ring
        _ < (T * lam.re) ^ 2 * ε ^ 2 := mul_lt_mul_of_pos_right hsmall (by positivity)
        _ = (ε * T * lam.re) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hzn : 1 + ε * T * lam.re ≤ ‖z‖ := by
    rw [hz, norm_mul, hc, one_mul]
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    simp
  refine ⟨z1, hz1, ?_, hzz.trans hdz⟩
  have := norm_sub_norm_le z (z - z1)
  rw [sub_sub_cancel] at this
  linarith only [this, hlt, hzn]

/-- An eigenvector of `c(I + εT M) + E` (`|c| = 1`, `‖E‖ ≤ G₁ε²`) whose eigenvalue `z₁` is within
`√(Gε³)` of `c(1 + εTλ)` is an approximate eigenvector of `M` for `λ`, with residual
`O(√ε)`. -/
@[tmio T, powerlib_foundation] theorem residual_of_eig {T ε G1 G : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hG : 0 ≤ G) {Sl M : Matrix (Fin 2) (Fin 2) ℂ} {lam c z1 : ℂ} (hc : ‖c‖ = 1)
    (hM : ‖M - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)‖ ≤ G1 * ε ^ 2)
    (hz : ‖c * (1 + ((ε * T : ℝ) : ℂ) * lam) - z1‖ ^ 2 ≤ G * ε ^ 3) {w : Fin 2 → ℂ}
    (hw : M *ᵥ w = z1 • w) :
    ‖(Sl - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w‖ ≤ (√G + G1) / T * √ε * ‖w‖ := by
  set E := M - c • (1 + ((ε * T : ℝ) : ℂ) • Sl) with hE
  set a : ℂ := ((ε * T : ℝ) : ℂ) with ha
  set z := c * (1 + a * lam) with hzd
  have h1 : z1 • w = c • w + (c * a) • (Sl *ᵥ w) + E *ᵥ w := by
    rw [← hw, show M = c • (1 + a • Sl) + E by rw [hE]; abel]
    rw [add_mulVec, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_add, smul_smul]
  have key : (c * a) • ((Sl - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w) =
      (z1 - z) • w - E *ᵥ w := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hzd]
    linear_combination (norm := module) -h1
  have hca : ‖c * a‖ = ε * T := by
    rw [norm_mul, hc, one_mul, ha, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hEn : ‖E *ᵥ w‖ ≤ G1 * ε ^ 2 * ‖w‖ :=
    (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hsε : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hzz : ‖z1 - z‖ ≤ √G * ε * √ε := by
    rw [norm_sub_rev]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hG, hsε]
    exact hz.trans_eq (by ring)
  have h2 : ε * T * ‖(Sl - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w‖ ≤
      (√G * ε * √ε + G1 * ε ^ 2) * ‖w‖ := by
    rw [← hca, ← norm_smul, key]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hzz (norm_nonneg _)) hEn
  have hs1 : √ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hεs : ε ≤ √ε := by
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε.le).symm
      _ ≤ 1 * √ε := mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
      _ = √ε := one_mul _
  have hG1 : 0 ≤ G1 := by
    have := (norm_nonneg _).trans hM
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h3 : (√G * ε * √ε + G1 * ε ^ 2) * ‖w‖ ≤ ε * T * ((√G + G1) / T * √ε * ‖w‖) := by
    have e : ε * T * ((√G + G1) / T * √ε * ‖w‖) = (√G * ε * √ε + G1 * (ε * √ε)) * ‖w‖ := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (norm_nonneg _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεs hε.le) hG1
  exact le_of_mul_le_mul_left (h2.trans h3) (by positivity)

/-- **Cluster instability.** If `S̄` has an eigenvalue `λ` with `Re λ > 0`, then for all small
`ε > 0` every block matrix `[[P, Q], [R, S]]` with `P = c(I + εT S̄) + O(ε²)` (`|c| = 1`),
`Q, R = O(ε)`, `S = S₀ + O(ε)` and a resolvent bound of `S₀` at `c` has an eigenvalue `|μ| > 1`
with an eigenvector `v` such that `‖v_S‖ ≤ C_v ε ‖v_P‖` and `‖(S̄ − λ) v_P‖ ≤ C_v √ε ‖v_P‖`
(`exists_riccati`, `exists_eig_norm_gt`, `residual_of_eig`). The counterpart of
`BlockAveraging.cluster_stable`. -/
@[tmio T, powerlib_foundation] theorem cluster_unstable {T : ℝ} (hT : 0 < T)
    {Sl : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ}
    (hlam : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sl).det = 0) (hre : 0 < lam.re) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ Cv : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℂ, ‖c‖ = 1 → ∀ (P : Matrix (Fin 2) (Fin 2) ℂ)
      (Q : Matrix (Fin 2) Z ℂ) (R : Matrix Z (Fin 2) ℂ) (S S0 : Matrix Z Z ℂ),
      ‖P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε →
      ‖S - S0‖ ≤ C * ε → (∀ w : Z → ℂ, ‖w‖ ≤ K * ‖(c • (1 : Matrix Z Z ℂ) - S0) *ᵥ w‖) →
      ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ∘ Sum.inl ≠ 0 ∧ fromBlocks P Q R S *ᵥ v = μ • v ∧
        1 < ‖μ‖ ∧ ‖v ∘ Sum.inr‖ ≤ Cv * ε * ‖v ∘ Sum.inl‖ ∧
        ‖(Sl - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (v ∘ Sum.inl)‖ ≤
          Cv * √ε * ‖v ∘ Sum.inl‖ := by
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = C + T * ‖Sl‖ := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = C + C * (2 * K * C1) := ⟨_, rfl⟩
  have hG10 : 0 ≤ G1 := by rw [hG1]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * (T * (‖lam‖ + ‖Sl‖)) * G1 + 2 * G1 ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨max (2 * K * C1) ((√G + G1) / T), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show 0 < 1 / (6 * K * C1 + 1) by positivity),
    Ioo_mem_nhdsGT (show 0 < (T * lam.re) ^ 2 / (G + 1) by positivity)] with ε ⟨hε, hε1⟩
    ⟨_, hεK⟩ ⟨_, hεG⟩
  intro c hc P Q R S S0 hP hQ hR hS hres
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hCε : C * ε ≤ C1 * ε :=
    mul_le_mul_of_nonneg_right (by rw [hC1]; exact le_add_of_nonneg_right (by positivity))
      hε.le
  have hPc : ‖P - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ C1 * ε := by
    have e : P - c • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)) +
        c • (((ε * T : ℝ) : ℂ) • Sl) := by
      rw [smul_add]; abel
    have e2 : ‖c • (((ε * T : ℝ) : ℂ) • Sl)‖ = ε * T * ‖Sl‖ := by
      rw [norm_smul, hc, one_mul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [e2, hC1]
    have := mul_le_mul_of_nonneg_left hε2 hC
    linarith only [this, hP]
  have hδ : 6 * K * (C1 * ε) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεK
    have := mul_nonneg (mul_nonneg hK hC10) hε.le
    linarith only [hεK, this, hε]
  obtain ⟨Y, hYn, hY⟩ := exists_riccati hK hres hPc (hQ.trans hCε) (hR.trans hCε) (hS.trans hCε) hδ
  have hE2 : ‖P + Q * Y - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)‖ ≤ G1 * ε ^ 2 := by
    have e : P + Q * Y - c • (1 + ((ε * T : ℝ) : ℂ) • Sl) =
        (P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)) + Q * Y := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖Q * Y‖ ≤ C * ε * (2 * K * (C1 * ε)) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul hQ hYn (norm_nonneg _) (by positivity))
    calc ‖P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)‖ + ‖Q * Y‖ ≤
        C * ε ^ 2 + C * ε * (2 * K * (C1 * ε)) := add_le_add hP h2
      _ = G1 * ε ^ 2 := by rw [hG1]; ring
  have hsmall : (4 * (T * (‖lam‖ + ‖Sl‖)) * G1 + 2 * G1 ^ 2) * ε < (T * lam.re) ^ 2 := by
    rw [← hG]
    rw [lt_div_iff₀ (by positivity)] at hεG
    linarith only [hεG, hε]
  obtain ⟨z1, hz1, hz1n, hzz⟩ := exists_eig_norm_gt hT hε hε1.le hlam hre hc hE2 hsmall
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz1
  have hw' : (P + Q * Y) *ᵥ w = z1 • w := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hw
    exact hw.symm
  refine ⟨z1, Sum.elim w (Y *ᵥ w), by simpa using hw0, mulVec_of_riccati hY hw', hz1n, ?_, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    calc ‖Y *ᵥ w‖ ≤ ‖Y‖ * ‖w‖ := linfty_opNorm_mulVec _ _
      _ ≤ 2 * K * C1 * ε * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hYn.trans_eq (by ring)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le) (norm_nonneg _)
  · simp only [Sum.elim_comp_inl]
    refine (residual_of_eig hT hε hε1.le hG0 hc hE2 (hzz.trans_eq (by rw [hG])) hw').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _)) (norm_nonneg _)


/-- A resolvent bound for `diag(aI, E)` at `μ`, from `r ≤ |μ − a|` and one for `E`. -/
@[tmio T, powerlib_foundation] theorem resolvent_fromBlocks {E : Matrix Z Z ℂ} {a μ : ℂ}
    {r KE : ℝ} (hr : 0 < r) (hμ : r ≤ ‖μ - a‖)
    (hE : ∀ w : Z → ℂ, ‖w‖ ≤ KE * ‖(μ • (1 : Matrix Z Z ℂ) - E) *ᵥ w‖) :
    ∀ w : W ⊕ Z → ℂ, ‖w‖ ≤ max r⁻¹ KE *
      ‖(μ • (1 : Matrix (W ⊕ Z) (W ⊕ Z) ℂ) - fromBlocks (a • 1) 0 0 E) *ᵥ w‖ := by
  intro w
  set x := (μ • (1 : Matrix (W ⊕ Z) (W ⊕ Z) ℂ) - fromBlocks (a • 1) 0 0 E) *ᵥ w with hx
  have e : μ • (1 : Matrix (W ⊕ Z) (W ⊕ Z) ℂ) - fromBlocks (a • 1) 0 0 E =
      fromBlocks ((μ - a) • 1) 0 0 (μ • 1 - E) := by
    rw [← fromBlocks_one, fromBlocks_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, sub_smul]
  have hx1 : ∀ i, x (Sum.inl i) = (μ - a) * w (Sum.inl i) := fun i => by
    rw [hx, e, fromBlocks_mulVec]
    simp [smul_mulVec]
  have hx2 : ∀ j, x (Sum.inr j) = ((μ • 1 - E) *ᵥ (w ∘ Sum.inr)) j := fun j => by
    rw [hx, e, fromBlocks_mulVec]
    simp
  have hK0 : 0 ≤ max r⁻¹ KE := le_max_of_le_left (inv_nonneg.2 hr.le)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))).2 fun i => ?_
  cases i with
  | inl i =>
    have h1 : ‖x (Sum.inl i)‖ ≤ ‖x‖ := norm_le_pi_norm x _
    rw [hx1, norm_mul] at h1
    have h2 : r * ‖w (Sum.inl i)‖ ≤ ‖x‖ :=
      (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans h1
    calc ‖w (Sum.inl i)‖ ≤ r⁻¹ * ‖x‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]; exact h2
      _ ≤ max r⁻¹ KE * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  | inr j =>
    have h2 : ‖(μ • (1 : Matrix Z Z ℂ) - E) *ᵥ (w ∘ Sum.inr)‖ ≤ ‖x‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
        rw [← hx2]; exact norm_le_pi_norm x _
    calc ‖w (Sum.inr j)‖ ≤ ‖w ∘ Sum.inr‖ := norm_le_pi_norm (w ∘ Sum.inr) j
      _ ≤ KE * ‖(μ • (1 : Matrix Z Z ℂ) - E) *ᵥ (w ∘ Sum.inr)‖ := hE _
      _ ≤ max r⁻¹ KE * ‖x‖ := mul_le_mul (le_max_right _ _) h2 (norm_nonneg _) hK0

/-- A resolvent bound survives a perturbation `‖S − S₀‖ ≤ δ` with `2Kδ ≤ 1`, at the price of a
factor `2`. -/
@[tmio T, powerlib_foundation] theorem resolvent_perturb {S S0 : Matrix Z Z ℂ} {μ : ℂ}
    {K δ : ℝ} (h0 : ∀ w : Z → ℂ, ‖w‖ ≤ K * ‖(μ • (1 : Matrix Z Z ℂ) - S0) *ᵥ w‖) (hK : 0 ≤ K)
    (hS : ‖S - S0‖ ≤ δ) (hδ : 2 * K * δ ≤ 1) :
    ∀ w : Z → ℂ, ‖w‖ ≤ 2 * K * ‖(μ • (1 : Matrix Z Z ℂ) - S) *ᵥ w‖ := by
  intro w
  have e : (μ • (1 : Matrix Z Z ℂ) - S0) *ᵥ w = (μ • 1 - S) *ᵥ w + (S - S0) *ᵥ w := by
    rw [← add_mulVec]; congr 1; abel
  have h1 := h0 w
  rw [e] at h1
  have h2 : ‖(S - S0) *ᵥ w‖ ≤ δ * ‖w‖ :=
    (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have h3 : K * ‖(μ • (1 : Matrix Z Z ℂ) - S) *ᵥ w + (S - S0) *ᵥ w‖ ≤
      K * ‖(μ • (1 : Matrix Z Z ℂ) - S) *ᵥ w‖ + K * (δ * ‖w‖) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl h2)) hK
  have h4 : K * (δ * ‖w‖) ≤ ‖w‖ / 2 := by
    have := mul_le_mul_of_nonneg_right hδ (norm_nonneg w)
    linarith only [this]
  linarith only [h1, h3, h4]

/-! ### The monodromy in the frame `e^{tA₀}` -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The exponential of a block-diagonal matrix is block diagonal (`NormedSpace.map_exp` along
`(A, D) ↦ diag(A, D)`). -/
@[tmio T, powerlib_foundation] theorem exp_fromBlocks_zero {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    NormedSpace.exp (fromBlocks A 0 0 D) =
      fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp D) := by
  let φ : Matrix m m ℂ × Matrix n n ℂ →+* Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    { toFun := fun p => fromBlocks p.1 0 0 p.2
      map_one' := fromBlocks_one
      map_mul' := fun p q => by simp [fromBlocks_multiply]
      map_zero' := by simp
      map_add' := fun p q => by simp [fromBlocks_add] }
  have hφ : Continuous φ :=
    Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd
  have h := NormedSpace.map_exp φ hφ (A, D)
  have h1 : (NormedSpace.exp (A, D)).1 = NormedSpace.exp A :=
    NormedSpace.map_exp (RingHom.fst (Matrix m m ℂ) (Matrix n n ℂ)) continuous_fst (A, D)
  have h2 : (NormedSpace.exp (A, D)).2 = NormedSpace.exp D :=
    NormedSpace.map_exp (RingHom.snd (Matrix m m ℂ) (Matrix n n ℂ)) continuous_snd (A, D)
  calc NormedSpace.exp (fromBlocks A 0 0 D) = φ (NormedSpace.exp (A, D)) := h.symm
    _ = fromBlocks (NormedSpace.exp (A, D)).1 0 0 (NormedSpace.exp (A, D)).2 := rfl
    _ = _ := by rw [h1, h2]

/-- First-order expansion of the monodromy in the frame `e^{tA₀}`, without periodicity:
`Φ_ε(T) = e^{TA₀}(I + ε ∫₀ᵀ e^{−sA₀} F(s) e^{sA₀} ds) + O(ε²)`. -/
@[tmio T, powerlib_foundation] theorem monodromy_exp_frame (A0 : Matrix X X ℝ)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ}
    (hT : 0 < T) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 →
      ‖Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0 - expS A0 T *
        (1 + ε • ∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s)‖ ≤ C * ε ^ 2 := by
  set Fz : ℝ → Matrix X X ℝ := fun t => expS A0 (-clampT T t) * F (clampT T t) *
    expS A0 (clampT T t) with hFz
  have hneg : Continuous fun t => expS A0 (-t) :=
    (BlockAveraging.continuous_expS A0).comp continuous_neg
  have hFzc : Continuous Fz :=
    ((hneg.mul hF).mul (BlockAveraging.continuous_expS A0)).comp
      (BlockAveraging.continuous_clampT T)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    ((hneg.mul hF).mul (BlockAveraging.continuous_expS A0)).continuousOn
  have hMb : ∀ t, ‖Fz t‖ ≤ max M 0 := fun t =>
    (hM _ (BlockAveraging.clampT_mem hT.le t)).trans (le_max_left _ _)
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hneg.norm.add (BlockAveraging.continuous_expS A0).norm).continuousOn
  set CP' := max CP 0 with hCP'
  have hCPb : ∀ t ∈ Icc 0 T, ‖expS A0 (-t)‖ ≤ CP' ∧ ‖expS A0 t‖ ≤ CP' := fun t ht => by
    have h : ‖‖expS A0 (-t)‖ + ‖expS A0 t‖‖ ≤ CP := hCP t ht
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    exact ⟨by linarith [norm_nonneg (expS A0 t), le_max_left CP 0],
      by linarith [norm_nonneg (expS A0 (-t)), le_max_left CP 0]⟩
  set MG := CP' * max CR 0 * CP' with hMG
  set Gz : ℝ → ℝ → Matrix X X ℝ := fun ε t => expS A0 (-clampT T t) * Rm ε (clampT T t) *
    expS A0 (clampT T t) with hGz
  have hGb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Gz ε t‖ ≤ MG := fun ε hε hε1 t => by
    obtain ⟨h1, h2⟩ := hCPb _ (BlockAveraging.clampT_mem hT.le t)
    have hR := (hRb ε hε hε1 (clampT T t)).trans (le_max_left CR 0)
    calc ‖Gz ε t‖ ≤ ‖expS A0 (-clampT T t)‖ * ‖Rm ε (clampT T t)‖ *
          ‖expS A0 (clampT T t)‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ CP' * max CR 0 * CP' := by gcongr
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, Fz t with hFbar
  have havg : ∫ t in (0 : ℝ)..T, Fz t = T • Fbar := by
    rw [hFbar, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hint : ∫ t in (0 : ℝ)..T, Fz t = ∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT.le] at hs
    simp only [hFz, BlockAveraging.clampT_of_mem hs]
  set K := (max M 0 + MG) * T * ((max M 0 + MG) * T * (‖(1 : Matrix X X ℝ)‖ *
    Real.exp ((max M 0 + MG) * T))) + T * MG with hK
  refine ⟨‖expS A0 T‖ * K, by rw [hK, hMG]; positivity, fun ε hε hε1 hεε1 => ?_⟩
  have hGc : Continuous (Gz ε) :=
    ((hneg.mul (hRc ε hε hεε1)).mul (BlockAveraging.continuous_expS A0)).comp
      (BlockAveraging.continuous_clampT T)
  have hexp := Averaging.monodromy_expansion_pert hFzc hGc hMb (hGb ε hε hεε1)
    (le_max_right _ _) (by rw [hMG]; positivity) hT.le havg hε.le hε1
  have hcont : Continuous fun t => A0 + ε • F t + ε ^ 2 • Rm ε t :=
    (continuous_const.add (hF.const_smul ε)).add ((hRc ε hε hεε1).const_smul (ε ^ 2))
  have hframe := Periodic.transition_frame (F := fun t => ε • (Fz t + ε • Gz ε t)) hcont
    ((hFzc.add (hGc.const_smul ε)).const_smul ε) hT.le
    (fun r _ => BlockAveraging.hasDerivAt_expS A0 r) (fun r hr => by
      simp only [hFz, hGz, BlockAveraging.clampT_of_mem hr]
      have h1 := (BlockAveraging.expS_mul_neg A0 r).1
      rw [BlockAveraging.expS_comm]
      simp only [smul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
        ← Matrix.mul_assoc, h1, Matrix.one_mul, smul_smul, sq, add_assoc])
    (by simp [expS])
  have hmono : Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0 =
      expS A0 T * Periodic.monodromy (fun t => ε • (Fz t + ε • Gz ε t)) T 0 := by
    simp only [Periodic.monodromy, zero_add]
    exact hframe
  rw [hmono, ← hint, havg, smul_smul, ← Matrix.mul_sub]
  have e : Periodic.monodromy (fun t => ε • (Fz t + ε • Gz ε t)) T 0 - (1 + (ε * T) • Fbar) =
      Periodic.monodromy (fun t => ε • (Fz t + ε • Gz ε t)) T 0 - 1 - (ε * T) • Fbar := by abel
  rw [e]
  calc _ ≤ ‖expS A0 T‖ *
        ‖Periodic.monodromy (fun t => ε • (Fz t + ε • Gz ε t)) T 0 - 1 - (ε * T) • Fbar‖ :=
        norm_mul_le _ _
    _ ≤ ‖expS A0 T‖ * (ε ^ 2 * K) :=
        mul_le_mul_of_nonneg_left (hexp.trans_eq (by rw [hK])) (norm_nonneg _)
    _ = ‖expS A0 T‖ * K * ε ^ 2 := by ring

/-! ### Modal coordinates: two critical pairs and a stable block -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The complex modal form `diag(jα₁, jα₂ | −jα₁, −jα₂ | A_s)` of a real matrix with two simple
critical pairs `±jα₁`, `±jα₂` and a real remainder `A_s`. -/
def modalForm (α : Fin 2 → ℝ) (As : Matrix Y Y ℝ) :
    Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ :=
  fromBlocks (diagonal fun i => (α i : ℂ) * I) 0 0
    (fromBlocks (diagonal fun i => -((α i : ℂ) * I)) 0 0 (As.map (algebraMap ℝ ℂ)))

/-- `exp(diag d) = diag(e^{d_i})` for any finite index type (`Matrix.exp_diagonal`, entrywise). -/
@[tmio T, powerlib_foundation] theorem exp_diagonal_apply {κ : Type*} [Fintype κ]
    [DecidableEq κ] (d : κ → ℂ) :
    NormedSpace.exp (diagonal d) = diagonal fun i => Complex.exp (d i) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : κ => ℂ) i) (continuous_apply i) d

@[tmio T, powerlib_foundation] theorem exp_modalForm (α : Fin 2 → ℝ) (As : Matrix Y Y ℝ)
    (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • modalForm α As) =
      fromBlocks (diagonal fun i => Complex.exp ((α i * t : ℝ) * I)) 0 0
        (fromBlocks (diagonal fun i => Complex.exp (-((α i * t : ℝ) * I))) 0 0
          ((expS As t).map (algebraMap ℝ ℂ))) := by
  rw [modalForm, fromBlocks_smul, smul_zero, smul_zero, fromBlocks_smul, smul_zero, smul_zero,
    exp_fromBlocks_zero, exp_fromBlocks_zero, ← diagonal_smul, ← diagonal_smul,
    exp_diagonal_apply, exp_diagonal_apply, expS, Periodic.map_exp_smul]
  congr 3
  · funext i; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · funext i; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Any coordinates `P`, `Q` with `P Q = I`, `Q P = I` conjugate the frame:
`Q e^{tA₀} P = e^{t Q A₀ P}`. -/
@[tmio T, powerlib_foundation] theorem map_expS_conj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix X κ ℂ} {Q : Matrix κ X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A0 : Matrix X X ℝ) (t : ℝ) :
    Q * (expS A0 t).map (algebraMap ℝ ℂ) * P =
      NormedSpace.exp ((t : ℂ) • (Q * A0.map (algebraMap ℝ ℂ) * P)) := by
  set B := Q * A0.map (algebraMap ℝ ℂ) * P with hB
  have hA' : A0.map (algebraMap ℝ ℂ) = P * B * Q := by
    rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc,
      hPQ, Matrix.mul_one]
  rw [expS, Periodic.map_exp_smul, hA', show (t : ℂ) • (P * B * Q) = P * ((t : ℂ) • B) * Q by
    rw [Matrix.mul_smul, Matrix.smul_mul], BlockAveraging.exp_conj hPQ hQP, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP, Matrix.mul_one]

/-- In modal coordinates (`Q A₀ P = modalForm α A_s`, `P Q = I`, `Q P = I`) the frame `e^{tA₀}` is
`e^{t modalForm}`. -/
@[tmio T, powerlib_foundation] theorem modal_expS {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ}
    {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) (t : ℝ) :
    Q * (expS A0 t).map (algebraMap ℝ ℂ) * P = NormedSpace.exp ((t : ℂ) • modalForm α As) := by
  rw [map_expS_conj hPQ hQP, hA]

/-- The averaged cluster block `S̄_ij = T⁻¹ ∫₀ᵀ e^{j(α_j − α_i)s} (Q F(s) P)_ij ds` of a modulation
`F` in modal coordinates `P`, `Q`. -/
def slowAvg {ι : Type*} (Q : Matrix (Fin 2 ⊕ ι) X ℂ) (P : Matrix X (Fin 2 ⊕ ι) ℂ)
    (F : ℝ → Matrix X X ℝ) (α : Fin 2 → ℝ) (T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (T : ℂ)⁻¹ * ∫ s in (0 : ℝ)..T, Complex.exp (((α j - α i) * s : ℝ) * I) *
    (Q * (F s).map (algebraMap ℝ ℂ) * P) (Sum.inl i) (Sum.inl j)

omit [DecidableEq X] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem fromBlocks_diagonal_mul_apply {ι : Type*}
    [Fintype ι] (d d' : Fin 2 → ℂ) (D D' : Matrix ι ι ℂ)
    (N : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℂ) (i j : Fin 2) :
    (fromBlocks (diagonal d) 0 0 D * N * fromBlocks (diagonal d') 0 0 D') (Sum.inl i)
      (Sum.inl j) = d i * N (Sum.inl i) (Sum.inl j) * d' j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply]

/-- An entry of the modal average is the integral of the entry:
`(Q (∫₀ᵀ e^{−sA₀} F e^{sA₀}) P)_ab = ∫₀ᵀ ((Q e^{−sA₀} P)(Q F P)(Q e^{sA₀} P))_ab` (`P Q = I`). -/
@[tmio T, powerlib_foundation] theorem modal_integral_apply {κ : Type*} [Fintype κ]
    {P : Matrix X κ ℂ} {Q : Matrix κ X ℂ} (hPQ : P * Q = 1) (A0 : Matrix X X ℝ)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) (T : ℝ) (a b : κ) :
    (Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P) a b =
      ∫ s in (0 : ℝ)..T, ((Q * (expS A0 (-s)).map (algebraMap ℝ ℂ) * P) *
        (Q * (F s).map (algebraMap ℝ ℂ) * P) * (Q * (expS A0 s).map (algebraMap ℝ ℂ) * P)) a b := by
  let L : Matrix X X ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (Q * M.map (algebraMap ℝ ℂ) * P) a b
      map_add' := fun M N => by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by
        have : (r • M).map (algebraMap ℝ ℂ) = (r : ℂ) • M.map (algebraMap ℝ ℂ) := by
          ext; simp
        simp only [RingHom.id_apply]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          Complex.real_smul] }
  have hc : Continuous fun s => expS A0 (-s) * F s * expS A0 s :=
    ((((BlockAveraging.continuous_expS A0).comp continuous_neg).mul hF).mul
      (BlockAveraging.continuous_expS A0))
  have h := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  change L _ = _
  refine h.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
  change (Q * (expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P) a b = _
  have e : Q * (expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P =
      (Q * (expS A0 (-s)).map (algebraMap ℝ ℂ) * P) * (Q * (F s).map (algebraMap ℝ ℂ) * P) *
        (Q * (expS A0 s).map (algebraMap ℝ ℂ) * P) := by
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul, ← Matrix.mul_assoc P Q, hPQ,
      Matrix.one_mul]
  rw [e]

/-- The cluster block of the modal average `Q (∫₀ᵀ e^{−sA₀} F e^{sA₀}) P` is `T S̄`. -/
@[tmio T, powerlib_foundation] theorem modal_average {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ}
    {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) {T : ℝ} (hT : T ≠ 0) :
    (Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) *
      P).toBlocks₁₁ = (T : ℂ) • slowAvg Q P F α T := by
  ext i j
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  simp only [toBlocks₁₁, of_apply, slowAvg, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hT', one_mul]
  rw [modal_integral_apply hPQ A0 hF]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [modal_expS hPQ hQP hA, modal_expS hPQ hQP hA, exp_modalForm, exp_modalForm,
    fromBlocks_diagonal_mul_apply]
  rw [mul_comm, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem fromBlocks_scalar_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c ε : ℂ) (D0 : Matrix ι ι ℂ) (N R : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℂ) :
    fromBlocks (c • 1) 0 0 D0 * (1 + ε • N) + R =
      fromBlocks (c • (1 + ε • N.toBlocks₁₁) + R.toBlocks₁₁) ((c * ε) • N.toBlocks₁₂ + R.toBlocks₁₂)
        (ε • (D0 * N.toBlocks₂₁) + R.toBlocks₂₁) (D0 + ε • (D0 * N.toBlocks₂₂) + R.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks N, ← fromBlocks_toBlocks R]
  rw [fromBlocks_smul, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply, fromBlocks_add]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, smul_zero,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_add, smul_smul, mul_comm ε c]

/-- The monodromy in modal coordinates: with `c = e^{jα₁T} = e^{jα₂T}`, `Q Φ_ε(T) P` has blocks
`c(I + εT S̄) + O(ε²)`, `O(ε)`, `O(ε)` and `D₀ + O(ε)`, `D₀ = diag(e^{−jα₁T}, e^{−jα₂T}, e^{TA_s})`
(`monodromy_exp_frame`, `modal_expS`, `modal_average`). -/
@[tmio T, powerlib_foundation] theorem modal_blocks {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ}
    {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ} (hT : 0 < T)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c : ℂ}
    (hc : ∀ i, Complex.exp ((α i * T : ℝ) * I) = c) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (Pb : Matrix (Fin 2) (Fin 2) ℂ)
      (Qb : Matrix (Fin 2) (Fin 2 ⊕ Y) ℂ) (Rb : Matrix (Fin 2 ⊕ Y) (Fin 2) ℂ)
      (Sb : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ),
      Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
          (algebraMap ℝ ℂ) * P = fromBlocks Pb Qb Rb Sb ∧
        ‖Pb - c • (1 + ((ε * T : ℝ) : ℂ) • slowAvg Q P F α T)‖ ≤ C * ε ^ 2 ∧
        ‖Qb‖ ≤ C * ε ∧ ‖Rb‖ ≤ C * ε ∧
        ‖Sb - fromBlocks (diagonal fun i => Complex.exp (-((α i * T : ℝ) * I))) 0 0
          ((expS As T).map (algebraMap ℝ ℂ))‖ ≤ C * ε := by
  obtain ⟨C0, hC0, hexp⟩ := monodromy_exp_frame A0 hF hT hRc hRb
  set N := ∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s with hN
  set Nt := Q * N.map (algebraMap ℝ ℂ) * P with hNt
  set D0 := fromBlocks (diagonal fun i => Complex.exp (-((α i * T : ℝ) * I))) 0 0
    ((expS As T).map (algebraMap ℝ ℂ)) with hD0
  have hM0 : Q * (expS A0 T).map (algebraMap ℝ ℂ) * P = fromBlocks (c • 1) 0 0 D0 := by
    rw [modal_expS hPQ hQP hA, exp_modalForm, hD0, Matrix.smul_one_eq_diagonal]
    simp only [hc]
  have h11 : Nt.toBlocks₁₁ = (T : ℂ) • slowAvg Q P F α T := modal_average hPQ hQP hA hF hT.ne'
  obtain ⟨nb11, nb12, nb21, nb22⟩ := BlockAveraging.norm_toBlocks_le Nt
  set K := ‖Q‖ * ‖P‖ * C0 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + (1 + ‖D0‖) * ‖Nt‖, by positivity, fun ε hε hε1 hεε1 => ?_⟩
  set Φ := Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0 with hΦ
  set R2 := Φ - expS A0 T * (1 + ε • N) with hR2
  have hR2n : ‖R2‖ ≤ C0 * ε ^ 2 := hexp ε hε hε1 hεε1
  set R' := Q * R2.map (algebraMap ℝ ℂ) * P with hR'
  have hR'n : ‖R'‖ ≤ K * ε ^ 2 := by
    rw [hR']
    calc ‖Q * R2.map (algebraMap ℝ ℂ) * P‖ ≤ ‖Q‖ * ‖R2.map (algebraMap ℝ ℂ)‖ * ‖P‖ :=
          (linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖Q‖ * (C0 * ε ^ 2) * ‖P‖ := by
          rw [LTI.norm_map_algebraMap]; gcongr
      _ = K * ε ^ 2 := by rw [hK]; ring
  have hM : Q * Φ.map (algebraMap ℝ ℂ) * P =
      fromBlocks (c • 1) 0 0 D0 * (1 + (ε : ℂ) • Nt) + R' := by
    have hmap : ∀ A B : Matrix X X ℝ, (A + B).map (algebraMap ℝ ℂ) =
        A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := fun A B =>
      Matrix.map_add _ (map_add _) A B
    have e1 : Φ = expS A0 T + ε • (expS A0 T * N) + R2 := by
      rw [hR2, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; abel
    have hsm : (ε • (expS A0 T * N)).map (algebraMap ℝ ℂ) =
        (ε : ℂ) • ((expS A0 T).map (algebraMap ℝ ℂ) * N.map (algebraMap ℝ ℂ)) := by
      rw [← Matrix.map_mul]; ext i j; simp
    have e3 : Q * ((expS A0 T).map (algebraMap ℝ ℂ) * N.map (algebraMap ℝ ℂ)) * P =
        (Q * (expS A0 T).map (algebraMap ℝ ℂ) * P) * Nt := by
      rw [hNt]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
    rw [e1, hmap, hmap, hsm, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, e3, hM0, ← hR', Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul]
  rw [hM, fromBlocks_scalar_mul]
  obtain ⟨rb11, rb12, rb21, rb22⟩ := BlockAveraging.norm_toBlocks_le R'
  have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 (by norm_num)
  have hKε : K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hε2 hK0
  have hεc : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hcn : ‖c‖ = 1 := by rw [← hc 0, Complex.norm_exp_ofReal_mul_I]
  have hdn : 0 ≤ ‖D0‖ * ‖Nt‖ * ε :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hε.le
  have hn : 0 ≤ ‖Nt‖ * ε := mul_nonneg (norm_nonneg _) hε.le
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [h11, smul_smul, show (ε : ℂ) * T = ((ε * T : ℝ) : ℂ) by push_cast; ring,
      add_sub_cancel_left]
    refine rb11.trans (hR'n.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)))
    linarith only [mul_nonneg (mul_nonneg (norm_nonneg D0) (norm_nonneg Nt)) le_rfl,
      mul_nonneg (norm_nonneg D0) (norm_nonneg Nt), norm_nonneg Nt]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, hcn, hεc, one_mul]
    have := mul_le_mul_of_nonneg_left nb12 hε.le
    linarith only [rb12.trans hR'n, this, hKε, hdn, hn]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hεc]
    have h1 : ‖D0 * Nt.toBlocks₂₁‖ ≤ ‖D0‖ * ‖Nt‖ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left nb21 (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left h1 hε.le
    linarith only [rb21.trans hR'n, this, hKε, hdn, hn]
  · rw [add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hεc]
    have h1 : ‖D0 * Nt.toBlocks₂₂‖ ≤ ‖D0‖ * ‖Nt‖ :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left nb22 (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left h1 hε.le
    linarith only [rb22.trans hR'n, this, hKε, hdn, hn]

/-! ### Floquet stability and instability in modal coordinates -/

/-- The cluster multiplier has modulus one, and the complementary block of `e^{T modalForm}` is
`D₀ = diag(c̄ I, e^{TA_s})`. -/
@[tmio T, powerlib_foundation] theorem modal_diag {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ} {T : ℝ}
    {c : ℂ} (hc : ∀ i, Complex.exp ((α i * T : ℝ) * I) = c) :
    ‖c‖ = 1 ∧ fromBlocks (diagonal fun i => Complex.exp (-((α i * T : ℝ) * I))) 0 0
      ((expS As T).map (algebraMap ℝ ℂ)) =
        fromBlocks (starRingEnd ℂ c • 1) 0 0 ((expS As T).map (algebraMap ℝ ℂ)) := by
  refine ⟨by rw [← hc 0, Complex.norm_exp_ofReal_mul_I], ?_⟩
  rw [Matrix.smul_one_eq_diagonal]
  congr 2
  funext i
  rw [← hc i, ← Complex.exp_conj]
  congr 1
  simp

/-- The stable-block resolvent: with `ρ(e^{TA_s}) < 1`, a resolvent bound for
`D₀ = diag(c̄ I, e^{TA_s})` at every `|μ| ≥ 1` at distance `≥ |c − c̄|/2` from `c̄`. -/
@[tmio T, powerlib_foundation] theorem modal_resolvent {As : Matrix Y Y ℝ} {T : ℝ} {c : ℂ}
    (hcc : starRingEnd ℂ c ≠ c)
    (hρ : spectralRadius ℂ ((expS As T).map (algebraMap ℝ ℂ)) < 1) :
    ∃ K, 0 ≤ K ∧ ∀ μ : ℂ, 1 ≤ ‖μ‖ → ‖c - starRingEnd ℂ c‖ / 2 ≤ ‖μ - starRingEnd ℂ c‖ →
      ∀ w : Fin 2 ⊕ Y → ℂ, ‖w‖ ≤ K * ‖(μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) -
        fromBlocks (starRingEnd ℂ c • 1) 0 0 ((expS As T).map (algebraMap ℝ ℂ))) *ᵥ w‖ := by
  obtain ⟨m, -, hm⟩ := LTI.exists_pow_norm_lt_one (expS As T) hρ
  have hm' : ‖((expS As T).map (algebraMap ℝ ℂ)) ^ m‖ < 1 := by
    rw [← Matrix.map_pow, LTI.norm_map_algebraMap]; exact hm
  obtain ⟨KE, hKE, hres⟩ := resolvent_le_of_pow hm'
  have hr : 0 < ‖c - starRingEnd ℂ c‖ / 2 := by
    have : c - starRingEnd ℂ c ≠ 0 := sub_ne_zero.2 hcc.symm
    positivity
  exact ⟨_, le_max_of_le_left (inv_nonneg.2 hr.le), fun μ hμ hμr =>
    resolvent_fromBlocks hr hμr (hres μ hμ)⟩

/-- An injective square matrix has a resolvent bound: `‖w‖ ≤ K ‖M w‖` (`K = ‖M⁻¹‖`). -/
@[tmio T, powerlib_foundation] theorem exists_bound_of_injective {M : Matrix Z Z ℂ}
    (h : ∀ v, M *ᵥ v = 0 → v = 0) :
    ∃ K, 0 ≤ K ∧ ∀ w : Z → ℂ, ‖w‖ ≤ K * ‖M *ᵥ w‖ := by
  have hdet : M.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (h v hMv)
  refine ⟨‖M⁻¹‖, norm_nonneg _, fun w => ?_⟩
  calc ‖w‖ = ‖M⁻¹ *ᵥ (M *ᵥ w)‖ := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    _ ≤ ‖M⁻¹‖ * ‖M *ᵥ w‖ := linfty_opNorm_mulVec _ _

/-- The non-resonance of the stable block, `c ∉ σ(e^{TA_s})`, follows from `ρ(e^{TA_s}) < 1`
for `|c| = 1`. -/
@[tmio T, powerlib_foundation] theorem nonres_of_spectralRadius {E : Matrix Z Z ℂ}
    (hρ : spectralRadius ℂ E < 1) {c : ℂ} (hc : ‖c‖ = 1) : ∀ v, E *ᵥ v = c • v → v = 0 := by
  intro v hv
  by_contra h0
  have := (LTI.spectralRadius_lt_one_iff_eig E).1 hρ c v h0 hv
  rw [hc] at this
  exact lt_irrefl _ this

/-- The resolvent of `D₀ = diag(c̄ I, e^{TA_s})` at `c` alone, from `c ≠ c̄` and the non-resonance
`c ∉ σ(e^{TA_s})`; no contraction of the stable block is needed. -/
@[tmio T, powerlib_foundation] theorem modal_resolvent_at {As : Matrix Y Y ℝ} {T : ℝ} {c : ℂ}
    (hcc : starRingEnd ℂ c ≠ c)
    (hnr : ∀ v, (expS As T).map (algebraMap ℝ ℂ) *ᵥ v = c • v → v = 0) :
    ∃ K, 0 ≤ K ∧ ∀ w : Fin 2 ⊕ Y → ℂ, ‖w‖ ≤ K * ‖(c • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) -
      fromBlocks (starRingEnd ℂ c • 1) 0 0 ((expS As T).map (algebraMap ℝ ℂ))) *ᵥ w‖ := by
  refine exists_bound_of_injective fun v hv => ?_
  have hl : ∀ i, v (Sum.inl i) = 0 := fun i => by
    have h := congrFun hv (Sum.inl i)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero] at h
    rw [Function.comp_apply, ← sub_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hcc.symm)
  have hr : v ∘ Sum.inr = 0 := hnr _ (by
    funext k
    have h := congrFun hv (Sum.inr k)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_add] at h
    rw [Pi.smul_apply, smul_eq_mul]
    exact (sub_eq_zero.1 h).symm)
  funext x
  rcases x with i | k
  · exact hl i
  · exact congrFun hr k

/-- **Stability in modal coordinates.** With the critical multipliers `e^{jα₁T} = e^{jα₂T} = c`
non-real, `ρ(e^{TA_s}) < 1` and the averaged cluster block `S̄` (`slowAvg`) Hurwitz, every Floquet
multiplier of `A₀ + εF(t) + ε²R_ε(t)` lies inside the unit circle for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem modal_stable {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ}
    {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ} (hT : 0 < T) (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c : ℂ}
    (hc : ∀ i, Complex.exp ((α i * T : ℝ) * I) = c) (hcc : starRingEnd ℂ c ≠ c)
    (hSl : ∀ ν : ℂ, (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - slowAvg Q P F α T).det = 0 → ν.re < 0)
    (hρ : spectralRadius ℂ ((expS As T).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨C, hC, hblk⟩ := modal_blocks hPQ hQP hA hF hT hRc hRb hc
  obtain ⟨hcn, hD0⟩ := modal_diag (As := As) hc
  obtain ⟨K0, hK0, hres⟩ := modal_resolvent hcc hρ
  set r := ‖c - starRingEnd ℂ c‖ / 2 with hr
  have h := BlockAveraging.cluster_stable (Z := Fin 2 ⊕ Y) hT hSl hC
    (mul_nonneg zero_le_two hK0)
  have hfar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) *ᵥ v = μ • v → r ≤ ‖μ - starRingEnd ℂ c‖ → ‖μ‖ < 1 := by
    filter_upwards [h, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1,
      Ioo_mem_nhdsGT (show 0 < 1 / (2 * K0 * C + 1) by positivity)] with ε hε ⟨hε0, hεo⟩
      ⟨_, hεe⟩ ⟨_, hεK⟩
    intro μ v hv hμv hμr
    by_contra hlt
    rw [not_lt] at hlt
    obtain ⟨Pb, Qb, Rb, Sb, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
    rw [hD0] at hS
    have hw : fromBlocks Pb Qb Rb Sb *ᵥ (Q *ᵥ v) = μ • (Q *ᵥ v) := by
      rw [← heq, mulVec_mulVec, Matrix.mul_assoc, hPQ, Matrix.mul_one, ← mulVec_mulVec, hμv,
        mulVec_smul]
    have hw0 : Q *ᵥ v ≠ 0 := fun h0 => hv (by
      rw [← one_mulVec v, ← hPQ, ← mulVec_mulVec, h0, mulVec_zero])
    have hδ : 2 * K0 * (C * ε) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hεK
      have := mul_nonneg (mul_nonneg hK0 hC) hε0.le
      linarith only [hεK, this, hε0]
    have hSres := resolvent_perturb (hres μ hlt hμr) hK0 hS hδ
    exact absurd (hε c hcn Pb Qb Rb Sb hP hQ hR μ (Q *ᵥ v) hw0 hw hSres) (not_lt.2 hlt)
  filter_upwards [hfar] with ε hε
  intro μ v hv hμv
  by_cases hμr : r ≤ ‖μ - starRingEnd ℂ c‖
  · exact hε μ v hv hμv hμr
  · rw [not_le] at hμr
    have hv' : (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) *ᵥ star v = starRingEnd ℂ μ • star v := by
      rw [Modal.complexify_mulVec_star, hμv, star_smul, Complex.star_def]
    have hfar' : r ≤ ‖starRingEnd ℂ μ - starRingEnd ℂ c‖ := by
      rw [← map_sub, Complex.norm_conj]
      have := norm_sub_le_norm_sub_add_norm_sub c μ (starRingEnd ℂ c)
      rw [norm_sub_rev c μ] at this
      linarith only [this, hμr, hr]
    have := hε _ _ (star_ne_zero.2 hv) hv' hfar'
    rwa [Complex.norm_conj] at this

/-- **Instability in modal coordinates**, with the unstable eigenvector: if `S̄` has an
eigenvalue `λ` with `Re λ > 0`, then for all small `ε > 0` the monodromy has a multiplier
`|μ| > 1` whose eigenvector is `P w` with `‖w_rest‖ ≤ C_v ε ‖w_cluster‖` (it lies within `O(ε)`
of the span of the two cluster columns of `P`) and `‖(S̄ − λ) w_cluster‖ ≤ C_v √ε ‖w_cluster‖`
(its cluster part is an approximate eigenvector of `S̄` for `λ`). The stable block enters only
through the non-resonance `c ∉ σ(e^{TA_s})` (`modal_resolvent_at`; implied by `ρ(e^{TA_s}) < 1`,
`nonres_of_spectralRadius`), so undamped remainders are allowed. -/
@[tmio T, powerlib_foundation] theorem modal_unstable {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ}
    {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ} (hT : 0 < T) (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c : ℂ}
    (hc : ∀ i, Complex.exp ((α i * T : ℝ) * I) = c) (hcc : starRingEnd ℂ c ≠ c) {lam : ℂ}
    (hlam : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - slowAvg Q P F α T).det = 0)
    (hre : 0 < lam.re) (hnr : ∀ v, (expS As T).map (algebraMap ℝ ℂ) *ᵥ v = c • v → v = 0) :
    ∃ Cv : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (w : Fin 2 ⊕ (Fin 2 ⊕ Y) → ℂ), 1 < ‖μ‖ ∧
      w ∘ Sum.inl ≠ 0 ∧ ‖w ∘ Sum.inr‖ ≤ Cv * ε * ‖w ∘ Sum.inl‖ ∧
      ‖(slowAvg Q P F α T - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (w ∘ Sum.inl)‖ ≤
        Cv * √ε * ‖w ∘ Sum.inl‖ ∧
      (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) *ᵥ (P *ᵥ w) = μ • (P *ᵥ w) := by
  obtain ⟨C, hC, hblk⟩ := modal_blocks hPQ hQP hA hF hT hRc hRb hc
  obtain ⟨hcn, hD0⟩ := modal_diag (As := As) hc
  obtain ⟨K0, hK0, hres⟩ := modal_resolvent_at hcc hnr
  obtain ⟨Cv, h⟩ := cluster_unstable (Z := Fin 2 ⊕ Y) hT hlam hre hC hK0
  refine ⟨Cv, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεo⟩ ⟨_, hεe⟩
  obtain ⟨Pb, Qb, Rb, Sb, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
  rw [hD0] at hS
  obtain ⟨μ, w, hw0, hw, hμ, hwn, hwr⟩ := hε c hcn Pb Qb Rb Sb _ hP hQ hR hS hres
  refine ⟨μ, w, hμ, hw0, hwn, hwr, ?_⟩
  rw [← heq] at hw
  calc _ = P *ᵥ ((Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) * P) *ᵥ w) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ,
          Matrix.one_mul]
    _ = μ • (P *ᵥ w) := by rw [hw, mulVec_smul]

/-! ### A single harmonic: the slow flow of the sum and difference resonances -/

/-- Orthogonality of the harmonics over a period: `∫₀^{2π/ω} e^{jmωs} ds` is `2π/ω` for `m = 0`
and `0` otherwise. -/
@[tmio T, powerlib_foundation] theorem integral_harm {ω : ℝ} (hω : ω ≠ 0) (m : ℤ) :
    ∫ s in (0 : ℝ)..2 * Real.pi / ω, Complex.exp ((m * ω * s : ℝ) * I) =
      if m = 0 then ((2 * Real.pi / ω : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : ((m * ω : ℝ) : ℂ) * I ≠ 0 := by
      have : ((m * ω : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (Int.cast_ne_zero.mpr hm) hω
      exact mul_ne_zero this I_ne_zero
    have h := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi / ω) hc
    have e : (fun s : ℝ => Complex.exp ((m * ω * s : ℝ) * I)) =
        fun s : ℝ => Complex.exp (((m * ω : ℝ) : ℂ) * I * s) := by
      funext s; congr 1; push_cast; ring
    rw [e, h]
    have h1 : Complex.exp (((m * ω : ℝ) : ℂ) * I * ((2 * Real.pi / ω : ℝ) : ℂ)) = 1 := by
      have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
      rw [show ((m * ω : ℝ) : ℂ) * I * ((2 * Real.pi / ω : ℝ) : ℂ) = m * (2 * Real.pi * I) by
        push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1]
    simp

omit [Fintype X] [DecidableEq X] in
/-- `Re{A₁ e^{jωt}} = ½(e A₁ + ē Ā₁)` with `e = e^{jωt}`, entrywise. -/
@[tmio T, powerlib_foundation] theorem map_modReal (A : Matrix X X ℂ) (ω t : ℝ) :
    (modReal A ω t).map (algebraMap ℝ ℂ) =
      (1 / 2 : ℂ) • (Complex.exp ((ω * t : ℝ) * I) • A +
        starRingEnd ℂ (Complex.exp ((ω * t : ℝ) * I)) • A.map (starRingEnd ℂ)) := by
  have hre : (Complex.exp ((ω * t : ℝ) * I)).re = Real.cos (ω * t) :=
    Complex.exp_ofReal_mul_I_re _
  have him : (Complex.exp ((ω * t : ℝ) * I)).im = Real.sin (ω * t) :=
    Complex.exp_ofReal_mul_I_im _
  generalize Complex.exp ((ω * t : ℝ) * I) = e at hre him ⊢
  ext i j
  apply Complex.ext <;>
    simp [modReal, NormalForm.pumpRe, hre, him, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- The average over a period of `e^{jnωs}(x + ½(e^{jωs} y + e^{−jωs} z))`: `x` for `n = 0`,
`y/2` for `n = −1`, `z/2` for `n = 1`. -/
@[tmio T, powerlib_foundation] theorem avg_single {ω : ℝ} (hω : ω ≠ 0) (n : ℤ) (x y z : ℂ) :
    ((2 * Real.pi / ω : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi / ω,
      Complex.exp ((n * ω * s : ℝ) * I) * (x + 1 / 2 * (Complex.exp ((ω * s : ℝ) * I) * y +
        starRingEnd ℂ (Complex.exp ((ω * s : ℝ) * I)) * z)) =
      (if n = 0 then x else 0) + (if n + 1 = 0 then y / 2 else 0) +
        (if n - 1 = 0 then z / 2 else 0) := by
  have hpt : ∀ s : ℝ, Complex.exp ((n * ω * s : ℝ) * I) * (x + 1 / 2 *
      (Complex.exp ((ω * s : ℝ) * I) * y + starRingEnd ℂ (Complex.exp ((ω * s : ℝ) * I)) * z)) =
      x * Complex.exp ((n * ω * s : ℝ) * I) +
        y / 2 * Complex.exp (((n + 1 : ℤ) * ω * s : ℝ) * I) +
        z / 2 * Complex.exp (((n - 1 : ℤ) * ω * s : ℝ) * I) := fun s => by
    have h1 : Complex.exp ((n * ω * s : ℝ) * I) * Complex.exp ((ω * s : ℝ) * I) =
        Complex.exp (((n + 1 : ℤ) * ω * s : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((n * ω * s : ℝ) * I) * starRingEnd ℂ (Complex.exp ((ω * s : ℝ) * I)) =
        Complex.exp (((n - 1 : ℤ) * ω * s : ℝ) * I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    linear_combination (y / 2) * h1 + (z / 2) * h2
  have hc : ∀ m : ℤ, Continuous fun s : ℝ => Complex.exp ((m * ω * s : ℝ) * I) := fun m => by
    fun_prop
  simp_rw [hpt]
  have hi : ∀ (m : ℤ) (c : ℂ), IntervalIntegrable
      (fun s : ℝ => c * Complex.exp ((m * ω * s : ℝ) * I)) MeasureTheory.volume 0
        (2 * Real.pi / ω) := fun m c => (continuous_const.mul (hc m)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi n x).add (hi (n + 1) (y / 2))) (hi (n - 1) (z / 2)),
    intervalIntegral.integral_add (hi n x) (hi (n + 1) (y / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_harm hω, integral_harm hω, integral_harm hω]
  have hT : ((2 * Real.pi / ω : ℝ) : ℂ) ≠ 0 := by
    have : 2 * Real.pi / ω ≠ 0 := div_ne_zero (by positivity) hω
    exact_mod_cast this
  have hs : ∀ (m : ℤ) (c : ℂ), ((2 * Real.pi / ω : ℝ) : ℂ)⁻¹ *
      (c * if m = 0 then ((2 * Real.pi / ω : ℝ) : ℂ) else 0) = if m = 0 then c else 0 := by
    intro m c
    split_ifs
    · field_simp
    · simp
  rw [mul_add, mul_add, hs, hs, hs]

omit [DecidableEq X] in
/-- One entry of the single-harmonic average: for a phase `d = nω`, the average over
`T = 2π/ω` of `e^{jds}(Q (A₀' + Re{A₁ e^{jωs}}) P)_ab` is `(Q A₀' P)_ab` for `n = 0`,
`(Q A₁ P)_ab/2` for `n = −1`, `(Q Ā₁ P)_ab/2` for `n = 1`, and `0` otherwise. -/
@[tmio T, powerlib_foundation] theorem avg_entry_single {κ : Type*} (Q : Matrix κ X ℂ)
    (P : Matrix X κ ℂ) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {ω : ℝ} (hω : ω ≠ 0) (a b : κ)
    {d : ℝ} (n : ℤ) (hn : d = n * ω) :
    ((2 * Real.pi / ω : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi / ω,
      Complex.exp ((d * s : ℝ) * I) * (Q * (A0' + modReal A1 ω s).map (algebraMap ℝ ℂ) * P) a b =
      (if n = 0 then (Q * A0'.map (algebraMap ℝ ℂ) * P) a b else 0) +
        (if n + 1 = 0 then (Q * A1 * P) a b / 2 else 0) +
        (if n - 1 = 0 then (Q * A1.map (starRingEnd ℂ) * P) a b / 2 else 0) := by
  rw [← avg_single hω n]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hM : Q * (A0' + modReal A1 ω s).map (algebraMap ℝ ℂ) * P =
      Q * A0'.map (algebraMap ℝ ℂ) * P + (1 / 2 : ℂ) • (Complex.exp ((ω * s : ℝ) * I) •
        (Q * A1 * P) + starRingEnd ℂ (Complex.exp ((ω * s : ℝ) * I)) •
          (Q * A1.map (starRingEnd ℂ) * P)) := by
    rw [Matrix.map_add _ (map_add _), map_modReal]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [hM, hn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

omit [DecidableEq X] in
/-- An entry of the single-harmonic average: with `α_j − α_i = nω`, the entry `(i, j)` of `S̄` is
`(Q A₀' P)_ij` for `n = 0`, `(Q A₁ P)_ij/2` for `n = −1` and `(Q Ā₁ P)_ij/2` for `n = 1`
(`avg_entry_single`). -/
@[tmio T, powerlib_foundation] theorem slowAvg_single_apply {ι : Type*} [Fintype ι]
    (Q : Matrix (Fin 2 ⊕ ι) X ℂ) (P : Matrix X (Fin 2 ⊕ ι) ℂ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {α : Fin 2 → ℝ} {ω : ℝ} (hω : ω ≠ 0) (i j : Fin 2) (n : ℤ)
    (hn : α j - α i = n * ω) :
    slowAvg Q P (fun t => A0' + modReal A1 ω t) α (2 * Real.pi / ω) i j =
      (if n = 0 then (Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl i) (Sum.inl j) else 0) +
        (if n + 1 = 0 then (Q * A1 * P) (Sum.inl i) (Sum.inl j) / 2 else 0) +
        (if n - 1 = 0 then (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl i) (Sum.inl j) / 2
          else 0) :=
  avg_entry_single Q P A0' A1 hω (Sum.inl i) (Sum.inl j) n hn

/-- The eigenvalues of `slowMatrix σ_l σ_m Δ ε c₁ c₂ + jφ I` are the roots of
`charFun σ_l σ_m Δ (ε²c₁c₂/4)` shifted by `jφ` (`Combination.slowMatrix_eigen_iff`). -/
@[tmio T, powerlib_foundation] theorem det_slowMatrix_add (σl σm Δ ε φ : ℝ) (c₁ c₂ ν : ℂ) :
    (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (slowMatrix σl σm Δ ε c₁ c₂ + ((φ : ℂ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).det = 0 ↔
      charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) (ν - φ * I) = 0 := by
  rw [← Combination.slowMatrix_eigen_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, sub_eq_zero,
    sub_smul]
  constructor
  · intro h; rw [h]; abel
  · intro h; rw [h]; abel

omit [DecidableEq X] in
/-- **The single-harmonic slow flow.** For `F(t) = A₀' + Re{A₁ e^{jωt}}` and the resonance
`α₁ − α₂ = ω`, `S̄ = slowMatrix σ_l σ_m Δ 1 c₁ c₂ + jφ I` with `σ_l = −Re(Q A₀' P)₁₁`,
`σ_m = −Re(Q A₀' P)₂₂`, `Δ = Im(Q A₀' P)₂₂ − Im(Q A₀' P)₁₁`,
`φ = (Im(Q A₀' P)₁₁ + Im(Q A₀' P)₂₂)/2`,
`c₁ = (Q A₁ P)₁₂`, `c₂ = (Q Ā₁ P)₂₁`. -/
@[tmio T, powerlib_foundation] theorem slowAvg_single {ι : Type*} [Fintype ι]
    (Q : Matrix (Fin 2 ⊕ ι) X ℂ) (P : Matrix X (Fin 2 ⊕ ι) ℂ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {α : Fin 2 → ℝ} {ω : ℝ} (hω : ω ≠ 0) (hα : α 0 - α 1 = ω)
    {σl σm Δ φ : ℝ} (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im)
    (hφ : φ = (((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im +
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im) / 2) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * A1 * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0)) :
    slowAvg Q P (fun t => A0' + modReal A1 ω t) α (2 * Real.pi / ω) =
      slowMatrix σl σm Δ 1 c₁ c₂ + ((φ : ℂ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h00 := slowAvg_single_apply Q P A0' A1 (α := α) hω 0 0 0 (by simp)
  have h01 := slowAvg_single_apply Q P A0' A1 hω 0 1 (-1) (by push_cast; linarith)
  have h10 := slowAvg_single_apply Q P A0' A1 hω 1 0 1 (by push_cast; linarith)
  have h11 := slowAvg_single_apply Q P A0' A1 (α := α) hω 1 1 0 (by simp)
  subst hσl hσm hΔ hφ hc₁ hc₂
  rw [Matrix.eta_fin_two (slowAvg Q P _ α _), h00, h01, h10, h11]
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [Combination.slowMatrix]
    ring
  · simp [Combination.slowMatrix]
  · simp [Combination.slowMatrix]
  · apply Complex.ext <;> simp [Combination.slowMatrix]
    ring

/-- The resonance `α₁ − α₂ = nω` makes the two critical multipliers `e^{jα_i T}` (`T = 2π/ω`)
equal. -/
@[tmio T, powerlib_foundation] theorem exp_resonant {α : Fin 2 → ℝ} {ω : ℝ} (hω : ω ≠ 0) {n : ℤ}
    (hα : α 0 - α 1 = n * ω) :
    ∀ i, Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I) =
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I) := by
  refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have e : ((α 1 * (2 * Real.pi / ω) : ℝ) : ℂ) * I =
      ((α 0 * (2 * Real.pi / ω) : ℝ) : ℂ) * I + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [show α 1 = α 0 - n * ω by linarith]
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `conj e^{jx} = e^{−jx}`. -/
@[tmio T, powerlib_foundation] theorem conj_exp_mul_I (x : ℝ) :
    starRingEnd ℂ (Complex.exp ((x : ℂ) * I)) = Complex.exp (-((x : ℂ) * I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- **Combination resonance, stability, single harmonic.** Modal coordinates `Q A₀c P =
diag(jα₁, jα₂ | −jα₁, −jα₂ | A_s)`, the resonance `α₁ − α₂ = ω`, the non-resonance
`e^{jα₁T} ≠ e^{−jα₁T}` (`T = 2π/ω`) and `ρ(e^{TA_s}) < 1`: if the slow flow
`charFun σ_l σ_m Δ (c₁c₂/4)` (data of `slowAvg_single`) is Hurwitz, every Floquet multiplier of
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R_ε(t)` lies inside the unit circle for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem combination_stable
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * A1 * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    (hH : ∀ μ, charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 → μ.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hF : Continuous fun t => A0' + modReal A1 ω t :=
    continuous_const.add (TwoToOne.continuous_modReal A1 ω)
  have hSl := slowAvg_single Q P A0' A1 hω.ne' hα hσl hσm hΔ rfl hc₁ hc₂
  refine modal_stable hPQ hQP hA hF hT hε1 hRc hRb (exp_resonant hω.ne' (n := 1)
    (by rw [hα, Int.cast_one, one_mul])) (by rwa [conj_exp_mul_I]) (fun ν hν => ?_) hρ
  rw [hSl, det_slowMatrix_add] at hν
  simpa using hH _ hν

/-- **Combination resonance, instability, single harmonic, with the unstable eigenvector.** Under
the hypotheses of `combination_stable`, if the slow flow has a root `μ_s` with `Re μ_s > 0`, then
for all small `ε > 0` some Floquet multiplier `|μ| > 1` has the eigenvector `P w` with
`‖w_rest‖ ≤ C_v ε ‖w_cluster‖`: up to `O(ε)` it lies in the span of the two cluster columns of
`P` (`r_l`, `r̄_m` for the sum, `r_l`, `r_m` for the difference resonance), and its amplitudes
`w_cluster = (α, β)` satisfy `‖(M − μ_s) (α, β)‖ ≤ C_v √ε ‖(α, β)‖` for the slow-flow matrix
`M = slowMatrix σ_l σ_m Δ 1 c₁ c₂`. In place of `ρ(e^{TA_s}) < 1` only the non-resonance
`c = e^{jα₁T} ∉ σ(e^{TA_s})` is assumed (`modal_unstable`). -/
@[tmio T, powerlib_foundation] theorem combination_unstable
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
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * A1 * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * A1.map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    {μs : ℂ} (hμs : charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μs = 0)
    (hre : 0 < μs.re) :
    ∃ Cv : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (w : Fin 2 ⊕ (Fin 2 ⊕ Y) → ℂ), 1 < ‖μ‖ ∧
      w ∘ Sum.inl ≠ 0 ∧ ‖w ∘ Sum.inr‖ ≤ Cv * ε * ‖w ∘ Sum.inl‖ ∧
      ‖(slowMatrix σl σm Δ 1 c₁ c₂ - μs • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (w ∘ Sum.inl)‖ ≤
        Cv * √ε * ‖w ∘ Sum.inl‖ ∧
      (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ) *ᵥ (P *ᵥ w) = μ • (P *ᵥ w) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hF : Continuous fun t => A0' + modReal A1 ω t :=
    continuous_const.add (TwoToOne.continuous_modReal A1 ω)
  set φ := (((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im +
    ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im) / 2 with hφ
  have hSl := slowAvg_single Q P A0' A1 hω.ne' hα hσl hσm hΔ hφ hc₁ hc₂
  have hlam : ((μs + φ * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      slowAvg Q P (fun t => A0' + modReal A1 ω t) α (2 * Real.pi / ω)).det = 0 := by
    rw [hSl, det_slowMatrix_add, add_sub_cancel_right]
    exact hμs
  have e : slowAvg Q P (fun t => A0' + modReal A1 ω t) α (2 * Real.pi / ω) -
      (μs + φ * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        slowMatrix σl σm Δ 1 c₁ c₂ - μs • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hSl, add_smul]; abel
  obtain ⟨Cv, h⟩ := modal_unstable hPQ hQP hA hF hT hε1 hRc hRb (exp_resonant hω.ne' (n := 1)
    (by rw [hα, Int.cast_one, one_mul])) (by rwa [conj_exp_mul_I]) hlam (by simpa using hre) hnr
  refine ⟨Cv, h.mono fun ε hε => ?_⟩
  rwa [e] at hε

omit [DecidableEq X] in
/-- An entry of `Q M P` is the row `Q_a` against `M` applied to the column `P_b`. -/
@[tmio T, powerlib_foundation] theorem mul_mul_apply_vec {ι κ : Type*}
    (Q : Matrix ι X ℂ) (M : Matrix X X ℂ) (P : Matrix X κ ℂ) (a : ι) (b : κ) :
    (Q * M * P) a b = Q a ⬝ᵥ (M *ᵥ fun x => P x b) := by
  simp only [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq X] in
/-- The sum-resonance product of the modal coefficients: with cluster columns `r_l`, `r̄_m` and
rows `u_l`, `ū_m` (at any indices `a`, `b`),
`(Q A₁ P)_ab (Q Ā₁ P)_ba = K⁺ = sumK A₁ u_l r_l u_m r_m`. -/
@[tmio T, powerlib_foundation] theorem sum_coeff_eq {ι : Type*} {P : Matrix X ι ℂ}
    {Q : Matrix ι X ℂ} (A1 : Matrix X X ℂ) {a b : ι} {rl rm ul um : X → ℂ}
    (hPl : (fun x => P x a) = rl) (hPm : (fun x => P x b) = star rm)
    (hQl : Q a = ul) (hQm : Q b = star um) :
    (Q * A1 * P) a b * (Q * A1.map (starRingEnd ℂ) * P) b a = sumK A1 ul rl um rm := by
  rw [mul_mul_apply_vec, mul_mul_apply_vec, hPl, hPm, hQl, hQm, Combination.sumK,
    Combination.conj_pump]
  rfl

omit [DecidableEq X] in
/-- The difference-resonance product of the modal coefficients: with cluster columns `r_l`,
`r_m` and rows `u_l`, `u_m` (at any indices `a`, `b`),
`(Q A₁ P)_ab (Q Ā₁ P)_ba = K⁻ = diffK A₁ u_l r_l u_m r_m`. -/
@[tmio T, powerlib_foundation] theorem diff_coeff_eq {ι : Type*} {P : Matrix X ι ℂ}
    {Q : Matrix ι X ℂ} (A1 : Matrix X X ℂ) {a b : ι} {rl rm ul um : X → ℂ}
    (hPl : (fun x => P x a) = rl) (hPm : (fun x => P x b) = rm)
    (hQl : Q a = ul) (hQm : Q b = um) :
    (Q * A1 * P) a b * (Q * A1.map (starRingEnd ℂ) * P) b a = diffK A1 ul rl um rm := by
  rw [mul_mul_apply_vec, mul_mul_apply_vec, hPl, hPm, hQl, hQm]
  rfl

/-- The unstable eigenvector of `combination_unstable` gives Floquet instability. -/
@[tmio T, powerlib_foundation] theorem floquetUnstable_of_eig {Z : Type*} [Fintype Z]
    [DecidableEq Z] {P : Matrix X Z ℂ} {Q : Matrix Z X ℂ} (hQP : Q * P = 1)
    {A : ℝ → Matrix X X ℝ} {T : ℝ} {μ : ℂ} {w : Z → ℂ} (hw : w ≠ 0) (hμ : 1 < ‖μ‖)
    (h : (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ (P *ᵥ w) = μ • (P *ᵥ w)) :
    Periodic.FloquetUnstable A T := by
  refine ⟨μ, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨P *ᵥ w, fun h0 => hw ?_, h⟩, hμ⟩
  rw [← one_mulVec w, ← hQP, ← mulVec_mulVec, h0, mulVec_zero]

/-- **End-to-end, sum resonance under (H1)–(H4), at Floquet level.** Modal coordinates whose
cluster columns are `r_l`, `r̄_m` and rows the Krein rows `l_lᴴ = r_lᴴ J/(j s_l)`,
`l̄_mᴴ` (Lemma `lem:krein`), a Hamiltonian modulation `A₁ = J P̂` (`J² = −1`, `P̂ᵀ = P̂`) and
no first-order damping (H3): inside the tongue `|Δ| < √K⁺`, `K⁺ = |r_lᵀ P̄̂ r_m|²/(s_l s_m)`
(`Krein.sumK_kreinLeft`, `Combination.undamped_unstable_iff_real`), the system is Floquet
unstable for all small `ε > 0`. The tongue is nonempty iff `K⁺ > 0`, i.e. iff the Krein signs
are equal (H4) and `r_lᵀ P̄̂ r_m ≠ 0`. The remainder need only be non-resonant,
`c ∉ σ(e^{TA_s})`, so a Hamiltonian `A₀` with further undamped modes is allowed. -/
@[tmio T, powerlib_foundation] theorem krein_sum_unstable
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hnr : ∀ v, (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ v =
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I) • v → v = 0)
    (A0' : Matrix X X ℝ) {J Ph : Matrix X X ℂ} (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (hJJ : J * J = -1) (hPh : Phᵀ = Ph)
    {rl rm : X → ℂ} (hPl : (fun x => P x (Sum.inl 0)) = rl)
    (hPm : (fun x => P x (Sum.inl 1)) = star rm) (hQl : Q (Sum.inl 0) = kreinLeft J rl)
    (hQm : Q (Sum.inl 1) = star (kreinLeft J rm))
    (hσl : ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re = 0)
    (hσm : ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re = 0) {Δ : ℝ}
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im)
    (htongue : |Δ| <
      √(‖rl ⬝ᵥ (Ph.map (starRingEnd ℂ) *ᵥ rm)‖ ^ 2 / (kreinQ J rl * kreinQ J rm))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (BlockAveraging.physJ A0c A0' (J * Ph) Rm ω ε) (2 * Real.pi / ω) := by
  have hK := sum_coeff_eq (J * Ph) hPl hPm hQl hQm
  have hU := (Combination.undamped_unstable_iff_real Δ 1 _).2
    (by rwa [abs_one, one_mul] : |Δ| < |(1 : ℝ)| *
      √(‖rl ⬝ᵥ (Ph.map (starRingEnd ℂ) *ᵥ rm)‖ ^ 2 / (kreinQ J rl * kreinQ J rm)))
  rw [← Krein.sumK_kreinLeft hJJ hPh, ← hK] at hU
  obtain ⟨μs, hμs, hre⟩ := hU
  obtain ⟨Cv, h⟩ := combination_unstable hPQ hQP hA hω hα hcc hnr A0' (J * Ph) Rm hε1 hRc hRb
    (σl := 0) (σm := 0) (by rw [hσl, neg_zero]) (by rw [hσm, neg_zero]) hΔ rfl rfl hμs hre
  filter_upwards [h] with ε hε
  obtain ⟨μ, w, hμ, hw0, -, -, heig⟩ := hε
  exact floquetUnstable_of_eig hQP (fun h0 => hw0 (by rw [h0]; rfl)) hμ heig

omit [DecidableEq X] in
/-- **The explicit modulation of the converse.** For any `r_l`, `r_m`, `P̂ = r_l r_mᵀ + r_m r_lᵀ`
is symmetric and `r_lᵀ conj(P̂) r_m = ‖r_l‖²‖r_m‖² + |r_lᴴ r_m|²`, which is nonzero when
`r_l, r_m ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem explicit_pump (rl rm : X → ℂ) :
    (vecMulVec rl rm + vecMulVec rm rl)ᵀ = vecMulVec rl rm + vecMulVec rm rl ∧
      rl ⬝ᵥ ((vecMulVec rl rm + vecMulVec rm rl).map (starRingEnd ℂ) *ᵥ rm) =
        (star rl ⬝ᵥ rl) * (star rm ⬝ᵥ rm) + ((‖star rl ⬝ᵥ rm‖ ^ 2 : ℝ) : ℂ) ∧
      (rl ≠ 0 → rm ≠ 0 →
        0 < ‖rl ⬝ᵥ ((vecMulVec rl rm + vecMulVec rm rl).map (starRingEnd ℂ) *ᵥ rm)‖) := by
  have hmap : ∀ w v : X → ℂ, (vecMulVec w v).map (starRingEnd ℂ) =
      vecMulVec (star w) (star v) := fun w v => by
    ext i j; simp [vecMulVec_apply]
  have hc : rl ⬝ᵥ ((vecMulVec rl rm + vecMulVec rm rl).map (starRingEnd ℂ) *ᵥ rm) =
      (star rl ⬝ᵥ rl) * (star rm ⬝ᵥ rm) + ((‖star rl ⬝ᵥ rm‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.map_add _ (map_add _), hmap, hmap, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, op_smul_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm rl (star rl), Complex.ofReal_pow,
      ← Complex.mul_conj', ← Complex.star_def, ← star_dotProduct_star, star_star,
      dotProduct_comm (star rm) rl]
    ring
  refine ⟨by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm], hc,
    fun hl hm => ?_⟩
  rw [hc, norm_pos_iff]
  open ComplexOrder in
  have h1 : 0 < star rl ⬝ᵥ rl := dotProduct_star_self_pos_iff.2 hl
  open ComplexOrder in
  have h2 : 0 < star rm ⬝ᵥ rm := dotProduct_star_self_pos_iff.2 hm
  open ComplexOrder in
  have h3 : (0 : ℂ) ≤ ((‖star rl ⬝ᵥ rm‖ ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (sq_nonneg _)
  open ComplexOrder in
  exact (add_pos_of_pos_of_nonneg (mul_pos h1 h2) h3).ne'

/-- **Converse of Krein–Gel'fand–Lidskii, the explicit modulation.** In the setting of
`krein_sum_unstable`, with nonzero `r_l`, `r_m` and equal Krein signs `s_l s_m > 0` (the sum
collision of `λ_l` and `λ̄_m` is Krein-indefinite), the modulation `A₁ = J P̂`,
`P̂ = r_l r_mᵀ + r_m r_lᵀ` (`explicit_pump`), has a nonempty tongue: its half-width
`√(|r_lᵀ conj(P̂) r_m|²/(s_l s_m))` is positive, and for `|Δ|` below it the system is Floquet
unstable for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem krein_sum_unstable_explicit
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hnr : ∀ v, (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ v =
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I) • v → v = 0)
    (A0' : Matrix X X ℝ) {J : Matrix X X ℂ} (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (hJJ : J * J = -1)
    {rl rm : X → ℂ} (hrl : rl ≠ 0) (hrm : rm ≠ 0) (hs : 0 < kreinQ J rl * kreinQ J rm)
    (hPl : (fun x => P x (Sum.inl 0)) = rl)
    (hPm : (fun x => P x (Sum.inl 1)) = star rm) (hQl : Q (Sum.inl 0) = kreinLeft J rl)
    (hQm : Q (Sum.inl 1) = star (kreinLeft J rm))
    (hσl : ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re = 0)
    (hσm : ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re = 0) {Δ : ℝ}
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) :
    0 < √(‖rl ⬝ᵥ ((vecMulVec rl rm + vecMulVec rm rl).map (starRingEnd ℂ) *ᵥ rm)‖ ^ 2 /
        (kreinQ J rl * kreinQ J rm)) ∧
      (|Δ| < √(‖rl ⬝ᵥ ((vecMulVec rl rm + vecMulVec rm rl).map (starRingEnd ℂ) *ᵥ rm)‖ ^ 2 /
        (kreinQ J rl * kreinQ J rm)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (BlockAveraging.physJ A0c A0' (J * (vecMulVec rl rm + vecMulVec rm rl)) Rm ω ε)
        (2 * Real.pi / ω)) := by
  obtain ⟨hsym, -, hpos⟩ := explicit_pump rl rm
  exact ⟨Real.sqrt_pos.2 (div_pos (pow_pos (hpos hrl hrm) 2) hs), fun ht =>
    krein_sum_unstable hPQ hQP hA hω hα hcc hnr A0' Rm hε1 hRc hRb hJJ hsym hPl hPm hQl hQm hσl
      hσm hΔ ht⟩

/-- **End-to-end, difference resonance under (H1)–(H4), at Floquet level.** Modal coordinates
whose cluster columns are `r_l`, `r_m` and rows the Krein rows `l_lᴴ`, `l_mᴴ`, a Hamiltonian
modulation `A₁ = J P̂` (`J² = −1`, `J` real, `P̂ᵀ = P̂`) and equal Krein signs `s_l s_m > 0`:
`K⁻ = −|r_lᴴ P̂ r_m|²/(s_l s_m) ≤ 0` (`Krein.diffK_kreinLeft`), so with any positive first-order
damping (`σ_l, σ_m > 0`) the slow flow is Hurwitz for every detuning and every modulation
amplitude (`Combination.charFun_hurwitz_of_norm_add_re_eq_zero`), and every Floquet multiplier
lies inside the unit circle for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem krein_diff_stable
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) {J Ph : Matrix X X ℂ} (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ}
    (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (hJJ : J * J = -1)
    (hJr : J.map (starRingEnd ℂ) = J) (hPh : Phᵀ = Ph) {rl rm : X → ℂ}
    (hPl : (fun x => P x (Sum.inl 0)) = rl) (hPm : (fun x => P x (Sum.inl 1)) = rm)
    (hQl : Q (Sum.inl 0) = kreinLeft J rl) (hQm : Q (Sum.inl 1) = kreinLeft J rm)
    (hs : 0 < kreinQ J rl * kreinQ J rm)
    (hσl : ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re < 0)
    (hσm : ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (BlockAveraging.physJ A0c A0' (J * Ph) Rm ω ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hK := diff_coeff_eq (J * Ph) hPl hPm hQl hQm
  rw [Krein.diffK_kreinLeft hJJ hJr hPh] at hK
  set κ := -(‖star rl ⬝ᵥ (Ph *ᵥ rm)‖ ^ 2) / (kreinQ J rl * kreinQ J rm) with hκ
  have hκ0 : κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs.le
  have hnr : ‖(κ : ℂ)‖ + (κ : ℂ).re = 0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hκ0, Complex.ofReal_re, neg_add_cancel]
  have hH := Combination.charFun_hurwitz_of_norm_add_re_eq_zero (neg_pos.2 hσl) (neg_pos.2 hσm)
    hnr 1 (((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im)
  rw [← hK] at hH
  exact combination_stable hPQ hQP hA hω hα hcc hρ A0' (J * Ph) Rm hε1 hRc hRb rfl rfl rfl rfl rfl
    hH

end powerlib.ParametricResonance.CombinationAveraging
