import theorem.ParametricResonance.KreinGroups
import theorem.ParametricResonance.ModeCluster

/-! # Multi-group first-order Floquet theorem without the Hamiltonian hypothesis: damped networks

`KreinGroups.floquet_classes_stable` decides Floquet stability from the classes of equal
unperturbed multipliers for Hamiltonian systems. This file drops the Hamiltonian hypothesis. For
`A₀ + εF(t) + ε²R_ε(t)` in diagonal modal coordinates (`Q A₀ P = diag(jα)`) with first-order
average `N`, group the indices into classes of equal multipliers `e^{jα_iT}`:
* if every eigenvalue of every class block `N_gg` has negative real part, every Floquet
  multiplier has `|μ| < 1` for all small `ε > 0`;
* if some class block has an eigenvalue with positive real part, some multiplier has `|μ| > 1`.
Classes of any size are allowed, and damping of order `ε` enters through `F`. Instances: the
paper's network at the sum resonance `ω_p = Ω_l + Ω_m + εa`, where `Ω_l`, `Ω_m` may be repeated
eigenvalues. The class block of `jΩ_l` is the cluster slow flow `ModeCluster.clusterMatrix` minus
the damping blocks `V_lᵀD̂V_l/2`, `V_mᵀD̂V_m/2` (`network_cluster_class`); for single modes it is
the damped `2 × 2` slow flow `Combination.charFun`.

Model boundary.
* Matrix level: `M_ε` with `‖M_ε − diag(λ)(I + εN)‖ ≤ Cε²` on `(0, ε₁]` (linfty operator norm),
  `|λ_i| = 1`; classes `{j : λ_j = λ_i}` and blocks `N.submatrix Subtype.val Subtype.val`.
* Floquet level: the setting of `KreinGroups.floquet_classes_stable` without `J`: complex `P`,
  `Q = P⁻¹` with `Q A₀ P = diag(jα)`, `F` continuous, `R_ε` continuous and bounded on `(0, ε₁]`,
  `T > 0`. Detuned pump: `BlockAveraging.physJ` at `ω + εa`, reduced by
  `CombinationDetuned.monodromy_detuned` (`detunedRem_bound`).
* Paper network: `stateMatrix L (εD̂)` with `Lᵀ = L`, a real orthonormal eigenbasis `v_k`,
  `L v_k = Ω_k² v_k`, `Ω_k > 0`, any real `D̂` (not required to commute with `L`), `A₁ =
  modMatrix P` with `Pᵀ = P`, pump `ω_p = Ω_l + Ω_m + εa`, `T = 2π/(Ω_l + Ω_m)`.
  * Clusters (`paper_cluster_*`): `Ω_l ≠ Ω_m`, clusters `{k : Ω_k = Ω_l}` and
    `{k : Ω_k = Ω_m}` of any sizes `k_l`, `k_m`. Sum non-resonance in frequency form:
    `e^{j(Ω_k + Ω_k')T} = 1 ⇒ {Ω_k, Ω_k'} = {Ω_l, Ω_m}`. Any real `D̂` on the clusters: the
    damping blocks are `D_l = V_lᵀD̂V_l/2 = (v_iᵀD̂v_i'/2)_{i,i'}` and `D_m = V_mᵀD̂V_m/2` (the
    factor `1/2` from `damping_modeVec`), and the cluster slow flow is
    `M − diag(D_l, D_m)` with `M = ModeCluster.clusterMatrix 0 0 a 1 G_lm Ḡ_ml`. Scalar damping
    `v_iᵀD̂v_i' = 2σδ_ii'` (for instance `D̂ = dI`, or `D̂` a polynomial in `L`) is the case
    `M(σ_l, σ_m)` (`damping_block_scalar`, `clusterMatrix_sub_damping`); `D̂ = 0` in the undamped
    statements.
  * Damped stable direction (`paper_cluster_stable`): also no difference coincidence between
    distinct frequencies outside the clusters (`e^{j(Ω_k − Ω_k')T} = 1 ⇒ Ω_k = Ω_k'`), `D̂`
    diagonal on the other eigenspaces and `v_kᵀD̂v_k > 0` there. Repeated eigenvalues outside the
    clusters are allowed.
  * Undamped stable direction (`paper_cluster_elliptic`): the cluster slow flow has `k_l + k_m`
    distinct purely imaginary eigenvalues. For `|a| > a_lm` its eigenvalues are imaginary, but
    they repeat when `QQᴴ` has a repeated eigenvalue, or has the eigenvalue `0` while
    `k_l ≠ k_m` (the root `±ja/2` then meets the excess eigenvalue of
    `ModeCluster.charpoly_clusterMatrix`). The class is Krein-indefinite, and a repeated
    imaginary eigenvalue of its block is not decided by the first-order data:
    `AveragingUndecided.undecided` gives two Hamiltonian systems with the same `A₀` and the same
    first-order average with a double imaginary eigenvalue (semisimple or a Jordan block), one
    Floquet stable and one unstable for every `ε > 0`; at the tongue boundary the cluster slow
    flow has such a Jordan block (`AveragingUndecided.paper_cluster_boundary`).
  * Single modes (`paper_damped_stable`, `paper_damped_unstable`): the sum non-resonance of
    `KreinGroups.paper_thm1_stable` (`{k, k'} = {l, m}`) makes the clusters `{l}`, `{m}`
    (`paper_pair_cluster`); the stable direction also assumes no difference coincidences,
    `e^{j(Ω_k − Ω_k')T} = 1 ⇒ k = k'`, and `σ_k = v_kᵀD̂v_k/2 > 0` for `k ≠ l, m`.
  * The boundary of the damped tongue (a root of the damped slow flow on the imaginary axis) is
    not decided at first order (`AveragingUndecided`).

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §3 Proposition
`prop:slow` (slow flow with damping `σ_m = O(ε)` in `A₀`), §4 Proposition `prop:tongue`,
Corollaries `cor:thm1` and `cor:damp` ("通用形式中阻尼进入 `A₀`，不要求可交换"), §5
`prop:krein`, §6 Proposition `prop:cluster` and its corollary (83)–(84), table `tab:concl`. It
restates Chikmagalur & Bamieh, arXiv:2406.11117v1, Theorem 1 (eqs. (14), (30), (82)), §I-B
(damping, Fig. 1), Appendix A (multiple scales, eqs. (54)–(82)) and Appendix B (repeated
eigenvalues, eqs. (83)–(84)).

Results.
* Matrix level: `norm_lt_one_near_class`, `classes_hurwitz` (every class block Hurwitz ⇒
  `|μ| < 1`), `class_unstable` (a class block eigenvalue `Re ν > 0` ⇒ some `|μ| > 1`).
* Class blocks: `det_pair_class`, `class_det_reindex` (a block `T(M + c)` has the roots
  `T(μ + c)`), `clusterMatrix_swap_det` (with damping blocks), `det_clusterMatrix_single`,
  `det_diag_class`.
* Floquet level: `floquet_classes_hurwitz`, `floquet_class_unstable`; detuned pump:
  `detuned_classes_hurwitz`, `detuned_class_unstable`; `detuned_pair_charFun` (the class block of
  a sum pair has the roots `T(μ + jφ)`, `μ` a root of `Combination.charFun σ_l σ_m Δ (c₁c₂/4)`).
* Paper network, frame: `physJ_damped`, `damping_modeVec` (`l_vᴴ diag(0, −D̂) r_w = −vᴴD̂w/2`),
  `damping_im`, `damping_frame`, `network_cluster_class` (the class block of two clusters is
  `T(M − diag(D_l, D_m) + jφ)`, `M = ModeCluster.clusterMatrix 0 0 a 1 G_lm Ḡ_ml`,
  `D_l = V_lᵀD̂V_l/2`, `D_m = V_mᵀD̂V_m/2`), `damping_block_scalar` (scalar damping: `D = σI`),
  `damping_block_conj`, `clusterMatrix_sub_damping` (`M(0, 0) − diag(σ_lI, σ_mI) = M(σ_l, σ_m)`),
  `network_other_class`.
* Paper network, clusters at Floquet level: `paper_cluster_unstable` (an eigenvalue of
  `M − diag(D_l, D_m)` with `Re μ > 0` ⇒ unstable, damped or undamped, any real `D̂`),
  `paper_cluster_stable` (damped, `M − diag(D_l, D_m)` Hurwitz ⇒ `|μ| < 1`, non-scalar damping
  on the clusters allowed), `paper_cluster_elliptic` (undamped, simple imaginary spectrum of `M` ⇒
  multipliers on the unit circle, bounded powers), `paper_cluster_tongue` (undamped,
  `|a| < a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))` ⇒ unstable).
* Paper network, single modes: `paper_pair_cluster`, `paper_damped_stable`,
  `paper_damped_unstable` (both directions with `σ_k = v_kᵀD̂v_k/2` and
  `K = |v_lᵀP̄v_m|²/(16Ω_lΩ_m)`).

Corrections.
None: the damped slow flow of `prop:slow` and the cluster slow flow of `prop:cluster` decide
Floquet stability as the source states, with `σ_k = v_kᵀD̂v_k/2` for real unit `v_k` (the factor
`1/2` checked by `damping_modeVec`), in the cases listed in `Model boundary.`. For a cluster the
damping enters as the block `V_lᵀD̂V_l/2`, which is `σ_l I` only for scalar damping; the source's
"阻尼进入 `A₀`，不要求可交换" holds with that block (`paper_cluster_stable`).

Family and connection conclusions.
None: Floquet theory of linear periodic systems and the paper's oscillator network
(foundation); no engineering model family.
-/

noncomputable section
namespace powerlib.ParametricResonance.KreinGroupsDamped
open Complex Matrix Filter Topology Set
open BlockAveraging (expS physJ)
open TwoToOne (modReal)
open Combination (slowMatrix charFun)
open Krein (kreinQ kreinLeft)

section Classes

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One class, stable direction.** Let `M_ε = diag(λ)(I + εN) + O(ε²)` with `|λ_i| = 1`, and let
every eigenvalue of the block `N_gg` of the class `g = {j : λ_j = λ_{i₀}}` have negative real part.
For all small `ε > 0`, every eigenvalue `μ` of `M_ε` with an eigenvector `v` whose largest entry is
at `i₀` has `|μ| < 1`. Route: `ν = (μ/λ_{i₀} − 1)/ε`; the entries of `v` outside the class are
`O(ε)`; if `Re ν ≥ 0`, the block equation `(ν − N_gg) v_g = O(ε)` contradicts a resolvent bound
on a compact half-disc (`EigenPerturbation.resolvent_bound_of_compact`). -/
@[tmio T, powerlib_foundation]
theorem norm_lt_one_near_class {lam : ι → ℂ} (hlam : ∀ i, ‖lam i‖ = 1) {N : Matrix ι ι ℂ}
    {M : ℝ → Matrix ι ι ℂ} {C ε1 : ℝ} (hε1 : 0 < ε1)
    (hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖M ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2) (i₀ : ι)
    (hH : ∀ ν : ℂ, (ν • (1 : Matrix {j // lam j = lam i₀} {j // lam j = lam i₀} ℂ) -
      N.submatrix Subtype.val Subtype.val).det = 0 → ν.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → ‖v‖ = ‖v i₀‖ →
      M ε *ᵥ v = μ • v → ‖μ‖ < 1 := by
  set c := lam i₀ with hc
  have hcn : ‖c‖ = 1 := hlam i₀
  obtain ⟨δ, hδ, hsep⟩ := EigenPerturbation.exists_sep lam
  set C1 := |C| + ‖N‖ with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set Kc : Set ℂ := Metric.closedBall 0 (C1 + 1) ∩ {ν | 0 ≤ ν.re} with hKc
  have hKcc : IsCompact Kc :=
    (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨B, hB0, hB⟩ := EigenPerturbation.resolvent_bound_of_compact hKcc
    (fun ν hν h0 => absurd (hH ν h0) (not_lt.2 hν.2))
  set C2 := |C| + Fintype.card ι * ‖N‖ * (2 * C1 / δ) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  have hden : 0 < B * (C2 + C1 ^ 2) + C1 ^ 2 + 1 := by
    have := mul_nonneg hB0 (add_nonneg hC20 (sq_nonneg C1)); linarith [sq_nonneg C1]
  clear_value C1 C2 Kc
  filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1,
    Ioo_mem_nhdsGT (show 0 < δ / (2 * C1 + 1) by positivity),
    Ioo_mem_nhdsGT (div_pos one_pos hden)]
    with ε ⟨hε0, hε1'⟩ ⟨_, hεe⟩ ⟨_, hεδ⟩ ⟨_, hεB⟩
  intro μ v hv0 hvn hμv
  by_contra hlt
  rw [not_lt] at hlt
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set E := M ε - diagonal lam * (1 + (ε : ℂ) • N) with hE
  have hEn : ‖E‖ ≤ |C| * ε ^ 2 :=
    (hM ε hε0 hεe.le).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε))
  have hMv : M ε = E + diagonal lam * (1 + (ε : ℂ) • N) := by rw [hE]; abel
  -- the equation, entry by entry
  have hcomp : ∀ j, (μ - lam j) * v j = ε * (lam j * (N *ᵥ v) j) + (E *ᵥ v) j := by
    intro j
    have h := congrFun hμv j
    rw [hMv, add_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec] at h
    simp only [Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
    linear_combination -h
  have hNv : ∀ j, ‖(N *ᵥ v) j‖ ≤ ‖N‖ * ‖v‖ := fun j =>
    (norm_le_pi_norm _ j).trans (linfty_opNorm_mulVec _ _)
  have hEv : ∀ j, ‖(E *ᵥ v) j‖ ≤ |C| * ε ^ 2 * ‖v‖ := fun j =>
    (norm_le_pi_norm _ j).trans ((linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right hEn (norm_nonneg _)))
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hbnd : ∀ j, ‖μ - lam j‖ * ‖v j‖ ≤ C1 * ε * ‖v‖ := by
    intro j
    rw [← norm_mul, hcomp j]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, hlam, one_mul]
    have h1 := hNv j
    have h2 := hEv j
    have h3 : |C| * ε ^ 2 * ‖v‖ ≤ |C| * ε * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hε2 (abs_nonneg C)
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    rw [hC1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hε0.le]
  have hμc : ‖μ - c‖ ≤ C1 * ε := by
    have h := hbnd i₀
    rw [← hvn] at h
    exact le_of_mul_le_mul_right (by linarith) hvpos
  -- outside the class the components are `O(ε)`
  have hout : ∀ j, lam j ≠ c → ‖v j‖ ≤ 2 * C1 / δ * ε * ‖v‖ := by
    intro j hj
    have h1 := hsep j i₀ hj
    have h2 : ‖lam j - c‖ ≤ ‖μ - lam j‖ + ‖μ - c‖ := by
      rw [norm_sub_rev μ (lam j)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : C1 * ε ≤ δ / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hεδ; nlinarith
    have h4 : δ / 2 ≤ ‖μ - lam j‖ := by linarith
    have h5 := hbnd j
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [norm_nonneg (v j), mul_le_mul_of_nonneg_right h4 (norm_nonneg (v j))]
  -- the slow variable `ν`, `μ = c(1 + εν)`
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcn]; norm_num
  have hε0' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
  set ν := (starRingEnd ℂ c * μ - 1) / ε with hν
  have hμν : μ = c * (1 + ε * ν) := by
    rw [hν, mul_div_cancel₀ _ hε0']; linear_combination (-μ) * hcc
  have hνn : ‖ν‖ ≤ C1 := by
    have e1 : starRingEnd ℂ c * μ - 1 = starRingEnd ℂ c * (μ - c) := by
      linear_combination hcc
    rw [hν, norm_div, e1, norm_mul, Complex.norm_conj, hcn, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε0.le, div_le_iff₀ hε0]
    exact hμc
  have hre : -(ε * C1 ^ 2 / 2) ≤ ν.re := by
    have h1 : 1 ≤ ‖1 + (ε : ℂ) * ν‖ := by
      rw [hμν, norm_mul, hcn, one_mul] at hlt; exact hlt
    have h2 : ‖1 + (ε : ℂ) * ν‖ ^ 2 = (1 + ε * ν.re) ^ 2 + (ε * ν.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h3 : ‖ν‖ ^ 2 = ν.re ^ 2 + ν.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : 1 ≤ ‖1 + (ε : ℂ) * ν‖ ^ 2 := one_le_pow₀ h1
    have h5 : ‖ν‖ ^ 2 ≤ C1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hνn 2
    have h6 : 0 ≤ ε * (2 * ν.re + ε * ‖ν‖ ^ 2) := by rw [h3]; linarith
    have h7 := (mul_nonneg_iff_of_pos_left hε0).1 h6
    linarith [mul_le_mul_of_nonneg_left h5 hε0.le]
  -- the class block of the equation
  set vW : {j // lam j = c} → ℂ := fun w => v w.1 with hvW
  have hr : ∀ w : {j // lam j = c},
      ((ν • (1 : Matrix {j // lam j = c} {j // lam j = c} ℂ) -
        N.submatrix Subtype.val Subtype.val) *ᵥ vW) w =
      starRingEnd ℂ c * (E *ᵥ v) w.1 / ε + ∑ j : {j // ¬lam j = c}, N w.1 j.1 * v j.1 := by
    intro w
    have hsplit : (N *ᵥ v) w.1 = ∑ j : {j // lam j = c}, N w.1 j.1 * v j.1 +
        ∑ j : {j // ¬lam j = c}, N w.1 j.1 * v j.1 :=
      (Fintype.sum_subtype_add_sum_subtype (fun j => lam j = c) (fun j => N w.1 j * v j)).symm
    have h1 := hcomp w.1
    rw [w.2] at h1
    have hEw : (E *ᵥ v) w.1 = (μ - c) * v w.1 - ε * (c * (N *ᵥ v) w.1) := by
      linear_combination -h1
    have h2 : (N.submatrix Subtype.val Subtype.val *ᵥ vW) w =
        ∑ j : {j // lam j = c}, N w.1 j.1 * v j.1 := rfl
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, hEw,
      hsplit, hν]
    field_simp
    linear_combination (v w.1 + ε * (∑ j : {j // lam j = c}, N w.1 j.1 * v j.1 +
      ∑ j : {j // ¬lam j = c}, N w.1 j.1 * v j.1)) * hcc
  -- shift `ν` into the compact half-disc `Re ≥ 0`, where the resolvent is bounded
  set t : ℝ := max 0 (-ν.re) with ht
  have ht0 : 0 ≤ t := le_max_left _ _
  have htle : t ≤ ε * C1 ^ 2 / 2 := max_le (by positivity) (by linarith)
  have hεC : ε * C1 ^ 2 ≤ 1 := by
    rw [lt_div_iff₀ hden] at hεB
    have h1 : ε * C1 ^ 2 ≤ ε * (B * (C2 + C1 ^ 2) + C1 ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hB0 (add_nonneg hC20 (sq_nonneg C1))])
        hε0.le
    linarith
  have hK : ν + (t : ℂ) ∈ Kc := by
    rw [hKc]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg ht0]
      linarith
    · change 0 ≤ (ν + (t : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [le_max_right 0 (-ν.re)]
  have hvW : ‖vW‖ = ‖v‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => norm_le_pi_norm v w.1)
    (hvn.trans_le (norm_le_pi_norm vW ⟨i₀, rfl⟩))
  have hrn : ‖(ν • (1 : Matrix {j // lam j = c} {j // lam j = c} ℂ) -
      N.submatrix Subtype.val Subtype.val) *ᵥ vW‖ ≤ C2 * ε * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    rw [hr w]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖starRingEnd ℂ c * (E *ᵥ v) w.1 / ε‖ ≤ |C| * ε * ‖v‖ := by
      rw [norm_div, norm_mul, Complex.norm_conj, hcn, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hε0.le, div_le_iff₀ hε0]
      calc ‖(E *ᵥ v) w.1‖ ≤ |C| * ε ^ 2 * ‖v‖ := hEv _
        _ = |C| * ε * ‖v‖ * ε := by ring
    have h2 : ‖∑ j : {j // ¬lam j = c}, N w.1 j.1 * v j.1‖ ≤
        Fintype.card ι * ‖N‖ * (2 * C1 / δ) * ε * ‖v‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : {j // ¬lam j = c}, ‖N w.1 j.1 * v j.1‖ ≤
          ∑ _j : {j // ¬lam j = c}, ‖N‖ * (2 * C1 / δ * ε * ‖v‖) :=
            Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul (LTI.entry_le_opNorm N _ _) (hout j.1 j.2) (norm_nonneg _)
                (norm_nonneg _)
        _ = Fintype.card {j // ¬lam j = c} * (‖N‖ * (2 * C1 / δ * ε * ‖v‖)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Fintype.card ι * (‖N‖ * (2 * C1 / δ * ε * ‖v‖)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _)
              (by positivity)
        _ = _ := by ring
    rw [hC2]
    linarith
  have hshift : ((ν + (t : ℂ)) • (1 : Matrix {j // lam j = c} {j // lam j = c} ℂ) -
      N.submatrix Subtype.val Subtype.val) *ᵥ vW =
      (ν • (1 : Matrix {j // lam j = c} {j // lam j = c} ℂ) -
        N.submatrix Subtype.val Subtype.val) *ᵥ vW + (t : ℂ) • vW := by
    rw [add_smul, add_sub_right_comm, add_mulVec, smul_mulVec, one_mulVec]
  have key := hB _ hK vW
  rw [hshift, hvW] at key
  have h3 : ‖(ν • (1 : Matrix {j // lam j = c} {j // lam j = c} ℂ) -
      N.submatrix Subtype.val Subtype.val) *ᵥ vW + (t : ℂ) • vW‖ ≤
      (C2 + C1 ^ 2 / 2) * ε * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0, hvW]
    linarith [mul_le_mul_of_nonneg_right htle (norm_nonneg v)]
  have h4 : B * ((C2 + C1 ^ 2 / 2) * ε) < 1 := by
    rw [lt_div_iff₀ hden] at hεB
    have h6 : B * (C2 + C1 ^ 2 / 2) ≤ B * (C2 + C1 ^ 2) + C1 ^ 2 + 1 := by
      have := mul_le_mul_of_nonneg_left (show C2 + C1 ^ 2 / 2 ≤ C2 + C1 ^ 2 by
        linarith [sq_nonneg C1]) hB0
      linarith [sq_nonneg C1]
    have h7 := mul_le_mul_of_nonneg_left h6 hε0.le
    linarith [show B * ((C2 + C1 ^ 2 / 2) * ε) = ε * (B * (C2 + C1 ^ 2 / 2)) by ring]
  have h5 := key.trans (mul_le_mul_of_nonneg_left h3 hB0)
  have h6 := mul_lt_mul_of_pos_right h4 hvpos
  linarith [show B * ((C2 + C1 ^ 2 / 2) * ε * ‖v‖) = B * ((C2 + C1 ^ 2 / 2) * ε) * ‖v‖ by ring]

/-- **All classes Hurwitz.** For `M_ε = diag(λ)(I + εN) + O(ε²)`, `|λ_i| = 1`, if every block
`N_gg` of a class of equal `λ` has all eigenvalues in `Re ν < 0`, then for all small `ε > 0`
every eigenvalue of `M_ε` has `|μ| < 1` (`norm_lt_one_near_class` at the largest entry). -/
@[tmio T, powerlib_foundation]
theorem classes_hurwitz {lam : ι → ℂ} (hlam : ∀ i, ‖lam i‖ = 1) {N : Matrix ι ι ℂ}
    {M : ℝ → Matrix ι ι ℂ} {C ε1 : ℝ} (hε1 : 0 < ε1)
    (hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖M ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2)
    (hH : ∀ i (ν : ℂ), (ν • (1 : Matrix {j // lam j = lam i} {j // lam j = lam i} ℂ) -
      N.submatrix Subtype.val Subtype.val).det = 0 → ν.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → M ε *ᵥ v = μ • v → ‖μ‖ < 1 := by
  filter_upwards [Filter.eventually_all.2 fun i₀ =>
    norm_lt_one_near_class hlam hε1 hM i₀ (hH i₀)] with ε hε μ v hv0 hμv
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) ⟨i, Finset.mem_univ _⟩
  exact hε i₀ μ v hv0 (le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    hi₀ j (Finset.mem_univ _)) (norm_le_pi_norm v i₀)) hμv

/-- **One unstable class.** For `M_ε = diag(λ)(I + εN) + O(ε²)`, `|λ_i| = 1`, if the block `N_gg` of
the class of `λ_{i₀}` has an eigenvalue `ν` with `Re ν > 0`, then for all small `ε > 0` `M_ε` has
an eigenvalue `|μ| > 1`. The class restriction of the Riccati graph
(`KreinGroups.exists_class_riccati`) is `λ_{i₀}(I + εN_gg) + O(ε²)`, and it has an eigenvalue
`λ_{i₀}(1 + εx)` with `|x − ν| < Re ν/2` (`EigenPerturbation.exists_eig_near_root`). The other
multipliers need only differ from `λ_{i₀}`; no Hamiltonian structure is used. -/
@[tmio T, powerlib_foundation]
theorem class_unstable {lam : ι → ℂ} (hlam : ∀ i, ‖lam i‖ = 1) {N : Matrix ι ι ℂ}
    {M : ℝ → Matrix ι ι ℂ} {C ε1 : ℝ} (hε1 : 0 < ε1)
    (hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖M ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2) (i₀ : ι)
    {ν : ℂ} (hν : (ν • (1 : Matrix {j // lam j = lam i₀} {j // lam j = lam i₀} ℂ) -
      N.submatrix Subtype.val Subtype.val).det = 0) (hre : 0 < ν.re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (v : ι → ℂ), 1 < ‖μ‖ ∧ v ≠ 0 ∧ M ε *ᵥ v = μ • v := by
  classical
  set p : ι → Prop := fun j => lam j = lam i₀ with hp
  set e : {j // p j} ⊕ {j // ¬p j} ≃ ι := Equiv.sumCompl p with he
  obtain ⟨K, hK0, hev⟩ := KreinGroups.exists_class_riccati hlam hε1 hM e (fun w => w.2)
    (fun z => z.2)
  have hnear := EigenPerturbation.exists_eig_near_root hν (hlam i₀) (K + K ^ 2) (half_pos hre)
  filter_upwards [hev, hnear, Ioo_mem_nhdsGT one_pos] with ε hdata hx ⟨hε0, _⟩
  obtain ⟨Pb, Qb, Rb, Sb, Y, heq, hY, hYn, hQn, hPn⟩ := hdata
  have hbn : ‖(Pb + Qb * Y) - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))‖ ≤
      (K + K ^ 2) * ε ^ 2 := by
    have e3 : (Pb + Qb * Y) - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) =
        (Pb - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) + Qb * Y := by
      abel
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Qb * Y‖ ≤ K ^ 2 * ε ^ 2 := by
      refine (linfty_opNorm_mul _ _).trans ?_
      calc ‖Qb‖ * ‖Y‖ ≤ (K * ε) * (K * ε) := mul_le_mul hQn hYn (norm_nonneg _) (by positivity)
        _ = K ^ 2 * ε ^ 2 := by ring
    linarith [show (K + K ^ 2) * ε ^ 2 = K * ε ^ 2 + K ^ 2 * ε ^ 2 by ring]
  obtain ⟨x, hxd, hxν⟩ := hx _ hbn
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hxd
  have hbu : (Pb + Qb * Y) *ᵥ u = (lam i₀ * (1 + (ε : ℂ) * x)) • u := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu
    exact hu.symm
  have hgr := CombinationAveraging.mulVec_of_riccati hY hbu
  have hcomp : ∀ (A : Matrix ι ι ℂ) (y : {j // p j} ⊕ {j // ¬p j} → ℂ),
      A *ᵥ (y ∘ e.symm) = ((A.submatrix e e) *ᵥ y) ∘ e.symm := by
    intro A y
    rw [submatrix_mulVec_equiv]
    funext j
    simp
  refine ⟨lam i₀ * (1 + (ε : ℂ) * x), (Sum.elim u (Y *ᵥ u)) ∘ e.symm, ?_, ?_, ?_⟩
  · rw [norm_mul, hlam, one_mul]
    have hxr : ν.re / 2 < x.re := by
      have h1 := Complex.abs_re_le_norm (x - ν)
      rw [Complex.sub_re] at h1
      linarith [(abs_lt.1 (h1.trans_lt hxν)).1]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  · intro h0
    apply hu0
    funext w
    have := congrFun h0 (e (Sum.inl w))
    simpa using this
  · rw [hcomp, heq, hgr]
    funext j
    simp

end Classes

section Blocks

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A two-element class `{a, b}`: `det(ν − S)` is the `2 × 2` determinant of
`[[S_aa, S_ab], [S_ba, S_bb]]`. -/
@[tmio T, powerlib_foundation]
theorem det_pair_class {S : Matrix W W ℂ} {a b : W} (hab : a ≠ b) (hW : ∀ w, w = a ∨ w = b)
    (ν : ℂ) :
    (ν • (1 : Matrix W W ℂ) - S).det =
      (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![S a a, S a b; S b a, S b b]).det := by
  set f : Fin 2 → W := ![a, b] with hf
  have hinj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy hab
    · exact absurd hxy.symm hab
    · rfl
  have hsurj : Function.Surjective f := fun w => by
    rcases hW w with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f ⟨hinj, hsurj⟩) (ν • (1 : Matrix W W ℂ) - S)]
  congr 1
  ext x y
  fin_cases x <;> fin_cases y <;> simp [hf, one_apply, hab, hab.symm]

/-- Reindexing a class block: if the block `S`, reindexed by `e`, is `T(M + c)` (`T ≠ 0`), then
`det(ν − S) = 0` iff `det((ν/T − c) − M) = 0`: the roots are `ν = T(μ + c)`, `μ` an eigenvalue
of `M`. -/
@[tmio T, powerlib_foundation]
theorem class_det_reindex (e : V ≃ W) {S : Matrix W W ℂ} {M : Matrix V V ℂ} {T : ℝ}
    (hT : T ≠ 0) {c : ℂ} (hS : S.submatrix e e = (T : ℂ) • (M + c • 1)) (ν : ℂ) :
    (ν • (1 : Matrix W W ℂ) - S).det = 0 ↔ ((ν / T - c) • (1 : Matrix V V ℂ) - M).det = 0 := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hsub : (ν • (1 : Matrix W W ℂ) - S).submatrix e e = ν • (1 : Matrix V V ℂ) -
      S.submatrix e e := by
    ext i j
    simp [one_apply, e.injective.eq_iff]
  rw [← det_submatrix_equiv_self e (ν • (1 : Matrix W W ℂ) - S), hsub, hS]
  have h : ν • (1 : Matrix V V ℂ) - (T : ℂ) • (M + c • 1) = (T : ℂ) • ((ν / T - c) • 1 - M) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  rw [h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ hT0)]

/-- Swapping the two clusters conjugates the characteristic function of a cluster block with
damping blocks, `ModeCluster.clusterMatrix 0 0 Δ ε G₁ G₂ − diag(D₁, D₂)`:
`det(μ − (M(G₁, G₂) − diag(D₁, D₂))) = conj det(μ̄ − (M(Ḡ₂, Ḡ₁) − diag(D̄₂, D̄₁)))`. The class block
of `jΩ_m` is the conjugate of that of `jΩ_l`. Scalar damping is `D = σ I`
(`clusterMatrix_sub_damping`). -/
@[tmio T, powerlib_foundation]
theorem clusterMatrix_swap_det {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (Δ ε : ℝ) (G₁ : Matrix b a ℂ) (G₂ : Matrix a b ℂ) (D₁ : Matrix b b ℂ)
    (D₂ : Matrix a a ℂ) (μ : ℂ) :
    (μ • (1 : Matrix (b ⊕ a) (b ⊕ a) ℂ) - (ModeCluster.clusterMatrix 0 0 Δ ε G₁ G₂ -
      fromBlocks D₁ 0 0 D₂)).det =
      starRingEnd ℂ ((starRingEnd ℂ μ • (1 : Matrix (a ⊕ b) (a ⊕ b) ℂ) -
        (ModeCluster.clusterMatrix 0 0 Δ ε (G₂.map (starRingEnd ℂ)) (G₁.map (starRingEnd ℂ)) -
          fromBlocks (D₂.map (starRingEnd ℂ)) 0 0 (D₁.map (starRingEnd ℂ)))).det) := by
  rw [RingHom.map_det, ← det_submatrix_equiv_self (Equiv.sumComm b a)]
  congr 1
  ext (x | x) (y | y) <;>
    simp [ModeCluster.clusterMatrix, one_apply, Matrix.sub_apply, map_sub, map_ofNat]
  all_goals split_ifs
  all_goals simp [map_ofNat]
  all_goals ring

/-- Scalar damping blocks: `M(0, 0) − diag(σ_l I, σ_m I) = M(σ_l, σ_m)` for
`M = ModeCluster.clusterMatrix`. -/
@[tmio T, powerlib_foundation]
theorem clusterMatrix_sub_damping {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (σl σm Δ ε : ℝ) (G₁ : Matrix a b ℂ) (G₂ : Matrix b a ℂ) :
    ModeCluster.clusterMatrix 0 0 Δ ε G₁ G₂ - fromBlocks ((σl : ℂ) • 1) 0 0 ((σm : ℂ) • 1) =
      ModeCluster.clusterMatrix σl σm Δ ε G₁ G₂ := by
  ext (x | x) (y | y) <;> simp [ModeCluster.clusterMatrix, one_apply]
  all_goals split_ifs
  all_goals ring

/-- One mode per cluster: `det(μ − M)` is the characteristic function of the `2 × 2` slow flow,
`Combination.charFun σ_l σ_m Δ (ε² g₁g₂/4)` (`ModeCluster.charpoly_clusterMatrix` with
`k_l = k_m = 1`). -/
@[tmio T, powerlib_foundation]
theorem det_clusterMatrix_single {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] {a0 : a} {b0 : b} (ha : ∀ x, x = a0) (hb : ∀ y, y = b0)
    (σl σm Δ ε : ℝ) (G₁ : Matrix a b ℂ) (G₂ : Matrix b a ℂ) (μ : ℂ) :
    (μ • (1 : Matrix (a ⊕ b) (a ⊕ b) ℂ) - ModeCluster.clusterMatrix σl σm Δ ε G₁ G₂).det =
      charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * (G₁ a0 b0 * G₂ b0 a0)) μ := by
  have hca : Fintype.card a = 1 := Fintype.card_eq_one_iff.2 ⟨a0, ha⟩
  have hcb : Fintype.card b = 1 := Fintype.card_eq_one_iff.2 ⟨b0, hb⟩
  let _ : Unique a := ⟨⟨a0⟩, ha⟩
  let _ : Unique b := ⟨⟨b0⟩, hb⟩
  have h1 := congrArg (Polynomial.eval μ)
    ((ModeCluster.charpoly_clusterMatrix σl σm Δ ε G₁ G₂).1 (by rw [hca, hcb]))
  rw [hca, hcb, Nat.sub_self, pow_zero, one_mul, eval_charpoly, Polynomial.eval_comp,
    eval_charpoly, det_unique (n := a)] at h1
  rw [smul_one_eq_diagonal, ← scalar_apply, h1]
  simp [charFun, mul_apply]
  rw [ha default, hb default]
  ring

/-- A class block with zero off-diagonal entries: every root `ν` of `det(ν − S)` is a diagonal
entry `S_ww`. -/
@[tmio T, powerlib_foundation]
theorem det_diag_class {S : Matrix V V ℂ} (hS : ∀ w w', w ≠ w' → S w w' = 0) {ν : ℂ}
    (h : (ν • (1 : Matrix V V ℂ) - S).det = 0) : ∃ w, ν = S w w := by
  have e : ν • (1 : Matrix V V ℂ) - S = diagonal fun w => ν - S w w := by
    ext w w'
    by_cases hw : w = w'
    · subst hw
      simp
    · simp [one_apply, hw, hS w w' hw]
  rw [e, det_diagonal, Finset.prod_eq_zero_iff] at h
  obtain ⟨w, -, hw⟩ := h
  exact ⟨w, sub_eq_zero.1 hw⟩

end Blocks

section Floquet

open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Multi-group first-order Floquet theorem, stable direction (no Hamiltonian hypothesis).** In
the setting of `KreinGroups.floquet_classes_stable` (`Q A₀ P = diag(jα)`,
`A₀ + εF(t) + ε²R_ε(t)`, `N = Q(∫₀ᵀ e^{−sA₀} F e^{sA₀})P`), if for every class of equal
unperturbed multipliers `e^{jα_iT}` every eigenvalue of the block `N_gg` has negative real part,
then for all small `ε > 0` every Floquet multiplier has `|μ| < 1` (`classes_hurwitz`,
`KreinGroups.modal_monodromy_near`). Damping of order `ε` enters through `F`. -/
@[tmio T, powerlib_foundation] theorem floquet_classes_hurwitz {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ}
    (hT : 0 < T) (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P)
    (hH : ∀ i (ν : ℂ), (ν • (1 : Matrix {j // Complex.exp ((α j * T : ℝ) * I) =
        Complex.exp ((α i * T : ℝ) * I)} {j // Complex.exp ((α j * T : ℝ) * I) =
        Complex.exp ((α i * T : ℝ) * I)} ℂ) - N.submatrix Subtype.val Subtype.val).det = 0 →
      ν.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (Periodic.monodromy (fun t => A0 +
      ε • F t + ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨CM, hMexp⟩ := KreinGroups.modal_monodromy_near hPQ hQP hA hF hT hRc hRb hN
  have h := classes_hurwitz (fun i => Complex.norm_exp_ofReal_mul_I _) (lt_min one_pos hε1)
    hMexp hH
  filter_upwards [h] with ε hε μ v hv0 hμv
  have hPQv : ∀ v, P *ᵥ (Q *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hPQ, one_mulVec]
  refine hε μ (Q *ᵥ v) (fun h0 => hv0 (by rw [← hPQv v, h0, mulVec_zero])) ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hPQv, hμv, mulVec_smul]

/-- **Multi-group first-order Floquet theorem, unstable direction.** In the setting of
`floquet_classes_hurwitz`, if the block `N_gg` of the class of `e^{jα_{i₀}T}` has an eigenvalue
with `Re ν > 0`, then for all small `ε > 0` the monodromy has a multiplier `|μ| > 1`, with an
eigenvector (`class_unstable`). Any class size; the other multipliers need only differ from
`e^{jα_{i₀}T}`. -/
@[tmio T, powerlib_foundation] theorem floquet_class_unstable {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ}
    (hT : 0 < T) (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P)
    (i₀ : ι) {ν : ℂ} (hν : (ν • (1 : Matrix {j // Complex.exp ((α j * T : ℝ) * I) =
        Complex.exp ((α i₀ * T : ℝ) * I)} {j // Complex.exp ((α j * T : ℝ) * I) =
        Complex.exp ((α i₀ * T : ℝ) * I)} ℂ) - N.submatrix Subtype.val Subtype.val).det = 0)
    (hre : 0 < ν.re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (μ : ℂ) (y : X → ℂ), 1 < ‖μ‖ ∧ y ≠ 0 ∧
      (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) *ᵥ y = μ • y := by
  obtain ⟨CM, hMexp⟩ := KreinGroups.modal_monodromy_near hPQ hQP hA hF hT hRc hRb hN
  have h := class_unstable (fun i => Complex.norm_exp_ofReal_mul_I _) (lt_min one_pos hε1)
    hMexp i₀ hν hre
  filter_upwards [h] with ε ⟨μ, v, hμ, hv0, hv⟩
  refine ⟨μ, P *ᵥ v, hμ, fun h0 => hv0 ?_, ?_⟩
  · rw [← one_mulVec v, ← hQP, ← mulVec_mulVec, h0, mulVec_zero]
  · have e1 : P *ᵥ ((Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) * P) *ᵥ v) = (Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) *ᵥ (P *ᵥ v) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul,
        ← mulVec_mulVec]
    rw [← e1, hv, mulVec_smul]

end Floquet

section Detuned

open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The detuned pump, stable direction.** `floquet_classes_hurwitz` for the system pumped at
`ω + εa` (`BlockAveraging.physJ`), after the time scaling of
`CombinationDetuned.monodromy_detuned`: the modal average is that of
`A₀' − (a/ω)A₀c + Re{A₁e^{jωs}}` over `T = 2π/ω`. No Hamiltonian hypothesis; `A₀'` may damp. -/
@[tmio T, powerlib_foundation] theorem detuned_classes_hurwitz {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ)
    {ε1 CR : ℝ} (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS A0c (-s) *
      (A0' - (a / ω) • A0c + modReal A1 ω s) * expS A0c s).map (algebraMap ℝ ℂ) * P)
    (hH : ∀ i (ν : ℂ), (ν • (1 : Matrix {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I)}
        {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I)} ℂ) -
        N.submatrix Subtype.val Subtype.val).det = 0 → ν.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε) (2 * Real.pi / (ω + ε * a))
        0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨ε2, C2, hε2, hpos, hRc', hRb'⟩ :=
    CombinationDetuned.detunedRem_bound A0c A0' A1 hω hε1 hRc hRb a
  have hF : Continuous fun s => A0' - (a / ω) • A0c + modReal A1 ω s :=
    continuous_const.add (TwoToOne.continuous_modReal A1 ω)
  have h := floquet_classes_hurwitz hPQ hQP hA hF (by positivity) hε2 hRc' hRb' hN hH
  filter_upwards [h, Ioo_mem_nhdsGT hε2] with ε hε ⟨h0, h1⟩
  have hp : 0 < ω + ε * a := by linarith [(hpos ε h0 h1.le).1]
  rw [CombinationDetuned.monodromy_detuned A0c A0' A1 Rm hω hp (hRc ε h0 (hpos ε h0 h1.le).2)]
  exact hε

/-- **The detuned pump, unstable direction.** `floquet_class_unstable` for the system pumped at
`ω + εa`: an eigenvalue `Re ν > 0` of one class block gives Floquet instability for all small
`ε > 0`. -/
@[tmio T, powerlib_foundation] theorem detuned_class_unstable {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ)
    {ε1 CR : ℝ} (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS A0c (-s) *
      (A0' - (a / ω) • A0c + modReal A1 ω s) * expS A0c s).map (algebraMap ℝ ℂ) * P)
    (i₀ : ι) {ν : ℂ}
    (hν : (ν • (1 : Matrix {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i₀ * (2 * Real.pi / ω) : ℝ) * I)}
        {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i₀ * (2 * Real.pi / ω) : ℝ) * I)} ℂ) -
        N.submatrix Subtype.val Subtype.val).det = 0) (hre : 0 < ν.re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (physJ A0c A0' A1 Rm (ω + ε * a) ε)
      (2 * Real.pi / (ω + ε * a)) := by
  obtain ⟨ε2, C2, hε2, hpos, hRc', hRb'⟩ :=
    CombinationDetuned.detunedRem_bound A0c A0' A1 hω hε1 hRc hRb a
  have hF : Continuous fun s => A0' - (a / ω) • A0c + modReal A1 ω s :=
    continuous_const.add (TwoToOne.continuous_modReal A1 ω)
  have h := floquet_class_unstable hPQ hQP hA hF (by positivity) hε2 hRc' hRb' hN i₀ hν hre
  filter_upwards [h, Ioo_mem_nhdsGT hε2] with ε ⟨μ, y, hμ, hy0, hy⟩ ⟨h0, h1⟩
  have hp : 0 < ω + ε * a := by linarith [(hpos ε h0 h1.le).1]
  refine ⟨μ, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨y, hy0, ?_⟩, hμ⟩
  rw [CombinationDetuned.monodromy_detuned A0c A0' A1 Rm hω hp (hRc ε h0 (hpos ε h0 h1.le).2)]
  exact hy

/-- **The class block of a sum pair is the damped slow flow.** For a class `{i, i'}` with
`α_i − α_i' = ω` (a sum-type pair `jΩ_l`, `−jΩ_m`), the roots `ν` of the class block of the
detuned modal average are `ν = T(μ + jφ)` with `μ` a root of `Combination.charFun σ_l σ_m Δ
(c₁c₂/4)`: `σ_l = −Re(QA₀'P)_ii`, `σ_m = −Re(QA₀'P)_i'i'`,
`Δ = a + Im(QA₀'P)_i'i' − Im(QA₀'P)_ii`, `c₁ = (QA₁P)_ii'`, `c₂ = (QĀ₁P)_i'i`, `T = 2π/ω`
(`KreinGroups.detuned_avg_apply`, `CombinationAveraging.det_slowMatrix_add`). -/
@[tmio T, powerlib_foundation] theorem detuned_pair_charFun {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (a : ℝ) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS A0c (-s) *
      (A0' - (a / ω) • A0c + modReal A1 ω s) * expS A0c s).map (algebraMap ℝ ℂ) * P)
    {i₀ i i' : ι} (hii' : i ≠ i') (hα : α i - α i' = ω)
    (hW : ∀ j, Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
      Complex.exp ((α i₀ * (2 * Real.pi / ω) : ℝ) * I) ↔ j = i ∨ j = i')
    {σl σm Δ φ : ℝ} (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) i i).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) i' i').re)
    (hΔ : Δ = a + ((Q * A0'.map (algebraMap ℝ ℂ) * P) i' i').im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) i i).im)
    (hφ : φ = (((Q * A0'.map (algebraMap ℝ ℂ) * P) i i).im +
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) i' i').im) / 2 - a / ω * (α i + α i') / 2) (ν : ℂ) :
    (ν • (1 : Matrix {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i₀ * (2 * Real.pi / ω) : ℝ) * I)}
        {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i₀ * (2 * Real.pi / ω) : ℝ) * I)} ℂ) -
        N.submatrix Subtype.val Subtype.val).det = 0 ↔
      charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * ((Q * A1 * P) i i' *
        (Q * A1.map (starRingEnd ℂ) * P) i' i)) (ν / ((2 * Real.pi / ω : ℝ) : ℂ) - φ * I) = 0 := by
  set T : ℝ := 2 * Real.pi / ω with hT
  have hT0 : (T : ℂ) ≠ 0 := by
    have : T ≠ 0 := by positivity
    exact_mod_cast this
  rw [det_pair_class (a := ⟨i, (hW i).2 (Or.inl rfl)⟩) (b := ⟨i', (hW i').2 (Or.inr rfl)⟩)
    (fun h => hii' (congrArg Subtype.val h)) (fun w => by
      rcases (hW w.1).1 w.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h))]
  simp only [submatrix_apply]
  have h00 := KreinGroups.detuned_avg_apply hPQ hQP hA hω A0' A1 a hN (j := i) (j' := i) (n := 0)
    (by simp)
  have h11 := KreinGroups.detuned_avg_apply hPQ hQP hA hω A0' A1 a hN (j := i') (j' := i')
    (n := 0) (by simp)
  have h01 := KreinGroups.detuned_avg_apply hPQ hQP hA hω A0' A1 a hN (j := i) (j' := i') (n := -1)
    (by push_cast; linarith)
  have h10 := KreinGroups.detuned_avg_apply hPQ hQP hA hω A0' A1 a hN (j := i') (j' := i) (n := 1)
    (by push_cast; linarith)
  rw [KreinGroups.detuned_diag_apply hA] at h00 h11
  simp only [ite_true, add_zero, zero_add, show ((-1 : ℤ) + 1 = 0) from rfl,
    show ((1 : ℤ) - 1 = 0) from rfl, show ((-1 : ℤ) ≠ 0) by decide,
    show ((-1 : ℤ) - 1 ≠ 0) by decide, show ((1 : ℤ) ≠ 0) by decide,
    show ((1 : ℤ) + 1 ≠ 0) by decide, show ((0 : ℤ) - 1 ≠ 0) by decide, ite_false]
    at h00 h11 h01 h10
  rw [← hT] at h00 h11 h01 h10
  set d := (Q * A0'.map (algebraMap ℝ ℂ) * P) i i with hd
  set d' := (Q * A0'.map (algebraMap ℝ ℂ) * P) i' i' with hd'
  have hkey : a / ω * α i - a / ω * α i' = a := by
    rw [← mul_sub, hα, div_mul_cancel₀ a hω.ne']
  have hS : !![N i i, N i i'; N i' i, N i' i'] = (T : ℂ) • (slowMatrix σl σm Δ 1
      ((Q * A1 * P) i i') ((Q * A1.map (starRingEnd ℂ) * P) i' i) +
        ((φ : ℂ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [h00, h01, h10, h11]
    ext x y
    fin_cases x <;> fin_cases y
    · simp only [Combination.slowMatrix, Fin.zero_eta, Fin.isValue, of_apply, cons_val',
        cons_val_zero, empty_val', cons_val_fin_one, Matrix.smul_apply, Matrix.add_apply,
        one_apply_eq, smul_eq_mul, mul_one]
      congr 1
      apply Complex.ext <;> simp <;> linarith
    · simp [Combination.slowMatrix]
    · simp [Combination.slowMatrix]
    · simp only [Combination.slowMatrix, Fin.mk_one, Fin.isValue, of_apply, cons_val',
        cons_val_one, cons_val_fin_one, empty_val', Matrix.smul_apply, Matrix.add_apply,
        one_apply_eq, smul_eq_mul, mul_one]
      congr 1
      apply Complex.ext <;> simp <;> linarith
  have hsplit : ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![N i i, N i i'; N i' i, N i' i'] =
      (T : ℂ) • ((ν / T) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (slowMatrix σl σm Δ 1
        ((Q * A1 * P) i i') ((Q * A1.map (starRingEnd ℂ) * P) i' i) +
          ((φ : ℂ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [hS, smul_sub, smul_smul, mul_div_cancel₀ _ hT0]
  rw [hsplit, det_smul, Fintype.card_fin, mul_eq_zero, or_iff_right (pow_ne_zero 2 hT0),
    CombinationAveraging.det_slowMatrix_add]

end Detuned

section Paper

open scoped Matrix.Norms.Operator
open NetworkOscillator (stateMatrix modMatrix modeVec)
open Element (pump)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The damped paper network pumped at `ω`: `BlockAveraging.physJ` with `A₀c = stateMatrix L 0`,
`A₀' = diag(0, −D̂)` and `R = 0` is `stateMatrix L (εD̂) + ε Re{A₁e^{jωt}}`, the first-order form
of `φ̈ + εD̂φ̇ + Lφ + ε(modulation) = 0`. -/
@[tmio T, powerlib_foundation]
theorem physJ_damped (L Dh : Matrix n n ℝ) (A1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) (ω ε t : ℝ) :
    physJ (stateMatrix L 0) (fromBlocks 0 0 0 (-Dh)) A1 (fun _ _ => 0) ω ε t =
      stateMatrix L (ε • Dh) + ε • modReal A1 ω t := by
  rw [physJ, NetworkOscillator.stateMatrix_eq, NetworkOscillator.stateMatrix_eq, smul_add,
    fromBlocks_smul]
  simp only [smul_zero, smul_neg, smul_zero, add_zero]
  rw [← add_assoc, fromBlocks_add]
  simp

/-- The damping coefficient of the paper's modes: for `r = [v; jΩv]` (`star v ⬝ᵥ v = 1`) and its
Krein row, `l_vᴴ diag(0, −D̂) [w; jΩw] = −vᴴD̂w/2` (`Krein.pumpBar_kreinLeft`). -/
@[tmio T, powerlib_foundation]
theorem damping_modeVec {Ω : ℝ} (hΩ : Ω ≠ 0) {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) (w : n → ℂ)
    (Dh : Matrix n n ℝ) :
    kreinLeft (-Matrix.J n ℂ) (modeVec Ω v) ⬝ᵥ
      ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) *ᵥ
        modeVec Ω w) = -(star v ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ w)) / 2 := by
  have hJJ : (-Matrix.J n ℂ) * (-Matrix.J n ℂ) = -1 := by rw [neg_mul_neg, Matrix.J_squared]
  have hJ : -Matrix.J n ℂ = fromBlocks 0 1 (-1) 0 := by simp [Matrix.J, fromBlocks_neg]
  have hA : (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) =
      -Matrix.J n ℂ * fromBlocks 0 (Dh.map (algebraMap ℝ ℂ)) 0 0 := by
    rw [hJ, fromBlocks_multiply, fromBlocks_map]
    simp [Matrix.map_neg]
  have h := Krein.pumpBar_kreinLeft hJJ (fromBlocks 0 (Dh.map (algebraMap ℝ ℂ)) 0 0)
    (modeVec Ω v) (modeVec Ω w)
  rw [Element.pumpBar, ← hA, NetworkOscillator.kreinQ_modeVec Ω hv] at h
  rw [h]
  have h2 : star (modeVec Ω v) ⬝ᵥ (fromBlocks 0 (Dh.map (algebraMap ℝ ℂ)) 0 0 *ᵥ modeVec Ω w) =
      (Ω : ℂ) * I * (star v ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ w)) := by
    rw [NetworkOscillator.modeVec, NetworkOscillator.modeVec, fromBlocks_mulVec,
      Function.star_sumElim, sumElim_dotProduct_sumElim]
    simp [mulVec_smul, dotProduct_smul]
  rw [h2]
  have hΩ' : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  field_simp
  push_cast
  ring_nf

omit [DecidableEq n] in
/-- For real vectors `v_k`, `v_k'` and real `D̂`, `v_kᴴD̂v_k'` is real. -/
@[tmio T, powerlib_foundation]
theorem damping_im {v : n → n → ℂ} (hvr : ∀ k, star (v k) = v k) (Dh : Matrix n n ℝ)
    (k k' : n) : (star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k')).im = 0 := by
  apply Complex.conj_eq_iff_im.1
  rw [← Complex.star_def, ← star_dotProduct_star, ← Modal.complexify_mulVec_star, star_star]
  simp only [hvr]
  exact dotProduct_comm _ _

/-- The diagonal damping entries of the paper network in its modal frame
(`KreinGroups.network_frame`): for real unit `v_k`, `x_k = v_kᴴD̂v_k` is real and
`(Q diag(0, −D̂) P)_kk = −x_k/2` at both `inl k` and `inr k` (`damping_modeVec`). -/
@[tmio T, powerlib_foundation] theorem damping_frame {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k) (Dh : Matrix n n ℝ)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k))))
    (k : n) :
    (star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k)).im = 0 ∧
      (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P)
        (Sum.inl k) (Sum.inl k) = -(star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k)) / 2 ∧
      (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P)
        (Sum.inr k) (Sum.inr k) = -(star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k)) / 2 := by
  set x := star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k) with hx
  have hxr : starRingEnd ℂ x = x := Complex.conj_eq_iff_im.2 (damping_im hvr Dh k k)
  refine ⟨damping_im hvr Dh k k, ?_, ?_⟩
  · rw [CombinationAveraging.mul_mul_apply_vec, hQl k, hPl k]
    exact damping_modeVec (hΩ k).ne' (hvv k) (v k) Dh
  · rw [CombinationAveraging.mul_mul_apply_vec, hQr k, hPr k, Modal.complexify_mulVec_star,
      star_dotProduct_star, dotProduct_comm, damping_modeVec (hΩ k).ne' (hvv k) (v k) Dh, star_div₀,
      star_neg, Complex.star_def, hxr]
    congr 1
    exact Complex.ext (by simp) (by simp)

omit [Fintype n] in
/-- Scalar damping on a cluster: `v_iᴴD̂v_i' = 2σδ_ii'` makes the damping block
`(v_iᴴD̂v_i'/2)` equal to `σ I`. -/
@[tmio T, powerlib_foundation]
theorem damping_block_scalar [Fintype n] {Ω : n → ℝ} {c : ℝ} {v : n → n → ℂ} (Dh : Matrix n n ℝ)
    {σ : ℝ} (h : ∀ i i' : {k // Ω k = c}, star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') =
      if i = i' then ((2 * σ : ℝ) : ℂ) else 0) :
    (of fun (i i' : {k // Ω k = c}) => star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') / 2) =
      (σ : ℂ) • 1 := by
  ext i i'
  rw [of_apply, h, Matrix.smul_apply, one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

omit [DecidableEq n] in
/-- For real modes the conjugate damping block of `network_cluster_class` is the damping block
`(v_jᵀD̂v_j'/2)` (`damping_im`). -/
@[tmio T, powerlib_foundation]
theorem damping_block_conj {v : n → n → ℂ} (hvr : ∀ k, star (v k) = v k) (Dh : Matrix n n ℝ)
    {p : n → Prop} :
    (of fun (j j' : {k // p k}) =>
      starRingEnd ℂ (star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j')) / 2) =
      of fun (j j' : {k // p k}) => star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j') / 2 := by
  ext j j'
  rw [of_apply, of_apply, Complex.conj_eq_iff_im.2 (damping_im hvr Dh j j')]

/-- **The class block of two clusters is the cluster slow flow with its damping blocks.** For the
network in the modal frame of `KreinGroups.network_frame`, pumped at `ω = Ω_l + Ω_m` (`Ω_l ≠ Ω_m`,
both possibly repeated eigenvalues) with sum non-resonance in frequency form and any real `D̂`,
the class of `jΩ_l` is `{inl i : Ω_i = Ω_l} ∪ {inr j : Ω_j = Ω_m}`, and its block of the detuned
modal average (`KreinGroups.detuned_avg_apply`) is `T(M − diag(D_l, D_m) + jφ)`:
`M = ModeCluster.clusterMatrix 0 0 a 1 G_lm Ḡ_ml` with the mode coefficients
`G_lm = (l_iᴴA₁r_j)`, `Ḡ_ml = (conj l_jᴴA₁r_i)`; the damping blocks
`D_l = (v_iᴴD̂v_i'/2) = V_lᴴD̂V_l/2` and `D_m = (conj v_jᴴD̂v_j'/2)` (`damping_modeVec`: the factor
`1/2`); `φ = (a/ω)(Ω_m − Ω_l)/2`, `T = 2π/ω`. Scalar damping `D_l = σ_l I`, `D_m = σ_m I` gives
`ModeCluster.clusterMatrix σ_l σ_m a 1 G_lm Ḡ_ml` (`clusterMatrix_sub_damping`). -/
@[tmio T, powerlib_foundation]
theorem network_cluster_class {L : Matrix n n ℝ} {Pm : Matrix n n ℂ} {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ} (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I))
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k))))
    (Dh : Matrix n n ℝ) {ω : ℝ} (hω : 0 < ω) (a : ℝ) {N : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS (stateMatrix L 0) (-s) *
      ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) - (a / ω) • stateMatrix L 0 +
        modReal (modMatrix Pm) ω s) * expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P)
    {Ωl Ωm : ℝ} (hlm : Ωl ≠ Ωm) (hsum : Ωl + Ωm = ω)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / ω) : ℝ) * I) = 1 →
      (Ω k = Ωl ∧ Ω k' = Ωm) ∨ (Ω k = Ωm ∧ Ω k' = Ωl))
    {l0 m0 : n} (hl0 : Ω l0 = Ωl) (hm0 : Ω m0 = Ωm) {i₀ : n ⊕ n}
    (hi₀ : Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * (2 * Real.pi / ω) : ℝ) * I) =
      Complex.exp ((Ωl * (2 * Real.pi / ω) : ℝ) * I)) :
    ∃ e : {k // Ω k = Ωl} ⊕ {k // Ω k = Ωm} ≃
        {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * (2 * Real.pi / ω) : ℝ) * I) =
          Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * (2 * Real.pi / ω) : ℝ) * I)},
      (N.submatrix Subtype.val Subtype.val).submatrix e e =
        ((2 * Real.pi / ω : ℝ) : ℂ) • (ModeCluster.clusterMatrix 0 0 a 1
          (of fun (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}) =>
            pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i)))
              (modeVec Ωm (v j)))
          (of fun (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}) => starRingEnd ℂ
            (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
              (modeVec Ωl (v i)))) -
          fromBlocks (of fun (i i' : {k // Ω k = Ωl}) =>
              star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') / 2) 0 0
            (of fun (j j' : {k // Ω k = Ωm}) =>
              starRingEnd ℂ (star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j')) / 2) +
          (((a / ω * (Ωm - Ωl) / 2 : ℝ) : ℂ) * I) • 1) := by
  set T : ℝ := 2 * Real.pi / ω with hT
  have hE1 : Complex.exp (((Ωl + Ωm) * T : ℝ) * I) = 1 := by
    rw [hsum, show ω * T = 2 * Real.pi by rw [hT]; field_simp]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hinl : ∀ i : {k // Ω k = Ωl},
      Complex.exp ((Sum.elim Ω (fun k => -Ω k) (Sum.inl i.1) * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I) := fun i => by
    rw [hi₀, Sum.elim_inl, i.2]
  have hinr : ∀ j : {k // Ω k = Ωm},
      Complex.exp ((Sum.elim Ω (fun k => -Ω k) (Sum.inr j.1) * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I) := fun j => by
    rw [hi₀, Sum.elim_inr, j.2, KreinGroups.exp_eq_iff, show -Ωm - Ωl = -(Ωl + Ωm) by ring,
      neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hE1, inv_one]
  set f : {k // Ω k = Ωl} ⊕ {k // Ω k = Ωm} →
      {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} :=
    Sum.elim (fun i => ⟨Sum.inl i.1, hinl i⟩) (fun j => ⟨Sum.inr j.1, hinr j⟩) with hf
  have hinj : Function.Injective f := by
    rintro (i | j) (i' | j') h <;> simp [hf, Subtype.ext_iff] at h ⊢ <;> exact h
  have hsurj : Function.Surjective f := by
    rintro ⟨k | k, hk⟩
    · rw [hi₀, Sum.elim_inl] at hk
      have h1 := (KreinGroups.exp_eq_iff T _ _).1 hk
      rcases hnr k m0 (by rw [show Ω k + Ω m0 = (Ω k - Ωl) + (Ωl + Ωm) by rw [hm0]; ring,
        KreinGroups.exp_add_mul, h1, hE1, one_mul]) with ⟨h, -⟩ | ⟨-, h⟩
      · exact ⟨Sum.inl ⟨k, h⟩, rfl⟩
      · exact absurd (hm0 ▸ h).symm hlm
    · rw [hi₀, Sum.elim_inr] at hk
      have h1 := (KreinGroups.exp_eq_iff T _ _).1 hk.symm
      rw [sub_neg_eq_add, ← hl0] at h1
      rcases hnr l0 k h1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact ⟨Sum.inr ⟨k, h⟩, rfl⟩
      · exact absurd (hl0 ▸ h) hlm
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  have hΩl : Ωl ≠ 0 := by rw [← hl0]; exact (hΩ l0).ne'
  have hΩm : Ωm ≠ 0 := by rw [← hm0]; exact (hΩ m0).ne'
  have hω' : (ω : ℂ) = Ωl + Ωm := by exact_mod_cast hsum.symm
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hfirst : ∀ x y, (Q * ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
      (a / ω) • stateMatrix L 0).map (algebraMap ℝ ℂ) * P) x y =
      (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P) x y -
        ((a / ω : ℝ) : ℂ) * (if x = y then ((Sum.elim Ω (fun k => -Ω k) x : ℝ) : ℂ) * I
          else 0) := by
    intro x y
    have e : ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        (a / ω) • stateMatrix L 0).map (algebraMap ℝ ℂ) =
        (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) -
          ((a / ω : ℝ) : ℂ) • (stateMatrix L 0).map (algebraMap ℝ ℂ) := by
      ext; simp
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hA,
      Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  have hdl : ∀ i i' : {k // Ω k = Ωl}, (Q * (fromBlocks 0 0 0 (-Dh) :
      Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P) (Sum.inl i.1) (Sum.inl i'.1) =
      -(star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i')) / 2 := by
    intro i i'
    rw [CombinationAveraging.mul_mul_apply_vec, hQl, hPl, i.2, i'.2,
      damping_modeVec hΩl (hvv i) (v i') Dh]
  have hdm : ∀ j j' : {k // Ω k = Ωm}, (Q * (fromBlocks 0 0 0 (-Dh) :
      Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P) (Sum.inr j.1) (Sum.inr j'.1) =
      -starRingEnd ℂ (star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j')) / 2 := by
    intro j j'
    rw [CombinationAveraging.mul_mul_apply_vec, hQr, hPr, Modal.complexify_mulVec_star,
      star_dotProduct_star, dotProduct_comm, j.2, j'.2, damping_modeVec hΩm (hvv j) (v j') Dh]
    simp
  have hpl : ∀ (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}),
      (Q * modMatrix Pm * P) (Sum.inl i.1) (Sum.inr j.1) =
        pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i))) (modeVec Ωm (v j)) := by
    intro i j
    rw [CombinationAveraging.mul_mul_apply_vec, hQl, hPr, i.2, j.2]
    rfl
  have hpr : ∀ (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}),
      (Q * (modMatrix Pm).map (starRingEnd ℂ) * P) (Sum.inr j.1) (Sum.inl i.1) =
        starRingEnd ℂ (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
          (modeVec Ωl (v i))) := by
    intro j i
    rw [CombinationAveraging.mul_mul_apply_vec, hQr, hPl, i.2, j.2, Combination.conj_pump]
    rfl
  have h2 : (Ωl : ℂ) + Ωm ≠ 0 := hω' ▸ hωc
  ext (i | j) (i' | j')
  · show N (Sum.inl i.1) (Sum.inl i'.1) = _
    rw [KreinGroups.detuned_avg_apply hPQ hQP hA hω _ (modMatrix Pm) a hN (n := 0)
      (by simp [i.2, i'.2]), hfirst, hdl]
    by_cases h : i = i'
    · subst h
      simp [ModeCluster.clusterMatrix, i.2]
      rw [hT]
      push_cast
      rw [hω']
      field_simp
      ring
    · have h' : i.1 ≠ i'.1 := fun h'' => h (Subtype.ext h'')
      simp [ModeCluster.clusterMatrix, h, h']
      rw [hT]
      push_cast
      ring
  · show N (Sum.inl i.1) (Sum.inr j'.1) = _
    rw [KreinGroups.detuned_avg_apply hPQ hQP hA hω _ (modMatrix Pm) a hN (n := -1)
      (by simp [i.2, j'.2]; linarith), hpl]
    simp [ModeCluster.clusterMatrix]
    rw [hT]
    push_cast
    ring
  · show N (Sum.inr j.1) (Sum.inl i'.1) = _
    rw [KreinGroups.detuned_avg_apply hPQ hQP hA hω _ (modMatrix Pm) a hN (n := 1)
      (by simp [i'.2, j.2]; linarith), hpr]
    simp [ModeCluster.clusterMatrix]
    rw [hT]
    push_cast
    ring
  · show N (Sum.inr j.1) (Sum.inr j'.1) = _
    rw [KreinGroups.detuned_avg_apply hPQ hQP hA hω _ (modMatrix Pm) a hN (n := 0)
      (by simp [j.2, j'.2]), hfirst, hdm]
    by_cases h : j = j'
    · subst h
      simp [ModeCluster.clusterMatrix, j.2]
      rw [hT]
      push_cast
      rw [hω']
      field_simp
      ring
    · have h' : j.1 ≠ j'.1 := fun h'' => h (Subtype.ext h'')
      simp [ModeCluster.clusterMatrix, h, h']
      rw [hT]
      push_cast
      ring

omit [Fintype n] [DecidableEq n] in
/-- The classes away from the pumped clusters: under the sum non-resonance in frequency form and
without difference coincidences between distinct frequencies outside the clusters
(`e^{j(Ω_k − Ω_k')T} = 1 ⇒ Ω_k = Ω_k'` for `Ω_k ≠ Ω_l, Ω_m`), every member `j` of the class of
`inl k` or `inr k` (`Ω_k ≠ Ω_l, Ω_m`) has the same modal frequency `α_j = α_i`: the class is one
side of the eigenspace of `Ω_k`. -/
@[tmio T, powerlib_foundation] theorem network_other_class {Ω : n → ℝ} {T Ωl Ωm : ℝ}
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * T : ℝ) * I) = 1 →
      (Ω k = Ωl ∧ Ω k' = Ωm) ∨ (Ω k = Ωm ∧ Ω k' = Ωl))
    (hnd : ∀ k k', Ω k ≠ Ωl → Ω k ≠ Ωm →
      Complex.exp (((Ω k - Ω k') * T : ℝ) * I) = 1 → Ω k = Ω k')
    {k : n} (hkl : Ω k ≠ Ωl) (hkm : Ω k ≠ Ωm) {i : n ⊕ n} (hi : i = Sum.inl k ∨ i = Sum.inr k)
    (j : n ⊕ n)
    (hj : Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
      Complex.exp ((Sum.elim Ω (fun k => -Ω k) i * T : ℝ) * I)) :
    Sum.elim Ω (fun k => -Ω k) j = Sum.elim Ω (fun k => -Ω k) i := by
  have h1 := (KreinGroups.exp_eq_iff T _ _).1 hj.symm
  rcases hi with rfl | rfl <;> rcases j with k' | k' <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 ⊢
  · exact (hnd k k' hkl hkm h1).symm
  · rw [sub_neg_eq_add] at h1
    rcases hnr k k' h1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hkl
    · exact absurd h hkm
  · rw [show -Ω k - Ω k' = -(Ω k' + Ω k) by ring, neg_mul, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, inv_eq_one] at h1
    rcases hnr k' k h1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h hkm
    · exact absurd h hkl
  · rw [show -Ω k - -Ω k' = Ω k' - Ω k by ring] at h1
    have h2 := (KreinGroups.exp_eq_iff T _ _).1 hj
    simp only [Sum.elim_inr] at h2
    rw [show -Ω k' - -Ω k = Ω k - Ω k' by ring] at h2
    rw [hnd k k' hkl hkm h2]

/-- **Clusters at Floquet level, unstable direction.** The network
`φ̈ + εD̂φ̇ + (L + ε Re{P̂e^{jω_pt}})φ = 0` (`Lᵀ = L`, real orthonormal eigenbasis, `Ω_k > 0`)
pumped at `ω_p = Ω_l + Ω_m + εa`, where `Ω_l ≠ Ω_m` may be repeated eigenvalues (clusters
`{k : Ω_k = Ω_l}`, `{k : Ω_k = Ω_m}`), with the sum non-resonance in frequency form and any real
`D̂`: if the damped cluster slow flow `M − diag(D_l, D_m)`, `M = ModeCluster.clusterMatrix 0 0 a 1
G_lm Ḡ_ml`, with the damping blocks `D_l = V_lᵀD̂V_l/2 = (v_iᵀD̂v_i'/2)` and `D_m = V_mᵀD̂V_m/2`,
has an eigenvalue with `Re μ > 0`, the network is Floquet unstable for all small `ε > 0`
(`network_cluster_class`, `detuned_class_unstable`). Scalar damping `V_lᵀD̂V_l = 2σ_l I`,
`V_mᵀD̂V_m = 2σ_m I` gives `ModeCluster.clusterMatrix σ_l σ_m a 1 G_lm Ḡ_ml`
(`damping_block_scalar`, `clusterMatrix_sub_damping`). -/
@[tmio T, powerlib_foundation]
theorem paper_cluster_unstable {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) (Dh : Matrix n n ℝ)
    {Ωl Ωm : ℝ} (hlm : Ωl ≠ Ωm) {l0 m0 : n} (hl0 : Ω l0 = Ωl) (hm0 : Ω m0 = Ωm)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) = 1 →
      (Ω k = Ωl ∧ Ω k' = Ωm) ∨ (Ω k = Ωm ∧ Ω k' = Ωl))
    (a : ℝ) {μs : ℂ}
    (hμ : (μs • (1 : Matrix ({k // Ω k = Ωl} ⊕ {k // Ω k = Ωm})
        ({k // Ω k = Ωl} ⊕ {k // Ω k = Ωm}) ℂ) - (ModeCluster.clusterMatrix 0 0 a 1
          (of fun (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}) =>
            pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i)))
              (modeVec Ωm (v j)))
          (of fun (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}) => starRingEnd ℂ
            (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
              (modeVec Ωl (v i)))) -
          fromBlocks (of fun (i i' : {k // Ω k = Ωl}) =>
              star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') / 2) 0 0
            (of fun (j j' : {k // Ω k = Ωm}) =>
              star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j') / 2))).det = 0)
    (hre : 0 < μs.re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => stateMatrix L (ε • Dh) +
        ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t) (2 * Real.pi / (Ωl + Ωm + ε * a)) := by
  obtain ⟨P, Q, hPQ, hQP, hA, -, hPl, hPr, hQl, hQr⟩ := KreinGroups.network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hω0 : 0 < Ωl + Ωm := by rw [← hl0, ← hm0]; exact add_pos (hΩ l0) (hΩ m0)
  obtain ⟨N, hN⟩ : ∃ N, N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / (Ωl + Ωm),
      expS (stateMatrix L 0) (-s) * ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        (a / (Ωl + Ωm)) • stateMatrix L 0 + modReal (modMatrix Pm) (Ωl + Ωm) s) *
          expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P := ⟨_, rfl⟩
  have hTpos : 0 < 2 * Real.pi / (Ωl + Ωm) := by positivity
  have hT0 : ((2 * Real.pi / (Ωl + Ωm) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
  obtain ⟨e, he⟩ := network_cluster_class hΩ hvv hPQ hQP hA hPl hPr hQl hQr Dh hω0 a hN hlm rfl
    hnr hl0 hm0 (i₀ := Sum.inl l0) (by rw [Sum.elim_inl, hl0])
  rw [damping_block_conj hvr] at he
  have hν := (class_det_reindex e hTpos.ne' he (((2 * Real.pi / (Ωl + Ωm) : ℝ) : ℂ) *
    (μs + ((a / (Ωl + Ωm) * (Ωm - Ωl) / 2 : ℝ) : ℂ) * I))).2 (by
      rw [mul_div_cancel_left₀ _ hT0, add_sub_cancel_right]
      exact hμ)
  have hu := detuned_class_unstable hPQ hQP hA hω0 _ (modMatrix Pm) (fun _ _ => 0) one_pos
    (fun _ _ _ => continuous_const) (CR := 0) (fun _ _ _ _ => by simp) a hN (Sum.inl l0) hν (by
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
      exact mul_pos hTpos hre)
  filter_upwards [hu] with ε hε
  rw [show (fun t => stateMatrix L (ε • Dh) + ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t)
    = physJ (stateMatrix L 0) (fromBlocks 0 0 0 (-Dh)) (modMatrix Pm) (fun _ _ => 0)
      (Ωl + Ωm + ε * a) ε from funext fun t => (physJ_damped L Dh _ _ ε t).symm]
  exact hε

/-- **Clusters at Floquet level, damped, stable direction.** In the setting of
`paper_cluster_unstable`, if every eigenvalue of the damped cluster slow flow
`M − diag(D_l, D_m)` (any real `D̂`, damping blocks `D_l = V_lᵀD̂V_l/2`, `D_m = V_mᵀD̂V_m/2`, not
necessarily multiples of `I`) has `Re μ < 0`, the other modes are damped (`v_kᵀD̂v_k > 0`, `D̂`
diagonal on the other eigenspaces) and distinct frequencies outside the clusters have no
difference coincidence, then for all small `ε > 0` every Floquet multiplier has `|μ| < 1`. The
class of `jΩ_m` has the conjugate block (`clusterMatrix_swap_det`); every other class is a
diagonal block (`network_other_class`). -/
@[tmio T, powerlib_foundation]
theorem paper_cluster_stable {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) (Dh : Matrix n n ℝ)
    {Ωl Ωm : ℝ} (hlm : Ωl ≠ Ωm) {l0 m0 : n} (hl0 : Ω l0 = Ωl) (hm0 : Ω m0 = Ωm)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) = 1 →
      (Ω k = Ωl ∧ Ω k' = Ωm) ∨ (Ω k = Ωm ∧ Ω k' = Ωl))
    (hnd : ∀ k k', Ω k ≠ Ωl → Ω k ≠ Ωm →
      Complex.exp (((Ω k - Ω k') * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) = 1 → Ω k = Ω k')
    (hDo : ∀ k k', Ω k ≠ Ωl → Ω k ≠ Ωm → Ω k = Ω k' → k ≠ k' →
      star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k') = 0)
    (hσ : ∀ k, Ω k ≠ Ωl → Ω k ≠ Ωm →
      0 < (star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k)).re)
    (a : ℝ)
    (hH : ∀ μ : ℂ, (μ • (1 : Matrix ({k // Ω k = Ωl} ⊕ {k // Ω k = Ωm})
        ({k // Ω k = Ωl} ⊕ {k // Ω k = Ωm}) ℂ) - (ModeCluster.clusterMatrix 0 0 a 1
          (of fun (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}) =>
            pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i)))
              (modeVec Ωm (v j)))
          (of fun (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}) => starRingEnd ℂ
            (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
              (modeVec Ωl (v i)))) -
          fromBlocks (of fun (i i' : {k // Ω k = Ωl}) =>
              star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') / 2) 0 0
            (of fun (j j' : {k // Ω k = Ωm}) =>
              star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j') / 2))).det = 0 → μ.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (y : n ⊕ n → ℂ), y ≠ 0 →
      (Periodic.monodromy (fun t => stateMatrix L (ε • Dh) +
        ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t) (2 * Real.pi / (Ωl + Ωm + ε * a))
          0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ < 1 := by
  obtain ⟨P, Q, hPQ, hQP, hA, -, hPl, hPr, hQl, hQr⟩ := KreinGroups.network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hω0 : 0 < Ωl + Ωm := by rw [← hl0, ← hm0]; exact add_pos (hΩ l0) (hΩ m0)
  obtain ⟨N, hN⟩ : ∃ N, N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / (Ωl + Ωm),
      expS (stateMatrix L 0) (-s) * ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        (a / (Ωl + Ωm)) • stateMatrix L 0 + modReal (modMatrix Pm) (Ωl + Ωm) s) *
          expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P := ⟨_, rfl⟩
  set T := 2 * Real.pi / (Ωl + Ωm) with hT
  have hTpos : 0 < T := by positivity
  have hE1 : Complex.exp (((Ωl + Ωm) * T : ℝ) * I) = 1 := by
    rw [show (Ωl + Ωm) * T = 2 * Real.pi by rw [hT]; field_simp]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hre : ∀ (ν : ℂ) (φ : ℝ), (ν / (T : ℂ) - (φ : ℂ) * I).re = ν.re / T := by
    intro ν φ
    rw [Complex.sub_re, Complex.div_ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      sub_zero]
  have hneg : ∀ ν : ℂ, ν.re / T < 0 → ν.re < 0 := fun ν h => by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (not_lt.1 hc) hTpos.le))
  -- the class of `jΩ_l`: the cluster block
  have hcl : ∀ i₀ : n ⊕ n, Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I) =
      Complex.exp ((Ωl * T : ℝ) * I) → ∀ ν : ℂ,
        (ν • (1 : Matrix {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)}
        {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} ℂ) -
        N.submatrix Subtype.val Subtype.val).det = 0 → ν.re < 0 := by
    intro i₀ hi₀ ν hν
    obtain ⟨e, he⟩ := network_cluster_class hΩ hvv hPQ hQP hA hPl hPr hQl hQr Dh hω0 a hN hlm rfl
      hnr hl0 hm0 hi₀
    rw [damping_block_conj hvr] at he
    have h := hH _ ((class_det_reindex e hTpos.ne' he ν).1 hν)
    rw [hre] at h
    exact hneg ν h
  -- the class of `jΩ_m`: the conjugate cluster block
  have hcl' : ∀ i₀ : n ⊕ n, Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I) =
      Complex.exp ((Ωm * T : ℝ) * I) → ∀ ν : ℂ,
        (ν • (1 : Matrix {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)}
        {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} ℂ) -
        N.submatrix Subtype.val Subtype.val).det = 0 → ν.re < 0 := by
    intro i₀ hi₀ ν hν
    obtain ⟨e, he⟩ := network_cluster_class hΩ hvv hPQ hQP hA hPl hPr hQl hQr Dh hω0 a hN
      hlm.symm (add_comm _ _) (fun k k' h => (hnr k k' h).symm) hm0 hl0 hi₀
    have h := (class_det_reindex e hTpos.ne' he ν).1 hν
    have hG1 : (of fun (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}) => starRingEnd ℂ
        (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i)))
          (modeVec Ωm (v j)))).map (starRingEnd ℂ) = of fun (i : {k // Ω k = Ωl})
        (j : {k // Ω k = Ωm}) => pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ)
          (modeVec Ωl (v i))) (modeVec Ωm (v j)) := by
      ext i j
      simp
    have hG2 : (of fun (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}) =>
        pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
          (modeVec Ωl (v i))).map (starRingEnd ℂ) = of fun (j : {k // Ω k = Ωm})
        (i : {k // Ω k = Ωl}) => starRingEnd ℂ (pump (modMatrix Pm)
          (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j))) (modeVec Ωl (v i))) := by
      ext j i
      simp
    have hD1 : (of fun (i i' : {k // Ω k = Ωl}) => starRingEnd ℂ
        (star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i')) / 2).map (starRingEnd ℂ) =
        of fun (i i' : {k // Ω k = Ωl}) => star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') / 2 := by
      ext i i'
      simp [map_ofNat]
    have hD2 : (of fun (j j' : {k // Ω k = Ωm}) =>
        star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j') / 2).map (starRingEnd ℂ) =
        of fun (j j' : {k // Ω k = Ωm}) => star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j') / 2 := by
      ext j j'
      simp [map_ofNat]
      exact Complex.conj_eq_iff_im.2 (damping_im hvr Dh j j')
    rw [clusterMatrix_swap_det, map_eq_zero, hG1, hG2, hD1, hD2] at h
    have h2 := hH _ h
    rw [Complex.conj_re, hre] at h2
    exact hneg ν h2
  -- the other classes: diagonal blocks with damping `x_k/2`
  have hdf := damping_frame hΩ hvv hvr Dh hPl hPr hQl hQr
  have hoff : ∀ k k', Ω k ≠ Ωl → Ω k ≠ Ωm → Ω k = Ω k' → k ≠ k' →
      (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P)
        (Sum.inl k) (Sum.inl k') = 0 ∧
      (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P)
        (Sum.inr k) (Sum.inr k') = 0 := by
    intro k k' hkl hkm hkk hne
    have h0 := hDo k k' hkl hkm hkk hne
    constructor
    · rw [CombinationAveraging.mul_mul_apply_vec, hQl, hPl, ← hkk,
        damping_modeVec (hΩ k).ne' (hvv k) (v k') Dh, h0]
      simp
    · rw [CombinationAveraging.mul_mul_apply_vec, hQr, hPr, Modal.complexify_mulVec_star,
        star_dotProduct_star, dotProduct_comm, ← hkk,
        damping_modeVec (hΩ k).ne' (hvv k) (v k') Dh, h0]
      simp
  have hfirst : ∀ x y, (Q * ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
      (a / (Ωl + Ωm)) • stateMatrix L 0).map (algebraMap ℝ ℂ) * P) x y =
      (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P) x y -
        ((a / (Ωl + Ωm) : ℝ) : ℂ) * (if x = y then
          ((Sum.elim Ω (fun k => -Ω k) x : ℝ) : ℂ) * I else 0) := by
    intro x y
    have e : ((fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        (a / (Ωl + Ωm)) • stateMatrix L 0).map (algebraMap ℝ ℂ) =
        (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) -
          ((a / (Ωl + Ωm) : ℝ) : ℂ) • (stateMatrix L 0).map (algebraMap ℝ ℂ) := by
      ext; simp
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hA,
      Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  have hoth : ∀ (k : n) (i : n ⊕ n), (i = Sum.inl k ∨ i = Sum.inr k) → Ω k ≠ Ωl → Ω k ≠ Ωm →
      ∀ ν : ℂ, (ν • (1 : Matrix {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i * T : ℝ) * I)}
        {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i * T : ℝ) * I)} ℂ) -
          N.submatrix Subtype.val Subtype.val).det = 0 → ν.re < 0 := by
    intro k i hi hkl hkm ν hν
    have hα := network_other_class hnr hnd hkl hkm hi
    have hside : ∀ j, Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i * T : ℝ) * I) → ∃ k', Ω k' = Ω k ∧
          ((i = Sum.inl k ∧ j = Sum.inl k') ∨ (i = Sum.inr k ∧ j = Sum.inr k')) := by
      intro j hj
      have h := hα j hj
      rcases hi with rfl | rfl <;> rcases j with k' | k' <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact ⟨k', h, Or.inl ⟨rfl, rfl⟩⟩
      · linarith [hΩ k, hΩ k']
      · linarith [hΩ k, hΩ k']
      · exact ⟨k', neg_inj.1 h, Or.inr ⟨rfl, rfl⟩⟩
    have hent : ∀ w w' : {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i * T : ℝ) * I)},
        N.submatrix Subtype.val Subtype.val w w' = (T : ℂ) *
          ((Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map (algebraMap ℝ ℂ) * P)
            w.1 w'.1 - ((a / (Ωl + Ωm) : ℝ) : ℂ) * (if w.1 = w'.1 then
              ((Sum.elim Ω (fun k => -Ω k) w.1 : ℝ) : ℂ) * I else 0)) := by
      intro w w'
      rw [submatrix_apply, KreinGroups.detuned_avg_apply hPQ hQP hA hω0 _ (modMatrix Pm) a hN
        (n := 0) (by rw [hα _ w.2, hα _ w'.2]; simp), hfirst]
      simp only [↓reduceIte, zero_add, zero_sub, add_zero, one_ne_zero, neg_eq_zero]
      rfl
    obtain ⟨w, hw⟩ := det_diag_class (fun w w' hww' => by
      rw [hent, ite_eq_right (fun h => hww' (Subtype.ext h)), mul_zero, sub_zero]
      obtain ⟨k1, hk1, hw1⟩ := hside w.1 w.2
      obtain ⟨k2, hk2, hw2⟩ := hside w'.1 w'.2
      have hne : k1 ≠ k2 := by
        rintro rfl
        apply hww'
        apply Subtype.ext
        rcases hw1 with ⟨hi1, h1⟩ | ⟨hi1, h1⟩ <;> rcases hw2 with ⟨hi2, h2⟩ | ⟨hi2, h2⟩
        · exact h1.trans h2.symm
        · exact absurd (hi1.symm.trans hi2) Sum.inl_ne_inr
        · exact absurd (hi2.symm.trans hi1) Sum.inl_ne_inr
        · exact h1.trans h2.symm
      have hk1l : Ω k1 ≠ Ωl := hk1 ▸ hkl
      have hk1m : Ω k1 ≠ Ωm := hk1 ▸ hkm
      have h12 : Ω k1 = Ω k2 := hk1.trans hk2.symm
      rcases hw1 with ⟨hi1, h1⟩ | ⟨hi1, h1⟩ <;> rcases hw2 with ⟨hi2, h2⟩ | ⟨hi2, h2⟩
      · rw [h1, h2, (hoff k1 k2 hk1l hk1m h12 hne).1, mul_zero]
      · exact absurd (hi1.symm.trans hi2) Sum.inl_ne_inr
      · exact absurd (hi2.symm.trans hi1) Sum.inl_ne_inr
      · rw [h1, h2, (hoff k1 k2 hk1l hk1m h12 hne).2, mul_zero]) hν
    obtain ⟨k1, hk1, hw1⟩ := hside w.1 w.2
    have hd : (Q * (fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ).map
        (algebraMap ℝ ℂ) * P) w.1 w.1 =
          -(star (v k1) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k1)) / 2 := by
      rcases hw1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
      · exact (hdf k1).2.1
      · exact (hdf k1).2.2
    rw [hw, hent, ite_eq_left rfl, hd, Complex.re_ofReal_mul]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.div_ofNat_re]
    have := hσ k1 (hk1 ▸ hkl) (hk1 ▸ hkm)
    nlinarith
  refine (detuned_classes_hurwitz hPQ hQP hA hω0 _ (modMatrix Pm) (fun _ _ => 0) one_pos
    (fun _ _ _ => continuous_const) (CR := 0) (fun _ _ _ _ => by simp) a hN
    (fun i ν hν => ?cls)).mono fun ε hε => ?fin
  case fin =>
    rw [show (fun t => stateMatrix L (ε • Dh) + ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t)
      = physJ (stateMatrix L 0) (fromBlocks 0 0 0 (-Dh)) (modMatrix Pm) (fun _ _ => 0)
        (Ωl + Ωm + ε * a) ε from funext fun t => (physJ_damped L Dh _ _ ε t).symm]
    exact hε
  rcases i with k | k
  · by_cases hkl : Ω k = Ωl
    · exact hcl (Sum.inl k) (by rw [Sum.elim_inl, hkl]) ν hν
    · by_cases hkm : Ω k = Ωm
      · exact hcl' (Sum.inl k) (by rw [Sum.elim_inl, hkm]) ν hν
      · exact hoth k _ (Or.inl rfl) hkl hkm ν hν
  · by_cases hkm : Ω k = Ωm
    · exact hcl (Sum.inr k) (by
        rw [Sum.elim_inr, hkm, KreinGroups.exp_eq_iff, show -Ωm - Ωl = -(Ωl + Ωm) by ring,
          neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hE1, inv_one]) ν hν
    · by_cases hkl : Ω k = Ωl
      · exact hcl' (Sum.inr k) (by
          rw [Sum.elim_inr, hkl, KreinGroups.exp_eq_iff, show -Ωl - Ωm = -(Ωl + Ωm) by ring,
            neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hE1, inv_one]) ν hν
      · exact hoth k _ (Or.inr rfl) hkl hkm ν hν

/-- **Clusters at Floquet level, undamped, stable direction.** For the undamped network with
clusters (`D̂ = 0`, `Pᵀ = P`), sum non-resonance in frequency form, if the cluster slow flow
`M = ModeCluster.clusterMatrix 0 0 a 1 G_lm Ḡ_ml` has `k_l + k_m` distinct purely imaginary
eigenvalues, then for all small `ε > 0` every Floquet multiplier lies on the unit circle and the
powers of the monodromy are bounded (`KreinGroups.detuned_classes_stable`, third alternative, for
the two cluster classes; the other classes are Krein-definite, difference coincidences
allowed). -/
@[tmio T, powerlib_foundation]
theorem paper_cluster_elliptic {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k)
    {Ωl Ωm : ℝ} (hlm : Ωl ≠ Ωm) {l0 m0 : n} (hl0 : Ω l0 = Ωl) (hm0 : Ω m0 = Ωm)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) = 1 →
      (Ω k = Ωl ∧ Ω k' = Ωm) ∨ (Ω k = Ωm ∧ Ω k' = Ωl))
    (a : ℝ) {μc : {k // Ω k = Ωl} ⊕ {k // Ω k = Ωm} → ℂ} (hinj : Function.Injective μc)
    (him : ∀ x, (μc x).re = 0)
    (hμc : ∀ x, (μc x • (1 : Matrix ({k // Ω k = Ωl} ⊕ {k // Ω k = Ωm})
        ({k // Ω k = Ωl} ⊕ {k // Ω k = Ωm}) ℂ) - ModeCluster.clusterMatrix 0 0 a 1
          (of fun (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}) =>
            pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i)))
              (modeVec Ωm (v j)))
          (of fun (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}) => starRingEnd ℂ
            (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
              (modeVec Ωl (v i))))).det = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : n ⊕ n → ℂ), y ≠ 0 → (Periodic.monodromy (fun t => stateMatrix L 0 +
          ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t) (2 * Real.pi / (Ωl + Ωm + ε * a))
          0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : n ⊕ n → ℂ), ‖((Periodic.monodromy (fun t => stateMatrix L 0 +
          ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t) (2 * Real.pi / (Ωl + Ωm + ε * a))
          0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤ K * ‖y‖ := by
  obtain ⟨P, Q, hPQ, hQP, hA, hG, hPl, hPr, hQl, hQr⟩ := KreinGroups.network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hω0 : 0 < Ωl + Ωm := by rw [← hl0, ← hm0]; exact add_pos (hΩ l0) (hΩ m0)
  obtain ⟨N, hN⟩ : ∃ N, N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / (Ωl + Ωm),
      expS (stateMatrix L 0) (-s) * ((fromBlocks 0 0 0 (-(0 : Matrix n n ℝ)) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) - (a / (Ωl + Ωm)) • stateMatrix L 0 +
          modReal (modMatrix Pm) (Ωl + Ωm) s) *
          expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P := ⟨_, rfl⟩
  have hN0 : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / (Ωl + Ωm),
      expS (stateMatrix L 0) (-s) * ((0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        (a / (Ωl + Ωm)) • stateMatrix L 0 + modReal (modMatrix Pm) (Ωl + Ωm) s) *
          expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P := by
    rw [hN, neg_zero, fromBlocks_zero]
  set T := 2 * Real.pi / (Ωl + Ωm) with hT
  have hTpos : 0 < T := by positivity
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
  have hE1 : Complex.exp (((Ωl + Ωm) * T : ℝ) * I) = 1 := by
    rw [show (Ωl + Ωm) * T = 2 * Real.pi by rw [hT]; field_simp]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hsum : ∀ x y : ℝ, Complex.exp ((x * T : ℝ) * I) = Complex.exp ((-y * T : ℝ) * I) →
      Complex.exp (((x + y) * T : ℝ) * I) = 1 := by
    intro x y h
    have := (KreinGroups.exp_eq_iff T x (-y)).1 h
    rwa [sub_neg_eq_add] at this
  -- the class of `jΩ_l`: the roots `T(μ_c + jφ)`
  have hroots : ∀ i₀ : n ⊕ n, Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I) =
      Complex.exp ((Ωl * T : ℝ) * I) →
      ∃ ν : {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} → ℂ, Function.Injective ν ∧
        (∀ w, (ν w).re = 0) ∧ ∀ w,
        (ν w • (1 : Matrix {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)}
        {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} ℂ) -
          N.submatrix Subtype.val Subtype.val).det = 0 := by
    intro i₀ hi₀
    obtain ⟨e, he⟩ := network_cluster_class hΩ hvv hPQ hQP hA hPl hPr hQl hQr 0 hω0 a hN hlm rfl
      hnr hl0 hm0 hi₀
    refine ⟨fun w => (T : ℂ) * (μc (e.symm w) + ((a / (Ωl + Ωm) * (Ωm - Ωl) / 2 : ℝ) : ℂ) * I),
      fun w w' h => e.symm.injective (hinj (add_right_cancel (mul_left_cancel₀ hT0 h))),
      fun w => ?_, fun w => ?_⟩
    · rw [Complex.re_ofReal_mul, Complex.add_re, him, Complex.mul_I_re, Complex.ofReal_im]
      simp
    · rw [class_det_reindex e hTpos.ne' he, mul_div_cancel_left₀ _ hT0, add_sub_cancel_right]
      convert hμc (e.symm w) using 3
      ext (x | x) (y | y) <;> simp
  -- the class of `jΩ_m`: the conjugate roots
  have hroots' : ∀ i₀ : n ⊕ n, Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I) =
      Complex.exp ((Ωm * T : ℝ) * I) →
      ∃ ν : {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} → ℂ, Function.Injective ν ∧
        (∀ w, (ν w).re = 0) ∧ ∀ w,
        (ν w • (1 : Matrix {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)}
        {j // Complex.exp ((Sum.elim Ω (fun k => -Ω k) j * T : ℝ) * I) =
        Complex.exp ((Sum.elim Ω (fun k => -Ω k) i₀ * T : ℝ) * I)} ℂ) -
          N.submatrix Subtype.val Subtype.val).det = 0 := by
    intro i₀ hi₀
    obtain ⟨e, he⟩ := network_cluster_class hΩ hvv hPQ hQP hA hPl hPr hQl hQr 0 hω0 a hN
      hlm.symm (add_comm _ _) (fun k k' h => (hnr k k' h).symm) hm0 hl0 hi₀
    have hG1 : (of fun (i : {k // Ω k = Ωl}) (j : {k // Ω k = Ωm}) => starRingEnd ℂ
        (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωl (v i)))
          (modeVec Ωm (v j)))).map (starRingEnd ℂ) = of fun (i : {k // Ω k = Ωl})
        (j : {k // Ω k = Ωm}) => pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ)
          (modeVec Ωl (v i))) (modeVec Ωm (v j)) := by
      ext i j
      simp
    have hG2 : (of fun (j : {k // Ω k = Ωm}) (i : {k // Ω k = Ωl}) =>
        pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j)))
          (modeVec Ωl (v i))).map (starRingEnd ℂ) = of fun (j : {k // Ω k = Ωm})
        (i : {k // Ω k = Ωl}) => starRingEnd ℂ (pump (modMatrix Pm)
          (kreinLeft (-Matrix.J n ℂ) (modeVec Ωm (v j))) (modeVec Ωl (v i))) := by
      ext j i
      simp
    refine ⟨fun w => (T : ℂ) * (starRingEnd ℂ (μc (e.symm w).swap) +
      ((a / (Ωl + Ωm) * (Ωl - Ωm) / 2 : ℝ) : ℂ) * I),
      fun w w' h => e.symm.injective (Sum.swap_leftInverse.injective
        (hinj ((starRingEnd ℂ).injective
        (add_right_cancel (mul_left_cancel₀ hT0 h))))), fun w => ?_, fun w => ?_⟩
    · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re, him, Complex.mul_I_re,
        Complex.ofReal_im]
      simp
    · rw [class_det_reindex e hTpos.ne' he, mul_div_cancel_left₀ _ hT0, add_sub_cancel_right,
        clusterMatrix_swap_det, map_eq_zero, hG1, hG2, Complex.conj_conj]
      convert hμc ((e.symm w).swap) using 3
      ext (x | x) (y | y) <;> simp
  have hphys : ∀ ε : ℝ, (fun t => stateMatrix L 0 +
      ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t) = physJ (stateMatrix L 0) 0 (modMatrix Pm)
        (fun _ _ => 0) (Ωl + Ωm + ε * a) ε := fun ε => funext fun t => by
    have h := physJ_damped L 0 (modMatrix Pm) (Ωl + Ωm + ε * a) ε t
    rw [neg_zero, fromBlocks_zero, smul_zero] at h
    exact h.symm
  refine (KreinGroups.detuned_classes_stable hPQ hQP hA hω0 0 (modMatrix Pm) (fun _ _ => 0)
    one_pos (fun _ _ _ => continuous_const) (CR := 0) (fun _ _ _ _ => by simp) a
    (fun ε _ _ ω' t => KreinGroups.network_hamiltonian hL hP ω' ε t) (fun i => ?hs) hG hN0
    (fun i => ?hcls)).mono fun ε hε => ?fin
  case fin =>
    rw [hphys]
    exact hε
  case hs =>
    rcases i with k | k
    · exact mul_ne_zero two_ne_zero (hΩ k).ne'
    · exact neg_ne_zero.2 (mul_ne_zero two_ne_zero (hΩ k).ne')
  rcases i with k | k
  · by_cases hkl : Ω k = Ωl
    · exact Or.inr (Or.inr (hroots (Sum.inl k) (by rw [Sum.elim_inl, hkl])))
    · by_cases hkm : Ω k = Ωm
      · exact Or.inr (Or.inr (hroots' (Sum.inl k) (by rw [Sum.elim_inl, hkm])))
      · left
        intro j hj
        rcases j with k' | k'
        · exact mul_pos (mul_pos two_pos (hΩ k)) (mul_pos two_pos (hΩ k'))
        · rcases hnr k k' (hsum _ _ hj.symm) with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hkl
          · exact absurd h hkm
  · by_cases hkm : Ω k = Ωm
    · exact Or.inr (Or.inr (hroots (Sum.inr k) (by
        rw [Sum.elim_inr, hkm, KreinGroups.exp_eq_iff, show -Ωm - Ωl = -(Ωl + Ωm) by ring,
          neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hE1, inv_one])))
    · by_cases hkl : Ω k = Ωl
      · exact Or.inr (Or.inr (hroots' (Sum.inr k) (by
          rw [Sum.elim_inr, hkl, KreinGroups.exp_eq_iff, show -Ωl - Ωm = -(Ωl + Ωm) by ring,
            neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hE1, inv_one])))
      · left
        intro j hj
        rcases j with k' | k'
        · rcases hnr k' k (hsum _ _ hj) with ⟨-, h⟩ | ⟨-, h⟩
          · exact absurd h hkm
          · exact absurd h hkl
        · change 0 < -(2 * Ω k) * -(2 * Ω k')
          nlinarith [hΩ k, hΩ k']

/-- One mode per frequency: under the sum non-resonance of `KreinGroups.paper_thm1_stable`
(`e^{j(Ω_k + Ω_k')T} = 1` only for `{k, k'} = {l, m}`), `Ω_l ≠ Ω_m`, the clusters of `Ω_l`,
`Ω_m` are `{l}`, `{m}`, the cluster damping hypotheses hold with `σ_k = v_kᵀD̂v_k/2`, and
`det(μ − M) = Combination.charFun σ_l σ_m a (|v_lᵀP̄v_m|²/(16Ω_lΩ_m))`
(`det_clusterMatrix_single`, `NetworkOscillator.sumK_modeVec`). -/
@[tmio T, powerlib_foundation]
theorem paper_pair_cluster {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm) {Ω : n → ℝ}
    {v : n → n → ℂ} (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    (Dh : Matrix n n ℝ) {l m : n} (hlm : l ≠ m) {T : ℝ}
    (hE1 : Complex.exp (((Ω l + Ω m) * T : ℝ) * I) = 1)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * T : ℝ) * I) = 1 →
      (k = l ∧ k' = m) ∨ (k = m ∧ k' = l)) :
    Ω l ≠ Ω m ∧
    (∀ k k', Complex.exp (((Ω k + Ω k') * T : ℝ) * I) = 1 →
      (Ω k = Ω l ∧ Ω k' = Ω m) ∨ (Ω k = Ω m ∧ Ω k' = Ω l)) ∧
    (∀ i i' : {k // Ω k = Ω l}, star (v i) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v i') =
      if i = i' then ((2 * ((star (v l) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v l)).re / 2) : ℝ) : ℂ)
        else 0) ∧
    (∀ j j' : {k // Ω k = Ω m}, star (v j) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v j') =
      if j = j' then ((2 * ((star (v m) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v m)).re / 2) : ℝ) : ℂ)
        else 0) ∧
    ∀ (σl σm a : ℝ) (μ : ℂ), (μ • (1 : Matrix ({k // Ω k = Ω l} ⊕ {k // Ω k = Ω m})
        ({k // Ω k = Ω l} ⊕ {k // Ω k = Ω m}) ℂ) - ModeCluster.clusterMatrix σl σm a 1
          (of fun (i : {k // Ω k = Ω l}) (j : {k // Ω k = Ω m}) =>
            pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec (Ω l) (v i)))
              (modeVec (Ω m) (v j)))
          (of fun (j : {k // Ω k = Ω m}) (i : {k // Ω k = Ω l}) => starRingEnd ℂ
            (pump (modMatrix Pm) (kreinLeft (-Matrix.J n ℂ) (modeVec (Ω m) (v j)))
              (modeVec (Ω l) (v i))))).det =
      charFun σl σm a ((‖v l ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v m)‖ ^ 2 /
        (16 * Ω l * Ω m) : ℝ) : ℂ) μ := by
  have hsl : ∀ i : {k // Ω k = Ω l}, i = ⟨l, rfl⟩ := fun i => by
    rcases hnr i.1 m (by rw [i.2]; exact hE1) with ⟨h, -⟩ | ⟨-, h⟩
    · exact Subtype.ext h
    · exact absurd h.symm hlm
  have hsm : ∀ j : {k // Ω k = Ω m}, j = ⟨m, rfl⟩ := fun j => by
    rcases hnr l j.1 (by rw [j.2]; exact hE1) with ⟨-, h⟩ | ⟨h, -⟩
    · exact Subtype.ext h
    · exact absurd h hlm
  have hreal : ∀ k, star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k) =
      ((2 * ((star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k)).re / 2) : ℝ) : ℂ) := fun k =>
    Complex.ext (by rw [Complex.ofReal_re]; ring)
      (by rw [Complex.ofReal_im]; exact damping_im hvr Dh k k)
  refine ⟨fun h => ?_, fun k k' h => ?_, fun i i' => ?_, fun j j' => ?_, fun σl σm a μ => ?_⟩
  · rcases hnr l l (by rw [show Ω l + Ω l = Ω l + Ω m by rw [h]]; exact hE1) with ⟨-, h'⟩ | ⟨h', -⟩
    · exact hlm h'
    · exact hlm h'
  · rcases hnr k k' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [hsl i, hsl i', ite_eq_left rfl]
    exact hreal l
  · rw [hsm j, hsm j', ite_eq_left rfl]
    exact hreal m
  · rw [det_clusterMatrix_single hsl hsm]
    congr 1
    have h := (NetworkOscillator.sumK_modeVec hP (Ωl := Ω l) (Ωm := Ω m) (hvv l) (hvv m)).1
    rw [Combination.sumK] at h
    simp only [of_apply]
    rw [h]
    push_cast
    ring

/-- **The damped paper network at the sum resonance, stable direction (Floquet level).** The network
`φ̈ + εD̂φ̇ + (L + ε Re{P̂e^{jω_pt}})φ = 0` (`Lᵀ = L` with a real orthonormal eigenbasis `v_k`,
`L v_k = Ω_k² v_k`, `Ω_k > 0`; `Pᵀ = P`; any real `D̂`, not necessarily commuting with `L`) pumped
at `ω_p = Ω_l + Ω_m + εa`, with the sum non-resonance of `KreinGroups.paper_thm1_stable` and no
difference coincidences: if the damped `2 × 2` slow flow
`charFun σ_l σ_m a (|v_lᵀP̄v_m|²/(16Ω_lΩ_m))` (`σ_k = v_kᵀD̂v_k/2`, `Combination.charFun`) is
Hurwitz and `σ_k > 0` for every other mode, then for all small `ε > 0` every Floquet multiplier
has `|μ| < 1`. The Hurwitz condition is explicit in `Combination.charFun_hurwitz_iff_disc`. The
case of single-mode clusters of `paper_cluster_stable` (`paper_pair_cluster`). -/
@[tmio T, powerlib_foundation]
theorem paper_damped_stable {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) (Dh : Matrix n n ℝ)
    {l m : n} (hlm : l ≠ m)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ω l + Ω m)) : ℝ) * I) = 1 →
      (k = l ∧ k' = m) ∨ (k = m ∧ k' = l))
    (hnd : ∀ k k', Complex.exp (((Ω k - Ω k') * (2 * Real.pi / (Ω l + Ω m)) : ℝ) * I) = 1 →
      k = k')
    (hσ : ∀ k, k ≠ l → k ≠ m → 0 < (star (v k) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v k)).re)
    (a : ℝ)
    (hH : ∀ μ, charFun ((star (v l) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v l)).re / 2)
      ((star (v m) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v m)).re / 2) a
      ((‖v l ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v m)‖ ^ 2 / (16 * Ω l * Ω m) : ℝ) : ℂ) μ = 0 →
      μ.re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (y : n ⊕ n → ℂ), y ≠ 0 →
      (Periodic.monodromy (fun t => stateMatrix L (ε • Dh) +
        ε • modReal (modMatrix Pm) (Ω l + Ω m + ε * a) t) (2 * Real.pi / (Ω l + Ω m + ε * a))
          0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ < 1 := by
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hE1 : Complex.exp (((Ω l + Ω m) * (2 * Real.pi / (Ω l + Ω m)) : ℝ) * I) = 1 := by
    rw [show (Ω l + Ω m) * (2 * Real.pi / (Ω l + Ω m)) = 2 * Real.pi by
      field_simp [(add_pos (hΩ l) (hΩ m)).ne']]
    push_cast
    exact Complex.exp_two_pi_mul_I
  obtain ⟨hlm', hnr', hDl, hDm, hdet⟩ := paper_pair_cluster hP hvv hvr Dh hlm hE1 hnr
  refine paper_cluster_stable hL hΩ hv hvr hLv Dh hlm' rfl rfl hnr'
    (fun k k' _ _ h => by rw [hnd k k' h])
    (fun k k' _ _ hkk hne => absurd (hnd k k' (by simp [hkk])) hne)
    (fun k hkl hkm => hσ k (fun h => hkl (by rw [h])) (fun h => hkm (by rw [h]))) a
    (fun μ hμ => hH μ ?_)
  rw [damping_block_scalar Dh hDl, damping_block_scalar Dh hDm, clusterMatrix_sub_damping,
    hdet] at hμ
  exact hμ

/-- **The damped paper network at the sum resonance, unstable direction (Floquet level).** In the
setting of `paper_damped_stable` (only the sum non-resonance is needed), if the damped slow flow
`charFun σ_l σ_m a (|v_lᵀP̄v_m|²/(16Ω_lΩ_m))` has a root with positive real part, the network is
Floquet unstable for all small `ε > 0`: `paper_cluster_unstable` with single-mode clusters
(`paper_pair_cluster`). -/
@[tmio T, powerlib_foundation]
theorem paper_damped_unstable {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) (Dh : Matrix n n ℝ)
    {l m : n} (hlm : l ≠ m)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ω l + Ω m)) : ℝ) * I) = 1 →
      (k = l ∧ k' = m) ∨ (k = m ∧ k' = l))
    (a : ℝ) {μs : ℂ}
    (hμ : charFun ((star (v l) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v l)).re / 2)
      ((star (v m) ⬝ᵥ (Dh.map (algebraMap ℝ ℂ) *ᵥ v m)).re / 2) a
      ((‖v l ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v m)‖ ^ 2 / (16 * Ω l * Ω m) : ℝ) : ℂ) μs = 0)
    (hre : 0 < μs.re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => stateMatrix L (ε • Dh) +
        ε • modReal (modMatrix Pm) (Ω l + Ω m + ε * a) t) (2 * Real.pi / (Ω l + Ω m + ε * a)) := by
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hE1 : Complex.exp (((Ω l + Ω m) * (2 * Real.pi / (Ω l + Ω m)) : ℝ) * I) = 1 := by
    rw [show (Ω l + Ω m) * (2 * Real.pi / (Ω l + Ω m)) = 2 * Real.pi by
      field_simp [(add_pos (hΩ l) (hΩ m)).ne']]
    push_cast
    exact Complex.exp_two_pi_mul_I
  obtain ⟨hlm', hnr', hDl, hDm, hdet⟩ := paper_pair_cluster hP hvv hvr Dh hlm hE1 hnr
  exact paper_cluster_unstable hL hΩ hv hvr hLv Dh hlm' rfl rfl hnr' a
    (by rw [damping_block_scalar Dh hDl, damping_block_scalar Dh hDm, clusterMatrix_sub_damping,
      hdet]; exact hμ) hre

end Paper

section PaperTongue

open scoped Matrix.Norms.L2Operator
open NetworkOscillator (stateMatrix modMatrix modeVec)
open Element (pump)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The cluster tongue at Floquet level.** For the undamped network with clusters and the sum
non-resonance, `|a| < a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))`, `Q = V_lᴴ P V̄_m` (rows `v_i`, `v_j` of the two
clusters; `ModeCluster.cluster_tongue_paper`), gives Floquet instability for all small
`ε > 0`. -/
@[tmio T, powerlib_foundation]
theorem paper_cluster_tongue {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k)
    {Ωl Ωm : ℝ} (hlm : Ωl ≠ Ωm) {l0 m0 : n} (hl0 : Ω l0 = Ωl) (hm0 : Ω m0 = Ωm)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ωl + Ωm)) : ℝ) * I) = 1 →
      (Ω k = Ωl ∧ Ω k' = Ωm) ∨ (Ω k = Ωm ∧ Ω k' = Ωl))
    {a : ℝ} (ha : |a| < ‖(of fun (i : {k // Ω k = Ωl}) => v i).map (starRingEnd ℂ) * Pm *
      (of fun (j : {k // Ω k = Ωm}) => v j)ᴴ‖ / (2 * √(Ωl * Ωm))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => stateMatrix L 0 +
        ε • modReal (modMatrix Pm) (Ωl + Ωm + ε * a) t) (2 * Real.pi / (Ωl + Ωm + ε * a)) := by
  have hne : Nonempty {k // Ω k = Ωl} := ⟨⟨l0, hl0⟩⟩
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hΩl : 0 < Ωl := hl0 ▸ hΩ l0
  have hΩm : 0 < Ωm := hm0 ▸ hΩ m0
  obtain ⟨μs, ⟨w, hw, hMw⟩, hre⟩ := (ModeCluster.cluster_tongue_paper hP hΩl hΩm
    (Vl := of fun (i : {k // Ω k = Ωl}) => v i) (Vm := of fun (j : {k // Ω k = Ωm}) => v j)
    (fun i => hvv i) (fun j => hvv j) one_ne_zero a).2 ha
  rw [mul_one] at hMw
  have h := paper_cluster_unstable hL hΩ hv hvr hLv 0 hlm hl0 hm0 hnr a (Pm := Pm) (μs := μs)
    (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, by
      have hZ : fromBlocks (of fun (i i' : {k // Ω k = Ωl}) =>
          star (v i) ⬝ᵥ ((0 : Matrix n n ℝ).map (algebraMap ℝ ℂ) *ᵥ v i') / 2) 0 0
          (of fun (j j' : {k // Ω k = Ωm}) =>
            star (v j) ⬝ᵥ ((0 : Matrix n n ℝ).map (algebraMap ℝ ℂ) *ᵥ v j') / 2) = 0 := by
        ext (x | x) (y | y) <;> simp
      rw [hZ, sub_zero, sub_mulVec, smul_mulVec, one_mulVec]
      exact sub_eq_zero.2 hMw.symm⟩) hre
  simpa using h

end PaperTongue

end powerlib.ParametricResonance.KreinGroupsDamped
