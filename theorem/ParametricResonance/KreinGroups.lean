import theorem.ParametricResonance.KreinStrongStability
import theorem.ParametricResonance.CombinationDetuned
import theorem.ParametricResonance.EigenPerturbation

/-! # Strong stability with several multiplier groups; the paper's Theorem 1 outside the tongue

`KreinStrongStability` proves the Krein–Gel'fand–Lidskii statement for two colliding modes and
no further modes. This file treats any number of modes. In diagonal modal coordinates of a
Hamiltonian periodic system, with the Krein form `diag(s)`, the unperturbed multipliers
`λ_i = e^{jα_iT}` fall into groups of equal value. Each group gets its own invariant Riccati graph
(the two-block split of `CombinationAveraging.exists_riccati`, applied after reindexing the group
and its complement). The monodromy restricted to a graph preserves the pulled-back form.
* On a Krein-definite group the form bounds the powers (`KreinStrongStability.pow_bounded_of_form`).
* On an indefinite pair whose slow-flow block has two distinct imaginary roots (the sum resonance
  outside its tongue), the `2 × 2` restriction preserves a nondegenerate form and has
  `|tr| < 2`. Its eigenvalues are therefore distinct and unimodular, and its powers are bounded
  (Lagrange interpolation).
Every basis vector is within `η` of a vector with a bounded orbit, so all powers are bounded. A
nondegenerate preserved form together with bounded powers puts every multiplier on the unit circle
(the reflection `μ ↦ 1/μ̄`). For the paper's network this gives the converse direction of
Theorem 1 at Floquet level and strong stability of the `n`-node network away from sum resonances.

Model boundary.
* **System.** `ẋ = A_ε(t)x`, `A_ε(t) = A₀ + εF(t) + ε²R_ε(t)` real, `F` continuous, `R_ε`
  continuous and bounded for `ε ∈ (0, ε₁]`, Hamiltonian for a real form `J` at every small `ε` and
  every `t` (`A_εᵀ J + J A_ε = 0`), as in `KreinStrongStability`. Diagonal modal coordinates
  `P`, `Q` (`P Q = Q P = I`, `Q A₀ P = diag(jα)`, `α` real): `A₀` diagonalizable with purely
  imaginary spectrum (undamped, no stable block). Krein form `Pᴴ (−jJ) P = diag(s)`, `s_i ≠ 0`
  (`form_diagonal_of_rows` gives it for Krein-normalized rows).
* **Groups.** For each index, its group `W = {j : λ_j = λ_i}` is Krein-definite
  (`s_i s_j > 0`), or a pair `{i, i'}` with `Re((N_ii − N_i'i')² + 4N_ii'N_i'i) < 0`, or an
  indefinite group of any size whose block `N_WW` has `|W|` distinct purely imaginary eigenvalues.
  Here `N = Q (∫₀ᵀ e^{−sA₀} F e^{sA₀}) P` is `T` times the first-order slow-flow matrix
  (`diag_modal_average_apply`). Not covered:
  * a block with an eigenvalue of positive real part: unstable, without the Hamiltonian
    hypothesis (`KreinGroupsDamped.floquet_class_unstable`; for a pair
    `CombinationAveraging.krein_sum_unstable`);
  * an indefinite block whose imaginary eigenvalues are not simple, including the boundary
    `Re disc = 0` of a pair: a repeated root that first-order averaging does not decide
    (`AveragingUndecided.undecided`: two Hamiltonian systems with the same `A₀` and the same
    first-order average, one stable and one unstable for every `ε > 0`).
  The conclusion holds for `ε ∈ (0, ε₀)` with `ε₀` depending on all data. Norms are the sup norm
  and the induced operator norm.
* **Pump offset** (`detuned_classes_stable`). The system `BlockAveraging.physJ` pumped at
  `ω + εa`, reduced by `CombinationDetuned.monodromy_detuned`. It must be Hamiltonian at every
  pump frequency.
* **The paper's network** (`paper_thm1_stable`, `paper_strong_stable`).
  `φ̈ + (L + εP cos ω_p t)φ = 0` with `Lᵀ = L` and a real orthonormal eigenbasis `v_k`,
  `L v_k = Ω_k² v_k`, every `Ω_k > 0` (`L ≻ 0`; a Laplacian's drift mode `Ω = 0` is excluded,
  since the frame needs `s_k = 2Ω_k ≠ 0`).
  `Pᵀ = P` complex, no damping, `R = 0`, and the pump `ω_p = ω + εa` with fixed `a`.
  * Outside the tongue (`paper_thm1_stable`, `ω = Ω_l + Ω_m`, `l ≠ m`) the non-resonance
    hypothesis is `e^{j(Ω_k + Ω_k')T} ≠ 1`, `T = 2π/ω`, for every ordered pair `(k, k')` other than
    `(l, m)`, `(m, l)`, `k = k'` included. Difference-type coincidences `Ω_k − Ω_k' ∈ ωℤ` away from
    `l`, `m` are allowed.
  * At `|a| = a_lm` nothing is claimed: the slow-flow matrix is nilpotent and nonzero there
    (`AveragingUndecided.paper_boundary_nilpotent`), so first-order data does not decide.
* **Elsewhere.** Damped networks, whose monodromy no longer preserves `J`, and degenerate
  clusters (`ModeCluster`, several modes per frequency) at the sum resonance, damped or
  undamped, are in `KreinGroupsDamped` (`paper_damped_stable`, `paper_cluster_stable`,
  `paper_cluster_elliptic`, `paper_cluster_unstable`, `paper_cluster_tongue`).
* **Converse of Krein–Gel'fand–Lidskii.** "An indefinite collision can be destabilized by a
  Hamiltonian modulation" is `CombinationAveraging.krein_sum_unstable`. For the sum pair `r_l`,
  `r̄_m` (`s_l s_m > 0`, so `r_l` and `r̄_m` have opposite Krein signs,
  `KreinStrongStability.kreinQ_neutral`), `A₁ = J P̂` destabilizes inside `|Δ| < √K⁺`,
  `K⁺ = |r_lᵀ P̄̂ r_m|²/(s_l s_m)`. For any nonzero `r_l`, `r_m` the symmetric
  `P̂ = r_l r_mᵀ + r_m r_lᵀ` has `r_lᵀ P̄̂ r_m = ‖r_l‖²‖r_m‖² + |r_lᵀ r̄_m|² > 0`
  (`CombinationAveraging.explicit_pump`), so every indefinite sum collision is destabilized
  inside a nonempty tongue (`CombinationAveraging.krein_sum_unstable_explicit`).

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05):
* §4 Corollary `cor:thm1` (along `ω_p = Ω_l + Ω_m + aε`, unstable iff `|a| < a_lm`) and
  Proposition `prop:tongue` (b) (undamped roots `±(j/2)√(a² − a_lm²)`);
* §5 (`sec:krein`): the remark that the difference resonance is stable also by
  Krein–Gel'fand–Lidskii theory, Lemma `lem:krein`, Proposition `prop:krein`;
* §10 table `tab:concl`, rows "临界频率是两个自然频率之和" and "差频不会共振";
* reference: Yakubovich & Starzhinskii, *Linear Differential Equations with Periodic
  Coefficients* (Krein–Gel'fand–Lidskii theory).
It restates at Floquet level Chikmagalur & Bamieh, arXiv:2406.11117v1: Theorem 1 (eqs. (14),
(30)), §I-A (the generator is Hamiltonian), Appendix A (eqs. (73)–(75) and (79)–(82)).

Results.
* **Elliptic `2 × 2` blocks.** `mul_trace_sub`, `trace_det_of_form` (`bᴴ g b = g` ⇒ `|det b| = 1`,
  `tr b = conj(tr b) det b`), `exists_roots_of_elliptic`, `pow_eq_interp`,
  `pow_bounded_elliptic` (`|tr b| < 2` ⇒ bounded powers), `disc_mul_conj`, `norm_trace_lt_two`
  (`b = c(I + εS) + O(ε²)` with `Re disc S < 0` ⇒ `|tr b| < 2` for small `ε`),
  `trace_det_of_eig_two` (two distinct eigenvalues are the roots of the characteristic
  polynomial), `pow_bounded_of_roots` (two distinct unimodular roots ⇒ bounded powers; it gives
  `pow_bounded_elliptic`).
* **One graph per group.** `submatrix_pow_equiv`, `riccati_form`, `exists_class_riccati`,
  `re_star_diagonal`, `graph_form_bound`, `submatrix_diagonal_sum`, `form_submatrix`,
  `pow_mulVec_graph`, `pow_bounded_near_class` (each basis vector is near a vector of bounded
  orbit; the third alternative, simple imaginary roots of an indefinite group of any size, uses
  `EigenPerturbation.pow_bounded_of_simple`), `classes_pow_bounded` (bounded powers),
  `norm_eq_one_of_pow_bounded` (the reflection argument); `graph_near_single` (a basis vector of
  a block with bounded powers on an invariant graph is near a vector of bounded orbit),
  `pow_bounded_of_near_basis` (bounded orbits near every basis vector ⇒ bounded powers; both
  factored out of `pow_bounded_near_class` and `classes_pow_bounded`).
* **An indefinite `2 × 2` group with separated multipliers.** `eig_reflect` (`MᴴGM = G`: the
  reflection `(μ̄)⁻¹` of an eigenvalue is an eigenvalue), `pair_block_bounded` (a pair block on an
  invariant graph whose two eigenvalues have imaginary parts of opposite sign, are not
  eigenvalues of the remaining block, and are closed under reflection has bounded powers; used for
  the second tongue in a network, `NetworkSecondTongue.network_tongue_stable`).
* **Floquet level.** `diag_modal_expS`, `diag_modal_average_apply`, `modal_monodromy_near` (the
  monodromy in modal coordinates is `diag(λ)(I + εN) + O(ε²)`), `floquet_classes_stable` (three
  alternatives per group), `krein_strong_stable_modes` (all groups definite:
  Krein–Gel'fand–Lidskii with further modes).
* **Krein-normalized frames.** `star_kreinLeft`, `form_diagonal_of_rows`.
* **Pump offset.** `detuned_classes_stable`, `detuned_avg_apply` (entries of the detuned modal
  average), `detuned_diag_apply`, `detuned_pair_disc` (the sum pair's discriminant is
  `T²(c₁c₂ − a²)`).
* **The paper's network.** `negJ_map`, `network_frame` (full modal frame from a real orthonormal
  eigenbasis), `network_hamiltonian`, `exp_eq_iff`, `exp_add_mul`, `paper_thm1_stable` (paper
  Theorem 1, `|a| > a_lm` ⇒ multipliers on the unit circle and bounded powers),
  `paper_strong_stable` (no sum resonance ⇒ strongly stable, every `P`, every offset).
* **Generalized for this file.** In `CombinationAveraging`:
  * `exp_diagonal_apply` (now public, any index type), `map_expS_conj`, `modal_integral_apply`
    and `avg_entry_single`, from which `modal_expS`, `modal_average` and `slowAvg_single_apply`
    are now derived;
  * `sum_coeff_eq`, `diff_coeff_eq` at any pair of indices.
  In `KreinStrongStability`, `norm_star_dotProduct_le`, `sq_norm_le_sum`, `re_star_mul` and
  `weighted_sq_bounds` are public. In `NetworkOscillator`, `negJ_map_conj` is public.
  In this file, for the third alternative and for `KreinGroupsDamped`: the group hypotheses of
  `pow_bounded_near_class`, `classes_pow_bounded`, `floquet_classes_stable` and
  `detuned_classes_stable` gained the simple-imaginary alternative; `modal_monodromy_near`,
  `detuned_avg_apply` and `detuned_diag_apply` are factored out of the proofs; `exp_eq_iff` and
  `exp_add_mul` are public.

Corrections.
* (i) `cor:thm1`, "不稳定当且仅当 `|a| < a_lm`": at Floquet level the converse holds in the form
  `|a| > a_lm` ⇒ strongly stable (`paper_thm1_stable`), under the non-resonance on the sums
  `Ω_k + Ω_k'` stated in `Model boundary.`. This hypothesis is not only technical. A second pair
  with `Ω_k + Ω_k' = Ω_l + Ω_m` has its own tongue `|a| < a_kk'`: there the network is unstable
  by `CombinationDetuned.paper_thm1_unstable` for `(k, k')`, under that theorem's
  non-resonance. So for such networks the "only if" fails when `a_lm < |a| < a_kk'`. At
  `|a| = a_lm` the slow flow has a double root `0` with a Jordan block
  (`AveragingUndecided.paper_boundary_nilpotent`), and first-order data does not decide it
  (`AveragingUndecided.undecided`); the source claims nothing there.
* (ii) "差频不会共振" holds at Floquet level for the undamped `n`-node network, not only for two
  modes: away from sum resonances every group is Krein-definite (`s_k = 2Ω_k > 0`;
  `paper_strong_stable`, `krein_strong_stable_modes`).

Family and connection conclusions.
* None: real Hamiltonian linear periodic systems (foundation). The paper's network enters through
  `NetworkOscillator.stateMatrix`, `modMatrix`, `modeVec` and the Krein signs `s_k = ±2Ω_k`.
-/

noncomputable section
namespace powerlib.ParametricResonance.KreinGroups
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (expS physJ)
open TwoToOne (modReal)
open Krein (kreinQ kreinLeft)

/-! ### Elliptic `2 × 2` blocks -/

/-- Cayley–Hamilton for `2 × 2`: `b (tr b − b) = det b` (`tr b − b = adj b`,
`Matrix.adjugate_fin_two`, `Matrix.mul_adjugate`). -/
@[tmio T, powerlib_foundation] theorem mul_trace_sub (b : Matrix (Fin 2) (Fin 2) ℂ) :
    b * (b.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - b) =
      b.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : b.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - b = adjugate b := by
    rw [adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace_fin_two]
  rw [h, mul_adjugate]

/-- **A `2 × 2` matrix preserving a nondegenerate form.** If `bᴴ g b = g` with `det g ≠ 0`, then
`|det b| = 1` and `conj(tr b) det b = tr b` (`tr bᴴ = tr b⁻¹ = tr b/det b`). -/
@[tmio T, powerlib_foundation] theorem trace_det_of_form {b g : Matrix (Fin 2) (Fin 2) ℂ}
    (hb : bᴴ * g * b = g)
    (hg : g.det ≠ 0) : ‖b.det‖ = 1 ∧ starRingEnd ℂ b.trace * b.det = b.trace := by
  have hd : starRingEnd ℂ b.det * b.det = 1 := by
    have h := congrArg Matrix.det hb
    rw [det_mul, det_mul, det_conjTranspose] at h
    have h2 : (star b.det * b.det - 1) * g.det = 0 := by linear_combination h
    have := (mul_eq_zero.1 h2).resolve_right hg
    rw [← Complex.star_def]
    linear_combination this
  have hn : ‖b.det‖ = 1 := by
    have h1 : ‖b.det‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, mul_comm, hd,
        Complex.ofReal_one]
    nlinarith [norm_nonneg b.det]
  refine ⟨hn, ?_⟩
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.2 hg
  -- `δ bᴴ g = t g − g b`
  have h2 : b.det • (bᴴ * g) = b.trace • g - g * b := by
    have h : bᴴ * g * b * (b.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - b) =
        g * (b.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - b) := by rw [hb]
    rw [Matrix.mul_assoc, mul_trace_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one] at h
    exact h
  have hA : (g⁻¹ * (bᴴ * g)).trace = star b.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hgu, Matrix.mul_one,
      trace_conjTranspose]
  have hB : (g⁻¹ * (g * b)).trace = b.trace := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hgu, Matrix.one_mul]
  have h3 : (g⁻¹ * (b.det • (bᴴ * g))).trace = (g⁻¹ * (b.trace • g - g * b)).trace := by
    rw [h2]
  rw [Matrix.mul_smul, trace_smul, hA, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    Matrix.nonsing_inv_mul _ hgu, trace_one, hB] at h3
  simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at h3
  rw [Complex.star_def] at h3
  linear_combination h3

/-- **Elliptic roots.** If `|δ| = 1`, `t̄ δ = t` and `|t| < 2`, the roots of `z² − t z + δ` are
distinct and of modulus one: with `w² = δ`, `t/w` is real in `(−2, 2)`. -/
@[tmio T, powerlib_foundation] theorem exists_roots_of_elliptic {t δ : ℂ} (hδ : ‖δ‖ = 1)
    (htδ : starRingEnd ℂ t * δ = t) (ht : ‖t‖ < 2) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ z₁ + z₂ = t ∧ z₁ * z₂ = δ := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self δ
  have hwn : ‖w‖ = 1 := by
    have h : ‖w‖ * ‖w‖ = 1 := by rw [← norm_mul, ← hw, hδ]
    nlinarith [norm_nonneg w]
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwc : starRingEnd ℂ w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn]; norm_num
  set σ := t / w with hσ
  have hσr : starRingEnd ℂ σ = σ := by
    rw [hσ, map_div₀, div_eq_div_iff (by simpa using hw0) hw0]
    linear_combination (starRingEnd ℂ w) * htδ - (starRingEnd ℂ t * starRingEnd ℂ w) * hw -
      (starRingEnd ℂ t * w) * hwc
  have hσre : σ = (σ.re : ℂ) := (Complex.conj_eq_iff_re.1 hσr).symm
  have hσn : |σ.re| < 2 := by
    have : ‖σ‖ = ‖t‖ := by rw [hσ, norm_div, hwn, div_one]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hσre, this]
    exact ht
  set r := √(4 - σ.re ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hσn])
  have hr2 : r ^ 2 = 4 - σ.re ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.1 hσn])
  have hζ : ∀ e : ℝ, e ^ 2 = 1 → ‖((σ.re : ℂ) + (e * r : ℝ) * I) / 2‖ = 1 := by
    intro e he
    rw [norm_div, Complex.norm_two, div_eq_one_iff_eq two_ne_zero, Complex.norm_add_mul_I]
    rw [show σ.re ^ 2 + (e * r) ^ 2 = 2 ^ 2 by rw [mul_pow, he, one_mul, hr2]; ring]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨w * (((σ.re : ℂ) + ((1 : ℝ) * r : ℝ) * I) / 2),
    w * (((σ.re : ℂ) + ((-1 : ℝ) * r : ℝ) * I) / 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := mul_left_cancel₀ hw0 h
    have h2 := congrArg Complex.im h1
    simp at h2
    linarith
  · rw [norm_mul, hwn, one_mul, hζ 1 (by norm_num)]
  · rw [norm_mul, hwn, one_mul, hζ (-1) (by norm_num)]
  · calc _ = w * (σ.re : ℂ) := by push_cast; ring
      _ = t := by rw [← hσre, hσ]; field_simp
  · rw [hw]
    have h4 : ((r : ℂ)) ^ 2 = 4 - (σ.re : ℂ) ^ 2 := by exact_mod_cast hr2
    push_cast
    linear_combination (w * w / 4) * h4 - (w * w * ((r : ℂ) ^ 2) / 4) * I_sq

/-- **Powers of a `2 × 2` matrix with distinct eigenvalues** `z₁ ≠ z₂` (`z₁ + z₂ = tr b`,
`z₁z₂ = det b`): `b^n = (z₁^n (b − z₂) − z₂^n (b − z₁))/(z₁ − z₂)` (Lagrange interpolation with
`(b − z₁)(b − z₂) = 0`). -/
@[tmio T, powerlib_foundation] theorem pow_eq_interp {b : Matrix (Fin 2) (Fin 2) ℂ} {z₁ z₂ : ℂ}
    (hne : z₁ ≠ z₂) (hs : z₁ + z₂ = b.trace) (hp : z₁ * z₂ = b.det) (n : ℕ) :
    b ^ n = (z₁ - z₂)⁻¹ • (z₁ ^ n • (b - z₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      z₂ ^ n • (b - z₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hz : z₁ - z₂ ≠ 0 := sub_ne_zero.2 hne
  have hch : b * b = (z₁ + z₂) • b - (z₁ * z₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := mul_trace_sub b
    rw [hs, hp]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
    rw [← h]
    abel
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul, sub_sub_sub_cancel_left, ← sub_smul,
      smul_smul, inv_mul_cancel₀ hz, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.sub_mul, hch, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [pow_succ, pow_succ]
    module

/-- Two distinct eigenvalues `μ₁ ≠ μ₂` of a `2 × 2` matrix are both roots of its characteristic
polynomial: `μ₁ + μ₂ = tr b`, `μ₁ μ₂ = det b`. -/
@[tmio T, powerlib_foundation]
theorem trace_det_of_eig_two {b : Matrix (Fin 2) (Fin 2) ℂ} {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂)
    (h₁ : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ b *ᵥ u = μ₁ • u)
    (h₂ : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ b *ᵥ u = μ₂ • u) :
    μ₁ + μ₂ = b.trace ∧ μ₁ * μ₂ = b.det := by
  have hd : ∀ μ, (∃ u : Fin 2 → ℂ, u ≠ 0 ∧ b *ᵥ u = μ • u) → μ ^ 2 - b.trace * μ + b.det = 0 := by
    rintro μ ⟨u, hu, hbu⟩
    have e : μ ^ 2 - b.trace * μ + b.det = (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - b).det := by
      simp [det_fin_two, trace_fin_two]
      ring
    rw [e]
    exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hbu, sub_self]⟩
  have d1 := hd μ₁ h₁
  have d2 := hd μ₂ h₂
  have hs : μ₁ + μ₂ = b.trace := by
    have h : (μ₁ - μ₂) * (μ₁ + μ₂ - b.trace) = 0 := by linear_combination d1 - d2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact sub_eq_zero.1 h
  exact ⟨hs, by linear_combination -d1 + μ₁ * hs⟩

/-- **Bounded powers from two distinct unimodular eigenvalues.** If `z₁ ≠ z₂`, `|z₁| = |z₂| = 1`,
`z₁ + z₂ = tr b` and `z₁z₂ = det b`, the powers of `b` are bounded (`pow_eq_interp`). -/
@[tmio T, powerlib_foundation] theorem pow_bounded_of_roots {b : Matrix (Fin 2) (Fin 2) ℂ}
    {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (hs : z₁ + z₂ = b.trace) (hp : z₁ * z₂ = b.det) (h1 : ‖z₁‖ = 1)
    (h2 : ‖z₂‖ = 1) :
    ∃ C, ∀ n : ℕ, ‖b ^ n‖ ≤ C := by
  refine ⟨‖(z₁ - z₂)⁻¹‖ * (‖b - z₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
    ‖b - z₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖), fun n => ?_⟩
  rw [pow_eq_interp hne hs hp n, norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_smul, norm_smul, norm_pow, norm_pow, h1, h2, one_pow, one_mul, one_mul]

/-- **Bounded powers of an elliptic `2 × 2` block.** If `b` preserves a nondegenerate form
(`bᴴ g b = g`, `det g ≠ 0`) and `|tr b| < 2`, its eigenvalues are distinct and of modulus one
and its powers are bounded (`trace_det_of_form`, `exists_roots_of_elliptic`,
`pow_eq_interp`). -/
@[tmio T, powerlib_foundation] theorem pow_bounded_elliptic {b g : Matrix (Fin 2) (Fin 2) ℂ}
    (hb : bᴴ * g * b = g) (hg : g.det ≠ 0) (ht : ‖b.trace‖ < 2) : ∃ C, ∀ n : ℕ, ‖b ^ n‖ ≤ C := by
  obtain ⟨hδ, htδ⟩ := trace_det_of_form hb hg
  obtain ⟨z₁, z₂, hne, h1, h2, hs, hp⟩ := exists_roots_of_elliptic hδ htδ ht
  exact pow_bounded_of_roots hne hs hp h1 h2

/-- Under `|δ| = 1` and `conj t · δ = t` (`trace_det_of_form`), the normalized discriminant
`(t² − 4δ) conj δ` is the real number `|t|² − 4`. -/
@[tmio T, powerlib_foundation] theorem disc_mul_conj {t δ : ℂ} (hδ : ‖δ‖ = 1)
    (htδ : starRingEnd ℂ t * δ = t) :
    (t ^ 2 - 4 * δ) * starRingEnd ℂ δ = ((‖t‖ ^ 2 - 4 : ℝ) : ℂ) := by
  have h1 : δ * starRingEnd ℂ δ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hδ]; norm_num
  have h2 : t * starRingEnd ℂ t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast at h2 ⊢
  linear_combination (-(t * starRingEnd ℂ δ)) * htδ + (t * starRingEnd ℂ t - 4) * h1 + h2

/-- The discriminant of `c (1 + ε Z)` is `c² ε² disc Z` and its determinant is
`c² det (1 + ε Z)`. -/
@[tmio T, powerlib_foundation] private theorem disc_smul_one_add (c ε : ℂ)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    (c • (1 + ε • Z)).trace ^ 2 - 4 * (c • (1 + ε • Z)).det =
      c ^ 2 * ε ^ 2 * (Z.trace ^ 2 - 4 * Z.det) ∧
    (c • (1 + ε • Z)).det = c ^ 2 * (1 + ε • Z).det := by
  constructor
  · simp only [trace_fin_two, det_fin_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
    ring
  · simp only [det_fin_two, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Elliptic `2 × 2` block from its first-order part.** Let `S` have `Re disc S < 0`
(`disc S = (tr S)² − 4 det S`) and `|c| = 1`. For every `G` there is `ε₀ > 0` such that every
`b` within `G ε²` of `c (1 + ε S)`, `0 < ε < ε₀`, that preserves a nondegenerate form has
`|tr b| < 2`. (`|tr b|² − 4 = ε² disc Z · conj det (1 + ε Z)` with `b = c(1 + εZ)`,
`‖Z − S‖ ≤ Gε`, by `disc_mul_conj`; continuity at `(0, S)`.) -/
@[tmio T, powerlib_foundation] theorem norm_trace_lt_two {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : (S.trace ^ 2 - 4 * S.det).re < 0) {c : ℂ} (hc : ‖c‖ = 1) (G : ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ b g : Matrix (Fin 2) (Fin 2) ℂ, bᴴ * g * b = g →
      g.det ≠ 0 → ‖b - c • (1 + (ε : ℂ) • S)‖ ≤ G * ε ^ 2 → ‖b.trace‖ < 2 := by
  set F : ℝ × Matrix (Fin 2) (Fin 2) ℂ → ℂ := fun p =>
    (p.2.trace ^ 2 - 4 * p.2.det) * starRingEnd ℂ (1 + (p.1 : ℂ) • p.2).det with hF
  have hFc : Continuous F := by
    refine Continuous.mul ?_ (Complex.continuous_conj.comp ?_)
    · exact ((continuous_snd.matrix_trace).pow 2).sub
        (continuous_const.mul continuous_snd.matrix_det)
    · exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).smul
        continuous_snd)).matrix_det
  have hF0 : (F (0, S)).re < 0 := by
    simp only [hF, Complex.ofReal_zero, zero_smul, add_zero, det_one, map_one, mul_one]
    exact hS
  have hopen : IsOpen {p | (F p).re < 0} :=
    isOpen_lt (Complex.continuous_re.comp hFc) continuous_const
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (0, S) hF0
  refine ⟨min η (η / (|G| + 1)), lt_min hη (div_pos hη (by positivity)), ?_⟩
  intro ε hε hεη b g hb hg hbS
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set Z := (ε : ℂ)⁻¹ • (c⁻¹ • b - 1) with hZ
  have hbZ : b = c • (1 + (ε : ℂ) • Z) := by
    rw [hZ, smul_smul, mul_inv_cancel₀ hε0, one_smul, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ hc0, one_smul]
  have hZS : ‖Z - S‖ ≤ |G| * ε := by
    have : Z - S = (ε : ℂ)⁻¹ • c⁻¹ • (b - c • (1 + (ε : ℂ) • S)) := by
      rw [hbZ, ← smul_sub, smul_smul c⁻¹ c, inv_mul_cancel₀ hc0, one_smul,
        add_sub_add_left_eq_sub, ← smul_sub, smul_smul, inv_mul_cancel₀ hε0, one_smul]
    rw [this, norm_smul, norm_smul, norm_inv, norm_inv, hc, inv_one, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    calc ε⁻¹ * ‖b - c • (1 + (ε : ℂ) • S)‖ ≤ ε⁻¹ * (G * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hbS (inv_nonneg.2 hε.le)
      _ ≤ ε⁻¹ * (|G| * ε ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self G) (by positivity))
            (inv_nonneg.2 hε.le)
      _ = |G| * ε := by field_simp
  have hmem : ((ε, Z) : ℝ × Matrix (Fin 2) (Fin 2) ℂ) ∈ Metric.ball (0, S) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, sub_zero,
      Real.norm_eq_abs, abs_of_pos hε]
    refine ⟨hεη.trans_le (min_le_left _ _), hZS.trans_lt ?_⟩
    have h1 : ε < η / (|G| + 1) := hεη.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg G]
  have hneg : (F (ε, Z)).re < 0 := hball hmem
  simp only [hF] at hneg
  obtain ⟨hδ, htδ⟩ := trace_det_of_form hb hg
  have key := disc_mul_conj hδ htδ
  obtain ⟨hd1, hd2⟩ := disc_smul_one_add c (ε : ℂ) Z
  rw [← hbZ] at hd1 hd2
  have hcc : c * starRingEnd ℂ c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  have : ((‖b.trace‖ ^ 2 - 4 : ℝ) : ℂ) = ((ε ^ 2 : ℝ) : ℂ) *
      ((Z.trace ^ 2 - 4 * Z.det) * starRingEnd ℂ (1 + (ε : ℂ) • Z).det) := by
    rw [← key, hd1, hd2, map_mul, map_pow]
    push_cast
    linear_combination (ε ^ 2 * (Z.trace ^ 2 - 4 * Z.det) *
      starRingEnd ℂ (1 + (ε : ℂ) • Z).det * (c * starRingEnd ℂ c + 1)) * hcc
  have hre := congrArg Complex.re this
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  have : ‖b.trace‖ ^ 2 < 2 ^ 2 := by nlinarith [sq_pos_of_pos hε]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this

/-! ### Invariant graphs, one per multiplier class -/

section Classes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reindexing commutes with powers: `(A.submatrix e e)^k = (A^k).submatrix e e`
(`Matrix.reindexAlgEquiv` is multiplicative). -/
@[tmio T, powerlib_foundation] theorem submatrix_pow_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix ι ι ℂ) (e : α ≃ ι) (k : ℕ) : (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  simpa using (map_pow (reindexAlgEquiv ℂ ℂ e.symm) A k).symm

/-- **The form on a Riccati graph.** If `[[P, Q], [R, S]]` preserves `diag(G_W, G_Z)` and `Y`
solves `R + S Y = Y (P + Q Y)`, the restriction `b = P + Q Y` to the graph `{(w, Y w)}` preserves
the pulled-back form `G_W + Yᴴ G_Z Y`. -/
@[tmio T, powerlib_foundation] theorem riccati_form {W Z : Type*} [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z]
    {Pb : Matrix W W ℂ} {Qb : Matrix W Z ℂ} {Rb : Matrix Z W ℂ} {Sb : Matrix Z Z ℂ}
    {Y : Matrix Z W ℂ} (hY : Rb + Sb * Y = Y * (Pb + Qb * Y)) {GW : Matrix W W ℂ}
    {GZ : Matrix Z Z ℂ}
    (hM : (fromBlocks Pb Qb Rb Sb)ᴴ * fromBlocks GW 0 0 GZ * fromBlocks Pb Qb Rb Sb =
      fromBlocks GW 0 0 GZ) :
    (Pb + Qb * Y)ᴴ * (GW + Yᴴ * GZ * Y) * (Pb + Qb * Y) = GW + Yᴴ * GZ * Y := by
  set Γ : Matrix (W ⊕ Z) (W ⊕ Z) ℂ := fromBlocks 1 0 Y 0 with hΓ
  set b' : Matrix (W ⊕ Z) (W ⊕ Z) ℂ := fromBlocks (Pb + Qb * Y) 0 0 0 with hb'
  have h1 : fromBlocks Pb Qb Rb Sb * Γ = Γ * b' := by
    rw [hΓ, hb', fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero, hY]
  have h2 : Γᴴ * fromBlocks GW 0 0 GZ * Γ = fromBlocks (GW + Yᴴ * GZ * Y) 0 0 0 := by
    rw [hΓ, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have h3 : b'ᴴ * (Γᴴ * fromBlocks GW 0 0 GZ * Γ) * b' = Γᴴ * fromBlocks GW 0 0 GZ * Γ := by
    calc b'ᴴ * (Γᴴ * fromBlocks GW 0 0 GZ * Γ) * b' =
        (Γ * b')ᴴ * fromBlocks GW 0 0 GZ * (Γ * b') := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Γᴴ * ((fromBlocks Pb Qb Rb Sb)ᴴ * fromBlocks GW 0 0 GZ * fromBlocks Pb Qb Rb Sb) *
          Γ := by
          rw [← h1]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hM]
  rw [h2] at h3
  have h4 := congrArg Matrix.toBlocks₁₁ h3
  simpa [hb', fromBlocks_conjTranspose, fromBlocks_multiply] using h4

/-- **One invariant graph per multiplier class.** Let `‖M_ε − D(I + εN)‖ ≤ Cε²` with
`D = diag(λ)`, `|λ_i| = 1`, and split the indices by `e : W ⊕ Z ≃ ι` into a class `W` with
`λ = μ` and the rest `Z` with `λ ≠ μ`. For all small `ε` the reindexed `M_ε = [[P, Q], [R, S]]`
has a Riccati graph `Y` (`CombinationAveraging.exists_riccati` at `μ`) with `‖Y‖, ‖Q‖ ≤ Kε` and
`‖P − μ(I + εN_WW)‖ ≤ Kε²`. -/
@[tmio T, powerlib_foundation] theorem exists_class_riccati {lam : ι → ℂ} (hlam : ∀ i, ‖lam i‖ = 1)
    {N : Matrix ι ι ℂ} {M : ℝ → Matrix ι ι ℂ} {C ε1 : ℝ} (hε1 : 0 < ε1)
    (hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖M ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2)
    {W Z : Type*} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] (e : W ⊕ Z ≃ ι)
    {μ : ℂ} (hW : ∀ w, lam (e (Sum.inl w)) = μ) (hZ : ∀ z, lam (e (Sum.inr z)) ≠ μ) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (Pb : Matrix W W ℂ) (Qb : Matrix W Z ℂ)
      (Rb : Matrix Z W ℂ) (Sb : Matrix Z Z ℂ) (Y : Matrix Z W ℂ),
      (M ε).submatrix e e = fromBlocks Pb Qb Rb Sb ∧ Rb + Sb * Y = Y * (Pb + Qb * Y) ∧
      ‖Y‖ ≤ K * ε ∧ ‖Qb‖ ≤ K * ε ∧
      ‖Pb - μ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))‖ ≤ K * ε ^ 2 := by
  set S0 : Matrix Z Z ℂ := diagonal fun z => lam (e (Sum.inr z)) with hS0
  have hinj : ∀ v, (μ • (1 : Matrix Z Z ℂ) - S0) *ᵥ v = 0 → v = 0 := by
    intro v hv
    funext z
    have h := congrFun hv z
    rw [hS0, smul_one_eq_diagonal, diagonal_sub, mulVec_diagonal] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (hZ z).symm)
  obtain ⟨K0, hK0, hres⟩ := CombinationAveraging.exists_bound_of_injective hinj
  set C1 := |C| + ‖N‖ with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have hD1 : ‖(diagonal lam : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hlam i).le
  have hdiag : (diagonal lam).submatrix e e = fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0 := by
    rw [submatrix_diagonal_equiv, smul_one_eq_diagonal, hS0, fromBlocks_diagonal]
    congr 1
    funext x
    rcases x with w | z
    · exact hW w
    · rfl
  refine ⟨2 * K0 * C1 + C1 + |C|, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1,
    Ioo_mem_nhdsGT (show 0 < 1 / (6 * K0 * C1 + 1) by positivity)] with ε ⟨hε0, hε1'⟩ ⟨_, hεe⟩
    ⟨_, hεK⟩
  set M' := (M ε).submatrix e e with hM'
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hR2 := hM ε hε0 hεe.le
  have hMD : ‖M ε - diagonal lam‖ ≤ C1 * ε := by
    have e1 : M ε - diagonal lam = (M ε - diagonal lam * (1 + (ε : ℂ) • N)) +
        (ε : ℂ) • (diagonal lam * N) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have h1 : ‖diagonal lam * N‖ ≤ ‖N‖ :=
      (linfty_opNorm_mul _ _).trans (by nlinarith [norm_nonneg N])
    have h2 : C * ε ^ 2 ≤ |C| * ε :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)).trans
        (mul_le_mul_of_nonneg_left hε2 (abs_nonneg C))
    rw [hC1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hε0.le]
  have hblk : ‖M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0‖ ≤ C1 * ε := by
    have e0 : M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0 =
        (M ε - diagonal lam).submatrix e e := by
      rw [hM', ← hdiag]; ext; simp only [Matrix.sub_apply, submatrix_apply]
    rw [e0]
    exact (BlockAveraging.norm_submatrix_le _ _ e.toEmbedding).trans hMD
  obtain ⟨b11, b12, b21, b22⟩ := BlockAveraging.norm_toBlocks_le
    (M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0)
  have hP : ‖M'.toBlocks₁₁ - μ • (1 : Matrix W W ℂ)‖ ≤ C1 * ε := by
    have e1 : M'.toBlocks₁₁ - μ • (1 : Matrix W W ℂ) =
        (M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0).toBlocks₁₁ := by
      ext; simp only [toBlocks₁₁, of_apply, Matrix.sub_apply, fromBlocks_apply₁₁]
    rw [e1]; exact b11.trans hblk
  have hQ : ‖M'.toBlocks₁₂‖ ≤ C1 * ε := by
    have e1 : M'.toBlocks₁₂ = (M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0).toBlocks₁₂ := by
      ext; simp only [toBlocks₁₂, of_apply, Matrix.sub_apply, fromBlocks_apply₁₂, Matrix.zero_apply,
        sub_zero]
    rw [e1]; exact b12.trans hblk
  have hR : ‖M'.toBlocks₂₁‖ ≤ C1 * ε := by
    have e1 : M'.toBlocks₂₁ = (M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0).toBlocks₂₁ := by
      ext; simp only [toBlocks₂₁, of_apply, Matrix.sub_apply, fromBlocks_apply₂₁, Matrix.zero_apply,
        sub_zero]
    rw [e1]; exact b21.trans hblk
  have hS : ‖M'.toBlocks₂₂ - S0‖ ≤ C1 * ε := by
    have e1 : M'.toBlocks₂₂ - S0 =
        (M' - fromBlocks (μ • (1 : Matrix W W ℂ)) 0 0 S0).toBlocks₂₂ := by
      ext; simp only [toBlocks₂₂, of_apply, Matrix.sub_apply, fromBlocks_apply₂₂]
    rw [e1]; exact b22.trans hblk
  have hδ : 6 * K0 * (C1 * ε) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεK
    nlinarith
  obtain ⟨Y, hYn, hY⟩ := CombinationAveraging.exists_riccati hK0 hres hP hQ hR hS hδ
  have hK1 : 0 ≤ 2 * K0 * C1 * ε := by positivity
  have hK2 : 0 ≤ |C| * ε := by positivity
  refine ⟨_, _, _, _, Y, (fromBlocks_toBlocks M').symm, hY, ?_, ?_, ?_⟩
  · calc ‖Y‖ ≤ 2 * K0 * (C1 * ε) := hYn
      _ ≤ (2 * K0 * C1 + C1 + |C|) * ε := by nlinarith [mul_nonneg hC10 hε0.le]
  · calc ‖M'.toBlocks₁₂‖ ≤ C1 * ε := hQ
      _ ≤ (2 * K0 * C1 + C1 + |C|) * ε := by nlinarith
  · have e2 : M'.toBlocks₁₁ - μ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) =
        ((M ε - diagonal lam * (1 + (ε : ℂ) • N)).submatrix e e).toBlocks₁₁ := by
      ext w w'
      simp only [hM', toBlocks₁₁, of_apply, submatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, diagonal_mul, Function.comp_apply, hW,
        smul_eq_mul]
      congr 2
      simp only [one_apply, e.injective.eq_iff, Sum.inl_injective.eq_iff]
    rw [e2]
    refine ((BlockAveraging.norm_toBlocks_le _).1.trans
      (BlockAveraging.norm_submatrix_le _ _ e.toEmbedding)).trans (hR2.trans ?_)
    have h3 : C * ε ^ 2 ≤ |C| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)
    have h4 : 0 ≤ (2 * K0 * C1 + C1) * ε ^ 2 := by positivity
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- `Re vᴴ diag(d) v = Σ d_i |v_i|²` for real weights `d`. -/
@[tmio T, powerlib_foundation] theorem re_star_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (u : V → ℂ) :
    (star u ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ u)).re = ∑ i, d i * ‖u i‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum,
    KreinStrongStability.re_star_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The value of the pulled-back form `G_W + Yᴴ G_Z Y` of diagonal real weights `d_W ≥ a`,
`|d_Z| ≤ B`: `Re wᴴ (G_W + Yᴴ G_Z Y) w ≥ (a − |Z| B ‖Y‖²) ‖w‖²`. -/
@[tmio T, powerlib_foundation] theorem graph_form_bound {W Z : Type*} [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z]
    {dW : W → ℝ} {dZ : Z → ℝ} {a B : ℝ} (hW : ∀ w, a ≤ dW w) (hZ : ∀ z, |dZ z| ≤ B)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (Y : Matrix Z W ℂ) (w : W → ℂ) :
    (a - Fintype.card Z * B * ‖Y‖ ^ 2) * ‖w‖ ^ 2 ≤
      (star w ⬝ᵥ ((diagonal (fun i => (dW i : ℂ)) +
        Yᴴ * diagonal (fun i => (dZ i : ℂ)) * Y) *ᵥ w)).re := by
  have e1 : star w ⬝ᵥ ((diagonal (fun i => (dW i : ℂ)) +
      Yᴴ * diagonal (fun i => (dZ i : ℂ)) * Y) *ᵥ w) =
      star w ⬝ᵥ (diagonal (fun i => (dW i : ℂ)) *ᵥ w) +
        star (Y *ᵥ w) ⬝ᵥ (diagonal (fun i => (dZ i : ℂ)) *ᵥ (Y *ᵥ w)) := by
    have e2 : star w ⬝ᵥ ((Yᴴ * diagonal (fun i => (dZ i : ℂ)) * Y) *ᵥ w) =
        star (Y *ᵥ w) ⬝ᵥ (diagonal (fun i => (dZ i : ℂ)) *ᵥ (Y *ᵥ w)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, ← mulVec_mulVec]
    rw [add_mulVec, dotProduct_add, e2]
  rw [e1, Complex.add_re, re_star_diagonal, re_star_diagonal]
  set u := Y *ᵥ w
  have h1 : a * ‖w‖ ^ 2 ≤ ∑ i, dW i * ‖w i‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (KreinStrongStability.sq_norm_le_sum w) ha).trans
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hW i) (sq_nonneg _))
  have h2 : -(Fintype.card Z * B * ‖u‖ ^ 2) ≤ ∑ i, dZ i * ‖u i‖ ^ 2 := by
    have : ∑ i : Z, -(B * ‖u‖ ^ 2) ≤ ∑ i, dZ i * ‖u i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      have hu : ‖u i‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
      have := neg_abs_le (dZ i)
      nlinarith [hZ i, sq_nonneg ‖u i‖, mul_le_mul_of_nonneg_right (hZ i) (sq_nonneg ‖u i‖)]
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using this
  have h3 : ‖u‖ ^ 2 ≤ ‖Y‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (linfty_opNorm_mulVec Y w) 2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Fintype.card Z * B)
  nlinarith

omit [Fintype ι] in
/-- `(diag d)` reindexed along `e : W ⊕ Z ≃ ι` is `diag(d ∘ e ∘ inl, d ∘ e ∘ inr)`. -/
@[tmio T, powerlib_foundation] theorem submatrix_diagonal_sum {W Z : Type*} [DecidableEq W]
    [DecidableEq Z] (d : ι → ℂ) (e : W ⊕ Z ≃ ι) :
    (diagonal d).submatrix e e =
      fromBlocks (diagonal fun w => d (e (Sum.inl w))) 0 0
        (diagonal fun z => d (e (Sum.inr z))) := by
  rw [submatrix_diagonal_equiv, fromBlocks_diagonal]
  congr 1
  funext x
  rcases x <;> rfl

omit [DecidableEq ι] in
/-- The form identity survives reindexing: `(Aᴴ G A).submatrix e e` is the product of the
reindexed matrices. -/
@[tmio T, powerlib_foundation] theorem form_submatrix {α : Type*} [Fintype α] (A G : Matrix ι ι ℂ)
    (e : α ≃ ι) :
    (A.submatrix e e)ᴴ * G.submatrix e e * A.submatrix e e = (Aᴴ * G * A).submatrix e e := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

omit [Fintype ι] [DecidableEq ι] in
/-- Powers of `[[P, Q], [R, S]]` on its Riccati graph: `M^k (w, Y w) = (b^k w, Y b^k w)`,
`b = P + Q Y`. -/
@[tmio T, powerlib_foundation] theorem pow_mulVec_graph {W Z : Type*} [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z]
    {Pb : Matrix W W ℂ} {Qb : Matrix W Z ℂ} {Rb : Matrix Z W ℂ} {Sb : Matrix Z Z ℂ}
    {Y : Matrix Z W ℂ} (hY : Rb + Sb * Y = Y * (Pb + Qb * Y)) (k : ℕ) (w : W → ℂ) :
    (fromBlocks Pb Qb Rb Sb) ^ k *ᵥ Sum.elim w (Y *ᵥ w) =
      Sum.elim ((Pb + Qb * Y) ^ k *ᵥ w) (Y *ᵥ ((Pb + Qb * Y) ^ k *ᵥ w)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, CombinationAveraging.mulVec_graph hY, mulVec_mulVec,
      ← pow_succ']

/-- **A vector on an invariant graph with a bounded orbit, near a basis vector.** If the
reindexed `M = [[P, Q], [R, S]]` has the invariant graph `Y` (`R + S Y = Y (P + Q Y)`) and the
powers of `b = P + Q Y` are bounded, the vector `g = (e_w, Y e_w)` lies within `‖Y‖` of the basis
vector `e_{e(w)}` and its orbit `M^k g = (b^k e_w, Y b^k e_w)` is bounded
(`pow_mulVec_graph`). -/
@[tmio T, powerlib_foundation] theorem graph_near_single {W Z : Type*} [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z] {M : Matrix ι ι ℂ} (e : W ⊕ Z ≃ ι)
    {Pb : Matrix W W ℂ} {Qb : Matrix W Z ℂ} {Rb : Matrix Z W ℂ} {Sb : Matrix Z Z ℂ}
    {Y : Matrix Z W ℂ} (heq : M.submatrix e e = fromBlocks Pb Qb Rb Sb)
    (hY : Rb + Sb * Y = Y * (Pb + Qb * Y)) {Kb : ℝ}
    (hKb : ∀ (k : ℕ) (v : W → ℂ), ‖(Pb + Qb * Y) ^ k *ᵥ v‖ ≤ Kb * ‖v‖) (w : W) :
    ∃ g : ι → ℂ, ‖g - Pi.single (e (Sum.inl w)) 1‖ ≤ ‖Y‖ ∧
      ∃ K, ∀ k : ℕ, ‖(M ^ k) *ᵥ g‖ ≤ K := by
  set w₀ : W → ℂ := Pi.single w 1 with hw₀
  have hw₀n : ‖w₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w' => by
    rw [hw₀, Pi.single_apply]; split_ifs <;> simp
  have hsingle : (Sum.elim w₀ 0) ∘ e.symm = Pi.single (e (Sum.inl w)) 1 := by
    funext j
    obtain ⟨x, rfl⟩ := e.surjective j
    rw [Function.comp_apply, e.symm_apply_apply]
    rcases x with w' | z
    · simp [hw₀, Pi.single_apply]
    · simp
  have hcomp : ∀ (A : Matrix ι ι ℂ) (x : W ⊕ Z → ℂ),
      A *ᵥ (x ∘ e.symm) = ((A.submatrix e e) *ᵥ x) ∘ e.symm := by
    intro A x
    rw [submatrix_mulVec_equiv]
    funext j
    simp
  have hnc : ∀ x : W ⊕ Z → ℂ, ‖x ∘ e.symm‖ ≤ ‖x‖ := fun x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm x (e.symm j)
  have hse : ∀ (a : W → ℂ) (c : Z → ℂ), ‖Sum.elim a c‖ ≤ ‖a‖ + ‖c‖ :=
    fun a c => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => by
      rcases x with x | x
      · exact (norm_le_pi_norm a x).trans (le_add_of_nonneg_right (norm_nonneg _))
      · exact (norm_le_pi_norm c x).trans (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨(Sum.elim w₀ (Y *ᵥ w₀)) ∘ e.symm, ?_, (1 + ‖Y‖) * max Kb 0, fun k => ?_⟩
  · rw [← hsingle]
    have h1 : (Sum.elim w₀ (Y *ᵥ w₀)) ∘ e.symm - (Sum.elim w₀ 0) ∘ e.symm =
        (Sum.elim (0 : W → ℂ) (Y *ᵥ w₀)) ∘ e.symm := by
      funext j
      simp only [Pi.sub_apply, Function.comp_apply]
      rcases e.symm j with w' | z <;> simp
    rw [h1]
    refine (hnc _).trans ((hse _ _).trans ?_)
    rw [norm_zero, zero_add]
    refine (linfty_opNorm_mulVec _ _).trans ?_
    nlinarith [norm_nonneg Y]
  · rw [hcomp, ← submatrix_pow_equiv, heq, pow_mulVec_graph hY]
    refine (hnc _).trans ((hse _ _).trans ?_)
    have h1 : ‖(Pb + Qb * Y) ^ k *ᵥ w₀‖ ≤ max Kb 0 :=
      (hKb k w₀).trans (by nlinarith [le_max_left Kb 0, le_max_right Kb 0, norm_nonneg w₀])
    have h2 : ‖Y *ᵥ ((Pb + Qb * Y) ^ k *ᵥ w₀)‖ ≤ ‖Y‖ * max Kb 0 :=
      (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    nlinarith

/-- **Bounded powers along one basis vector.** Under the hypotheses of `classes_pow_bounded`, for
an index `i₀` whose multiplier class `W = {j : λ_j = λ_{i₀}}` is definite (`s_{i₀} s_j > 0`), or a
pair `{i₀, i'}` with `Re disc < 0` for the `2 × 2` block of `N`, or such that the block `N_WW` has
`|W|` distinct purely imaginary eigenvalues, and every `η > 0`: for all small `ε` there is `g`
with `‖g − e_{i₀}‖ ≤ η` whose orbit `M_ε^k g` is bounded. `g` lies on the Riccati graph of the
class (`exists_class_riccati`), on which `M_ε` acts as `b = P + Q Y`; `b` preserves the
pulled-back form (`riccati_form`). In the first case the form is definite (`graph_form_bound`,
`pow_bounded_of_form`). In the other two it is nondegenerate
(`EigenPerturbation.det_diagonal_add_ne_zero`) and `‖b − λ(I + εN_WW)‖ = O(ε²)`; then `|tr b| < 2`
for a pair (`norm_trace_lt_two`, `pow_bounded_elliptic`), and simple imaginary roots keep every
eigenvalue of `b` simple and unimodular (`EigenPerturbation.pow_bounded_of_simple`). -/
@[tmio T, powerlib_foundation] theorem pow_bounded_near_class {lam : ι → ℂ}
    (hlam : ∀ i, ‖lam i‖ = 1) {s : ι → ℝ}
    (hs : ∀ i, s i ≠ 0) {N : Matrix ι ι ℂ} {M : ℝ → Matrix ι ι ℂ} {C ε1 : ℝ} (hε1 : 0 < ε1)
    (hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖M ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2)
    (hG : ∀ ε, 0 < ε → ε ≤ ε1 → (M ε)ᴴ * diagonal (fun i => (s i : ℂ)) * M ε =
      diagonal fun i => (s i : ℂ))
    (i₀ : ι)
    (hcls : (∀ j, lam j = lam i₀ → 0 < s i₀ * s j) ∨ (∃ i', i' ≠ i₀ ∧ lam i' = lam i₀ ∧
      (∀ j, lam j = lam i₀ → j = i₀ ∨ j = i') ∧
      ((N i₀ i₀ - N i' i') ^ 2 + 4 * (N i₀ i' * N i' i₀)).re < 0) ∨
      ∃ ν : {j // lam j = lam i₀} → ℂ, Function.Injective ν ∧ (∀ w, (ν w).re = 0) ∧
        ∀ w, (ν w • (1 : Matrix {j // lam j = lam i₀} {j // lam j = lam i₀} ℂ) -
          N.submatrix Subtype.val Subtype.val).det = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : ι → ℂ, ‖g - Pi.single i₀ 1‖ ≤ η ∧
      ∃ K, ∀ k : ℕ, ‖(M ε ^ k) *ᵥ g‖ ≤ K := by
  classical
  set p : ι → Prop := fun j => lam j = lam i₀ with hp
  set e : {j // p j} ⊕ {j // ¬p j} ≃ ι := Equiv.sumCompl p with he
  have hW : ∀ w : {j // p j}, lam (e (Sum.inl w)) = lam i₀ := fun w => w.2
  have hZ : ∀ z : {j // ¬p j}, lam (e (Sum.inr z)) ≠ lam i₀ := fun z => z.2
  obtain ⟨K, hK0, hev⟩ := exists_class_riccati hlam hε1 hM e hW hZ
  obtain ⟨i₁, -, hi₁⟩ := Finset.univ.exists_min_image (fun i => |s i|) ⟨i₀, Finset.mem_univ _⟩
  have hm0 : 0 < |s i₁| := abs_pos.2 (hs i₁)
  set B := ∑ i, |s i| with hB
  have hsB : ∀ i, |s i| ≤ B := fun i => Finset.single_le_sum (f := fun i => |s i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hsB i₀)
  have hform : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ σ : ℝ,
      ((M ε).submatrix e e)ᴴ * fromBlocks (diagonal fun w => ((σ * s (e (Sum.inl w)) : ℝ) : ℂ))
          0 0 (diagonal fun z => ((σ * s (e (Sum.inr z)) : ℝ) : ℂ)) * (M ε).submatrix e e =
        fromBlocks (diagonal fun w => ((σ * s (e (Sum.inl w)) : ℝ) : ℂ)) 0 0
          (diagonal fun z => ((σ * s (e (Sum.inr z)) : ℝ) : ℂ)) := by
    intro ε hε hε' σ
    have h1 : (diagonal fun i => ((σ * s i : ℝ) : ℂ)) = (σ : ℂ) • diagonal fun i => (s i : ℂ) := by
      rw [← diagonal_smul]; congr 1; funext i; simp
    have h2 : (M ε)ᴴ * (diagonal fun i => ((σ * s i : ℝ) : ℂ)) * M ε =
        diagonal fun i => ((σ * s i : ℝ) : ℂ) := by
      rw [h1, Matrix.mul_smul, Matrix.smul_mul, hG ε hε hε']
    have hD := submatrix_diagonal_sum (fun i => ((σ * s i : ℝ) : ℂ)) e
    rw [← hD, form_submatrix, h2]
  -- the restricted monodromy `b = P + Q Y` has bounded powers
  have hbnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Pb : Matrix {j // p j} {j // p j} ℂ)
      (Qb : Matrix {j // p j} {j // ¬p j} ℂ) (Rb : Matrix {j // ¬p j} {j // p j} ℂ)
      (Sb : Matrix {j // ¬p j} {j // ¬p j} ℂ) (Y : Matrix {j // ¬p j} {j // p j} ℂ),
      (M ε).submatrix e e = fromBlocks Pb Qb Rb Sb → Rb + Sb * Y = Y * (Pb + Qb * Y) →
      ‖Y‖ ≤ K * ε → ‖Qb‖ ≤ K * ε →
      ‖Pb - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))‖ ≤ K * ε ^ 2 →
      ∃ Kb, ∀ (k : ℕ) (v : {j // p j} → ℂ), ‖(Pb + Qb * Y) ^ k *ᵥ v‖ ≤ Kb * ‖v‖ := by
    set cB := (Fintype.card {j // ¬p j} : ℝ) * B ^ 2 * K ^ 2 with hcB
    have hcB0 : 0 ≤ cB := by positivity
    rcases hcls with hdef | hnd
    · -- a definite class
      have hdW : ∀ w : {j // p j}, |s i₁| ^ 2 ≤ s i₀ * s (e (Sum.inl w)) := by
        intro w
        have hpos := hdef _ (hW w)
        rw [← abs_of_pos hpos, abs_mul, sq]
        exact mul_le_mul (hi₁ i₀ (Finset.mem_univ _)) (hi₁ _ (Finset.mem_univ _)) hm0.le
          (abs_nonneg _)
      have hdZ : ∀ z : {j // ¬p j}, |s i₀ * s (e (Sum.inr z))| ≤ B ^ 2 := by
        intro z; rw [abs_mul, sq]; exact mul_le_mul (hsB _) (hsB _) (abs_nonneg _) hB0
      filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1,
        Ioo_mem_nhdsGT (show 0 < |s i₁| ^ 2 / (2 * (cB + 1)) by positivity)] with ε ⟨hε0, hε1'⟩
        ⟨_, hεe⟩ ⟨_, hεc⟩ Pb Qb Rb Sb Y heq hY hYn _ _
      have hM' := hform ε hε0 hεe.le (s i₀)
      rw [heq] at hM'
      have hb := riccati_form hY hM'
      have hYs : cB * ε ^ 2 ≥ (Fintype.card {j // ¬p j} : ℝ) * B ^ 2 * ‖Y‖ ^ 2 := by
        rw [hcB, mul_assoc _ (K ^ 2), ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hYn 2) (by positivity)
      have hεc' : cB * ε ^ 2 < |s i₁| ^ 2 / 2 := by
        rw [lt_div_iff₀ (by positivity)] at hεc
        nlinarith [mul_le_mul_of_nonneg_left (show ε ^ 2 ≤ ε by nlinarith) hcB0]
      obtain ⟨Kb, hKb⟩ := KreinStrongStability.pow_bounded_of_form hb (V := ⊤)
        (fun v _ => Submodule.mem_top) (fun v _ hv0 => by
          have h1 := graph_form_bound hdW hdZ (sq_nonneg _) (sq_nonneg B) Y v
          have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
          have h2 : 0 < (|s i₁| ^ 2 - Fintype.card {j // ¬p j} * B ^ 2 * ‖Y‖ ^ 2) * ‖v‖ ^ 2 :=
            mul_pos (by linarith [pow_pos hm0 2]) (by positivity)
          exact h2.trans_le h1)
      exact ⟨Kb, fun k v => hKb k v Submodule.mem_top⟩
    · -- an elliptic pair, or simple imaginary slow-flow roots: on the class, every `b` near
      -- `λ(I + εN)` preserving a nondegenerate form has bounded powers
      have hbdd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b g : Matrix {j // p j} {j // p j} ℂ,
          bᴴ * g * b = g → g.det ≠ 0 →
          ‖b - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))‖ ≤
            (K + K ^ 2) * ε ^ 2 → ∃ Cb, ∀ k : ℕ, ‖b ^ k‖ ≤ Cb := by
        rcases hnd with ⟨i', hi'ne, hi'p, hcl2, hdisc⟩ | ⟨ν, hνi, hνr, hνd⟩
        · set f : Fin 2 → {j // p j} := ![⟨i₀, rfl⟩, ⟨i', hi'p⟩] with hf
          have hinj : Function.Injective f := by
            intro a b hab
            have h := congrArg Subtype.val hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact absurd (by simpa [hf] using h : i₀ = i').symm hi'ne
            · exact absurd (by simpa [hf] using h : i' = i₀) hi'ne
            · rfl
          have hsurj : Function.Surjective f := by
            intro w
            rcases hcl2 w.1 w.2 with h | h
            · exact ⟨0, Subtype.ext (by simp [hf, h])⟩
            · exact ⟨1, Subtype.ext (by simp [hf, h])⟩
          set fe : Fin 2 ≃ {j // p j} := Equiv.ofBijective f ⟨hinj, hsurj⟩ with hfe
          set S : Matrix (Fin 2) (Fin 2) ℂ := N.submatrix (fun t => (f t).1) (fun t => (f t).1)
            with hS
          have hSd : (S.trace ^ 2 - 4 * S.det).re < 0 := by
            have h : S.trace ^ 2 - 4 * S.det =
                (N i₀ i₀ - N i' i') ^ 2 + 4 * (N i₀ i' * N i' i₀) := by
              simp only [hS, trace_fin_two, det_fin_two, submatrix_apply, hf,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              ring
            rw [h]; exact hdisc
          obtain ⟨ε₀, hε₀, htr⟩ := norm_trace_lt_two hSd (hlam i₀) (K + K ^ 2)
          filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε0, hεε₀⟩ b g hb hg hnear
          have hb2 : (b.submatrix fe fe)ᴴ * g.submatrix fe fe * b.submatrix fe fe =
              g.submatrix fe fe := by rw [form_submatrix, hb]
          have hg2 : (g.submatrix fe fe).det ≠ 0 := by rw [det_submatrix_equiv_self]; exact hg
          have hnear2 : ‖b.submatrix fe fe - lam i₀ • (1 + (ε : ℂ) • S)‖ ≤ (K + K ^ 2) * ε ^ 2 := by
            have e3 : b.submatrix fe fe - lam i₀ • (1 + (ε : ℂ) • S) =
                (b - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))).submatrix
                  fe fe := by
              ext a c
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, submatrix_apply,
                one_apply, fe.injective.eq_iff, smul_eq_mul]
              rfl
            rw [e3]
            exact (BlockAveraging.norm_submatrix_le _ _ fe.toEmbedding).trans hnear
          obtain ⟨Cb, hCb⟩ := pow_bounded_elliptic hb2 hg2 (htr ε hε0 hεε₀ _ _ hb2 hg2 hnear2)
          refine ⟨Cb, fun k => ?_⟩
          have hbk : b ^ k = ((b.submatrix fe fe) ^ k).submatrix fe.symm fe.symm := by
            rw [submatrix_pow_equiv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
          rw [hbk]
          exact (BlockAveraging.norm_submatrix_le _ _ fe.symm.toEmbedding).trans (hCb k)
        · exact EigenPerturbation.pow_bounded_of_simple hνi hνr hνd (hlam i₀) (K + K ^ 2)
      set c2 := (Fintype.card {j // ¬p j} : ℝ) * B * K ^ 2 with hc2
      have hc20 : 0 ≤ c2 := by positivity
      filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1, hbdd,
        Ioo_mem_nhdsGT (show 0 < |s i₁| / (Fintype.card {j // p j} * c2 + 1) by positivity)]
        with ε ⟨hε0, hε1'⟩ ⟨_, hεe⟩ hbε ⟨_, hεd⟩ Pb Qb Rb Sb Y heq hY hYn hQn hPn
      have hM' := hform ε hε0 hεe.le 1
      rw [heq] at hM'
      have hb := riccati_form hY hM'
      set b := Pb + Qb * Y with hbdef
      set D2 : Matrix {j // ¬p j} {j // ¬p j} ℂ :=
        diagonal fun z => ((1 * s (e (Sum.inr z)) : ℝ) : ℂ) with hD2
      have hE : ∀ a c, ‖(Yᴴ * D2 * Y) a c‖ ≤ c2 * ε := by
        intro a c
        have h1 : ‖(Yᴴ * D2 * Y) a c‖ ≤ Fintype.card {j // ¬p j} * B * ‖Y‖ ^ 2 := by
          rw [Matrix.mul_apply]
          refine (norm_sum_le _ _).trans ?_
          have : ∀ z ∈ Finset.univ, ‖(Yᴴ * D2) a z * Y z c‖ ≤ B * ‖Y‖ ^ 2 := by
            intro z _
            rw [hD2, mul_diagonal, conjTranspose_apply, norm_mul, norm_mul, norm_star]
            have hz : ‖((1 * s (e (Sum.inr z)) : ℝ) : ℂ)‖ ≤ B := by
              rw [Complex.norm_real, Real.norm_eq_abs, one_mul]; exact hsB _
            have h1 := LTI.entry_le_opNorm Y z a
            have h2 := LTI.entry_le_opNorm Y z c
            calc ‖Y z a‖ * ‖((1 * s (e (Sum.inr z)) : ℝ) : ℂ)‖ * ‖Y z c‖ ≤ ‖Y‖ * B * ‖Y‖ := by
                  gcongr
              _ = B * ‖Y‖ ^ 2 := by ring
          refine (Finset.sum_le_sum this).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring_nf; exact le_rfl
        refine h1.trans ?_
        have h2 : ‖Y‖ ^ 2 ≤ K ^ 2 * ε := by
          have := pow_le_pow_left₀ (norm_nonneg _) hYn 2
          nlinarith [mul_pos hε0 hε0]
        calc (Fintype.card {j // ¬p j} : ℝ) * B * ‖Y‖ ^ 2 ≤
            (Fintype.card {j // ¬p j} : ℝ) * B * (K ^ 2 * ε) := by gcongr
          _ = c2 * ε := by rw [hc2]; ring
      have hg : ((diagonal fun w => ((1 * s (e (Sum.inl w)) : ℝ) : ℂ)) + Yᴴ * D2 * Y).det ≠ 0 := by
        refine EigenPerturbation.det_diagonal_add_ne_zero (m := |s i₁|) (fun w => ?_) hE ?_
        · rw [Complex.norm_real, Real.norm_eq_abs, one_mul]; exact hi₁ _ (Finset.mem_univ _)
        · rw [lt_div_iff₀ (by positivity)] at hεd
          nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card {j // p j}) : (0 : ℝ) ≤ _) hc20]
      have hnear : ‖b - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))‖ ≤
          (K + K ^ 2) * ε ^ 2 := by
        have e3 : b - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) =
            (Pb - lam i₀ • (1 + (ε : ℂ) • N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) + Qb * Y := by
          rw [hbdef]; abel
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖Qb * Y‖ ≤ K ^ 2 * ε ^ 2 := by
          refine (linfty_opNorm_mul _ _).trans ?_
          calc ‖Qb‖ * ‖Y‖ ≤ (K * ε) * (K * ε) :=
                mul_le_mul hQn hYn (norm_nonneg _) (by positivity)
            _ = K ^ 2 * ε ^ 2 := by ring
        linarith [show (K + K ^ 2) * ε ^ 2 = K * ε ^ 2 + K ^ 2 * ε ^ 2 by ring]
      obtain ⟨Cb, hCb⟩ := hbε b _ hb hg hnear
      exact ⟨Cb, fun k v => (linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hCb k) (norm_nonneg _))⟩
  have hηK : 0 < η / (K + 1) := by positivity
  filter_upwards [hev, hbnd, Ioo_mem_nhdsGT hηK] with ε hdata hbε ⟨hε0, hεη⟩
  obtain ⟨Pb, Qb, Rb, Sb, Y, heq, hY, hYn, hQn, hPn⟩ := hdata
  obtain ⟨Kb, hKb⟩ := hbε Pb Qb Rb Sb Y heq hY hYn hQn hPn
  have hYη : ‖Y‖ ≤ η := by
    rw [lt_div_iff₀ (by positivity)] at hεη
    nlinarith
  obtain ⟨g, hg, K', hK'⟩ := graph_near_single e heq hY hKb ⟨i₀, rfl⟩
  exact ⟨g, hg.trans hYη, K', hK'⟩

/-- **Bounded powers from bounded orbits near a basis.** If every basis vector `e_i` is within
`η = 1/(2(|ι| + 1))` of a vector `g_i` whose orbit `M^k g_i` is bounded, the powers of `M` are
bounded: the `g_i` span (`‖Ψ − I‖ ≤ 1/2`). -/
@[tmio T, powerlib_foundation] theorem pow_bounded_of_near_basis {M : Matrix ι ι ℂ}
    (h : ∀ i, ∃ g : ι → ℂ, ‖g - Pi.single i 1‖ ≤ 1 / (2 * (Fintype.card ι + 1)) ∧
      ∃ K, ∀ k : ℕ, ‖(M ^ k) *ᵥ g‖ ≤ K) :
    ∃ K, ∀ (k : ℕ) (v : ι → ℂ), ‖(M ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  set η : ℝ := 1 / (2 * (Fintype.card ι + 1)) with hη
  have hη0 : 0 < η := by positivity
  choose g hg K hK using h
  set Ψ : Matrix ι ι ℂ := of fun i j => g j i with hΨ
  have hΨv : ∀ x, Ψ *ᵥ x = ∑ j, x j • g j := by
    intro x; funext i
    simp [hΨ, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hsmall : ∀ x, ‖x‖ ≤ 2 * ‖Ψ *ᵥ x‖ := by
    intro x
    have h1 : Ψ *ᵥ x - x = ∑ j, x j • (g j - Pi.single j 1) := by
      funext i
      simp [hΨv, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    have h2 : ‖Ψ *ᵥ x - x‖ ≤ Fintype.card ι * η * ‖x‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖x j • (g j - Pi.single j 1)‖ ≤ ∑ _j : ι, η * ‖x‖ :=
            Finset.sum_le_sum fun j _ => by
              rw [norm_smul, mul_comm]
              exact mul_le_mul (hg j) (norm_le_pi_norm x j) (norm_nonneg _) hη0.le
        _ = Fintype.card ι * η * ‖x‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h3 : (Fintype.card ι : ℝ) * η ≤ 1 / 2 := by
      rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h4 : ‖x‖ ≤ ‖Ψ *ᵥ x‖ + ‖Ψ *ᵥ x - x‖ := by
      have := norm_sub_le (Ψ *ᵥ x) (Ψ *ᵥ x - x)
      rwa [sub_sub_cancel] at this
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_right h3 (norm_nonneg x)]
  have hinj : Function.Injective Ψ.mulVec := by
    intro x y hxy
    have := hsmall (x - y)
    rw [mulVec_sub, hxy, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  refine ⟨2 * ∑ j, max (K j) 0, fun k v => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj v
  have hx := hsmall x
  rw [hΨv, mulVec_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(M ^ k) *ᵥ (x j • g j)‖ ≤ ∑ j, ‖x‖ * max (K j) 0 :=
        Finset.sum_le_sum fun j _ => by
          rw [mulVec_smul, norm_smul]
          exact mul_le_mul (norm_le_pi_norm x j) ((hK j k).trans (le_max_left _ _))
            (norm_nonneg _) (norm_nonneg _)
    _ = ‖x‖ * ∑ j, max (K j) 0 := by rw [Finset.mul_sum]
    _ ≤ 2 * ‖∑ j, x j • g j‖ * ∑ j, max (K j) 0 := by
        rw [← hΨv]
        exact mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun j _ => le_max_right _ _)
    _ = 2 * (∑ j, max (K j) 0) * ‖∑ j, x j • g j‖ := by ring

/-- **Strong stability from multiplier classes.** Let `‖M_ε − D(I + εN)‖ ≤ Cε²` with
`D = diag(λ)`, `|λ_i| = 1`, and let every `M_ε` preserve the real diagonal form
`diag(s)`, `s_i ≠ 0` (Krein signs). Group the indices into classes of equal `λ_i`. If every
class `W` is definite (`s_i s_j > 0` inside it), or a pair `{i, i'}` whose `2 × 2` block of `N`
has `Re((N_ii − N_i'i')² + 4N_ii'N_i'i) < 0` (an elliptic slow flow), or has a block `N_WW` with
`|W|` distinct purely imaginary eigenvalues (an indefinite group of any size with simple
slow-flow roots), the powers of `M_ε` are bounded for all small `ε > 0`. Each basis vector
`e_i` is approximated by a vector with bounded orbit (`pow_bounded_near_class`); these span
(`‖Ψ − I‖ ≤ 1/2`). -/
@[tmio T, powerlib_foundation] theorem classes_pow_bounded {lam : ι → ℂ} (hlam : ∀ i, ‖lam i‖ = 1)
    {s : ι → ℝ}
    (hs : ∀ i, s i ≠ 0) {N : Matrix ι ι ℂ} {M : ℝ → Matrix ι ι ℂ} {C ε1 : ℝ} (hε1 : 0 < ε1)
    (hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖M ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2)
    (hG : ∀ ε, 0 < ε → ε ≤ ε1 → (M ε)ᴴ * diagonal (fun i => (s i : ℂ)) * M ε =
      diagonal fun i => (s i : ℂ))
    (hcls : ∀ i, (∀ j, lam j = lam i → 0 < s i * s j) ∨ (∃ i', i' ≠ i ∧ lam i' = lam i ∧
      (∀ j, lam j = lam i → j = i ∨ j = i') ∧
      ((N i i - N i' i') ^ 2 + 4 * (N i i' * N i' i)).re < 0) ∨
      ∃ ν : {j // lam j = lam i} → ℂ, Function.Injective ν ∧ (∀ w, (ν w).re = 0) ∧
        ∀ w, (ν w • (1 : Matrix {j // lam j = lam i} {j // lam j = lam i} ℂ) -
          N.submatrix Subtype.val Subtype.val).det = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ K, ∀ (k : ℕ) (v : ι → ℂ), ‖(M ε ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  set η : ℝ := 1 / (2 * (Fintype.card ι + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i₀, ∃ g : ι → ℂ, ‖g - Pi.single i₀ 1‖ ≤ η ∧
      ∃ K, ∀ k : ℕ, ‖(M ε ^ k) *ᵥ g‖ ≤ K :=
    Filter.eventually_all.2 fun i₀ => pow_bounded_near_class hlam hs hε1 hM hG i₀ (hcls i₀) hη0
  filter_upwards [hall] with ε hε
  exact pow_bounded_of_near_basis hε

open scoped ComplexOrder in
/-- **The reflection argument.** If `M` preserves a nondegenerate form (`Mᴴ G M = G`,
`det G ≠ 0`) and has bounded powers, every eigenvalue lies on the unit circle: `|μ| ≤ 1` from the
orbit of the eigenvector, and `|μ| ≥ 1` because `vᴴ G x = μ̄^k vᴴ G M^k x` (the spectrum is
symmetric under `μ ↦ 1/μ̄`). -/
@[tmio T, powerlib_foundation] theorem norm_eq_one_of_pow_bounded {M G : Matrix ι ι ℂ}
    (hM : Mᴴ * G * M = G)
    (hG : G.det ≠ 0) {K : ℝ} (hK : ∀ (k : ℕ) (v : ι → ℂ), ‖(M ^ k) *ᵥ v‖ ≤ K * ‖v‖) {μ : ℂ}
    {v : ι → ℂ} (hv0 : v ≠ 0) (hv : M *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hle : ‖μ‖ ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K h
    have := hK k v
    rw [hpow, norm_smul, norm_pow] at this
    nlinarith
  have hK1 : 1 ≤ K := by
    have := hK 0 v
    rw [pow_zero, one_mulVec] at this
    nlinarith
  have hMk : ∀ k : ℕ, (M ^ k)ᴴ * G * M ^ k = G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (M ^ k * M)ᴴ * G * (M ^ k * M) = Mᴴ * ((M ^ k)ᴴ * G * M ^ k) * M := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [pow_succ, e, ih, hM]
  set u := Gᴴ *ᵥ v with hu
  have hGinj : Function.Injective Gᴴ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (by rw [det_conjTranspose]; exact star_ne_zero.2 hG)))
  have hu0 : u ≠ 0 := fun h0 => hv0 (hGinj (h0.trans (mulVec_zero _).symm))
  have hc : star v ⬝ᵥ (G *ᵥ u) = star u ⬝ᵥ u := by
    rw [dotProduct_mulVec, hu, star_mulVec, conjTranspose_conjTranspose]
  have hc0 : star v ⬝ᵥ (G *ᵥ u) ≠ 0 := by
    rw [hc]; exact fun h => hu0 (dotProduct_star_self_eq_zero.1 h)
  have hiter : ∀ k : ℕ, star v ⬝ᵥ (G *ᵥ u) =
      star (μ ^ k) * (star v ⬝ᵥ (G *ᵥ ((M ^ k) *ᵥ u))) := by
    intro k
    conv_lhs => rw [← hMk k]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hpow, star_smul,
      smul_dotProduct, smul_eq_mul]
  have hbound : ∀ k : ℕ, ‖star v ⬝ᵥ (G *ᵥ ((M ^ k) *ᵥ u))‖ ≤
      Fintype.card ι * (‖v‖ * (‖G‖ * (K * ‖u‖))) := by
    intro k
    refine (KreinStrongStability.norm_star_dotProduct_le _ _).trans ?_
    gcongr
    exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left (hK k u) (norm_nonneg _))
  have hge : 1 ≤ ‖μ‖ := by
    by_contra h
    push Not at h
    set B : ℝ := Fintype.card ι * (‖v‖ * (‖G‖ * (K * ‖u‖))) with hB
    have hB0 : 0 ≤ B := by
      have : 0 ≤ K := by linarith
      positivity
    have hcpos : 0 < ‖star v ⬝ᵥ (G *ᵥ u)‖ := norm_pos_iff.2 hc0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hcpos (by linarith : 0 < B + 1)) h
    have h2 : ‖star v ⬝ᵥ (G *ᵥ u)‖ ≤ ‖μ‖ ^ k * B := by
      rw [hiter k, norm_mul, norm_star, norm_pow]
      exact mul_le_mul_of_nonneg_left (hbound k) (by positivity)
    have h3 : ‖μ‖ ^ k * (B + 1) < ‖star v ⬝ᵥ (G *ᵥ u)‖ := by
      rwa [lt_div_iff₀ (by linarith)] at hk
    nlinarith [pow_nonneg (norm_nonneg μ) k]
  exact le_antisymm hle hge

/-- **The reflection of an eigenvalue.** If `M` preserves a nondegenerate form
(`Mᴴ G M = G`, `det G ≠ 0`) and `M v = μ v`, `v ≠ 0`, then `1/μ̄` is an eigenvalue of `M`:
`Mᴴ (G v) = μ⁻¹ G v`. -/
@[tmio T, powerlib_foundation] theorem eig_reflect {M G : Matrix ι ι ℂ} (hM : Mᴴ * G * M = G)
    (hG : G.det ≠ 0) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (h : M *ᵥ v = μ • v) :
    ∃ u : ι → ℂ, u ≠ 0 ∧ M *ᵥ u = (star μ)⁻¹ • u := by
  have hGinj : Function.Injective G.mulVec := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hG))
  have hGv : G *ᵥ v ≠ 0 := fun h0 => hv (hGinj (h0.trans (mulVec_zero _).symm))
  have h1 : μ • (Mᴴ *ᵥ (G *ᵥ v)) = G *ᵥ v := by
    calc μ • (Mᴴ *ᵥ (G *ᵥ v)) = Mᴴ *ᵥ (G *ᵥ (M *ᵥ v)) := by rw [h, mulVec_smul, mulVec_smul]
      _ = (Mᴴ * G * M) *ᵥ v := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = G *ᵥ v := by rw [hM]
  have hμ : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact hGv h1.symm
  have h2 : Mᴴ *ᵥ (G *ᵥ v) = μ⁻¹ • (G *ᵥ v) := by
    calc Mᴴ *ᵥ (G *ᵥ v) = μ⁻¹ • (μ • (Mᴴ *ᵥ (G *ᵥ v))) := by
          rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • (G *ᵥ v) := by rw [h1]
  have hd : (μ⁻¹ • (1 : Matrix ι ι ℂ) - Mᴴ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨G *ᵥ v, hGv, by
      rw [sub_mulVec, smul_mulVec, one_mulVec, h2, sub_self]⟩
  have e : μ⁻¹ • (1 : Matrix ι ι ℂ) - Mᴴ = ((star μ)⁻¹ • (1 : Matrix ι ι ℂ) - M)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_inv₀, star_star]
  rw [e, det_conjTranspose] at hd
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (star_eq_zero.1 hd)
  refine ⟨u, hu, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMu
  exact hMu.symm

/-- **A pair block with two separated eigenvalues has bounded powers.** Let
`M = [[P, Q], [R, S]]` (`P` of size `2`) preserve a nondegenerate form, with an invariant graph `Y`
(`R + S Y = Y (P + Q Y)`), and let `μ₁`, `μ₂` be eigenvalues of `M` with `Im μ₁ · Im μ₂ < 0` that
are not eigenvalues of `S − Y Q`, and whose reflections `1/μ̄ᵢ` (`eig_reflect`), when eigenvalues of
`M`, are `μ₁` or `μ₂`. Then `b = P + Q Y` has the eigenvalues `μ₁ ≠ μ₂`
(`CombinationAveraging.riccati_eig_cases`), both of modulus one (`1/μ̄ᵢ = μⱼ` with `j ≠ i` would
give `Im μ₁ · Im μ₂ ≥ 0`), and bounded powers (`pow_bounded_of_roots`). -/
@[tmio T, powerlib_foundation] theorem pair_block_bounded {Z : Type*} [Fintype Z] [DecidableEq Z]
    {Pb : Matrix (Fin 2) (Fin 2) ℂ} {Qb : Matrix (Fin 2) Z ℂ} {Rb : Matrix Z (Fin 2) ℂ}
    {Sb : Matrix Z Z ℂ} {Y : Matrix Z (Fin 2) ℂ} (hY : Rb + Sb * Y = Y * (Pb + Qb * Y))
    {G : Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ}
    (hM : (fromBlocks Pb Qb Rb Sb)ᴴ * G * fromBlocks Pb Qb Rb Sb = G) (hG : G.det ≠ 0)
    {μ₁ μ₂ : ℂ} (h1 : ∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = μ₁ • v)
    (h2 : ∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = μ₂ • v)
    (hS : ∀ ν, (∃ u : Z → ℂ, u ≠ 0 ∧ (Sb - Y * Qb) *ᵥ u = ν • u) → ν ≠ μ₁ ∧ ν ≠ μ₂)
    (hR : ∀ ν, (∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = ν • v) →
      (ν = (star μ₁)⁻¹ ∨ ν = (star μ₂)⁻¹) → ν = μ₁ ∨ ν = μ₂)
    (him : μ₁.im * μ₂.im < 0) :
    ∃ C, ∀ k : ℕ, ‖(Pb + Qb * Y) ^ k‖ ≤ C := by
  have hne : μ₁ ≠ μ₂ := by
    rintro rfl
    nlinarith [sq_nonneg μ₁.im]
  have hb : ∀ μ, (∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = μ • v) → (μ = μ₁ ∨ μ = μ₂) →
      ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ (Pb + Qb * Y) *ᵥ u = μ • u := by
    rintro μ ⟨v, hv, hMv⟩ hμ
    rcases CombinationAveraging.riccati_eig_cases hY hv hMv with h | h
    · exact h
    · rcases hμ with rfl | rfl
      · exact absurd rfl (hS _ h).1
      · exact absurd rfl (hS _ h).2
  obtain ⟨hs, hp⟩ := trace_det_of_eig_two hne (hb μ₁ h1 (Or.inl rfl)) (hb μ₂ h2 (Or.inr rfl))
  have hunit : ∀ μ μ', (∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = μ • v) →
      ((μ = μ₁ ∧ μ' = μ₂) ∨ (μ = μ₂ ∧ μ' = μ₁)) → ‖μ‖ = 1 := by
    rintro μ μ' ⟨v, hv, hMv⟩ hμ
    obtain ⟨u, hu, hMu⟩ := eig_reflect hM hG hv hMv
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rcases hμ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at him
    have hr : (star μ)⁻¹ = μ ∨ (star μ)⁻¹ = μ' := by
      rcases hμ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hR _ ⟨u, hu, hMu⟩ (Or.inl rfl)
      · exact (hR _ ⟨u, hu, hMu⟩ (Or.inr rfl)).symm
    have hinv : (star μ)⁻¹ = μ * ((Complex.normSq μ : ℝ) : ℂ)⁻¹ := by
      rw [inv_def, Complex.star_def, Complex.conj_conj, Complex.normSq_conj, Complex.ofReal_inv]
    have hn0 : 0 < Complex.normSq μ := Complex.normSq_pos.2 hμ0
    rcases hr with h | h
    · rw [hinv] at h
      have h' : ((Complex.normSq μ : ℝ) : ℂ)⁻¹ = 1 := by
        have := mul_left_cancel₀ hμ0 (h.trans (mul_one μ).symm)
        exact this
      have : Complex.normSq μ = 1 := by
        have := congrArg Complex.re h'
        simp at this
        exact this
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg μ]
    · exfalso
      rw [hinv] at h
      have him' : μ'.im = μ.im * (Complex.normSq μ)⁻¹ := by
        rw [← h]
        simp
      have : μ.im * μ'.im ≥ 0 := by rw [him']; nlinarith [inv_pos.2 hn0, sq_nonneg μ.im]
      rcases hμ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  exact pow_bounded_of_roots hne hs hp (hunit μ₁ μ₂ h1 (Or.inl ⟨rfl, rfl⟩))
    (hunit μ₂ μ₁ h2 (Or.inr ⟨rfl, rfl⟩))

end Classes

/-! ### Floquet level: diagonal modal coordinates -/

section Floquet

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In diagonal modal coordinates (`Q A₀ P = diag(jα)`, `P Q = I`, `Q P = I`) the frame is
`Q e^{tA₀} P = diag(e^{jα_i t})`. -/
@[tmio T, powerlib_foundation] theorem diag_modal_expS {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) (t : ℝ) :
    Q * (expS A0 t).map (algebraMap ℝ ℂ) * P =
      diagonal fun i => Complex.exp ((α i * t : ℝ) * I) := by
  rw [CombinationAveraging.map_expS_conj hPQ hQP, hA, ← diagonal_smul,
    CombinationAveraging.exp_diagonal_apply]
  congr 1
  funext i
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The entries of the modal average in diagonal modal coordinates:
`(Q (∫₀ᵀ e^{−sA₀} F e^{sA₀}) P)_ij = ∫₀ᵀ e^{j(α_j − α_i)s} (Q F(s) P)_ij ds`. -/
@[tmio T, powerlib_foundation] theorem diag_modal_average_apply {P : Matrix X ι ℂ}
    {Q : Matrix ι X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) (T : ℝ) (i j : ι) :
    (Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P) i j =
      ∫ s in (0 : ℝ)..T, Complex.exp (((α j - α i) * s : ℝ) * I) *
        (Q * (F s).map (algebraMap ℝ ℂ) * P) i j := by
  rw [CombinationAveraging.modal_integral_apply hPQ A0 hF]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [diag_modal_expS hPQ hQP hA, diag_modal_expS hPQ hQP hA, mul_diagonal, diagonal_mul,
    mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The monodromy in diagonal modal coordinates.** For `A₀ + εF(t) + ε²R_ε(t)` in diagonal
modal coordinates (`Q A₀ P = diag(jα)`, `P Q = Q P = I`) and the modal average
`N = Q (∫₀ᵀ e^{−sA₀} F e^{sA₀}) P`: `‖Q Φ_ε(T) P − diag(e^{jα_iT})(I + εN)‖ ≤ Cε²` for
`ε ∈ (0, min 1 ε₁]` (`CombinationAveraging.monodromy_exp_frame`). No Hamiltonian structure is
used. -/
@[tmio T, powerlib_foundation] theorem modal_monodromy_near {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ}
    (hT : 0 < T) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P) :
    ∃ C, ∀ ε, 0 < ε → ε ≤ min 1 ε1 →
      ‖Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) * P - (diagonal fun i => Complex.exp ((α i * T : ℝ) * I)) *
          (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2 := by
  obtain ⟨C0, hC0, hexp⟩ := CombinationAveraging.monodromy_exp_frame A0 hF hT hRc hRb
  set N0 := ∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s with hN0
  have hD : Q * (expS A0 T).map (algebraMap ℝ ℂ) * P =
      diagonal fun i => Complex.exp ((α i * T : ℝ) * I) := diag_modal_expS hPQ hQP hA T
  refine ⟨‖Q‖ * C0 * ‖P‖, fun ε hε hε' => ?_⟩
  set R2 := Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0 -
    expS A0 T * (1 + ε • N0) with hR2
  have hR2n : ‖R2‖ ≤ C0 * ε ^ 2 :=
    hexp ε hε (hε'.trans (min_le_left _ _)) (hε'.trans (min_le_right _ _))
  have hmap : ∀ A B : Matrix X X ℝ, (A + B).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := fun A B =>
    Matrix.map_add _ (map_add _) A B
  have e1 : Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0 =
      expS A0 T + ε • (expS A0 T * N0) + R2 := by
    rw [hR2, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; abel
  have hsm : (ε • (expS A0 T * N0)).map (algebraMap ℝ ℂ) =
      (ε : ℂ) • ((expS A0 T).map (algebraMap ℝ ℂ) * N0.map (algebraMap ℝ ℂ)) := by
    rw [← Matrix.map_mul]; ext i j; simp
  have e3 : Q * ((expS A0 T).map (algebraMap ℝ ℂ) * N0.map (algebraMap ℝ ℂ)) * P =
      (Q * (expS A0 T).map (algebraMap ℝ ℂ) * P) * N := by
    rw [hN]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
  have e4 : Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
      (algebraMap ℝ ℂ) * P - (diagonal fun i => Complex.exp ((α i * T : ℝ) * I)) *
        (1 + (ε : ℂ) • N) = Q * R2.map (algebraMap ℝ ℂ) * P := by
    rw [e1, hmap, hmap, hsm, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, e3, hD, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul]
    abel
  rw [e4]
  calc ‖Q * R2.map (algebraMap ℝ ℂ) * P‖ ≤ ‖Q‖ * ‖R2.map (algebraMap ℝ ℂ)‖ * ‖P‖ :=
        (linfty_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖Q‖ * (C0 * ε ^ 2) * ‖P‖ := by
        rw [LTI.norm_map_algebraMap]; gcongr
    _ = ‖Q‖ * C0 * ‖P‖ * ε ^ 2 := by ring

/-- **Floquet stability from multiplier classes.** Let `A_ε(t) = A₀ + εF(t) + ε²R_ε(t)` be
Hamiltonian for the real form `J` for every small `ε`, in diagonal modal coordinates
(`Q A₀ P = diag(jα)`, `P Q = I`, `Q P = I`) in which the Krein form is diagonal,
`Pᴴ (−jJ) P = diag(s)`, `s_i ≠ 0`. Group the indices by the unperturbed multipliers
`λ_i = e^{jα_i T}`. If every group `W` is definite (`s_i s_j > 0`), or a pair `{i, i'}` whose
block of the modal average `N = Q (∫₀ᵀ e^{−sA₀} F e^{sA₀}) P` has
`Re((N_ii − N_i'i')² + 4N_ii'N_i'i) < 0` (two distinct imaginary slow-flow roots), or has a block
`N_WW` with `|W|` distinct purely imaginary eigenvalues, then for all small `ε > 0` every Floquet
multiplier lies on the unit circle and the powers of the monodromy are bounded. The monodromy
estimate is `modal_monodromy_near`. -/
@[tmio T, powerlib_foundation] theorem floquet_classes_stable {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ}
    (hT : 0 < T) (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {J : Matrix X X ℝ}
    (hH : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, (A0 + ε • F t + ε ^ 2 • Rm ε t)ᵀ * J +
      J * (A0 + ε • F t + ε ^ 2 • Rm ε t) = 0)
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0)
    (hPGP : Pᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * P = diagonal fun i => (s i : ℂ))
    {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..T, expS A0 (-s) * F s * expS A0 s).map (algebraMap ℝ ℂ) * P)
    (hcls : ∀ i, (∀ j, Complex.exp ((α j * T : ℝ) * I) = Complex.exp ((α i * T : ℝ) * I) →
        0 < s i * s j) ∨
      (∃ i', i' ≠ i ∧ Complex.exp ((α i' * T : ℝ) * I) = Complex.exp ((α i * T : ℝ) * I) ∧
        (∀ j, Complex.exp ((α j * T : ℝ) * I) = Complex.exp ((α i * T : ℝ) * I) →
          j = i ∨ j = i') ∧
        ((N i i - N i' i') ^ 2 + 4 * (N i i' * N i' i)).re < 0) ∨
      ∃ ν : {j // Complex.exp ((α j * T : ℝ) * I) = Complex.exp ((α i * T : ℝ) * I)} → ℂ,
        Function.Injective ν ∧ (∀ w, (ν w).re = 0) ∧
        ∀ w, (ν w • (1 : Matrix {j // Complex.exp ((α j * T : ℝ) * I) =
          Complex.exp ((α i * T : ℝ) * I)} {j // Complex.exp ((α j * T : ℝ) * I) =
          Complex.exp ((α i * T : ℝ) * I)} ℂ) - N.submatrix Subtype.val Subtype.val).det = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (v : X → ℂ), ‖((Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  have hlamn : ∀ i, ‖Complex.exp ((α i * T : ℝ) * I)‖ = 1 := fun i =>
    Complex.norm_exp_ofReal_mul_I _
  have hε1' : 0 < min 1 ε1 := lt_min one_pos hε1
  obtain ⟨CM, hMexp⟩ := modal_monodromy_near hPQ hQP hA hF hT hRc hRb hN
  have hPQh : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPQ, conjTranspose_one]
  have hform : ∀ ε, 0 < ε → ε ≤ min 1 ε1 →
      (Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) * P)ᴴ * diagonal (fun i => (s i : ℂ)) *
      (Q * (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
        (algebraMap ℝ ℂ) * P) = diagonal fun i => (s i : ℂ) := by
    intro ε hε hε'
    have hRε := hRc ε hε (hε'.trans (min_le_right _ _))
    have hAc : Continuous fun t => A0 + ε • F t + ε ^ 2 • Rm ε t := by fun_prop
    have hΦG := KreinStrongStability.monodromy_preserves hAc
      (hH ε hε (hε'.trans (min_le_right _ _))) T
    set Φ := (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
      (algebraMap ℝ ℂ)
    set Gc := (-I) • J.map (algebraMap ℝ ℂ)
    rw [← hPGP]
    calc (Q * Φ * P)ᴴ * (Pᴴ * Gc * P) * (Q * Φ * P) =
        Pᴴ * (Φᴴ * ((Qᴴ * Pᴴ) * (Gc * ((P * Q) * (Φ * P))))) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * (Φᴴ * Gc * Φ) * P := by
          rw [hPQh, hPQ]; simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = _ := by rw [hΦG]
  have hev := classes_pow_bounded hlamn hs hε1' hMexp hform hcls
  have hdet : (diagonal fun i => (s i : ℂ)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hs i
  filter_upwards [hev, Ioo_mem_nhdsGT hε1'] with ε ⟨K, hK⟩ ⟨hε0, hεe⟩
  set Φ := (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
    (algebraMap ℝ ℂ) with hΦ
  have hPQv : ∀ v, P *ᵥ (Q *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hPQ, one_mulVec]
  have hpow : ∀ k : ℕ, Φ ^ k = P * (Q * Φ * P) ^ k * Q := by
    intro k
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  refine ⟨fun μ v hv0 hμ => ?_, ⟨‖P‖ * max K 0 * ‖Q‖, fun k v => ?_⟩⟩
  · refine norm_eq_one_of_pow_bounded (hform ε hε0 hεe.le) hdet hK (v := Q *ᵥ v)
      (fun h => hv0 (by rw [← hPQv v, h, mulVec_zero])) ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hPQv, hμ, mulVec_smul]
  · rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec]
    calc ‖P *ᵥ ((Q * Φ * P) ^ k *ᵥ (Q *ᵥ v))‖ ≤ ‖P‖ * ‖(Q * Φ * P) ^ k *ᵥ (Q *ᵥ v)‖ :=
          linfty_opNorm_mulVec _ _
      _ ≤ ‖P‖ * (max K 0 * ‖Q *ᵥ v‖) := by
          gcongr
          exact (hK k _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ ≤ ‖P‖ * (max K 0 * (‖Q‖ * ‖v‖)) := by
          gcongr
          exact linfty_opNorm_mulVec _ _
      _ = _ := by ring

/-- **Krein–Gel'fand–Lidskii with further modes.** `floquet_classes_stable` when every group of
equal unperturbed multipliers is definite (`λ_i = λ_j ⇒ s_i s_j > 0`): a colliding pair with equal
Krein signs and any further modes whose multipliers are simple, or collide with equal Krein
signs. For all small `ε > 0` every multiplier lies on the unit circle and the powers of the
monodromy are bounded, whatever the modulation `F`. -/
@[tmio T, powerlib_foundation] theorem krein_strong_stable_modes {P : Matrix X ι ℂ}
    {Q : Matrix ι X ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I)
    {F : ℝ → Matrix X X ℝ} (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ}
    (hT : 0 < T) (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {J : Matrix X X ℝ}
    (hH : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, (A0 + ε • F t + ε ^ 2 • Rm ε t)ᵀ * J +
      J * (A0 + ε • F t + ε ^ 2 • Rm ε t) = 0)
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0)
    (hPGP : Pᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * P = diagonal fun i => (s i : ℂ))
    (hdef : ∀ i j, Complex.exp ((α i * T : ℝ) * I) = Complex.exp ((α j * T : ℝ) * I) →
      0 < s i * s j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (v : X → ℂ), ‖((Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ :=
  floquet_classes_stable hPQ hQP hA hF hT hε1 hRc hRb hH hs hPGP rfl
    fun i => Or.inl fun j hj => hdef i j hj.symm

end Floquet

section Frames

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq X] in
/-- For a real form `J`, the Krein row of the conjugate vector is the conjugate Krein row:
`kreinLeft J r̄ = conj (kreinLeft J r)`. -/
@[tmio T, powerlib_foundation] theorem star_kreinLeft {J : Matrix X X ℂ}
    (hJr : J.map (starRingEnd ℂ) = J) (r : X → ℂ) :
    star (kreinLeft J r) = kreinLeft J (star r) := by
  have hJ' : ∀ i j, star (J i j) = J i j := fun i j => congrFun (congrFun hJr i) j
  rw [kreinLeft, kreinLeft, KreinStrongStability.kreinQ_star hJr, star_smul]
  congr 1
  · simp only [star_inv₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    congr 1
    ring
  · funext x
    simp only [Pi.star_apply, vecMul, dotProduct, star_sum, star_mul', star_star, hJ']

omit [DecidableEq X] [Fintype ι] in
/-- **The Krein form in a Krein-normalized frame.** If the rows of `Q` are the Krein rows of the
columns of `P` (`Q_i = kreinLeft J P_i`, `s_i = kreinQ J P_i ≠ 0`) and `Q P = I`, the Krein form
is diagonal in these coordinates: `Pᴴ (−jJ) P = diag(s)`. -/
@[tmio T, powerlib_foundation] theorem form_diagonal_of_rows {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hQP : Q * P = 1) {J : Matrix X X ℂ} (hrow : ∀ i, Q i = kreinLeft J (fun x => P x i))
    (hs : ∀ i, kreinQ J (fun x => P x i) ≠ 0) :
    Pᴴ * ((-I) • J) * P = diagonal fun i => (kreinQ J (fun x => P x i) : ℂ) := by
  ext i j
  rw [CombinationAveraging.mul_mul_apply_vec]
  have hPh : Pᴴ i = star (fun x => P x i) := by funext x; rfl
  have hvec : vecMul (star (fun x => P x i)) J =
      (I * (kreinQ J (fun x => P x i) : ℂ)) • Q i := by
    rw [hrow, kreinLeft, smul_smul, mul_inv_cancel₀ (mul_ne_zero I_ne_zero
      (by exact_mod_cast hs i)), one_smul]
  have hQP' : Q i ⬝ᵥ (fun x => P x j) = (1 : Matrix ι ι ℂ) i j := by
    rw [← Matrix.mul_apply', hQP]
  rw [hPh, smul_mulVec, dotProduct_smul, dotProduct_mulVec, hvec, smul_dotProduct, hQP',
    smul_eq_mul, smul_eq_mul, diagonal_apply, one_apply]
  split_ifs
  · linear_combination (-(kreinQ J (fun x => P x i) : ℂ)) * I_sq
  · simp

end Frames

section Detuned

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Floquet stability from multiplier classes, pump detuned.** `floquet_classes_stable` for the
system pumped at `ω + εa` (`BlockAveraging.physJ`), after the time scaling of
`CombinationDetuned.monodromy_detuned`: the modal average is that of
`A₀' − (a/ω) A₀c + Re{A₁ e^{jωs}}` over `T = 2π/ω`. The system must be Hamiltonian for `J` at
every pump frequency. -/
@[tmio T, powerlib_foundation] theorem detuned_classes_stable {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ)
    {ε1 CR : ℝ} (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) {J : Matrix X X ℝ}
    (hH : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ ω' t, (physJ A0c A0' A1 Rm ω' ε t)ᵀ * J +
      J * physJ A0c A0' A1 Rm ω' ε t = 0)
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0)
    (hPGP : Pᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * P = diagonal fun i => (s i : ℂ))
    {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS A0c (-s) *
      (A0' - (a / ω) • A0c + modReal A1 ω s) * expS A0c s).map (algebraMap ℝ ℂ) * P)
    (hcls : ∀ i, (∀ j, Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
        Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I) → 0 < s i * s j) ∨
      (∃ i', i' ≠ i ∧ Complex.exp ((α i' * (2 * Real.pi / ω) : ℝ) * I) =
          Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I) ∧
        (∀ j, Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
          Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I) → j = i ∨ j = i') ∧
        ((N i i - N i' i') ^ 2 + 4 * (N i i' * N i' i)).re < 0) ∨
      ∃ ν : {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
          Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I)} → ℂ,
        Function.Injective ν ∧ (∀ w, (ν w).re = 0) ∧
        ∀ w, (ν w • (1 : Matrix {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
          Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I)}
          {j // Complex.exp ((α j * (2 * Real.pi / ω) : ℝ) * I) =
          Complex.exp ((α i * (2 * Real.pi / ω) : ℝ) * I)} ℂ) -
          N.submatrix Subtype.val Subtype.val).det = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε)
          (2 * Real.pi / (ω + ε * a)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (v : X → ℂ), ‖((Periodic.monodromy (physJ A0c A0' A1 Rm (ω + ε * a) ε)
          (2 * Real.pi / (ω + ε * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  obtain ⟨ε2, C2, hε2, hpos, hRc', hRb'⟩ :=
    CombinationDetuned.detunedRem_bound A0c A0' A1 hω hε1 hRc hRb a
  have hH' : ∀ ε, 0 < ε → ε ≤ ε2 → ∀ t,
      (physJ A0c (A0' - (a / ω) • A0c) A1 (CombinationDetuned.detunedRem A0c A0' A1 Rm ω a) ω
        ε t)ᵀ * J + J * physJ A0c (A0' - (a / ω) • A0c) A1
          (CombinationDetuned.detunedRem A0c A0' A1 Rm ω a) ω ε t = 0 := by
    intro ε hε hε' t
    have hp : 0 < ω + ε * a := by linarith [(hpos ε hε hε').1]
    rw [← CombinationDetuned.physJ_detuned A0c A0' A1 Rm hω.ne' hp.ne' t, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      hH ε hε (hpos ε hε hε').2 (ω + ε * a) (ω / (ω + ε * a) * t), smul_zero]
  have hF : Continuous fun s => A0' - (a / ω) • A0c + modReal A1 ω s :=
    continuous_const.add (TwoToOne.continuous_modReal A1 ω)
  have h := floquet_classes_stable hPQ hQP hA hF (by positivity) hε2 hRc' hRb' hH' hs hPGP hN hcls
  filter_upwards [h, Ioo_mem_nhdsGT hε2] with ε hε ⟨h0, h1⟩
  have hp : 0 < ω + ε * a := by linarith [(hpos ε h0 h1.le).1]
  rw [CombinationDetuned.monodromy_detuned A0c A0' A1 Rm hω hp (hRc ε h0 (hpos ε h0 h1.le).2)]
  exact hε

/-- **Entries of the detuned modal average.** For the averaged matrix of
`F(s) = A₀' − (a/ω)A₀c + Re{A₁ e^{jωs}}` over `T = 2π/ω` in diagonal modal coordinates, and two
indices with `α_j' − α_j = nω`:
`N_jj' = T([n = 0](Q(A₀' − (a/ω)A₀c)P)_jj' + [n = −1](Q A₁ P)_jj'/2 + [n = 1](Q Ā₁ P)_jj'/2)`
(`diag_modal_average_apply`, `CombinationAveraging.avg_entry_single`). -/
@[tmio T, powerlib_foundation] theorem detuned_avg_apply {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) {ω : ℝ}
    (hω : 0 < ω) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (a : ℝ) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS A0c (-s) *
      (A0' - (a / ω) • A0c + modReal A1 ω s) * expS A0c s).map (algebraMap ℝ ℂ) * P)
    {j j' : ι} {n : ℤ} (hn : α j' - α j = n * ω) :
    N j j' = ((2 * Real.pi / ω : ℝ) : ℂ) *
      ((if n = 0 then (Q * (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) j j' else 0) +
        (if n + 1 = 0 then (Q * A1 * P) j j' / 2 else 0) +
        (if n - 1 = 0 then (Q * A1.map (starRingEnd ℂ) * P) j j' / 2 else 0)) := by
  have hF : Continuous fun s => A0' - (a / ω) • A0c + modReal A1 ω s :=
    continuous_const.add (TwoToOne.continuous_modReal A1 ω)
  have hT : ((2 * Real.pi / ω : ℝ) : ℂ) ≠ 0 := by
    have : 2 * Real.pi / ω ≠ 0 := by positivity
    exact_mod_cast this
  rw [← CombinationAveraging.avg_entry_single Q P _ A1 hω.ne' j j' n hn, ← mul_assoc,
    mul_inv_cancel₀ hT, one_mul, hN, diag_modal_average_apply hPQ hQP hA hF]

omit [DecidableEq X] [Fintype ι] in
/-- The diagonal of the detuned first-order term: `(Q(A₀' − (a/ω)A₀c)P)_jj = (Q A₀' P)_jj −
j(a/ω)α_j` in diagonal modal coordinates. -/
@[tmio T, powerlib_foundation] theorem detuned_diag_apply {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) (ω : ℝ)
    (A0' : Matrix X X ℝ) (a : ℝ) (j : ι) :
    (Q * (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) j j =
      (Q * A0'.map (algebraMap ℝ ℂ) * P) j j - ((a / ω * α j : ℝ) : ℂ) * I := by
  have e : (A0' - (a / ω) • A0c).map (algebraMap ℝ ℂ) =
      A0'.map (algebraMap ℝ ℂ) - ((a / ω : ℝ) : ℂ) • A0c.map (algebraMap ℝ ℂ) := by
    ext; simp
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hA, Matrix.sub_apply,
    Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
  push_cast
  ring

/-- **The slow-flow discriminant of a sum pair.** For an undamped detuned pump (`A₀' = 0`) and two
modal indices with `α_i − α_i' = ω` (a sum-type pair, e.g. `jΩ_l`, `−jΩ_m`), the `2 × 2` block of
the modal average `N` over `T = 2π/ω` has `(N_ii − N_i'i')² + 4N_ii'N_i'i = T² (c₁c₂ − a²)`,
`c₁ = (Q A₁ P)_ii'`, `c₂ = (Q Ā₁ P)_i'i` (`detuned_avg_apply`, `detuned_diag_apply`). -/
@[tmio T, powerlib_foundation] theorem detuned_pair_disc {P : Matrix X ι ℂ} {Q : Matrix ι X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {α : ι → ℝ}
    (hA : Q * A0c.map (algebraMap ℝ ℂ) * P = diagonal fun i => (α i : ℂ) * I) {ω : ℝ}
    (hω : 0 < ω) (A1 : Matrix X X ℂ) (a : ℝ) {N : Matrix ι ι ℂ}
    (hN : N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / ω, expS A0c (-s) *
      ((0 : Matrix X X ℝ) - (a / ω) • A0c + modReal A1 ω s) * expS A0c s).map
        (algebraMap ℝ ℂ) * P)
    {i i' : ι} (hα : α i - α i' = ω) :
    (N i i - N i' i') ^ 2 + 4 * (N i i' * N i' i) =
      ((2 * Real.pi / ω : ℝ) : ℂ) ^ 2 * ((Q * A1 * P) i i' *
        (Q * A1.map (starRingEnd ℂ) * P) i' i - (a : ℂ) ^ 2) := by
  have hdiag : ∀ j, (Q * ((0 : Matrix X X ℝ) - (a / ω) • A0c).map (algebraMap ℝ ℂ) * P) j j =
      -(((a / ω * α j : ℝ) : ℂ) * I) := fun j => by
    rw [detuned_diag_apply hA]; simp
  have hx : ((a / ω * α i : ℝ) : ℂ) - ((a / ω * α i' : ℝ) : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_sub, ← mul_sub, hα, div_mul_cancel₀ a hω.ne']
  have h1 : N i i = ((2 * Real.pi / ω : ℝ) : ℂ) * -(((a / ω * α i : ℝ) : ℂ) * I) := by
    rw [detuned_avg_apply hPQ hQP hA hω 0 A1 a hN (n := 0) (by simp), hdiag]; simp
  have h2 : N i' i' = ((2 * Real.pi / ω : ℝ) : ℂ) * -(((a / ω * α i' : ℝ) : ℂ) * I) := by
    rw [detuned_avg_apply hPQ hQP hA hω 0 A1 a hN (n := 0) (by simp), hdiag]; simp
  have h3 : N i i' = ((2 * Real.pi / ω : ℝ) : ℂ) * ((Q * A1 * P) i i' / 2) := by
    rw [detuned_avg_apply hPQ hQP hA hω 0 A1 a hN (n := -1) (by push_cast; linarith)]; simp
  have h4 : N i' i = ((2 * Real.pi / ω : ℝ) : ℂ) *
      ((Q * A1.map (starRingEnd ℂ) * P) i' i / 2) := by
    rw [detuned_avg_apply hPQ hQP hA hω 0 A1 a hN (n := 1) (by push_cast; linarith)]; simp
  rw [h1, h2, h3, h4]
  linear_combination (((2 * Real.pi / ω : ℝ) : ℂ) ^ 2 *
    (((a / ω * α i : ℝ) : ℂ) - ((a / ω * α i' : ℝ) : ℂ)) ^ 2) * I_sq +
    (-((2 * Real.pi / ω : ℝ) : ℂ) ^ 2 * (((a / ω * α i : ℝ) : ℂ) - ((a / ω * α i' : ℝ) : ℂ) +
      a)) * hx

end Detuned

/-! ### The paper's network -/

section Paper

open NetworkOscillator (stateMatrix modMatrix modeVec)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- The network form complexified: `(−Matrix.J n ℝ).map ↑ = −Matrix.J n ℂ` (`Matrix.map_J`). -/
@[tmio T, powerlib_foundation] theorem negJ_map :
    (-Matrix.J n ℝ).map (algebraMap ℝ ℂ) = -Matrix.J n ℂ := by
  rw [Matrix.map_neg _ (map_neg _), Matrix.map_J]

/-- **The modal frame of the undamped network.** For `L = Lᵀ` with a real orthonormal eigenbasis
`v_k`, `L v_k = Ω_k² v_k`, `Ω_k > 0`, the columns `r_k = [v_k; jΩ_k v_k]`, `r̄_k` and the Krein rows
`l_kᴴ = r_kᴴ J/(2jΩ_k)`, `l̄_kᴴ` give modal coordinates of `A₀ = stateMatrix L 0`:
`Q P = P Q = I`, `Q A₀ P = diag(jΩ, −jΩ)`, and the Krein form is `Pᴴ (−jJ) P = diag(2Ω, −2Ω)`
(`NetworkOscillator.kreinLeft_modeVec`, `form_diagonal_of_rows`). -/
@[tmio T, powerlib_foundation] theorem network_frame {L : Matrix n n ℝ} (hL : Lᵀ = L) {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ} (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) :
    ∃ P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ, P * Q = 1 ∧ Q * P = 1 ∧
      Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
        diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I) ∧
      Pᴴ * ((-I) • (-Matrix.J n ℝ).map (algebraMap ℝ ℂ)) * P =
        diagonal (fun i => ((Sum.elim (fun k => 2 * Ω k) (fun k => -(2 * Ω k)) i : ℝ) : ℂ)) ∧
      (∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k)) ∧
      (∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k))) ∧
      (∀ k, Q (Sum.inl k) = kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k))) ∧
      (∀ k, Q (Sum.inr k) = star (kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k)))) := by
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hJr := NetworkOscillator.negJ_map_conj (n := n)
  have hkl := fun k => NetworkOscillator.kreinLeft_modeVec hL (hvv k) (hLv k)
  have hll : ∀ k k', kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k)) ⬝ᵥ
      modeVec (Ω k') (v k') = if k = k' then 1 else 0 := by
    intro k k'
    rw [(hkl k (Ω k') (v k')).2.1, hv]
    split_ifs with h
    · subst h
      have : (Ω k : ℂ) ≠ 0 := by exact_mod_cast (hΩ k).ne'
      field_simp
      ring
    · simp
  have hlr : ∀ k k', kreinLeft (-Matrix.J n ℂ) (modeVec (Ω k) (v k)) ⬝ᵥ
      star (modeVec (Ω k') (v k')) = 0 := by
    intro k k'
    rw [(hkl k (Ω k') (v k')).2.2, hvr k', hv]
    split_ifs with h
    · subst h; simp
    · simp
  obtain ⟨col, hcol⟩ : ∃ col : n ⊕ n → n ⊕ n → ℂ,
      col = Sum.elim (fun k => modeVec (Ω k) (v k)) (fun k => star (modeVec (Ω k) (v k))) :=
    ⟨_, rfl⟩
  have hcl : ∀ k, col (Sum.inl k) = modeVec (Ω k) (v k) := fun k => by rw [hcol]; rfl
  have hcr : ∀ k, col (Sum.inr k) = star (modeVec (Ω k) (v k)) := fun k => by rw [hcol]; rfl
  have hQPc : ∀ i j, kreinLeft (-Matrix.J n ℂ) (col i) ⬝ᵥ col j =
      (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j := by
    intro i j
    rcases i with k | k <;> rcases j with k' | k'
    · rw [hcl, hcl, hll, one_apply]; simp
    · rw [hcl, hcr, hlr, one_apply_ne Sum.inl_ne_inr]
    · rw [hcr, hcl, ← star_kreinLeft hJr, star_dotProduct, dotProduct_comm, hlr, star_zero,
        one_apply_ne Sum.inr_ne_inl]
    · rw [hcr, hcr, ← star_kreinLeft hJr, star_dotProduct_star, dotProduct_comm, hll, one_apply]
      split_ifs with h1 h2 h2 <;> simp_all
  have hQP : (of fun i => kreinLeft (-Matrix.J n ℂ) (col i)) * (of fun x i => col i x) = 1 := by
    ext i j
    rw [Matrix.mul_apply']
    exact hQPc i j
  have hAc : ∀ j, (stateMatrix L 0).map (algebraMap ℝ ℂ) *ᵥ col j =
      (((Sum.elim Ω (fun k => -Ω k) j : ℝ) : ℂ) * I) • col j := by
    intro j
    rcases j with k | k
    · rw [hcl]
      exact NetworkOscillator.stateMatrix_mulVec_modeVec (hLv k)
    · rw [hcr, Modal.complexify_mulVec_star]
      rw [show (stateMatrix L 0).map (algebraMap ℝ ℂ) = Linear.complexify (stateMatrix L 0)
          from rfl,
        NetworkOscillator.stateMatrix_mulVec_modeVec (hLv k), star_smul]
      congr 1
      simp
  have hs : ∀ i, kreinQ (-Matrix.J n ℂ) (col i) =
      Sum.elim (fun k => 2 * Ω k) (fun k => -(2 * Ω k)) i := by
    intro i
    rcases i with k | k
    · rw [hcl, NetworkOscillator.kreinQ_modeVec _ (hvv k)]; rfl
    · rw [hcr, KreinStrongStability.kreinQ_star hJr, NetworkOscillator.kreinQ_modeVec _ (hvv k)]
      rfl
  refine ⟨of fun x i => col i x, of fun i => kreinLeft (-Matrix.J n ℂ) (col i),
    mul_eq_one_comm.1 hQP, hQP, ?_, ?_, fun k => by funext x; exact congrFun (hcl k) x,
    fun k => by funext x; exact congrFun (hcr k) x,
    fun k => by change kreinLeft _ (col (Sum.inl k)) = _; rw [hcl],
    fun k => by change kreinLeft _ (col (Sum.inr k)) = _; rw [hcr, star_kreinLeft hJr]⟩
  · ext i j
    rw [CombinationAveraging.mul_mul_apply_vec]
    change kreinLeft (-Matrix.J n ℂ) (col i) ⬝ᵥ
      ((stateMatrix L 0).map (algebraMap ℝ ℂ) *ᵥ col j) = _
    rw [hAc, dotProduct_smul, hQPc, smul_eq_mul, diagonal_apply, one_apply]
    split_ifs with h
    · subst h; ring
    · simp
  · rw [negJ_map, form_diagonal_of_rows hQP (fun i => rfl) (fun i => by
      change kreinQ (-Matrix.J n ℂ) (col i) ≠ 0
      rw [hs]
      rcases i with k | k
      · exact mul_ne_zero two_ne_zero (hΩ k).ne'
      · exact neg_ne_zero.2 (mul_ne_zero two_ne_zero (hΩ k).ne'))]
    congr 1
    funext i
    change ((kreinQ (-Matrix.J n ℂ) (col i) : ℝ) : ℂ) = _
    rw [hs]

/-- **The pumped network is Hamiltonian.** For `Lᵀ = L`, `Pᵀ = P` the matrix
`A₀ + ε Re{A₁ e^{jωt}}` of `φ̈ + (L + εP cos ωt)φ = 0` (`A₁ = modMatrix P`) satisfies
`Aᵀ J + J A = 0`, `J = −Matrix.J`, for every pump frequency `ω`, `ε` and `t`. -/
@[tmio T, powerlib_foundation] theorem network_hamiltonian {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm) (ω ε t : ℝ) :
    (physJ (stateMatrix L 0) 0 (modMatrix Pm) (fun _ _ => 0) ω ε t)ᵀ * -Matrix.J n ℝ +
      -Matrix.J n ℝ * physJ (stateMatrix L 0) 0 (modMatrix Pm) (fun _ _ => 0) ω ε t = 0 := by
  have hmod : modReal (modMatrix Pm) ω t = fromBlocks 0 0 (-modReal Pm ω t) 0 := by
    ext (i | i) (j | j) <;>
      simp [modReal, NetworkOscillator.modMatrix, NetworkOscillator.negJ_eq, fromBlocks_multiply,
        NormalForm.pumpRe]
    ring
  have hS : (modReal Pm ω t)ᵀ = modReal Pm ω t := by
    ext i j
    simp only [transpose_apply, modReal]
    rw [← transpose_apply Pm i j, hP]
  have hM : physJ (stateMatrix L 0) 0 (modMatrix Pm) (fun _ _ => 0) ω ε t =
      fromBlocks 0 1 (-(L + ε • modReal Pm ω t)) 0 := by
    rw [physJ, hmod, NetworkOscillator.stateMatrix_eq]
    simp [fromBlocks_smul, fromBlocks_add]
    abel
  have hK : (L + ε • modReal Pm ω t)ᵀ = L + ε • modReal Pm ω t := by
    rw [transpose_add, transpose_smul, hL, hS]
  rw [hM, NetworkOscillator.negJ_eq, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_add, transpose_neg, hK]
  simp

/-- Equal multipliers `e^{jxT} = e^{jyT}` iff `e^{j(x − y)T} = 1`. -/
@[tmio T, powerlib_foundation] theorem exp_eq_iff (T x y : ℝ) :
    Complex.exp ((x * T : ℝ) * I) = Complex.exp ((y * T : ℝ) * I) ↔
      Complex.exp (((x - y) * T : ℝ) * I) = 1 := by
  have h : Complex.exp ((x * T : ℝ) * I) =
      Complex.exp (((x - y) * T : ℝ) * I) * Complex.exp ((y * T : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h]
  constructor
  · intro h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans (one_mul _).symm)
  · intro h1
    rw [h1, one_mul]

/-- `e^{j(x + y)T} = e^{jxT} e^{jyT}`. -/
@[tmio T, powerlib_foundation] theorem exp_add_mul (T x y : ℝ) :
    Complex.exp (((x + y) * T : ℝ) * I) =
      Complex.exp ((x * T : ℝ) * I) * Complex.exp ((y * T : ℝ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **Paper Theorem 1, the converse direction (`cor:thm1`, (14), (30), (82)) at Floquet level.**
The undamped network `φ̈ + (L + εP cos ω_p t)φ = 0` (`Lᵀ = L` with a real orthonormal eigenbasis
`v_k`, `L v_k = Ω_k² v_k`, `Ω_k > 0`; `Pᵀ = P`) pumped along `ω_p = Ω_l + Ω_m + εa` outside the
tongue, `|a| > a_lm = |v_lᵀ P̄ v_m|/(2√(Ω_lΩ_m))`: for all small `ε > 0` every Floquet multiplier
lies on the unit circle and the powers of the monodromy are bounded. Non-resonance: no sum
`Ω_k + Ω_k'` other than `Ω_l + Ω_m` is a multiple of `ω = Ω_l + Ω_m` (`e^{j(Ω_k + Ω_k')T} ≠ 1`,
`T = 2π/ω`); difference-type coincidences `Ω_k − Ω_k' ∈ ωℤ` away from `l`, `m` are allowed. The sum
pair has opposite Krein signs; the slow flow on it has the two distinct imaginary roots
`±(j/2)√(a² − a_lm²)`, which keep the two multipliers near `e^{jΩ_lT}` on the unit circle
(`floquet_classes_stable`, elliptic case); every other group is Krein-definite. -/
@[tmio T, powerlib_foundation] theorem paper_thm1_stable {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) {l m : n} (hlm : l ≠ m)
    (hnr : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / (Ω l + Ω m)) : ℝ) * I) = 1 →
      (k = l ∧ k' = m) ∨ (k = m ∧ k' = l))
    {a : ℝ} (ha : ‖v l ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v m)‖ / (2 * √(Ω l * Ω m)) < |a|) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : n ⊕ n → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (Ω l + Ω m + ε * a) ε)
          (2 * Real.pi / (Ω l + Ω m + ε * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : n ⊕ n → ℂ), ‖((Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (Ω l + Ω m + ε * a) ε)
          (2 * Real.pi / (Ω l + Ω m + ε * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤
        K * ‖y‖ := by
  obtain ⟨P, Q, hPQ, hQP, hA, hG, hPl, hPr, hQl, hQr⟩ := network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hω0 : 0 < Ω l + Ω m := add_pos (hΩ l) (hΩ m)
  set T := 2 * Real.pi / (Ω l + Ω m) with hT
  obtain ⟨N, hN⟩ : ∃ N, N = Q * (∫ s in (0 : ℝ)..2 * Real.pi / (Ω l + Ω m),
      expS (stateMatrix L 0) (-s) * ((0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        (a / (Ω l + Ω m)) • stateMatrix L 0 + modReal (modMatrix Pm) (Ω l + Ω m) s) *
          expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P := ⟨_, rfl⟩
  -- the tongue condition
  set z := v l ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v m) with hz
  have hz' : v m ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v l) = z := by
    have hPt : (Pm.map (starRingEnd ℂ))ᵀ = Pm.map (starRingEnd ℂ) := by
      rw [← transpose_map, hP]
    rw [hz, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hPt]
  have hKa : ‖z‖ ^ 2 / (4 * Ω l * Ω m) < a ^ 2 := by
    have hsq : ‖z‖ ^ 2 / (4 * Ω l * Ω m) = (‖z‖ / (2 * √(Ω l * Ω m))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos (hΩ l) (hΩ m)).le]
      ring
    rw [hsq, ← sq_abs a]
    exact pow_lt_pow_left₀ ha (by positivity) two_ne_zero
  have hTpos : 0 < T := by positivity
  have hdisc : ∀ {i i' k k' : n}, (k = l ∧ k' = m) ∨ (k = m ∧ k' = l) →
      i = k → i' = k' →
      ((N (Sum.inl i) (Sum.inl i) - N (Sum.inr i') (Sum.inr i')) ^ 2 +
        4 * (N (Sum.inl i) (Sum.inr i') * N (Sum.inr i') (Sum.inl i))).re < 0 := by
    intro i i' k k' hkk hi hi'
    subst hi hi'
    have hα : Sum.elim Ω (fun k => -Ω k) (Sum.inl i) - Sum.elim Ω (fun k => -Ω k) (Sum.inr i') =
        Ω l + Ω m := by
      rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> ring
    rw [detuned_pair_disc hPQ hQP hA hω0 (modMatrix Pm) a hN hα,
      CombinationAveraging.sum_coeff_eq (modMatrix Pm) (hPl i) (hPr i') (hQl i) (hQr i'),
      (NetworkOscillator.sumK_modeVec hP (hvv i) (hvv i')).1]
    have hK : ‖v i ⬝ᵥ (Pm.map (starRingEnd ℂ) *ᵥ v i')‖ ^ 2 / (4 * Ω i * Ω i') =
        ‖z‖ ^ 2 / (4 * Ω l * Ω m) := by
      rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [hz']; ring
    rw [hK, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hE1 : Complex.exp (((Ω l + Ω m) * T : ℝ) * I) = 1 := by
    rw [show (Ω l + Ω m) * T = 2 * Real.pi by rw [hT]; field_simp]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hdl : ∀ k, Complex.exp (((Ω k - Ω l) * T : ℝ) * I) = 1 → k = l := by
    intro k h
    rcases hnr k m (by rw [show Ω k + Ω m = (Ω k - Ω l) + (Ω l + Ω m) by ring, exp_add_mul, h,
      hE1, one_mul]) with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · exact absurd h2.symm hlm
  have hdm : ∀ k, Complex.exp (((Ω k - Ω m) * T : ℝ) * I) = 1 → k = m := by
    intro k h
    rcases hnr k l (by rw [show Ω k + Ω l = (Ω k - Ω m) + (Ω l + Ω m) by ring, exp_add_mul, h,
      hE1, one_mul]) with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 hlm
    · exact h1
  have hsum : ∀ x y : ℝ, Complex.exp ((x * T : ℝ) * I) = Complex.exp ((-y * T : ℝ) * I) →
      Complex.exp (((x + y) * T : ℝ) * I) = 1 := by
    intro x y h
    have := (exp_eq_iff T x (-y)).1 h
    rwa [sub_neg_eq_add] at this
  have hpair : Complex.exp ((-Ω m * T : ℝ) * I) = Complex.exp ((Ω l * T : ℝ) * I) := by
    rw [exp_eq_iff, show -Ω m - Ω l = -(Ω l + Ω m) by ring, neg_mul, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, hE1, inv_one]
  have hpair' : Complex.exp ((-Ω l * T : ℝ) * I) = Complex.exp ((Ω m * T : ℝ) * I) := by
    rw [exp_eq_iff, show -Ω l - Ω m = -(Ω l + Ω m) by ring, neg_mul, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, hE1, inv_one]
  refine detuned_classes_stable hPQ hQP hA hω0 0 (modMatrix Pm) (fun _ _ => 0) one_pos
    (fun _ _ _ => continuous_const) (CR := 0) (fun _ _ _ _ => by simp) a
    (fun ε _ _ ω' t => network_hamiltonian hL hP ω' ε t) (fun i => ?_) hG hN (fun i => ?_)
  · rcases i with k | k
    · exact mul_ne_zero two_ne_zero (hΩ k).ne'
    · exact neg_ne_zero.2 (mul_ne_zero two_ne_zero (hΩ k).ne')
  rcases i with k | k
  · by_cases hkl : k = l
    · subst hkl
      right
      left
      refine ⟨Sum.inr m, Sum.inr_ne_inl, hpair, fun j hj => ?_, hdisc (Or.inl ⟨rfl, rfl⟩) rfl rfl⟩
      rcases j with k' | k'
      · exact Or.inl (by rw [hdl k' ((exp_eq_iff T _ _).1 hj)])
      · rcases hnr k k' (hsum _ _ hj.symm) with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr (by rw [h])
        · exact absurd h hlm
    · by_cases hkm : k = m
      · subst hkm
        right
        left
        refine ⟨Sum.inr l, Sum.inr_ne_inl, hpair', fun j hj => ?_,
          hdisc (Or.inr ⟨rfl, rfl⟩) rfl rfl⟩
        rcases j with k' | k'
        · exact Or.inl (by rw [hdm k' ((exp_eq_iff T _ _).1 hj)])
        · rcases hnr k k' (hsum _ _ hj.symm) with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h.symm hlm
          · exact Or.inr (by rw [h])
      · left
        intro j hj
        rcases j with k' | k'
        · exact mul_pos (mul_pos two_pos (hΩ k)) (mul_pos two_pos (hΩ k'))
        · rcases hnr k k' (hsum _ _ hj.symm) with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hkl
          · exact absurd h hkm
  · by_cases hkm : k = m
    · subst hkm
      right
      left
      refine ⟨Sum.inl l, Sum.inl_ne_inr, hpair.symm, fun j hj => ?_, ?_⟩
      · rcases j with k' | k'
        · rcases hnr k' k (hsum _ _ hj) with ⟨h, -⟩ | ⟨-, h⟩
          · exact Or.inr (by rw [h])
          · exact absurd h.symm hlm
        · have h := (exp_eq_iff T (-Ω k) (-Ω k')).1 hj.symm
          rw [show -Ω k - -Ω k' = Ω k' - Ω k by ring] at h
          exact Or.inl (by rw [hdm k' h])
      · have := hdisc (i := l) (i' := k) (Or.inl ⟨rfl, rfl⟩) rfl rfl
        convert this using 2
        ring
    · by_cases hkl : k = l
      · subst hkl
        right
        left
        refine ⟨Sum.inl m, Sum.inl_ne_inr, hpair'.symm, fun j hj => ?_, ?_⟩
        · rcases j with k' | k'
          · rcases hnr k' k (hsum _ _ hj) with ⟨-, h⟩ | ⟨h, -⟩
            · exact absurd h hlm
            · exact Or.inr (by rw [h])
          · have h := (exp_eq_iff T (-Ω k) (-Ω k')).1 hj.symm
            rw [show -Ω k - -Ω k' = Ω k' - Ω k by ring] at h
            exact Or.inl (by rw [hdl k' h])
        · have := hdisc (i := m) (i' := k) (Or.inr ⟨rfl, rfl⟩) rfl rfl
          convert this using 2
          ring
      · left
        intro j hj
        rcases j with k' | k'
        · rcases hnr k' k (hsum _ _ hj) with ⟨-, h⟩ | ⟨-, h⟩
          · exact absurd h hkm
          · exact absurd h hkl
        · change 0 < -(2 * Ω k) * -(2 * Ω k')
          nlinarith [hΩ k, hΩ k']

/-- **The undamped network away from sum resonances (paper §5, `prop:krein`, n nodes).** If no
sum `Ω_k + Ω_k'` (`k = k'` included) is a multiple of the pump frequency `ω`
(`e^{j(Ω_k + Ω_k')2π/ω} ≠ 1`), the undamped network pumped at `ω + εa` is strongly stable for all
small `ε > 0`, for every symmetric `P` and every offset `a`: all multipliers on the unit circle,
bounded powers. Difference-type coincidences, e.g. the difference resonance `ω = Ω_l − Ω_m`, are
Krein-definite (`s_k = 2Ω_k > 0`), so "差频不会共振" holds at Floquet level for the whole network
(`krein_strong_stable_modes`). -/
@[tmio T, powerlib_foundation] theorem paper_strong_stable {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) {ω : ℝ} (hω : 0 < ω)
    (hns : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / ω)) * I) ≠ 1) (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : n ⊕ n → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (ω + ε * a) ε)
          (2 * Real.pi / (ω + ε * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : n ⊕ n → ℂ), ‖((Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (ω + ε * a) ε)
          (2 * Real.pi / (ω + ε * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤ K * ‖y‖ := by
  obtain ⟨P, Q, hPQ, hQP, hA, hG, -, -, -, -⟩ := network_frame hL hΩ hv hvr hLv
  have hsum : ∀ x y : ℝ, Complex.exp ((x * (2 * Real.pi / ω) : ℝ) * I) =
      Complex.exp ((-y * (2 * Real.pi / ω) : ℝ) * I) →
      Complex.exp (((x + y) * (2 * Real.pi / ω) : ℝ) * I) = 1 := by
    intro x y h
    have := (exp_eq_iff _ x (-y)).1 h
    rwa [sub_neg_eq_add] at this
  have hns' : ∀ k k', Complex.exp (((Ω k + Ω k') * (2 * Real.pi / ω) : ℝ) * I) ≠ 1 := by
    intro k k'
    push_cast
    exact hns k k'
  refine detuned_classes_stable hPQ hQP hA hω 0 (modMatrix Pm) (fun _ _ => 0) one_pos
    (fun _ _ _ => continuous_const) (CR := 0) (fun _ _ _ _ => by simp) a
    (fun ε _ _ ω' t => network_hamiltonian hL hP ω' ε t) (fun i => ?_) hG rfl
    (fun i => Or.inl fun j hj => ?_)
  · rcases i with k | k
    · exact mul_ne_zero two_ne_zero (hΩ k).ne'
    · exact neg_ne_zero.2 (mul_ne_zero two_ne_zero (hΩ k).ne')
  rcases i with k | k <;> rcases j with k' | k'
  · exact mul_pos (mul_pos two_pos (hΩ k)) (mul_pos two_pos (hΩ k'))
  · exact absurd (hsum _ _ hj.symm) (hns' k k')
  · exact absurd (hsum _ _ hj) (hns' k' k)
  · change 0 < -(2 * Ω k) * -(2 * Ω k')
    nlinarith [hΩ k, hΩ k']

end Paper

end powerlib.ParametricResonance.KreinGroups
