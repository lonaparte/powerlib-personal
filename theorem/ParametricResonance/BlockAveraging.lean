import theorem.ParametricResonance.TwoToOneAveraging
import theorem.LTI.Discrete
import theorem.Linear.EigenMap

/-! # First-order averaging with a stable remainder: Floquet multipliers of `n`-state cores

The 2:1 criterion of the source rests on first-order averaging of the variational equation
`ẋ = (A₀ + ε Re{A₁ e^{jωt}}) x`. `TwoToOneAveraging` proves it for two states. Here the state has
a critical pair and an arbitrary stable remainder (the 3- to 6-state cores of droop, VSG, PSC,
dVOC and matching), a constant `O(ε)` perturbation (damping and detuning of a physical family)
and an `O(ε²)` time-periodic remainder (the second-order terms along a forced orbit): when the
slow flow of the pair is exponentially stable, every Floquet multiplier of the complete system is
inside the unit circle for all small `ε > 0`; when the slow flow has a positive real exponent
(the parametric resonance tongue), the complete system has a real multiplier below `−1`. Every
non-resonant term and every coupling through the stable block is kept.

Scope.
* States `Fin 2 ⊕ Y`: the critical pair `−εs ± j(ω/2 − εd)` in real modal form on `Fin 2`
  (`Transform.complexSymm (−εs) (ω/2 − εd)`), decoupled in `A₀` from a stable block `A_s` on
  `Y`; an arbitrary complex modulation `A₁`, a constant real `B` and a remainder `R_ε(t)` coupling
  all states (`fullN`: `A₀ + ε(Re{A₁ e^{jωt}} + B) + ε² R_ε(t)`, `TwoToOne.modReal`); `R_ε`
  continuous for each `ε ∈ (0, ε₁]` and `‖R_ε(t)‖ ≤ C_R` there (`B = 0`, `R_ε = 0` are the
  unperturbed cases). A constant real similarity brings every `A₀` with a simple non-real pair to
  this block form; it changes neither the Floquet multipliers nor the pump coefficient
  (`Element.pump_similar`, `BlockAveragingPhysical`).
* The stable block enters through the spectral radius `ρ(e^{TA_s}) < 1`, `T = 2π/ω` (`expS`):
  every eigenvalue of the one-period map of the stable modes lies inside the unit circle. The
  condition does not depend on the basis of the stable subspace; no norm of `e^{TA_s}` is
  assumed (`StableBlockNorm` shows a norm condition can fail in every real basis).
* The pump coefficient is `g = u A₁₁ r̄` (`Element.pump`, `TwoToOne.left`, `TwoToOne.right`) of
  the critical block of `A₁` only; only the rotation-commuting part `a I + b J` of `B₁₁` survives
  the average (`a + jb` = `shiftRe`, `shiftIm` of `B`, the first-order eigenvalue shift).
* The scaling `σ = εs`, `ω/2 − Ω = εd` is the distinguished limit of `TwoToOneAveraging`; the
  statements hold for all sufficiently small `ε > 0`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}`, `g_m = l_mᴴ A₁ r_m*`,
"一阶平均给出 …"), applied there to the cores of §3; [8, 9] of that report (Nayfeh–Mook,
Yakubovich–Starzhinskii).

Results.
* Spectral condition through odd powers: `exists_odd_pow_norm_lt_one` (Gelfand: `ρ(E) < 1` gives
  an odd `n` with `‖Eⁿ‖ < 1`), `block_pow_id11`, `block_pow_estimate` (the `n`-th power of the
  block monodromy has critical block `(−1)ⁿ(I + εnT M_slow) + O(ε²)` and stable block
  `Sⁿ = Eⁿ + O(ε)`), `odd_block_identity`, `Linear.mulVec_pow_of_eigen`, `Matrix.map_pow`;
  `block_stable_spec`, `block_unstable_spec` — the conclusions of `block_stable` and
  `block_unstable` under `ρ(E) < 1`; `spectralRadius_lt_one_of_norm` — the earlier norm
  condition is a special case; `mem_spectrum_of_det`, `det_eq_zero_of_mem_spectrum` — the real
  roots of `det(νI − Φ)` are the real eigenvalues of the complexified matrix.
* `cluster_stable` — the complex cluster estimate: for a Hurwitz `2 × 2` complex `S̄`, every
  eigenvalue `μ` of a block matrix `[[P, Q], [R, S]]` with `P = c(I + εT S̄) + O(ε²)` (`|c| = 1`),
  `Q, R = O(ε)` and a resolvent bound `‖w‖ ≤ K‖(μ − S)w‖` satisfies `|μ| < 1` for all small
  `ε > 0` (the pseudo-eigenvalue `ν = (μ − c)/(cεT)` of `S̄`: `det_norm_le`, `quad_lower` for
  complex coefficients, `norm_eps_mul_sub_one_lt`); it is shared with the combination resonances
  (`CombinationAveraging`, `c = e^{jα₁T}`).
* `block_stable` — eigenvalues of such block matrices with `M_slow` Hurwitz lie inside the unit
  circle: `cluster_stable` at `c = −1` with the resolvent bound `2/(1 − q)` of `‖S‖ ≤ q + O(ε)`
  (`Criteria.quadratic_roots_re_neg_iff`, `LTI.norm_map_algebraMap`);
  `entry_smul_one_add_le` (`‖(νI + TM)ᵢⱼ‖ ≤ ‖ν‖ + T‖M‖`, read by `BlockBoundary`).
* `block_unstable` — with `det M_slow < 0` there is a real eigenvalue below `−1` (Schur
  complement `schur_estimate`, `opNorm_le_of_mulVec` (any normed field), `inv_norm_le`,
  `near_one` (a matrix within `1/2` of `I`: inverse bounds, any normed field),
  `Averaging.det_add_sub_le`, intermediate values `exists_zero_of_mul_neg`, `continuous_det_sub`,
  `det_sub_same_sign`).
* `projJ`, `rot_conj`, `integral_rot_conj` — `R(−θ) B R(θ) = C + cos 2θ N + sin 2θ NJ`; over one
  period only the commuting part `C = projJ B = a I + b J` survives; `shiftRe`, `shiftIm`
  (`shiftRe_zero`, `shiftIm_zero`).
* Frame: `Ψ(t) = diag(R(ωt/2), e^{tA_s})` (`Psi`, `PsiInv`, `expS_mul_neg`, `psi_mul_inv`,
  `psi_period` (`Ψ(2π/ω) = diag(−I, e^{TA_s})`), `fromBlocks_neg_one_mul`,
  `hasDerivAt_expS`, `expS_comm`, `blkDiag`, `hasDerivAt_psi`) turns the system into the standard
  form `ż = ε(F_z(t) + εG_z(t)) z` (`Fz`, `Gz`, `psi_frame`); on `[0, T]` the transition matrix is
  `Ψ(t)` times that of the standard form frozen outside `[0, T]` (`clampT`, `Fzc`, `Gzc`, the
  continuity and bounds `continuous_psi`, `continuous_expS`, `continuous_psiInv`,
  `continuous_Fz`, `continuous_Fzc`, `continuous_Gzc`, `continuous_fullN`,
  `exists_bound_Fzc_uniform` (one bound over a compact set of `A₁`), `exists_bound_Fzc`,
  `exists_bound_psi`, `bound_Gzc`, `Gzc_zero`; `transition_fullN`, by `Periodic.transition_frame`).
* Average: the critical block of `(1/T)∫₀ᵀ F_z` is the slow-flow matrix
  `M_slow(s − a, d − b, g/2)` (`blk11`, `Fz_toBlocks₁₁`, `average_toBlocks₁₁`, `norm_average_le`;
  `blk12`, `blk21`: the off-diagonal blocks as continuous linear maps).
* `monodromy_blocks_of_frame` — for any continuous bounded standard form `ε(F + εG_ε)` whose frame
  maps the monodromy to `diag(−I, E)` times its own, the monodromy is `[[P, Q], [R, S]]` with
  `P = −(I + εT F̄₁₁) + O(ε²)`, `Q, R = O(ε)`, `S = E + O(ε)` (`Averaging.monodromy_expansion_pert`,
  `norm_submatrix_le`, `norm_toBlocks_le`, for matrices over any seminormed group), from
  `monodromy_blocks_of_frame_uniform` (one constant for an indexed family with common bounds and
  common `E`); `monodromy_blocks` — the instance for `fullN`, `E = e^{TA_s}`, from
  `monodromy_blocks_uniform` (one constant for all `A₁` in a compact set); `monodromy_fullB_frame` —
  without remainder the monodromy of `fullN s d ω A_s A₁ B 0 ε` is exactly `diag(−I, e^{TA_s})`
  times that of `ż = εF_z(t) z`, in blocks.
* `averagingN_stable`, `averagingN_unstable` — `s − a > 0`, `|g/2|² < (s − a)² + (d − b)²` give
  all Floquet multipliers inside the unit circle; `(s − a)² + (d − b)² < |g/2|²` gives Floquet
  instability, for every `O(ε²)` remainder; in the unscaled variables
  `ε|g_m| ≶ 2√(σ_m² + Δ_m²)`.

Corrections.
None: the first-order 2:1 criterion of §2.2 holds for the complete `n`-state systems whose
stable block has all one-period eigenvalues inside the unit circle, not only for the two-state
reduction, and an `O(ε²)` remainder does not change it.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockAveraging
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open Transform (rot J complexSymm)
open TwoToOne (modReal stdForm left right)

/-! ### A lower bound for a quadratic with roots in the right half plane -/

/-- If both roots of `ν² + aν + b` have positive real part, `|ν² + aν + b|` is bounded below on a
half plane `Re ν ≤ c`. -/
@[tmio T, powerlib_foundation] theorem quad_lower {a b : ℂ}
    (h : ∀ z : ℂ, z ^ 2 + a * z + b = 0 → 0 < z.re) :
    ∃ c > 0, ∀ ν : ℂ, ν.re ≤ c → c ^ 2 ≤ ‖ν ^ 2 + a * ν + b‖ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (a ^ 2 - 4 * b)
  have hr1 := h ((-a + z) / 2) (by linear_combination (-1 / 4 : ℂ) * hz)
  have hr2 := h ((-a - z) / 2) (by linear_combination (-1 / 4 : ℂ) * hz)
  set r1 := ((-a + z) / 2).re
  set r2 := ((-a - z) / 2).re
  refine ⟨min r1 r2 / 2, by positivity, fun ν hν => ?_⟩
  have hfac : ν ^ 2 + a * ν + b = (ν - (-a + z) / 2) * (ν - (-a - z) / 2) := by
    linear_combination (-1 / 4 : ℂ) * hz
  rw [hfac, norm_mul]
  have h1 : min r1 r2 / 2 ≤ ‖ν - (-a + z) / 2‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [sub_re, abs_sub_comm, abs_of_pos (by linarith [min_le_left r1 r2])]
    linarith [min_le_left r1 r2]
  have h2 : min r1 r2 / 2 ≤ ‖ν - (-a - z) / 2‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [sub_re, abs_sub_comm, abs_of_pos (by linarith [min_le_right r1 r2])]
    linarith [min_le_right r1 r2]
  rw [pow_two]
  exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

/-! ### A `2 × 2` determinant bound -/

@[tmio T, powerlib_foundation] theorem det_norm_le (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    {B : ℝ} (hB : ∀ i j, ‖M i j‖ ≤ B) : ‖M.det‖ * ‖v‖ ≤ 2 * B * ‖M *ᵥ v‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  set w := M *ᵥ v with hw
  have w0 : w 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
    simp [hw, mulVec, dotProduct, Fin.sum_univ_two]
  have w1 : w 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
    simp [hw, mulVec, dotProduct, Fin.sum_univ_two]
  have hw0 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
  have hw1 : ‖w 1‖ ≤ ‖w‖ := norm_le_pi_norm w 1
  have e0 : M.det * v 0 = M 1 1 * w 0 - M 0 1 * w 1 := by
    rw [det_fin_two, w0, w1]; ring
  have e1 : M.det * v 1 = M 0 0 * w 1 - M 1 0 * w 0 := by
    rw [det_fin_two, w0, w1]; ring
  rw [← norm_smul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
    rw [e0]
    calc ‖M 1 1 * w 0 - M 0 1 * w 1‖ ≤ ‖M 1 1‖ * ‖w 0‖ + ‖M 0 1‖ * ‖w 1‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ B * ‖w‖ + B * ‖w‖ := by
          gcongr <;> exact hB _ _
      _ = 2 * B * ‖w‖ := by ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    rw [e1]
    calc ‖M 0 0 * w 1 - M 1 0 * w 0‖ ≤ ‖M 0 0‖ * ‖w 1‖ + ‖M 1 0‖ * ‖w 0‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ B * ‖w‖ + B * ‖w‖ := by
          gcongr <;> exact hB _ _
      _ = 2 * B * ‖w‖ := by ring

/-! ### Block matrices near `diag(−(I + εT M), S)`: stability -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `|εν − 1| < 1` when `Re ν > c > 0`, `|ν| ≤ L` and `εL² ≤ c`. -/
@[tmio T, powerlib_foundation] theorem norm_eps_mul_sub_one_lt {ν : ℂ} {ε c L : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hre : c < ν.re) (hL : ‖ν‖ ≤ L) (hεL : ε * L ^ 2 ≤ c) :
    ‖(ε : ℂ) * ν - 1‖ < 1 := by
  have hνsq : ν.re ^ 2 + ν.im ^ 2 ≤ L ^ 2 := by
    have : ‖ν‖ ^ 2 = ν.re ^ 2 + ν.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← this]
    exact pow_le_pow_left₀ (norm_nonneg _) hL 2
  have hsq : ‖(ε : ℂ) * ν - 1‖ ^ 2 = (ε * ν.re - 1) ^ 2 + (ε * ν.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h : ‖(ε : ℂ) * ν - 1‖ ^ 2 < 1 := by
    rw [hsq]; nlinarith [mul_pos hε hc, sq_nonneg ε]
  by_contra h'
  rw [not_lt] at h'
  nlinarith [h', norm_nonneg ((ε : ℂ) * ν - 1)]

/-- Entry bound of `ν I + T M` (complexified real `M`, `T ≥ 0`): `‖(ν I + T M)ᵢⱼ‖ ≤ ‖ν‖ + T‖M‖`. -/
@[tmio T, powerlib_foundation] theorem entry_smul_one_add_le (ν : ℂ) {T : ℝ} (hT : 0 ≤ T)
    (Ms : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ‖(ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (T : ℂ) • Ms.map (algebraMap ℝ ℂ)) i j‖ ≤
      ‖ν‖ + T * ‖Ms‖ := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    have : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    nlinarith [norm_nonneg ν, norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT]
    simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using LTI.entry_le_opNorm Ms i j) hT

/-- Cluster stability: a block matrix `[[P, Q], [R, S]]` (complex, `S` on any `Z`) with
`P = c(I + εT M) + O(ε²)`, `|c| = 1`, `Q, R = O(ε)` and `M` Hurwitz (every root of
`det(ν − M)` has `Re ν < 0`) has no eigenvalue `μ` with `|μ| ≥ 1` at which `‖w‖ ≤ K ‖(μ − S) w‖`,
for all small `ε > 0`: the pseudo-eigenvalue `ν = (μ − c)/(cε)` of `T M` is bounded, a root of
`det(ν − T M)` up to `O(ε)` (`det_norm_le`), hence `Re ν < −c₀` (`quad_lower`) and
`|μ| = |1 + εν| < 1` (`norm_eps_mul_sub_one_lt`). With `c = −1` this is `block_stable`; with
`c = e^{jΩT}` it is the combination cluster of `CombinationAveraging`. -/
@[tmio T, powerlib_foundation] theorem cluster_stable {Z : Type*} [Fintype Z] [DecidableEq Z]
    {T : ℝ} (hT : 0 < T) {Sl : Matrix (Fin 2) (Fin 2) ℂ}
    (hSl : ∀ ν : ℂ, (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sl).det = 0 → ν.re < 0) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℂ, ‖c‖ = 1 → ∀ (P : Matrix (Fin 2) (Fin 2) ℂ)
      (Q : Matrix (Fin 2) Z ℂ) (R : Matrix Z (Fin 2) ℂ) (S : Matrix Z Z ℂ),
      ‖P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → fromBlocks P Q R S *ᵥ v = μ • v →
      (∀ w : Z → ℂ, ‖w‖ ≤ K * ‖(μ • (1 : Matrix Z Z ℂ) - S) *ᵥ w‖) → ‖μ‖ < 1 := by
  obtain ⟨c0, hc0, hquad⟩ := quad_lower (a := (T : ℂ) * Sl.trace)
    (b := (T : ℂ) ^ 2 * Sl.det) fun z hz => by
      have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      have h := hSl (-z / T) (by
        rw [det_fin_two]
        rw [trace_fin_two, det_fin_two] at hz
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        simp only [Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, zero_sub]
        field_simp
        linear_combination hz)
      rw [Complex.div_ofReal_re, neg_re, neg_div, neg_lt_zero] at h
      exact (div_pos_iff_of_pos_right hT).mp h
  obtain ⟨m, hm⟩ : ∃ m, m = ‖Sl‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ norm_nonneg _
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = C + K * C ^ 2 := ⟨_, rfl⟩
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = T * m + K2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (L + T * m) * K2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨ε0, hε0⟩ : ∃ ε0, ε0 = min 1 (min (c0 ^ 2 / (D + 1)) (c0 / (L ^ 2 + 1))) :=
    ⟨_, rfl⟩
  have hε0pos : 0 < ε0 := by
    rw [hε0]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε0pos] with ε ⟨hε, hεlt⟩
  rw [hε0] at hεlt
  have hε1 : ε ≤ 1 := (hεlt.trans_le (min_le_left _ _)).le
  have hεD : ε ≤ c0 ^ 2 / (D + 1) :=
    (hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hεL : ε ≤ c0 / (L ^ 2 + 1) :=
    (hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  clear hε0 hεlt
  intro c hc P Q R S hP hQ hR μ v hv heq hres
  obtain ⟨vc, hvc⟩ : ∃ vc : Fin 2 → ℂ, vc = v ∘ Sum.inl := ⟨_, rfl⟩
  obtain ⟨vs, hvs⟩ : ∃ vs : Z → ℂ, vs = v ∘ Sum.inr := ⟨_, rfl⟩
  rw [fromBlocks_mulVec] at heq
  have e1 : P *ᵥ vc + Q *ᵥ vs = μ • vc :=
    funext fun i => by have := congrFun heq (Sum.inl i); simpa [hvc, hvs] using this
  have e2 : R *ᵥ vc + S *ᵥ vs = μ • vs :=
    funext fun y => by have := congrFun heq (Sum.inr y); simpa [hvc, hvs] using this
  have hvsb : ‖vs‖ ≤ K * C * ε * ‖vc‖ := by
    have h1 : (μ • (1 : Matrix Z Z ℂ) - S) *ᵥ vs = R *ᵥ vc := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, ← e2]; abel
    refine (hres vs).trans ?_
    rw [h1, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((linfty_opNorm_mulVec _ _).trans ?_) hK
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  have hvc0 : vc ≠ 0 := by
    intro h
    apply hv
    have h0 : ‖vs‖ ≤ 0 := by rw [h, norm_zero, mul_zero] at hvsb; exact hvsb
    have hvs0 : vs = 0 := norm_le_zero_iff.mp h0
    funext x
    cases x with
    | inl i => simpa [hvc] using congrFun h i
    | inr y => simpa [hvs] using congrFun hvs0 y
  have hvcpos : 0 < ‖vc‖ := norm_pos_iff.mpr hvc0
  have hkey : ‖(μ - c) • vc - (c * ((ε * T : ℝ) : ℂ)) • (Sl *ᵥ vc)‖ ≤ K2 * ε ^ 2 * ‖vc‖ := by
    have key : (μ - c) • vc - (c * ((ε * T : ℝ) : ℂ)) • (Sl *ᵥ vc) =
        (P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)) *ᵥ vc + Q *ᵥ vs := by
      rw [sub_mulVec, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, sub_smul, ← e1]
      module
    rw [key]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(P - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)) *ᵥ vc‖ ≤ C * ε ^ 2 * ‖vc‖ :=
      (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    have h2 : ‖Q *ᵥ vs‖ ≤ C * ε * (K * C * ε * ‖vc‖) :=
      (linfty_opNorm_mulVec _ _).trans (mul_le_mul hQ hvsb (norm_nonneg _) (by positivity))
    rw [hK2]
    nlinarith [h1, h2]
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ, ν = (μ - c) / (c * ε) := ⟨_, rfl⟩
  have hc0' : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact one_ne_zero
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hνv : ‖ν • vc - (T : ℂ) • (Sl *ᵥ vc)‖ ≤ K2 * ε * ‖vc‖ := by
    have heq' : ν • vc - (T : ℂ) • (Sl *ᵥ vc) = (c * ε)⁻¹ •
        ((μ - c) • vc - (c * ((ε * T : ℝ) : ℂ)) • (Sl *ᵥ vc)) := by
      rw [smul_sub, smul_smul, smul_smul, hν]
      congr 2
      · field_simp
      · push_cast; field_simp
    rw [heq', norm_smul, norm_inv, norm_mul, hc, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε]
    nlinarith [hkey]
  have hMv : ‖(T : ℂ) • (Sl *ᵥ vc)‖ ≤ T * m * ‖vc‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((linfty_opNorm_mulVec _ _).trans (by rw [hm])) hT.le
  have hνL : ‖ν‖ ≤ L := by
    have h : ‖ν‖ * ‖vc‖ ≤ L * ‖vc‖ := by
      rw [← norm_smul]
      calc ‖ν • vc‖ = ‖(ν • vc - (T : ℂ) • (Sl *ᵥ vc)) + (T : ℂ) • (Sl *ᵥ vc)‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖ν • vc - (T : ℂ) • (Sl *ᵥ vc)‖ + ‖(T : ℂ) • (Sl *ᵥ vc)‖ := norm_add_le _ _
        _ ≤ K2 * ε * ‖vc‖ + T * m * ‖vc‖ := add_le_add hνv hMv
        _ ≤ K2 * 1 * ‖vc‖ + T * m * ‖vc‖ := by gcongr
        _ = L * ‖vc‖ := by rw [hL]; ring
    exact le_of_mul_le_mul_right h hvcpos
  have hdetM : ‖(ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (T : ℂ) • Sl).det‖ ≤ D * ε := by
    have h := det_norm_le (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (T : ℂ) • Sl) vc
      (B := L + T * m) (fun i j => by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          have : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
            rw [one_apply]; split_ifs <;> simp
          nlinarith [norm_nonneg ν, norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, hm]
          exact mul_le_mul_of_nonneg_left (LTI.entry_le_opNorm Sl i j) hT.le)
    rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at h
    have h' : ‖(ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (T : ℂ) • Sl).det‖ * ‖vc‖ ≤
        D * ε * ‖vc‖ := by
      refine h.trans ?_
      rw [hD]
      calc 2 * (L + T * m) * ‖ν • vc - (T : ℂ) • (Sl *ᵥ vc)‖ ≤
          2 * (L + T * m) * (K2 * ε * ‖vc‖) := by gcongr
        _ = 2 * (L + T * m) * K2 * ε * ‖vc‖ := by ring
    exact le_of_mul_le_mul_right h' hvcpos
  have hdetν : (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (T : ℂ) • Sl).det =
      (-ν) ^ 2 + (T : ℂ) * Sl.trace * (-ν) + (T : ℂ) ^ 2 * Sl.det := by
    rw [det_fin_two, trace_fin_two, det_fin_two]
    simp [one_apply]
    ring
  rw [hdetν] at hdetM
  have hνre : c0 < (-ν).re := by
    by_contra h
    rw [not_lt] at h
    have h1 := hquad (-ν) h
    have h2 : D * ε < c0 ^ 2 := by
      calc D * ε ≤ D * (c0 ^ 2 / (D + 1)) := by gcongr
        _ < c0 ^ 2 := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          have hc2 : 0 < c0 ^ 2 := by positivity
          linarith [hc2]
    linarith
  have hεL2 : ε * L ^ 2 ≤ c0 := by
    calc ε * L ^ 2 ≤ c0 / (L ^ 2 + 1) * L ^ 2 := by gcongr
      _ ≤ c0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [hc0]
  have hμeq : μ = c * -((ε : ℂ) * -ν - 1) := by
    rw [hν]; field_simp; ring
  have := norm_eps_mul_sub_one_lt hε hc0 hνre (by rwa [norm_neg]) hεL2
  rw [hμeq, norm_mul, hc, one_mul, norm_neg]
  exact this


/-- A block matrix `[[P, Q], [R, S]]` with `P = −(I + εT M) + O(ε²)`, `Q, R = O(ε)`,
`‖S‖ ≤ q + O(ε)`, `q < 1`, and `M` Hurwitz (`tr M < 0 < det M`) has every eigenvalue inside the
unit circle for all small `ε > 0` (`cluster_stable` with `c = −1`,
`Criteria.quadratic_roots_re_neg_iff`; `|μ| ≥ 1` gives `‖(μ − S) w‖ ≥ (1 − q)/2 ‖w‖`). -/
@[tmio T, powerlib_foundation] theorem block_stable {T : ℝ} (hT : 0 < T)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (htr : Ms.trace < 0) (hdet : 0 < Ms.det) {C q : ℝ}
    (hC : 0 ≤ C) (hq : q < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S‖ ≤ q + C * ε →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (fromBlocks P Q R S).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hq' : 0 < 1 - q := by linarith
  have hSl : ∀ ν : ℂ, (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Ms.map (algebraMap ℝ ℂ)).det = 0 →
      ν.re < 0 := fun ν hν =>
    (Criteria.quadratic_roots_re_neg_iff (-Ms.trace) Ms.det).2 ⟨by linarith, hdet⟩ ν (by
      rw [det_fin_two] at hν
      rw [trace_fin_two, det_fin_two Ms]
      simp at hν ⊢
      linear_combination hν)
  have h := cluster_stable (Z := Y) hT hSl hC (K := 2 / (1 - q)) (by positivity)
  filter_upwards [h, Ioo_mem_nhdsGT (show 0 < (1 - q) / (2 * (C + 1)) by positivity)] with ε hε
    ⟨hε0, hεq⟩
  intro P Q R S hP hQ hR hS μ v hv heq
  by_contra hμ
  rw [not_lt] at hμ
  have hCε : C * ε ≤ (1 - q) / 2 := by
    have h := mul_le_mul_of_nonneg_left hεq.le (by linarith : (0 : ℝ) ≤ C + 1)
    rw [mul_div_assoc', show (C + 1) * (1 - q) / (2 * (C + 1)) = (1 - q) / 2 by field_simp] at h
    nlinarith
  rw [fromBlocks_map] at heq
  refine absurd (hε (-1) (by simp) _ _ _ _ ?_ ?_ ?_ μ v hv heq fun w => ?_) (not_lt.2 hμ)
  · have hE : P.map (algebraMap ℝ ℂ) - (-1 : ℂ) • (1 + ((ε * T : ℝ) : ℂ) •
        Ms.map (algebraMap ℝ ℂ)) = (P + 1 + (ε * T) • Ms).map (algebraMap ℝ ℂ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.sub_apply]
      split_ifs <;> simp [smul_eq_mul]
      ring
    rw [hE, LTI.norm_map_algebraMap]
    exact hP
  · rw [LTI.norm_map_algebraMap]; exact hQ
  · rw [LTI.norm_map_algebraMap]; exact hR
  · have hSn : ‖S.map (algebraMap ℝ ℂ)‖ ≤ q + C * ε := by
      rw [LTI.norm_map_algebraMap]; exact hS
    have h1 : ‖μ‖ * ‖w‖ ≤ ‖(μ • (1 : Matrix Y Y ℂ) - S.map (algebraMap ℝ ℂ)) *ᵥ w‖ +
        (q + C * ε) * ‖w‖ := by
      rw [← norm_smul]
      calc ‖μ • w‖ = ‖(μ • (1 : Matrix Y Y ℂ) - S.map (algebraMap ℝ ℂ)) *ᵥ w +
            S.map (algebraMap ℝ ℂ) *ᵥ w‖ := by
            rw [sub_mulVec, smul_mulVec, one_mulVec, sub_add_cancel]
        _ ≤ ‖(μ • (1 : Matrix Y Y ℂ) - S.map (algebraMap ℝ ℂ)) *ᵥ w‖ +
            ‖S.map (algebraMap ℝ ℂ) *ᵥ w‖ := norm_add_le _ _
        _ ≤ _ := by
            gcongr
            exact (linfty_opNorm_mulVec _ _).trans
              (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right hμ (norm_nonneg w)
    have h3 := mul_le_mul_of_nonneg_right hCε (norm_nonneg w)
    rw [div_mul_eq_mul_div, le_div_iff₀ hq']
    linarith

/-! ### Block matrices: a real multiplier beyond `−1` -/

@[tmio T, powerlib_foundation] theorem opNorm_le_of_mulVec {m n 𝕜 : Type*} [Fintype m]
    [Fintype n] [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {A : Matrix m n 𝕜} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ v, ‖A *ᵥ v‖ ≤ K * ‖v‖) : ‖A‖ ≤ K := by
  rw [linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hK h

/-- A matrix within `1/2` of `I` is invertible (any normed field): `‖z‖ ≤ 2‖A z‖`, `A A⁻¹ = I`,
`A⁻¹ A = I`, `‖A⁻¹‖ ≤ 2` and `‖A⁻¹ − I‖ ≤ 2‖A − I‖`. -/
@[tmio T, powerlib_foundation] theorem near_one {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {A : Matrix ι ι 𝕜}
    (hA : ‖A - 1‖ ≤ 1 / 2) :
    (∀ z, ‖z‖ ≤ 2 * ‖A *ᵥ z‖) ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧ ‖A⁻¹‖ ≤ 2 ∧
      ‖A⁻¹ - 1‖ ≤ 2 * ‖A - 1‖ := by
  have hz : ∀ z, ‖z‖ ≤ 2 * ‖A *ᵥ z‖ := fun z => by
    have e : z = A *ᵥ z - (A - 1) *ᵥ z := by rw [sub_mulVec, one_mulVec]; abel
    have h1 : ‖(A - 1) *ᵥ z‖ ≤ ‖z‖ / 2 :=
      (linfty_opNorm_mulVec _ _).trans (by nlinarith [norm_nonneg z])
    have h2 := norm_sub_le (A *ᵥ z) ((A - 1) *ᵥ z)
    rw [← e] at h2
    linarith
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hz v
    rw [hAv, norm_zero, mul_zero] at this
    exact hv (norm_le_zero_iff.1 this)
  have h1 : A * A⁻¹ = 1 := mul_nonsing_inv A hdet
  have h2 : A⁻¹ * A = 1 := nonsing_inv_mul A hdet
  have hb : ‖A⁻¹‖ ≤ 2 := by
    refine opNorm_le_of_mulVec (by norm_num) fun v => ?_
    have := hz (A⁻¹ *ᵥ v)
    rwa [mulVec_mulVec, h1, one_mulVec] at this
  refine ⟨hz, h1, h2, hb, ?_⟩
  have e1 : A⁻¹ - 1 = -(A⁻¹ * (A - 1)) := by rw [Matrix.mul_sub, h2, Matrix.mul_one]; abel
  rw [e1, norm_neg]
  exact (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- `μ I − S` is invertible with `‖(μ I − S)⁻¹‖ ≤ 1/δ` when `‖S‖ + δ ≤ |μ|`. -/
@[tmio T, powerlib_foundation] theorem inv_norm_le {S : Matrix Y Y ℝ} {μ δ : ℝ} (hδ : 0 < δ)
    (h : ‖S‖ + δ ≤ |μ|) :
    IsUnit (μ • (1 : Matrix Y Y ℝ) - S).det ∧ ‖(μ • (1 : Matrix Y Y ℝ) - S)⁻¹‖ ≤ 1 / δ := by
  have hlow : ∀ w : Y → ℝ, δ * ‖w‖ ≤ ‖(μ • (1 : Matrix Y Y ℝ) - S) *ᵥ w‖ := by
    intro w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 : ‖S *ᵥ w‖ ≤ ‖S‖ * ‖w‖ := linfty_opNorm_mulVec _ _
    have h2 : ‖μ • w‖ - ‖S *ᵥ w‖ ≤ ‖μ • w - S *ᵥ w‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    nlinarith [norm_nonneg w]
  have hdet : IsUnit (μ • (1 : Matrix Y Y ℝ) - S).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw, hw0⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    have := hlow w
    rw [hw0, norm_zero] at this
    have : ‖w‖ ≤ 0 := by nlinarith [norm_nonneg w]
    exact hw (norm_le_zero_iff.mp this)
  refine ⟨hdet, opNorm_le_of_mulVec (by positivity) fun u => ?_⟩
  have h := hlow ((μ • (1 : Matrix Y Y ℝ) - S)⁻¹ *ᵥ u)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
  linarith

@[tmio T, powerlib_foundation] theorem exists_zero_of_mul_neg {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hf : ContinuousOn f (Icc x y)) (h : f x * f y < 0) : ∃ z ∈ Icc x y, f z = 0 := by
  rcases lt_or_gt_of_ne (show f x ≠ 0 by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h)
    with hx | hx
  · have hy : 0 < f y := by
      by_contra hy; rw [not_lt] at hy; nlinarith
    exact intermediate_value_Icc hxy hf ⟨hx.le, hy.le⟩
  · have hy : f y < 0 := by
      by_contra hy; rw [not_lt] at hy; nlinarith
    exact intermediate_value_Icc' hxy hf ⟨hy.le, hx.le⟩

@[tmio T, powerlib_foundation] theorem continuous_det_sub {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Continuous fun μ : ℝ => (μ • (1 : Matrix n n ℝ) - M).det :=
  ((continuous_id.smul continuous_const).sub continuous_const).matrix_det

/-- `det(μ I − S) ≠ 0` on an interval of `μ` gives a constant sign there (intermediate values,
`exists_zero_of_mul_neg`). -/
@[tmio T, powerlib_foundation] theorem det_sub_same_sign {S : Matrix Y Y ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hne : ∀ z ∈ Icc x y, (z • (1 : Matrix Y Y ℝ) - S).det ≠ 0) :
    0 < (x • (1 : Matrix Y Y ℝ) - S).det * (y • (1 : Matrix Y Y ℝ) - S).det := by
  rcases lt_or_gt_of_ne (mul_ne_zero (hne x ⟨le_rfl, hxy⟩) (hne y ⟨hxy, le_rfl⟩)) with h | h
  · obtain ⟨z, hz, hz0⟩ := exists_zero_of_mul_neg hxy (continuous_det_sub S).continuousOn h
    exact absurd hz0 (hne z hz)
  · exact h

/-- The Schur complement of `μ I − [[P, Q], [R, S]]` at `μ = −1 − εa`: the determinant is
`det(μI − S) · ε² d` with `d` within `4αKε + 2K²ε²` of `a² − aT tr M + T² det M`. -/
@[tmio T, powerlib_foundation] theorem schur_estimate {T ε a C δ α : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {Ms P : Matrix (Fin 2) (Fin 2) ℝ} {Q : Matrix (Fin 2) Y ℝ} {R : Matrix Y (Fin 2) ℝ}
    {S : Matrix Y Y ℝ} (hP : ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2) (hQ : ‖Q‖ ≤ C * ε)
    (hR : ‖R‖ ≤ C * ε) (hS : ‖S‖ + δ ≤ |-1 - ε * a|) (hC : 0 ≤ C)
    (hα : ∀ i j, |(T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ α) :
    ∃ d, ((-1 - ε * a) • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - fromBlocks P Q R S).det =
        ((-1 - ε * a) • (1 : Matrix Y Y ℝ) - S).det * (ε ^ 2 * d) ∧
      |d - (a ^ 2 - a * T * Ms.trace + T ^ 2 * Ms.det)| ≤
        4 * α * ((C + C ^ 2 / δ) * ε) + 2 * ((C + C ^ 2 / δ) * ε) ^ 2 := by
  set μ := -1 - ε * a with hμ
  obtain ⟨hN, hNinv⟩ := inv_norm_le (S := S) (μ := μ) hδ hS
  set N := μ • (1 : Matrix Y Y ℝ) - S with hNdef
  let _ : Invertible N := Matrix.invertibleOfIsUnitDet N hN
  have hblk : μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - fromBlocks P Q R S =
      fromBlocks (μ • 1 - P) (-Q) (-R) N := by
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [hNdef, sub_eq_add_neg]
  set W := -(P + 1 + (ε * T) • Ms) - Q * N⁻¹ * R with hW
  have hZ : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P - -Q * ⅟N * -R =
      ε • ((T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + ε⁻¹ • W) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    have e : ε • ((T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + ε⁻¹ • W) =
        ε • (T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + W := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    rw [e, hW, hμ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_sub, smul_smul, sub_smul, neg_smul,
      one_smul]
    abel
  have hWn : ‖W‖ ≤ (C + C ^ 2 / δ) * ε ^ 2 := by
    rw [hW]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have h1 : ‖Q * N⁻¹ * R‖ ≤ C * ε * (1 / δ) * (C * ε) := by
      refine (linfty_opNorm_mul _ _).trans ?_
      refine mul_le_mul ((linfty_opNorm_mul _ _).trans (mul_le_mul hQ hNinv (norm_nonneg _)
        (by positivity))) hR (norm_nonneg _) (by positivity)
    have : C * ε * (1 / δ) * (C * ε) = C ^ 2 / δ * ε ^ 2 := by field_simp
    rw [this] at h1
    nlinarith [hP, h1]
  refine ⟨((T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + ε⁻¹ • W).det, ?_, ?_⟩
  · rw [hblk, det_fromBlocks₂₂, hZ, det_smul, Fintype.card_fin]
  · have hdetA : (T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        a ^ 2 - a * T * Ms.trace + T ^ 2 * Ms.det := by
      simp only [det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
      ring
    rw [← hdetA, ← Real.norm_eq_abs]
    refine Averaging.det_add_sub_le _ _ (fun i j => by rw [Real.norm_eq_abs]; exact hα i j)
      fun i j => ?_
    calc ‖(ε⁻¹ • W) i j‖ ≤ ‖ε⁻¹ • W‖ := LTI.entry_le_opNorm (ε⁻¹ • W) i j
      _ = ε⁻¹ * ‖W‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
      _ ≤ ε⁻¹ * ((C + C ^ 2 / δ) * ε ^ 2) := by gcongr
      _ = (C + C ^ 2 / δ) * ε := by field_simp

set_option maxHeartbeats 1000000 in
/-- A block matrix `[[P, Q], [R, S]]` with `P = −(I + εT M) + O(ε²)`, `Q, R = O(ε)`,
`‖S‖ ≤ q + O(ε)`, `q < 1`, and `det M < 0` has a real eigenvalue `μ < −1` for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem block_unstable {T : ℝ} (hT : 0 < T)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (hdet : Ms.det < 0) {C q : ℝ} (hC : 0 ≤ C) (hq : q < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S‖ ≤ q + C * ε →
      ∃ μ : ℝ, μ < -1 ∧ (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - fromBlocks P Q R
          S).det = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ‖Ms‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ norm_nonneg _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = |Ms.trace| := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := hτ ▸ abs_nonneg _
  have hdm : 0 < -(T ^ 2 * Ms.det) := by nlinarith [sq_pos_of_pos hT]
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = min 1 (-(T ^ 2 * Ms.det) / (2 * (1 + T * τ))) := ⟨_, rfl⟩
  have ha1pos : 0 < a1 := by rw [ha1]; exact lt_min one_pos (by positivity)
  have ha1le : a1 ≤ 1 := ha1 ▸ min_le_left _ _
  have ha1le' : a1 ≤ -(T ^ 2 * Ms.det) / (2 * (1 + T * τ)) := ha1 ▸ min_le_right _ _
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = 2 + 2 * T * τ - T ^ 2 * Ms.det := ⟨_, rfl⟩
  have htr : |Ms.trace| ≤ τ := hτ ▸ le_rfl
  have htr1 := neg_abs_le Ms.trace
  have htr2 := le_abs_self Ms.trace
  -- the sign of the reduced determinant `q(a) = a² − aT tr M + T² det M`
  have hq1 : a1 ^ 2 - a1 * T * Ms.trace + T ^ 2 * Ms.det ≤ T ^ 2 * Ms.det / 2 := by
    have h1 : a1 ^ 2 ≤ a1 := by nlinarith
    have h2 : -(a1 * T * Ms.trace) ≤ a1 * (T * τ) := by
      have : -(T * Ms.trace) ≤ T * τ := by nlinarith
      nlinarith
    have h3 : a1 * (1 + T * τ) ≤ -(T ^ 2 * Ms.det) / 2 := by
      have hpos : 0 < 1 + T * τ := by positivity
      calc a1 * (1 + T * τ) ≤ -(T ^ 2 * Ms.det) / (2 * (1 + T * τ)) * (1 + T * τ) := by gcongr
        _ = -(T ^ 2 * Ms.det) / 2 := by field_simp
    nlinarith
  have hq2 : 1 ≤ a2 ^ 2 - a2 * T * Ms.trace + T ^ 2 * Ms.det := by
    have h1 : a2 * T * Ms.trace ≤ a2 * (T * τ) := by
      have : T * Ms.trace ≤ T * τ := by nlinarith
      have : 0 ≤ a2 := by rw [ha2]; nlinarith [hdm, mul_nonneg hT.le hτ0]
      nlinarith
    have h2 : 2 + T * τ ≤ a2 - T * τ := by rw [ha2]; linarith
    have ha2' : 2 ≤ a2 := by rw [ha2]; nlinarith
    nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = min (-(T ^ 2 * Ms.det) / 2) 1 / 2 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; exact half_pos (lt_min (by linarith) one_pos)
  have hη1 : a1 ^ 2 - a1 * T * Ms.trace + T ^ 2 * Ms.det ≤ -(2 * η) := by
    have : 2 * η ≤ -(T ^ 2 * Ms.det) / 2 := by
      rw [hη]; linarith [min_le_left (-(T ^ 2 * Ms.det) / 2) 1]
    linarith
  have hη2 : 2 * η ≤ a2 ^ 2 - a2 * T * Ms.trace + T ^ 2 * Ms.det := by
    have : 2 * η ≤ 1 := by rw [hη]; linarith [min_le_right (-(T ^ 2 * Ms.det) / 2) 1]
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - q) / 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = C + C ^ 2 / δ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨α, hα⟩ : ∃ α, α = T * m + a2 := ⟨_, rfl⟩
  have ha20 : 0 ≤ a2 := by rw [ha2]; nlinarith [hdm, mul_nonneg hT.le hτ0]
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  obtain ⟨ε0, hε0⟩ : ∃ ε0, ε0 = min 1 (min ((1 - q) / (2 * (C + 1)))
      (η / (4 * α * K + 2 * K ^ 2 + 1))) := ⟨_, rfl⟩
  have hε0pos : 0 < ε0 := by
    have : 0 < 1 - q := by linarith
    rw [hε0]
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε0pos] with ε ⟨hε, hεlt⟩
  rw [hε0] at hεlt
  have hε1 : ε ≤ 1 := (hεlt.trans_le (min_le_left _ _)).le
  have hεq : ε ≤ (1 - q) / (2 * (C + 1)) :=
    (hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hεη : ε ≤ η / (4 * α * K + 2 * K ^ 2 + 1) :=
    (hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  clear hεlt hε0
  have hCε : C * ε ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hεq (by linarith : (0 : ℝ) ≤ C + 1)
    rw [mul_div_assoc', show (C + 1) * (1 - q) / (2 * (C + 1)) = (1 - q) / 2 by field_simp] at h
    rw [hδ]; linarith
  have herr : 4 * α * (K * ε) + 2 * (K * ε) ^ 2 < η := by
    have h1 : 4 * α * (K * ε) + 2 * (K * ε) ^ 2 ≤ (4 * α * K + 2 * K ^ 2) * ε := by
      have : (K * ε) ^ 2 ≤ K ^ 2 * ε := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_left hε.le hε1)
          (sq_nonneg K)
      linarith [this]
    have h2 : (4 * α * K + 2 * K ^ 2) * ε < η := by
      calc (4 * α * K + 2 * K ^ 2) * ε ≤ (4 * α * K + 2 * K ^ 2) *
            (η / (4 * α * K + 2 * K ^ 2 + 1)) := by gcongr
        _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith [hηpos]
    linarith
  intro P Q R S hP hQ hR hS
  have hSδ : ‖S‖ + δ ≤ 1 := by rw [hδ] at hCε ⊢; linarith
  have hentry : ∀ a, 0 ≤ a → a ≤ a2 → ∀ i j,
      |(T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ α := by
    intro a ha0 ha i j
    rw [hα]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hT, abs_of_nonneg ha0]
    have h1 : |Ms i j| ≤ m := by rw [hm]; simpa using LTI.entry_le_opNorm Ms i j
    have h2 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h3 := mul_le_mul_of_nonneg_left h1 hT.le
    have h4 := mul_le_mul_of_nonneg_left h2 ha0
    linarith only [h3, h4, ha]
  have habs : ∀ a, 0 ≤ a → ‖S‖ + δ ≤ |-1 - ε * a| := by
    intro a ha
    have h0 := mul_nonneg hε.le ha
    rw [abs_of_neg (by linarith only [h0])]
    linarith only [h0, hSδ]
  have ha2' : 2 ≤ a2 := by rw [ha2]; nlinarith [hdm, mul_nonneg hT.le hτ0]
  have ha12 : a1 ≤ a2 := by linarith only [ha1le, ha2']
  obtain ⟨d1, hd1, hd1b⟩ := schur_estimate (a := a1) hε hδpos hP hQ hR (habs a1 ha1pos.le) hC
    (hentry a1 ha1pos.le ha12)
  obtain ⟨d2, hd2, hd2b⟩ := schur_estimate (a := a2) hε hδpos hP hQ hR (habs a2 ha20) hC
    (hentry a2 ha20 le_rfl)
  rw [← hK] at hd1b hd2b
  have hd1neg : d1 < 0 := by
    have := (abs_le.mp (hd1b.trans herr.le)).2; linarith
  have hd2pos : 0 < d2 := by
    have := (abs_le.mp (hd2b.trans herr.le)).1; linarith
  have hμ12 : -1 - ε * a2 ≤ -1 - ε * a1 := by
    have := mul_le_mul_of_nonneg_left ha12 hε.le; linarith only [this]
  have hy1 : -1 - ε * a1 ≤ -1 := by have := mul_pos hε ha1pos; linarith only [this]
  have hsign := det_sub_same_sign (S := S) hμ12 fun z hz =>
    (inv_norm_le (S := S) (μ := z) hδpos
      (by rw [abs_of_neg (by linarith [hz.2])]; linarith [hz.2])).1.ne_zero
  set f := fun μ : ℝ => (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - fromBlocks P Q R S).det
    with hf
  have hneg : f (-1 - ε * a2) * f (-1 - ε * a1) < 0 := by
    simp only [hf]
    rw [hd1, hd2]
    have hε2 : 0 < ε ^ 2 := by positivity
    have : (((-1 - ε * a2) • (1 : Matrix Y Y ℝ) - S).det * (ε ^ 2 * d2)) *
        (((-1 - ε * a1) • (1 : Matrix Y Y ℝ) - S).det * (ε ^ 2 * d1)) =
        (((-1 - ε * a2) • (1 : Matrix Y Y ℝ) - S).det *
          ((-1 - ε * a1) • (1 : Matrix Y Y ℝ) - S).det) * ((ε ^ 2) ^ 2 * (d2 * d1)) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg hsign (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg hd2pos hd1neg))
  obtain ⟨z, hz, hz0⟩ := exists_zero_of_mul_neg hμ12 (continuous_det_sub _).continuousOn hneg
  exact ⟨z, by have := mul_pos hε ha1pos; linarith only [this, hz.2], hz0⟩

/-! ### The `n`-state model: a critical pair and a stable block -/

/-! ### Spectral condition on the stable block: odd powers -/

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem block_pow_id11 (A P X : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (s κ : ℝ) [Fintype Y] :
    A * P + B * R - (-s) • (1 + (κ + 1) • X) =
      (A - s • (1 + κ • X)) * P + s • ((1 + κ • X) * (P + 1 + X)) - s • (κ • (X * X)) +
        B * R := by
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_add, add_smul, one_smul, smul_smul, neg_smul]
  module

/-- Block estimates of the powers of a block matrix close to `diag(−(I + εT M), E)`:
`(M^k)₁₁ = (−1)^k(I + kεT M) + O(ε²)`, `(M^k)₁₂, (M^k)₂₁ = O(ε)`, `(M^k)₂₂ = E^k + O(ε)`. -/
@[tmio T, powerlib_foundation] theorem block_pow_estimate (T : ℝ) (Ms : Matrix (Fin 2) (Fin 2) ℝ)
    (E : Matrix Y Y ℝ) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ‖(fromBlocks P Q R S ^ k).toBlocks₁₁ - (-1 : ℝ) ^ k • (1 + ((k : ℝ) * (ε * T)) • Ms)‖ ≤
          c * ε ^ 2 ∧
        ‖(fromBlocks P Q R S ^ k).toBlocks₁₂‖ ≤ c * ε ∧
        ‖(fromBlocks P Q R S ^ k).toBlocks₂₁‖ ≤ c * ε ∧
        ‖(fromBlocks P Q R S ^ k).toBlocks₂₂ - E ^ k‖ ≤ c * ε := by
  set a := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ with ha
  set t := |T| * ‖Ms‖ with ht
  set e := ‖E‖ with he
  have ha0 : 0 ≤ a := norm_nonneg _
  have ht0 : 0 ≤ t := by positivity
  have he0 : 0 ≤ e := norm_nonneg _
  clear_value a t e
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun ε _ _ P Q R S _ _ _ _ => ?_⟩
    have h1 : (fromBlocks P Q R S) ^ 0 = fromBlocks 1 0 0 1 := by
      rw [pow_zero, fromBlocks_one]
    rw [h1, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂]
    simp
  | succ k ih =>
    obtain ⟨c, hc, hk⟩ := ih
    set dk := ‖E ^ k‖ with hdk
    have hdk0 : 0 ≤ dk := norm_nonneg _
    clear_value dk
    refine ⟨c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C + ((a + k * t) + c) * C +
        c * (e + C) + c * (a + t + C) + (dk + c) * C + c * C + c * (e + C) + dk * C,
        by positivity, fun ε hε hε1 P Q R S hP hQ hR hS => ?_⟩
    obtain ⟨h11, h12, h21, h22⟩ := hk ε hε hε1 P Q R S hP hQ hR hS
    set M := fromBlocks P Q R S with hM
    set A := (M ^ k).toBlocks₁₁
    set B := (M ^ k).toBlocks₁₂
    set Cc := (M ^ k).toBlocks₂₁
    set D := (M ^ k).toBlocks₂₂
    have hpow : M ^ (k + 1) = fromBlocks (A * P + B * R) (A * Q + B * S) (Cc * P + D * R)
        (Cc * Q + D * S) := by
      rw [pow_succ, ← fromBlocks_toBlocks (M ^ k), hM, fromBlocks_multiply]
    rw [hpow, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂]
    clear_value A B Cc D
    set X : Matrix (Fin 2) (Fin 2) ℝ := (ε * T) • Ms with hX
    have hXn : ‖X‖ ≤ ε * t := by
      rw [hX, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε, ht, mul_assoc]
    clear_value X
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hεt : ε * t ≤ t := by nlinarith
    have hCε : C * ε ≤ C := by nlinarith
    set Δ := P + 1 + X with hΔ
    clear_value Δ
    have hPn : ‖P‖ ≤ a + t + C := by
      have : P = Δ - 1 - X := by rw [hΔ]; abel
      rw [this]
      have h3 : ‖Δ - 1 - X‖ ≤ ‖Δ‖ + a + ‖X‖ := by
        have n1 := norm_sub_le (Δ - 1) X
        have n2 := norm_sub_le Δ (1 : Matrix (Fin 2) (Fin 2) ℝ)
        rw [← ha] at n2; linarith
      refine h3.trans ?_
      nlinarith [hP, hXn]
    have hSn : ‖S‖ ≤ e + C := by
      have : S = (S - E) + E := by abel
      rw [this]; exact (norm_add_le _ _).trans (by nlinarith [hS])
    set Yk : Matrix (Fin 2) (Fin 2) ℝ := 1 + ((k : ℝ) * (ε * T)) • Ms with hYk
    have hYkX : Yk = 1 + (k : ℝ) • X := by rw [hYk, hX, smul_smul]
    clear_value Yk
    have hYn : ‖Yk‖ ≤ a + k * t := by
      rw [hYkX]
      refine (norm_add_le _ _).trans (add_le_add ha.symm.le ?_)
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hXn.trans hεt) (Nat.cast_nonneg k)
    have hAn : ‖A‖ ≤ (a + k * t) + c := by
      have : A = (-1 : ℝ) ^ k • Yk + (A - (-1 : ℝ) ^ k • Yk) := by abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hYn
      · exact h11.trans (mul_le_of_le_one_right hc (by nlinarith))
    have hDn : ‖D‖ ≤ dk + c := by
      have : D = (D - E ^ k) + E ^ k := by abel
      rw [this]; exact (norm_add_le _ _).trans (by nlinarith [h22])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hid : A * P + B * R - (-1 : ℝ) ^ (k + 1) • (1 + (((k + 1 : ℕ) : ℝ) * (ε * T)) • Ms) =
          (A - (-1 : ℝ) ^ k • Yk) * P + (-1 : ℝ) ^ k • (Yk * Δ) -
            (-1 : ℝ) ^ k • ((k : ℝ) • (X * X)) + B * R := by
        have e : (-1 : ℝ) ^ (k + 1) • (1 + (((k + 1 : ℕ) : ℝ) * (ε * T)) • Ms) =
            (-((-1 : ℝ) ^ k)) • (1 + ((k : ℝ) + 1) • X) := by
          rw [pow_succ, mul_neg_one, hX, smul_smul]; push_cast; rfl
        rw [e, hYkX, hΔ]
        exact block_pow_id11 A P X B R _ _
      rw [hid]
      have e1 : ‖(A - (-1 : ℝ) ^ k • Yk) * P‖ ≤ c * ε ^ 2 * (a + t + C) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul h11 hPn (norm_nonneg _) (by positivity))
      have e2 : ‖(-1 : ℝ) ^ k • (Yk * Δ)‖ ≤ (a + k * t) * (C * ε ^ 2) := by
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact (Matrix.linfty_opNorm_mul _ _).trans
            (mul_le_mul hYn hP (norm_nonneg _) (by positivity))
      have e3 : ‖(-1 : ℝ) ^ k • ((k : ℝ) • (X * X))‖ ≤ k * (ε * t) ^ 2 := by
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg k)]
        refine mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mul _ _).trans ?_)
            (Nat.cast_nonneg k)
        rw [sq]; exact mul_le_mul hXn hXn (norm_nonneg _) (mul_nonneg hε.le ht0)
      have e4 : ‖B * R‖ ≤ c * ε * (C * ε) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul h12 hR (norm_nonneg _) (by positivity))
      have n1 := norm_add_le ((A - (-1 : ℝ) ^ k • Yk) * P + (-1 : ℝ) ^ k • (Yk * Δ) -
        (-1 : ℝ) ^ k • ((k : ℝ) • (X * X))) (B * R)
      have n2 := norm_sub_le ((A - (-1 : ℝ) ^ k • Yk) * P + (-1 : ℝ) ^ k • (Yk * Δ))
        ((-1 : ℝ) ^ k • ((k : ℝ) • (X * X)))
      have n3 := norm_add_le ((A - (-1 : ℝ) ^ k • Yk) * P) ((-1 : ℝ) ^ k • (Yk * Δ))
      have hsum : c * ε ^ 2 * (a + t + C) + (a + k * t) * (C * ε ^ 2) + k * (ε * t) ^ 2 +
          c * ε * (C * ε) = (c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C) * ε ^ 2 := by
        ring
      have hrest : 0 ≤ ((a + k * t) + c) * C + c * (e + C) + c * (a + t + C) + (dk + c) * C +
          c * C + c * (e + C) + dk * C := by positivity
      have hfin : (c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C) * ε ^ 2 ≤
          (c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C + ((a + k * t) + c) * C +
            c * (e + C) + c * (a + t + C) + (dk + c) * C + c * C + c * (e + C) + dk * C) *
              ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
      linarith
    · have e1 : ‖A * Q‖ ≤ ((a + k * t) + c) * (C * ε) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hAn hQ (norm_nonneg _) (by positivity))
      have e2 : ‖B * S‖ ≤ c * ε * (e + C) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul h12 hSn (norm_nonneg _) (by positivity))
      refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
      have : 0 ≤ c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C + c * (a + t + C) +
          (dk + c) * C + c * C + c * (e + C) + dk * C := by positivity
      rw [show ((a + k * t) + c) * (C * ε) + c * ε * (e + C) =
        (((a + k * t) + c) * C + c * (e + C)) * ε by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hε.le
    · have e1 : ‖Cc * P‖ ≤ c * ε * (a + t + C) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul h21 hPn (norm_nonneg _) (by positivity))
      have e2 : ‖D * R‖ ≤ (dk + c) * (C * ε) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hDn hR (norm_nonneg _) (by positivity))
      refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
      have : 0 ≤ c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C + ((a + k * t) + c) * C +
          c * (e + C) + c * C + c * (e + C) + dk * C := by positivity
      rw [show c * ε * (a + t + C) + (dk + c) * (C * ε) = (c * (a + t + C) + (dk + c) * C) * ε by
        ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hε.le
    · have hid : Cc * Q + D * S - E ^ (k + 1) = Cc * Q + (D - E ^ k) * S + E ^ k * (S - E) := by
        rw [pow_succ]; noncomm_ring
      rw [hid]
      have e1 : ‖Cc * Q‖ ≤ c * ε * (C * ε) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul h21 hQ (norm_nonneg _) (by positivity))
      have e2 : ‖(D - E ^ k) * S‖ ≤ c * ε * (e + C) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul h22 hSn (norm_nonneg _) (by positivity))
      have e3 : ‖E ^ k * (S - E)‖ ≤ dk * (C * ε) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hdk.symm.le hS (norm_nonneg _) hdk0)
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2))
        e3).trans ?_)
      have : 0 ≤ c * (a + t + C) + (a + k * t) * C + k * t ^ 2 + c * C + ((a + k * t) + c) * C +
          c * (e + C) + c * (a + t + C) + (dk + c) * C := by positivity
      have e4 : c * ε * (C * ε) ≤ c * C * ε := by
        rw [show c * ε * (C * ε) = c * C * ε * ε by ring]
        exact mul_le_of_le_one_right (by positivity) hε1
      calc c * ε * (C * ε) + c * ε * (e + C) + dk * (C * ε) ≤
            c * C * ε + c * ε * (e + C) + dk * (C * ε) := by linarith
        _ = (c * C + c * (e + C) + dk * C) * ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hε.le

/-- A spectral radius below one gives an odd contracting power. -/
@[tmio T, powerlib_foundation] theorem exists_odd_pow_norm_lt_one (E : Matrix Y Y ℝ)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) : ∃ m : ℕ, ‖E ^ (2 * m + 1)‖ < 1 := by
  obtain ⟨n, hn, hlt⟩ := LTI.exists_pow_norm_lt_one E hρ
  set q := ‖E ^ n‖ with hqd
  have hq0 : 0 ≤ q := norm_nonneg _
  have he0 : 0 ≤ ‖E‖ := norm_nonneg _
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖E‖ + 1) by positivity) hlt
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, lt_div_iff₀ (by positivity)] at hj
    linarith
  refine ⟨n * j, ?_⟩
  have e : E ^ (2 * (n * j) + 1) = (E ^ n) ^ (2 * j) * E := by
    rw [← pow_mul, pow_succ]; ring_nf
  rw [e]
  have h1 : ‖(E ^ n) ^ (2 * j)‖ ≤ q ^ (2 * j) := norm_pow_le' _ (by omega)
  have h2 : q ^ (2 * j) ≤ q ^ j := pow_le_pow_of_le_one hq0 hlt.le (by omega)
  have h3 : q ^ j * (‖E‖ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hj
  calc ‖(E ^ n) ^ (2 * j) * E‖ ≤ ‖(E ^ n) ^ (2 * j)‖ * ‖E‖ := norm_mul_le _ _
    _ ≤ q ^ j * ‖E‖ := mul_le_mul_of_nonneg_right (h1.trans h2) he0
    _ < 1 := by nlinarith [pow_nonneg hq0 j]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem odd_block_identity (P : Matrix (Fin 2) (Fin 2) ℝ)
    (Ms : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) (ε T : ℝ) :
    P + 1 + (ε * ((2 * m + 1 : ℕ) * T)) • Ms =
      P - (-1 : ℝ) ^ (2 * m + 1) • (1 + (((2 * m + 1 : ℕ) : ℝ) * (ε * T)) • Ms) := by
  rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_smul, sub_neg_eq_add, add_assoc]
  congr 2
  ring_nf

/-- A contracting norm bounds the spectral radius: `‖E‖ < 1 ⇒ ρ(E) < 1`. -/
@[tmio T, powerlib_foundation] theorem spectralRadius_lt_one_of_norm {Z : Type*} [Fintype Z]
    [DecidableEq Z] [Nonempty Z] (E : Matrix Z Z ℝ) (h : ‖E‖ < 1) :
    spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1 := by
  refine (spectralRadius_le_nnnorm _).trans_lt ?_
  have e : ‖E.map (algebraMap ℝ ℂ)‖₊ = ‖E‖₊ := NNReal.eq (LTI.norm_map_algebraMap E)
  rw [e]
  have h' : ‖E‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simpa using h
  exact_mod_cast h'

/-- `block_stable` with the spectral condition on the stable block: `S = E + O(ε)` with
`ρ(E) < 1` (instead of `‖S‖ ≤ q + O(ε)`, `q < 1`). The proof applies `block_stable` to an odd
power. -/
@[tmio T, powerlib_foundation] theorem block_stable_spec {T : ℝ} (hT : 0 < T)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (htr : Ms.trace < 0) (hdet : 0 < Ms.det) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (fromBlocks P Q R S).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨m, hm⟩ := exists_odd_pow_norm_lt_one E hρ
  obtain ⟨c, hc, hpow⟩ := block_pow_estimate T Ms E hC (2 * m + 1)
  have hTn : 0 < ((2 * m + 1 : ℕ) : ℝ) * T := by positivity
  have h := block_stable (Y := Y) hTn htr hdet hc hm
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS μ v hv heq
  obtain ⟨h11, h12, h21, h22⟩ := hpow ε hε0 hε1.le P Q R S hP hQ hR hS
  set Mk := fromBlocks P Q R S ^ (2 * m + 1) with hMk
  have hP' : ‖Mk.toBlocks₁₁ + 1 + (ε * (((2 * m + 1 : ℕ) : ℝ) * T)) • Ms‖ ≤ c * ε ^ 2 := by
    rw [odd_block_identity]; exact h11
  have hS' : ‖Mk.toBlocks₂₂‖ ≤ ‖E ^ (2 * m + 1)‖ + c * ε := by
    have : Mk.toBlocks₂₂ = (Mk.toBlocks₂₂ - E ^ (2 * m + 1)) + E ^ (2 * m + 1) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have heq' : (fromBlocks Mk.toBlocks₁₁ Mk.toBlocks₁₂ Mk.toBlocks₂₁ Mk.toBlocks₂₂).map
      (algebraMap ℝ ℂ) *ᵥ v = μ ^ (2 * m + 1) • v := by
    rw [fromBlocks_toBlocks, hMk, Matrix.map_pow]
    exact Linear.mulVec_pow_of_eigen heq _
  have := hε _ _ _ _ hP' h12 h21 hS' _ v hv heq'
  rw [norm_pow] at this
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this

/-- A real root `ν` of `det(νI − Φ)` is an eigenvalue of the complexified matrix. -/
@[tmio T, powerlib_foundation] theorem mem_spectrum_of_det {W : Type*} [Fintype W]
    [DecidableEq W] {Φ : Matrix W W ℝ} {ν : ℝ} (h : (ν • (1 : Matrix W W ℝ) - Φ).det = 0) :
    (ν : ℂ) ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hmap : (ν : ℂ) • (1 : Matrix W W ℂ) - Φ.map (algebraMap ℝ ℂ) =
      (ν • (1 : Matrix W W ℝ) - Φ).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  exact not_isUnit_zero

/-- Conversely, a real eigenvalue `ν` of the complexified matrix is a root of `det(νI − Φ)`. -/
@[tmio T, powerlib_foundation] theorem det_eq_zero_of_mem_spectrum {W : Type*} [Fintype W]
    [DecidableEq W] {Φ : Matrix W W ℝ} {ν : ℝ} (h : (ν : ℂ) ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ))) :
    (ν • (1 : Matrix W W ℝ) - Φ).det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map] at h
  have h2 : Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ ν) Φ.charpoly = 0 := by
    simpa using h
  rw [Polynomial.eval₂_at_apply] at h2
  have h3 : Φ.charpoly.eval ν = 0 := (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])
  rwa [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at h3

/-- `block_unstable` with the spectral condition on the stable block: some eigenvalue lies
strictly outside the unit circle. -/
@[tmio T, powerlib_foundation] theorem block_unstable_spec {T : ℝ} (hT : 0 < T)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (hdet : Ms.det < 0) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∃ ρ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖ρ‖ := by
  obtain ⟨m, hm⟩ := exists_odd_pow_norm_lt_one E hρ
  obtain ⟨c, hc, hpow⟩ := block_pow_estimate T Ms E hC (2 * m + 1)
  have hTn : 0 < ((2 * m + 1 : ℕ) : ℝ) * T := by positivity
  have h := block_unstable (Y := Y) hTn hdet hc hm
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS
  obtain ⟨h11, h12, h21, h22⟩ := hpow ε hε0 hε1.le P Q R S hP hQ hR hS
  set Mk := fromBlocks P Q R S ^ (2 * m + 1) with hMk
  have hP' : ‖Mk.toBlocks₁₁ + 1 + (ε * (((2 * m + 1 : ℕ) : ℝ) * T)) • Ms‖ ≤ c * ε ^ 2 := by
    rw [odd_block_identity]; exact h11
  have hS' : ‖Mk.toBlocks₂₂‖ ≤ ‖E ^ (2 * m + 1)‖ + c * ε := by
    have : Mk.toBlocks₂₂ = (Mk.toBlocks₂₂ - E ^ (2 * m + 1)) + E ^ (2 * m + 1) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨ν, hν, hdetν⟩ := hε _ _ _ _ hP' h12 h21 hS'
  rw [fromBlocks_toBlocks] at hdetν
  have hmem : (ν : ℂ) ∈ spectrum ℂ (Mk.map (algebraMap ℝ ℂ)) := mem_spectrum_of_det hdetν
  rw [hMk, Matrix.map_pow, spectrum.map_pow_of_pos _ (by omega)] at hmem
  obtain ⟨ρ, hρmem, hρν⟩ := hmem
  refine ⟨ρ, hρmem, ?_⟩
  have hn : ‖ρ‖ ^ (2 * m + 1) = |ν| := by
    rw [← norm_pow]; simp only at hρν; rw [hρν, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 1 < ‖ρ‖ ^ (2 * m + 1) := by rw [hn, abs_of_neg (by linarith)]; linarith
  exact (one_lt_pow_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1


/-! ### A constant matrix in the rotating frame -/

/-- The part of a real `2 × 2` matrix commuting with the Transform.J turn:
`P(M) = ((M₀₀ + M₁₁)/2) I + ((M₁₀ − M₀₁)/2) J`. -/
def projJ (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((M 0 0 + M 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((M 1 0 - M 0 1) / 2) • Transform.J

/-- `R(−θ) B R(θ) = C + cos 2θ N + sin 2θ N J` with `C = projJ B` the commuting part and
`N = B − C`. -/
@[tmio T, powerlib_foundation] theorem rot_conj (B : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    rot (-θ) * B * rot θ = projJ B + Real.cos (2 * θ) • (B - projJ B) +
      Real.sin (2 * θ) • ((B - projJ B) * J) := by
  have hsc := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, J, projJ, Matrix.mul_apply, Fin.sum_univ_two, vecMul,
      dotProduct, Real.cos_two_mul, Real.sin_two_mul] <;>
    first
      | linear_combination (B 1 1) * hsc
      | linear_combination (-B 1 0) * hsc
      | linear_combination (-B 0 1) * hsc
      | linear_combination (B 0 0) * hsc

/-- `∫₀ᵀ R(−ωt/2) B R(ωt/2) dt = T P(B)`, `T = 2π/ω`: only the commuting part `projJ B`
survives. -/
@[tmio T, powerlib_foundation] theorem integral_rot_conj {ω : ℝ} (hω : 0 < ω)
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), rot (-(ω * t / 2)) * B * rot (ω * t / 2) =
      (2 * Real.pi / ω) • projJ B := by
  have hc1 := TwoToOne.integral_cos_mul_period hω 1 one_ne_zero
  have hs1 := TwoToOne.integral_sin_mul_period hω 1
  simp only [Nat.cast_one, one_mul] at hc1 hs1
  have hfun : (fun t => rot (-(ω * t / 2)) * B * rot (ω * t / 2)) = fun t =>
      projJ B + Real.cos (ω * t) • (B - projJ B) +
        Real.sin (ω * t) • ((B - projJ B) * J) := by
    funext t; rw [rot_conj, show 2 * (ω * t / 2) = ω * t by ring]
  rw [hfun, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, hc1, hs1]
  simp

/-! ### The `n`-state model: a critical pair, a stable block and the perturbations -/

/-- The real part `a = tr B₁₁/2` of the first-order eigenvalue shift `u B r = a + jb`. -/
def shiftRe (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) : ℝ := (B.toBlocks₁₁ 0 0 + B.toBlocks₁₁ 1 1) / 2

/-- The imaginary part `b = (B₁₀ − B₀₁)/2` of the first-order eigenvalue shift. -/
def shiftIm (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) : ℝ := (B.toBlocks₁₁ 1 0 - B.toBlocks₁₁ 0 1) / 2

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation, simp] theorem shiftRe_zero :
    shiftRe (0 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) = 0 := by
  simp [shiftRe, Matrix.toBlocks₁₁]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation, simp] theorem shiftIm_zero :
    shiftIm (0 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) = 0 := by
  simp [shiftIm, Matrix.toBlocks₁₁]

/-- The full variational state matrix: the critical pair `−εs ± j(ω/2 − εd)` in real modal form,
a stable block `A_s`, the modulation `ε Re{A₁ e^{jωt}}` and a constant perturbation `ε B`
coupling everything, and an `O(ε²)` time-periodic remainder `ε² R_ε(t)`. -/
def fullN (s d ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks (complexSymm (-(ε * s)) (ω / 2 - ε * d)) 0 0 As + ε • (modReal A ω t + B) +
    ε ^ 2 • Rm ε t

/-- `e^{tA_s}`. -/
def expS (As : Matrix Y Y ℝ) (t : ℝ) : Matrix Y Y ℝ := NormedSpace.exp (t • As)

/-- The frame `Ψ(t) = diag(R(ωt/2), e^{tA_s})` and its inverse. -/
def Psi (ω : ℝ) (As : Matrix Y Y ℝ) (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks (rot (ω * t / 2)) 0 0 (expS As t)
def PsiInv (ω : ℝ) (As : Matrix Y Y ℝ) (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks (rot (-(ω * t / 2))) 0 0 (expS As (-t))

@[tmio T, powerlib_foundation] theorem expS_mul_neg (As : Matrix Y Y ℝ) (t : ℝ) :
    expS As t * expS As (-t) = 1 ∧ expS As (-t) * expS As t = 1 := by
  have h : ∀ a b, expS As a * expS As b = expS As (a + b) := fun a b =>
    (Averaging.exp_add_smul As a b).symm
  constructor <;> rw [h] <;> simp [expS]

@[tmio T, powerlib_foundation] theorem psi_mul_inv (ω : ℝ) (As : Matrix Y Y ℝ) (t : ℝ) :
    Psi ω As t * PsiInv ω As t = 1 := by
  rw [Psi, PsiInv, fromBlocks_multiply, ← Transform.rot_add, add_neg_cancel, Transform.rot_zero,
    (expS_mul_neg As t).1]
  simp

/-- Over one pump period `T = 2π/ω` the frame is `Ψ(T) = diag(−I, e^{TA_s})`. -/
@[tmio T, powerlib_foundation] theorem psi_period {ω : ℝ} (hω : ω ≠ 0) (As : Matrix Y Y ℝ) :
    Psi ω As (2 * Real.pi / ω) = fromBlocks (-1) 0 0 (expS As (2 * Real.pi / ω)) := by
  have h : ω * (2 * Real.pi / ω) / 2 = Real.pi := by field_simp
  rw [Psi, h, Transform.rot_pi]

omit [DecidableEq Y] in
/-- Left multiplication by `diag(−I, E)` acts blockwise on `Φ = [[Φ₁₁, Φ₁₂], [Φ₂₁, Φ₂₂]]`. -/
@[tmio T, powerlib_foundation] theorem fromBlocks_neg_one_mul (E : Matrix Y Y ℝ)
    (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fromBlocks (-1) 0 0 E * Φ = fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁)
      (E * Φ.toBlocks₂₂) := by
  rw [← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

@[tmio T, powerlib_foundation] theorem hasDerivAt_expS (As : Matrix Y Y ℝ) (t : ℝ) :
    HasDerivAt (expS As) (expS As t * As) t :=
  hasDerivAt_exp_smul_const As t

@[tmio T, powerlib_foundation] theorem expS_comm (As : Matrix Y Y ℝ) (t : ℝ) :
    expS As t * As = As * expS As t :=
  ((Commute.refl As).smul_left t).exp_left.eq

/-- `fromBlocks` with zero off-diagonal blocks as a continuous linear map of the diagonal blocks. -/
def blkDiag : (Matrix (Fin 2) (Fin 2) ℝ × Matrix Y Y ℝ) →L[ℝ] Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => fromBlocks p.1 0 0 p.2
      map_add' := fun p q => by simp [fromBlocks_add]
      map_smul' := fun c p => by simp [fromBlocks_smul] }

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem blkDiag_apply (p : Matrix (Fin 2) (Fin 2) ℝ × Matrix Y Y ℝ) :
    blkDiag p = fromBlocks p.1 0 0 p.2 := rfl

@[tmio T, powerlib_foundation] theorem hasDerivAt_psi (ω : ℝ) (As : Matrix Y Y ℝ) (t : ℝ) :
    HasDerivAt (Psi ω As)
      (fromBlocks ((ω / 2) • (rot (ω * t / 2) * J)) 0 0 (expS As t * As)) t := by
  have h := blkDiag.hasFDerivAt.comp_hasDerivAt t
    ((NormalForm.hasDerivAt_rot ω t).prodMk (hasDerivAt_expS As t))
  convert h using 1
  · rfl
  · funext r; simp [Psi, blkDiag_apply]
  · rfl

/-- The standard form in the frame `Ψ`: `ż = ε (F_z(t) + ε G_z(t)) z` with `F_z` the
modulation and the constant perturbation, `G_z` the remainder. -/
def Fz (s d ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks (slowFlowMatrix s d 0) 0 0 0 + PsiInv ω As t * (modReal A ω t + B) * Psi ω As t

/-- The remainder in the frame `Ψ`. -/
def Gz (ω : ℝ) (As : Matrix Y Y ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε t : ℝ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  PsiInv ω As t * Rm ε t * Psi ω As t

/-- `Ψ' + Ψ ε(F_z + ε G_z) = A_ε Ψ`. -/
@[tmio T, powerlib_foundation] theorem psi_frame (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε t : ℝ) :
    fromBlocks ((ω / 2) • (rot (ω * t / 2) * J)) 0 0 (expS As t * As) +
        Psi ω As t * (ε • (Fz s d ω As A B t + ε • Gz ω As Rm ε t)) =
      fullN s d ω As A B Rm ε t * Psi ω As t := by
  have hPP : ∀ N, Psi ω As t * (PsiInv ω As t * N * Psi ω As t) = N * Psi ω As t := fun N => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, psi_mul_inv, Matrix.one_mul]
  have hblk : fromBlocks ((ω / 2) • (rot (ω * t / 2) * J)) 0 0 (expS As t * As) +
      ε • (Psi ω As t * fromBlocks (slowFlowMatrix s d 0) 0 0 0) =
      fromBlocks (complexSymm (-(ε * s)) (ω / 2 - ε * d)) 0 0 As * Psi ω As t := by
    rw [Psi, fromBlocks_multiply, fromBlocks_multiply, Transform.rot_eq_complexSymm,
      Transform.complexSymm_mul_comm (-(ε * s)), ← Transform.rot_eq_complexSymm,
      TwoToOne.complexSymm_eq_slowFlow, ← expS_comm]
    simp [fromBlocks_smul, fromBlocks_add, Matrix.mul_add]
  rw [Fz, Gz, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, hPP, hPP,
    smul_add, smul_add, smul_smul, ← add_assoc, ← add_assoc, hblk, fullN]
  simp only [Matrix.add_mul, Matrix.smul_mul, sq]

/-- Clamping to `[0, T]`. -/
def clampT (T t : ℝ) : ℝ := max 0 (min t T)

@[tmio T, powerlib_foundation] theorem clampT_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) :
    clampT T t = t := by
  rw [clampT, min_eq_left ht.2, max_eq_right ht.1]

@[tmio T, powerlib_foundation] theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampT
    T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

@[tmio T, powerlib_foundation] theorem continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The standard form and the remainder frozen outside `[0, T]` (only `[0, T]` enters the
monodromy). -/
def Fzc (s d ω T : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  Fz s d ω As A B (clampT T t)
def Gzc (ω T : ℝ) (As : Matrix Y Y ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  Gz ω As Rm ε (clampT T t)

@[tmio T, powerlib_foundation] theorem continuous_psi (ω : ℝ) (As : Matrix Y Y ℝ) :
    Continuous (Psi ω As) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_psi ω As t).continuousAt

@[tmio T, powerlib_foundation] theorem continuous_expS (As : Matrix Y Y ℝ) : Continuous (expS As) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_expS As t).continuousAt

@[tmio T, powerlib_foundation] theorem continuous_psiInv (ω : ℝ) (As : Matrix Y Y ℝ) :
    Continuous (PsiInv ω As) :=
  Continuous.matrix_fromBlocks (Transform.continuous_rot.comp (by fun_prop)) continuous_const
    continuous_const ((continuous_expS As).comp continuous_neg)

@[tmio T, powerlib_foundation] theorem continuous_Fz (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    Continuous (Fz s d ω As A B) :=
  continuous_const.add (((continuous_psiInv ω As).mul
    ((TwoToOne.continuous_modReal A ω).add continuous_const)).mul (continuous_psi ω As))

@[tmio T, powerlib_foundation] theorem continuous_Fzc (s d ω T : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    Continuous (Fzc s d ω T As A B) :=
  (continuous_Fz s d ω As A B).comp (continuous_clampT T)

@[tmio T, powerlib_foundation] theorem continuous_Gzc (ω T : ℝ) (As : Matrix Y Y ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) (hRc : Continuous (Rm ε)) :
    Continuous (Gzc ω T As Rm ε) :=
  (((continuous_psiInv ω As).mul hRc).mul (continuous_psi ω As)).comp (continuous_clampT T)

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem continuous_fullN (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) (hRc : Continuous (Rm ε)) :
    Continuous (fullN s d ω As A B Rm ε) :=
  (continuous_const.add (((TwoToOne.continuous_modReal A ω).add continuous_const).const_smul ε)).add
    (hRc.const_smul (ε ^ 2))

/-- **The standard form is bounded uniformly over a compact set of first-order matrices.** -/
@[tmio T, powerlib_foundation] theorem exists_bound_Fzc_uniform (s d ω : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (As : Matrix Y Y ℝ) {𝒦 : Set (Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)} (h𝒦 : IsCompact 𝒦)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ A ∈ 𝒦, ∀ t, ‖Fzc s d ω T As A B t‖ ≤ M := by
  have hmod : Continuous fun x : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ × ℝ => modReal x.1 ω x.2 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [TwoToOne.modReal, NormalForm.pumpRe]
    have h : Continuous fun x : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ × ℝ => x.1 i j :=
      (continuous_apply_apply i j).comp continuous_fst
    fun_prop
  have hcont : Continuous fun x : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ × ℝ =>
      Fz s d ω As x.1 B x.2 := by
    unfold Fz
    exact continuous_const.add ((((continuous_psiInv ω As).comp continuous_snd).mul
      (hmod.add continuous_const)).mul ((continuous_psi ω As).comp continuous_snd))
  obtain ⟨M, hM⟩ := (h𝒦.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun A hA t =>
    (hM (A, clampT T t) ⟨hA, clampT_mem hT t⟩).trans (le_max_left _ _)⟩

@[tmio T, powerlib_foundation] theorem exists_bound_Fzc (s d ω : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) : ∃ M, 0 ≤ M ∧ ∀ t, ‖Fzc s d ω T As A B t‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_Fzc_uniform s d ω hT As (isCompact_singleton (x := A)) B
  exact ⟨M, hM0, hM A rfl⟩

/-- On `[0, T]` the frame and its inverse are bounded. -/
@[tmio T, powerlib_foundation] theorem exists_bound_psi (ω : ℝ) (As : Matrix Y Y ℝ) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖Psi ω As t‖ ≤ C ∧ ‖PsiInv ω As t‖ ≤ C := by
  obtain ⟨C1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_psi ω As).continuousOn
  obtain ⟨C2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_psiInv ω As).continuousOn
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun t ht => ⟨?_, ?_⟩⟩
  · exact (h1 t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h2 t ht).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Without a remainder the frame remainder vanishes: `G_z = 0` for `R_ε = 0`. -/
@[tmio T, powerlib_foundation, simp] theorem Gzc_zero (ω T : ℝ) (As : Matrix Y Y ℝ) (ε t : ℝ) :
    Gzc ω T As 0 ε t = 0 := by
  simp [Gzc, Gz]

@[tmio T, powerlib_foundation] theorem bound_Gzc (ω : ℝ) (As : Matrix Y Y ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {T CP CR ε : ℝ} (hT : 0 ≤ T)
    (hCP : ∀ t ∈ Icc 0 T, ‖Psi ω As t‖ ≤ CP ∧ ‖PsiInv ω As t‖ ≤ CP)
    (hR : ∀ t, ‖Rm ε t‖ ≤ CR) (t : ℝ) :
    ‖Gzc ω T As Rm ε t‖ ≤ CP * CR * CP := by
  obtain ⟨h1, h2⟩ := hCP _ (clampT_mem hT t)
  have hCP0 : 0 ≤ CP := (norm_nonneg _).trans h1
  have hR0 : 0 ≤ CR := (norm_nonneg _).trans (hR 0)
  rw [Gzc, Gz]
  calc ‖PsiInv ω As (clampT T t) * Rm ε (clampT T t) * Psi ω As (clampT T t)‖
      ≤ ‖PsiInv ω As (clampT T t)‖ * ‖Rm ε (clampT T t)‖ * ‖Psi ω As (clampT T t)‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ CP * CR * CP := by gcongr; exact hR _

/-- On `[0, T]` the transition matrix of the full system is `Ψ(t)` times that of the frozen
standard form (`Periodic.transition_frame`). -/
@[tmio T, powerlib_foundation] theorem transition_fullN (s d ω : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (ε : ℝ) (hRc : Continuous (Rm ε)) :
    Periodic.transition (fullN s d ω As A B Rm ε) T 0 = Psi ω As T *
      Periodic.transition (fun t => ε • (Fzc s d ω T As A B t + ε • Gzc ω T As Rm ε t)) T 0 :=
  Periodic.transition_frame (F := fun t => ε • (Fzc s d ω T As A B t + ε • Gzc ω T As Rm ε t))
    (continuous_fullN s d ω As A B Rm ε hRc)
    (((continuous_Fzc s d ω T As A B).add
      ((continuous_Gzc ω T As Rm ε hRc).const_smul ε)).const_smul ε) hT
    (fun r _ => hasDerivAt_psi ω As r)
    (fun r hr => by rw [Fzc, Gzc, clampT_of_mem hr, psi_frame]) (by simp [Psi, expS])

/-! ### Block estimates of the monodromy -/

@[tmio T, powerlib_foundation] theorem norm_submatrix_le {m n m' n' 𝕜 : Type*} [Fintype m]
    [Fintype n] [Fintype m'] [Fintype n'] [SeminormedAddCommGroup 𝕜] (M : Matrix m n 𝕜)
    (f : m' → m) (g : n' ↪ n) :
    ‖M.submatrix f g‖ ≤ ‖M‖ := by
  simp only [linfty_opNorm_def]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun i _ => ?_)
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (f i)))
  simp only [Matrix.submatrix_apply]
  calc ∑ j, ‖M (f i) (g j)‖₊ = ∑ k ∈ Finset.univ.map g, ‖M (f i) k‖₊ := by rw [Finset.sum_map]
    _ ≤ ∑ k, ‖M (f i) k‖₊ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

@[tmio T, powerlib_foundation] theorem norm_toBlocks_le {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup 𝕜] (M : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    ‖M.toBlocks₁₁‖ ≤ ‖M‖ ∧ ‖M.toBlocks₁₂‖ ≤ ‖M‖ ∧ ‖M.toBlocks₂₁‖ ≤ ‖M‖ ∧ ‖M.toBlocks₂₂‖ ≤ ‖M‖ :=
  ⟨norm_submatrix_le M Sum.inl ⟨Sum.inl, Sum.inl_injective⟩,
    norm_submatrix_le M Sum.inl ⟨Sum.inr, Sum.inr_injective⟩,
    norm_submatrix_le M Sum.inr ⟨Sum.inl, Sum.inl_injective⟩,
    norm_submatrix_le M Sum.inr ⟨Sum.inr, Sum.inr_injective⟩⟩

/-- The `(1,1)` block as a continuous linear map. -/
def blk11 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.toBlocks₁₁
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The `(1,2)` block as a continuous linear map. -/
def blk12 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ →L[ℝ] Matrix (Fin 2) Y ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.toBlocks₁₂
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The `(2,1)` block as a continuous linear map. -/
def blk21 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ →L[ℝ] Matrix Y (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.toBlocks₂₁
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[tmio T, powerlib_foundation] theorem Fz_toBlocks₁₁ (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (t : ℝ) :
    (Fz s d ω As A B t).toBlocks₁₁ =
      stdForm s d ω A.toBlocks₁₁ t + rot (-(ω * t / 2)) * B.toBlocks₁₁ * rot (ω * t / 2) := by
  have h11 : (modReal A ω t + B).toBlocks₁₁ = modReal A.toBlocks₁₁ ω t + B.toBlocks₁₁ := rfl
  rw [Fz, PsiInv, Psi, ← fromBlocks_toBlocks (modReal A ω t + B), fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_add, toBlocks_fromBlocks₁₁, h11, stdForm]
  simp [Matrix.mul_add, Matrix.add_mul, add_assoc]

/-- The average of the frozen standard form: its critical block is the slow-flow matrix with the
damping and detuning shifted by the first-order eigenvalue shift `a + jb` of `B`,
`F̄₁₁ = M_slow(s − a, d − b, g/2)`, `g = u A₁₁ r̄`. -/
@[tmio T, powerlib_foundation] theorem average_toBlocks₁₁ (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        Fzc s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁ =
      slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
        (Element.pump A.toBlocks₁₁ left right / 2) := by
  set T := 2 * Real.pi / ω with hT
  have hT0 : 0 < T := by positivity
  have hint : (∫ t in (0 : ℝ)..T, Fzc s d ω T As A B t).toBlocks₁₁ =
      ∫ t in (0 : ℝ)..T, (stdForm s d ω A.toBlocks₁₁ t +
        rot (-(ω * t / 2)) * B.toBlocks₁₁ * rot (ω * t / 2)) := by
    have h := blk11.intervalIntegral_comp_comm
      ((continuous_Fzc s d ω T As A B).intervalIntegrable (μ := MeasureTheory.volume) 0 T)
    have h' : (∫ t in (0 : ℝ)..T, blk11 (Fzc s d ω T As A B t)) =
        ∫ t in (0 : ℝ)..T, (stdForm s d ω A.toBlocks₁₁ t +
          rot (-(ω * t / 2)) * B.toBlocks₁₁ * rot (ω * t / 2)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT0.le] at ht
      show (Fzc s d ω T As A B t).toBlocks₁₁ = _
      rw [Fzc, clampT_of_mem ht, Fz_toBlocks₁₁]
    rw [← h']
    exact h.symm
  have hsmul : ∀ (c : ℝ) (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ),
      (c • M).toBlocks₁₁ = c • M.toBlocks₁₁ := fun _ _ => rfl
  have hc1 : Continuous (fun t => stdForm s d ω A.toBlocks₁₁ t) :=
    TwoToOne.continuous_stdForm s d ω _
  have hc2 : Continuous (fun t : ℝ => rot (-(ω * t / 2)) * B.toBlocks₁₁ * rot (ω * t / 2)) :=
    ((Transform.continuous_rot.comp (by fun_prop)).mul continuous_const).mul
      (Transform.continuous_rot.comp (by fun_prop))
  rw [hsmul, hint, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), hT, TwoToOne.integral_stdForm s d hω, integral_rot_conj hω,
    ← smul_add, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix, projJ, Transform.J, shiftRe, shiftIm] <;>
    ring

@[tmio T, powerlib_foundation] theorem norm_average_le {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {M T : ℝ} (hT : 0 < T) (hF : ∀ t, ‖F t‖ ≤ M) :
    ‖T⁻¹ • ∫ t in (0 : ℝ)..T, F t‖ ≤ M := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (fun t _ => hF t)
  rw [sub_zero, abs_of_pos hT] at h
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, F t‖ ≤ T⁻¹ * (M * T) := by gcongr
    _ = M := by field_simp

/-- **Block estimates of the monodromy from a frame change, uniform over a family.** For a family
`p ↦ (A_p, F_p, G_p, M_{s,p})` with the hypotheses of `monodromy_blocks_of_frame` and common
bounds `‖F_p‖ ≤ M`, `‖G_{p,ε}‖ ≤ M_G` and a common `E`, one constant `C` gives, for every `p` and
`0 < ε ≤ min(1, ε₁)`, `Φ_{A_p,ε}(T) = [[P, Q], [R, S]]` with `‖P + I + εT M_{s,p}‖ ≤ Cε²`,
`‖Q‖, ‖R‖ ≤ Cε`, `‖S − E‖ ≤ Cε`. -/
@[tmio T, powerlib_foundation] theorem monodromy_blocks_of_frame_uniform {ι : Type*}
    {A : ι → ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ι → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {G : ι → ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T M MG ε1 : ℝ} (hT : 0 < T)
    (hF : ∀ p, Continuous (F p)) (hM0 : 0 ≤ M) (hM : ∀ p t, ‖F p t‖ ≤ M) (hMG0 : 0 ≤ MG)
    (hG : ∀ p ε, 0 < ε → ε ≤ ε1 → Continuous (G p ε) ∧ ∀ t, ‖G p ε t‖ ≤ MG)
    {Ms : ι → Matrix (Fin 2) (Fin 2) ℝ}
    (h11 : ∀ p, (T⁻¹ • ∫ t in (0 : ℝ)..T, F p t).toBlocks₁₁ = Ms p) (E : Matrix Y Y ℝ)
    (hframe : ∀ p ε, 0 < ε → ε ≤ ε1 → Periodic.monodromy (A p ε) T 0 =
      fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • (F p t + ε • G p ε t)) T 0) :
    ∃ C, 0 ≤ C ∧ ∀ p ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      Periodic.monodromy (A p ε) T 0 = fromBlocks P Q R S ∧
      ‖P + 1 + (ε * T) • Ms p‖ ≤ C * ε ^ 2 ∧
      ‖Q‖ ≤ C * ε ∧ ‖R‖ ≤ C * ε ∧ ‖S - E‖ ≤ C * ε := by
  set K := (M + MG) * T * ((M + MG) * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
    Real.exp ((M + MG) * T))) + T * MG with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set C0 := T * M + K with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set e := ‖E‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hCC : C0 ≤ C0 * (1 + e) := le_mul_of_one_le_right hC00 (by linarith)
  have hCe : e * C0 ≤ C0 * (1 + e) := by
    rw [mul_comm e C0]; exact mul_le_mul_of_nonneg_left (by linarith) hC00
  refine ⟨C0 * (1 + e), by positivity, fun p ε hε hε1 hεε1 => ?_⟩
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F p t with hFbar
  have havg : ∫ t in (0 : ℝ)..T, F p t = T • Fbar := by
    rw [hFbar, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hFb : ‖Fbar‖ ≤ M := norm_average_le hT (hM p)
  have h11p : Fbar.toBlocks₁₁ = Ms p := h11 p
  obtain ⟨hGc, hGb⟩ := hG p ε hε hεε1
  have hexp := Averaging.monodromy_expansion_pert (hF p) hGc (hM p) hGb hM0 hMG0 hT.le havg hε.le
    hε1
  set Φz := Periodic.monodromy (fun t => ε • (F p t + ε • G p ε t)) T 0 with hΦz
  set R2 := Φz - 1 - (ε * T) • Fbar with hR2
  have hR2n : ‖R2‖ ≤ K * ε ^ 2 := by
    rw [hR2, hΦz]
    refine hexp.trans (le_of_eq ?_)
    rw [hK]; ring
  have hΦzR : Φz = 1 + (ε * T) • Fbar + R2 := by rw [hR2]; abel
  have hmono : Periodic.monodromy (A p ε) T 0 = fromBlocks (-Φz.toBlocks₁₁)
      (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁) (E * Φz.toBlocks₂₂) := by
    rw [hframe p ε hε hεε1, ← hΦz]
    conv_lhs => rw [← fromBlocks_toBlocks Φz]
    rw [fromBlocks_multiply]
    simp
  obtain ⟨b11, b12, b21, b22⟩ := norm_toBlocks_le R2
  obtain ⟨f11, f12, f21, f22⟩ := norm_toBlocks_le Fbar
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have h12 : Φz.toBlocks₁₂ = (ε * T) • Fbar.toBlocks₁₂ + R2.toBlocks₁₂ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₁₂]
  have h21 : Φz.toBlocks₂₁ = (ε * T) • Fbar.toBlocks₂₁ + R2.toBlocks₂₁ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₁]
  have h22 : Φz.toBlocks₂₂ = 1 + ((ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂) := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply, add_assoc]
  have h11' : -Φz.toBlocks₁₁ + 1 + (ε * T) • Ms p = -R2.toBlocks₁₁ := by
    rw [hΦzR, ← h11p]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]; ring
  have hblk : ∀ (Fb Rb : ℝ), Fb ≤ M → Rb ≤ K * ε ^ 2 → ε * T * Fb + Rb ≤ (T * M + K) * ε := by
    intro Fb Rb hFb' hRb
    have h1 : ε * T * Fb ≤ ε * T * M := by
      have : 0 ≤ ε * T := by positivity
      exact mul_le_mul_of_nonneg_left hFb' this
    have h2 : K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hε2 hK0
    nlinarith
  have hoff : ∀ (Fb : Matrix Y (Fin 2) ℝ) (Rb : Matrix Y (Fin 2) ℝ), ‖Fb‖ ≤ M →
      ‖Rb‖ ≤ K * ε ^ 2 → ‖E * ((ε * T) • Fb + Rb)‖ ≤ C0 * (1 + e) * ε := by
    intro Fb Rb hFb' hRb
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖(ε * T) • Fb + Rb‖ ≤ (T * M + K) * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hblk _ _ hFb' hRb
    calc ‖E‖ * ‖(ε * T) • Fb + Rb‖ ≤ e * (C0 * ε) := mul_le_mul_of_nonneg_left h he0
      _ = e * C0 * ε := by ring
      _ ≤ C0 * (1 + e) * ε := mul_le_mul_of_nonneg_right hCe hε.le
  have hdiag : ‖E * ((ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂)‖ ≤ C0 * (1 + e) * ε := by
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖(ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂‖ ≤ (T * M + K) * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hblk _ _ (f22.trans hFb) (b22.trans hR2n)
    calc ‖E‖ * ‖(ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂‖ ≤ e * (C0 * ε) :=
          mul_le_mul_of_nonneg_left h he0
      _ = e * C0 * ε := by ring
      _ ≤ C0 * (1 + e) * ε := mul_le_mul_of_nonneg_right hCe hε.le
  refine ⟨_, _, _, _, hmono, ?_, ?_, ?_, ?_⟩
  · rw [h11', norm_neg]
    refine b11.trans (hR2n.trans ?_)
    have h1 : K * ε ^ 2 ≤ C0 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hC0]; exact le_add_of_nonneg_left (mul_nonneg hT.le hM0))
        (sq_nonneg ε)
    exact h1.trans (mul_le_mul_of_nonneg_right hCC (sq_nonneg ε))
  · rw [h12, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (hblk _ _ (f12.trans hFb) (b12.trans hR2n)).trans
      (mul_le_mul_of_nonneg_right hCC hε.le)
  · rw [h21]; exact hoff _ _ (f21.trans hFb) (b21.trans hR2n)
  · rw [h22, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]; exact hdiag

/-- Block estimates of the monodromy from a frame change: if on `[0, T]` the monodromy of `A_ε` is
`diag(−I, E)` times that of a standard form `ε(F + εG_ε)` (`F` continuous with `‖F‖ ≤ M`, `G_ε`
continuous with `‖G_ε‖ ≤ M_G` for `0 < ε ≤ ε₁`) and the average of `F` has critical block
`M_s`, then `Φ_{A_ε}(T) = [[P, Q], [R, S]]` with `P = −(I + εT M_s) + O(ε²)`, `Q, R = O(ε)`,
`S = E + O(ε)` (`Averaging.monodromy_expansion_pert`). -/
@[tmio T, powerlib_foundation] theorem monodromy_blocks_of_frame
    {A : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {G : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T M MG ε1 : ℝ} (hT : 0 < T)
    (hF : Continuous F) (hM0 : 0 ≤ M) (hM : ∀ t, ‖F t‖ ≤ M) (hMG0 : 0 ≤ MG)
    (hG : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (G ε) ∧ ∀ t, ‖G ε t‖ ≤ MG)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (h11 : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ = Ms)
    (E : Matrix Y Y ℝ)
    (hframe : ∀ ε, 0 < ε → ε ≤ ε1 → Periodic.monodromy (A ε) T 0 =
      fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • (F t + ε • G ε t)) T 0) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      Periodic.monodromy (A ε) T 0 = fromBlocks P Q R S ∧ ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 ∧
      ‖Q‖ ≤ C * ε ∧ ‖R‖ ≤ C * ε ∧ ‖S - E‖ ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := monodromy_blocks_of_frame_uniform (ι := Unit) (A := fun _ => A)
    (F := fun _ => F) (G := fun _ => G) (Ms := fun _ => Ms) hT (fun _ => hF) hM0 (fun _ => hM)
    hMG0 (fun _ => hG) (fun _ => h11) E (fun _ => hframe)
  exact ⟨C, hC, h ()⟩

/-- **The block estimates of the monodromy, uniform over a compact set of first-order
matrices.** In the setting of `monodromy_blocks`, for every compact set `𝒦` of complex
first-order matrices `A₁` there is one `C` such that for every `A₁ ∈ 𝒦` and
`0 < ε ≤ min(1, ε₁)`: `Φ(T) = [[P, Q], [R, S]]` with `‖P + I + εT M_slow(A₁)‖ ≤ Cε²`,
`‖Q‖, ‖R‖ ≤ Cε`, `‖S − e^{TA_s}‖ ≤ Cε`, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] theorem monodromy_blocks_uniform (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) {𝒦 : Set (Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)} (h𝒦 : IsCompact 𝒦)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    {ε1 CR : ℝ} (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) :
    ∃ C, 0 ≤ C ∧ ∀ A ∈ 𝒦, ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0 = fromBlocks P Q R S ∧
      ‖P + 1 + (ε * (2 * Real.pi / ω)) • slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
          (Element.pump A.toBlocks₁₁ left right / 2)‖ ≤ C * ε ^ 2 ∧
      ‖Q‖ ≤ C * ε ∧ ‖R‖ ≤ C * ε ∧ ‖S - expS As (2 * Real.pi / ω)‖ ≤ C * ε := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_bound_Fzc_uniform s d ω hT.le As h𝒦 B
  obtain ⟨CP, hCP0, hCP⟩ := exists_bound_psi ω As T
  have hpsiT : Psi ω As T = fromBlocks (-1) 0 0 (expS As T) := psi_period hω.ne' As
  obtain ⟨C, hC, h⟩ := monodromy_blocks_of_frame_uniform (ι := 𝒦)
    (A := fun p ε => fullN s d ω As p.1 B Rm ε) (F := fun p => Fzc s d ω T As p.1 B)
    (G := fun _ => Gzc ω T As Rm) hT (fun p => continuous_Fzc s d ω T As p.1 B) hM0
    (fun p t => hM p.1 p.2 t) (MG := CP * max CR 0 * CP) (by positivity)
    (fun p ε hε hεε1 => ⟨continuous_Gzc ω T As Rm ε (hRc ε hε hεε1), fun t =>
      bound_Gzc ω As Rm hT.le hCP (fun t => (hRb ε hε hεε1 t).trans (le_max_left _ _)) t⟩)
    (fun p => average_toBlocks₁₁ s d hω As p.1 B) (expS As T) (fun p ε hε hεε1 => by
      simp only [Periodic.monodromy, zero_add]
      rw [transition_fullN s d ω hT.le As p.1 B Rm ε (hRc ε hε hεε1), hpsiT])
  exact ⟨C, hC, fun A hA => h ⟨A, hA⟩⟩

/-- The monodromy of the full system in blocks: `P = −(I + εT M_slow) + O(ε²)`, `Q, R = O(ε)`,
`S = e^{TA_s} + O(ε)`, `T = 2π/ω`, `M_slow = M_slow(s − a, d − b, g/2)`, for a remainder `R_ε`
continuous and bounded by `C_R` for `0 < ε ≤ ε₁`. -/
@[tmio T, powerlib_foundation] theorem monodromy_blocks (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    {ε1 CR : ℝ} (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0 = fromBlocks P Q R S ∧
      ‖P + 1 + (ε * (2 * Real.pi / ω)) • slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
          (Element.pump A.toBlocks₁₁ left right / 2)‖ ≤ C * ε ^ 2 ∧
      ‖Q‖ ≤ C * ε ∧ ‖R‖ ≤ C * ε ∧ ‖S - expS As (2 * Real.pi / ω)‖ ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := monodromy_blocks_uniform s d hω As (isCompact_singleton (x := A)) B Rm hRc
    hRb
  exact ⟨C, hC, h A rfl⟩

/-- **The monodromy of a first-order-shifted core in its frame**:
`Φ = diag(−I, e^{TA_s}) Φ_z(T)`, `Φ_z` the transition matrix of `ż = ε F_z(t) z` with the clamped
standard form `Fzc` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem monodromy_fullB_frame (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    Periodic.monodromy (fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • Fzc s d ω (2 * Real.pi / ω)
          As A B t) (2 * Real.pi / ω) 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • Fzc s d ω (2 * Real.pi / ω) As A B t)
          (2 * Real.pi / ω) 0).toBlocks₁₂)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t => ε •
          Fzc s d ω (2 * Real.pi / ω) As A B t) (2 * Real.pi / ω) 0).toBlocks₂₁)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy (fun t => ε •
          Fzc s d ω (2 * Real.pi / ω) As A B t) (2 * Real.pi / ω)
          0).toBlocks₂₂) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  rw [Periodic.monodromy, zero_add, transition_fullN s d ω hT.le As A B 0 ε
      continuous_const]
  simp only [Gzc_zero, smul_zero, add_zero]
  rw [psi_period hω.ne' _, fromBlocks_neg_one_mul,
      Periodic.monodromy, zero_add]

/-! ### First-order averaging for `n` states -/

/-- First-order averaging with a stable remainder, stability: if the slow flow of the critical
pair is exponentially stable (`s − a > 0`, `|g/2|² < (s − a)² + (d − b)²`, `g = u A₁₁ r̄`,
`a + jb` the first-order eigenvalue shift of `B`) and the one-period map of the stable block has
spectral radius `ρ(e^{TA_s}) < 1`, every Floquet multiplier of the complete `n`-state system lies
inside the unit circle for all small `ε > 0`, whatever the `O(ε²)` remainder. -/
@[tmio T, powerlib_foundation] theorem averagingN_stable {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (hs : 0 < s - shiftRe B)
    (hg : ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2 <
      (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
      (Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨C, hC, hblk⟩ := monodromy_blocks s d hω As A B Rm hRc hRb
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have h := block_stable_spec (Y := Y) hT (Ms := slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
    (Element.pump A.toBlocks₁₁ left right / 2))
    (by rw [trace_slowFlowMatrix]; linarith) (by rw [det_slowFlowMatrix]; linarith) hρ hC
  filter_upwards [h, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεo⟩ ⟨_, hεe⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
  rw [heq]
  exact hε P Q R S hP hQ hR hS

/-- First-order averaging with a stable remainder, parametric instability: if the slow flow of the
critical pair has a positive real exponent (`(s − a)² + (d − b)² < |g/2|²`) and the stable block
contracts over one period, the complete `n`-state system is Floquet unstable (a multiplier of
modulus `> 1`) for all small `ε > 0`, whatever the `O(ε²)` remainder; the multiplier is real and
below `−1` (`TongueRealMultiplier.averagingN_real_multiplier`). -/
@[tmio T, powerlib_foundation] theorem averagingN_unstable {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hg : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 <
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) := by
  obtain ⟨C, hC, hblk⟩ := monodromy_blocks s d hω As A B Rm hRc hRb
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have h := block_unstable_spec (Y := Y) hT (Ms := slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
    (Element.pump A.toBlocks₁₁ left right / 2)) (by rw [det_slowFlowMatrix]; linarith) hρ hC
  filter_upwards [h, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεo⟩ ⟨_, hεe⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
  obtain ⟨ρ, hρm, hρ1⟩ := hε P Q R S hP hQ hR hS
  exact ⟨ρ, by rw [heq]; exact hρm, hρ1⟩

end powerlib.ParametricResonance.BlockAveraging
