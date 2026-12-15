import theorem.ParametricResonance.CoreZeroDamping

/-! # Zero first-order damping on the centre's edge: the third-order coefficient of `det(I + M)`

`theorem/ParametricResonance/CoreZeroDamping.lean` decides a block core at zero first-order
damping `Re a₁ = 0` inside the centre `|b₁| < |a₁|` by the second-order damping `Re a₂`, and
leaves the edge `|b₁| = |a₁|` open. There the first-order slow flow `G₁ = realify2(a₁, b₁)` has
`tr G₁ = 0` and `det G₁ = |a₁|² − |b₁|² = 0`: it is nilpotent, `G₁² = 0`, so
`N = taylorN T G₁ G₂ = T G₂`, and the critical block of the monodromy is
`M = −(I + εT G₁ + ε² T G₂) + O(ε³)` (`ThirdOrderIdentification.subbundle_blocks`). Its two
multipliers lie near `−1`; with `det M = 1 + ε² T tr G₂ + O(ε³)` the second-order terms of the
discriminant tie (`−4ε²T² det G₁ = 0`), and the decision is the Jury quantity
`det(I + M) = det(εT G₁ + ε² T G₂ + O(ε³)) = ε³ T² mixedDet(G₁, G₂) + O(ε⁴)`, with
`mixedDet(G₁, G₂) = 2 secondM` (`BlockThirdOrderClosedForm.mixedDet_realify2`): the critical block
to third order (its `O(ε³)` remainder), not its third-order coefficient `G₃`, decides.

* Two by two (`edge_jury`): a matrix `P` with `‖P + I + εT M + ε² N‖ ≤ Cε³`, `tr M = det M = 0`:
  `tr N < 0` and `mixedDet(M, N) > 0` make it Schur stable for all small `ε > 0`;
  `mixedDet(M, N) < 0` gives a real eigenvalue `< −1`.
* Blocks (`block_edge`): through the Riccati decoupling (`BlockDecoupling.riccati_eventually`,
  `BlockDecoupling.spectrum_decoupled`, `BlockDecoupling.lower_block_inside`), with
  `N = taylorN T G₁ G₂ = T G₂` (`taylorN_of_nilpotent`).
* Cores (`core_centre_edge`): for `fullN 0 0 ω A_s A₁ B 0 ε` with harmonic data `D`
  (`BlockThirdOrderClosedForm.coreData`), `Re a₁ = 0` and `|b₁| = |a₁|`: `secondM D < 0` gives
  Floquet instability (whatever `Re a₂`), and `Re a₂ < 0` with `secondM D > 0` puts every
  multiplier inside the unit circle, for all small `ε > 0`. With `Re a₂ > 0` the core is unstable
  (`ZeroDamping.core_zero_damping`).
* Physical coordinates (`physical_centre_edge`), through
  `BlockThirdOrderClosedForm.physical_transfer`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm, `T > 0`,
  `ρ(E) < 1`; the cores `BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε` and the physical systems
  `BlockAveraging.physJ` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`); statements for all
  sufficiently small `ε > 0`.
* Not covered: `secondM D = 0` on the edge, `Re a₂ = 0` with `secondM D > 0`, and `a₁ = b₁ = 0`
  (then `G₁ = 0` and `secondM D = 0`).
* Generic mathematics; no model family.

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (the
centre's edge `d'² = (η̂ν)²/16` at zero first-order damping) and of
`theorem/ParametricResonance/CoreZeroDamping.lean` (Scope: "`Re a₁ = 0`, `|a₁| = |b₁|` with
`Re a₂ < 0`"); `ThirdOrderIdentification.subbundle_blocks`, `BlockDecoupling.riccati_eventually`,
`Periodic.schurStable_iff_abs_trace_lt`, `Periodic.exists_real_eig_of_lt`,
`Boundary.det_add_fin_two`, `Boundary.abs_mixedDet_le`; the Jury conditions of a real `2 × 2`
matrix (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*).

Results.
* `edge_jury` — the two by two decision at a nilpotent first-order block.
* `taylorN_of_nilpotent` — `taylorN T G₁ G₂ = T G₂` for `tr G₁ = det G₁ = 0`.
* `block_edge` — the block monodromy on the edge.
* `core_centre_edge`, `physical_centre_edge` — cores and physical coordinates.

Corrections.
* The decision on the edge needs no third-order harmonic coefficient: the sign of `secondM`, a
  second-order quantity, decides (the `ε³` coefficient of `det(I + M)` is `T² mixedDet(G₁, G₂)`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CentreEdge

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (coreData taylorN realify2 secondM)
open ThirdOrderIdentification (subG₁ subG₂)
open Boundary (mixedDet)

/-! ## Two by two -/

/-- Eventually `ε ≤ 1` and `εK < b`, for `b > 0`, `K ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem eventually_small {b K : ℝ} (hb : 0 < b)
    (hK : 0 ≤ K) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 ∧ ε * K < b := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hb (by positivity : 0 < K + 1)))]
    with ε ⟨h0, h1⟩
  refine ⟨(h1.trans_le (min_le_left _ _)).le, ?_⟩
  have h2 := h1.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith

/-- The estimates near `−I`: for `‖P + I + εT M + ε² N‖ ≤ Cε³` with `tr M = det M = 0` and
`0 < ε ≤ 1`, `|tr P + 2| ≤ 2(‖N‖ + C)ε`, `|det P − 1 − ε² tr N| ≤ K₃ε³` and
`|det(I + P) − T mixedDet(M, N) ε³| ≤ K₄ε⁴`. -/
@[tmio T, powerlib_foundation] private theorem edge_estimates {M N : Matrix (Fin 2) (Fin 2) ℝ}
    {T C ε : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (htr : M.trace = 0) (hdet : M.det = 0) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3) :
    |P.trace + 2| ≤ 2 * (‖N‖ + C) * ε ∧
      |P.det - 1 - ε ^ 2 * N.trace| ≤
        (2 * C + T * |mixedDet M N| + (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C)) * ε ^ 3 ∧
      |(1 + P).det - T * mixedDet M N * ε ^ 3| ≤
        (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 := by
  set R := -(P + 1 + (ε * T) • M + ε ^ 2 • N) with hR
  have hRb : ‖R‖ ≤ C * ε ^ 3 := by rw [hR, norm_neg]; exact hP
  set Y := -(P + 1) with hYdef
  set Z := ε ^ 2 • N + R with hZ
  have hY : Y = (ε * T) • M + Z := by rw [hYdef, hZ, hR]; abel
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hZb : ‖Z‖ ≤ (‖N‖ + C) * ε ^ 2 := by
    calc ‖Z‖ ≤ ‖ε ^ 2 • N‖ + ‖R‖ := norm_add_le _ _
      _ = ε ^ 2 * ‖N‖ + ‖R‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ε ^ 2 * ‖N‖ + C * ε ^ 2 := by
          gcongr; exact hRb.trans (mul_le_mul_of_nonneg_left hε3 hC)
      _ = (‖N‖ + C) * ε ^ 2 := by ring
  have htrY : Y.trace = ε ^ 2 * N.trace + R.trace := by
    rw [hY, hZ, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  have hRt := Boundary.abs_trace_fin_two_le R
  have hRt' : |R.trace| ≤ 2 * C * ε ^ 3 := by linarith
  have hdetY : |Y.det - T * mixedDet M N * ε ^ 3| ≤
      (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 := by
    rw [hY, Boundary.det_add_fin_two, Matrix.det_smul, hdet, mul_zero, zero_add,
      Boundary.mixedDet_smul_left, hZ, Boundary.mixedDet_add_right,
      Boundary.mixedDet_smul_right]
    have hdZ : |Z.det| ≤ 2 * (‖N‖ + C) ^ 2 * ε ^ 4 := by
      calc |Z.det| ≤ 2 * ‖Z‖ ^ 2 := Boundary.abs_det_fin_two_le Z
        _ ≤ 2 * ((‖N‖ + C) * ε ^ 2) ^ 2 := by gcongr
        _ = 2 * (‖N‖ + C) ^ 2 * ε ^ 4 := by ring
    have hmR : |ε * T * mixedDet M R| ≤ 4 * T * ‖M‖ * C * ε ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε * T)]
      calc ε * T * |mixedDet M R| ≤ ε * T * (4 * (‖M‖ * (C * ε ^ 3))) := by
            gcongr
            exact (Boundary.abs_mixedDet_le M R).trans (by gcongr)
        _ = 4 * T * ‖M‖ * C * ε ^ 4 := by ring
    have e : (ε ^ 2 • N + R).det + ε * T * (ε ^ 2 * mixedDet M N + mixedDet M R) -
        T * mixedDet M N * ε ^ 3 = (ε ^ 2 • N + R).det + ε * T * mixedDet M R := by ring
    rw [e, ← hZ]
    calc |Z.det + ε * T * mixedDet M R| ≤ |Z.det| + |ε * T * mixedDet M R| := abs_add_le _ _
      _ ≤ 2 * (‖N‖ + C) ^ 2 * ε ^ 4 + 4 * T * ‖M‖ * C * ε ^ 4 := add_le_add hdZ hmR
      _ = (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 := by ring
  have hP' : P = -(1 + Y) := by rw [hYdef]; abel
  have hdetP : P.det = 1 + Y.det + Y.trace := by
    rw [hP', Matrix.det_neg, Fintype.card_fin, ← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ),
      Averaging.det_smul_one_add]
    ring
  have htrP : P.trace = -2 - Y.trace := by
    rw [hP', Matrix.trace_neg, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]; ring
  have hdet1 : (1 + P).det = Y.det := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + P = -Y by rw [hYdef]; abel, Matrix.det_neg,
      Fintype.card_fin]
    norm_num
  set K₄ := 2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  refine ⟨?_, ?_, by rw [hdet1]; exact hdetY⟩
  · rw [htrP, htrY]
    have hN := Boundary.abs_trace_fin_two_le N
    have e : -2 - (ε ^ 2 * N.trace + R.trace) + 2 = -(ε ^ 2 * N.trace + R.trace) := by ring
    rw [e, abs_neg]
    calc |ε ^ 2 * N.trace + R.trace| ≤ |ε ^ 2 * N.trace| + |R.trace| := abs_add_le _ _
      _ = ε ^ 2 * |N.trace| + |R.trace| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 2)]
      _ ≤ ε * (2 * ‖N‖) + 2 * C * ε := by
          have h1 : ε ^ 2 * |N.trace| ≤ ε * (2 * ‖N‖) :=
            mul_le_mul hε2 hN (abs_nonneg _) hε.le
          have h2 : 2 * C * ε ^ 3 ≤ 2 * C * ε :=
            mul_le_mul_of_nonneg_left (hε3.trans hε2) (by positivity)
          linarith
      _ = 2 * (‖N‖ + C) * ε := by ring
  · rw [hdetP, htrY]
    have e : 1 + Y.det + (ε ^ 2 * N.trace + R.trace) - 1 - ε ^ 2 * N.trace =
        (Y.det - T * mixedDet M N * ε ^ 3) + T * mixedDet M N * ε ^ 3 + R.trace := by ring
    rw [e]
    have hm : |T * mixedDet M N * ε ^ 3| ≤ T * |mixedDet M N| * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 3)]
    calc |Y.det - T * mixedDet M N * ε ^ 3 + T * mixedDet M N * ε ^ 3 + R.trace| ≤
          |Y.det - T * mixedDet M N * ε ^ 3| + |T * mixedDet M N * ε ^ 3| + |R.trace| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K₄ * ε ^ 4 + T * |mixedDet M N| * ε ^ 3 + 2 * C * ε ^ 3 := by gcongr
      _ ≤ K₄ * ε ^ 3 + T * |mixedDet M N| * ε ^ 3 + 2 * C * ε ^ 3 := by gcongr
      _ = (2 * C + T * |mixedDet M N| + K₄) * ε ^ 3 := by ring

/-- **The Jury decision at a nilpotent first-order block.** Let `T > 0`, `C ≥ 0` and
`tr M = det M = 0`. For all small `ε > 0`, every real `2 × 2` matrix with
`‖P + I + εT M + ε² N‖ ≤ Cε³` is Schur stable if `tr N < 0` and `mixedDet(M, N) > 0`, and has a
real eigenvalue `< −1` if `mixedDet(M, N) < 0`: `det(I + P) = ε³ T mixedDet(M, N) + O(ε⁴)`. -/
@[tmio T, powerlib_foundation] theorem edge_jury {M N : Matrix (Fin 2) (Fin 2) ℝ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (htr : M.trace = 0) (hdet : M.det = 0) :
    (N.trace < 0 → 0 < mixedDet M N → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 →
        LTI.SchurStable P) ∧
    (mixedDet M N < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 →
        ∃ μ ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  set K₄ := 2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C with hK₄
  set K₃ := 2 * C + T * |mixedDet M N| + K₄ with hK₃
  have hK₄0 : 0 ≤ K₄ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hL0 : 0 ≤ 2 * (‖N‖ + C) := by positivity
  have hdet1 : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, (1 + P).det = 1 + P.det + P.trace := fun P => by
    rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Averaging.det_smul_one_add]; ring
  refine ⟨fun hN hm => ?_, fun hm => ?_⟩
  · filter_upwards [eventually_small (neg_pos.2 hN) hK₃0, eventually_small (mul_pos hT hm) hK₄0,
      eventually_small one_pos hL0, self_mem_nhdsWithin] with ε ⟨h1, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩
      (hε : 0 < ε) P hP
    obtain ⟨et, ed, ei⟩ := edge_estimates hT.le hC htr hdet hε h1 hP
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε3 : 0 < ε ^ 3 := by positivity
    have hdlt : P.det < 1 := by
      have := (abs_le.1 ed).2
      have : ε ^ 2 * N.trace + K₃ * ε ^ 3 < 0 := by
        have : ε ^ 2 * (N.trace + ε * K₃) < 0 := mul_neg_of_pos_of_neg hε2 (by linarith)
        nlinarith
      linarith
    have htneg : P.trace < 0 := by
      have := (abs_le.1 et).2
      linarith
    have hipos : 0 < (1 + P).det := by
      have := (abs_le.1 ei).1
      have : 0 < ε ^ 3 * (T * mixedDet M N - ε * K₄) := mul_pos hε3 (by linarith)
      nlinarith
    rw [Periodic.schurStable_iff_abs_trace_lt hdlt, abs_of_neg htneg]
    rw [hdet1] at hipos
    linarith
  · filter_upwards [eventually_small (neg_pos.2 (mul_neg_of_pos_of_neg hT hm)) hK₄0,
      eventually_small one_pos hL0, self_mem_nhdsWithin] with ε ⟨h1, hb⟩ ⟨_, hc⟩
      (hε : 0 < ε) P hP
    obtain ⟨et, -, ei⟩ := edge_estimates hT.le hC htr hdet hε h1 hP
    have hε3 : 0 < ε ^ 3 := by positivity
    have htneg : P.trace < 0 := by
      have := (abs_le.1 et).2
      linarith
    have hineg : (1 + P).det < 0 := by
      have := (abs_le.1 ei).2
      have : ε ^ 3 * (T * mixedDet M N + ε * K₄) < 0 := mul_neg_of_pos_of_neg hε3 (by linarith)
      nlinarith
    rw [hdet1] at hineg
    obtain ⟨r, hr, hr1⟩ := Periodic.exists_real_eig_of_lt (P := P)
      (by rw [abs_of_neg htneg]; linarith)
    exact ⟨r, hr, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hr1⟩

/-- A nilpotent first-order block: `tr G₁ = det G₁ = 0` gives `taylorN T G₁ G₂ = T G₂`. -/
@[tmio T, powerlib_foundation] theorem taylorN_of_nilpotent (T : ℝ)
    {G₁ : Matrix (Fin 2) (Fin 2) ℝ} (G₂ : Matrix (Fin 2) (Fin 2) ℝ) (htr : G₁.trace = 0)
    (hdet : G₁.det = 0) : taylorN T G₁ G₂ = T • G₂ := by
  have h := Criteria.sq_eq_trace_smul_sub_det_smul_fin_two G₁
  rw [htr, hdet, zero_smul, zero_smul, sub_zero, sq] at h
  rw [BlockThirdOrderClosedForm.taylorN, h, smul_zero, add_zero]

/-! ## Blocks -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The block monodromy on the centre's edge.** Let `ρ(E) < 1`, `T > 0`, `C ≥ 0` and
`tr G₁ = det G₁ = 0`. For all small `ε > 0` and every block matrix with
`‖P + I + εT G₁ + ε² taylorN T G₁ G₂‖ ≤ Cε³`, `‖Q‖ ≤ Cε²`, `‖R‖ ≤ Cε³`, `‖S − E‖ ≤ Cε`:
`tr G₂ < 0` and `mixedDet(G₁, G₂) > 0` put every eigenvalue inside the unit circle, and
`mixedDet(G₁, G₂) < 0` gives an eigenvalue of modulus `> 1`. -/
@[tmio T, powerlib_foundation] theorem block_edge {T : ℝ} (hT : 0 < T)
    {G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ} (htr : G₁.trace = 0) (hdet : G₁.det = 0)
    {E : Matrix Y Y ℝ} (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ}
    (hC : 0 ≤ C) :
    (G₂.trace < 0 → 0 < mixedDet G₁ G₂ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
    (mixedDet G₁ G₂ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  set N := taylorN T G₁ G₂ with hN
  have hNe : N = T • G₂ := taylorN_of_nilpotent T G₂ htr hdet
  have hNtr : N.trace = T * G₂.trace := by rw [hNe, Matrix.trace_smul, smul_eq_mul]
  have hNm : mixedDet G₁ N = T * mixedDet G₁ G₂ := by
    rw [hNe, Boundary.mixedDet_smul_right]
  set g := ‖G₁‖ with hg
  set nN := ‖N‖ with hnN
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := C + T * g + nN) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  set C' := C + 2 * κ * C ^ 2 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  -- the decoupled critical block keeps the expansion, the lower block stays near `E`
  have hdec : ∀ ε, 0 < ε → ε ≤ min 1 ε₀ →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ X : Matrix Y (Fin 2) ℝ, S * X - X * P = R - X * Q * X ∧
        ‖(P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ ≤ C' * ε ^ 3 ∧
        ‖S + X * Q - E‖ ≤ C' * ε := by
    intro ε hε hε₁ P Q R S hP hQ hR hS
    have hε1 : ε ≤ 1 := hε₁.trans (min_le_left _ _)
    have hεε₀ : ε ≤ ε₀ := hε₁.trans (min_le_right _ _)
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have hP1 : ‖P + 1‖ ≤ (C + T * g + nN) * ε := by
      have e : P + 1 = (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - ((ε * T) • G₁ + ε ^ 2 • N) := by
        abel
      have h2 := norm_add_le ((ε * T) • G₁) (ε ^ 2 • N)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at h2
      have h1 := norm_sub_le (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) ((ε * T) • G₁ + ε ^ 2 • N)
      rw [← e] at h1
      have h3 : C * ε ^ 3 ≤ C * ε := mul_le_mul_of_nonneg_left (hε3.trans hε2) hC
      have h4 : ε ^ 2 * nN ≤ ε * nN := mul_le_mul_of_nonneg_right hε2 (norm_nonneg _)
      nlinarith
    obtain ⟨-, -, X, hX, hXb⟩ := hric ε hε hεε₀ P Q R S hP1 (hQ.trans (by nlinarith))
      (hR.trans (by nlinarith)) hS
    have hQX : ‖Q * X‖ ≤ 2 * κ * C ^ 2 * ε ^ 3 :=
      calc ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := Matrix.linfty_opNorm_mul Q X
        _ ≤ (C * ε ^ 2) * (2 * κ * C * ε) := mul_le_mul hQ hXb (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
    have hXQ : ‖X * Q‖ ≤ 2 * κ * C ^ 2 * ε ^ 3 :=
      calc ‖X * Q‖ ≤ ‖X‖ * ‖Q‖ := Matrix.linfty_opNorm_mul X Q
        _ ≤ (2 * κ * C * ε) * (C * ε ^ 2) := mul_le_mul hXb hQ (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
    refine ⟨X, hX, ?_, ?_⟩
    · have e : (P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N =
          (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - Q * X := by abel
      rw [e]
      calc ‖(P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - Q * X‖ ≤
            ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ + ‖Q * X‖ := norm_sub_le _ _
        _ ≤ C * ε ^ 3 + 2 * κ * C ^ 2 * ε ^ 3 := add_le_add hP hQX
        _ = C' * ε ^ 3 := by rw [hC']; ring
    · have e : S + X * Q - E = (S - E) + X * Q := by abel
      rw [e]
      have h3 : 2 * κ * C ^ 2 * ε ^ 3 ≤ 2 * κ * C ^ 2 * ε :=
        mul_le_mul_of_nonneg_left (hε3.trans hε2) (by positivity)
      calc ‖(S - E) + X * Q‖ ≤ ‖S - E‖ + ‖X * Q‖ := norm_add_le _ _
        _ ≤ C * ε + 2 * κ * C ^ 2 * ε := by linarith
        _ = C' * ε := by rw [hC']; ring
  have hmin : 0 < min 1 ε₀ := lt_min one_pos hε₀
  obtain ⟨st, un⟩ := edge_jury hT hC'0 htr hdet (N := N)
  refine ⟨fun hneg hpos => ?_, fun hneg => ?_⟩
  · obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    have hst := st (by rw [hNtr]; exact mul_neg_of_pos_of_neg hT hneg)
      (by rw [hNm]; exact mul_pos hT hpos)
    filter_upwards [hst, Ioo_mem_nhdsGT (lt_min hmin (div_pos hη (by positivity :
      (0 : ℝ) < C' + 1)))] with ε hε ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS μ hμ
    have hε₁ : ε ≤ min 1 ε₀ := (h1.trans_le (min_le_left _ _)).le
    have hεη : ε * (C' + 1) < η := by
      have := h1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    obtain ⟨X, hX, hPX, hSX⟩ := hdec ε h0 hε₁ P Q R S hP hQ hR hS
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX] at hμ
    rcases hμ with hμ | hμ
    · obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
      exact hε _ hPX μ v hv hMv
    · have hSη : ‖S + X * Q - E‖ ≤ η := by nlinarith
      exact (hin _ hSη μ hμ).trans hc1
  · have hun := un (by rw [hNm]; exact mul_neg_of_pos_of_neg hT hneg)
    filter_upwards [hun, Ioo_mem_nhdsGT hmin] with ε hε ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS
    obtain ⟨X, hX, hPX, -⟩ := hdec ε h0 h1.le P Q R S hP hQ hR hS
    obtain ⟨μ, hμ, h1⟩ := hε _ hPX
    exact ⟨μ, by rw [BlockDecoupling.spectrum_decoupled P Q R S hX]; exact Or.inl hμ, h1⟩

/-! ## Cores and physical coordinates -/

/-- **A core on the centre's edge.** For `fullN 0 0 ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`,
`ρ(e^{TA_s}) < 1`) with harmonic data `D = coreData ω A_s A₁ B`, `Re a₁ = 0` and `|b₁| = |a₁|`
(the first-order slow flow nilpotent): `secondM D < 0` gives Floquet instability, and
`Re a₂ < 0` with `secondM D > 0` puts every Floquet multiplier inside the unit circle, for all
small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem core_centre_edge {ω : ℝ} (hω : 0 < ω) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As A B).a1.re = 0)
    (hab : ‖(coreData ω As A B).b1‖ = ‖(coreData ω As A B).a1‖) :
    (secondM (coreData ω As A B) < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω)) ∧
    ((coreData ω As A B).a2.re < 0 → 0 < secondM (coreData ω As A B) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨C, Q₂, S₁, hC, hsub⟩ := ThirdOrderIdentification.subbundle_blocks hω As A B hρ
  set N₃ := BlockThirdOrderClosedForm.taylorN3 T (subG₁ D) (subG₂ D)
    (ThirdOrderIdentification.subG₃ D) with hN₃
  set Cb := C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖ with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have htr : (subG₁ D).trace = 0 := by
    rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.trace_realify2, hre, mul_zero]
  have hdet : (subG₁ D).det = 0 := by
    rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.det_realify2, hab, sub_self]
  have htr2 : (subG₂ D).trace = 2 * D.a2.re := by
    rw [ThirdOrderIdentification.subG₂, BlockThirdOrderClosedForm.trace_realify2]
  have hm2 : mixedDet (subG₁ D) (subG₂ D) = 2 * secondM D := by
    rw [ThirdOrderIdentification.subG₁, ThirdOrderIdentification.subG₂,
      BlockThirdOrderClosedForm.mixedDet_realify2, secondM]
    ring
  obtain ⟨hst, hun⟩ := block_edge hT htr hdet (G₂ := subG₂ D)
    (E := BlockAveraging.expS As T) hρ hCb0
  have hconv := ZeroDamping.subbundle_bounds (T := T) hC (subG₁ D)
    (taylorN T (subG₁ D) (subG₂ D)) N₃ Q₂ (BlockAveraging.expS As T) S₁
  refine ⟨fun hneg => ?_, fun hneg hpos => ?_⟩
  · filter_upwards [hun (by rw [hm2]; linarith), hsub, Ioo_mem_nhdsGT one_pos] with
      ε hε hs ⟨h0, h1⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, heq, hP, hQ, hR, hS⟩ := hs
    obtain ⟨b1, b2, b3, b4⟩ := hconv ε h0 h1.le P Q R S hP hQ hR hS
    obtain ⟨μ, hμ, h1⟩ := hε P Q R S b1 b2 b3 b4
    refine ⟨μ, ?_, h1⟩
    have hm : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    rw [hm]
    exact (Set.ext_iff.1 (BlockAveraging.spectrum_conj hWm hWi _) _).2 hμ
  · filter_upwards [hst (by rw [htr2]; linarith) (by rw [hm2]; linarith), hsub,
      Ioo_mem_nhdsGT one_pos] with ε hε hs ⟨h0, h1⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, heq, hP, hQ, hR, hS⟩ := hs
    obtain ⟨b1, b2, b3, b4⟩ := hconv ε h0 h1.le P Q R S hP hQ hR hS
    intro μ v hv hMv
    have hm : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    rw [hm] at hMv
    obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hWm hWi hv hMv
    exact hε P Q R S b1 b2 b3 b4 μ (LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨_, hw, hw'⟩)

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The centre's edge in physical coordinates.** For `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` with real
modal coordinates `P`, `Q = P⁻¹` (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`,
`ρ(e^{TA_s}) < 1`) and the harmonic data `D` of the modal core with `Re a₁ = 0` and
`|b₁| = |a₁|`: `secondM D < 0` gives Floquet instability, and `Re a₂ < 0` with `secondM D > 0`
puts every Floquet multiplier inside the unit circle, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_centre_edge {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re = 0)
    (hab : ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).b1‖ = ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).a1‖) :
    (secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ((coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)).a2.re < 0 →
      0 < secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  obtain ⟨c1, c2⟩ := core_centre_edge hω As _ _ hρ hre hab
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  exact ⟨fun h => t2 (c1 h), fun h hb => t1 (c2 h hb)⟩

end Physical

end powerlib.ParametricResonance.CentreEdge
