import theorem.ParametricResonance.BlockDecoupling

/-! # The critical factor of a block monodromy: its expansion is basis independent

`BlockDecoupling.decoupled_block_third` reduces a block matrix `Φ = [[P, Q], [R, S]]` on
`Fin 2 ⊕ Y` with the expansions of `BlockDecoupling.block_boundary_third`
(`P = −(I + εT M + ε² N + ε³ N₃) + O(ε⁴)`, `Q = εQ₁ + ε²Q₂ + O(ε³)`, `R = εR₁ + ε²R₂ + O(ε³)`,
`S = E + εS₁ + O(ε²)`, `ρ(E) < 1`) to the exactly decoupled critical block `P − Q X = −(I + A)`,
`A = εT M + ε² N_eff + ε³ N_eff3 + O(ε⁴)`. Its characteristic polynomial is the monic factor of
`charpoly Φ` whose roots lie near `−1`; it depends on `Φ` only through its spectrum, not on the
basis in which `Φ` is written. The decisive quantities of the boundary tests are coefficients of
this factor: `tr A = εT tr M + ε² tr N_eff + ε³ tr N_eff3 + O(ε⁴)` and
`det A = ε²T² det M + ε³T mixedDet(M, N_eff) + ε⁴ K_eff + O(ε⁵)`,
`K_eff = det N_eff + T mixedDet(M, N_eff3)`. This file proves:

* `monic_factor_unique`: a monic factor of a complex polynomial is fixed by a region that
  contains all its roots and no root of the cofactor;
* `coeffs_eq_zero`, `coefficients_unique`: the coefficients of an expansion are unique; two
  `2 × 2` expansions `−(I + εT M + ε² N + ε³ N₃) + O(ε⁴)` with equal trace and determinant for all
  small `ε > 0` have `tr M = tr M'`, `det M = det M'`, `tr N = tr N'`,
  `mixedDet(M, N) = mixedDet(M', N')`, `tr N₃ = tr N₃'` and
  `det N + T mixedDet(M, N₃) = det N' + T mixedDet(M', N₃')`;
* `critical_coefficients_unique`: two block forms of one matrix (equal characteristic
  polynomials, e.g. `Φ' = W⁻¹ Φ W` for any invertible `W` depending on `ε`) have effective
  matrices with the same `tr M`, `det M`, `tr N_eff`, `mixedDet(M, N_eff)`, `tr N_eff3` and `K_eff`;
* `critical_multiplier_third`: on `det M = 0 > tr M`, `mixedDet(M, N_eff) = 0` the block matrix
  has a real eigenvalue `μ_c = −1 − (K_eff/(T tr M)) ε³ + O(ε⁴)`: the quantity decided by
  `BlockDecoupling.block_boundary_third` is the `ε³` coefficient of the critical multiplier, as
  `mixedDet(M, N_eff)` is its `ε²` coefficient (`BlockCritical.block_boundary_multipliers`).

Two criteria derived from different block forms of one monodromy therefore have the same decisive
quantities, not only the same signs; for the Picard frame form and the subbundle form of a block
core this is `theorem/ParametricResonance/ThirdOrderIdentification.lean`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` and `Fin 2 ⊕ Y'` (`Y`, `Y'` finite) with the
  operator `L∞` norm; the expansions of `BlockDecoupling.block_boundary_third` with a constant `C`
  uniform in `ε`, `T ≠ 0` (`T > 0` for the multiplier), `ρ(E) < 1`, `ρ(E') < 1`; equality of the
  characteristic polynomials for all small `ε > 0`.
* Only invariants are determined: the effective matrices depend on the basis (conjugating the
  critical block by `I + εW`, `W` a `2 × 2` matrix, replaces `N` by `N + T(MW − WM)`, which has
  the same trace and the same `mixedDet` with `M`); `tr M`, `det M`, `tr N_eff`,
  `mixedDet(M, N_eff)`, `tr N_eff3` and `K_eff` are all the basis-free quantities
  (`EffectiveMatrixIdentification.third_order_invariants_complete`).
* The multiplier statement gives a real eigenvalue and its expansion; that it is the only
  multiplier of its cluster, and a simple one, is `ClusterMultiplicity.block_cluster_simple`.
* Generic mathematics; no model family.

Source: the wave-10 question of this library (the identification of
`BlockThirdOrderClosedForm.thirdK` with `BlockThirdOrder.frameThird` and of
`BlockThirdOrderClosedForm.secondM` with `BlockCoreClosedForm.blockMixed`); the total projection of
an eigenvalue group and the reduction process (Kato, *Perturbation Theory for Linear Operators*,
Ch. II); uniqueness of asymptotic expansions; `BlockDecoupling.decoupled_block_third`,
`BlockDecoupling.charpoly_decoupled`, `BlockDecoupling.charpoly_decoupled_complex`,
`BlockDecoupling.lower_block_inside`, `ThirdOrder.det_expansion_four`
(`theorem/ParametricResonance/BlockDecoupling.lean`,
`theorem/ParametricResonance/ThirdOrderBoundary.lean`).

Results.
* `monic_factor_unique` — the monic factor with its roots in a region.
* `coeffs_eq_zero`, `coefficients_unique` — uniqueness of the coefficients.
* `critical_coefficients_unique` — two block forms of one matrix.
* `critical_multiplier_third` — the critical multiplier to third order.

Corrections.
None: an extension (the basis independence of the decisive quantities, and the `ε³` coefficient
of the critical multiplier).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CriticalExpansion

open Matrix Complex Set Filter Topology Polynomial
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)

/-! ## Monic factors and expansion coefficients -/

section Uniqueness

/-- **A monic factor is fixed by where its roots lie.** If `p₁ q₁ = p₂ q₂` for monic complex
polynomials, every root of `p₁` and of `p₂` lies in a set `U` and no root of `q₁` or of `q₂` does,
then `p₁ = p₂` (both are `∏ (X − z)` over the roots of `p₁ q₁` in `U`, with multiplicity). -/
@[tmio T, powerlib_foundation] theorem monic_factor_unique {p₁ q₁ p₂ q₂ : ℂ[X]}
    (hp₁ : p₁.Monic) (hq₁ : q₁.Monic) (hp₂ : p₂.Monic) (hq₂ : q₂.Monic) (h : p₁ * q₁ = p₂ * q₂)
    (U : Set ℂ) (hU₁ : ∀ z, p₁.IsRoot z → z ∈ U) (hU₂ : ∀ z, p₂.IsRoot z → z ∈ U)
    (hV₁ : ∀ z, q₁.IsRoot z → z ∉ U) (hV₂ : ∀ z, q₂.IsRoot z → z ∉ U) : p₁ = p₂ := by
  classical
  have hr : ∀ {p q : ℂ[X]}, p.Monic → q.Monic → (∀ z, p.IsRoot z → z ∈ U) →
      (∀ z, q.IsRoot z → z ∉ U) → (p * q).roots.filter (· ∈ U) = p.roots := by
    intro p q hp hq hpU hqU
    rw [roots_mul (hp.mul hq).ne_zero, Multiset.filter_add,
      Multiset.filter_eq_self.mpr (fun z hz => hpU z ((mem_roots hp.ne_zero).mp hz)),
      Multiset.filter_eq_nil.mpr (fun z hz => hqU z ((mem_roots hq.ne_zero).mp hz)), add_zero]
  have hroots : p₁.roots = p₂.roots := by
    rw [← hr hp₁ hq₁ hU₁ hV₁, h, hr hp₂ hq₂ hU₂ hV₂]
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp₁ IsAlgClosed.card_roots_eq_natDegree,
    ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp₂ IsAlgClosed.card_roots_eq_natDegree,
    hroots]

/-- A real number bounded by `L ε` for all small `ε > 0` is zero. -/
@[tmio T, powerlib_foundation] private theorem eq_zero_of_abs_le_mul {a L : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a| ≤ L * ε) : a = 0 := by
  have hg : Tendsto (fun ε : ℝ => L * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ => L * ε := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  exact abs_nonpos_iff.mp (ge_of_tendsto hg h)

/-- **The coefficients of an expansion are unique.** If `|a + bε + cε²| ≤ Kε³` for all small
`ε > 0`, then `a = b = c = 0`. -/
@[tmio T, powerlib_foundation] theorem coeffs_eq_zero {a b c K : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a + b * ε + c * ε ^ 2| ≤ K * ε ^ 3) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a + b * ε + c * ε ^ 2| ≤ K * ε ^ 3 ∧ 0 < ε ∧ ε < 1 := by
    filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε h1 h2
    exact ⟨h1, h2⟩
  have ha : a = 0 := by
    refine eq_zero_of_abs_le_mul (L := |K| + |b| + |c|) ?_
    filter_upwards [hev] with ε ⟨hu, h0, h1⟩
    have e2 : ε ^ 2 ≤ ε := by nlinarith
    have e3 : ε ^ 3 ≤ ε := by nlinarith
    have hK1 : K * ε ^ 3 ≤ |K| * ε :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left e3 (abs_nonneg K))
    have hb1 := abs_le.mp (show |b * ε| ≤ |b| * ε by rw [abs_mul, abs_of_pos h0])
    have hc1 := abs_le.mp (show |c * ε ^ 2| ≤ |c| * ε by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0.le 2)]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg c))
    have hu' := abs_le.mp hu
    rw [abs_le]
    constructor <;> nlinarith
  subst ha
  have hb : b = 0 := by
    refine eq_zero_of_abs_le_mul (L := |K| + |c|) ?_
    filter_upwards [hev] with ε ⟨hu, h0, h1⟩
    have e2 : ε ^ 2 ≤ ε := by nlinarith
    have hu' : |b + c * ε| ≤ K * ε ^ 2 := by
      have e : (0 : ℝ) + b * ε + c * ε ^ 2 = ε * (b + c * ε) := by ring
      rw [e, abs_mul, abs_of_pos h0] at hu
      have : ε * |b + c * ε| ≤ ε * (K * ε ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h0
    have hK1 : K * ε ^ 2 ≤ |K| * ε :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left e2 (abs_nonneg K))
    have hc1 := abs_le.mp (show |c * ε| ≤ |c| * ε by rw [abs_mul, abs_of_pos h0])
    have hu'' := abs_le.mp hu'
    rw [abs_le]
    constructor <;> nlinarith
  subst hb
  refine ⟨rfl, rfl, eq_zero_of_abs_le_mul (L := |K|) ?_⟩
  filter_upwards [hev] with ε ⟨hu, h0, h1⟩
  have e : (0 : ℝ) + 0 * ε + c * ε ^ 2 = ε ^ 2 * c := by ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg h0.le 2)] at hu
  have : ε ^ 2 * |c| ≤ ε ^ 2 * (K * ε) := by nlinarith
  exact (le_of_mul_le_mul_left this (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) h0.le)

end Uniqueness

/-! ## `2 × 2` estimates -/

section TwoByTwo

@[tmio T, powerlib_foundation] private theorem abs_trace_le (R : Matrix (Fin 2) (Fin 2) ℝ) :
    |R.trace| ≤ 2 * ‖R‖ := by
  rw [Matrix.trace_fin_two]
  have h0 := abs_le.mp (Averaging.entry_le_norm R 0 0)
  have h1 := abs_le.mp (Averaging.entry_le_norm R 1 1)
  rw [abs_le]; constructor <;> linarith

@[tmio T, powerlib_foundation] private theorem abs_mul_entry_le (X R : Matrix (Fin 2) (Fin 2) ℝ)
    (i j k l : Fin 2) : |X i j * R k l| ≤ ‖X‖ * ‖R‖ := by
  rw [abs_mul]
  exact mul_le_mul (Averaging.entry_le_norm X i j) (Averaging.entry_le_norm R k l) (abs_nonneg _)
    (norm_nonneg _)

@[tmio T, powerlib_foundation] private theorem abs_det_le (R : Matrix (Fin 2) (Fin 2) ℝ) :
    |R.det| ≤ 2 * ‖R‖ ^ 2 := by
  rw [Matrix.det_fin_two]
  have h1 := abs_le.mp (abs_mul_entry_le R R 0 0 1 1)
  have h2 := abs_le.mp (abs_mul_entry_le R R 0 1 1 0)
  rw [abs_le]; constructor <;> nlinarith

@[tmio T, powerlib_foundation] private theorem mixedDet_entries (X R : Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDet X R = X 0 0 * R 1 1 + X 1 1 * R 0 0 - X 0 1 * R 1 0 - X 1 0 * R 0 1 := by
  simp [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

@[tmio T, powerlib_foundation] private theorem abs_mixedDet_le (X R : Matrix (Fin 2) (Fin 2) ℝ) :
    |mixedDet X R| ≤ 4 * (‖X‖ * ‖R‖) := by
  rw [mixedDet_entries]
  have h1 := abs_le.mp (abs_mul_entry_le X R 0 0 1 1)
  have h2 := abs_le.mp (abs_mul_entry_le X R 1 1 0 0)
  have h3 := abs_le.mp (abs_mul_entry_le X R 0 1 1 0)
  have h4 := abs_le.mp (abs_mul_entry_le X R 1 0 0 1)
  rw [abs_le]; constructor <;> linarith

@[tmio T, powerlib_foundation] private theorem trace_poly (T ε : ℝ)
    (M N N₃ : Matrix (Fin 2) (Fin 2) ℝ) :
    ((ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃).trace =
      ε * T * M.trace + ε ^ 2 * N.trace + ε ^ 3 * N₃.trace := by
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

@[tmio T, powerlib_foundation] private theorem det_poly (T ε : ℝ)
    (M N N₃ : Matrix (Fin 2) (Fin 2) ℝ) :
    ((ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃).det =
      ε ^ 2 * (T ^ 2 * M.det) + ε ^ 3 * (T * mixedDet M N) +
        ε ^ 4 * (N.det + T * mixedDet M N₃) + ε ^ 5 * mixedDet N N₃ + ε ^ 6 * N₃.det := by
  simp only [Matrix.det_fin_two, mixedDet, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

@[tmio T, powerlib_foundation] private theorem trace_shift (X R : Matrix (Fin 2) (Fin 2) ℝ) :
    (R - 1 - X).trace = R.trace - 2 - X.trace := by
  simp [Matrix.trace_sub]

@[tmio T, powerlib_foundation] private theorem det_shift (X R : Matrix (Fin 2) (Fin 2) ℝ) :
    (R - 1 - X).det = 1 + X.trace - R.trace + X.det - mixedDet X R + R.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, mixedDet, Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[tmio T, powerlib_foundation] private theorem norm_poly_le {T ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (M N N₃ : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖(ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ (|T| * ‖M‖ + ‖N‖ + ‖N₃‖) * ε := by
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg h0, abs_of_nonneg (pow_nonneg h0 2), abs_of_nonneg (pow_nonneg h0 3)]
  have e2 : ε ^ 2 ≤ ε := by nlinarith
  have e3 : ε ^ 3 ≤ ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right e2 (norm_nonneg N),
    mul_le_mul_of_nonneg_right e3 (norm_nonneg N₃)]

set_option maxHeartbeats 1000000 in
/-- **The expansion of a `2 × 2` block is fixed by its trace and determinant.** If for all small
`ε > 0` there are `2 × 2` matrices `P`, `P'` with `tr P = tr P'`, `det P = det P'` and
`P = −(I + εT M + ε² N + ε³ N₃) + O(ε⁴)`, `P' = −(I + εT M' + ε² N' + ε³ N₃') + O(ε⁴)` (`T ≠ 0`,
constant `K`), then the invariants of the coefficients that the trace (to `ε³`) and the
determinant (to `ε⁴`) of `−P − I` carry agree: `tr M = tr M'`, `det M = det M'`, `tr N = tr N'`,
`mixedDet(M, N) = mixedDet(M', N')`, `tr N₃ = tr N₃'` and
`det N + T mixedDet(M, N₃) = det N' + T mixedDet(M', N₃')`. -/
@[tmio T, powerlib_foundation] theorem coefficients_unique {T K : ℝ} (hT : T ≠ 0)
    {M N N₃ M' N' N₃' : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P P' : Matrix (Fin 2) (Fin 2) ℝ,
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ K * ε ^ 4 ∧
      ‖P' + 1 + (ε * T) • M' + ε ^ 2 • N' + ε ^ 3 • N₃'‖ ≤ K * ε ^ 4 ∧
      P.trace = P'.trace ∧ P.det = P'.det) :
    M.trace = M'.trace ∧ M.det = M'.det ∧ N.trace = N'.trace ∧
      mixedDet M N = mixedDet M' N' ∧ N₃.trace = N₃'.trace ∧
      N.det + T * mixedDet M N₃ = N'.det + T * mixedDet M' N₃' := by
  set L := |T| * ‖M‖ + ‖N‖ + ‖N₃‖ with hL
  set L' := |T| * ‖M'‖ + ‖N'‖ + ‖N₃'‖ with hL'
  have hL0 : 0 ≤ L := by positivity
  have hL0' : 0 ≤ L' := by positivity
  set Kt := 4 * K with hKt
  set Kd := 4 * K ^ 2 + 4 * K * (L + L') with hKd
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧
      |ε * T * (M.trace - M'.trace) + ε ^ 2 * (N.trace - N'.trace) +
        ε ^ 3 * (N₃.trace - N₃'.trace)| ≤ Kt * ε ^ 4 ∧
      |ε ^ 2 * (T ^ 2 * (M.det - M'.det)) + ε ^ 3 * (T * (mixedDet M N - mixedDet M' N')) +
        ε ^ 4 * ((N.det + T * mixedDet M N₃) - (N'.det + T * mixedDet M' N₃')) +
        ε ^ 5 * (mixedDet N N₃ - mixedDet N' N₃') + ε ^ 6 * (N₃.det - N₃'.det)| ≤ Kd * ε ^ 5 := by
    filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε ⟨P, P', hP, hP', htr,
      hdet⟩ ⟨h0, h1⟩
    refine ⟨h0, h1, ?_, ?_⟩
    · set X := (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ with hX
      set X' := (ε * T) • M' + ε ^ 2 • N' + ε ^ 3 • N₃' with hX'
      set R := P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ with hR
      set R' := P' + 1 + (ε * T) • M' + ε ^ 2 • N' + ε ^ 3 • N₃' with hR'
      have hPR : P = R - 1 - X := by rw [hR, hX]; abel
      have hPR' : P' = R' - 1 - X' := by rw [hR', hX']; abel
      rw [hPR, hPR', trace_shift, trace_shift] at htr
      have e := trace_poly T ε M N N₃
      have e' := trace_poly T ε M' N' N₃'
      rw [← hX] at e
      rw [← hX'] at e'
      have hr := abs_le.mp ((abs_trace_le R).trans (mul_le_mul_of_nonneg_left hP zero_le_two))
      have hr' := abs_le.mp ((abs_trace_le R').trans (mul_le_mul_of_nonneg_left hP' zero_le_two))
      rw [abs_le]; constructor <;> nlinarith
    · set X := (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ with hX
      set X' := (ε * T) • M' + ε ^ 2 • N' + ε ^ 3 • N₃' with hX'
      set R := P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ with hR
      set R' := P' + 1 + (ε * T) • M' + ε ^ 2 • N' + ε ^ 3 • N₃' with hR'
      have hPR : P = R - 1 - X := by rw [hR, hX]; abel
      have hPR' : P' = R' - 1 - X' := by rw [hR', hX']; abel
      rw [hPR, hPR', trace_shift, trace_shift] at htr
      rw [hPR, hPR', det_shift, det_shift] at hdet
      have e := det_poly T ε M N N₃
      have e' := det_poly T ε M' N' N₃'
      rw [← hX] at e
      rw [← hX'] at e'
      have hXn : ‖X‖ ≤ L * ε := norm_poly_le h0.le h1.le M N N₃
      have hXn' : ‖X'‖ ≤ L' * ε := norm_poly_le h0.le h1.le M' N' N₃'
      have e4 : ε ^ 4 ≤ 1 := pow_le_one₀ h0.le h1.le
      have hRn : ‖R‖ ≤ K * ε ^ 4 := hP
      have hRn' : ‖R'‖ ≤ K * ε ^ 4 := hP'
      have hm : |mixedDet X R| ≤ 4 * K * L * ε ^ 5 := by
        refine (abs_mixedDet_le X R).trans ?_
        have := mul_le_mul hXn hRn (norm_nonneg _) (by positivity)
        nlinarith
      have hm' : |mixedDet X' R'| ≤ 4 * K * L' * ε ^ 5 := by
        refine (abs_mixedDet_le X' R').trans ?_
        have := mul_le_mul hXn' hRn' (norm_nonneg _) (by positivity)
        nlinarith
      have hd : |R.det| ≤ 2 * K ^ 2 * ε ^ 5 := by
        refine (abs_det_le R).trans ?_
        have h2 : ‖R‖ ^ 2 ≤ (K * ε ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRn 2
        have h3 : (K * ε ^ 4) ^ 2 ≤ K ^ 2 * ε ^ 5 := by
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le (by norm_num))
            (sq_nonneg K)
        nlinarith
      have hd' : |R'.det| ≤ 2 * K ^ 2 * ε ^ 5 := by
        refine (abs_det_le R').trans ?_
        have h2 : ‖R'‖ ^ 2 ≤ (K * ε ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRn' 2
        have h3 : (K * ε ^ 4) ^ 2 ≤ K ^ 2 * ε ^ 5 := by
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le (by norm_num))
            (sq_nonneg K)
        nlinarith
      have hm1 := abs_le.mp hm
      have hm1' := abs_le.mp hm'
      have hd1 := abs_le.mp hd
      have hd1' := abs_le.mp hd'
      rw [abs_le]; constructor <;> nlinarith
  -- the trace coefficients
  have htr : T * (M.trace - M'.trace) = 0 ∧ N.trace - N'.trace = 0 ∧
      N₃.trace - N₃'.trace = 0 := by
    refine coeffs_eq_zero (K := Kt) ?_
    filter_upwards [key] with ε ⟨h0, _, h, _⟩
    have e : ε * T * (M.trace - M'.trace) + ε ^ 2 * (N.trace - N'.trace) +
        ε ^ 3 * (N₃.trace - N₃'.trace) = ε * (T * (M.trace - M'.trace) +
          (N.trace - N'.trace) * ε + (N₃.trace - N₃'.trace) * ε ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos h0] at h
    have : ε * |T * (M.trace - M'.trace) + (N.trace - N'.trace) * ε +
        (N₃.trace - N₃'.trace) * ε ^ 2| ≤ ε * (Kt * ε ^ 3) := by
      calc _ ≤ Kt * ε ^ 4 := h
        _ = ε * (Kt * ε ^ 3) := by ring
    exact le_of_mul_le_mul_left this h0
  -- the determinant coefficients
  set D₅ := mixedDet N N₃ - mixedDet N' N₃' with hD₅
  set D₆ := N₃.det - N₃'.det with hD₆
  have hdt : T ^ 2 * (M.det - M'.det) = 0 ∧ T * (mixedDet M N - mixedDet M' N') = 0 ∧
      (N.det + T * mixedDet M N₃) - (N'.det + T * mixedDet M' N₃') = 0 := by
    refine coeffs_eq_zero (K := Kd + |D₅| + |D₆|) ?_
    filter_upwards [key] with ε ⟨h0, h1, _, h⟩
    set u := T ^ 2 * (M.det - M'.det) + T * (mixedDet M N - mixedDet M' N') * ε +
      ((N.det + T * mixedDet M N₃) - (N'.det + T * mixedDet M' N₃')) * ε ^ 2 with hu
    have e : ε ^ 2 * (T ^ 2 * (M.det - M'.det)) + ε ^ 3 * (T * (mixedDet M N - mixedDet M' N')) +
        ε ^ 4 * ((N.det + T * mixedDet M N₃) - (N'.det + T * mixedDet M' N₃')) +
        ε ^ 5 * D₅ + ε ^ 6 * D₆ = ε ^ 2 * (u + D₅ * ε ^ 3 + D₆ * ε ^ 4) := by
      rw [hu]; ring
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg h0.le 2)] at h
    have h' : |u + D₅ * ε ^ 3 + D₆ * ε ^ 4| ≤ Kd * ε ^ 3 := by
      have : ε ^ 2 * |u + D₅ * ε ^ 3 + D₆ * ε ^ 4| ≤ ε ^ 2 * (Kd * ε ^ 3) := by
        calc _ ≤ Kd * ε ^ 5 := h
          _ = ε ^ 2 * (Kd * ε ^ 3) := by ring
      exact le_of_mul_le_mul_left this (by positivity)
    have e43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
    have h5 := abs_le.mp (show |D₅ * ε ^ 3| ≤ |D₅| * ε ^ 3 by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0.le 3)])
    have h6 := abs_le.mp (show |D₆ * ε ^ 4| ≤ |D₆| * ε ^ 3 by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0.le 4)]
      exact mul_le_mul_of_nonneg_left e43 (abs_nonneg _))
    have h'' := abs_le.mp h'
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨h1, h2, h3⟩ := htr
  obtain ⟨h4, h5, h6⟩ := hdt
  refine ⟨?_, ?_, by linarith, ?_, by linarith, by linarith⟩
  · have := (mul_eq_zero.mp h1).resolve_left hT; linarith
  · have := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 hT); linarith
  · have := (mul_eq_zero.mp h5).resolve_left hT; linarith

end TwoByTwo

/-! ## Two block forms of one monodromy -/

section Blocks

variable {Y Y' : Type*} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- An eigenvalue `z` of a complexified `2 × 2` block `B` satisfies `|z + 1| ≤ ‖B + I‖`. -/
@[tmio T, powerlib_foundation] private theorem norm_add_one_le {B : Matrix (Fin 2) (Fin 2) ℝ}
    {z : ℂ} (hz : z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ))) : ‖z + 1‖ ≤ ‖B + 1‖ := by
  obtain ⟨v, hv, hBv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hz
  have hmap : (B + 1).map (algebraMap ℝ ℂ) = B.map (algebraMap ℝ ℂ) + 1 := by
    rw [Matrix.map_add _ (map_add (algebraMap ℝ ℂ)), Matrix.map_one _ (map_zero _) (map_one _)]
  have hev : (B + 1).map (algebraMap ℝ ℂ) *ᵥ v = (z + 1) • v := by
    rw [hmap, Matrix.add_mulVec, Matrix.one_mulVec, hBv, add_smul, one_smul]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := linfty_opNorm_mulVec ((B + 1).map (algebraMap ℝ ℂ)) v
  rw [hev, norm_smul, BlockAveraging.norm_map_real] at h
  exact le_of_mul_le_mul_right h hvn

set_option maxHeartbeats 2000000 in
/-- **Two block forms of one matrix have the same critical expansion.** Let, for all small
`ε > 0`, `Φ = [[P, Q], [R, S]]` on `Fin 2 ⊕ Y` and `Φ' = [[P', Q'], [R', S']]` on `Fin 2 ⊕ Y'` have
the same characteristic polynomial (e.g. `Φ'` the matrix `Φ` in another basis), with the
expansions of `BlockDecoupling.block_boundary_third`:
`P = −(I + εT M + ε² N + ε³ N₃) + O(ε⁴)`, `Q = εQ₁ + ε²Q₂ + O(ε³)`, `R = εR₁ + ε²R₂ + O(ε³)`,
`S = E + εS₁ + O(ε²)`, `ρ(E) < 1`, and the same for the primed blocks (`T ≠ 0`, constant `C`).
Then the effective matrices `N_eff = N + Q₁(I + E)⁻¹R₁`,
`N_eff3 = BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁` of the two forms carry the same
invariants: `tr M = tr M'`, `det M = det M'`, `tr N_eff = tr N_eff'`,
`mixedDet(M, N_eff) = mixedDet(M', N_eff')`, `tr N_eff3 = tr N_eff3'` and
`K_eff = det N_eff + T mixedDet(M, N_eff3) = K_eff'`. (The exactly decoupled critical blocks
`P − Q X`, `P' − Q' X'` of `BlockDecoupling.decoupled_block_third` are the monic factor of the
common characteristic polynomial with the roots near `−1`, `monic_factor_unique`, so they have the
same trace and determinant; `coefficients_unique`.) -/
@[tmio T, powerlib_foundation] theorem critical_coefficients_unique {T : ℝ} (hT : T ≠ 0)
    {M N N₃ : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ Q₂ : Matrix (Fin 2) Y ℝ}
    {R₁ R₂ : Matrix Y (Fin 2) ℝ} {E S₁ : Matrix Y Y ℝ}
    {M' N' N₃' : Matrix (Fin 2) (Fin 2) ℝ} {Q₁' Q₂' : Matrix (Fin 2) Y' ℝ}
    {R₁' R₂' : Matrix Y' (Fin 2) ℝ} {E' S₁' : Matrix Y' Y' ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hρ' : spectralRadius ℂ (E'.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ) (P' : Matrix (Fin 2) (Fin 2) ℝ)
      (Q' : Matrix (Fin 2) Y' ℝ) (R' : Matrix Y' (Fin 2) ℝ) (S' : Matrix Y' Y' ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 ∧
      ‖Q - ε • Q₁ - ε ^ 2 • Q₂‖ ≤ C * ε ^ 3 ∧ ‖R - ε • R₁ - ε ^ 2 • R₂‖ ≤ C * ε ^ 3 ∧
      ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 ∧
      ‖P' + 1 + (ε * T) • M' + ε ^ 2 • N' + ε ^ 3 • N₃'‖ ≤ C * ε ^ 4 ∧
      ‖Q' - ε • Q₁' - ε ^ 2 • Q₂'‖ ≤ C * ε ^ 3 ∧ ‖R' - ε • R₁' - ε ^ 2 • R₂'‖ ≤ C * ε ^ 3 ∧
      ‖S' - E' - ε • S₁'‖ ≤ C * ε ^ 2 ∧
      (fromBlocks P Q R S).charpoly = (fromBlocks P' Q' R' S').charpoly) :
    M.trace = M'.trace ∧ M.det = M'.det ∧
      (N + Q₁ * (1 + E)⁻¹ * R₁).trace = (N' + Q₁' * (1 + E')⁻¹ * R₁').trace ∧
      mixedDet M (N + Q₁ * (1 + E)⁻¹ * R₁) = mixedDet M' (N' + Q₁' * (1 + E')⁻¹ * R₁') ∧
      (BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁).trace =
        (BlockDecoupling.effThird T M' N₃' Q₁' Q₂' R₁' R₂' E' S₁').trace ∧
      (N + Q₁ * (1 + E)⁻¹ * R₁).det +
          T * mixedDet M (BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁)
        = (N' + Q₁' * (1 + E')⁻¹ * R₁').det +
          T * mixedDet M' (BlockDecoupling.effThird T M' N₃' Q₁' Q₂' R₁' R₂' E' S₁') := by
  classical
  obtain ⟨K, hK, hdec⟩ := BlockDecoupling.decoupled_block_third (Z := Fin 2) (T := T) (M := M)
    (N := N) (N₃ := N₃) (Q₁ := Q₁) (Q₂ := Q₂) (R₁ := R₁) (R₂ := R₂) (S₁ := S₁) hρ hC
  obtain ⟨K', hK', hdec'⟩ := BlockDecoupling.decoupled_block_third (Z := Fin 2) (T := T)
    (M := M') (N := N') (N₃ := N₃') (Q₁ := Q₁') (Q₂ := Q₂') (R₁ := R₁') (R₂ := R₂') (S₁ := S₁')
    hρ' hC
  obtain ⟨c, η, hc0, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
  obtain ⟨c', η', hc0', hc1', hη', hin'⟩ := BlockDecoupling.lower_block_inside hρ'
  set c₀ := max c c' with hc₀
  have hc₀1 : c₀ < 1 := max_lt hc1 hc1'
  set Ne := N + Q₁ * (1 + E)⁻¹ * R₁ with hNe
  set Ne' := N' + Q₁' * (1 + E')⁻¹ * R₁' with hNe'
  set N3 := BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁ with hN3
  set N3' := BlockDecoupling.effThird T M' N₃' Q₁' Q₂' R₁' R₂' E' S₁' with hN3'
  set L := |T| * ‖M‖ + ‖Ne‖ + ‖N3‖ with hL
  set L' := |T| * ‖M'‖ + ‖Ne'‖ + ‖N3'‖ with hL'
  have hL0 : 0 ≤ L := by positivity
  have hL0' : 0 ≤ L' := by positivity
  set δ := min 1 (min (η / (K + 1)) (min (η' / (K' + 1)) ((1 - c₀) / (K + L + K' + L' + 1))))
    with hδ
  have hδ0 : 0 < δ := by
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) ?_))
    exact div_pos (by linarith) (by positivity)
  refine coefficients_unique (K := max K K') hT ?_
  filter_upwards [h, hdec, hdec', BlockAveraging.eventually_lt_nhdsGT hδ0]
    with ε hε hd hd' ⟨h0, hlt⟩
  obtain ⟨P, Q, R, S, P', Q', R', S', hP, hQ, hR, hS, hP', hQ', hR', hS', hchar⟩ := hε
  obtain ⟨X, hX, -, hSX, hcrit⟩ := hd P Q R S hP hQ hR hS
  obtain ⟨X', hX', -, hSX', hcrit'⟩ := hd' P' Q' R' S' hP' hQ' hR' hS'
  have h1 : ε ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
  have hεη : ε < η / (K + 1) := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεη' : ε < η' / (K' + 1) :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεc : ε < (1 - c₀) / (K + L + K' + L' + 1) :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [lt_div_iff₀ (by positivity)] at hεη hεη' hεc
  -- the lower blocks stay inside the disk of radius `c₀`
  have hlow : ∀ z, ((S + X * Q).map (algebraMap ℝ ℂ)).charpoly.IsRoot z →
      z ∉ {z : ℂ | c₀ < ‖z‖} := by
    intro z hz hzU
    have hz' := hin _ (hSX.trans (by nlinarith)) z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
    exact absurd ((le_max_left c c').trans_lt hzU) (not_lt.mpr hz'.le)
  have hlow' : ∀ z, ((S' + X' * Q').map (algebraMap ℝ ℂ)).charpoly.IsRoot z →
      z ∉ {z : ℂ | c₀ < ‖z‖} := by
    intro z hz hzU
    have hz' := hin' _ (hSX'.trans (by nlinarith)) z
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
    exact absurd ((le_max_right c c').trans_lt hzU) (not_lt.mpr hz'.le)
  -- the critical blocks have their eigenvalues near `−1`
  have hcritn : ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (M₀ N₀ N₀₃ : Matrix (Fin 2) (Fin 2) ℝ) (K₀ : ℝ),
      ‖B + 1 + (ε * T) • M₀ + ε ^ 2 • N₀ + ε ^ 3 • N₀₃‖ ≤ K₀ * ε ^ 4 →
      (K₀ + (|T| * ‖M₀‖ + ‖N₀‖ + ‖N₀₃‖)) * ε < 1 - c₀ →
      ∀ z, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot z → z ∈ {z : ℂ | c₀ < ‖z‖} := by
    intro B M₀ N₀ N₀₃ K₀ hB hsmall z hz
    have hz1 := norm_add_one_le (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
    have hpoly := norm_poly_le (T := T) h0.le h1 M₀ N₀ N₀₃
    have e4 : ε ^ 4 ≤ ε := by
      calc ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
        _ = ε := pow_one ε
    have hK₀ : 0 ≤ K₀ := by
      by_contra hneg
      push Not at hneg
      have := (norm_nonneg _).trans hB
      nlinarith [pow_pos h0 4]
    have hB1 : ‖B + 1‖ ≤ (K₀ + (|T| * ‖M₀‖ + ‖N₀‖ + ‖N₀₃‖)) * ε := by
      have e : B + 1 = (B + 1 + (ε * T) • M₀ + ε ^ 2 • N₀ + ε ^ 3 • N₀₃) -
          ((ε * T) • M₀ + ε ^ 2 • N₀ + ε ^ 3 • N₀₃) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left e4 hK₀]
    have hn : (1 : ℝ) ≤ ‖z + 1‖ + ‖z‖ := by
      have := norm_sub_le (z + 1) z
      rw [add_sub_cancel_left, norm_one] at this
      linarith
    show c₀ < ‖z‖
    linarith
  have hcrit1 := hcritn (P - Q * X) M Ne N3 K hcrit (by nlinarith)
  have hcrit1' := hcritn (P' - Q' * X') M' Ne' N3' K' hcrit' (by nlinarith)
  -- the monic factors agree
  have hfac := BlockDecoupling.charpoly_decoupled_complex P Q R S hX
  have hfac' := BlockDecoupling.charpoly_decoupled_complex P' Q' R' S' hX'
  have hcp : ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)).charpoly =
      ((fromBlocks P' Q' R' S').map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hchar]
  rw [hfac, hfac'] at hcp
  have hpc := monic_factor_unique (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    (Matrix.charpoly_monic _) (Matrix.charpoly_monic _) hcp {z : ℂ | c₀ < ‖z‖} hcrit1 hcrit1'
    hlow hlow'
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at hpc
  have hpr := Polynomial.map_injective _ (algebraMap ℝ ℂ).injective hpc
  refine ⟨P - Q * X, P' - Q' * X', hcrit.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)), hcrit'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)), ?_, ?_⟩
  · rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hpr]
  · rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hpr]

end Blocks

/-! ## The critical multiplier at third order -/

section Multiplier

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 2000000 in
/-- **The critical multiplier to third order.** Under the hypotheses of
`BlockDecoupling.block_boundary_third` (`P = −(I + εT M + ε² N + ε³ N₃) + O(ε⁴)`,
`Q = εQ₁ + ε²Q₂ + O(ε³)`, `R = εR₁ + ε²R₂ + O(ε³)`, `S = E + εS₁ + O(ε²)`, `T > 0`, `ρ(E) < 1`,
`det M = 0 > tr M`, `mixedDet(M, N_eff) = 0`) there is `K` such that for all small `ε > 0` the
block matrix `[[P, Q], [R, S]]` has a real eigenvalue
`μ_c = −1 − (K_eff/(T tr M)) ε³ + O(ε⁴)` (error `≤ Kε⁴`),
`K_eff = det N_eff + T mixedDet(M, N_eff3)`:
the decisive quantity of the third-order test is, up to the factor `−1/(T tr M) > 0`, the `ε³`
coefficient of the critical multiplier. (A sign change of `det(μI − (P − Q X))` across
`μ = −1 − (K_eff/(T tr M)) ε³ ± Kε⁴`, `ThirdOrder.det_expansion_four`, and
`charpoly Φ = charpoly(P − Q X) · charpoly(S + X Q)`, `BlockDecoupling.charpoly_decoupled`.) -/
@[tmio T, powerlib_foundation] theorem critical_multiplier_third {T : ℝ} (hT : 0 < T)
    {M N N₃ : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ Q₂ : Matrix (Fin 2) Y ℝ}
    {R₁ R₂ : Matrix Y (Fin 2) ℝ} {E S₁ : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) (hdet : M.det = 0)
    (htr : M.trace < 0) (hmix : mixedDet M (N + Q₁ * (1 + E)⁻¹ * R₁) = 0) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖Q - ε • Q₁ - ε ^ 2 • Q₂‖ ≤ C * ε ^ 3 → ‖R - ε • R₁ - ε ^ 2 • R₂‖ ≤ C * ε ^ 3 →
      ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 →
      ∃ μ : ℝ, (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - fromBlocks P Q R S).det = 0 ∧
        |μ - (-1 - ((N + Q₁ * (1 + E)⁻¹ * R₁).det +
          T * mixedDet M (BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁)) / (T * M.trace) *
            ε ^ 3)| ≤ K * ε ^ 4 := by
  classical
  set Neff := N + Q₁ * (1 + E)⁻¹ * R₁ with hNeff
  set N3 := BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁ with hN3
  set κ := Neff.det + T * mixedDet M N3 with hκ
  obtain ⟨K₀, hK₀, hdec⟩ := BlockDecoupling.decoupled_block_third (Z := Fin 2) (T := T) (M := M)
    (N := N) (N₃ := N₃) (Q₁ := Q₁) (Q₂ := Q₂) (R₁ := R₁) (R₂ := R₂) (S₁ := S₁) hρ hC
  set a := -(T * M.trace) with ha
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hTM : T * M.trace ≠ 0 := by nlinarith
  set C₅ := 2 * (‖N3‖ + K₀) ^ 2 + 4 * ‖Neff‖ * (‖N3‖ + K₀) + 4 * T * ‖M‖ * K₀ with hC₅
  have hC₅0 : 0 ≤ C₅ := by positivity
  set ct := 2 * (‖Neff‖ + ‖N3‖ + K₀) with hct
  have hct0 : 0 ≤ ct := by positivity
  set k := |κ| / a with hk
  have hk0 : 0 ≤ k := by positivity
  set L := 2 * (k * ct + C₅) / a + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  have haL : a * L = 2 * (k * ct + C₅) + a := by
    rw [hL, mul_add, mul_div_cancel₀ _ ha0.ne', mul_one]
  refine ⟨L, hL0, ?_⟩
  filter_upwards [hdec, BlockAveraging.eventually_lt_nhdsGT
    (show 0 < min 1 (a / ((k + L) ^ 2 + L * ct + 1)) from lt_min one_pos (by positivity))]
    with ε hε ⟨h0, hlt⟩
  intro P Q R S hP hQ hR hS
  have hε1 : ε ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
  have hεs : ε < a / ((k + L) ^ 2 + L * ct + 1) := hlt.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hεs
  obtain ⟨X, hX, -, -, hc⟩ := hε P Q R S hP hQ hR hS
  set Pc := -(P - Q * X) with hPc
  set Rm := Pc - 1 - (ε * T) • M - ε ^ 2 • Neff - ε ^ 3 • N3 with hRm
  have hRmb : ‖Rm‖ ≤ K₀ * ε ^ 4 := by
    rw [hRm, hPc, show -(P - Q * X) - 1 - (ε * T) • M - ε ^ 2 • Neff - ε ^ 3 • N3 =
      -(P - Q * X + 1 + (ε * T) • M + ε ^ 2 • Neff + ε ^ 3 • N3) by abel, norm_neg]
    exact hc
  have hA : Pc - 1 = (ε * T) • M + ε ^ 2 • Neff + ε ^ 3 • N3 + Rm := by rw [hRm]; abel
  have hexp := ThirdOrder.det_expansion_four (M := M) (N₂ := Neff) (N₃ := N3) hT.le hK₀ h0.le hε1
    hRmb
  rw [← hA, hdet, hmix, ← hκ, ← hC₅] at hexp
  simp only [mul_zero, zero_mul, zero_add] at hexp
  -- the trace of `Pc − I`
  have e2 : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le hε1
  have e32 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one h0.le hε1 (by norm_num)
  have e42 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one h0.le hε1 (by norm_num)
  have htrA : |(Pc - 1).trace - ε * T * M.trace| ≤ ct * ε ^ 2 := by
    rw [hA, Matrix.trace_add, trace_poly]
    have t1 := abs_le.mp (abs_trace_le Neff)
    have t2 := abs_le.mp (abs_trace_le N3)
    have t3 := abs_le.mp ((abs_trace_le Rm).trans (mul_le_mul_of_nonneg_left hRmb zero_le_two))
    have p1 : ε ^ 2 * Neff.trace ≤ ε ^ 2 * (2 * ‖Neff‖) :=
      mul_le_mul_of_nonneg_left t1.2 (by positivity)
    have p1' : ε ^ 2 * (-(2 * ‖Neff‖)) ≤ ε ^ 2 * Neff.trace :=
      mul_le_mul_of_nonneg_left t1.1 (by positivity)
    have p2 : ε ^ 3 * N3.trace ≤ ε ^ 3 * (2 * ‖N3‖) :=
      mul_le_mul_of_nonneg_left t2.2 (by positivity)
    have p2' : ε ^ 3 * (-(2 * ‖N3‖)) ≤ ε ^ 3 * N3.trace :=
      mul_le_mul_of_nonneg_left t2.1 (by positivity)
    have q2 : ε ^ 3 * ‖N3‖ ≤ ε ^ 2 * ‖N3‖ := mul_le_mul_of_nonneg_right e32 (norm_nonneg _)
    have q3 : K₀ * ε ^ 4 ≤ K₀ * ε ^ 2 := mul_le_mul_of_nonneg_left e42 hK₀
    rw [abs_le]; constructor <;> linarith
  -- the quadratic `f(x) = det((1 + λ₀ + x) I − Pc)` and its sign change
  set t := (Pc - 1).trace with ht
  set δ := (Pc - 1).det with hδ
  set lam := κ / (T * M.trace) * ε ^ 3 with hlam
  have hq : ∀ x : ℝ, ((1 + (lam + x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pc).det =
      (lam + x) ^ 2 - (lam + x) * t + δ := by
    intro x
    rw [ht, hδ]
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have hcancel : a * ε * lam + κ * ε ^ 4 = 0 := by
    have hκ' : T * M.trace * (κ / (T * M.trace)) = κ := mul_div_cancel₀ κ hTM
    rw [ha, hlam]; linear_combination (-ε ^ 4) * hκ'
  have hlamb : |lam| = k * ε ^ 3 := by
    have hneg' : T * M.trace < 0 := by nlinarith
    rw [hlam, hk, abs_mul, abs_div, abs_of_nonneg (pow_nonneg h0.le 3), abs_of_neg hneg', ha]
  have hbound : ∀ x : ℝ, |x| ≤ L * ε ^ 4 →
      |((1 + (lam + x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pc).det - a * ε * x| ≤
        (k * ct + C₅) * ε ^ 5 + ((k + L) ^ 2 + L * ct) * ε ^ 6 := by
    intro x hx
    rw [hq]
    set tr := t - ε * T * M.trace with htr'
    set dr := δ - κ * ε ^ 4 with hdr
    have htr2 : |tr| ≤ ct * ε ^ 2 := htrA
    have hdr2 : |dr| ≤ C₅ * ε ^ 5 := hexp
    have e : (lam + x) ^ 2 - (lam + x) * t + δ - a * ε * x =
        (lam + x) ^ 2 - (lam + x) * tr + dr := by
      rw [htr', hdr]; rw [ha] at hcancel; linear_combination hcancel
    rw [e]
    have e43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0.le hε1 (by norm_num)
    have hlx : |lam + x| ≤ (k + L) * ε ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [hlamb]; linarith [mul_le_mul_of_nonneg_left e43 hL0]
    have h1 : (lam + x) ^ 2 ≤ ((k + L) * ε ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlx 2
    have h2 : |(lam + x) * tr| ≤ k * ct * ε ^ 5 + L * ct * ε ^ 6 := by
      rw [abs_mul]
      have : |lam + x| ≤ k * ε ^ 3 + L * ε ^ 4 := by
        refine (abs_add_le _ _).trans ?_; rw [hlamb]; linarith
      calc |lam + x| * |tr| ≤ (k * ε ^ 3 + L * ε ^ 4) * (ct * ε ^ 2) :=
            mul_le_mul this htr2 (abs_nonneg _) (by positivity)
        _ = k * ct * ε ^ 5 + L * ct * ε ^ 6 := by ring
    have h2' := abs_le.mp h2
    have h3 := abs_le.mp hdr2
    have h1' : 0 ≤ (lam + x) ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith
  have h6 : ((k + L) ^ 2 + L * ct) * ε ^ 6 < a * ε ^ 5 := by
    have : ((k + L) ^ 2 + L * ct) * ε < a := by linarith
    calc ((k + L) ^ 2 + L * ct) * ε ^ 6 = (((k + L) ^ 2 + L * ct) * ε) * ε ^ 5 := by ring
      _ < a * ε ^ 5 := mul_lt_mul_of_pos_right this (by positivity)
  have hL5 : a * ε * (L * ε ^ 4) = (2 * (k * ct + C₅) + a) * ε ^ 5 := by
    rw [← haL]; ring
  have hk5 : 0 ≤ (k * ct + C₅) * ε ^ 5 := by positivity
  have hpos : 0 < ((1 + (lam + L * ε ^ 4)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pc).det := by
    have h := abs_le.mp (hbound (L * ε ^ 4) (by rw [abs_of_nonneg (by positivity)]))
    linarith [h.1]
  have hneg : ((1 + (lam + -(L * ε ^ 4))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pc).det < 0 := by
    have h := abs_le.mp (hbound (-(L * ε ^ 4)) (by rw [abs_neg, abs_of_nonneg (by positivity)]))
    have e : a * ε * -(L * ε ^ 4) = -(a * ε * (L * ε ^ 4)) := by ring
    rw [e] at h
    linarith [h.2]
  have hle : 1 + (lam + -(L * ε ^ 4)) ≤ 1 + (lam + L * ε ^ 4) := by
    have : 0 ≤ L * ε ^ 4 := by positivity
    linarith
  obtain ⟨z, hz, hz0⟩ := BlockAveraging.exists_zero_of_mul_neg hle
    (BlockAveraging.continuous_det_sub Pc).continuousOn (mul_neg_of_neg_of_pos hneg hpos)
  refine ⟨-z, ?_, ?_⟩
  · have hc0 : (P - Q * X).charpoly.eval (-z) = 0 := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        show (-z) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (P - Q * X) =
          -(z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pc) by rw [hPc, neg_smul]; abel,
        Matrix.det_neg, hz0]
      simp
    have h := Matrix.eval_charpoly (fromBlocks P Q R S) (-z)
    rw [BlockDecoupling.charpoly_decoupled P Q R S hX, Polynomial.eval_mul, hc0, zero_mul,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at h
    exact h.symm
  · have e : -z - (-1 - κ / (T * M.trace) * ε ^ 3) = -(z - (1 + lam)) := by rw [hlam]; ring
    rw [e, abs_neg, abs_le]
    obtain ⟨hz1, hz2⟩ := hz
    constructor <;> linarith

end Multiplier

end powerlib.ParametricResonance.CriticalExpansion
