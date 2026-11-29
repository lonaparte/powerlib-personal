import theorem.ParametricResonance.ThirdOrderIdentification

/-! # Block cores: the effective matrices of the Picard and the harmonic forms

`theorem/ParametricResonance/ThirdOrderIdentification.lean` identifies the decisive quantities of
the two block forms of the monodromy of a block core `BlockAveraging.fullB s d ω A_s A₁ B ε`
(`T = 2π/ω`, `ρ(e^{TA_s}) < 1`): the Picard frame form (`BlockThirdOrder.frame_blocks_three`,
first-order matrix `F̄₁₁`, effective matrices `N_eff = BlockBoundary.effSecond F T E`,
`N_eff3 = BlockThirdOrder.effThirdFrame F T E`) and the form in the basis of the approximate
critical subbundle (`G₁ = realify2 (a₁, b₁)`, `taylorN T G₁ G₂`, `taylorN3 T G₁ G₂ G₃`). It
identifies invariants only. This file identifies the matrices themselves.

* **Two bases of one approximately invariant subspace** (`basis_change_coefficients`, generic):
  if `Φ = [[P, Q], [R, S]]` has the expansions of `BlockDecoupling.decoupled_block_third` and
  `Φ X + X L = O(ε⁴)` for `X = [I + εW₁ + ε²W₂ + ε³W₃; εY₁ + ε²Y₂ + ε³Y₃]`,
  `L = I + εT G₁ + ε²N' + ε³N₃' + O(ε⁴)`, then `G₁ = M`, `N' = N_eff + T[M, W₁]` and
  `N₃' = N_eff3 + [N_eff, W₁] + T[M, W₂] − T W₁[M, W₁]` (`[X, Z] = XZ − ZX`): the critical blocks
  are conjugate through the critical rows `I + εW₁ + ε²W₂ + O(ε³)`. The proof compares the
  coefficients of `ε⁰, …, ε³` (`norm_mul_cubic_sub_le`, `matrix_coeffs_eq_zero_three`,
  `matrix_coeffs_eq_zero_four`); no invariant subspace is constructed.
* **The cores** (`effective_matrices`): the subbundle basis `X(ε, 0)` of
  `BlockThirdOrderClosedForm.subX` is such an `X` for the frame blocks
  (`BlockThirdOrderClosedForm.subX_monodromy`, `BlockThirdOrderClosedForm.ypoly_expansion`), so
  `F̄₁₁ = G₁` as matrices, `taylorN T G₁ G₂ = N_eff + T[G₁, W₁]` and
  `taylorN3 T G₁ G₂ G₃ = N_eff3 + [N_eff, W₁] + T[G₁, W₂] − T W₁[G₁, W₁]`, with
  `W₁ = subW₁ D`, `W₂ = subW₂ D` the coefficients of the critical rows of `X(ε, 0)`. In closed
  form (`subW₁_eq`, `a1_b1_eq`, `realify2_commutator`): `W₁ = realify2 (p₁, q₁)`,
  `p₁ = ((A₊)_pp − (A₋)_pp)/(2jν)`, `q₁ = C_qp/(2jν) + (A₊)_qp/(4jν)`, and
  `[G₁, W₁] = realify2 (2j Im(b̄₁q₁), 2j(b₁ Im p₁ − q₁ Im a₁))`; `N_eff = taylorN T G₁ G₂` exactly
  when `G₁` and `W₁` commute (`effSecond_eq_taylorN_iff`, `realify2_commute_iff`).
* **The matrices differ** (`effective_matrices_differ`): for the autonomous core `A_s = [−1]`,
  `A₁ = 0`, `s = d = 0`, `B = diag([[1, −1], [1, −1]], 0)` and every `ω > 0`,
  `(N_eff)₀₀ = (taylorN)₀₀ + 4π/ω²`, `det N_eff = det taylorN − 4T²/ω²` and
  `mixedDet(F̄₁₁, N_eff3) = mixedDet(G₁, taylorN3) + 4T/ω²`.
* **The basis-free quantities** (`basis_invariants`, `second_order_invariants_complete`): the
  change `N ↦ N + T[M, W₁]`, `N₃ ↦ N₃ + [N, W₁] + T[M, W₂] − T W₁[M, W₁]` keeps `M`, `tr N`,
  `mixedDet(M, N)`, `tr N₃` and `K = det N + T mixedDet(M, N₃)` — the quantities of
  `ThirdOrderIdentification.frame_subbundle_eq` — and, for `M` not a multiple of `I`, two second
  order coefficients with the same `tr` and `mixedDet` with `M` differ by such a commutator:
  `tr N_eff` and `mixedDet(M, N_eff)` are all the basis-free content of `N_eff`, and two pairs
  `(N, N₃)` with the same four invariants differ by a change `I + εW₁ + ε²W₂`
  (`third_order_invariants_complete`). `N_eff` itself,
  `det N_eff` and `mixedDet(M, N_eff3)` separately are not (`effective_matrices_differ`); so the
  coefficients of the characteristic polynomial of the critical block (its trace to `ε³`, its
  determinant to `ε⁴`) and the critical multiplier
  (`ThirdOrderIdentification.core_critical_multiplier_third`) are basis-free, the effective
  matrices are not.

Scope.
* Generic: `basis_change_coefficients` for real block matrices on `Z ⊕ Y` (`Z`, `Y` finite) with
  the operator `L∞` norm, `T ≠ 0`, `I + E` invertible, uniform constants, all small `ε > 0`; the
  cores of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` on `Fin 2 ⊕ Y` with
  `ρ(e^{TA_s}) < 1`, `ω > 0`; equalities of real `2 × 2` matrices for every such core.
* `W₂` is given by the harmonic recursion (`HData.c2`), not in closed form: it involves the
  stable components of `c₁(m)` (the resolvents `(jmν − A_s)⁻¹`, `m = −1, 1, 3`, applied to the
  stable columns of `C`, `A₊`, `A₋`) through `lin c₁`, a sum with no short closed form.
* The third-order invariants are complete (`third_order_invariants_complete`) for `M` not a
  multiple of `I`; for `M = mI` the change is `N ↦ N`, `N₃ ↦ N₃ + [N, W₁]` and the invariants are
  different (not stated).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ThirdOrderIdentification.lean` (Scope: "the
effective matrices of the two forms are not claimed equal"; numerically `F̄₁₁ = G₁`, wave 10 of
this library); the change of the critical block under a near-identity change of basis (Kato,
*Perturbation Theory for Linear Operators*, Ch. II, the reduction process);
`BlockThirdOrder.frame_blocks_three`, `BlockThirdOrder.monodromy_fullB_frame`,
`BlockThirdOrderClosedForm.subX_monodromy`, `BlockThirdOrderClosedForm.ypoly_expansion`,
`BlockThirdOrderClosedForm.subG_eq`, `BlockThirdOrderClosedForm.fullB_sd`,
`BlockThirdOrderClosedForm.HData.c1_eq_zero`, `CriticalExpansion.coeffs_eq_zero`,
`ThirdOrderIdentification.frame_subbundle_eq`.

Results.
* `norm_mul_cubic_sub_le`, `matrix_coeffs_eq_zero_three`, `matrix_coeffs_eq_zero_four` —
  expansions of products and their coefficients.
* `basis_change_coefficients` — two bases of an approximately invariant subspace.
* `basis_invariants`, `second_order_invariants_complete`, `third_order_invariants_complete` —
  the basis-free quantities and their completeness.
* `subW₁`, `subW₂`, `effective_matrices` — the frame and the subbundle form of a core.
* `a1_b1_eq`, `subW₁_eq`, `realify2_commutator`, `realify2_eq_zero_iff`,
  `realify2_commute_iff`, `effSecond_eq_taylorN_iff` — the difference in closed form.
* `effective_matrices_differ` — an explicit core where the effective matrices differ.

Corrections.
* `F̄₁₁ = G₁` holds as an equality of matrices, for every core. `N_eff = taylorN T G₁ G₂` is false
  in general: they differ by `T[G₁, W₁]` (`effective_matrices_differ`), and only
  `tr N_eff`, `mixedDet(F̄₁₁, N_eff)` (and at third order `tr N_eff3` and
  `K_eff = det N_eff + T mixedDet(F̄₁₁, N_eff3)`) agree.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.EffectiveMatrixIdentification

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)

/-! ## Expansions of products and their coefficients -/

section Generic

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- **The cubic truncation of a product of two cubic polynomials in `ε`.** For `0 ≤ ε ≤ 1`,
`(a₀ + εa₁ + ε²a₂ + ε³a₃)(b₀ + εb₁ + ε²b₂ + ε³b₃)` differs from its terms of order `≤ 3` by at
most `(‖a₁‖ + ‖a₂‖ + ‖a₃‖)(‖b₁‖ + ‖b₂‖ + ‖b₃‖) ε⁴` (rectangular matrices, operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem norm_mul_cubic_sub_le (a₀ a₁ a₂ a₃ : Matrix l m ℝ)
    (b₀ b₁ b₂ b₃ : Matrix m n ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖(a₀ + ε • a₁ + ε ^ 2 • a₂ + ε ^ 3 • a₃) * (b₀ + ε • b₁ + ε ^ 2 • b₂ + ε ^ 3 • b₃) -
        (a₀ * b₀ + ε • (a₀ * b₁ + a₁ * b₀) + ε ^ 2 • (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) +
          ε ^ 3 • (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀))‖ ≤
      (‖a₁‖ + ‖a₂‖ + ‖a₃‖) * (‖b₁‖ + ‖b₂‖ + ‖b₃‖) * ε ^ 4 := by
  have e : (a₀ + ε • a₁ + ε ^ 2 • a₂ + ε ^ 3 • a₃) * (b₀ + ε • b₁ + ε ^ 2 • b₂ + ε ^ 3 • b₃) -
        (a₀ * b₀ + ε • (a₀ * b₁ + a₁ * b₀) + ε ^ 2 • (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) +
          ε ^ 3 • (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)) =
      ε ^ 4 • (a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + ε • (a₂ * b₃ + a₃ * b₂) + ε ^ 2 • (a₃ * b₃)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_comm (ε ^ 4) _ ▸ mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs : ∀ (c : ℝ) (x : Matrix l n ℝ), 0 ≤ c → c ≤ 1 → ‖c • x‖ ≤ ‖x‖ := fun c x hc hc1 => by
    rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_of_le_one_left (norm_nonneg _) hc1
  have b1 : ‖a₁ * b₃‖ ≤ ‖a₁‖ * ‖b₃‖ := linfty_opNorm_mul _ _
  have b2 : ‖a₂ * b₂‖ ≤ ‖a₂‖ * ‖b₂‖ := linfty_opNorm_mul _ _
  have b3 : ‖a₃ * b₁‖ ≤ ‖a₃‖ * ‖b₁‖ := linfty_opNorm_mul _ _
  have b4 : ‖ε • (a₂ * b₃ + a₃ * b₂)‖ ≤ ‖a₂‖ * ‖b₃‖ + ‖a₃‖ * ‖b₂‖ :=
    (hs ε _ h0 h1).trans ((norm_add_le _ _).trans
      (add_le_add (linfty_opNorm_mul _ _) (linfty_opNorm_mul _ _)))
  have b5 : ‖ε ^ 2 • (a₃ * b₃)‖ ≤ ‖a₃‖ * ‖b₃‖ :=
    (hs (ε ^ 2) _ (by positivity) (pow_le_one₀ h0 h1)).trans (linfty_opNorm_mul _ _)
  have t : ‖a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + ε • (a₂ * b₃ + a₃ * b₂) + ε ^ 2 • (a₃ * b₃)‖ ≤
      ‖a₁ * b₃‖ + ‖a₂ * b₂‖ + ‖a₃ * b₁‖ + ‖ε • (a₂ * b₃ + a₃ * b₂)‖ + ‖ε ^ 2 • (a₃ * b₃)‖ :=
    (norm_add_le _ _).trans (add_le_add norm_add₄_le le_rfl)
  have := norm_nonneg a₁; have := norm_nonneg a₂; have := norm_nonneg a₃
  have := norm_nonneg b₁; have := norm_nonneg b₂; have := norm_nonneg b₃
  nlinarith

/-- **The coefficients of a matrix expansion are unique (to third order).** If
`‖c₀ + εc₁ + ε²c₂‖ ≤ Kε³` for all small `ε > 0`, then `c₀ = c₁ = c₂ = 0`. -/
@[tmio T, powerlib_foundation] theorem matrix_coeffs_eq_zero_three {c₀ c₁ c₂ : Matrix m n ℝ}
    {K : ℝ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c₀ + ε • c₁ + ε ^ 2 • c₂‖ ≤ K * ε ^ 3) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  classical
  have he : ∀ i j, c₀ i j = 0 ∧ c₁ i j = 0 ∧ c₂ i j = 0 := by
    intro i j
    refine CriticalExpansion.coeffs_eq_zero (K := K) ?_
    filter_upwards [h] with ε hε
    have e : c₀ i j + c₁ i j * ε + c₂ i j * ε ^ 2 = (c₀ + ε • c₁ + ε ^ 2 • c₂) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, ← Real.norm_eq_abs]
    exact (BlockAveraging.entry_le_opNorm _ i j).trans hε
  exact ⟨Matrix.ext fun i j => (he i j).1, Matrix.ext fun i j => (he i j).2.1,
    Matrix.ext fun i j => (he i j).2.2⟩

/-- **The coefficients of a matrix expansion are unique (to fourth order).** If
`‖c₀ + εc₁ + ε²c₂ + ε³c₃‖ ≤ Kε⁴` for all small `ε > 0`, then `c₀ = c₁ = c₂ = c₃ = 0`. -/
@[tmio T, powerlib_foundation] theorem matrix_coeffs_eq_zero_four {c₀ c₁ c₂ c₃ : Matrix m n ℝ}
    {K : ℝ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c₀ + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃‖ ≤ K * ε ^ 4) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c₀ + ε • c₁ + ε ^ 2 • c₂‖ ≤ (|K| + ‖c₃‖) * ε ^ 3 := by
    filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
    have e : c₀ + ε • c₁ + ε ^ 2 • c₂ = (c₀ + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃) - ε ^ 3 • c₃ := by
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : K * ε ^ 4 ≤ |K| * ε ^ 3 := by
      have : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
      calc K * ε ^ 4 ≤ |K| * ε ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * ε ^ 3 := mul_le_mul_of_nonneg_left this (abs_nonneg K)
    nlinarith
  obtain ⟨r0, r1, r2⟩ := matrix_coeffs_eq_zero_three h3
  subst r0 r1 r2
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(0 : Matrix m n ℝ) + ε • 0 + ε ^ 2 • c₃‖ ≤ K * ε ^ 3 := by
    filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, _⟩
    simp only [smul_zero, add_zero, zero_add] at hε ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hε ⊢
    have e : ε ^ 3 * ‖c₃‖ = ε * (ε ^ 2 * ‖c₃‖) := by ring
    have e' : K * ε ^ 4 = ε * (K * ε ^ 3) := by ring
    rw [e, e'] at hε
    exact le_of_mul_le_mul_left hε h0
  exact (matrix_coeffs_eq_zero_three h').2.2

end Generic

/-! ## Two bases of an approximately invariant subspace -/

section Basis

variable {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Z] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_cubic_le {a b : Type*} [Fintype a] [Fintype b]
    (x₀ x₁ x₂ x₃ : Matrix a b ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖x₀ + ε • x₁ + ε ^ 2 • x₂ + ε ^ 3 • x₃‖ ≤ ‖x₀‖ + ‖x₁‖ + ‖x₂‖ + ‖x₃‖ := by
  refine norm_add₄_le.trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have e2 : ε ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have e3 : ε ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  nlinarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg x₃]

omit [DecidableEq Z] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_cubic_le' {a b : Type*} [Fintype a]
    [Fintype b] (x₁ x₂ x₃ : Matrix a b ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖ε • x₁ + ε ^ 2 • x₂ + ε ^ 3 • x₃‖ ≤ (‖x₁‖ + ‖x₂‖ + ‖x₃‖) * ε := by
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have e2 : ε ^ 2 ≤ ε := by nlinarith
  have e3 : ε ^ 3 ≤ ε := by nlinarith [pow_le_one₀ (n := 2) h0 h1]
  nlinarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg x₃]

omit [DecidableEq Z] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_mul_le_of {a b c : Type*} [Fintype a]
    [Fintype b] [Fintype c] {A : Matrix a b ℝ} {B : Matrix b c ℝ} {α β : ℝ}
    (hA : ‖A‖ ≤ α) (hB : ‖B‖ ≤ β) : ‖A * B‖ ≤ α * β :=
  (linfty_opNorm_mul A B).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

set_option maxHeartbeats 4000000 in
/-- **Two bases of an approximately invariant subspace: the effective matrices.** Let a block
matrix `Φ = [[P, Q], [R, S]]` on `Z ⊕ Y` have the expansions of
`BlockDecoupling.decoupled_block_third` (`P = −(I + εT M + ε² N + ε³ N₃) + O(ε⁴)`,
`Q = εQ₁ + ε²Q₂ + O(ε³)`, `R = εR₁ + ε²R₂ + O(ε³)`, `S = E + εS₁ + O(ε²)`, `I + E` invertible),
and let the columns of `X = [X_c; X_y]`, `X_c = I + εW₁ + ε²W₂ + ε³W₃`,
`X_y = εY₁ + ε²Y₂ + ε³Y₃`, span an invariant subspace up to `O(ε⁴)` on which `Φ` acts by
`−L`, `L = I + εT G₁ + ε² N' + ε³ N₃' + O(ε⁴)`: `‖Φ X + X L‖ ≤ Cε⁴` (`T ≠ 0`, all small
`ε > 0`). Then the critical blocks in the two bases are conjugate by `X_c` to third order:
`G₁ = M`, `N' = N_eff + T[M, W₁]` and
`N₃' = N_eff3 + [N_eff, W₁] + T[M, W₂] − T W₁[M, W₁]`, with `N_eff = N + Q₁(I + E)⁻¹R₁`,
`N_eff3 = BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁` (`[A, B] = AB − BA`); the
stable components are `Y₁ = −(I + E)⁻¹R₁` and `Y₂ = −(I + E)⁻¹(R₂ + R₁W₁ + S₁Y₁ + T Y₁M)`. -/
@[tmio T, powerlib_foundation] theorem basis_change_coefficients {T : ℝ} (hT : T ≠ 0)
    {M N N₃ G₁ N' N₃' W₁ W₂ W₃ : Matrix Z Z ℝ} {Q₁ Q₂ : Matrix Z Y ℝ}
    {R₁ R₂ Y₁ Y₂ Y₃ : Matrix Y Z ℝ} {E S₁ : Matrix Y Y ℝ} (hE : IsUnit (1 + E).det) {C : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (P : Matrix Z Z ℝ) (Q : Matrix Z Y ℝ) (R : Matrix Y Z ℝ)
      (S : Matrix Y Y ℝ) (L : Matrix Z Z ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 ∧
      ‖Q - ε • Q₁ - ε ^ 2 • Q₂‖ ≤ C * ε ^ 3 ∧ ‖R - ε • R₁ - ε ^ 2 • R₂‖ ≤ C * ε ^ 3 ∧
      ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 ∧
      ‖L - (1 + (ε * T) • G₁ + ε ^ 2 • N' + ε ^ 3 • N₃')‖ ≤ C * ε ^ 4 ∧
      ‖P * (1 + ε • W₁ + ε ^ 2 • W₂ + ε ^ 3 • W₃) + Q * (ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃) +
          (1 + ε • W₁ + ε ^ 2 • W₂ + ε ^ 3 • W₃) * L‖ ≤ C * ε ^ 4 ∧
      ‖R * (1 + ε • W₁ + ε ^ 2 • W₂ + ε ^ 3 • W₃) + S * (ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃) +
          (ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃) * L‖ ≤ C * ε ^ 4) :
    G₁ = M ∧ N' = N + Q₁ * (1 + E)⁻¹ * R₁ + T • (M * W₁ - W₁ * M) ∧
      N₃' = BlockDecoupling.effThird T M N₃ Q₁ Q₂ R₁ R₂ E S₁ +
        ((N + Q₁ * (1 + E)⁻¹ * R₁) * W₁ - W₁ * (N + Q₁ * (1 + E)⁻¹ * R₁)) +
        T • (M * W₂ - W₂ * M) - T • (W₁ * (M * W₁ - W₁ * M)) := by
  -- the constants
  set x := ‖(1 : Matrix Z Z ℝ)‖ + ‖W₁‖ + ‖W₂‖ + ‖W₃‖ with hx
  set y := ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ with hy
  set w := ‖W₁‖ + ‖W₂‖ + ‖W₃‖ with hw
  set kP := (‖-(T • M)‖ + ‖-N‖ + ‖-N₃‖) * w with hkP
  set kQ := (‖Q₁‖ + ‖Q₂‖ + ‖(0 : Matrix Z Y ℝ)‖) * y with hkQ
  set kL := w * (‖T • G₁‖ + ‖N'‖ + ‖N₃'‖) with hkL
  set kR := (‖R₁‖ + ‖R₂‖ + ‖(0 : Matrix Y Z ℝ)‖) * w with hkR
  set kS := (‖S₁‖ + ‖(0 : Matrix Y Y ℝ)‖ + ‖(0 : Matrix Y Y ℝ)‖) * y with hkS
  set kY := y * (‖T • G₁‖ + ‖N'‖ + ‖N₃'‖) with hkY
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  set c₁ : Matrix Z Z ℝ := T • G₁ - T • M with hc₁
  set c₂ : Matrix Z Z ℝ := N' - N + Q₁ * Y₁ + W₁ * (T • G₁) - (T • M) * W₁ with hc₂
  set c₃ : Matrix Z Z ℝ := N₃' - N₃ + Q₁ * Y₂ + Q₂ * Y₁ + W₁ * N' + W₂ * (T • G₁) -
    (T • M) * W₂ - N * W₁ with hc₃
  set d₁ : Matrix Y Z ℝ := R₁ + E * Y₁ + Y₁ with hd₁
  set d₂ : Matrix Y Z ℝ := R₂ + R₁ * W₁ + E * Y₂ + S₁ * Y₁ + Y₂ + Y₁ * (T • G₁) with hd₂
  set d₃ : Matrix Y Z ℝ := R₁ * W₂ + R₂ * W₁ + E * Y₃ + S₁ * Y₂ + Y₃ + Y₂ * (T • G₁) +
    Y₁ * N' with hd₃
  -- the top rows
  have htop : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(0 : Matrix Z Z ℝ) + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃‖ ≤
      (C + C * x + C * y + x * C + kP + kQ + kL) * ε ^ 4 := by
    filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
    obtain ⟨P, Q, R, S, L, hP, hQ, -, -, hL, h1', -⟩ := hε
    set Xc := (1 : Matrix Z Z ℝ) + ε • W₁ + ε ^ 2 • W₂ + ε ^ 3 • W₃ with hXc
    set Xy := ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃ with hXy
    set Ph := -(1 : Matrix Z Z ℝ) + ε • -(T • M) + ε ^ 2 • -N + ε ^ 3 • -N₃ with hPh
    set Qh := (0 : Matrix Z Y ℝ) + ε • Q₁ + ε ^ 2 • Q₂ + ε ^ 3 • (0 : Matrix Z Y ℝ) with hQh
    set Lh := (1 : Matrix Z Z ℝ) + ε • (T • G₁) + ε ^ 2 • N' + ε ^ 3 • N₃' with hLh
    have eP : P - Ph = P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ := by
      rw [hPh, mul_smul]; module
    have eQ : Q - Qh = Q - ε • Q₁ - ε ^ 2 • Q₂ := by rw [hQh]; simp only [smul_zero]; abel
    have eL : L - Lh = L - (1 + (ε * T) • G₁ + ε ^ 2 • N' + ε ^ 3 • N₃') := by
      rw [hLh, mul_smul]
    have eXy : Xy = (0 : Matrix Y Z ℝ) + ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃ := by
      rw [hXy, zero_add]
    have hXcn : ‖Xc‖ ≤ x := norm_cubic_le _ _ _ _ h0.le h1.le
    have hXyn : ‖Xy‖ ≤ y * ε := norm_cubic_le' _ _ _ h0.le h1.le
    have t1 := norm_mul_cubic_sub_le (-(1 : Matrix Z Z ℝ)) (-(T • M)) (-N) (-N₃) 1 W₁ W₂ W₃
      h0.le h1.le
    have t2 := norm_mul_cubic_sub_le (0 : Matrix Z Y ℝ) Q₁ Q₂ 0 0 Y₁ Y₂ Y₃ h0.le h1.le
    have t3 := norm_mul_cubic_sub_le (1 : Matrix Z Z ℝ) W₁ W₂ W₃ 1 (T • G₁) N' N₃' h0.le h1.le
    rw [← hPh] at t1
    rw [← hQh, ← eXy] at t2
    rw [← hXc, ← hLh] at t3
    set τ₁ := -(1 : Matrix Z Z ℝ) * 1 + ε • (-1 * W₁ + -(T • M) * 1) +
      ε ^ 2 • (-1 * W₂ + -(T • M) * W₁ + -N * 1) +
      ε ^ 3 • (-1 * W₃ + -(T • M) * W₂ + -N * W₁ + -N₃ * 1) with hτ₁
    set τ₂ := (0 : Matrix Z Y ℝ) * (0 : Matrix Y Z ℝ) +
      ε • ((0 : Matrix Z Y ℝ) * Y₁ + Q₁ * (0 : Matrix Y Z ℝ)) +
      ε ^ 2 • ((0 : Matrix Z Y ℝ) * Y₂ + Q₁ * Y₁ + Q₂ * (0 : Matrix Y Z ℝ)) +
      ε ^ 3 • ((0 : Matrix Z Y ℝ) * Y₃ + Q₁ * Y₂ + Q₂ * Y₁ + (0 : Matrix Z Y ℝ) *
        (0 : Matrix Y Z ℝ)) with hτ₂
    set τ₃ := (1 : Matrix Z Z ℝ) * 1 + ε • (1 * (T • G₁) + W₁ * 1) +
      ε ^ 2 • (1 * N' + W₁ * (T • G₁) + W₂ * 1) +
      ε ^ 3 • (1 * N₃' + W₁ * N' + W₂ * (T • G₁) + W₃ * 1) with hτ₃
    have hτ : τ₁ + τ₂ + τ₃ = (0 : Matrix Z Z ℝ) + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃ := by
      simp only [hτ₁, hτ₂, hτ₃, hc₁, hc₂, hc₃, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
      module
    have hdec : τ₁ + τ₂ + τ₃ = (P * Xc + Q * Xy + Xc * L) - (P - Ph) * Xc - (Q - Qh) * Xy -
        Xc * (L - Lh) - (Ph * Xc - τ₁) - (Qh * Xy - τ₂) - (Xc * Lh - τ₃) := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [← hτ, hdec]
    have b1 : ‖(P - Ph) * Xc‖ ≤ C * ε ^ 4 * x := norm_mul_le_of (eP ▸ hP) hXcn
    have b2 : ‖(Q - Qh) * Xy‖ ≤ C * ε ^ 3 * (y * ε) := norm_mul_le_of (eQ ▸ hQ) hXyn
    have b3 : ‖Xc * (L - Lh)‖ ≤ x * (C * ε ^ 4) := norm_mul_le_of hXcn (eL ▸ hL)
    have tri : ∀ a b c d e f g : Matrix Z Z ℝ,
        ‖a - b - c - d - e - f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
      intro a b c d e f g
      have h1 := norm_sub_le (a - b - c - d - e - f) g
      have h2 := norm_sub_le (a - b - c - d - e) f
      have h3 := norm_sub_le (a - b - c - d) e
      have h4 := norm_sub_le (a - b - c) d
      have h5 := norm_sub_le (a - b) c
      have h6 := norm_sub_le a b
      linarith
    refine (tri _ _ _ _ _ _ _).trans ?_
    have e2 : C * ε ^ 3 * (y * ε) = C * y * ε ^ 4 := by ring
    have e1 : C * ε ^ 4 * x = C * x * ε ^ 4 := by ring
    have e3 : x * (C * ε ^ 4) = x * C * ε ^ 4 := by ring
    rw [hkP, hkQ, hkL]
    nlinarith [h1', b1, b2, b3, t1, t2, t3]
  -- the bottom rows
  have hbot : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(0 : Matrix Y Z ℝ) + ε • d₁ + ε ^ 2 • d₂‖ ≤
      (C + C * x + C * y + y * C + kR + kS + kY + ‖d₃‖) * ε ^ 3 := by
    filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
    obtain ⟨P, Q, R, S, L, hP, -, hR, hS, hL, -, h2'⟩ := hε
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans hP
      exact nonneg_of_mul_nonneg_left this (by positivity)
    set Xc := (1 : Matrix Z Z ℝ) + ε • W₁ + ε ^ 2 • W₂ + ε ^ 3 • W₃ with hXc
    set Xy := ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃ with hXy
    set Rh := (0 : Matrix Y Z ℝ) + ε • R₁ + ε ^ 2 • R₂ + ε ^ 3 • (0 : Matrix Y Z ℝ) with hRh
    set Sh := E + ε • S₁ + ε ^ 2 • (0 : Matrix Y Y ℝ) + ε ^ 3 • (0 : Matrix Y Y ℝ) with hSh
    set Lh := (1 : Matrix Z Z ℝ) + ε • (T • G₁) + ε ^ 2 • N' + ε ^ 3 • N₃' with hLh
    have eR : R - Rh = R - ε • R₁ - ε ^ 2 • R₂ := by rw [hRh]; simp only [smul_zero]; abel
    have eS : S - Sh = S - E - ε • S₁ := by rw [hSh]; simp only [smul_zero]; abel
    have eL : L - Lh = L - (1 + (ε * T) • G₁ + ε ^ 2 • N' + ε ^ 3 • N₃') := by
      rw [hLh, mul_smul]
    have eXy : Xy = (0 : Matrix Y Z ℝ) + ε • Y₁ + ε ^ 2 • Y₂ + ε ^ 3 • Y₃ := by
      rw [hXy, zero_add]
    have hXcn : ‖Xc‖ ≤ x := norm_cubic_le _ _ _ _ h0.le h1.le
    have hXyn : ‖Xy‖ ≤ y * ε := norm_cubic_le' _ _ _ h0.le h1.le
    have t4 := norm_mul_cubic_sub_le (0 : Matrix Y Z ℝ) R₁ R₂ 0 1 W₁ W₂ W₃ h0.le h1.le
    have t5 := norm_mul_cubic_sub_le E S₁ (0 : Matrix Y Y ℝ) 0 0 Y₁ Y₂ Y₃ h0.le h1.le
    have t6 := norm_mul_cubic_sub_le (0 : Matrix Y Z ℝ) Y₁ Y₂ Y₃ 1 (T • G₁) N' N₃' h0.le h1.le
    rw [← hRh, ← hXc] at t4
    rw [← hSh, ← eXy] at t5
    rw [← eXy, ← hLh] at t6
    set τ₄ := (0 : Matrix Y Z ℝ) * (1 : Matrix Z Z ℝ) +
      ε • ((0 : Matrix Y Z ℝ) * W₁ + R₁ * (1 : Matrix Z Z ℝ)) +
      ε ^ 2 • ((0 : Matrix Y Z ℝ) * W₂ + R₁ * W₁ + R₂ * (1 : Matrix Z Z ℝ)) +
      ε ^ 3 • ((0 : Matrix Y Z ℝ) * W₃ + R₁ * W₂ + R₂ * W₁ + (0 : Matrix Y Z ℝ) *
        (1 : Matrix Z Z ℝ)) with hτ₄
    set τ₅ := E * (0 : Matrix Y Z ℝ) + ε • (E * Y₁ + S₁ * (0 : Matrix Y Z ℝ)) +
      ε ^ 2 • (E * Y₂ + S₁ * Y₁ + (0 : Matrix Y Y ℝ) * (0 : Matrix Y Z ℝ)) +
      ε ^ 3 • (E * Y₃ + S₁ * Y₂ + (0 : Matrix Y Y ℝ) * Y₁ + (0 : Matrix Y Y ℝ) *
        (0 : Matrix Y Z ℝ)) with hτ₅
    set τ₆ := (0 : Matrix Y Z ℝ) * (1 : Matrix Z Z ℝ) +
      ε • ((0 : Matrix Y Z ℝ) * (T • G₁) + Y₁ * (1 : Matrix Z Z ℝ)) +
      ε ^ 2 • ((0 : Matrix Y Z ℝ) * N' + Y₁ * (T • G₁) + Y₂ * (1 : Matrix Z Z ℝ)) +
      ε ^ 3 • ((0 : Matrix Y Z ℝ) * N₃' + Y₁ * N' + Y₂ * (T • G₁) + Y₃ * (1 : Matrix Z Z ℝ))
      with hτ₆
    have hτ : τ₄ + τ₅ + τ₆ = (0 : Matrix Y Z ℝ) + ε • d₁ + ε ^ 2 • d₂ + ε ^ 3 • d₃ := by
      simp only [hτ₄, hτ₅, hτ₆, hd₁, hd₂, hd₃, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add]
      module
    have hdec : τ₄ + τ₅ + τ₆ = (R * Xc + S * Xy + Xy * L) - (R - Rh) * Xc - (S - Sh) * Xy -
        Xy * (L - Lh) - (Rh * Xc - τ₄) - (Sh * Xy - τ₅) - (Xy * Lh - τ₆) := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
    have e0 : (0 : Matrix Y Z ℝ) + ε • d₁ + ε ^ 2 • d₂ = (τ₄ + τ₅ + τ₆) - ε ^ 3 • d₃ := by
      rw [hτ]; abel
    rw [e0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hdec]
    have b1 : ‖(R - Rh) * Xc‖ ≤ C * ε ^ 3 * x := norm_mul_le_of (eR ▸ hR) hXcn
    have b2 : ‖(S - Sh) * Xy‖ ≤ C * ε ^ 2 * (y * ε) := norm_mul_le_of (eS ▸ hS) hXyn
    have b3 : ‖Xy * (L - Lh)‖ ≤ y * ε * (C * ε ^ 4) := norm_mul_le_of hXyn (eL ▸ hL)
    have tri : ∀ a b c d e f g : Matrix Y Z ℝ,
        ‖a - b - c - d - e - f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
      intro a b c d e f g
      have h1 := norm_sub_le (a - b - c - d - e - f) g
      have h2 := norm_sub_le (a - b - c - d - e) f
      have h3 := norm_sub_le (a - b - c - d) e
      have h4 := norm_sub_le (a - b - c) d
      have h5 := norm_sub_le (a - b) c
      have h6 := norm_sub_le a b
      linarith
    have ht := tri (R * Xc + S * Xy + Xy * L) ((R - Rh) * Xc) ((S - Sh) * Xy) (Xy * (L - Lh))
      (Rh * Xc - τ₄) (Sh * Xy - τ₅) (Xy * Lh - τ₆)
    have p43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
    have p53 : ε ^ 5 ≤ ε ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
    have q1 : C * ε ^ 4 ≤ C * ε ^ 3 := mul_le_mul_of_nonneg_left p43 hC0
    have q2 : C * ε ^ 2 * (y * ε) = C * y * ε ^ 3 := by ring
    have q3 : y * ε * (C * ε ^ 4) ≤ y * C * ε ^ 3 := by
      have : y * ε * (C * ε ^ 4) = y * C * ε ^ 5 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left p53 (by positivity)
    have q4 : C * ε ^ 3 * x = C * x * ε ^ 3 := by ring
    have q5 : (‖R₁‖ + ‖R₂‖ + ‖(0 : Matrix Y Z ℝ)‖) * (‖W₁‖ + ‖W₂‖ + ‖W₃‖) * ε ^ 4 ≤
        kR * ε ^ 3 := mul_le_mul_of_nonneg_left p43 (by positivity)
    have q6 : (‖S₁‖ + ‖(0 : Matrix Y Y ℝ)‖ + ‖(0 : Matrix Y Y ℝ)‖) * (‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖) *
        ε ^ 4 ≤ kS * ε ^ 3 := mul_le_mul_of_nonneg_left p43 (by positivity)
    have q7 : (‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖) * (‖T • G₁‖ + ‖N'‖ + ‖N₃'‖) * ε ^ 4 ≤ kY * ε ^ 3 :=
      mul_le_mul_of_nonneg_left p43 (by positivity)
    nlinarith [h2', b1, b2, b3, t4, t5, t6]
  -- the coefficients vanish
  obtain ⟨-, hc₁0, hc₂0, hc₃0⟩ := matrix_coeffs_eq_zero_four htop
  obtain ⟨-, hd₁0, hd₂0⟩ := matrix_coeffs_eq_zero_three hbot
  have hG : G₁ = M := by
    have h1 : T • (G₁ - M) = 0 := by rw [smul_sub, ← hc₁]; exact hc₁0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hT)
  have hinv : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul _ hE
  have hY₁ : Y₁ = -((1 + E)⁻¹ * R₁) := by
    have h1 : (1 + E) * Y₁ = -R₁ := by
      rw [Matrix.add_mul, Matrix.one_mul]
      exact eq_neg_of_add_eq_zero_left (by rw [← hd₁0, hd₁]; abel)
    rw [← Matrix.mul_neg, ← h1, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hY₂ : Y₂ = -((1 + E)⁻¹ * (R₂ + R₁ * W₁ + S₁ * Y₁ + Y₁ * (T • G₁))) := by
    have h1 : (1 + E) * Y₂ = -(R₂ + R₁ * W₁ + S₁ * Y₁ + Y₁ * (T • G₁)) := by
      rw [Matrix.add_mul, Matrix.one_mul]
      exact eq_neg_of_add_eq_zero_left (by rw [← hd₂0, hd₂]; abel)
    rw [← Matrix.mul_neg, ← h1, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hN' : N' = N + Q₁ * (1 + E)⁻¹ * R₁ + T • (M * W₁ - W₁ * M) := by
    have h2 : N' = N - Q₁ * Y₁ - W₁ * (T • G₁) + (T • M) * W₁ := by
      rw [← sub_eq_zero, ← hc₂0, hc₂]; abel
    rw [h2, hY₁, hG]
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub]
    abel
  refine ⟨hG, hN', ?_⟩
  have h3 : N₃' = N₃ - Q₁ * Y₂ - Q₂ * Y₁ - W₁ * N' - W₂ * (T • G₁) + (T • M) * W₂ + N * W₁ := by
    rw [← sub_eq_zero, ← hc₃0, hc₃]; abel
  rw [h3, hY₂, hY₁, hN', hG]
  simp only [BlockDecoupling.effThird, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub,
    smul_neg]
  module

end Basis

/-! ## Basis-free quantities of the critical block -/

section Invariants

/-- **What a change of basis leaves of the effective matrices.** For `2 × 2` matrices, the
change of `basis_change_coefficients` (`N' = N + T[M, W₁]`,
`N₃' = N₃ + [N, W₁] + T[M, W₂] − T W₁[M, W₁]`) keeps `tr N`, `mixedDet(M, N)`, `tr N₃` and
`det N + T mixedDet(M, N₃)`: the decisive quantities of `CriticalExpansion` are basis-free. -/
@[tmio T, powerlib_foundation] theorem basis_invariants (T : ℝ)
    (M N N₃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (N + T • (M * W₁ - W₁ * M)).trace = N.trace ∧
    mixedDet M (N + T • (M * W₁ - W₁ * M)) = mixedDet M N ∧
    (N₃ + (N * W₁ - W₁ * N) + T • (M * W₂ - W₂ * M) -
      T • (W₁ * (M * W₁ - W₁ * M))).trace = N₃.trace ∧
    (N + T • (M * W₁ - W₁ * M)).det + T * mixedDet M (N₃ + (N * W₁ - W₁ * N) +
      T • (M * W₂ - W₂ * M) - T • (W₁ * (M * W₁ - W₁ * M))) = N.det + T * mixedDet M N₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, mixedDet, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    ring

/-- **The second-order invariants are complete.** For a `2 × 2` matrix `M` that is not a multiple
of `I` (`M₀₁ ≠ 0`, `M₁₀ ≠ 0` or `M₀₀ ≠ M₁₁`) and `T ≠ 0`, two matrices `N`, `N'` have the same trace
and the same `mixedDet` with `M` exactly when `N' = N + T[M, W]` for some `W`: the second-order
coefficient of the critical block is fixed by the basis only up to `T[M, W]`, and `tr N`,
`mixedDet(M, N)` are all the basis-free information it carries. -/
@[tmio T, powerlib_foundation] theorem second_order_invariants_complete {T : ℝ} (hT : T ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1) (N N' : Matrix (Fin 2) (Fin 2) ℝ) :
    (N'.trace = N.trace ∧ mixedDet M N' = mixedDet M N) ↔
      ∃ W : Matrix (Fin 2) (Fin 2) ℝ, N' = N + T • (M * W - W * M) := by
  constructor
  · rintro ⟨htr, hmd⟩
    simp only [Matrix.trace_fin_two] at htr
    simp only [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hmd
    have hc : (M 0 0 - M 1 1) * (N' 0 0 - N 0 0) + M 0 1 * (N' 1 0 - N 1 0) +
        M 1 0 * (N' 0 1 - N 0 1) = 0 := by linear_combination -hmd + M 0 0 * htr
    by_cases h01 : M 0 1 = 0
    · by_cases h10 : M 1 0 = 0
      · have hd : M 0 0 - M 1 1 ≠ 0 := by
          rcases hM with h | h | h
          · exact absurd h01 h
          · exact absurd h10 h
          · exact sub_ne_zero.mpr h
        have hx : N' 0 0 - N 0 0 = 0 := by
          rw [h01, h10] at hc
          have : (M 0 0 - M 1 1) * (N' 0 0 - N 0 0) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hd
        refine ⟨!![0, (N' 0 1 - N 0 1) / (T * (M 0 0 - M 1 1));
          -((N' 1 0 - N 1 0) / (T * (M 0 0 - M 1 1))), 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h01, h10] <;>
          (try field_simp) <;>
          first | linear_combination hx | linear_combination htr | linear_combination htr - hx |
            linear_combination hc | ring
      · refine ⟨!![(N' 1 0 - N 1 0) / (T * M 1 0), -((N' 0 0 - N 0 0) / (T * M 1 0)); 0, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
          (try field_simp) <;>
          first | linear_combination hc | linear_combination htr | ring
    · refine ⟨!![0, 0; (N' 0 0 - N 0 0) / (T * M 0 1), (N' 0 1 - N 0 1) / (T * M 0 1)], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
        (try field_simp) <;>
        first | linear_combination hc | linear_combination M 0 1 * htr | ring
  · rintro ⟨W, rfl⟩
    exact ⟨(basis_invariants T M N N W W).1, (basis_invariants T M N N W W).2.1⟩

/-- **The third-order invariants are complete.** For a `2 × 2` matrix `M` that is not a multiple
of `I` and `T ≠ 0`, two pairs `(N, N₃)`, `(N', N₃')` have the same `tr N`, `mixedDet(M, N)`,
`tr N₃` and `K = det N + T mixedDet(M, N₃)` exactly when they differ by a change of basis
`I + εW₁ + ε²W₂`: `N' = N + T[M, W₁]`, `N₃' = N₃ + [N, W₁] + T[M, W₂] − T W₁[M, W₁]`
(`second_order_invariants_complete` twice: first for `W₁`, then for `W₂`, the `K`-equality giving
the `mixedDet` of the third-order coefficients). So `tr N_eff3` and `K_eff` are all the
basis-free content of `N_eff3` given `N_eff`. -/
@[tmio T, powerlib_foundation] theorem third_order_invariants_complete {T : ℝ} (hT : T ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1)
    (N N₃ N' N₃' : Matrix (Fin 2) (Fin 2) ℝ) :
    (N'.trace = N.trace ∧ mixedDet M N' = mixedDet M N ∧ N₃'.trace = N₃.trace ∧
        N'.det + T * mixedDet M N₃' = N.det + T * mixedDet M N₃) ↔
      ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ, N' = N + T • (M * W₁ - W₁ * M) ∧
        N₃' = N₃ + (N * W₁ - W₁ * N) + T • (M * W₂ - W₂ * M) - T • (W₁ * (M * W₁ - W₁ * M)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨W₁, hW₁⟩ := (second_order_invariants_complete hT hM N N').mp ⟨h1, h2⟩
    set N₃'' := N₃ + (N * W₁ - W₁ * N) + T • (M * 0 - 0 * M) - T • (W₁ * (M * W₁ - W₁ * M))
      with hN₃''
    obtain ⟨-, -, i3, i4⟩ := basis_invariants T M N N₃ W₁ 0
    rw [← hW₁] at i4
    have hmd : mixedDet M N₃' = mixedDet M N₃'' := by
      have : T * mixedDet M N₃' = T * mixedDet M N₃'' := by linarith
      exact mul_left_cancel₀ hT this
    obtain ⟨W₂, hW₂⟩ := (second_order_invariants_complete hT hM N₃'' N₃').mp
      ⟨by rw [h3, i3], hmd⟩
    refine ⟨W₁, W₂, hW₁, ?_⟩
    rw [hW₂, hN₃'']
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, add_zero]
    abel
  · rintro ⟨W₁, W₂, rfl, rfl⟩
    obtain ⟨i1, i2, i3, i4⟩ := basis_invariants T M N N₃ W₁ W₂
    exact ⟨i1, i2, i3, i4⟩

end Invariants

/-! ## The core: the frame and the subbundle bases -/

section Core

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open BlockThirdOrderClosedForm (HData coreData realify realify2 modV taylorN taylorN3 hr)
open ThirdOrderIdentification (subG₁ subG₂ subG₃)

/-- **The first-order coefficient of the subbundle basis.** The critical rows of
`X(ε, 0) = realify (V Z(ε, 0))` (`BlockThirdOrderClosedForm.subX`) are
`I + εW₁ + ε²W₂ + ε³W₃`; `W₁ = realify2 (p₁, q₁)` with `p₁`, `q₁` the critical modal
components of the first-order harmonics at `t = 0`, `p₁ = ∑ₘ c₁(m)_p`, `q₁ = ∑ₘ c₁(m)_q`. -/
def subW₁ (D : HData Y) : Matrix (Fin 2) (Fin 2) ℝ :=
  realify2 (∑ m ∈ hr, D.c1 m (Sum.inl 0)) (∑ m ∈ hr, D.c1 m (Sum.inl 1))

/-- The second-order coefficient `W₂ = realify2 (∑ₘ c₂(m)_p, ∑ₘ c₂(m)_q)` of the critical rows of
the subbundle basis `X(ε, 0)`. -/
def subW₂ (D : HData Y) : Matrix (Fin 2) (Fin 2) ℝ :=
  realify2 (∑ m ∈ hr, D.c2 m (Sum.inl 0)) (∑ m ∈ hr, D.c2 m (Sum.inl 1))

@[tmio T, powerlib_foundation] private theorem realify_toRows₁ (v : Fin 2 ⊕ Y → ℂ) :
    (realify (modV *ᵥ v)).toRows₁ = realify2 (v (Sum.inl 0)) (v (Sum.inl 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realify, realify2, modV, Matrix.toRows₁, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem ev_zero (D : HData Y) (c : ℤ → Fin 2 ⊕ Y → ℂ) :
    D.ev c 0 = ∑ m ∈ hr, c m := by
  simp [HData.ev, HData.eh]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem ev_c0_zero (D : HData Y) :
    D.ev BlockThirdOrderClosedForm.c0 0 = Pi.single (Sum.inl 0) 1 := by
  rw [HData.ev, Finset.sum_eq_single (1 : ℤ)]
  · simp [HData.eh, BlockThirdOrderClosedForm.c0]
  · intro m _ hm; simp [BlockThirdOrderClosedForm.c0, hm]
  · intro h; exact absurd (by simp [hr] : (1 : ℤ) ∈ hr) h

@[tmio T, powerlib_foundation] private theorem realify_modV_single' :
    realify (modV *ᵥ (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ)) =
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  classical
  ext (i | i) j
  · fin_cases i <;> fin_cases j <;> simp [realify, modV, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.fromRows_apply_inl]
  · fin_cases j <;> simp [realify, modV, Matrix.fromRows_apply_inr]

@[tmio T, powerlib_foundation] private theorem realify_modV_smul (r : ℝ) (v : Fin 2 ⊕ Y → ℂ) :
    realify (modV *ᵥ ((r : ℂ) • v)) = r • realify (modV *ᵥ v) := by
  rw [Matrix.mulVec_smul]
  ext i j; fin_cases j <;> simp [realify]

/-- The subbundle basis at `t = 0` is a cubic polynomial in `ε`:
`X(ε, 0) = [I; 0] + εX₁ + ε²X₂ + ε³X₃`, `X_k = realify (V Z_k(0))`. -/
@[tmio T, powerlib_foundation] private theorem subX_zero_eq (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    BlockThirdOrderClosedForm.subX ω As A B ε 0 =
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 +
        ε • realify (modV *ᵥ (coreData ω As A B).ev (coreData ω As A B).c1 0) +
        ε ^ 2 • realify (modV *ᵥ (coreData ω As A B).ev (coreData ω As A B).c2 0) +
        ε ^ 3 • realify (modV *ᵥ (coreData ω As A B).ev (coreData ω As A B).c3 0) := by
  rw [BlockThirdOrderClosedForm.subX, HData.zeta, ev_c0_zero, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_add, BlockThirdOrderClosedForm.realify_add,
    BlockThirdOrderClosedForm.realify_add, BlockThirdOrderClosedForm.realify_add,
    realify_modV_single',
    show ((ε : ℂ) ^ 2) = ((ε ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show ((ε : ℂ) ^ 3) = ((ε ^ 3 : ℝ) : ℂ) by push_cast; ring,
    realify_modV_smul, realify_modV_smul, realify_modV_smul]

omit [DecidableEq Y] in
/-- The two block rows of `Φ X + X L` for `Φ = [[P, Q], [R, S]]`, `X = [X_a; X_b]`. -/
@[tmio T, powerlib_foundation] private theorem rows_le {P L : Matrix (Fin 2) (Fin 2) ℝ}
    {Q : Matrix (Fin 2) Y ℝ} {R : Matrix Y (Fin 2) ℝ} {S : Matrix Y Y ℝ}
    {Xa : Matrix (Fin 2) (Fin 2) ℝ} {Xb : Matrix Y (Fin 2) ℝ} {c : ℝ}
    (h : ‖fromBlocks P Q R S * Matrix.fromRows Xa Xb + Matrix.fromRows Xa Xb * L‖ ≤ c) :
    ‖P * Xa + Q * Xb + Xa * L‖ ≤ c ∧ ‖R * Xa + S * Xb + Xb * L‖ ≤ c := by
  have e : fromBlocks P Q R S * Matrix.fromRows Xa Xb + Matrix.fromRows Xa Xb * L =
      Matrix.fromRows (P * Xa + Q * Xb + Xa * L) (R * Xa + S * Xb + Xb * L) := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    ext (i | i) j <;> rfl
  rw [e] at h
  refine ⟨le_trans ?_ h, le_trans ?_ h⟩
  · have := BlockAveraging.norm_submatrix_le (Matrix.fromRows (P * Xa + Q * Xb + Xa * L)
      (R * Xa + S * Xb + Xb * L)) Sum.inl (Function.Embedding.refl _)
    exact this
  · have := BlockAveraging.norm_submatrix_le (Matrix.fromRows (P * Xa + Q * Xb + Xa * L)
      (R * Xa + S * Xb + Xb * L)) Sum.inr (Function.Embedding.refl _)
    exact this

set_option maxHeartbeats 4000000 in
/-- **The effective matrices of the frame and of the subbundle.** For every core
`BlockAveraging.fullB s d ω A_s A₁ B ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`), with the standard
form `F = BlockAveraging.FzcB s d ω T A_s A₁ B`, `E = e^{TA_s}`, the harmonic data
`D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))`, `G_k = realify2 (a_k, b_k)` and the
coefficients `W₁ = subW₁ D`, `W₂ = subW₂ D` of the critical rows of the subbundle basis:
* `F̄₁₁ = G₁` (as matrices);
* `taylorN T G₁ G₂ = N_eff + T[G₁, W₁]`, `N_eff = BlockBoundary.effSecond F T E`;
* `taylorN3 T G₁ G₂ G₃ = N_eff3 + [N_eff, W₁] + T[G₁, W₂] − T W₁[G₁, W₁]`,
  `N_eff3 = BlockThirdOrder.effThirdFrame F T E` (`[X, Z] = XZ − ZX`).
The two critical blocks are conjugate through the critical rows `I + εW₁ + ε²W₂ + O(ε³)` of the
subbundle basis (`basis_change_coefficients`, with the frame blocks of
`BlockThirdOrder.frame_blocks_three` and the invariance `BlockThirdOrderClosedForm.subX_monodromy`
of the subbundle). -/
@[tmio T, powerlib_foundation] theorem effective_matrices {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B t).toBlocks₁₁ =
      subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) ∧
    taylorN (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) =
      BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) +
        (2 * Real.pi / ω) •
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) -
            subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) ∧
    taylorN3 (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₃ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) =
      BlockThirdOrder.effThirdFrame (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) +
        (BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
            (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) *
            subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) -
          subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
            BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
              (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) +
        (2 * Real.pi / ω) •
          (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              subW₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) -
            subW₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
              subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) -
        (2 * Real.pi / ω) •
          (subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
            (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
                subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) -
              subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
                subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  set T := 2 * Real.pi / ω with hTdef
  set E := BlockAveraging.expS As T with hE
  set F := BlockAveraging.FzcB s d ω T As A B with hF
  set B' := B + fromBlocks (slowFlowMatrix s d 0) 0 0 0 with hB'
  set D := coreData ω As A B' with hD
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFbar
  obtain ⟨MF, hM0, hMF⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  have hf3 := BlockThirdOrder.frame_blocks_three (E := E) hT
    (BlockAveraging.continuous_FzcB s d ω T As A B) hM0 hMF
  set Cf := (1 + ‖E‖) * (‖Boundary.secondTerm F T‖ + ‖ThirdOrder.thirdTerm F T‖ + MF * T *
    (MF * T * (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
      Real.exp (MF * T)))))) with hCf
  obtain ⟨C₂, hC₂, hsub⟩ := BlockThirdOrderClosedForm.subX_monodromy As A B' hω hρ
  obtain ⟨cy, hcy, hYe⟩ := BlockThirdOrderClosedForm.ypoly_expansion (subG₁ D) (subG₂ D)
    (subG₃ D) hT.le
  set X₁ := realify (modV *ᵥ D.ev D.c1 0) with hX₁
  set X₂ := realify (modV *ᵥ D.ev D.c2 0) with hX₂
  set X₃ := realify (modV *ᵥ D.ev D.c3 0) with hX₃
  have hE1 := BlockCoreClosedForm.isUnit_one_add_of_spectralRadius hρ
  have key := basis_change_coefficients (T := T) hT.ne' (M := Fbar.toBlocks₁₁)
    (N := (Boundary.secondTerm F T).toBlocks₁₁) (N₃ := (ThirdOrder.thirdTerm F T).toBlocks₁₁)
    (G₁ := subG₁ D) (N' := taylorN T (subG₁ D) (subG₂ D))
    (N₃' := taylorN3 T (subG₁ D) (subG₂ D) (subG₃ D)) (W₁ := X₁.toRows₁) (W₂ := X₂.toRows₁)
    (W₃ := X₃.toRows₁) (Q₁ := -(T • Fbar.toBlocks₁₂)) (Q₂ := -(Boundary.secondTerm F T).toBlocks₁₂)
    (R₁ := T • (E * Fbar.toBlocks₂₁)) (R₂ := E * (Boundary.secondTerm F T).toBlocks₂₁)
    (Y₁ := X₁.toRows₂) (Y₂ := X₂.toRows₂) (Y₃ := X₃.toRows₂) (S₁ := T • (E * Fbar.toBlocks₂₂))
    hE1 (C := Cf + C₂ + cy) ?_
  · have hW₁ : X₁.toRows₁ = subW₁ D := by
      rw [hX₁, realify_toRows₁, ev_zero, subW₁, Finset.sum_apply, Finset.sum_apply]
    have hW₂ : X₂.toRows₁ = subW₂ D := by
      rw [hX₂, realify_toRows₁, ev_zero, subW₂, Finset.sum_apply, Finset.sum_apply]
    obtain ⟨h1, h2, h3⟩ := key
    refine ⟨h1.symm, ?_, ?_⟩
    · rw [h2, hW₁, h1]; rfl
    · rw [h3, hW₁, hW₂, h1]; rfl
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT one_pos] with ε ⟨h0, h1⟩
    obtain ⟨f1, f2, f3, f4⟩ := hf3 ε h0 h1.le
    set Φz := Periodic.monodromy (fun t => ε • F t) T 0 with hΦz
    have hΦ : Periodic.monodromy (BlockAveraging.fullB 0 0 ω As A B' ε) T 0 =
        fromBlocks (-Φz.toBlocks₁₁) (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁) (E * Φz.toBlocks₂₂) := by
      rw [hB', ← BlockThirdOrderClosedForm.fullB_sd]
      exact BlockThirdOrder.monodromy_fullB_frame s d hω As A B ε
    set L := BlockThirdOrderClosedForm.ypoly (BlockThirdOrderClosedForm.subG ω As A B' ε) T
      with hL
    have hG : BlockThirdOrderClosedForm.subG ω As A B' ε =
        ε • subG₁ D + ε ^ 2 • subG₂ D + ε ^ 3 • subG₃ D :=
      BlockThirdOrderClosedForm.subG_eq As A B' ε
    have hLb := hYe ε h0.le h1.le
    rw [← hG, ← hL] at hLb
    have hX0 : BlockThirdOrderClosedForm.subX ω As A B' ε 0 =
        Matrix.fromRows (1 + ε • X₁.toRows₁ + ε ^ 2 • X₂.toRows₁ + ε ^ 3 • X₃.toRows₁)
          (ε • X₁.toRows₂ + ε ^ 2 • X₂.toRows₂ + ε ^ 3 • X₃.toRows₂) := by
      rw [subX_zero_eq]
      ext (i | i) j <;> simp [Matrix.toRows₁, Matrix.toRows₂, hX₁, hX₂, hX₃, hD]
    have hs := hsub ε h0 h1.le
    rw [hΦ, hX0] at hs
    obtain ⟨htop, hbot⟩ := rows_le hs
    have hw : ∀ k : ℕ, ∀ z : ℝ, z ≤ Cf * ε ^ k → z ≤ (Cf + C₂ + cy) * ε ^ k := fun k z hz =>
      hz.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hw2 : ∀ z : ℝ, z ≤ C₂ * ε ^ 4 → z ≤ (Cf + C₂ + cy) * ε ^ 4 := fun z hz =>
      hz.trans (mul_le_mul_of_nonneg_right (by
        have : 0 ≤ Cf := by positivity
        linarith) (by positivity))
    have hw3 : ∀ z : ℝ, z ≤ cy * ε ^ 4 → z ≤ (Cf + C₂ + cy) * ε ^ 4 := fun z hz =>
      hz.trans (mul_le_mul_of_nonneg_right (by
        have : 0 ≤ Cf := by positivity
        linarith) (by positivity))
    exact ⟨-Φz.toBlocks₁₁, -Φz.toBlocks₁₂, E * Φz.toBlocks₂₁, E * Φz.toBlocks₂₂, L,
      hw _ _ f1, hw _ _ f2, hw _ _ f3, hw _ _ f4, hw3 _ hLb, hw2 _ htop, hw2 _ hbot⟩

end Core

/-! ## The difference in closed form -/

section Closed

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open BlockThirdOrderClosedForm (HData coreData realify2 taylorN taylorN3 hr c0 cj)
open ThirdOrderIdentification (subG₁ subG₂ subG₃)

/-- **The first-order data in modal form**: `a₁ = C_pp`, `b₁ = (A₋)_qp` (the entries of the modal
matrices of `HData` at the critical eigenvector `p` and its conjugate `q`). -/
@[tmio T, powerlib_foundation] theorem a1_b1_eq (D : HData Y) :
    D.a1 = D.C (Sum.inl 0) (Sum.inl 0) ∧ D.b1 = D.Am (Sum.inl 1) (Sum.inl 0) := by
  constructor
  · simp [HData.a1, HData.lin, c0]
  · simp [HData.b1, HData.lin, c0]

/-- **The first-order coefficient of the subbundle basis in closed form.**
`W₁ = realify2 (p₁, q₁)` with `p₁ = ((A₊)_pp − (A₋)_pp)/(2jν)` and
`q₁ = C_qp/(2jν) + (A₊)_qp/(4jν)`: the first-order harmonics `c₁(m)`, `m = −1, 1, 3`, at `t = 0`
(`HData.c1_eq_zero`). -/
@[tmio T, powerlib_foundation] theorem subW₁_eq (D : HData Y) :
    subW₁ D = realify2
      ((D.Ap (Sum.inl 0) (Sum.inl 0) - D.Am (Sum.inl 0) (Sum.inl 0)) / (I * 2 * (D.ν : ℂ)))
      (D.C (Sum.inl 1) (Sum.inl 0) / (I * 2 * (D.ν : ℂ)) +
        D.Ap (Sum.inl 1) (Sum.inl 0) / (I * 4 * (D.ν : ℂ))) := by
  have hsum : ∀ i : Fin 2, ∑ m ∈ hr, D.c1 m (Sum.inl i) =
      D.c1 (-1) (Sum.inl i) + D.c1 1 (Sum.inl i) + D.c1 3 (Sum.inl i) := by
    intro i
    rw [← Finset.sum_subset (s₁ := ({-1, 1, 3} : Finset ℤ)) (by decide)]
    · simp; ring
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [HData.c1_eq_zero D ⟨hm.1, hm.2.1, hm.2.2⟩]; rfl
  rw [subW₁, hsum, hsum]
  congr 1
  · simp [HData.c1, HData.solve, HData.rhs1, HData.lin, c0, cj, HData.a1]
    ring
  · simp [HData.c1, HData.solve, HData.rhs1, HData.lin, c0, cj, HData.b1]
    norm_num

/-- **The commutator of two matrices of the form `realify2`.** `G r = a r + b r̄`,
`W r = p r + q r̄` (`r = (1, −j)`): `GW − WG = realify2 (2j Im(b̄q), 2j(b Im p − q Im a))`. -/
@[tmio T, powerlib_foundation] theorem realify2_commutator (a b p q : ℂ) :
    realify2 a b * realify2 p q - realify2 p q * realify2 a b =
      realify2 (2 * I * ((starRingEnd ℂ b * q).im : ℂ))
        (2 * I * (b * (p.im : ℂ) - q * (a.im : ℂ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realify2] <;> ring

@[tmio T, powerlib_foundation] theorem realify2_eq_zero_iff (a b : ℂ) :
    realify2 a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [realify2] at h00 h01 h10 h11
    constructor <;> apply Complex.ext <;> simp <;> linarith
  · rintro ⟨rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify2]

/-- **When two matrices of the form `realify2` commute.** `realify2 a b` and `realify2 p q`
commute exactly when `Im(b̄q) = 0` and `b Im p = q Im a` (`realify2_commutator`). -/
@[tmio T, powerlib_foundation] theorem realify2_commute_iff (a b p q : ℂ) :
    realify2 a b * realify2 p q = realify2 p q * realify2 a b ↔
      (starRingEnd ℂ b * q).im = 0 ∧ b * (p.im : ℂ) = q * (a.im : ℂ) := by
  rw [← sub_eq_zero, realify2_commutator, realify2_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : ((starRingEnd ℂ b * q).im : ℂ) = 0 := by
        have h := mul_eq_zero.mp h1
        rcases h with h | h
        · exact absurd h (by simp)
        · exact h
      exact_mod_cast this
    · have h := (mul_eq_zero.mp h2).resolve_left (by simp)
      exact sub_eq_zero.mp h
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; simp, by rw [h2, sub_self, mul_zero]⟩

/-- **When the second-order effective matrices of a core are equal.** For every core with
`ρ(e^{TA_s}) < 1` (notation of `effective_matrices`): `N_eff = taylorN T G₁ G₂` exactly when
`G₁ = realify2 (a₁, b₁)` and `W₁ = subW₁ D` commute, i.e. (`realify2_commute_iff`, `subW₁_eq`,
`a1_b1_eq`) when `Im(b̄₁q₁) = 0` and `b₁ Im p₁ = q₁ Im a₁`. -/
@[tmio T, powerlib_foundation] theorem effSecond_eq_taylorN_iff {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) =
      taylorN (2 * Real.pi / ω)
        (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)))
        (subG₂ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) ↔
    subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
        subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
      subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
        subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) := by
  have hT : (2 * Real.pi / ω) ≠ 0 := by positivity
  rw [(effective_matrices hω As A B hρ).2.1]
  constructor
  · intro h
    set N := BlockBoundary.effSecond (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))
    set X := (2 * Real.pi / ω) •
      (subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
        subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) -
      subW₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) *
        subG₁ (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))) with hX
    have h' : X = 0 := by
      have e : X = (N + X) - N := by abel
      rw [e, ← h, sub_self]
    rw [hX] at h'
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hT)
  · intro h
    rw [h, sub_self, smul_zero, add_zero]

end Closed

/-! ## An explicit core where the effective matrices differ -/

section Example

open BlockThirdOrderClosedForm (HData coreData realify2 taylorN taylorN3 hr c0 cj modU modV)
open ThirdOrderIdentification (subG₁ subG₂ subG₃)

set_option maxHeartbeats 2000000 in
/-- **The effective matrices differ, and so do `det N_eff` and `mixedDet(F̄₁₁, N_eff3)`.** For
the core with one stable mode `A_s = [−1]`, no modulation (`A₁ = 0`), `s = d = 0` and the
constant part `B = diag(B₁₁, 0)`, `B₁₁ = [[1, −1], [1, −1]]` (an autonomous core whose `B₁₁` has a
rotating part `a₁ = j` and a counter-rotating part `C_qp = 1`), for every `ω > 0`
(`T = 2π/ω`): `G₁ = [[0, −1], [1, 0]]`, `W₁ = realify2 (0, 1/(jω))`, `[G₁, W₁] = diag(−2/ω, 2/ω)`
and
* `(N_eff)₀₀ = (taylorN T G₁ G₂)₀₀ + 4π/ω²` — the matrices differ;
* `det N_eff = det(taylorN T G₁ G₂) − 4T²/ω²` — the determinant alone is not basis-free;
* `mixedDet(F̄₁₁, N_eff3) = mixedDet(G₁, taylorN3 T G₁ G₂ G₃) + 4T/ω²` — nor is the third-order
  `mixedDet` alone; their combination `K_eff = det N_eff + T mixedDet(F̄₁₁, N_eff3)` is
  (`ThirdOrderIdentification.frame_subbundle_eq`). -/
@[tmio T, powerlib_foundation] theorem effective_matrices_differ {ω : ℝ} (hω : 0 < ω) :
    (BlockBoundary.effSecond (BlockAveraging.FzcB 0 0 ω (2 * Real.pi / ω) !![-1] 0
        (fromBlocks !![1, -1; 1, -1] 0 0 0)) (2 * Real.pi / ω)
        (BlockAveraging.expS !![-1] (2 * Real.pi / ω))) 0 0 =
      taylorN (2 * Real.pi / ω) (subG₁ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))
        (subG₂ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0))) 0 0 +
        4 * Real.pi / ω ^ 2 ∧
    (BlockBoundary.effSecond (BlockAveraging.FzcB 0 0 ω (2 * Real.pi / ω) !![-1] 0
        (fromBlocks !![1, -1; 1, -1] 0 0 0)) (2 * Real.pi / ω)
        (BlockAveraging.expS !![-1] (2 * Real.pi / ω))).det =
      (taylorN (2 * Real.pi / ω) (subG₁ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))
        (subG₂ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))).det -
        4 * (2 * Real.pi / ω) ^ 2 / ω ^ 2 ∧
    mixedDet ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        BlockAveraging.FzcB 0 0 ω (2 * Real.pi / ω) !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0) t).toBlocks₁₁
      (BlockThirdOrder.effThirdFrame (BlockAveraging.FzcB 0 0 ω (2 * Real.pi / ω) !![-1] 0
        (fromBlocks !![1, -1; 1, -1] 0 0 0)) (2 * Real.pi / ω)
        (BlockAveraging.expS !![-1] (2 * Real.pi / ω))) =
      mixedDet (subG₁ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))
        (taylorN3 (2 * Real.pi / ω) (subG₁ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))
        (subG₂ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))
        (subG₃ (coreData ω !![-1] 0
          (fromBlocks !![1, -1; 1, -1] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)))) +
        4 * (2 * Real.pi / ω) / ω ^ 2 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  set T := 2 * Real.pi / ω with hTdef
  set B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fromBlocks !![1, -1; 1, -1] 0 0 0 with hB
  set D := coreData ω !![-1] 0 (B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0) with hD
  have hρ : spectralRadius ℂ ((BlockAveraging.expS (!![-1] : Matrix (Fin 1) (Fin 1) ℝ)
      T).map (algebraMap ℝ ℂ)) < 1 := by
    have hq : ‖BlockAveraging.expS (!![-1] : Matrix (Fin 1) (Fin 1) ℝ) T‖ < 1 := by
      rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
      linarith
    exact BlockAveraging.spectralRadius_lt_one_of_norm _ hq
  have hAp : D.Ap = 0 := by simp [hD, coreData]
  have hAm : D.Am = 0 := by simp [hD, coreData]
  have hC00 : D.C (Sum.inl 0) (Sum.inl 0) = I := by
    simp [hD, coreData, hB, modU, modV, slowFlowMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring_nf
    simp
  have hC10 : D.C (Sum.inl 1) (Sum.inl 0) = 1 := by
    simp [hD, coreData, hB, modU, modV, slowFlowMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring_nf
    simp
    norm_num
  have hν : D.ν = ω / 2 := rfl
  have hG₁ : subG₁ D = !![0, -1; 1, 0] := by
    rw [subG₁, (a1_b1_eq D).1, (a1_b1_eq D).2, hC00, hAm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify2]
  have hW₁ : subW₁ D = !![0, 1 / ω; 1 / ω, 0] := by
    rw [subW₁_eq, hAp, hAm, hC10, hν]
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify2] <;> field_simp
  have hb2 : D.b2 = 0 := by
    have h0 : (Sum.elim ![(0 : ℂ), 0] (D.res (-1) *ᵥ fun _ => (0 : ℂ))) = 0 := by
      ext (i | i)
      · fin_cases i <;> simp
      · simp [Matrix.mulVec, dotProduct]
    simp [HData.b2, HData.lin, HData.c1, HData.solve, HData.rhs1, c0, HData.b1, hAp, hAm, h0]
  have hG₂ : subG₂ D 0 0 = subG₂ D 1 1 := by
    simp [subG₂, realify2, hb2]
  have key := effective_matrices (s := 0) (d := 0) hω !![-1] 0 B hρ
  have hK := (ThirdOrderIdentification.frame_subbundle_eq (s := 0) (d := 0) hω !![-1] 0 B
    hρ).2.2.2.2.2
  rw [← hD] at key hK
  obtain ⟨-, h2, -⟩ := key
  rw [hG₁, hW₁] at h2
  have hX : (!![0, -1; 1, 0] * !![0, 1 / ω; 1 / ω, 0] - !![0, 1 / ω; 1 / ω, 0] * !![0, -1; 1, 0] :
      Matrix (Fin 2) (Fin 2) ℝ) = !![-2 / ω, 0; 0, 2 / ω] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hX] at h2
  rw [hG₁]
  rw [hG₁] at hK
  set N := BlockBoundary.effSecond (BlockAveraging.FzcB 0 0 ω T !![-1] 0 B) T
    (BlockAveraging.expS !![-1] T) with hN
  set tN := taylorN T (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) (subG₂ D) with htN
  have e00 := congrFun (congrFun h2 0) 0
  have e01 := congrFun (congrFun h2 0) 1
  have e10 := congrFun (congrFun h2 1) 0
  have e11 := congrFun (congrFun h2 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one] at e00 e01 e10 e11
  have hN00 : N 0 0 = tN 0 0 + T * (2 / ω) := by rw [e00]; ring
  have hN11 : N 1 1 = tN 1 1 - T * (2 / ω) := by rw [e11]; ring
  have hN01 : N 0 1 = tN 0 1 := by rw [e01]; ring
  have hN10 : N 1 0 = tN 1 0 := by rw [e10]; ring
  have hdiag : tN 0 0 = tN 1 1 := by
    simp [htN, taylorN, hG₂]
  have hdetN : N.det = tN.det - 4 * T ^ 2 / ω ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN00, hN11, hN01, hN10, hdiag]
    ring
  refine ⟨?_, hdetN, ?_⟩
  · rw [hN00, hTdef]; ring
  · have hdef : BlockThirdOrder.frameThird (BlockAveraging.FzcB 0 0 ω T !![-1] 0 B) T
        (BlockAveraging.expS !![-1] T) = N.det + T * mixedDet ((T⁻¹ • ∫ t in (0 : ℝ)..T,
          BlockAveraging.FzcB 0 0 ω T !![-1] 0 B t).toBlocks₁₁)
          (BlockThirdOrder.effThirdFrame (BlockAveraging.FzcB 0 0 ω T !![-1] 0 B) T
            (BlockAveraging.expS !![-1] T)) := rfl
    rw [hdef, hdetN] at hK
    have hT0 : T ≠ 0 := hT.ne'
    have : T * (mixedDet ((T⁻¹ • ∫ t in (0 : ℝ)..T,
          BlockAveraging.FzcB 0 0 ω T !![-1] 0 B t).toBlocks₁₁)
          (BlockThirdOrder.effThirdFrame (BlockAveraging.FzcB 0 0 ω T !![-1] 0 B) T
            (BlockAveraging.expS !![-1] T)) -
        (mixedDet !![0, -1; 1, 0] (taylorN3 T !![0, -1; 1, 0] (subG₂ D) (subG₃ D)) +
          4 * T / ω ^ 2)) = 0 := by
      linear_combination hK
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hT0)

end Example

end powerlib.ParametricResonance.EffectiveMatrixIdentification
