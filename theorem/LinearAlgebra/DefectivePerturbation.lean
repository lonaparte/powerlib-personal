import theorem.LinearAlgebra.SpectralGroupCounting

/-! # Perturbation of a defective eigenvalue: the rate `ε^{1/q}` and its sharpness

An eigenvalue `e` of index `q` (the largest Jordan block at `e` has size `q`) makes the resolvent
grow like `|z − e|^{−q}`. If `‖(zI − E)⁻¹‖ ≤ C_r/|z − e|^q` for `0 < |z − e| ≤ ρ₀`, every `F`
keeps in `B(e, ρ)` the eigenvalues of `E` in `B(e, ρ₀)` as soon as `C_r ‖F − E‖ < ρ^q`, and each
eigenvalue `μ` of `F` with `|μ − e| ≤ ρ₀` satisfies `|μ − e|^q ≤ C_r ‖F − E‖`
(`eigenvalues_of_resolvent_growth`): the eigenvalues move by `O(‖F − E‖^{1/q})`. For the Jordan
block `J_q(e) = eI + N` (`N` the shift, `N^q = 0`) the hypothesis holds with `C_r = q`, `ρ₀ = 1`
(`jordan_resolvent`; `(zI − J)⁻¹ = Σ_{k<q} N^k/(z − e)^{k+1}`), so every `F` with
`q ‖F − J‖ < ρ^q ≤ 1` has all `q` eigenvalues in `B(e, ρ)`, `|μ − e|^q ≤ q ‖F − J‖`
(`jordan_perturbation`). The rate is attained: `J_q(e) + ε E_{q1}` (the corner perturbation,
norm `≤ ε`) has the eigenvalue `e + ε^{1/q}` (`jordan_corner_eigenvalue`, eigenvector
`(1, δ, …, δ^{q−1})`, `δ^q = ε`), so no bound `|μ − e| ≤ K ε^β` with `β > 1/q` holds
(`jordan_rate_sharp`). In contrast a semisimple eigenvalue moves by `O(ε)`
(`theorem/LinearAlgebra/SemisimplePerturbation.lean`, `Semisimple.semisimple_order_one`).

Scope.
* Generic: complex square matrices on a finite index type with the operator `L∞` norm; the
  Jordan block on `Fin q`; perturbations of arbitrary direction (upper bound) and the corner
  perturbation (sharpness).
* The resolvent bound for a general matrix with an eigenvalue of index `q` is a hypothesis here,
  verified for the Jordan block itself; it is proved for every matrix (from the minimal
  polynomial, no Jordan basis; the index is the kernel-stabilization exponent,
  `Resolvent.index_le_iff`), with the unconditional rate and its attainment, in
  `theorem/LinearAlgebra/ResolventGrowth.lean` (`Resolvent.resolvent_growth`,
  `Resolvent.eigenvalues_of_index`, `Resolvent.exists_perturbation_of_index`).
* Generic mathematics; no model family.

Source: Kato, *Perturbation Theory for Linear Operators*, Ch. II §1 (Puiseux expansions of the
eigenvalues at an exceptional point, `O(ε^{1/q})`); the standard counterexample `J_q + εE_{q1}`
(Trefethen–Embree, *Spectra and Pseudospectra*, §2); `SpectralCount.rootsIn_charpoly_ball_eq`,
`SpectralCount.isUnit_sub_of_resolvent`; Mathlib `mul_neg_geom_sum`,
`tendsto_rpow_neg_nhdsGT_zero`.

Results.
* `eigenvalues_of_resolvent_growth` — the `O(‖F − E‖^{1/q})` bound and the count.
* `jordanShift`, `jordanBlock`, `jordanCorner`; `jordan_resolvent`, `rootsIn_jordanBlock`,
  `jordan_perturbation`.
* `jordan_corner_eigenvalue`, `norm_jordanCorner_le`, `jordan_rate_sharp`.

Corrections.
None: the brief's claim "`O(ε^{1/q})` and no better in general" is proved as stated.

Family and connection conclusions.
None: static linear algebra.
-/

noncomputable section
namespace powerlib.LinearAlgebra.Defective

open Complex Polynomial Metric Set Matrix Topology Filter
open scoped Matrix.Norms.Operator
open SpectralCount (rootsIn)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Resolvent growth of order `q` gives the rate `‖F − E‖^{1/q}`.** If
`‖(zI − E)⁻¹‖ ≤ C_r/|z − e|^q` for `0 < |z − e| ≤ ρ₀` (`q > 0`), then for `0 < ρ ≤ ρ₀` and
`C_r ‖F − E‖ < ρ^q`, `F` has in `B(e, ρ)` as many eigenvalues as `E` has in `B(e, ρ₀)`, and every
eigenvalue `μ` of `F` with `|μ − e| ≤ ρ₀` satisfies `|μ − e|^q ≤ C_r ‖F − E‖`. -/
@[tmio T, powerlib_foundation] theorem eigenvalues_of_resolvent_growth {E : Matrix ι ι ℂ}
    {e : ℂ} {q : ℕ} (hq : 0 < q) {Cr ρ₀ : ℝ}
    (hres : ∀ z : ℂ, 0 < ‖z - e‖ → ‖z - e‖ ≤ ρ₀ → IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ Cr / ‖z - e‖ ^ q)
    {F : Matrix ι ι ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρρ₀ : ρ ≤ ρ₀) (hF : Cr * ‖F - E‖ < ρ ^ q) :
    rootsIn F.charpoly (ball e ρ) = rootsIn E.charpoly (ball e ρ₀) ∧
      ∀ μ ∈ spectrum ℂ F, ‖μ - e‖ ≤ ρ₀ → ‖μ - e‖ ^ q ≤ Cr * ‖F - E‖ := by
  have hCr : 0 ≤ Cr := by
    have h := (hres (e + ρ₀) (by simp; linarith) (by simp; rw [abs_of_pos (by linarith)])).2
    have h0 : 0 ≤ Cr / ‖e + ↑ρ₀ - e‖ ^ q := (norm_nonneg _).trans h
    have hpos : 0 < ‖e + ↑ρ₀ - e‖ ^ q := pow_pos (by simp; linarith) q
    exact (div_nonneg_iff.mp h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hpos)
  refine ⟨?_, fun μ hμ hμρ => ?_⟩
  · have hcount := SpectralCount.rootsIn_charpoly_ball_eq (E := E) (F := F) (c := e)
      (K := Cr / ρ ^ q) hρ (fun z hz => by
        have hz' : ‖z - e‖ = ρ := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
        have h := hres z (by rw [hz']; exact hρ) (by rw [hz']; exact hρρ₀)
        rwa [hz'] at h) (by rw [div_mul_eq_mul_div, div_lt_one (pow_pos hρ q)]; exact hF)
    rw [hcount]
    refine SpectralCount.rootsIn_congr (fun z hz => ⟨fun h => ?_, fun h => ?_⟩)
      (Matrix.charpoly_monic E).ne_zero
    · exact ball_subset_ball hρρ₀ h
    · by_cases hze : z = e
      · rw [hze]; exact mem_ball_self hρ
      · exfalso
        have hpos : 0 < ‖z - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hze)
        obtain ⟨hu, -⟩ := hres z hpos (by rw [← dist_eq_norm]; exact (mem_ball.mp h).le)
        rw [IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
          at hz
        exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hz
  · by_cases hμe : μ = e
    · rw [hμe, sub_self, norm_zero, zero_pow hq.ne']; positivity
    · by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖μ - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμe)
      obtain ⟨hu, hK⟩ := hres μ hpos hμρ
      have hu' := SpectralCount.isUnit_sub_of_resolvent hu hK
        (by rw [div_mul_eq_mul_div, div_lt_one (pow_pos hpos q)]; exact hlt)
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      exact hμ hu'

/-! ## The Jordan block -/

/-- The nilpotent shift on `Fin q`: ones on the superdiagonal. -/
def jordanShift (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j then 1 else 0

/-- The Jordan block `J_q(e) = eI + N`. -/
def jordanBlock (q : ℕ) (e : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  e • (1 : Matrix (Fin q) (Fin q) ℂ) + jordanShift q

/-- The corner matrix `E_{q1}`: a single one in the lower left corner. -/
def jordanCorner (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then 1 else 0

@[tmio T, powerlib_foundation] private theorem shift_pow (q k : ℕ) :
    jordanShift q ^ k = Matrix.of fun i j : Fin q => if (i : ℕ) + k = j then (1 : ℂ) else 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.of_apply, add_zero, ite_eq_right fun h'' => h (Fin.ext h'')]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, jordanShift]
    by_cases h : (i : ℕ) + k < q
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + k, h⟩]
      · simp only [ite_true, one_mul]
        by_cases hj : (i : ℕ) + k + 1 = j
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]
      · intro l _ hl
        have : ¬ ((i : ℕ) + k = l) := fun h' => hl (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have : ¬ ((i : ℕ) + (k + 1) = j) := by have := j.2; omega
        simp [this]
      · intro l _
        have : ¬ ((i : ℕ) + k = l) := by have := l.2; omega
        simp [this]

@[tmio T, powerlib_foundation] private theorem shift_pow_card (q : ℕ) : jordanShift q ^ q = 0 := by
  rw [shift_pow]
  ext i j
  have : ¬ ((i : ℕ) + q = j) := by have := j.2; omega
  simp [this]

@[tmio T, powerlib_foundation] private theorem norm_le_one_of_rows {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (hA : ∀ i, ∀ j j', A i j ≠ 0 → A i j' ≠ 0 → j = j')
    (h1 : ∀ i j, ‖A i j‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have : ((Finset.univ : Finset (Fin q)).sup fun i => ∑ j, ‖A i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    by_cases hex : ∃ j, A i j ≠ 0
    · obtain ⟨j, hj⟩ := hex
      rw [Finset.sum_eq_single j]
      · exact_mod_cast h1 i j
      · intro j' _ hj'
        by_contra hne
        exact hj' (hA i j' j (fun h => hne (by rw [h, nnnorm_zero])) hj)
      · simp
    · push Not at hex
      simp [hex]
  exact_mod_cast this

@[tmio T, powerlib_foundation] private theorem norm_shift_pow_le (q k : ℕ) :
    ‖jordanShift q ^ k‖ ≤ 1 := by
  rw [shift_pow]
  refine norm_le_one_of_rows _ (fun i j j' hj hj' => ?_) (fun i j => ?_)
  · simp only [Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      at hj hj'
    exact Fin.ext (hj.symm.trans hj')
  · simp only [Matrix.of_apply]
    split_ifs <;> simp

/-- **The resolvent of a Jordan block.** For `0 < |z − e| ≤ 1`, `zI − J_q(e)` is invertible and
`‖(zI − J_q(e))⁻¹‖ ≤ q / |z − e|^q` (`(zI − J)⁻¹ = (z − e)⁻¹ Σ_{k<q} ((z − e)⁻¹N)^k`). -/
@[tmio T, powerlib_foundation] theorem jordan_resolvent (q : ℕ) (e : ℂ) {z : ℂ}
    (hz0 : 0 < ‖z - e‖) (hz1 : ‖z - e‖ ≤ 1) :
    IsUnit (z • (1 : Matrix (Fin q) (Fin q) ℂ) - jordanBlock q e) ∧
      ‖(z • (1 : Matrix (Fin q) (Fin q) ℂ) - jordanBlock q e)⁻¹‖ ≤ q / ‖z - e‖ ^ q := by
  set c := z - e with hc
  have hc0 : c ≠ 0 := norm_pos_iff.mp hz0
  set x := c⁻¹ • jordanShift q with hx
  set R := c⁻¹ • ∑ k ∈ Finset.range q, x ^ k with hR
  have hxq : x ^ q = 0 := by rw [hx, smul_pow, shift_pow_card, smul_zero]
  have hzJ : z • (1 : Matrix (Fin q) (Fin q) ℂ) - jordanBlock q e = c • (1 - x) := by
    rw [jordanBlock, hx, smul_sub, smul_smul, mul_inv_cancel₀ hc0, one_smul, hc, sub_smul]
    abel
  have hright : (z • (1 : Matrix (Fin q) (Fin q) ℂ) - jordanBlock q e) * R = 1 := by
    rw [hzJ, hR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      mul_neg_geom_sum, hxq, sub_zero]
  refine ⟨⟨⟨_, _, hright, mul_eq_one_comm.mp hright⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hright, hR, norm_smul, norm_inv]
  have hterm : ∀ k ∈ Finset.range q, ‖x ^ k‖ ≤ 1 / ‖c‖ ^ k := by
    intro k _
    rw [hx, smul_pow, norm_smul, norm_pow, norm_inv, inv_pow, one_div]
    calc (‖c‖ ^ k)⁻¹ * ‖jordanShift q ^ k‖ ≤ (‖c‖ ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_shift_pow_le q k) (by positivity)
      _ = (‖c‖ ^ k)⁻¹ := mul_one _
  have hsum : ‖∑ k ∈ Finset.range q, x ^ k‖ ≤ ∑ k ∈ Finset.range q, 1 / ‖c‖ ^ k :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hbound : ∀ k ∈ Finset.range q, ‖c‖⁻¹ * (1 / ‖c‖ ^ k) ≤ 1 / ‖c‖ ^ q := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← one_div, div_mul_div_comm, one_mul, ← pow_succ']
    exact one_div_le_one_div_of_le (pow_pos hz0 q)
      (pow_le_pow_of_le_one hz0.le hz1 (by omega))
  calc ‖c‖⁻¹ * ‖∑ k ∈ Finset.range q, x ^ k‖
      ≤ ‖c‖⁻¹ * ∑ k ∈ Finset.range q, 1 / ‖c‖ ^ k :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ k ∈ Finset.range q, ‖c‖⁻¹ * (1 / ‖c‖ ^ k) := Finset.mul_sum _ _ _
    _ ≤ ∑ _k ∈ Finset.range q, 1 / ‖c‖ ^ q := Finset.sum_le_sum hbound
    _ = q / ‖c‖ ^ q := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-- The Jordan block has `q` eigenvalues (all equal to `e`) in `B(e, 1)`. -/
@[tmio T, powerlib_foundation] theorem rootsIn_jordanBlock (q : ℕ) (e : ℂ) :
    rootsIn (jordanBlock q e).charpoly (ball e 1) = q := by
  rw [SpectralCount.rootsIn_eq_natDegree fun β hβ => ?_, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]
  have hle := SpectralCount.norm_sub_le_of_isRoot_charpoly hβ e
  rw [jordanBlock, add_sub_cancel_left] at hle
  have hle1 : ‖β - e‖ ≤ 1 := hle.trans (by simpa using norm_shift_pow_le q 1)
  by_cases hβe : β = e
  · rw [hβe]; exact mem_ball_self one_pos
  · exfalso
    obtain ⟨hu, -⟩ := jordan_resolvent q e (norm_pos_iff.mpr (sub_ne_zero.mpr hβe)) hle1
    rw [IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hβ
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hβ

/-- **Perturbed Jordan block: all eigenvalues within `(q ‖F − J‖)^{1/q}`.** For `0 < ρ ≤ 1` and
`q ‖F − J_q(e)‖ < ρ^q` (`q > 0`), `F` has all its `q` eigenvalues in `B(e, ρ)`, each with
`|μ − e|^q ≤ q ‖F − J_q(e)‖`. -/
@[tmio T, powerlib_foundation] theorem jordan_perturbation {q : ℕ} (hq : 0 < q) (e : ℂ)
    {F : Matrix (Fin q) (Fin q) ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hF : q * ‖F - jordanBlock q e‖ < ρ ^ q) :
    rootsIn F.charpoly (ball e ρ) = q ∧
      ∀ μ ∈ spectrum ℂ F, ‖μ - e‖ < ρ ∧ ‖μ - e‖ ^ q ≤ q * ‖F - jordanBlock q e‖ := by
  obtain ⟨hc, hb⟩ := eigenvalues_of_resolvent_growth (E := jordanBlock q e) hq
    (fun z hz0 hz1 => jordan_resolvent q e hz0 hz1) hρ hρ1 hF
  rw [rootsIn_jordanBlock] at hc
  refine ⟨hc, fun μ hμ => ?_⟩
  have hall := SpectralCount.mem_of_rootsIn_eq_natDegree (s := ball e ρ)
    (by rw [hc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    (Matrix.charpoly_monic F).ne_zero (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
  have hlt : ‖μ - e‖ < ρ := by rw [← dist_eq_norm]; exact mem_ball.mp hall
  exact ⟨hlt, hb μ hμ (hlt.le.trans hρ1)⟩

/-- The corner perturbation has norm at most one. -/
@[tmio T, powerlib_foundation] theorem norm_jordanCorner_le (q : ℕ) : ‖jordanCorner q‖ ≤ 1 := by
  refine norm_le_one_of_rows _ (fun i j j' hj hj' => ?_) (fun i j => ?_)
  · simp only [jordanCorner, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hj hj'
    exact Fin.ext (hj.2.trans hj'.2.symm)
  · simp only [jordanCorner, Matrix.of_apply]
    split_ifs <;> simp

/-- **The corner perturbation moves the eigenvalue by `ε^{1/q}`.** For `q > 0` and `ε ≥ 0`,
`J_q(e) + ε E_{q1}` has the eigenvalue `e + ε^{1/q}` (eigenvector `(δ^i)_{i<q}`,
`δ = ε^{1/q}`, `δ^q = ε`). -/
@[tmio T, powerlib_foundation] theorem jordan_corner_eigenvalue {q : ℕ} (hq : 0 < q) (e : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    e + ((ε ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) ∈ spectrum ℂ (jordanBlock q e + (ε : ℂ) • jordanCorner q) := by
  set δ : ℂ := ((ε ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) with hδ
  have hδq : δ ^ q = ε := by
    rw [hδ, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hε hq.ne']
  set v : Fin q → ℂ := fun i => δ ^ (i : ℕ) with hv
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hq⟩
    simp [hv] at this
  have hshift : ∀ i : Fin q, (jordanShift q *ᵥ v) i = if (i : ℕ) + 1 < q then δ ^ ((i : ℕ) + 1)
      else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, jordanShift, Matrix.of_apply, hv]
    by_cases h : (i : ℕ) + 1 < q
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · simp
      · intro j _ hj
        have : ¬ ((i : ℕ) + 1 = j) := fun h' => hj (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro j _
      have : ¬ ((i : ℕ) + 1 = j) := by have := j.2; omega
      simp [this]
  have hcorner : ∀ i : Fin q, (jordanCorner q *ᵥ v) i = if (i : ℕ) + 1 = q then 1 else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, jordanCorner, Matrix.of_apply, hv]
    by_cases h : (i : ℕ) + 1 = q
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨0, hq⟩]
      · simp [h]
      · intro j _ hj
        have : ¬ ((j : ℕ) = 0) := fun h' => hj (Fin.ext h')
        simp [this]
      · simp
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro j _
      simp [h]
  have heig : (jordanBlock q e + (ε : ℂ) • jordanCorner q) *ᵥ v = (e + δ) • v := by
    funext i
    rw [jordanBlock, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hshift, hcorner]
    have hi := i.2
    by_cases h : (i : ℕ) + 1 < q
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      simp only [hv, pow_succ]; ring
    · have h' : (i : ℕ) + 1 = q := by omega
      rw [ite_eq_right h, ite_eq_left h', ← hδq, ← h']
      simp only [hv, pow_succ]; ring
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]

/-- **The rate `ε^{1/q}` is sharp.** For `q > 0` and every exponent `β > 1/q` there is no `K`
with `|μ − e| ≤ K ε^β` for all eigenvalues `μ` of `J_q(e) + ε E_{q1}` and all small `ε > 0`
(`jordan_corner_eigenvalue`: `|μ − e| = ε^{1/q}`, and `ε^{1/q − β} → ∞`). -/
@[tmio T, powerlib_foundation] theorem jordan_rate_sharp {q : ℕ} (hq : 0 < q) (e : ℂ) {β : ℝ}
    (hβ : (q : ℝ)⁻¹ < β) :
    ¬ ∃ K : ℝ, ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ μ ∈ spectrum ℂ (jordanBlock q e + (ε : ℂ) • jordanCorner q),
      ‖μ - e‖ ≤ K * ε ^ β := by
  rintro ⟨K, hK⟩
  have hlarge : ∀ᶠ (ε : ℝ) in 𝓝[>] 0, K < ε ^ ((q : ℝ)⁻¹ - β) :=
    (tendsto_rpow_neg_nhdsGT_zero (show (q : ℝ)⁻¹ - β < 0 by linarith)).eventually_gt_atTop K
  have hpos : ∀ᶠ (ε : ℝ) in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h1, h2, h3⟩ := (hK.and (hlarge.and hpos)).exists
  have hμ := h1 _ (jordan_corner_eigenvalue hq e h3.le)
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h3.le _)]
    at hμ
  have h4 : ε ^ ((q : ℝ)⁻¹ - β) ≤ K := by
    rw [Real.rpow_sub h3, div_le_iff₀ (Real.rpow_pos_of_pos h3 _)]
    exact hμ
  linarith

end powerlib.LinearAlgebra.Defective
