import theorem.LinearAlgebra.SpectralGroupCounting
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Eigenvalues of `c(I + εS) + O(ε²)`: perturbation, reflection and bounded powers

Generic matrix lemmas, used for the multiplier groups of `ParametricResonance.KreinGroups` and
`ParametricResonance.KreinGroupsDamped`. A block
`b = c(I + εS) + O(ε²)` (`|c| = 1`) of a monodromy matrix restricted to one group of equal
unperturbed multipliers `c` has, for each eigenvalue `ν` of the first-order average `S`, an
eigenvalue `c(1 + εx)` with `x → ν`. If `b` preserves a nondegenerate form and `S` has simple,
purely imaginary eigenvalues, these eigenvalues are on the unit circle and `b` has bounded powers.

Scope.
* Complex square matrices over an arbitrary finite index type `W`; the linf operator norm
  (`Matrix.Norms.Operator`). `ε → 0⁺` along `𝓝[>] 0`, with `c`, `S`, `K` fixed.
* `pow_bounded_of_simple` needs `|W|` distinct eigenvalues of `S` (all simple), each with
  `Re ν = 0`; repeated eigenvalues of `S` are not covered.
* Generic linear algebra (moved here from `theorem/ParametricResonance/EigenPerturbation.lean`);
  no model family.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05), §5
(`lem:krein`, `prop:krein`: Krein signs, the reflection `μ ↦ 1/μ̄` of a symplectic monodromy) and
§3 (`prop:slow`: the slow flow as the first-order average); used for the multiplier groups of
Chikmagalur & Bamieh, arXiv:2406.11117v1, §III (Theorem 1, eqs. (14), (30)) and Appendix A.

Results.
* `exists_sep`: a positive lower bound for the distinct values of a finite family.
* `exists_eig_near`: some eigenvalue `z₁` of a square matrix `A` of size `k ≥ 1` has
  `|z − z₁|ᵏ ≤ |det(z − A)|` (moved here from `ParametricResonance.CombinationAveraging`).
* `exists_eig_near_root`: eigenvalues of `c(I + εS) + O(ε²)` near `c(1 + εν)`, `ν ∈ σ(S)`
  (`exists_eig_near`; the elementary case `E = cI` of
  `LinearAlgebra.Semisimple.semisimple_first_order_count`, which also counts them).
* `inv_conj_eig_of_form`: `bᴴ g b = g`, `det g ≠ 0`: `μ ∈ σ(b)` gives `μ ≠ 0`, `1/μ̄ ∈ σ(b)`.
* `eig_basis`: `|W|` distinct eigenvalues are all of them, and on the unit circle give bounded
  powers.
* `pow_bounded_of_simple`: simple imaginary eigenvalues of `S` and a preserved nondegenerate form
  give bounded powers of `b` for all small `ε`.
* `det_diagonal_add_ne_zero`: a diagonal matrix with `|d_w| ≥ m` plus entries `≤ e`,
  `|W| e < m`, is invertible.
* `resolvent_bound_of_compact`: a uniform bound `‖w‖ ≤ B‖(ν − S)w‖` on a compact set free of
  eigenvalues (`SpectralCount.exists_resolvent_bound` in vector form).

Corrections.
None: generic lemmas; they make no claim of the source.

Family and connection conclusions.
None: matrix analysis (foundation); no model family and no connection.
-/

noncomputable section
namespace powerlib.LinearAlgebra.EigenPerturbation
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- A positive lower bound `d` for the distances between the distinct values of a finite family. -/
@[tmio T, powerlib_foundation]
theorem exists_sep (f : W → ℂ) : ∃ d : ℝ, 0 < d ∧ ∀ w w', f w ≠ f w' → d ≤ ‖f w - f w'‖ := by
  set s := (Finset.univ ×ˢ Finset.univ).filter (fun p : W × W => f p.1 ≠ f p.2) with hs
  by_cases hne : s.Nonempty
  · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => ‖f p.1 - f p.2‖) hne
    exact ⟨‖f p.1 - f p.2‖, norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2),
      fun w w' h => hmin (w, w') (Finset.mem_filter.2 ⟨by simp, h⟩)⟩
  · exact ⟨1, one_pos, fun w w' h => absurd ⟨(w, w'), Finset.mem_filter.2 ⟨by simp, h⟩⟩ hne⟩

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

/-- **Eigenvalues of `c(I + εS) + O(ε²)` follow those of `S`.** If `ν` is an eigenvalue of `S` and
`|c| = 1`, then for all small `ε > 0` every `b` with `‖b − c(I + εS)‖ ≤ Kε²` has an eigenvalue
`c(1 + εx)` with `|x − ν| < η`. `det(c(1 + εν) − b) = (cε)ᵏ det(ν − S − E)` with `‖E‖ ≤ |K|ε`,
and `exists_eig_near` (`k = |W|`) gives the eigenvalue. -/
@[tmio T, powerlib_foundation] theorem exists_eig_near_root {S : Matrix W W ℂ} {ν : ℂ}
    (hν : (ν • (1 : Matrix W W ℂ) - S).det = 0) {c : ℂ} (hc : ‖c‖ = 1) (K : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b : Matrix W W ℂ, ‖b - c • (1 + (ε : ℂ) • S)‖ ≤ K * ε ^ 2 →
      ∃ x : ℂ, ((c * (1 + (ε : ℂ) * x)) • (1 : Matrix W W ℂ) - b).det = 0 ∧ ‖x - ν‖ < η := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exfalso; rw [Matrix.det_isEmpty] at hν; exact one_ne_zero hν
  have hk : Fintype.card W ≠ 0 := Fintype.card_ne_zero
  have hcont : Continuous fun E : Matrix W W ℂ => (ν • (1 : Matrix W W ℂ) - S - E).det :=
    (continuous_const.sub continuous_id).matrix_det
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont 0 (η ^ Fintype.card W) (by positivity)
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / (|K| + 1) by positivity)] with ε ⟨hε, hεδ⟩ b hb
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hcε : c * ε ≠ 0 := mul_ne_zero hc0 hε0
  set z := c * (1 + ε * ν) with hzdef
  set E := (c * ε)⁻¹ • (b - c • (1 + (ε : ℂ) • S)) with hEdef
  have hz : z • (1 : Matrix W W ℂ) - b = (c * ε) • (ν • (1 : Matrix W W ℂ) - S - E) := by
    rw [hEdef, smul_sub, smul_smul, mul_inv_cancel₀ hcε, one_smul, hzdef]
    module
  have hEn : ‖E‖ < δ := by
    rw [hEdef, norm_smul, norm_inv, norm_mul, hc, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
    rw [lt_div_iff₀ (by positivity)] at hεδ
    calc ε⁻¹ * ‖b - c • (1 + (ε : ℂ) • S)‖ ≤ ε⁻¹ * (K * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hε.le)
      _ = K * ε := by field_simp
      _ ≤ |K| * ε := mul_le_mul_of_nonneg_right (le_abs_self K) hε.le
      _ < δ := by nlinarith
  have hdet : ‖(z • (1 : Matrix W W ℂ) - b).det‖ < (ε * η) ^ Fintype.card W := by
    rw [hz, det_smul, norm_mul, norm_pow, norm_mul, hc, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le, mul_pow]
    have h1 := hball E (by rwa [dist_zero_right])
    simp only [sub_zero, hν, dist_zero_right] at h1
    exact mul_lt_mul_of_pos_left h1 (by positivity)
  obtain ⟨z₁, hz₁, hle⟩ := exists_eig_near b z
  have hlt : ‖z - z₁‖ < ε * η :=
    lt_of_pow_lt_pow_left₀ (Fintype.card W) (by positivity) (hle.trans_lt hdet)
  refine ⟨(c⁻¹ * z₁ - 1) / ε, ?_, ?_⟩
  · have : c * (1 + ε * ((c⁻¹ * z₁ - 1) / ε)) = z₁ := by field_simp; ring
    rw [this]; exact hz₁
  · have : (c⁻¹ * z₁ - 1) / ε - ν = c⁻¹ * (z₁ - z) / ε := by
      rw [hzdef]; field_simp; ring
    rw [this, norm_div, norm_mul, norm_inv, hc, inv_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le, norm_sub_rev, div_lt_iff₀ hε, mul_comm η]
    exact hlt

/-- **The reflection `μ ↦ 1/μ̄`.** If `bᴴ g b = g` with `det g ≠ 0` and `μ` is an eigenvalue of
`b`, then `μ ≠ 0` and `1/μ̄` is an eigenvalue of `b`: `μ̄` is an eigenvalue of `bᴴ`, with
eigenvector `u₀`, and `x = g⁻¹ u₀` satisfies `b x = x/μ̄`. -/
@[tmio T, powerlib_foundation]
theorem inv_conj_eig_of_form {b g : Matrix W W ℂ} (hb : bᴴ * g * b = g) (hg : g.det ≠ 0)
    {μ : ℂ} {u : W → ℂ} (hu : u ≠ 0) (hbu : b *ᵥ u = μ • u) :
    μ ≠ 0 ∧ ∃ u' : W → ℂ, u' ≠ 0 ∧ b *ᵥ u' = (starRingEnd ℂ μ)⁻¹ • u' := by
  have hdb : b.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hb
    rw [det_mul, det_mul, h, mul_zero] at this
    exact hg this.symm
  have hbinj : Function.Injective b.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det b).2 (isUnit_iff_ne_zero.2 hdb))
  have hμ : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul, ← mulVec_zero b] at hbu
    exact hu (hbinj hbu)
  refine ⟨hμ, ?_⟩
  have h0 : (μ • (1 : Matrix W W ℂ) - b).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨u, hu, by rw [sub_mulVec, smul_mulVec, one_mulVec, hbu, sub_self]⟩
  have hdetH : ((starRingEnd ℂ μ) • (1 : Matrix W W ℂ) - bᴴ).det = 0 := by
    have : (starRingEnd ℂ μ) • (1 : Matrix W W ℂ) - bᴴ = (μ • (1 : Matrix W W ℂ) - b)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def]
    rw [this, det_conjTranspose, h0, star_zero]
  obtain ⟨u₀, hu₀, hu₀e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetH
  have hbH : bᴴ *ᵥ u₀ = (starRingEnd ℂ μ) • u₀ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu₀e
    exact hu₀e.symm
  have hgU : IsUnit g.det := isUnit_iff_ne_zero.2 hg
  set x := g⁻¹ *ᵥ u₀ with hx
  have hgx : g *ᵥ x = u₀ := by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hgU, one_mulVec]
  have hcμ : starRingEnd ℂ μ ≠ 0 := (_root_.map_ne_zero _).2 hμ
  refine ⟨x, fun h => hu₀ (by rw [← hgx, h, mulVec_zero]), ?_⟩
  have key : (bᴴ * g) *ᵥ (b *ᵥ x - (starRingEnd ℂ μ)⁻¹ • x) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hb, mulVec_smul, ← mulVec_mulVec, hgx, hbH, smul_smul,
      inv_mul_cancel₀ hcμ, one_smul, sub_self]
  have hinj : Function.Injective (bᴴ * g).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
      (by rw [det_mul, det_conjTranspose]; exact mul_ne_zero (star_ne_zero.2 hdb) hg)))
  have := hinj (key.trans (mulVec_zero _).symm)
  exact sub_eq_zero.1 this

/-- **Distinct eigenvalues.** If `b` has eigenvectors `u_w` for pairwise distinct eigenvalues
`μ_w`, `w ∈ W` (`|W|` of them), then these are all its eigenvalues, and if all `|μ_w| = 1` the
powers of `b` are bounded: `b = Ψ diag(μ) Ψ⁻¹` with the eigenvectors as columns of `Ψ`. -/
@[tmio T, powerlib_foundation]
theorem eig_basis {b : Matrix W W ℂ} {μ : W → ℂ} (hμ : Function.Injective μ)
    {u : W → W → ℂ} (hu0 : ∀ w, u w ≠ 0) (hbu : ∀ w, b *ᵥ u w = μ w • u w) :
    (∀ (z : ℂ) (x : W → ℂ), x ≠ 0 → b *ᵥ x = z • x → ∃ w, z = μ w) ∧
      ((∀ w, ‖μ w‖ = 1) → ∃ C, ∀ n : ℕ, ‖b ^ n‖ ≤ C) := by
  set Ψ : Matrix W W ℂ := of fun a w => u w a with hΨ
  have hli : LinearIndependent ℂ u := Module.End.eigenvectors_linearIndependent'
    (Matrix.toLin' b) μ hμ u fun w => Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact hbu w), hu0 w⟩
  have hΨu : IsUnit Ψ := Matrix.linearIndependent_cols_iff_isUnit.1 (by
    convert hli using 1; ext w a; rfl)
  have hΨd : IsUnit Ψ.det := (isUnit_iff_isUnit_det Ψ).1 hΨu
  have hbΨ : b * Ψ = Ψ * diagonal μ := by
    ext a w
    have h := congrFun (hbu w) a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hΨ, of_apply]
    rw [h, mul_comm]
  have hb : b = Ψ * diagonal μ * Ψ⁻¹ := by
    rw [← hbΨ, Matrix.mul_assoc, mul_nonsing_inv _ hΨd, Matrix.mul_one]
  refine ⟨fun z x hx hbx => ?_, fun hn => ?_⟩
  · set y := Ψ⁻¹ *ᵥ x with hy
    have hxy : x = Ψ *ᵥ y := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hΨd, one_mulVec]
    have hy0 : y ≠ 0 := fun h => hx (by rw [hxy, h, mulVec_zero])
    have hΨinj : Function.Injective Ψ.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hΨu
    have hdy : diagonal μ *ᵥ y = z • y := by
      apply hΨinj
      rw [mulVec_mulVec, ← hbΨ, ← mulVec_mulVec, ← hxy, hbx, hxy, mulVec_smul]
    obtain ⟨w, hw⟩ := Function.ne_iff.1 hy0
    refine ⟨w, ?_⟩
    have h := congrFun hdy w
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_right_cancel₀ hw h).symm
  · refine ⟨‖Ψ‖ * ‖Ψ⁻¹‖, fun n => ?_⟩
    have hpow : b ^ n = Ψ * diagonal (μ ^ n) * Ψ⁻¹ := by
      induction n with
      | zero =>
        simp only [pow_zero]
        rw [show (diagonal (1 : W → ℂ)) = 1 from diagonal_one, Matrix.mul_one,
          mul_nonsing_inv _ hΨd]
      | succ n ih =>
        rw [pow_succ, ih, hb]
        have e : Ψ * diagonal (μ ^ n) * Ψ⁻¹ * (Ψ * diagonal μ * Ψ⁻¹) =
            Ψ * (diagonal (μ ^ n) * (Ψ⁻¹ * Ψ) * diagonal μ) * Ψ⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [e, nonsing_inv_mul _ hΨd, Matrix.mul_one, diagonal_mul_diagonal, pow_succ]
        rfl
    rw [hpow]
    have hd : ‖(diagonal (μ ^ n) : Matrix W W ℂ)‖ ≤ 1 := by
      rw [linfty_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => ?_
      rw [Pi.pow_apply, norm_pow, hn w, one_pow]
    calc ‖Ψ * diagonal (μ ^ n) * Ψ⁻¹‖ ≤ ‖Ψ‖ * ‖(diagonal (μ ^ n) : Matrix W W ℂ)‖ * ‖Ψ⁻¹‖ :=
          (linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖Ψ‖ * 1 * ‖Ψ⁻¹‖ := by gcongr
      _ = ‖Ψ‖ * ‖Ψ⁻¹‖ := by ring


/-- **Simple imaginary slow-flow roots give bounded powers.** Let `S` have `|W|` distinct
eigenvalues `ν_w`, all purely imaginary, and `|c| = 1`. For all small `ε > 0`, every `b` with
`‖b − c(I + εS)‖ ≤ Kε²` that preserves a nondegenerate form (`bᴴ g b = g`, `det g ≠ 0`) has
bounded powers. Near each `c(1 + εν_w)` lies an eigenvalue `μ_w = c(1 + εx_w)` of `b`
(`exists_eig_near_root`); these are distinct. The reflection `1/μ̄_w` is again an eigenvalue
(`inv_conj_eig_of_form`), hence some `μ_w'` (`eig_basis`), and `(1 + εx̄_w)(1 + εx_w') = 1` puts
`x_w'` within `O(ε) + η` of `−ν̄_w = ν_w`, so `w' = w` and `|μ_w| = 1`. -/
@[tmio T, powerlib_foundation]
theorem pow_bounded_of_simple {S : Matrix W W ℂ} {ν : W → ℂ} (hinj : Function.Injective ν)
    (hre : ∀ w, (ν w).re = 0) (hroot : ∀ w, (ν w • (1 : Matrix W W ℂ) - S).det = 0) {c : ℂ}
    (hc : ‖c‖ = 1) (K : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b g : Matrix W W ℂ, bᴴ * g * b = g → g.det ≠ 0 →
      ‖b - c • (1 + (ε : ℂ) • S)‖ ≤ K * ε ^ 2 → ∃ C, ∀ n : ℕ, ‖b ^ n‖ ≤ C := by
  obtain ⟨d, hd, hsep⟩ := exists_sep ν
  set R := ‖ν‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set η := min 1 (d / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ w, ∀ b : Matrix W W ℂ,
      ‖b - c • (1 + (ε : ℂ) • S)‖ ≤ K * ε ^ 2 →
      ∃ x : ℂ, ((c * (1 + (ε : ℂ) * x)) • (1 : Matrix W W ℂ) - b).det = 0 ∧ ‖x - ν w‖ < η :=
    Filter.eventually_all.2 fun w => exists_eig_near_root (hroot w) hc K hη0
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
  filter_upwards [hall, Ioo_mem_nhdsGT (show 0 < d / (4 * R ^ 2) by positivity)] with ε hε
    ⟨hε0, hεd⟩ b g hb hg hbS
  choose x hx hxν using fun w => hε w b hbS
  have hε0' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
  have hxR : ∀ w, ‖x w‖ ≤ R := fun w => by
    have h1 := norm_le_pi_norm ν w
    have h2 := norm_le_norm_add_norm_sub' (x w) (ν w)
    have h3 : ‖x w - ν w‖ ≤ 1 := (hxν w).le.trans (min_le_left _ _)
    rw [hR]; linarith
  have hηd : η ≤ d / 4 := min_le_right _ _
  -- an `x` within `3d/4` of `ν w` belongs to `w`
  have hclose : ∀ w w', ‖x w' - ν w‖ < 3 * d / 4 → w' = w := by
    intro w w' h
    by_contra hne
    have h1 := hsep w' w (hinj.ne hne)
    have h2 : ‖ν w' - ν w‖ ≤ ‖ν w' - x w'‖ + ‖x w' - ν w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (ν w') (x w')] at h2
    linarith [hxν w']
  set μ : W → ℂ := fun w => c * (1 + (ε : ℂ) * x w) with hμ
  have hμinj : Function.Injective μ := by
    intro w w' h
    have h1 : x w = x w' := by
      have := mul_left_cancel₀ hc0 h
      exact mul_left_cancel₀ hε0' (add_left_cancel this)
    refine (hclose w' w ?_)
    rw [h1]; linarith [hxν w']
  have hu : ∀ w, ∃ u : W → ℂ, u ≠ 0 ∧ b *ᵥ u = μ w • u := fun w => by
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (hx w)
    refine ⟨u, hu0, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu
    exact hu.symm
  choose u hu0 hbu using hu
  obtain ⟨hmem, hpow⟩ := eig_basis hμinj hu0 hbu
  refine hpow fun w => ?_
  obtain ⟨hμ0, u', hu'0, hu'⟩ := inv_conj_eig_of_form hb hg (hu0 w) (hbu w)
  obtain ⟨w', hw'⟩ := hmem _ u' hu'0 hu'
  have hprod : starRingEnd ℂ (μ w) * μ w' = 1 := by
    rw [← hw']; exact mul_inv_cancel₀ ((_root_.map_ne_zero (starRingEnd ℂ)).2 hμ0)
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  have hsum : x w' + starRingEnd ℂ (x w) = -(ε * (starRingEnd ℂ (x w) * x w')) := by
    have e1 : starRingEnd ℂ (μ w) * μ w' = (starRingEnd ℂ c * c) *
        ((1 + ε * starRingEnd ℂ (x w)) * (1 + ε * x w')) := by
      simp only [hμ, map_mul, map_add, map_one, Complex.conj_ofReal]; ring
    rw [e1, hcc, one_mul] at hprod
    have : (ε : ℂ) * (x w' + starRingEnd ℂ (x w) + ε * (starRingEnd ℂ (x w) * x w')) = 0 := by
      linear_combination hprod
    have := (mul_eq_zero.1 this).resolve_left hε0'
    linear_combination this
  have hνc : starRingEnd ℂ (ν w) = -ν w := by
    apply Complex.ext <;> simp [hre w]
  have hww : w' = w := by
    refine hclose w w' ?_
    have e2 : x w' - ν w = (x w' + starRingEnd ℂ (x w)) + starRingEnd ℂ (ν w - x w) := by
      rw [map_sub, hνc]; ring
    rw [e2, hsum]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le,
      Complex.norm_conj, Complex.norm_conj, norm_sub_rev]
    have h1 : ε * (‖x w‖ * ‖x w'‖) ≤ ε * R ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul (hxR w) (hxR w') (norm_nonneg _)
        hR0.le) hε0.le
    have h2 : ε * R ^ 2 < d / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hεd; nlinarith
    linarith [hxν w]
  rw [hww] at hprod
  have h3 : ‖μ w‖ ^ 2 = 1 := by
    have := congrArg norm hprod
    rw [norm_mul, Complex.norm_conj, norm_one] at this
    rw [sq]; exact this
  nlinarith [norm_nonneg (μ w)]

/-- **A perturbed nondegenerate diagonal matrix stays nondegenerate.** If `|d_w| ≥ m` and every
entry of `E` is at most `e` with `|W| e < m`, then `det(diag d + E) ≠ 0` (Gershgorin,
`det_ne_zero_of_sum_row_lt_diag`). -/
@[tmio T, powerlib_foundation] theorem det_diagonal_add_ne_zero {d : W → ℂ} {E : Matrix W W ℂ}
    {m e : ℝ} (hd : ∀ w, m ≤ ‖d w‖) (hE : ∀ a b, ‖E a b‖ ≤ e)
    (hme : Fintype.card W * e < m) : (diagonal d + E).det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖(diagonal d + E) k j‖ ≤
      ((Finset.univ.erase k).card : ℝ) * e := by
    calc ∑ j ∈ Finset.univ.erase k, ‖(diagonal d + E) k j‖ =
        ∑ j ∈ Finset.univ.erase k, ‖E k j‖ := Finset.sum_congr rfl fun j hj => by
          rw [Matrix.add_apply, diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, zero_add]
      _ ≤ ∑ _j ∈ Finset.univ.erase k, e := Finset.sum_le_sum fun j _ => hE k j
      _ = ((Finset.univ.erase k).card : ℝ) * e := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase k).card : ℝ) + 1 = Fintype.card W := by
    rw [← Finset.card_univ]; exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ k)
  have h2 : ‖d k‖ - ‖E k k‖ ≤ ‖(diagonal d + E) k k‖ := by
    rw [Matrix.add_apply, diagonal_apply_eq]
    have := norm_sub_le_norm_sub_add_norm_sub (d k + E k k) (d k) (d k + E k k)
    have h3 := norm_sub_norm_le (d k) (-E k k)
    rw [sub_neg_eq_add, norm_neg] at h3
    linarith
  rw [← hcard] at hme
  linarith [hE k k, hd k]

/-- **A uniform resolvent bound on a compact set.** If `ν − S` is invertible for every `ν` in a
compact set `K`, then `‖w‖ ≤ B ‖(ν − S) w‖` for all `ν ∈ K` and all `w`
(`SpectralCount.exists_resolvent_bound`). -/
@[tmio T, powerlib_foundation]
theorem resolvent_bound_of_compact {S : Matrix W W ℂ} {Ks : Set ℂ} (hK : IsCompact Ks)
    (h : ∀ ν ∈ Ks, (ν • (1 : Matrix W W ℂ) - S).det ≠ 0) :
    ∃ B, 0 ≤ B ∧ ∀ ν ∈ Ks, ∀ w : W → ℂ, ‖w‖ ≤ B * ‖(ν • (1 : Matrix W W ℂ) - S) *ᵥ w‖ := by
  obtain ⟨B, hB0, hB⟩ := SpectralCount.exists_resolvent_bound S hK fun ν hν hs => h ν hν (by
    have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hs
    rwa [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal] at hr)
  refine ⟨B, hB0, fun ν hν w => ?_⟩
  obtain ⟨hu, hn⟩ := hB ν hν
  calc ‖w‖ = ‖(ν • (1 : Matrix W W ℂ) - S)⁻¹ *ᵥ ((ν • (1 : Matrix W W ℂ) - S) *ᵥ w)‖ := by
        rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
    _ ≤ ‖(ν • (1 : Matrix W W ℂ) - S)⁻¹‖ * ‖(ν • (1 : Matrix W W ℂ) - S) *ᵥ w‖ :=
        linfty_opNorm_mulVec _ _
    _ ≤ B * ‖(ν • (1 : Matrix W W ℂ) - S) *ᵥ w‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)

end powerlib.LinearAlgebra.EigenPerturbation
