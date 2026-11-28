import theorem.Attributes
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Matrix.Normed

/-! # Counting eigenvalues in discs under perturbation

A complex square matrix `E` whose eigenvalues lie in disjoint open discs `B(aᵢ, ρᵢ)` keeps, under
every perturbation `F` with `K ‖F − E‖ < 1` (`K` a bound of the resolvent `‖(zI − E)⁻¹‖` on the
boundary circles), exactly as many eigenvalues in each disc, counted with algebraic multiplicity,
and none outside their union. The count is the argument principle for the characteristic
polynomial, `(2πi)⁻¹ ∮ p′/p = #{roots of p in the disc}` (`circleIntegral_logDeriv`), which is
continuous and integer valued along the homotopy `t ↦ charpoly(E + t(F − E))`, `t ∈ [0, 1]`; no
root crosses the circle because `zI − E − t(F − E) = (zI − E)(I − t(zI − E)⁻¹(F − E))` stays
invertible there (`isUnit_sub_of_resolvent`). No spectral basis of `E` is needed and the
threshold is sharp in the resolvent: `η = 1/K`.

* For a diagonalizable `E = V diag(λ) V⁻¹` with every `λₖ` in one of the closed discs
  `D̄(aᵢ, ρᵢ)` and the enlarged discs `B(aᵢ, ρᵢ + δ)` disjoint, the resolvent is at most
  `‖V‖ ‖V⁻¹‖ / δ` on the enlarged circles (`resolvent_le_diagonalizable`), so every `F` with
  `‖F − E‖ < δ / (‖V‖ ‖V⁻¹‖)` has exactly `#{k : λₖ ∈ D̄(aᵢ, ρᵢ)}` eigenvalues in `B(aᵢ, ρᵢ + δ)`
  and no other eigenvalue (`spectral_groups_count_diagonalizable`): the threshold is the
  separation `δ` divided by the condition number of the eigenvector basis.
* For any `E` the resolvent is bounded on every compact set free of eigenvalues
  (`exists_resolvent_bound`), so the counts persist for all `F` close enough to `E`
  (`spectral_groups_count_eventually`).

Scope.
* Generic: complex square matrices on a finite index type with the operator `L∞` norm
  (`Matrix.Norms.Operator`); eigenvalues are the roots of the characteristic polynomial counted
  with multiplicity (`rootsIn`); open discs `Metric.ball`, circles `Metric.sphere`; polynomial
  families with continuous coefficients and bounded degree.
* Not covered: rates (`theorem/LinearAlgebra/SemisimplePerturbation.lean`); eigenvectors and
  spectral projections of the perturbed matrix.
* Generic mathematics; no model family.

Source: the argument principle and Rouché's theorem in the homotopy form (Ahlfors, *Complex
Analysis*, §5.2; Kato, *Perturbation Theory for Linear Operators*, Ch. II §1, continuity of the
eigenvalues); the Bauer–Fike bound for the resolvent of a diagonalizable matrix; Mathlib
`circleIntegral.integral_sub_inv_of_mem_ball`,
`Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable`,
`Polynomial.Splits.eval_derivative_div_eval_of_ne_zero`,
`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`,
`Matrix.charpoly.univ_coeff_eval₂Hom`, `Units.oneSub`.

Results.
* Counting function: `rootsIn`, `rootsIn_mul`, `rootsIn_eq_zero`, `rootsIn_eq_natDegree`,
  `mem_of_rootsIn_eq_natDegree`, `rootsIn_pos`, `rootsIn_congr`, `rootsIn_mono`,
  `rootsIn_singleton`, `rootsIn_biUnion`.
* Argument principle: `circleIntegral_sub_inv_of_not_mem_closedBall`, `circleIntegral_sum_inv`,
  `circleIntegral_logDeriv`.
* Homotopy invariance: `rootsIn_ball_eq_of_homotopy`, `continuous_charpoly_coeff`.
* Matrices: `isUnit_sub_of_resolvent`, `rootsIn_charpoly_ball_eq`, `spectral_groups_count`,
  `exists_resolvent_bound`, `spectral_groups_count_eventually`, `norm_sub_le_of_isRoot_charpoly`,
  `roots_charpoly_smul_add`, `rootsIn_charpoly_smul_add`, `eventually_spectrum_near`.
* Diagonalizable matrices: `resolvent_le_diagonalizable`, `rootsIn_charpoly_diagonalizable`,
  `spectral_groups_count_diagonalizable`.

Corrections.
None: new generic infrastructure (the library had no count of eigenvalues under perturbation).

Family and connection conclusions.
None: static linear algebra.
-/

noncomputable section
namespace powerlib.LinearAlgebra.SpectralCount

open Complex Polynomial Metric Set Real Matrix Topology Filter
open scoped Matrix.Norms.Operator

/-! ## Counting roots in a set -/

/-- The number of roots of `p` in `s`, counted with multiplicity (for `p` the characteristic
polynomial of a matrix: its eigenvalues in `s` with their algebraic multiplicities). -/
def rootsIn (p : ℂ[X]) (s : Set ℂ) : ℕ := by
  classical exact Multiset.card (p.roots.filter (· ∈ s))

/-- The count is additive over products of nonzero polynomials. -/
@[tmio T, powerlib_foundation] theorem rootsIn_mul {p q : ℂ[X]} (hpq : p * q ≠ 0) (s : Set ℂ) :
    rootsIn (p * q) s = rootsIn p s + rootsIn q s := by
  classical
  simp only [rootsIn, roots_mul hpq, Multiset.filter_add, Multiset.card_add]

/-- No root in `s`: count zero. -/
@[tmio T, powerlib_foundation] theorem rootsIn_eq_zero {p : ℂ[X]} {s : Set ℂ}
    (h : ∀ z ∈ s, p.eval z ≠ 0) : rootsIn p s = 0 := by
  classical
  simp only [rootsIn, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz hzs
  exact h z hzs (isRoot_of_mem_roots hz)

/-- Every root in `s`: the count is the degree. -/
@[tmio T, powerlib_foundation] theorem rootsIn_eq_natDegree {p : ℂ[X]} {s : Set ℂ}
    (h : ∀ z, p.IsRoot z → z ∈ s) : rootsIn p s = p.natDegree := by
  classical
  simp only [rootsIn]
  rw [Multiset.filter_eq_self.mpr fun z hz => h z (isRoot_of_mem_roots hz),
    IsAlgClosed.card_roots_eq_natDegree]

/-- Conversely, a count equal to the degree puts every root in `s`. -/
@[tmio T, powerlib_foundation] theorem mem_of_rootsIn_eq_natDegree {p : ℂ[X]} {s : Set ℂ}
    (h : rootsIn p s = p.natDegree) (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) : z ∈ s := by
  classical
  simp only [rootsIn] at h
  rw [← IsAlgClosed.card_roots_eq_natDegree (p := p)] at h
  have hfil : p.roots.filter (· ∈ s) = p.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) h.ge
  have hz' : z ∈ p.roots.filter (· ∈ s) := by rw [hfil]; exact (mem_roots hp).mpr hz
  exact (Multiset.mem_filter.mp hz').2

/-- A root in `s` makes the count positive. -/
@[tmio T, powerlib_foundation] theorem rootsIn_pos {p : ℂ[X]} {s : Set ℂ} (hp : p ≠ 0) {z : ℂ}
    (hz : p.IsRoot z) (hzs : z ∈ s) : 0 < rootsIn p s := by
  classical
  simp only [rootsIn]
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨(mem_roots hp).mpr hz,
    hzs⟩⟩

/-- Counts on sets with the same roots agree. -/
@[tmio T, powerlib_foundation] theorem rootsIn_congr {p : ℂ[X]} {s t : Set ℂ}
    (h : ∀ z, p.IsRoot z → (z ∈ s ↔ z ∈ t)) (hp : p ≠ 0) : rootsIn p s = rootsIn p t := by
  classical
  simp only [rootsIn]
  congr 1
  exact Multiset.filter_congr fun z hz => h z ((mem_roots hp).mp hz)

/-- The count is monotone in the set. -/
@[tmio T, powerlib_foundation] theorem rootsIn_mono (p : ℂ[X]) {s t : Set ℂ} (hst : s ⊆ t) :
    rootsIn p s ≤ rootsIn p t := by
  classical
  simp only [rootsIn]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz => hst hz)

/-- The count at one point is the root multiplicity. -/
@[tmio T, powerlib_foundation] theorem rootsIn_singleton (p : ℂ[X]) (z : ℂ) :
    rootsIn p {z} = p.rootMultiplicity z := by
  classical
  simp only [rootsIn, Set.mem_singleton_iff]
  rw [Multiset.filter_eq', Multiset.card_replicate, count_roots]

/-- The count over a finite union of pairwise disjoint sets is the sum of the counts. -/
@[tmio T, powerlib_foundation] theorem rootsIn_biUnion {κ : Type*} (p : ℂ[X]) (s : Finset κ)
    (t : κ → Set ℂ) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    rootsIn p (⋃ i ∈ s, t i) = ∑ i ∈ s, rootsIn p (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootsIn]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih fun i hi j hj hij =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]
    have hdisj : Disjoint (t k) (⋃ i ∈ s, t i) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => hd k (Finset.mem_insert_self k s) i (Finset.mem_insert_of_mem hi)
        fun h => hk (h ▸ hi)
    simp only [rootsIn, Finset.set_biUnion_insert]
    have h := Multiset.filter_add_filter (fun z => z ∈ t k) (fun z => z ∈ ⋃ i ∈ s, t i) p.roots
    have h0 : p.roots.filter (fun z => z ∈ t k ∧ z ∈ ⋃ i ∈ s, t i) = 0 :=
      Multiset.filter_eq_nil.mpr fun z _ hz => Set.disjoint_left.mp hdisj hz.1 hz.2
    rw [h0, add_zero] at h
    rw [← Multiset.card_add, h]
    rfl

/-! ## The argument principle for polynomials -/

/-- `∮_{|z − c| = R} (z − w)⁻¹ dz = 0` for `w` outside the closed disc (Cauchy–Goursat). -/
@[tmio T, powerlib_foundation] theorem circleIntegral_sub_inv_of_not_mem_closedBall {c w : ℂ}
    {R : ℝ} (hR : 0 ≤ R) (hw : w ∉ closedBall c R) : (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c R, z - w ≠ 0 := fun z hz h => hw (sub_eq_zero.mp h ▸ hz)
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
    ((continuousOn_id.sub continuousOn_const).inv₀ hne)
    fun z hz => (differentiableAt_id.sub_const w).inv (hne z (ball_subset_closedBall hz.1))

/-- `∮ Σ_{w ∈ s} 1/(z − w) dz = 2πi · #{w ∈ s : |w − c| < R}` for a multiset `s` off the circle. -/
@[tmio T, powerlib_foundation] theorem circleIntegral_sum_inv {c : ℂ} {R : ℝ} (hR : 0 < R)
    [DecidablePred (· ∈ ball c R)] (s : Multiset ℂ) (hs : ∀ w ∈ s, w ∉ sphere c R) :
    (∮ z in C(c, R), (s.map fun w => 1 / (z - w)).sum) =
      2 * π * I * (Multiset.card (s.filter (· ∈ ball c R)) : ℂ) := by
  have hint : ∀ w ∉ sphere c R, CircleIntegrable (fun z => 1 / (z - w)) c R := fun w hw => by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_
    exact sub_ne_zero.mpr fun h => hw (h ▸ hz)
  have hints : ∀ t : Multiset ℂ, (∀ w ∈ t, w ∉ sphere c R) →
      CircleIntegrable (fun z => (t.map fun w => 1 / (z - w)).sum) c R := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp [circleIntegrable_const (0 : ℂ) c R]
    | cons b t iht =>
      intro ht
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hint b (ht b (Multiset.mem_cons_self b t))).add
        (iht fun w hw => ht w (Multiset.mem_cons_of_mem hw))
  induction s using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | cons a s ih =>
    have ha : a ∉ sphere c R := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ w ∈ s, w ∉ sphere c R := fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [circleIntegral.integral_add (hint a ha) (hints s hs'), ih hs']
    by_cases hab : a ∈ ball c R
    · rw [Multiset.filter_cons_of_pos _ hab, Multiset.card_cons]
      simp only [one_div]
      rw [circleIntegral.integral_sub_inv_of_mem_ball hab]
      push_cast; ring
    · rw [Multiset.filter_cons_of_neg _ hab]
      have hcl : a ∉ closedBall c R := by
        intro h
        rcases (mem_closedBall.mp h).lt_or_eq with h' | h'
        · exact hab (mem_ball.mpr h')
        · exact ha (mem_sphere.mpr h')
      simp only [one_div]
      rw [circleIntegral_sub_inv_of_not_mem_closedBall hR.le hcl, zero_add]

/-- **The argument principle for polynomials.** If `p` has no root on the circle `|z − c| = R`,
`R > 0`, then `∮ p′(z)/p(z) dz = 2πi · rootsIn p B(c, R)`. (`p′/p = Σ 1/(z − w)` over the roots,
Mathlib `Polynomial.Splits.eval_derivative_div_eval_of_ne_zero`.) -/
@[tmio T, powerlib_foundation] theorem circleIntegral_logDeriv {p : ℂ[X]} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hnz : ∀ z ∈ sphere c R, p.eval z ≠ 0) :
    (∮ z in C(c, R), p.derivative.eval z / p.eval z) =
      2 * π * I * (rootsIn p (ball c R) : ℂ) := by
  classical
  have hcongr : EqOn (fun z => p.derivative.eval z / p.eval z)
      (fun z => (p.roots.map fun w => 1 / (z - w)).sum) (sphere c R) := fun z hz =>
    (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero (hnz z hz)
  rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral_sum_inv hR]
  · simp only [rootsIn]
  · intro w hw hws
    have hp0 : p ≠ 0 := by
      intro h; exact hnz _ (by simp [abs_of_pos hR] : c + R ∈ sphere c R) (by simp [h])
    exact hnz w hws ((mem_roots hp0).mp hw)

/-! ## Invariance of the count along a homotopy -/

@[tmio T, powerlib_foundation] private theorem continuous_eval_of_coeff {α : Type*}
    [TopologicalSpace α] {p : α → ℂ[X]} {N : ℕ} (hdeg : ∀ x, (p x).natDegree < N)
    (hc : ∀ k, Continuous fun x => (p x).coeff k) :
    Continuous fun q : α × ℂ => (p q.1).eval q.2 := by
  have e : (fun q : α × ℂ => (p q.1).eval q.2) =
      fun q => ∑ i ∈ Finset.range N, (p q.1).coeff i * q.2 ^ i := by
    funext q; exact Polynomial.eval_eq_sum_range' (hdeg q.1) q.2
  rw [e]
  exact continuous_finsetSum _ fun i _ => ((hc i).comp continuous_fst).mul (continuous_snd.pow i)

/-- **The count of roots in a disc is constant along a homotopy.** Let `p : ℝ → ℂ[X]` have
continuous coefficients and bounded degree, and no root on the circle `|z − c| = R` for
`t ∈ [0, 1]`. Then `p 0` and `p 1` have the same number of roots in `B(c, R)`. (The count is
`(2πi)⁻¹ ∮ p′/p`, `circleIntegral_logDeriv`, continuous in `t` and integer valued.) -/
@[tmio T, powerlib_foundation] theorem rootsIn_ball_eq_of_homotopy {p : ℝ → ℂ[X]} {N : ℕ}
    (hdeg : ∀ t, (p t).natDegree < N) (hc : ∀ k, Continuous fun t => (p t).coeff k) {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere c R, (p t).eval z ≠ 0) :
    rootsIn (p 0) (ball c R) = rootsIn (p 1) (ball c R) := by
  set π₀ : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hπ₀
  have hπ : Continuous π₀ := continuous_subtype_val.comp continuous_projIcc
  have hπmem : ∀ t, π₀ t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  set q : ℝ → ℂ[X] := fun t => p (π₀ t) with hq
  have hqdeg : ∀ t, (q t).natDegree < N := fun t => hdeg _
  have hqc : ∀ k, Continuous fun t => (q t).coeff k := fun k => (hc k).comp hπ
  have hqd : ∀ t, (q t).derivative.natDegree < N := fun t =>
    (natDegree_derivative_le _).trans_lt ((Nat.sub_le _ _).trans_lt (hqdeg t))
  have hqdc : ∀ k, Continuous fun t => (q t).derivative.coeff k := fun k => by
    simp only [coeff_derivative]; exact (hqc (k + 1)).mul continuous_const
  have hev := continuous_eval_of_coeff hqdeg hqc
  have hevd := continuous_eval_of_coeff hqd hqdc
  have hqnz : ∀ t, ∀ z ∈ sphere c R, (q t).eval z ≠ 0 := fun t z hz => hnz _ (hπmem t) z hz
  have hcm : Continuous fun x : ℝ × ℝ => (x.1, circleMap c R x.2) :=
    continuous_fst.prodMk ((continuous_circleMap c R).comp continuous_snd)
  have hf : Continuous fun t => ∮ z in C(c, R), (q t).derivative.eval z / (q t).eval z := by
    have hu : Continuous (Function.uncurry fun (t θ : ℝ) => deriv (circleMap c R) θ •
        ((q t).derivative.eval (circleMap c R θ) / (q t).eval (circleMap c R θ))) := by
      show Continuous fun x : ℝ × ℝ => deriv (circleMap c R) x.2 •
        ((q x.1).derivative.eval (circleMap c R x.2) / (q x.1).eval (circleMap c R x.2))
      simp only [deriv_circleMap, smul_eq_mul]
      exact (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).mul
        ((hevd.comp hcm).div (hev.comp hcm) fun x =>
          hqnz x.1 _ (circleMap_mem_sphere c hR.le x.2))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 (2 * π)
  set n : ℝ → ℕ := fun t => rootsIn (q t) (ball c R) with hn
  have hnval : ∀ t, ((n t : ℕ) : ℝ) =
      ((2 * π * I)⁻¹ * ∮ z in C(c, R), (q t).derivative.eval z / (q t).eval z).re := by
    intro t
    rw [circleIntegral_logDeriv hR (hqnz t), ← mul_assoc, inv_mul_cancel₀ (by simp [pi_ne_zero]),
      one_mul, Complex.natCast_re]
  have hncont : Continuous n := by
    rw [Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have e : ((Nat.cast : ℕ → ℝ) ∘ n) = fun t =>
        ((2 * π * I)⁻¹ * ∮ z in C(c, R), (q t).derivative.eval z / (q t).eval z).re := by
      funext t; exact hnval t
    rw [e]
    exact Complex.continuous_re.comp (continuous_const.mul hf)
  have h01 : n 0 = n 1 := PreconnectedSpace.constant inferInstance hncont
  have e0 : q 0 = p 0 := by simp [hq, hπ₀, projIcc]
  have e1 : q 1 = p 1 := by simp [hq, hπ₀, projIcc]
  simpa [hn, e0, e1] using h01

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of the characteristic polynomial depend continuously on the matrix
(polynomials in its entries, Mathlib `Matrix.charpoly.univ`). -/
@[tmio T, powerlib_foundation] theorem continuous_charpoly_coeff {α : Type*} [TopologicalSpace α]
    {M : α → Matrix ι ι ℂ} (hM : Continuous M) (k : ℕ) :
    Continuous fun x => (M x).charpoly.coeff k := by
  have h : ∀ x, (M x).charpoly.coeff k = MvPolynomial.eval (fun ij : ι × ι => M x ij.1 ij.2)
      (MvPolynomial.map (Int.castRingHom ℂ) ((Matrix.charpoly.univ ℤ ι).coeff k)) := by
    intro x
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  simp_rw [h]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun ij => hM.matrix_elem ij.1 ij.2)

/-! ## Eigenvalues of a perturbed matrix in a disc -/

/-- **Perturbation of an invertible `zI − E`.** If `‖(zI − E)⁻¹‖ ≤ K` and `K ‖F − E‖ < 1`, then
`zI − F = (zI − E)(I − (zI − E)⁻¹(F − E))` is invertible (Neumann series, Mathlib
`Units.oneSub`). -/
@[tmio T, powerlib_foundation] theorem isUnit_sub_of_resolvent {E F : Matrix ι ι ℂ} {z : ℂ}
    {K : ℝ} (hu : IsUnit (z • (1 : Matrix ι ι ℂ) - E))
    (hK : ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ K) (hF : K * ‖F - E‖ < 1) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - F) := by
  have hdet : IsUnit (z • (1 : Matrix ι ι ℂ) - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hlt : ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹ * (F - E)‖ < 1 :=
    (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_lt hF)
  have e : z • (1 : Matrix ι ι ℂ) - F =
      (z • (1 : Matrix ι ι ℂ) - E) * (1 - (z • (1 : Matrix ι ι ℂ) - E)⁻¹ * (F - E)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]
    abel
  rw [e]
  exact hu.mul (Units.oneSub _ hlt).isUnit

@[tmio T, powerlib_foundation] private theorem eval_charpoly_ne_zero {M : Matrix ι ι ℂ} {z : ℂ}
    (h : IsUnit (z • (1 : Matrix ι ι ℂ) - M)) : M.charpoly.eval z ≠ 0 := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero

@[tmio T, powerlib_foundation] private theorem isUnit_of_not_mem_spectrum {M : Matrix ι ι ℂ}
    {z : ℂ} (h : z ∉ spectrum ℂ M) : IsUnit (z • (1 : Matrix ι ι ℂ) - M) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at h
  exact h

@[tmio T, powerlib_foundation] private theorem mem_spectrum_of_isRoot {M : Matrix ι ι ℂ} {z : ℂ}
    (h : M.charpoly.IsRoot z) : z ∈ spectrum ℂ M :=
  Matrix.mem_spectrum_iff_isRoot_charpoly.mpr h

/-- **The number of eigenvalues in a disc is stable.** Let `R > 0` and `K` bound the resolvent of
`E` on the circle `|z − c| = R` (`zI − E` invertible, `‖(zI − E)⁻¹‖ ≤ K`). Every `F` with
`K ‖F − E‖ < 1` has as many eigenvalues in `B(c, R)` as `E`, counted with algebraic multiplicity
(`rootsIn_ball_eq_of_homotopy` along `t ↦ charpoly(E + t(F − E))`). -/
@[tmio T, powerlib_foundation] theorem rootsIn_charpoly_ball_eq {E F : Matrix ι ι ℂ} {c : ℂ}
    {R K : ℝ} (hR : 0 < R)
    (hres : ∀ z ∈ sphere c R, IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ K)
    (hF : K * ‖F - E‖ < 1) :
    rootsIn F.charpoly (ball c R) = rootsIn E.charpoly (ball c R) := by
  set A : ℝ → Matrix ι ι ℂ := fun t => E + (t : ℂ) • (F - E) with hA
  have hAc : Continuous A := continuous_const.add
    ((Complex.continuous_ofReal).smul continuous_const)
  have h := rootsIn_ball_eq_of_homotopy (p := fun t => (A t).charpoly) (N := Fintype.card ι + 1)
    (fun t => by rw [Matrix.charpoly_natDegree_eq_dim]; omega)
    (fun k => continuous_charpoly_coeff hAc k) (c := c) hR ?_
  · simpa [hA] using h.symm
  · intro t ht z hz
    obtain ⟨hu, hK⟩ := hres z hz
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
    refine eval_charpoly_ne_zero (isUnit_sub_of_resolvent hu hK ?_)
    have e : A t - E = (t : ℂ) • (F - E) := by simp only [hA, add_sub_cancel_left]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc K * (t * ‖F - E‖) = t * (K * ‖F - E‖) := by ring
      _ ≤ 1 * (K * ‖F - E‖) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ < 1 := by linarith

/-- **Spectral groups in disjoint discs keep their multiplicities.** Let the open discs
`B(aᵢ, ρᵢ)`, `i ∈ s`, satisfy `ρᵢ + ρⱼ ≤ |aᵢ − aⱼ|` (`i ≠ j`), contain every eigenvalue of `E`,
and let `K` bound the resolvent `‖(zI − E)⁻¹‖` on their boundary circles. Then every `F` with
`K ‖F − E‖ < 1` has in each `B(aᵢ, ρᵢ)` exactly as many eigenvalues as `E` (the algebraic
multiplicity `mᵢ` of the group of `E` in that disc), and no eigenvalue outside their union (the
counts add up to the dimension). -/
@[tmio T, powerlib_foundation] theorem spectral_groups_count {κ : Type*} (s : Finset κ)
    (a : κ → ℂ) (ρ : κ → ℝ) (hρ : ∀ i ∈ s, 0 < ρ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ ‖a i - a j‖) {E : Matrix ι ι ℂ}
    (hcov : ∀ μ ∈ spectrum ℂ E, ∃ i ∈ s, μ ∈ ball (a i) (ρ i)) {K : ℝ}
    (hres : ∀ i ∈ s, ∀ z ∈ sphere (a i) (ρ i), IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ K)
    {F : Matrix ι ι ℂ} (hF : K * ‖F - E‖ < 1) :
    (∀ i ∈ s, rootsIn F.charpoly (ball (a i) (ρ i)) = rootsIn E.charpoly (ball (a i) (ρ i))) ∧
      ∀ μ ∈ spectrum ℂ F, ∃ i ∈ s, μ ∈ ball (a i) (ρ i) := by
  have hcount : ∀ i ∈ s, rootsIn F.charpoly (ball (a i) (ρ i)) =
      rootsIn E.charpoly (ball (a i) (ρ i)) := fun i hi =>
    rootsIn_charpoly_ball_eq (hρ i hi) (hres i hi) hF
  refine ⟨hcount, fun μ hμ => ?_⟩
  have hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ball (a i) (ρ i)) (ball (a j) (ρ j)) :=
    fun i hi j hj hij => ball_disjoint_ball (by rw [dist_eq_norm]; exact hsep i hi j hj hij)
  have hE : rootsIn E.charpoly (⋃ i ∈ s, ball (a i) (ρ i)) = E.charpoly.natDegree :=
    rootsIn_eq_natDegree (fun z hz => by
      obtain ⟨i, hi, hzi⟩ := hcov z (mem_spectrum_of_isRoot hz)
      exact Set.mem_biUnion hi hzi)
  have hFu : rootsIn F.charpoly (⋃ i ∈ s, ball (a i) (ρ i)) = F.charpoly.natDegree := by
    rw [rootsIn_biUnion _ s _ hd, Finset.sum_congr rfl hcount, ← rootsIn_biUnion _ s _ hd, hE,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
  have hmem := mem_of_rootsIn_eq_natDegree hFu (Matrix.charpoly_monic F).ne_zero
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
  obtain ⟨i, hi, hμi⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨i, hi, hμi⟩

/-- **The resolvent is bounded on compact sets free of eigenvalues.** -/
@[tmio T, powerlib_foundation] theorem exists_resolvent_bound (E : Matrix ι ι ℂ) {k : Set ℂ}
    (hk : IsCompact k) (hE : ∀ z ∈ k, z ∉ spectrum ℂ E) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ k, IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ K := by
  have hcont : ContinuousOn (fun z : ℂ => (z • (1 : Matrix ι ι ℂ) - E)⁻¹) k := by
    intro z hz
    refine (ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
      ((continuous_id.smul continuous_const).sub continuous_const).continuousAt).continuousWithinAt
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_not_mem_spectrum (hE z hz))
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  obtain ⟨K, hK⟩ := hk.exists_bound_of_continuousOn hcont
  refine ⟨max K 0, le_max_right _ _, fun z hz => ⟨isUnit_of_not_mem_spectrum (hE z hz),
    (hK z hz).trans (le_max_left _ _)⟩⟩

/-- **Spectral groups persist under small perturbations.** If every eigenvalue of `E` lies in
one of the open discs `B(aᵢ, ρᵢ)`, `i ∈ s`, with `ρᵢ + ρⱼ ≤ |aᵢ − aⱼ|` for `i ≠ j`, there is
`η > 0` such that every `F` with `‖F − E‖ < η` has in each disc exactly as many eigenvalues as
`E` and no eigenvalue outside their union (`spectral_groups_count` with the resolvent bound of
`exists_resolvent_bound` on the union of the circles). -/
@[tmio T, powerlib_foundation] theorem spectral_groups_count_eventually {κ : Type*}
    (s : Finset κ) (a : κ → ℂ) (ρ : κ → ℝ) (hρ : ∀ i ∈ s, 0 < ρ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ ‖a i - a j‖) {E : Matrix ι ι ℂ}
    (hcov : ∀ μ ∈ spectrum ℂ E, ∃ i ∈ s, μ ∈ ball (a i) (ρ i)) :
    ∃ η : ℝ, 0 < η ∧ ∀ F : Matrix ι ι ℂ, ‖F - E‖ < η →
      (∀ i ∈ s, rootsIn F.charpoly (ball (a i) (ρ i)) =
        rootsIn E.charpoly (ball (a i) (ρ i))) ∧
      ∀ μ ∈ spectrum ℂ F, ∃ i ∈ s, μ ∈ ball (a i) (ρ i) := by
  have hk : IsCompact (⋃ i ∈ s, sphere (a i) (ρ i)) :=
    s.isCompact_biUnion fun i _ => isCompact_sphere _ _
  have hoff : ∀ z ∈ ⋃ i ∈ s, sphere (a i) (ρ i), z ∉ spectrum ℂ E := by
    intro z hz hzE
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨j, hj, hzj⟩ := hcov z hzE
    rw [mem_sphere] at hzi
    rw [mem_ball] at hzj
    by_cases hij : i = j
    · subst hij; linarith
    · have := hsep i hi j hj hij
      have htri : ‖a i - a j‖ ≤ dist z (a i) + dist z (a j) := by
        rw [← dist_eq_norm]; exact dist_triangle_left _ _ _
      linarith
  obtain ⟨K, hK0, hK⟩ := exists_resolvent_bound E hk hoff
  refine ⟨1 / (K + 1), by positivity, fun F hF => ?_⟩
  refine spectral_groups_count s a ρ hρ hsep hcov (K := K + 1)
    (fun i hi z hz => ?_) ?_
  · obtain ⟨h1, h2⟩ := hK z (Set.mem_biUnion hi hz)
    exact ⟨h1, h2.trans (by linarith)⟩
  · rw [lt_div_iff₀ (by positivity)] at hF
    linarith

/-- An eigenvalue `β` of `M` satisfies `|β − c| ≤ ‖M − cI‖` (eigenvector bound). -/
@[tmio T, powerlib_foundation] theorem norm_sub_le_of_isRoot_charpoly {M : Matrix ι ι ℂ}
    {β : ℂ} (h : M.charpoly.IsRoot β) (c : ℂ) : ‖β - c‖ ≤ ‖M - c • (1 : Matrix ι ι ℂ)‖ := by
  rw [IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hMv : (M - c • (1 : Matrix ι ι ℂ)) *ᵥ v = (β - c) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hv, sub_smul]
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 := linfty_opNorm_mulVec (M - c • (1 : Matrix ι ι ℂ)) v
  rw [hMv, norm_smul] at h1
  exact le_of_mul_le_mul_right h1 hpos

/-- **Affine change of a matrix.** `charpoly(aI + bM)` has the roots `a + bμ`, `μ` the roots of
`charpoly M` (`b ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem roots_charpoly_smul_add (M : Matrix ι ι ℂ) (a : ℂ)
    {b : ℂ} (hb : b ≠ 0) :
    (a • (1 : Matrix ι ι ℂ) + b • M).charpoly.roots = M.charpoly.roots.map fun x => a + b * x := by
  have hpoly : (a • (1 : Matrix ι ι ℂ) + b • M).charpoly =
      C (b ^ Fintype.card ι) * M.charpoly.comp (C b⁻¹ * X + C (-(b⁻¹ * a))) := by
    refine Polynomial.funext fun z => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Matrix.eval_charpoly,
      Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, ← Matrix.smul_one_eq_diagonal, ← Matrix.det_smul]
    congr 1
    simp only [eval_add, eval_mul, eval_C, eval_X, smul_sub, smul_smul]
    rw [show b * (b⁻¹ * z + -(b⁻¹ * a)) = z - a by field_simp; ring, sub_smul]
    abel
  rw [hpoly, roots_C_mul _ (pow_ne_zero _ hb),
    roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hb))]
  congr 1
  funext x
  rw [Ring.inverse_eq_inv', inv_inv]
  field_simp
  ring

/-- Counts of `aI + bM` in `B(a + bν, |b|ρ)` are counts of `M` in `B(ν, ρ)`. -/
@[tmio T, powerlib_foundation] theorem rootsIn_charpoly_smul_add (M : Matrix ι ι ℂ) (a : ℂ)
    {b : ℂ} (hb : b ≠ 0) (ν : ℂ) (ρ : ℝ) :
    rootsIn (a • (1 : Matrix ι ι ℂ) + b • M).charpoly (ball (a + b * ν) (‖b‖ * ρ)) =
      rootsIn M.charpoly (ball ν ρ) := by
  classical
  simp only [rootsIn]
  rw [roots_charpoly_smul_add M a hb, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp only [Function.comp, mem_ball, dist_eq_norm]
  rw [show a + b * x - (a + b * ν) = b * (x - ν) by ring, norm_mul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hb)

/-- **Upper semicontinuity of the spectrum.** For every `ρ > 0` there is `η > 0` such that every
eigenvalue of every `M'` with `‖M' − M‖ < η` lies within `ρ` of an eigenvalue of `M`
(`spectral_groups_count_eventually` on discs about the distinct eigenvalues of `M`). -/
@[tmio T, powerlib_foundation] theorem eventually_spectrum_near (M : Matrix ι ι ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ M' : Matrix ι ι ℂ, ‖M' - M‖ < η →
      ∀ μ ∈ spectrum ℂ M', ∃ ν ∈ spectrum ℂ M, ‖μ - ν‖ < ρ := by
  classical
  set s := M.charpoly.roots.toFinset with hs
  have hmem : ∀ ν, ν ∈ s ↔ ν ∈ spectrum ℂ M := fun ν => by
    rw [hs, Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic M).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  -- a common radius separating the distinct eigenvalues
  obtain ⟨r, hr0, hrρ, hsep⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r + r ≤ ‖i - j‖ := by
    set P := (s ×ˢ s).filter fun x => x.1 ≠ x.2 with hP
    by_cases hne : P.Nonempty
    · set δ := P.inf' hne fun x => ‖x.1 - x.2‖ with hδ
      obtain ⟨x, hx, hxδ⟩ := Finset.exists_mem_eq_inf' hne fun x => ‖x.1 - x.2‖
      have hx' := (Finset.mem_filter.mp hx).2
      have hδ0 : 0 < δ := by
        rw [hδ, hxδ]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hx')
      refine ⟨min ρ (δ / 2), lt_min hρ (by positivity), min_le_left _ _, fun i hi j hj hij => ?_⟩
      have hmemP : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
      have := Finset.inf'_le (fun x : ℂ × ℂ => ‖x.1 - x.2‖) hmemP
      rw [← hδ] at this
      have := min_le_right ρ (δ / 2)
      linarith
    · refine ⟨ρ, hρ, le_rfl, fun i hi j hj hij => absurd ⟨(i, j), ?_⟩ hne⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
  obtain ⟨η, hη, h⟩ := spectral_groups_count_eventually s id (fun _ => r) (fun _ _ => hr0)
    hsep (E := M) fun μ hμ => ⟨μ, (hmem μ).mpr hμ, mem_ball_self hr0⟩
  refine ⟨η, hη, fun M' hM' μ hμ => ?_⟩
  obtain ⟨ν, hν, hμν⟩ := (h M' hM').2 μ hμ
  have hd := (mem_ball.mp hμν).trans_le hrρ
  rw [dist_eq_norm] at hd
  exact ⟨ν, (hmem ν).mp hν, hd⟩

/-! ## Diagonalizable matrices: the Bauer–Fike threshold -/

/-- **The resolvent of a diagonalizable matrix.** If `E = V diag(λ) V⁻¹` and `|z − λₖ| ≥ δ > 0`
for every `k`, then `zI − E` is invertible and `‖(zI − E)⁻¹‖ ≤ ‖V‖ ‖V⁻¹‖ / δ`. -/
@[tmio T, powerlib_foundation] theorem resolvent_le_diagonalizable {V : Matrix ι ι ℂ}
    (hV : IsUnit V.det) (lam : ι → ℂ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ k, δ ≤ ‖z - lam k‖) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - V * diagonal lam * V⁻¹) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - V * diagonal lam * V⁻¹)⁻¹‖ ≤ ‖V‖ * ‖V⁻¹‖ / δ := by
  have hne : ∀ k, z - lam k ≠ 0 := fun k h => by
    have := hz k; rw [h, norm_zero] at this; linarith
  set D := diagonal fun k => (z - lam k)⁻¹ with hD
  have e : z • (1 : Matrix ι ι ℂ) - V * diagonal lam * V⁻¹ =
      V * diagonal (fun k => z - lam k) * V⁻¹ := by
    rw [show diagonal (fun k => z - lam k) = z • (1 : Matrix ι ι ℂ) - diagonal lam by
      ext i j; by_cases h : i = j <;> simp [h],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hV]
  have hinv : (V * diagonal (fun k => z - lam k) * V⁻¹) * (V * D * V⁻¹) = 1 := by
    have hdd : diagonal (fun k => z - lam k) * D = 1 := by
      rw [hD, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hne _)]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    calc (V * diagonal (fun k => z - lam k) * V⁻¹) * (V * D * V⁻¹)
        = V * (diagonal (fun k => z - lam k) * (V⁻¹ * V) * D) * V⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hV, Matrix.mul_one, hdd, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hV]
  have hu : IsUnit (V * diagonal (fun k => z - lam k) * V⁻¹) :=
    ⟨⟨_, _, hinv, mul_eq_one_comm.mp hinv⟩, rfl⟩
  rw [e]
  refine ⟨hu, ?_⟩
  rw [Matrix.inv_eq_right_inv hinv]
  have hDn : ‖D‖ ≤ 1 / δ := by
    rw [hD, linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [norm_inv, one_div]
    exact inv_anti₀ hδ (hz k)
  calc ‖V * D * V⁻¹‖ ≤ ‖V‖ * ‖D‖ * ‖V⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖V‖ * (1 / δ) * ‖V⁻¹‖ := by gcongr
    _ = ‖V‖ * ‖V⁻¹‖ / δ := by ring

open Classical in
/-- The eigenvalues of `V diag(λ) V⁻¹` in `s` are the `λₖ ∈ s`, counted with repetition. -/
@[tmio T, powerlib_foundation] theorem rootsIn_charpoly_diagonalizable {V : Matrix ι ι ℂ}
    (hV : IsUnit V.det) (lam : ι → ℂ) (s : Set ℂ) :
    rootsIn (V * diagonal lam * V⁻¹).charpoly s = (Finset.univ.filter fun k => lam k ∈ s).card := by
  classical
  let U : (Matrix ι ι ℂ)ˣ := ⟨V, V⁻¹, Matrix.mul_nonsing_inv _ hV, Matrix.nonsing_inv_mul _ hV⟩
  have hc : (V * diagonal lam * V⁻¹).charpoly = ∏ k, (X - C (lam k)) := by
    rw [show V * diagonal lam * V⁻¹ = (U : Matrix ι ι ℂ) * diagonal lam *
      (U : Matrix ι ι ℂ)⁻¹ from rfl, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]
  have hr : (∏ k, (X - C (lam k))).roots = Finset.univ.val.map lam := by
    rw [Finset.prod_eq_multiset_prod, show (Finset.univ.val.map fun k => X - C (lam k)) =
      (Finset.univ.val.map lam).map fun a => X - C a by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  simp only [rootsIn, hc, hr, Multiset.filter_map, Multiset.card_map]
  rw [Finset.card_def, Finset.filter_val]
  rfl

open Classical in
/-- **Spectral groups of a diagonalizable matrix: the Bauer–Fike threshold.** Let
`E = V diag(λ) V⁻¹`, every `λₖ` in one of the closed discs `D̄(aᵢ, ρᵢ)`, `i ∈ s`, and
`(ρᵢ + δ) + (ρⱼ + δ) ≤ |aᵢ − aⱼ|` for `i ≠ j` (`δ > 0`). Every `F` with
`‖F − E‖ < δ / (‖V‖ ‖V⁻¹‖)` has exactly `#{k : λₖ ∈ D̄(aᵢ, ρᵢ)}` eigenvalues (with algebraic
multiplicity) in the enlarged disc `B(aᵢ, ρᵢ + δ)`, and no eigenvalue outside their union. -/
@[tmio T, powerlib_foundation] theorem spectral_groups_count_diagonalizable {κ : Type*}
    (s : Finset κ) (a : κ → ℂ) (ρ : κ → ℝ) (hρ : ∀ i ∈ s, 0 ≤ ρ i) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (ρ i + δ) + (ρ j + δ) ≤ ‖a i - a j‖)
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (lam : ι → ℂ)
    (hcov : ∀ k, ∃ i ∈ s, lam k ∈ closedBall (a i) (ρ i)) {F : Matrix ι ι ℂ}
    (hF : ‖F - V * diagonal lam * V⁻¹‖ < δ / (‖V‖ * ‖V⁻¹‖)) :
    (∀ i ∈ s, rootsIn F.charpoly (ball (a i) (ρ i + δ)) =
      (Finset.univ.filter fun k => lam k ∈ closedBall (a i) (ρ i)).card) ∧
    ∀ μ ∈ spectrum ℂ F, ∃ i ∈ s, μ ∈ ball (a i) (ρ i + δ) := by
  set E := V * diagonal lam * V⁻¹ with hE
  have hVn : 0 < ‖V‖ * ‖V⁻¹‖ := by
    by_contra h
    push Not at h
    have h0 : ‖V‖ * ‖V⁻¹‖ = 0 := le_antisymm h (by positivity)
    rw [h0, div_zero] at hF
    exact absurd hF (not_lt.mpr (norm_nonneg _))
  -- distance from the enlarged circles to the eigenvalues
  have hdist : ∀ i ∈ s, ∀ z ∈ sphere (a i) (ρ i + δ), ∀ k, δ ≤ ‖z - lam k‖ := by
    intro i hi z hz k
    obtain ⟨j, hj, hk⟩ := hcov k
    rw [mem_sphere, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm] at hk
    by_cases hij : i = j
    · subst hij
      have := norm_sub_norm_le (z - a i) (lam k - a i)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    · have h1 := hsep i hi j hj hij
      have h2 : ‖a i - a j‖ ≤ ‖z - a i‖ + ‖z - lam k‖ + ‖lam k - a j‖ := by
        calc ‖a i - a j‖ = ‖-(z - a i) + (z - lam k) + (lam k - a j)‖ := by congr 1; ring
          _ ≤ ‖-(z - a i)‖ + ‖z - lam k‖ + ‖lam k - a j‖ := norm_add₃_le
          _ = _ := by rw [norm_neg]
      linarith
  have hres : ∀ i ∈ s, ∀ z ∈ sphere (a i) (ρ i + δ), IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ ‖V‖ * ‖V⁻¹‖ / δ := fun i hi z hz =>
    resolvent_le_diagonalizable hV lam hδ (hdist i hi z hz)
  have hcovE : ∀ μ ∈ spectrum ℂ E, ∃ i ∈ s, μ ∈ ball (a i) (ρ i + δ) := by
    intro μ hμ
    have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
    have hpos : 0 < rootsIn E.charpoly {μ} :=
      rootsIn_pos (Matrix.charpoly_monic E).ne_zero hroot rfl
    rw [hE, rootsIn_charpoly_diagonalizable hV lam, Finset.card_pos] at hpos
    obtain ⟨k, hk⟩ := hpos
    have hk' : lam k = μ := by simpa using hk
    obtain ⟨i, hi, hki⟩ := hcov k
    refine ⟨i, hi, ?_⟩
    rw [← hk']
    exact mem_ball.mpr ((mem_closedBall.mp hki).trans_lt (by linarith))
  have hKF : ‖V‖ * ‖V⁻¹‖ / δ * ‖F - E‖ < 1 := by
    rw [lt_div_iff₀ hVn] at hF
    rw [div_mul_eq_mul_div, div_lt_one hδ]
    linarith
  obtain ⟨hc, hall⟩ := spectral_groups_count s a (fun i => ρ i + δ)
    (fun i hi => by linarith [hρ i hi]) hsep hcovE hres hKF
  refine ⟨fun i hi => ?_, hall⟩
  rw [hc i hi, hE, rootsIn_charpoly_diagonalizable hV lam]
  congr 1
  refine Finset.filter_congr fun k _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, hj, hkj⟩ := hcov k
    by_cases hij : i = j
    · exact hij ▸ hkj
    · exfalso
      have h1 := hsep i hi j hj hij
      rw [mem_ball, dist_eq_norm] at h
      rw [mem_closedBall, dist_eq_norm] at hkj
      have h2 : ‖a i - a j‖ ≤ ‖lam k - a i‖ + ‖lam k - a j‖ := by
        calc ‖a i - a j‖ = ‖-(lam k - a i) + (lam k - a j)‖ := by congr 1; ring
          _ ≤ ‖-(lam k - a i)‖ + ‖lam k - a j‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      linarith [hρ j hj]
  · exact mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by linarith))

end powerlib.LinearAlgebra.SpectralCount
