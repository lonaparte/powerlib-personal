import theorem.LinearAlgebra.DefectivePerturbation
import theorem.LinearAlgebra.EigenIndex

/-! # The resolvent at an eigenvalue of index `q`: growth exactly `|z − e|^{−q}`, rate `ε^{1/q}`

Let `m = (X − e)^q p` with `p(e) ≠ 0` annihilate a complex square matrix `E` (`m(E) = 0`; for the
minimal polynomial `q` is the index of `e`, the size of the largest Jordan block at `e`). For every
polynomial `m` and every `z`, the resolvent numerator `N_m(z) = Σ_k m_k Σ_{i<k} z^i E^{k−1−i}`
satisfies `(zI − E) N_m(z) = m(z) I − m(E)` (`sub_mul_numerator`; `N_m(z) = Q_z(E)` with
`Q_z(X) = (m(z) − m(X))/(z − X)`), so `(zI − E)⁻¹ = N_m(z)/m(z)` whenever `m(z) ≠ 0`. With
`|m(z)| = |z − e|^q |p(z)| ≥ |z − e|^q |p(e)|/2` near `e` and `N_m` continuous, there are `r, C_r`
with `‖(zI − E)⁻¹‖ ≤ C_r/|z − e|^q` for `0 < |z − e| ≤ r` (`resolvent_growth_of_aeval`; for the
minimal polynomial `resolvent_growth`). No Jordan basis is used.

The order `q` of the minimal polynomial is sharp: if `q > 0` there is a vector `v` with
`(E − e)^{q−1} v ≠ 0`, `(E − e)^q v = 0` (a Jordan vector of maximal height: `v = p(E) w`, and
`(E − e)^{q−1} p(E) ≠ 0` by minimality), and `(zI − E) u(c) = c^q v` for
`u(c) = Σ_{i<q} c^i (E − e)^{q−1−i} v`, `c = z − e`, with `u(0) = (E − e)^{q−1} v ≠ 0`; hence
`‖(zI − E)⁻¹‖ ≥ c₀/|z − e|^q` near `e` (`resolvent_lower_bound`), `q > 0` exactly for the
eigenvalues (`index_pos_iff`), and no bound `C/|z − e|^{q'}` with `q' < q` holds
(`index_le_of_resolvent_bound`): the index is the order of the pole of the resolvent. It is also
the exponent at which the kernels stabilize: `ker (E − e)^k ⊆ ker (E − e)^q` for every `k`
(`ker_pow_index`; `(X − e)^k` and `p` are coprime), so `ker (E − e)^q = ker (E − e)^{q+1}` is the
generalized eigenspace, and `index(e) ≤ k` iff `ker (E − e)^{k+1} = ker (E − e)^k`
(`index_le_iff`): the minimal-polynomial definition and the kernel definition of the index agree.
The index of a block-diagonal matrix is the larger of the indices of its blocks
(`index_fromBlocks`), and it is invariant under conjugation `M ↦ P M Q`, `P Q = I = Q P`
(`index_conj`).

This discharges the hypothesis of `Defective.eigenvalues_of_resolvent_growth`: for every matrix `E`
and every eigenvalue `e` of index `q` there are `ρ₀, C_r` such that every `F` with
`C_r ‖F − E‖ < ρ^q` (`0 < ρ ≤ ρ₀`) has in `B(e, ρ)` exactly the algebraic multiplicity of `e`
in eigenvalues, each with `|μ − e|^q ≤ C_r ‖F − E‖` (`eigenvalues_of_aeval`,
`eigenvalues_of_index`): the eigenvalues move by `O(‖F − E‖^{1/q})`, unconditionally. The rate is
attained for every such `E` (not only for the Jordan block of `Defective.jordan_rate_sharp`): for
every small `c` the rank-one perturbation `F = E + c^q v ψᵀ` (`ψᵀ u(c) = 1`, `ψ` supported where
`|u(c)|` is maximal) has the eigenvalue `e + c` and `‖F − E‖ ≤ K|c|^q`
(`exists_perturbation_of_index`).

Scope.
* Generic: complex square matrices on a finite index type with the operator `L∞` norm (sup norm
  on vectors); the index is the root multiplicity of `e` in `minpoly ℂ E`; any annihilating
  polynomial gives an upper bound (the characteristic polynomial, by Cayley–Hamilton, gives the
  weaker exponent `m_a(e)`).
* Generic mathematics; no model family.

Source: the open item of `theorem/LinearAlgebra/DefectivePerturbation.lean` (Scope: "the resolvent
bound for a general matrix with an eigenvalue of index `q` … here it is a hypothesis"); the
resolvent as a polynomial in `E` divided by the minimal polynomial (Kato, *Perturbation Theory for
Linear Operators*, Ch. I §5.3, the Laurent expansion of the resolvent at an eigenvalue, pole of
order the index); the pseudospectral rank-one construction (Trefethen–Embree, *Spectra and
Pseudospectra*, §2, Thm. 2.1); Mathlib `Commute.mul_geom_sum₂`, `minpoly.aeval`,
`minpoly.degree_le_of_ne_zero`, `Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd`;
`Defective.eigenvalues_of_resolvent_growth`, `SpectralCount.rootsIn_congr`.

Results.
* `numerator`, `sub_mul_numerator`, `continuous_numerator`, `isUnit_of_aeval`.
* `resolvent_growth_of_aeval`, `resolvent_growth` — `‖(zI − E)⁻¹‖ ≤ C_r/|z − e|^q`.
* `index_pos_iff`, `resolvent_lower_bound`, `index_le_of_resolvent_bound` — the order is exactly
  the index `eigIndex E e` (the root multiplicity in the minimal polynomial,
  `theorem/LinearAlgebra/EigenIndex.lean`).
* `ker_pow_index`, `index_le_iff` — the index as the stabilization exponent of
  `ker (E − e)^k`; `index_fromBlocks`, `index_conj`.
* `eigenvalues_of_aeval`, `eigenvalues_of_index` — the unconditional `O(‖F − E‖^{1/q})` bound
  with the count; `exists_perturbation_of_index` — the rate is attained.

Corrections.
None: the residual is proved as stated, for an arbitrary annihilating polynomial.

Family and connection conclusions.
None: static linear algebra.
-/

noncomputable section
namespace powerlib.LinearAlgebra.Resolvent

open Complex Polynomial Metric Set Matrix Topology Filter
open scoped Matrix.Norms.Operator
open SpectralCount (rootsIn)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The resolvent numerator -/

/-- The resolvent numerator of a polynomial `m` at `E`: `N_m(z) = Σ_k m_k Σ_{i<k} z^i E^{k−1−i}`,
so that `(zI − E) N_m(z) = m(z) I − m(E)`. -/
def numerator (m : ℂ[X]) (E : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (m.natDegree + 1), m.coeff k • ∑ i ∈ Finset.range k, z ^ i • E ^ (k - 1 - i)

@[tmio T, powerlib_foundation] private theorem sub_mul_geom (E : Matrix ι ι ℂ) (z : ℂ) (k : ℕ) :
    (z • (1 : Matrix ι ι ℂ) - E) * ∑ i ∈ Finset.range k, z ^ i • E ^ (k - 1 - i) =
      z ^ k • (1 : Matrix ι ι ℂ) - E ^ k := by
  have h := ((Commute.one_left E).smul_left z).mul_geom_sum₂ k
  simp only [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul] at h
  exact h

/-- **The resolvent identity of a polynomial.** `(zI − E) N_m(z) = m(z) I − m(E)`. -/
@[tmio T, powerlib_foundation] theorem sub_mul_numerator (m : ℂ[X]) (E : Matrix ι ι ℂ) (z : ℂ) :
    (z • (1 : Matrix ι ι ℂ) - E) * numerator m E z = m.eval z • (1 : Matrix ι ι ℂ) - aeval E m := by
  rw [numerator, Finset.mul_sum, eval_eq_sum_range, aeval_eq_sum_range, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, sub_mul_geom, smul_sub, smul_smul]

/-- The numerator is continuous in `z`. -/
@[tmio T, powerlib_foundation] theorem continuous_numerator (m : ℂ[X]) (E : Matrix ι ι ℂ) :
    Continuous (numerator m E) := by
  unfold numerator
  fun_prop

/-- If `m(E) = 0` and `m(z) ≠ 0`, then `zI − E` is invertible with inverse `N_m(z)/m(z)`. -/
@[tmio T, powerlib_foundation] theorem isUnit_of_aeval {E : Matrix ι ι ℂ} {m : ℂ[X]}
    (hm : aeval E m = 0) {z : ℂ} (hz : m.eval z ≠ 0) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      (z • (1 : Matrix ι ι ℂ) - E)⁻¹ = (m.eval z)⁻¹ • numerator m E z := by
  have hright : (z • (1 : Matrix ι ι ℂ) - E) * ((m.eval z)⁻¹ • numerator m E z) = 1 := by
    rw [Matrix.mul_smul, sub_mul_numerator, hm, sub_zero, smul_smul, inv_mul_cancel₀ hz,
      one_smul]
  exact ⟨⟨⟨_, _, hright, mul_eq_one_comm.mp hright⟩, rfl⟩, Matrix.inv_eq_right_inv hright⟩

/-! ## The upper bound -/

/-- **Resolvent growth from an annihilating polynomial.** If `(X − e)^q p` annihilates `E` and
`p(e) ≠ 0`, there are `r > 0`, `C_r ≥ 0` with `zI − E` invertible and
`‖(zI − E)⁻¹‖ ≤ C_r/|z − e|^q` for `0 < |z − e| ≤ r` (`(zI − E)⁻¹ = N_m(z)/m(z)`, `N_m` bounded on
the closed disc, `|p(z)| ≥ |p(e)|/2`). -/
@[tmio T, powerlib_foundation] theorem resolvent_growth_of_aeval {E : Matrix ι ι ℂ} {e : ℂ}
    {q : ℕ} {p : ℂ[X]} (hm : aeval E ((X - C e) ^ q * p) = 0) (hp : p.eval e ≠ 0) :
    ∃ r Cr : ℝ, 0 < r ∧ 0 ≤ Cr ∧ ∀ z : ℂ, 0 < ‖z - e‖ → ‖z - e‖ ≤ r →
      IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
        ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ Cr / ‖z - e‖ ^ q := by
  set m := (X - C e) ^ q * p with hmdef
  have hpe : 0 < ‖p.eval e‖ := norm_pos_iff.mpr hp
  obtain ⟨δ, hδ, hδp⟩ := Metric.continuous_iff.mp p.continuous e (‖p.eval e‖ / 2) (by positivity)
  have hr0 : 0 < δ / 2 := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall e (δ / 2)).exists_bound_of_continuousOn
    (continuous_numerator m E).continuousOn
  refine ⟨δ / 2, max B 0 * (2 / ‖p.eval e‖), hr0, by positivity, fun z hz0 hzr => ?_⟩
  have hpz : ‖p.eval e‖ / 2 ≤ ‖p.eval z‖ := by
    have h := hδp z (by rw [dist_eq_norm]; linarith)
    rw [dist_eq_norm] at h
    have h2 := norm_sub_norm_le (p.eval e) (p.eval z)
    rw [norm_sub_rev] at h2
    linarith
  have hpz0 : 0 < ‖p.eval z‖ := lt_of_lt_of_le (by positivity) hpz
  have hmz : m.eval z = (z - e) ^ q * p.eval z := by simp [hmdef]
  have hmz0 : m.eval z ≠ 0 := by
    rw [hmz]; exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hz0)) (norm_pos_iff.mp hpz0)
  obtain ⟨hu, hinv⟩ := isUnit_of_aeval hm hmz0
  refine ⟨hu, ?_⟩
  have hN : ‖numerator m E z‖ ≤ max B 0 :=
    (hB z (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hzr))).trans (le_max_left _ _)
  have h2 : 1 ≤ 2 / ‖p.eval e‖ * ‖p.eval z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpe]; linarith
  rw [hinv, norm_smul, norm_inv, hmz, norm_mul, norm_pow, ← div_eq_inv_mul,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hq0 : 0 < ‖z - e‖ ^ q := pow_pos hz0 q
  calc ‖numerator m E z‖ * ‖z - e‖ ^ q ≤ max B 0 * ‖z - e‖ ^ q :=
        mul_le_mul_of_nonneg_right hN hq0.le
    _ ≤ max B 0 * ‖z - e‖ ^ q * (2 / ‖p.eval e‖ * ‖p.eval z‖) :=
        le_mul_of_one_le_right (by positivity) h2
    _ = max B 0 * (2 / ‖p.eval e‖) * (‖z - e‖ ^ q * ‖p.eval z‖) := by ring

@[tmio T, powerlib_foundation] private theorem minpoly_factor (E : Matrix ι ι ℂ) (e : ℂ) :
    ∃ p : ℂ[X], minpoly ℂ E = (X - C e) ^ (minpoly ℂ E).rootMultiplicity e * p ∧
      p.eval e ≠ 0 := by
  obtain ⟨p, hp, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly ℂ E)
    (minpoly.ne_zero_of_finite ℂ E) e
  exact ⟨p, hp, fun h => hnd (dvd_iff_isRoot.mpr h)⟩

/-- **Resolvent growth at an eigenvalue of index `q`.** With `q` the root multiplicity of `e` in
the minimal polynomial (the index of `e`), there are `r > 0`, `C_r ≥ 0` with
`‖(zI − E)⁻¹‖ ≤ C_r/|z − e|^q` for `0 < |z − e| ≤ r`. -/
@[tmio T, powerlib_foundation] theorem resolvent_growth (E : Matrix ι ι ℂ) (e : ℂ) :
    ∃ r Cr : ℝ, 0 < r ∧ 0 ≤ Cr ∧ ∀ z : ℂ, 0 < ‖z - e‖ → ‖z - e‖ ≤ r →
      IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
        ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ Cr / ‖z - e‖ ^ eigIndex E e := by
  dsimp only [eigIndex] at *
  obtain ⟨p, hp, hpe⟩ := minpoly_factor E e
  exact resolvent_growth_of_aeval (by rw [← hp]; exact minpoly.aeval ℂ E) hpe

/-! ## The order is exactly the index -/

@[tmio T, powerlib_foundation] private theorem aeval_X_sub_C (E : Matrix ι ι ℂ) (e : ℂ) :
    aeval E (X - C e) = E - e • (1 : Matrix ι ι ℂ) := by
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- The Jordan vector of maximal height: for `q = index(e) > 0`, a vector `v` with
`(E − e)^{q−1} v ≠ 0` and `(E − e)^q v = 0`. -/
@[tmio T, powerlib_foundation] private theorem exists_jordan_vector {E : Matrix ι ι ℂ} {e : ℂ}
    (hq : 0 < (minpoly ℂ E).rootMultiplicity e) :
    ∃ v : ι → ℂ, (E - e • (1 : Matrix ι ι ℂ)) ^ ((minpoly ℂ E).rootMultiplicity e - 1) *ᵥ v ≠ 0 ∧
      (E - e • (1 : Matrix ι ι ℂ)) ^ (minpoly ℂ E).rootMultiplicity e *ᵥ v = 0 := by
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  obtain ⟨p, hp, hpe⟩ := minpoly_factor E e
  rw [← hqdef] at hp
  have hp0 : p ≠ 0 := fun h => hpe (by rw [h, eval_zero])
  set g := (X - C e) ^ (q - 1) * p with hg
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero e)) hp0
  have hmg : minpoly ℂ E = (X - C e) * g := by
    rw [hp, hg, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq]
  have hag : aeval E g ≠ 0 := by
    intro h0
    have hdeg := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ E hg0 h0)
    rw [hmg, natDegree_mul (X_sub_C_ne_zero e) hg0, natDegree_X_sub_C] at hdeg
    omega
  obtain ⟨w, hw⟩ : ∃ w : ι → ℂ, aeval E g *ᵥ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hag
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  refine ⟨aeval E p *ᵥ w, ?_, ?_⟩
  · rwa [Matrix.mulVec_mulVec, ← aeval_X_sub_C, ← map_pow, ← map_mul]
  · rw [Matrix.mulVec_mulVec, ← aeval_X_sub_C, ← map_pow, ← map_mul, ← hp, minpoly.aeval,
      Matrix.zero_mulVec]

/-- **The index is positive exactly at the eigenvalues.** -/
@[tmio T, powerlib_foundation] theorem index_pos_iff (E : Matrix ι ι ℂ) (e : ℂ) :
    0 < eigIndex E e ↔ e ∈ spectrum ℂ E := by
  dsimp only [eigIndex] at *
  constructor
  · intro hq
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro he
    obtain ⟨v, hv, hv0⟩ := exists_jordan_vector hq
    have hu : IsUnit (E - e • (1 : Matrix ι ι ℂ)) := by
      rw [← neg_sub]; exact he.neg
    apply hv
    have e1 : (E - e • (1 : Matrix ι ι ℂ)) ^ (minpoly ℂ E).rootMultiplicity e =
        (E - e • (1 : Matrix ι ι ℂ)) * (E - e • (1 : Matrix ι ι ℂ)) ^
          ((minpoly ℂ E).rootMultiplicity e - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq]
    rw [e1, ← Matrix.mulVec_mulVec] at hv0
    have h2 : (E - e • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ ((E - e • (1 : Matrix ι ι ℂ)) *ᵥ
        ((E - e • (1 : Matrix ι ι ℂ)) ^ ((minpoly ℂ E).rootMultiplicity e - 1) *ᵥ v)) = 0 := by
      rw [hv0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec] at h2
  · intro he
    obtain ⟨p, hp, -⟩ := minpoly_factor E e
    refine (rootMultiplicity_pos (minpoly.ne_zero_of_finite ℂ E)).mpr ?_
    by_contra hne
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at he
    exact he (isUnit_of_aeval (minpoly.aeval ℂ E) hne).1

/-- The Jordan data behind the lower bound: for `q = index(e) > 0` there are `v ≠ 0`, a family
`u(c)` and `a, δ > 0` with `((e + c)I − E) u(c) = c^q v` and `‖u(c)‖ ≥ a` for `|c| < δ`. -/
@[tmio T, powerlib_foundation] private theorem jordan_data {E : Matrix ι ι ℂ} {e : ℂ}
    (hq : 0 < (minpoly ℂ E).rootMultiplicity e) :
    ∃ (v : ι → ℂ) (u : ℂ → ι → ℂ) (a δ : ℝ), 0 < a ∧ 0 < δ ∧ 0 < ‖v‖ ∧ ∀ c : ℂ, ‖c‖ < δ →
      a ≤ ‖u c‖ ∧ ((e + c) • (1 : Matrix ι ι ℂ) - E) *ᵥ u c =
        c ^ (minpoly ℂ E).rootMultiplicity e • v := by
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  obtain ⟨v, hv, hv0⟩ := exists_jordan_vector hq
  rw [← hqdef] at hv hv0
  set N := E - e • (1 : Matrix ι ι ℂ) with hN
  set u : ℂ → ι → ℂ := fun c => (∑ i ∈ Finset.range q, c ^ i • N ^ (q - 1 - i)) *ᵥ v with hu
  have hu0 : u 0 = N ^ (q - 1) *ᵥ v := by
    obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
    simp [hu, hk, Finset.sum_range_succ']
  have huc : Continuous u := by
    simp only [hu]
    fun_prop
  set a := ‖N ^ (q - 1) *ᵥ v‖ with ha
  have ha0 : 0 < a := norm_pos_iff.mpr hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hv (by rw [h, Matrix.mulVec_zero])
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuous_iff.mp huc 0 (a / 2) (by positivity)
  refine ⟨v, u, a / 2, δ, by positivity, hδ, hvn, fun c hc => ⟨?_, ?_⟩⟩
  · have h := hδu c (by rw [dist_zero_right]; exact hc)
    rw [dist_eq_norm, hu0] at h
    have h2 := norm_sub_norm_le (N ^ (q - 1) *ᵥ v) (u c)
    rw [norm_sub_rev] at h2
    linarith
  · have hzE : (e + c) • (1 : Matrix ι ι ℂ) - E = c • (1 : Matrix ι ι ℂ) - N := by
      rw [hN, add_smul]; abel
    rw [hu, Matrix.mulVec_mulVec, hzE, sub_mul_geom, Matrix.sub_mulVec, hv0, sub_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The resolvent grows at least like `|z − e|^{−q}`.** For `q = index(e) > 0` there are
`r > 0`, `c₀ > 0` with `‖(zI − E)⁻¹‖ ≥ c₀/|z − e|^q` whenever `0 < |z − e| ≤ r` and `zI − E` is
invertible (`(zI − E) u(c) = c^q v`, `u(c) = Σ_{i<q} c^i (E − e)^{q−1−i} v → (E − e)^{q−1} v ≠ 0`
as `c = z − e → 0`). -/
@[tmio T, powerlib_foundation] theorem resolvent_lower_bound {E : Matrix ι ι ℂ} {e : ℂ}
    (hq : 0 < eigIndex E e) :
    ∃ r c₀ : ℝ, 0 < r ∧ 0 < c₀ ∧ ∀ z : ℂ, 0 < ‖z - e‖ → ‖z - e‖ ≤ r →
      IsUnit (z • (1 : Matrix ι ι ℂ) - E) →
      c₀ / ‖z - e‖ ^ eigIndex E e ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ := by
  dsimp only [eigIndex] at *
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  obtain ⟨v, u, a, δ, ha0, hδ, hvn, hu⟩ := jordan_data hq
  rw [← hqdef] at hu
  refine ⟨δ / 2, a / ‖v‖, by positivity, by positivity, fun z hz0 hzr hunit => ?_⟩
  set c := z - e with hc
  obtain ⟨hua, heq⟩ := hu c (by linarith)
  rw [show e + c = z by rw [hc]; ring] at heq
  have hinv : u c = (z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ (c ^ q • v) := by
    rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hle : ‖u c‖ ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ * (‖c‖ ^ q * ‖v‖) := by
    rw [hinv]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    rw [norm_smul, norm_pow]
  rw [div_le_iff₀ (pow_pos hz0 q)]
  calc a / ‖v‖ ≤ ‖u c‖ / ‖v‖ := div_le_div_of_nonneg_right hua hvn.le
    _ ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ * (‖c‖ ^ q * ‖v‖) / ‖v‖ :=
        div_le_div_of_nonneg_right hle hvn.le
    _ = ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ * ‖c‖ ^ q := by field_simp

/-- **No smaller exponent.** If `‖(zI − E)⁻¹‖ ≤ C/|z − e|^{q'}` for `0 < |z − e| ≤ r`, then
`index(e) ≤ q'`: the index is the least exponent of resolvent growth. -/
@[tmio T, powerlib_foundation] theorem index_le_of_resolvent_bound {E : Matrix ι ι ℂ} {e : ℂ}
    {q' : ℕ} {r C : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, 0 < ‖z - e‖ → ‖z - e‖ ≤ r → IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ ≤ C / ‖z - e‖ ^ q') :
    eigIndex E e ≤ q' := by
  dsimp only [eigIndex] at *
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
  obtain ⟨r₁, c₀, hr₁, hc₀, hlow⟩ :=
    resolvent_lower_bound (E := E) (e := e) (by dsimp only [eigIndex]; omega)
  dsimp only [eigIndex] at hlow
  rw [← hqdef] at hlow
  set δ := min (min r r₁) (min 1 (c₀ / (2 * (|C| + 1)))) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hr hr₁) (lt_min one_pos (by positivity))
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδr₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ c₀ / (2 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hz : ‖(e + δ) - e‖ = δ := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  obtain ⟨hu, hup⟩ := h (e + δ) (by rw [hz]; exact hδ0) (by rw [hz]; exact hδr)
  have hl := hlow (e + δ) (by rw [hz]; exact hδ0) (by rw [hz]; exact hδr₁) hu
  rw [hz] at hl hup
  have h1 := hl.trans hup
  have hq' : 0 < δ ^ q' := pow_pos hδ0 q'
  rw [show q = q' + (k + 1) by omega, pow_add,
    div_le_div_iff₀ (mul_pos hq' (pow_pos hδ0 _)) hq'] at h1
  have h2 : c₀ ≤ C * δ ^ (k + 1) := by
    have h3 : c₀ * δ ^ q' ≤ C * δ ^ (k + 1) * δ ^ q' := by nlinarith
    exact le_of_mul_le_mul_right h3 hq'
  have h4 : δ ^ (k + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by omega)
  have h5 : C * δ ^ (k + 1) ≤ |C| * δ := by
    have h7 : C * δ ^ (k + 1) ≤ |C| * δ ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hδ0.le _)
    exact h7.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg C))
  have h6 : |C| * δ < c₀ := by
    rw [le_div_iff₀ (by positivity)] at hδc
    nlinarith [abs_nonneg C]
  linarith

/-! ## The index as the exponent at which the kernels stabilize -/

/-- **The generalized eigenspace is `ker (E − e)^q`.** For `q = index(e)` (root multiplicity in
the minimal polynomial `(X − e)^q p`), every `v` with `(E − e)^k v = 0` for some `k` has
`(E − e)^q v = 0` (`(X − e)^k` and `p` are coprime: `a (X − e)^k + b p = 1`). -/
@[tmio T, powerlib_foundation] theorem ker_pow_index (E : Matrix ι ι ℂ) (e : ℂ) {k : ℕ}
    {v : ι → ℂ} (hv : (E - e • (1 : Matrix ι ι ℂ)) ^ k *ᵥ v = 0) :
    (E - e • (1 : Matrix ι ι ℂ)) ^ eigIndex E e *ᵥ v = 0 := by
  dsimp only [eigIndex] at *
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  obtain ⟨p, hp, hpe⟩ := minpoly_factor E e
  rw [← hqdef] at hp
  obtain ⟨a, b, hab⟩ : IsCoprime ((X - C e) ^ k) p :=
    ((irreducible_X_sub_C e).coprime_iff_not_dvd.mpr fun h => hpe (dvd_iff_isRoot.mp h)).pow_left
  have key : (X - C e) ^ q = (a * (X - C e) ^ q) * (X - C e) ^ k + b * minpoly ℂ E := by
    linear_combination (-(X - C e) ^ q) * hab - b * hp
  have h2 := congrArg (aeval E) key
  rw [map_add, map_mul (aeval E) (a * (X - C e) ^ q), map_mul (aeval E) b, minpoly.aeval,
    mul_zero, add_zero] at h2
  simp only [map_pow, aeval_X_sub_C] at h2
  rw [h2, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- **The index is the exponent at which the kernels stabilize.** For every `k`,
`index(e) ≤ k` iff `ker (E − e)^{k+1} ⊆ ker (E − e)^k` (equivalently `=`): the kernels stabilize at
`q = index(e)` (`ker_pow_index`) and at no smaller exponent (a Jordan vector of height `q`). With
`ker_pow_index`, `ker (E − e)^q = ker (E − e)^{q+1}` is the generalized eigenspace. -/
@[tmio T, powerlib_foundation] theorem index_le_iff (E : Matrix ι ι ℂ) (e : ℂ) (k : ℕ) :
    eigIndex E e ≤ k ↔ ∀ v : ι → ℂ,
      (E - e • (1 : Matrix ι ι ℂ)) ^ (k + 1) *ᵥ v = 0 →
        (E - e • (1 : Matrix ι ι ℂ)) ^ k *ᵥ v = 0 := by
  dsimp only [eigIndex] at *
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  set N := E - e • (1 : Matrix ι ι ℂ) with hN
  constructor
  · intro hqk v hv
    have h1 := ker_pow_index E e hv
    dsimp only [eigIndex] at h1
    rw [← hqdef, ← hN] at h1
    rw [show k = (k - q) + q by omega, pow_add, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv, hv0⟩ := exists_jordan_vector (E := E) (e := e) (by omega)
    rw [← hqdef, ← hN] at hv hv0
    have h1 : N ^ (k + 1) *ᵥ (N ^ (q - 1 - k) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_add, show k + 1 + (q - 1 - k) = q by omega, hv0]
    have h2 := h (N ^ (q - 1 - k) *ᵥ v) h1
    rw [Matrix.mulVec_mulVec, ← pow_add, show k + (q - 1 - k) = q - 1 by omega] at h2
    exact hv h2

@[tmio T, powerlib_foundation] private theorem index_eq_of_iff {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {E : Matrix m m ℂ} {E' : Matrix n n ℂ} {e : ℂ}
    (h : ∀ k, (∀ v : m → ℂ, (E - e • (1 : Matrix m m ℂ)) ^ (k + 1) *ᵥ v = 0 →
        (E - e • (1 : Matrix m m ℂ)) ^ k *ᵥ v = 0) ↔
      (∀ v : n → ℂ, (E' - e • (1 : Matrix n n ℂ)) ^ (k + 1) *ᵥ v = 0 →
        (E' - e • (1 : Matrix n n ℂ)) ^ k *ᵥ v = 0)) :
    (minpoly ℂ E).rootMultiplicity e = (minpoly ℂ E').rootMultiplicity e :=
  le_antisymm ((index_le_iff E e _).mpr ((h _).mpr ((index_le_iff E' e _).mp le_rfl)))
    ((index_le_iff E' e _).mpr ((h _).mp ((index_le_iff E e _).mp le_rfl)))

/-- **The index of a block-diagonal matrix** is the larger of the indices of its blocks
(`ker (M − e)^k = ker (A − e)^k × ker (D − e)^k`). -/
@[tmio T, powerlib_foundation] theorem index_fromBlocks {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) (e : ℂ) :
    eigIndex (fromBlocks A 0 0 D) e =
      max (eigIndex A e) (eigIndex D e) := by
  dsimp only [eigIndex] at *
  have hpow : ∀ k, (fromBlocks A 0 0 D - e • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)) ^ k =
      fromBlocks ((A - e • (1 : Matrix m m ℂ)) ^ k) 0 0 ((D - e • (1 : Matrix n n ℂ)) ^ k) := by
    intro k
    have h1 : fromBlocks A 0 0 D - e • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
        fromBlocks (A - e • (1 : Matrix m m ℂ)) 0 0 (D - e • (1 : Matrix n n ℂ)) := by
      rw [← Matrix.fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp
    rw [h1, fromBlocks_diagonal_pow]
  have hvec : ∀ k (v : m ⊕ n → ℂ),
      (fromBlocks A 0 0 D - e • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)) ^ k *ᵥ v = 0 ↔
        (A - e • (1 : Matrix m m ℂ)) ^ k *ᵥ (v ∘ Sum.inl) = 0 ∧
          (D - e • (1 : Matrix n n ℂ)) ^ k *ᵥ (v ∘ Sum.inr) = 0 := by
    intro k v
    rw [hpow, fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      funext i
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i
  have hiff : ∀ k, (minpoly ℂ (fromBlocks A 0 0 D)).rootMultiplicity e ≤ k ↔
      (minpoly ℂ A).rootMultiplicity e ≤ k ∧ (minpoly ℂ D).rootMultiplicity e ≤ k := by
    intro k
    rw [index_le_iff, index_le_iff, index_le_iff]
    constructor
    · intro h
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have := (hvec k (Sum.elim v 0)).mp (h _ ((hvec (k + 1) _).mpr ⟨hv, by
          simp [Matrix.mulVec_zero]⟩))
        exact this.1
      · have := (hvec k (Sum.elim 0 v)).mp (h _ ((hvec (k + 1) _).mpr ⟨by
          simp [Matrix.mulVec_zero], hv⟩))
        exact this.2
    · rintro ⟨hA, hD⟩ v hv
      obtain ⟨h1, h2⟩ := (hvec (k + 1) v).mp hv
      exact (hvec k v).mpr ⟨hA _ h1, hD _ h2⟩
  exact le_antisymm ((hiff _).mpr ⟨le_max_left _ _, le_max_right _ _⟩)
    (max_le ((hiff _).mp le_rfl).1 ((hiff _).mp le_rfl).2)

/-- **The index is invariant under conjugation.** For `P Q = I`, `Q P = I` (possibly different
index types), `index(e, P M Q) = index(e, M)` (`(P M Q − e)^k = P (M − e)^k Q`). -/
@[tmio T, powerlib_foundation] theorem index_conj {W : Type*} [Fintype W] [DecidableEq W]
    {P : Matrix ι W ℂ} {Q : Matrix W ι ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (M : Matrix W W ℂ) (e : ℂ) :
    eigIndex (P * M * Q) e = eigIndex M e := by
  dsimp only [eigIndex] at *
  have hpow : ∀ k, (P * M * Q - e • (1 : Matrix ι ι ℂ)) ^ k =
      P * (M - e • (1 : Matrix W W ℂ)) ^ k * Q := by
    have h1 : P * M * Q - e • (1 : Matrix ι ι ℂ) = P * (M - e • (1 : Matrix W W ℂ)) * Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPQ]
    | succ k ih =>
      rw [pow_succ, ih, h1, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
  have hinj : ∀ w : W → ℂ, P *ᵥ w = 0 → w = 0 := fun w h => by
    rw [← Matrix.one_mulVec w, ← hQP, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  refine (index_eq_of_iff fun k => ?_)
  simp only [hpow]
  constructor
  · intro h w hw
    have h1 := h (P *ᵥ w) (by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQP,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero])
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one,
      ← Matrix.mulVec_mulVec] at h1
    exact hinj _ h1
  · intro h v hv
    have hv' : P *ᵥ ((M - e • (1 : Matrix W W ℂ)) ^ (k + 1) *ᵥ (Q *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simpa only [Matrix.mul_assoc] using hv
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h _ (hinj _ hv'),
      Matrix.mulVec_zero]

/-! ## The unconditional rate `‖F − E‖^{1/q}` -/

/-- **Eigenvalues near `e`, from an annihilating polynomial.** If `(X − e)^q p` annihilates `E`
(`q > 0`, `p(e) ≠ 0`), there are `ρ₀ > 0`, `C_r ≥ 0` such that for `0 < ρ ≤ ρ₀` every `F` with
`C_r ‖F − E‖ < ρ^q` has in `B(e, ρ)` exactly `m_a(e)` eigenvalues (with multiplicity), and every
eigenvalue `μ` of `F` with `|μ − e| ≤ ρ₀` satisfies `|μ − e|^q ≤ C_r ‖F − E‖`
(`Defective.eigenvalues_of_resolvent_growth` with `resolvent_growth_of_aeval`). -/
@[tmio T, powerlib_foundation] theorem eigenvalues_of_aeval {E : Matrix ι ι ℂ} {e : ℂ} {q : ℕ}
    (hq : 0 < q) {p : ℂ[X]} (hm : aeval E ((X - C e) ^ q * p) = 0) (hp : p.eval e ≠ 0) :
    ∃ ρ₀ Cr : ℝ, 0 < ρ₀ ∧ 0 ≤ Cr ∧ ∀ (F : Matrix ι ι ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
      Cr * ‖F - E‖ < ρ ^ q →
      rootsIn F.charpoly (ball e ρ) = E.charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ F, ‖μ - e‖ ≤ ρ₀ → ‖μ - e‖ ^ q ≤ Cr * ‖F - E‖ := by
  obtain ⟨r, Cr, hr, hCr, hres⟩ := resolvent_growth_of_aeval hm hp
  have hcount : rootsIn E.charpoly (ball e r) = E.charpoly.rootMultiplicity e := by
    rw [← SpectralCount.rootsIn_singleton]
    refine SpectralCount.rootsIn_congr (fun z hz => ⟨fun h => ?_, fun h => ?_⟩)
      (Matrix.charpoly_monic E).ne_zero
    · by_contra hze
      have hze' : z ≠ e := hze
      obtain ⟨hu, -⟩ := hres z (norm_pos_iff.mpr (sub_ne_zero.mpr hze'))
        (by rw [← dist_eq_norm]; exact (mem_ball.mp h).le)
      rw [IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
        at hz
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hz
    · rw [mem_singleton_iff.mp h]; exact mem_ball_self hr
  refine ⟨r, Cr, hr, hCr, fun F ρ hρ hρr hF => ?_⟩
  obtain ⟨hc, hb⟩ := Defective.eigenvalues_of_resolvent_growth hq hres hρ hρr hF
  exact ⟨hc.trans hcount, hb⟩

/-- **Eigenvalues near an eigenvalue of index `q`: the unconditional rate.** For every complex
matrix `E` and every eigenvalue `e` of index `q` (root multiplicity in the minimal polynomial)
there are `ρ₀ > 0`, `C_r ≥ 0` such that for `0 < ρ ≤ ρ₀` every `F` with `C_r ‖F − E‖ < ρ^q` has in
`B(e, ρ)` exactly `m_a(e)` eigenvalues, each eigenvalue with `|μ − e| ≤ ρ₀` satisfying
`|μ − e|^q ≤ C_r ‖F − E‖`. -/
@[tmio T, powerlib_foundation] theorem eigenvalues_of_index {E : Matrix ι ι ℂ} {e : ℂ}
    (he : e ∈ spectrum ℂ E) :
    ∃ ρ₀ Cr : ℝ, 0 < ρ₀ ∧ 0 ≤ Cr ∧ ∀ (F : Matrix ι ι ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
      Cr * ‖F - E‖ < ρ ^ eigIndex E e →
      rootsIn F.charpoly (ball e ρ) = E.charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ F, ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ eigIndex E e ≤ Cr * ‖F - E‖ := by
  dsimp only [eigIndex] at *
  obtain ⟨p, hp, hpe⟩ := minpoly_factor E e
  exact eigenvalues_of_aeval ((index_pos_iff E e).mpr he) (by rw [← hp]; exact minpoly.aeval ℂ E)
    hpe

/-- **The rate `‖F − E‖^{1/q}` is attained, for every matrix.** For `q = index(e) > 0` there are
`r > 0`, `K ≥ 0` such that for every `c` with `0 < |c| ≤ r` some `F` with `‖F − E‖ ≤ K |c|^q` has
the eigenvalue `e + c`: `F = E + c^q v ψᵀ` with `((e + c)I − E) u(c) = c^q v` and `ψ = e_j/u(c)_j`
at an entry `j` of maximal modulus, so `F u(c) = (e + c) u(c)` and
`‖F − E‖ ≤ |c|^q ‖v‖/‖u(c)‖`. With `eigenvalues_of_index`, `|μ − e| ≍ ‖F − E‖^{1/q}`. -/
@[tmio T, powerlib_foundation] theorem exists_perturbation_of_index {E : Matrix ι ι ℂ} {e : ℂ}
    (hq : 0 < eigIndex E e) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ c : ℂ, 0 < ‖c‖ → ‖c‖ ≤ r → ∃ F : Matrix ι ι ℂ,
      ‖F - E‖ ≤ K * ‖c‖ ^ eigIndex E e ∧ e + c ∈ spectrum ℂ F := by
  dsimp only [eigIndex] at *
  set q := (minpoly ℂ E).rootMultiplicity e with hqdef
  obtain ⟨v, u, a, δ, ha0, hδ, hvn, hu⟩ := jordan_data hq
  rw [← hqdef] at hu
  refine ⟨δ / 2, ‖v‖ / a, by positivity, by positivity, fun c hc0 hcr => ?_⟩
  obtain ⟨hua, heq⟩ := hu c (by linarith)
  set w := u c with hw
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le ha0 hua
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : w = 0 := funext fun i => (IsEmpty.false i).elim
    rw [this, norm_zero] at hw0
    exact lt_irrefl _ hw0
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖) Finset.univ_nonempty
  have hwj : ‖w‖ = ‖w j‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ _))
      (norm_le_pi_norm w j)
  have hwj0 : w j ≠ 0 := norm_pos_iff.mp (hwj ▸ hw0)
  set x : ι → ℂ := c ^ q • v with hx
  set ψ : ι → ℂ := Pi.single j (w j)⁻¹ with hψ
  have hψw : ψ ⬝ᵥ w = 1 := by
    rw [hψ, single_dotProduct, inv_mul_cancel₀ hwj0]
  refine ⟨E + vecMulVec x ψ, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    have hrow : ∀ i, ∑ k, ‖vecMulVec x ψ i k‖₊ = ‖x i‖₊ * ‖w j‖₊⁻¹ := fun i => by
      rw [Finset.sum_eq_single j]
      · simp [vecMulVec_apply, hψ, nnnorm_inv]
      · intro k _ hk
        simp [vecMulVec_apply, hψ, hk]
      · simp
    have hnn : ‖vecMulVec x ψ‖₊ ≤ ‖x‖₊ * ‖w j‖₊⁻¹ := by
      rw [Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun i _ => ?_
      rw [hrow]
      exact mul_le_mul_of_nonneg_right (nnnorm_le_pi_nnnorm x i) (by positivity)
    have hn : ‖vecMulVec x ψ‖ ≤ ‖x‖ * ‖w j‖⁻¹ := by exact_mod_cast hnn
    calc ‖vecMulVec x ψ‖ ≤ ‖x‖ * ‖w j‖⁻¹ := hn
      _ = ‖c‖ ^ q * ‖v‖ / ‖w‖ := by rw [hx, norm_smul, norm_pow, ← hwj, div_eq_mul_inv]
      _ ≤ ‖c‖ ^ q * ‖v‖ / a := div_le_div_of_nonneg_left (by positivity) ha0 hua
      _ = ‖v‖ / a * ‖c‖ ^ q := by ring
  · have heig : (E + vecMulVec x ψ) *ᵥ w = (e + c) • w := by
      have h1 : E *ᵥ w = (e + c) • w - x := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at heq
        rw [← heq]; abel
      rw [Matrix.add_mulVec, h1, vecMulVec_mulVec, hψw, MulOpposite.op_one, one_smul,
        sub_add_cancel]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, norm_pos_iff.mp hw0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]

end powerlib.LinearAlgebra.Resolvent
