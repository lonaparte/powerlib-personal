import theorem.LTI.Discrete
import theorem.Linear.EigenMap
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Power-bounded matrices: `‖Aᵏ‖ ≤ C ρᵏ` exactly at semisimple eigenvalues of modulus `ρ`

For a square complex matrix `A` and `ρ > 0` the powers grow at most like `ρᵏ`,
`‖Aᵏ‖ ≤ C ρᵏ` for all `k`, exactly when every eigenvalue has modulus `≤ ρ` and every eigenvalue
`μ` of modulus `ρ` is **semisimple**, `ker (A − μ)² = ker (A − μ)` (index one; equivalently the
generalized eigenspace of `μ` is its eigenspace, `maxGenEigenspace_eq_eigenspace_iff`). For
`ρ = ρ(A)` this says when the spectral radius is attained as a rate: `‖Aᵏ‖ ≤ C ρ(A)ᵏ` holds
exactly at semisimple peripheral eigenvalues, and fails at a Jordan block (where
`Aᵏ v = μᵏ v + k μ^{k−1} w`).

* **Necessity** (`norm_le_of_norm_pow_le`, `sub_mulVec_eq_zero_of_norm_pow_le`). An eigenvector
  gives `‖μ‖ᵏ ≤ C ρᵏ`, so `‖μ‖ ≤ ρ`. For `‖μ‖ = ρ` and `(A − μ)² v = 0` put `w = (A − μ) v`:
  then `A w = μ w` and `μ Aᵏ v = μ^{k+1} v + k μᵏ w`, so `k ρᵏ ‖w‖ ≤ (C + 1) ρ^{k+1} ‖v‖` for
  all `k`, which forces `w = 0`.
* **Sufficiency** (`exists_bound_pow_mulVec`, `norm_pow_le_of_semisimple`). `ℂⁿ` is spanned by
  the generalized eigenspaces (Mathlib `Module.End.iSup_maxGenEigenspace_eq_top`), so it suffices
  to bound `‖Aᵏ x‖ ≤ C_x ρᵏ` for `(A − μ)ᵐ x = 0`, `x ≠ 0` (then `μ` is an eigenvalue,
  `mem_spectrum_of_pow_sub_mulVec_eq_zero`). For `‖μ‖ = ρ` semisimplicity gives `A x = μ x`
  (`sub_mulVec_eq_zero_of_pow`), so `‖Aᵏ x‖ = ρᵏ ‖x‖`. For `‖μ‖ < ρ`, by induction on `m`: with
  `y = (A − μ) x` and `‖Aᵏ y‖ ≤ C_y ρᵏ`, the norms `a_k = ‖Aᵏ x‖` satisfy
  `a_{k+1} ≤ ‖μ‖ a_k + C_y ρᵏ`, hence `a_k ≤ (‖x‖ + C_y/(ρ − ‖μ‖)) ρᵏ`
  (`le_mul_pow_of_le_mul_add`). The bounds of the unit vectors give the bound of the matrix
  (sup norm, `L∞` operator norm).

A real matrix has the same powers as its complexification, with the same norm
(`LTI.norm_map_algebraMap`), so the criterion reads on the complex eigenvalues of
`A.map (algebraMap ℝ ℂ)` (`exists_norm_pow_le_iff_real`). Semisimplicity of an eigenvalue `μ` is
not changed by a deflation: if `A`, `B` have a common eigenvector `v` (`A v = a v`, `B v = b v`)
and `A − B` maps into `span v`, then `μ ∉ {a, b}` is semisimple for `A` exactly when it is for
`B` (`semisimple_iff_of_sub_mem_span`); this transfers the criterion between a monodromy matrix
and the Jacobian of a Poincaré map (`theorem/Periodic/AndronovWittBoundaryRate.lean`).

Scope.
* Square matrices on `Fin n` over `ℂ` (and over `ℝ` through the complexification), the sup norm
  on vectors and the `L∞` operator norm on matrices (`Matrix.Norms.Operator`); any other norm
  changes only the constant `C`.
* `ρ > 0`. For `ρ = 0` the bound `‖Aᵏ‖ ≤ C 0ᵏ` (`k ≥ 1`) means `A = 0`, which is not the
  nilpotent case; no statement is made there.
* The constant is not explicit (it depends on the Jordan structure through the generalized
  eigenvectors of the unit vectors).
* Generic linear algebra; no dynamics in time, no model family.

Source: the classical characterization of power-bounded matrices (e.g. Horn and Johnson,
*Matrix Analysis*, 2nd ed., §5.6 (`ρ(A)ᵏ`-boundedness of powers through the Jordan form);
Ortega, *Numerical Analysis: A Second Course*, Ch. 3 (a matrix is power bounded iff `ρ(A) ≤ 1`
and the eigenvalues of modulus one are semisimple)); the open item of
`theorem/Periodic/AndronovWittRate.lean` (Scope: "The rate `−log ρ/T` itself is not decided here
(one expects it to be attained when the eigenvalues of modulus `ρ` are semisimple and to fail at
a Jordan block; neither is proved)"); the correction of `theorem/Numerics/StabilityRegion.lean`
(bounded trajectories need the eigenvalues on the unit circle to be semisimple).

Results.
* `le_mul_pow_of_le_mul_add` — the scalar recursion `a_{k+1} ≤ r a_k + c ρᵏ`, `0 ≤ r < ρ`.
* `mem_spectrum_of_pow_sub_mulVec_eq_zero`, `sub_mulVec_eq_zero_of_pow`,
  `maxGenEigenspace_eq_eigenspace_iff` — generalized eigenvectors and index one.
* `exists_bound_pow_mulVec`, `norm_pow_le_of_semisimple` — sufficiency.
* `norm_le_of_norm_pow_le`, `sub_mulVec_eq_zero_of_norm_pow_le` — necessity.
* **The theorem** `exists_norm_pow_le_iff` (complex), `exists_norm_pow_le_iff_real` (real).
* `semisimple_of_sub_mem_span`, `semisimple_iff_of_sub_mem_span` — invariance under a deflation.

Corrections.
None: the general form of the boundary case that `theorem/Numerics/StabilityRegion.lean` proves
for diagonalizable matrices only.
-/

noncomputable section
namespace powerlib.LTI

open Matrix Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-! ## A scalar recursion -/

/-- **A geometric recursion with a slower forcing.** If `a_{k+1} ≤ r a_k + c ρᵏ` with
`0 ≤ r < ρ`, `c ≥ 0`, `a_0 ≥ 0`, then `a_k ≤ (a_0 + c/(ρ − r)) ρᵏ` for every `k`. -/
@[tmio T, powerlib_foundation] theorem le_mul_pow_of_le_mul_add {a : ℕ → ℝ} {r c ρ : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hc : 0 ≤ c) (ha0 : 0 ≤ a 0)
    (ha : ∀ k, a (k + 1) ≤ r * a k + c * ρ ^ k) (k : ℕ) :
    a k ≤ (a 0 + c / (ρ - r)) * ρ ^ k := by
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hd : 0 < ρ - r := sub_pos.2 hrρ
  have hq : 0 ≤ c / (ρ - r) := div_nonneg hc hd.le
  set D := a 0 + c / (ρ - r) with hD
  have hkey : r * D + c ≤ ρ * D := by
    have h1 : (ρ - r) * (c / (ρ - r)) = c := by field_simp
    have h2 : 0 ≤ (ρ - r) * a 0 := mul_nonneg hd.le ha0
    nlinarith
  induction k with
  | zero => rw [pow_zero, mul_one]; linarith
  | succ k ih =>
    have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ.le k
    calc a (k + 1) ≤ r * a k + c * ρ ^ k := ha k
      _ ≤ r * (D * ρ ^ k) + c * ρ ^ k := by
          have := mul_le_mul_of_nonneg_left ih hr
          linarith
      _ = (r * D + c) * ρ ^ k := by ring
      _ ≤ (ρ * D) * ρ ^ k := mul_le_mul_of_nonneg_right hkey hρk
      _ = D * ρ ^ (k + 1) := by ring

/-! ## Generalized eigenvectors and index one -/

/-- **A nonzero generalized eigenvector makes `μ` an eigenvalue.** If `(A − μ)ᵐ x = 0` for some
`m` and `x ≠ 0`, then `μ ∈ σ(A)`. -/
@[tmio T, powerlib_foundation] theorem mem_spectrum_of_pow_sub_mulVec_eq_zero
    {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {m : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0)
    (hm : (A - μ • 1) ^ m *ᵥ x = 0) : μ ∈ spectrum ℂ A := by
  induction m generalizing x with
  | zero => rw [pow_zero, Matrix.one_mulVec] at hm; exact absurd hm hx
  | succ m ih =>
    by_cases h : (A - μ • 1) *ᵥ x = 0
    · refine mem_spectrum_iff_exists_eigvec.2 ⟨x, hx, ?_⟩
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    · exact ih h (by rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hm)

/-- **Index one.** If `ker (A − μ)² = ker (A − μ)`, then `ker (A − μ)ᵐ = ker (A − μ)` for every
`m ≥ 1`. -/
@[tmio T, powerlib_foundation] theorem sub_mulVec_eq_zero_of_pow {A : Matrix (Fin n) (Fin n) ℂ}
    {μ : ℂ} (hss : ∀ v : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ v = 0 → (A - μ • 1) *ᵥ v = 0)
    {m : ℕ} (hm : 0 < m) {v : Fin n → ℂ} (hv : (A - μ • 1) ^ m *ᵥ v = 0) :
    (A - μ • 1) *ᵥ v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction m generalizing v with
  | zero => simpa using hv
  | succ m ih =>
    apply ih
    have h2 : (A - μ • 1) ^ 2 *ᵥ ((A - μ • 1) ^ m *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_add]
      rw [show 2 + m = m + 1 + 1 by omega]; exact hv
    have h1 := hss _ h2
    rwa [Matrix.mulVec_mulVec, ← pow_succ'] at h1

/-- **Index one is the equality of the generalized eigenspace and the eigenspace.** -/
@[tmio T, powerlib_foundation] theorem maxGenEigenspace_eq_eigenspace_iff
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (∀ v : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ v = 0 → (A - μ • 1) *ᵥ v = 0) ↔
      Module.End.maxGenEigenspace (Matrix.toLin' A : Module.End ℂ (Fin n → ℂ)) μ =
        Module.End.eigenspace (Matrix.toLin' A : Module.End ℂ (Fin n → ℂ)) μ := by
  have hpow : ∀ (k : ℕ) (v : Fin n → ℂ),
      ((Matrix.toLin' A - μ • 1) ^ k) v = (A - μ • 1) ^ k *ᵥ v := fun k v => by
    have h : Matrix.toLin' A - μ • (1 : Module.End ℂ (Fin n → ℂ)) =
        Matrix.toLinAlgEquiv' (A - μ • 1) := by
      rw [map_sub, map_smul, map_one]; rfl
    rw [h, ← map_pow]; rfl
  constructor
  · intro hss
    refine le_antisymm (fun v hv => ?_) Module.End.eigenspace_le_maxGenEigenspace
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
    rw [hpow] at hk
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, Matrix.one_mulVec] at hk; rw [hk]; simp
    · have h := sub_mulVec_eq_zero_of_pow hss hk0 hk
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  · intro hE v hv
    have hmem : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' A : Module.End ℂ (Fin n → ℂ)) μ :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by rw [hpow]; exact hv⟩
    rw [hE, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hmem
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmem, sub_self]

/-! ## Sufficiency -/

/-- The powers on one generalized eigenvector, for an eigenvalue strictly inside the disk of
radius `ρ`: `(A − μ)ᵐ x = 0`, `‖μ‖ < ρ` give `‖Aᵏ x‖ ≤ C ρᵏ`. -/
@[tmio T, powerlib_foundation] private theorem exists_bound_of_lt {A : Matrix (Fin n) (Fin n) ℂ}
    {μ : ℂ} {ρ : ℝ} (hμ : ‖μ‖ < ρ) (m : ℕ) {x : Fin n → ℂ} (hx : (A - μ • 1) ^ m *ᵥ x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ‖A ^ k *ᵥ x‖ ≤ C * ρ ^ k := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec] at hx
    exact ⟨0, le_rfl, fun k => by simp [hx]⟩
  | succ m ih =>
    set y := (A - μ • 1) *ᵥ x with hy
    obtain ⟨Cy, hCy0, hCy⟩ := ih (x := y) (by rw [hy, Matrix.mulVec_mulVec, ← pow_succ]; exact hx)
    have hAx : A *ᵥ x = μ • x + y := by
      rw [hy, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
    have hrec : ∀ k : ℕ, ‖A ^ (k + 1) *ᵥ x‖ ≤ ‖μ‖ * ‖A ^ k *ᵥ x‖ + Cy * ρ ^ k := fun k => by
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_add, Matrix.mulVec_smul]
      calc ‖μ • (A ^ k *ᵥ x) + A ^ k *ᵥ y‖ ≤ ‖μ • (A ^ k *ᵥ x)‖ + ‖A ^ k *ᵥ y‖ := norm_add_le _ _
        _ ≤ ‖μ‖ * ‖A ^ k *ᵥ x‖ + Cy * ρ ^ k := by rw [norm_smul]; linarith [hCy k]
    have h := le_mul_pow_of_le_mul_add (a := fun k => ‖A ^ k *ᵥ x‖) (norm_nonneg μ) hμ hCy0
      (norm_nonneg _) hrec
    refine ⟨‖A ^ 0 *ᵥ x‖ + Cy / (ρ - ‖μ‖), ?_, h⟩
    have : 0 < ρ - ‖μ‖ := sub_pos.2 hμ
    positivity

/-- **Every vector grows at most like `ρᵏ`.** If every eigenvalue of `A` has modulus `≤ ρ`
and those of modulus `ρ` are semisimple, then for every `x` there is `C` with `‖Aᵏ x‖ ≤ C ρᵏ`
for all `k`. -/
@[tmio T, powerlib_foundation] theorem exists_bound_pow_mulVec {A : Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ} (hle : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ ρ)
    (hss : ∀ μ ∈ spectrum ℂ A, ‖μ‖ = ρ →
      ∀ v : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ v = 0 → (A - μ • 1) *ᵥ v = 0)
    (x : Fin n → ℂ) : ∃ C, ∀ k : ℕ, ‖A ^ k *ᵥ x‖ ≤ C * ρ ^ k := by
  have hpow : ∀ (μ : ℂ) (k : ℕ) (v : Fin n → ℂ),
      ((Matrix.toLin' A - μ • 1) ^ k) v = (A - μ • 1) ^ k *ᵥ v := fun μ k v => by
    have h : Matrix.toLin' A - μ • (1 : Module.End ℂ (Fin n → ℂ)) =
        Matrix.toLinAlgEquiv' (A - μ • 1) := by
      rw [map_sub, map_smul, map_one]; rfl
    rw [h, ← map_pow]; rfl
  have htop : x ∈ ⨆ μ,
      Module.End.maxGenEigenspace (Matrix.toLin' A : Module.End ℂ (Fin n → ℂ)) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => ∃ C, ∀ k : ℕ, ‖A ^ k *ᵥ x‖ ≤ C * ρ ^ k)
    htop (fun μ x hx => ?_) ⟨0, fun k => by simp⟩ (fun x y ⟨Cx, hx⟩ ⟨Cy, hy⟩ => ⟨Cx + Cy,
      fun k => by
        rw [Matrix.mulVec_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hx k) (hy k))⟩)
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
  rw [hpow] at hm
  by_cases hx0 : x = 0
  · exact ⟨0, fun k => by simp [hx0]⟩
  have hμ := mem_spectrum_of_pow_sub_mulVec_eq_zero hx0 hm
  rcases (hle μ hμ).lt_or_eq with hlt | heq
  · obtain ⟨C, -, hC⟩ := exists_bound_of_lt hlt m hm
    exact ⟨C, hC⟩
  · have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [pow_zero, Matrix.one_mulVec] at hm; exact absurd hm hx0
      · exact h
    have h1 := sub_mulVec_eq_zero_of_pow (hss μ hμ heq) hm0 hm
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    refine ⟨‖x‖, fun k => ?_⟩
    rw [Linear.mulVec_pow_of_eigen h1, norm_smul, norm_pow, heq, mul_comm]

/-- **Sufficiency: semisimple peripheral eigenvalues give `‖Aᵏ‖ ≤ C ρᵏ`.** If every eigenvalue of
the complex matrix `A` has modulus `≤ ρ`, `ρ > 0`, and every eigenvalue `μ` of modulus `ρ` is
semisimple (`ker (A − μ)² = ker (A − μ)`), then `‖Aᵏ‖ ≤ C ρᵏ` for some `C` and all `k`. -/
@[tmio T, powerlib_foundation] theorem norm_pow_le_of_semisimple {A : Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hle : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ ρ)
    (hss : ∀ μ ∈ spectrum ℂ A, ‖μ‖ = ρ →
      ∀ v : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ v = 0 → (A - μ • 1) *ᵥ v = 0) :
    ∃ C, ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k := by
  choose C hC using fun j : Fin n => exists_bound_pow_mulVec hle hss (Pi.single j 1)
  refine ⟨∑ j, max (C j) 0, fun k => ?_⟩
  have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ.le k
  have hrhs : 0 ≤ (∑ j, max (C j) 0) * ρ ^ k :=
    mul_nonneg (Finset.sum_nonneg fun j _ => le_max_right _ _) hρk
  rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal _ hrhs, NNReal.coe_le_coe,
    Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hrhs, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coe_nnnorm]
  have hij : (A ^ k) i j = (A ^ k *ᵥ Pi.single j 1) i := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [hij]
  calc ‖(A ^ k *ᵥ Pi.single j 1) i‖ ≤ ‖A ^ k *ᵥ Pi.single j 1‖ := norm_le_pi_norm _ i
    _ ≤ C j * ρ ^ k := hC j k
    _ ≤ max (C j) 0 * ρ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) hρk

/-! ## Necessity -/

/-- **Necessity of the spectral bound.** If `‖Aᵏ‖ ≤ C ρᵏ` for all `k`, `ρ > 0`, every eigenvalue
of `A` has modulus `≤ ρ`. -/
@[tmio T, powerlib_foundation] theorem norm_le_of_norm_pow_le {A : Matrix (Fin n) (Fin n) ℂ}
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k) :
    ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ ρ := by
  intro μ hμ
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_eigvec.1 hμ
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hk : ∀ k : ℕ, (‖μ‖ / ρ) ^ k ≤ C := fun k => by
    have h1 : ‖μ‖ ^ k * ‖v‖ ≤ C * ρ ^ k * ‖v‖ := by
      calc ‖μ‖ ^ k * ‖v‖ = ‖A ^ k *ᵥ v‖ := by
            rw [Linear.mulVec_pow_of_eigen hAv, norm_smul, norm_pow]
        _ ≤ ‖A ^ k‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ C * ρ ^ k * ‖v‖ := mul_le_mul_of_nonneg_right (hC k) hv0.le
    have h2 : ‖μ‖ ^ k ≤ C * ρ ^ k := le_of_mul_le_mul_right h1 hv0
    rw [div_pow, div_le_iff₀ (pow_pos hρ k)]
    exact h2
  by_contra hlt
  push Not at hlt
  have hr : 1 < ‖μ‖ / ρ := by rw [lt_div_iff₀ hρ, one_mul]; exact hlt
  obtain ⟨k, hk'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop C).exists
  exact absurd (hk k) (not_le.2 hk')

/-- **Necessity of semisimplicity.** If `‖Aᵏ‖ ≤ C ρᵏ` for all `k`, `ρ > 0`, then every `μ` of
modulus `ρ` has `ker (A − μ)² = ker (A − μ)`: for `w = (A − μ) v` with `(A − μ)² v = 0`,
`μ Aᵏ v = μ^{k+1} v + k μᵏ w`, so `k ‖w‖ ≤ ρ (C + 1) ‖v‖` for all `k`. -/
@[tmio T, powerlib_foundation] theorem sub_mulVec_eq_zero_of_norm_pow_le
    {A : Matrix (Fin n) (Fin n) ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hC : ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k)
    {μ : ℂ} (hμ : ‖μ‖ = ρ) {v : Fin n → ℂ} (hv : (A - μ • 1) ^ 2 *ᵥ v = 0) :
    (A - μ • 1) *ᵥ v = 0 := by
  set w := (A - μ • 1) *ᵥ v with hw
  have hAw : A *ᵥ w = μ • w := by
    have h : (A - μ • 1) *ᵥ w = 0 := by rw [hw, Matrix.mulVec_mulVec, ← sq]; exact hv
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  have hAv : A *ᵥ v = μ • v + w := by
    rw [hw, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
  have hk : ∀ k : ℕ, μ • (A ^ k *ᵥ v) = μ ^ (k + 1) • v + ((k : ℂ) * μ ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ih, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hAv, hAw, smul_add]
      simp only [smul_smul]
      rw [add_assoc, ← add_smul]
      congr 2
      push_cast; ring
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0)
    rwa [pow_zero, mul_one] at h
  have hbound : ∀ k : ℕ, (k : ℝ) * ‖w‖ ≤ ρ * (C + 1) * ‖v‖ := fun k => by
    have h1 : ‖((k : ℂ) * μ ^ k) • w‖ ≤ ‖μ • (A ^ k *ᵥ v)‖ + ‖μ ^ (k + 1) • v‖ := by
      have e : ((k : ℂ) * μ ^ k) • w = μ • (A ^ k *ᵥ v) - μ ^ (k + 1) • v := by
        rw [hk k]; abel
      rw [e]; exact norm_sub_le _ _
    have h2 : ‖μ • (A ^ k *ᵥ v)‖ ≤ ρ * (C * ρ ^ k * ‖v‖) := by
      rw [norm_smul, hμ]
      exact mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) hρ.le
    have e1 : ‖((k : ℂ) * μ ^ k) • w‖ = k * ρ ^ k * ‖w‖ := by
      rw [norm_smul, norm_mul, norm_pow, hμ, Complex.norm_natCast]
    have e2 : ‖μ ^ (k + 1) • v‖ = ρ ^ (k + 1) * ‖v‖ := by rw [norm_smul, norm_pow, hμ]
    rw [e1, e2] at h1
    have hρk : 0 < ρ ^ k := pow_pos hρ k
    have h3 : ρ ^ k * ((k : ℝ) * ‖w‖) ≤ ρ ^ k * (ρ * (C + 1) * ‖v‖) := by
      have : ρ ^ (k + 1) = ρ * ρ ^ k := by ring
      rw [this] at h1
      nlinarith
    exact le_of_mul_le_mul_left h3 hρk
  by_contra hne
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hne
  obtain ⟨k, hk'⟩ := exists_nat_gt (ρ * (C + 1) * ‖v‖ / ‖w‖)
  rw [div_lt_iff₀ hw0] at hk'
  linarith [hbound k]

/-! ## The criterion -/

/-- **Power boundedness at the rate `ρ`.** For a complex square matrix `A` and `ρ > 0`:
`‖Aᵏ‖ ≤ C ρᵏ` for some `C` and all `k` exactly when every eigenvalue has modulus `≤ ρ` and every
eigenvalue of modulus `ρ` is semisimple (`ker (A − μ)² = ker (A − μ)`). -/
@[tmio T, powerlib_foundation] theorem exists_norm_pow_le_iff (A : Matrix (Fin n) (Fin n) ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ C, ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k) ↔
      (∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ ρ) ∧ ∀ μ ∈ spectrum ℂ A, ‖μ‖ = ρ →
        ∀ v : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ v = 0 → (A - μ • 1) *ᵥ v = 0 := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨norm_le_of_norm_pow_le hρ hC, fun μ _ hμ v hv =>
      sub_mulVec_eq_zero_of_norm_pow_le hρ hC hμ hv⟩
  · rintro ⟨hle, hss⟩
    exact norm_pow_le_of_semisimple hρ hle hss

/-- **Power boundedness of a real matrix.** For a real square matrix `A` and `ρ > 0`:
`‖Aᵏ‖ ≤ C ρᵏ` for all `k` exactly when every complex eigenvalue (of `A_ℂ = A.map (algebraMap ℝ ℂ)`)
has modulus `≤ ρ` and every eigenvalue `μ` of modulus `ρ` has `ker (A_ℂ − μ)² = ker (A_ℂ − μ)`. -/
@[tmio T, powerlib_foundation] theorem exists_norm_pow_le_iff_real (A : Matrix (Fin n) (Fin n) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ C, ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k) ↔
      (∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ ρ) ∧
        ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ = ρ → ∀ v : Fin n → ℂ,
          (A.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
            (A.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  have hmap : ∀ k : ℕ, ‖(A.map (algebraMap ℝ ℂ)) ^ k‖ = ‖A ^ k‖ := fun k => by
    have h := map_pow ((algebraMap ℝ ℂ).mapMatrix (m := Fin n)) A k
    rw [← norm_map_algebraMap (A ^ k)]
    simp only [RingHom.mapMatrix_apply] at h
    rw [h]
  rw [← exists_norm_pow_le_iff _ hρ]
  simp only [hmap]

/-! ## Invariance under a deflation -/

/-- **Semisimplicity passes through a rank-one change along a common eigenvector.** Let
`A v = a v`, `B v = b v`, let `A x − B x ∈ span v` for every `x`, and `μ ∉ {a, b}`. If `μ` is
semisimple for `A` (`ker (A − μ)² = ker (A − μ)`), it is semisimple for `B`. -/
@[tmio T, powerlib_foundation] theorem semisimple_of_sub_mem_span
    {A B : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ} {a b μ : ℂ} (hAv : A *ᵥ v = a • v)
    (hBv : B *ᵥ v = b • v) (hAB : ∀ x, ∃ c : ℂ, A *ᵥ x - B *ᵥ x = c • v) (ha : μ ≠ a)
    (hb : μ ≠ b) (hA : ∀ x : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ x = 0 → (A - μ • 1) *ᵥ x = 0)
    (x : Fin n → ℂ) (hx : (B - μ • 1) ^ 2 *ᵥ x = 0) : (B - μ • 1) *ᵥ x = 0 := by
  have hN : ∀ (C : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ),
      (C - μ • 1) *ᵥ y = C *ᵥ y - μ • y := fun C y => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsq : ∀ (C : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ),
      (C - μ • 1) ^ 2 *ᵥ y = (C - μ • 1) *ᵥ ((C - μ • 1) *ᵥ y) := fun C y => by
    rw [Matrix.mulVec_mulVec, sq]
  have hNAv : (A - μ • 1) *ᵥ v = (a - μ) • v := by rw [hN, hAv, sub_smul]
  have hNBv : (B - μ • 1) *ᵥ v = (b - μ) • v := by rw [hN, hBv, sub_smul]
  have hdiff : ∀ y, ∃ c : ℂ, (A - μ • 1) *ᵥ y = (B - μ • 1) *ᵥ y + c • v := fun y => by
    obtain ⟨c, hc⟩ := hAB y
    exact ⟨c, by rw [hN, hN, ← hc]; abel⟩
  obtain ⟨c₁, hc₁⟩ := hdiff x
  obtain ⟨c₂, hc₂⟩ := hdiff ((B - μ • 1) *ᵥ x)
  set γ := c₂ + c₁ * (a - μ) with hγ
  have hA2 : (A - μ • 1) ^ 2 *ᵥ x = γ • v := by
    rw [hsq, hc₁, Matrix.mulVec_add, Matrix.mulVec_smul, hNAv, hc₂, ← hsq, hx, zero_add,
      smul_smul, hγ, add_smul]
  have hsa : a - μ ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  set y := x - (γ / (a - μ) ^ 2) • v with hy
  have hy2 : (A - μ • 1) ^ 2 *ᵥ y = 0 := by
    rw [hy, Matrix.mulVec_sub, hA2, Matrix.mulVec_smul, hsq, hNAv, Matrix.mulVec_smul, hNAv,
      smul_smul, smul_smul, sub_eq_zero]
    congr 1
    field_simp
  have hAy := hA y hy2
  have hAx : (A - μ • 1) *ᵥ x = (γ / (a - μ)) • v := by
    rw [hy, Matrix.mulVec_sub, Matrix.mulVec_smul, hNAv, smul_smul, sub_eq_zero] at hAy
    rw [hAy]
    congr 1
    field_simp
  have hBx : (B - μ • 1) *ᵥ x = (γ / (a - μ) - c₁) • v := by
    rw [sub_smul, ← hAx, hc₁]; abel
  rw [hsq, hBx, Matrix.mulVec_smul, hNBv, smul_smul] at hx
  rw [hBx]
  rcases smul_eq_zero.1 hx with h | h
  · have hsb : b - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    rw [(mul_eq_zero.1 h).resolve_right hsb, zero_smul]
  · rw [h, smul_zero]

/-- **Semisimplicity is invariant under a deflation.** If `A`, `B` have the common eigenvector
`v` (`A v = a v`, `B v = b v`), `A x − B x ∈ span v` for every `x`, and `μ ∉ {a, b}`, then `μ` is
semisimple for `A` exactly when it is for `B`. -/
@[tmio T, powerlib_foundation] theorem semisimple_iff_of_sub_mem_span
    {A B : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ} {a b μ : ℂ} (hAv : A *ᵥ v = a • v)
    (hBv : B *ᵥ v = b • v) (hAB : ∀ x, ∃ c : ℂ, A *ᵥ x - B *ᵥ x = c • v) (ha : μ ≠ a)
    (hb : μ ≠ b) :
    (∀ x : Fin n → ℂ, (A - μ • 1) ^ 2 *ᵥ x = 0 → (A - μ • 1) *ᵥ x = 0) ↔
      ∀ x : Fin n → ℂ, (B - μ • 1) ^ 2 *ᵥ x = 0 → (B - μ • 1) *ᵥ x = 0 := by
  refine ⟨fun hA => semisimple_of_sub_mem_span hAv hBv hAB ha hb hA, fun hB =>
    semisimple_of_sub_mem_span hBv hAv (fun x => ?_) hb ha hB⟩
  obtain ⟨c, hc⟩ := hAB x
  exact ⟨-c, by rw [neg_smul, ← hc]; abel⟩

end powerlib.LTI
