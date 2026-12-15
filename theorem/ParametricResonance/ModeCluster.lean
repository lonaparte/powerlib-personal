import theorem.ParametricResonance.NetworkOscillator
import theorem.LTI.Discrete
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Mode clusters: the block slow flow of repeated eigenvalues (Proposition `prop:cluster`)

The sum-type slow flow of two clusters of repeated modes is the block matrix
`M = [[(−σ_l − jΔ/2) I, (ε/2) G_lm], [(ε/2) Ḡ_ml, (−σ_m + jΔ/2) I]]`. Its eigenvalues are given by
the eigenvalues `κ` of the cluster matrix `𝒦 = G_lm Ḡ_ml` through the scalar equation of the
`2 × 2` slow flow, with the exceptional values `−σ_l − jΔ/2`, `−σ_m + jΔ/2` as the excess
multiplicity when the clusters have different sizes. For the paper's modes `𝒦` is positive
semidefinite and the widest tongue has slope `‖Q‖₂/(2√(Ω_lΩ_m))`.

Model boundary.
* Generic cluster: finite index types `a` (the `k_l` modes of `λ_l`) and `b` (the `k_m` modes of
  `λ_m`), arbitrary complex `G₁ = G_lm : Matrix a b ℂ` and `G₂ : Matrix b a ℂ`, where `G₂` is the
  block `Ḡ_ml` of `M` (entry `(j, i)` is `conj g_{m_j l_i}`); `clusterMatrix σl σm Δ ε G₁ G₂` is
  `M` and `𝒦 = G₁ G₂`. No relation between `G₁` and `G₂` is assumed in the eigenvalue
  characterization; real `σ_l`, `σ_m`, `Δ`, `ε`. An eigenvalue is a `μ` with a nonzero eigenvector
  (equivalently a root of the characteristic polynomial, `LTI.mem_spectrum_iff_exists_eigvec`).
* Paper corollary: the rows of `V_l : Matrix a n ℂ`, `V_m : Matrix b n ℂ` are the unit vectors
  `v` of the modes `R = [V; jΩ V]`, built row by row with `NetworkOscillator.modeVec`; the left
  rows are `Krein.kreinLeft`, `A₁ = NetworkOscillator.modMatrix P` with complex symmetric `P`
  (`Pᵀ = P`, the (H2) generalization), so every entry of `G_lm` is the coefficient
  `NetworkOscillator.pump_modeVec`. Orthonormality of the rows (which makes `L_lᴴ R_l = I`,
  `NetworkOscillator.kreinLeft_modeVec`) is not needed for the identities. The tongue statements
  are undamped (`σ_l = σ_m = 0`) along `Δ = s ε`, `ε ≠ 0`, `Ω_l, Ω_m > 0`.
* The derivation of the block slow flow from the periodic system and the Floquet-level
  statements for clusters of any dimension are in `KreinGroupsDamped`:
  `network_cluster_class` (the class block of the two clusters is `T(M + jφ)`),
  `paper_cluster_unstable`, `paper_cluster_stable` (damped), `paper_cluster_elliptic`
  (undamped, simple imaginary spectrum of `M`) and `paper_cluster_tongue` (`|s| < a_lm` ⇒
  Floquet unstable). Not formalized here: the Remark (non-exact clusters with `Λ_l − Λ_m` kept
  in `M`, exceptional points and Puiseux expansions), which is commentary without a statement.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §6 Proposition
`prop:cluster` with its proof, the corollary (paper (83)–(84)) and the Remark; table `tab:concl`
row "重特征值使舌变宽". It restates Chikmagalur & Bamieh, arXiv:2406.11117v1, Appendix B
(repeated eigenvalues, eqs. (83)–(84)).

Results.
* Definition: `clusterMatrix` (`M`).
* Proposition `prop:cluster`: `charpoly_clusterMatrix` (Schur complement:
  `p_M(μ) = (μ + σ_m − jΔ/2)^{k_m − k_l} p_{(ε²/4)𝒦}((μ + σ_l + jΔ/2)(μ + σ_m − jΔ/2))` for
  `k_l ≤ k_m`, and the mirror form with `Ḡ_ml G_lm` and `(μ + σ_l + jΔ/2)^{k_l − k_m}` for
  `k_m ≤ k_l`); `eigen_of_cluster` (forward: `𝒦 x = κ x`, `x ≠ 0`, `(μ + σ_l + jΔ/2)(μ + σ_m −
  jΔ/2) = ε²κ/4` and `μ ≠ −σ_m + jΔ/2` give the eigenvector `[x; (ε/2) Ḡ_ml x/(μ + σ_m − jΔ/2)]`
  of the source's proof); `eigen_cluster_cases` (converse: every eigenvalue of `M` is such a root
  for an eigenvalue `κ` of `𝒦`, or `−σ_l − jΔ/2`, or `−σ_m + jΔ/2`); `cluster_unstable_iff` (for
  `σ_l, σ_m ≥ 0` the tongue of `M` is the union of the scalar tongues of the `κ`);
  `cluster_excess_counterexample`.
* Corollary (paper (83)–(84)): `eig_smul_mul_conjTranspose` (`c Q Qᴴ ⪰ 0` for `c ≥ 0`, its
  eigenvalues are real in `[0, c ‖Q‖₂²]` and `c ‖Q‖₂²` is one of them); `cluster_tongue_psd`
  (`𝒦 = c Q Qᴴ`: the undamped cluster flow is unstable iff `|Δ| < |ε| √c ‖Q‖₂`); `cluster_entry`
  (`Q_ij = v_{l,i}ᴴ P v̄_{m,j}`, the single-mode `g_lm` of `pump_modeVec` up to `j/(2Ω_l)`);
  `cluster_paper` (`G_lm = (j/(2Ω_l)) Q`, `Ḡ_ml = (−j/(2Ω_m)) Qᴴ` with `Q = V_lᴴ P V̄_m`, hence
  `𝒦 = QQᴴ/(4Ω_lΩ_m)`); `cluster_tongue_paper` (along `Δ = s ε` unstable iff
  `|s| < a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))`); `norm_cluster_eq` (`‖V_m* P V_l‖₂ = ‖Q‖₂` for real `V_m`
  and Hermitian `P`); `cluster_norm_counterexample`; `norm_vecMulVec` (`‖x yᵀ‖₂ = ‖x‖ ‖y‖`, the
  rank-one cluster matrices of a single modulated edge); `norm_mul_conjTranspose`
  (`‖Q Qᴴ‖₂ = ‖Q‖₂²`).
* `𝒦 ⪰ 0` is `(eig_smul_mul_conjTranspose _ Q).1` with `c = 1/(4Ω_lΩ_m)`; its largest eigenvalue
  `‖Q‖₂²/(4Ω_lΩ_m)` is the third part.

Corrections.
* "其余为 `−σ_l − jΔ/2` 或 `−σ_m + jΔ/2`" is the excess multiplicity `|k_l − k_m|`
  (`charpoly_clusterMatrix`): `M` has `k_l + k_m` eigenvalues, while the `k_l` eigenvalues of
  `𝒦` give `2k_l` roots. The forward statement "every root is an eigenvalue" needs
  `μ ≠ −σ_m + jΔ/2` (the proof divides by `μ + σ_m − jΔ/2`): `cluster_excess_counterexample`
  (`k_l = 2`, `k_m = 1`, `σ_l = 1`, `σ_m = Δ = 0`, `ε = 2`) has `𝒦 x = 0 · x` and the root
  `μ = 0 = −σ_m + jΔ/2` of the scalar equation, but `0` is not an eigenvalue of `M`.
  "舌是各 `κ_i` 对应标量舌的并" holds exactly for `σ_l, σ_m ≥ 0` (`cluster_unstable_iff`).
* Conjugations of (83)–(84): the source's `Q = V_lᴴ P V̄_m`, `𝒦 = QQᴴ/(4Ω_lΩ_m)` and the largest
  eigenvalue `‖Q‖₂²/(4Ω_lΩ_m)` are correct (`cluster_paper`, for complex symmetric `P` and complex
  unit rows). The slope `a_lm = ‖V_m* P V_l‖₂/(2√(Ω_lΩ_m))` equals `‖Q‖₂/(2√(Ω_lΩ_m))` for real
  `V_m` and Hermitian `P` (`norm_cluster_eq`), the paper's real orthonormal bases, but not for
  complex bases in general: `cluster_norm_counterexample` (`v_l = v_m = (1, j)/√2`, `P = I`) has
  `Q = 0`, so no tongue, while `V_m* P V_l = 1`. In general `‖Q‖₂ = ‖V_mᵀ P̄ V_l‖₂`
  (`l2_opNorm_conjTranspose`); the ring closed forms of the paper's §IV are computed from `Q`.

Family and connection conclusions.
* No model family and no connection: linear algebra of a block slow flow (foundation). The ring
  clusters of the paper's §IV are in `theorem/ParametricResonance/IdenticalNetwork.lean`.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModeCluster

open Matrix Complex ComplexConjugate Polynomial
open Combination (charFun)

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Proposition `prop:cluster`: the block slow flow of two clusters,
`M = [[(−σ_l − jΔ/2) I, (ε/2) G₁], [(ε/2) G₂, (−σ_m + jΔ/2) I]]` with `G₁ = G_lm`, `G₂ = Ḡ_ml`. -/
def clusterMatrix (σl σm Δ ε : ℝ) (G₁ : Matrix a b ℂ) (G₂ : Matrix b a ℂ) :
    Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  fromBlocks ((-(σl : ℂ) - Δ * I / 2) • 1) (((ε : ℂ) / 2) • G₁) (((ε : ℂ) / 2) • G₂)
    ((-(σm : ℂ) + Δ * I / 2) • 1)

/-- The two Schur complements of `μ I − M`, written without division. -/
@[tmio T, powerlib_foundation] private theorem det_cluster (σl σm Δ ε : ℝ) (G₁ : Matrix a b ℂ)
    (G₂ : Matrix b a ℂ) (μ : ℂ) :
    (μ + σm - Δ * I / 2) ^ Fintype.card a *
        (scalar (a ⊕ b) μ - clusterMatrix σl σm Δ ε G₁ G₂).det =
      (μ + σm - Δ * I / 2) ^ Fintype.card b *
        (scalar a ((μ + σl + Δ * I / 2) * (μ + σm - Δ * I / 2)) -
          ((ε ^ 2 / 4 : ℝ) : ℂ) • (G₁ * G₂)).det ∧
    (μ + σl + Δ * I / 2) ^ Fintype.card b *
        (scalar (a ⊕ b) μ - clusterMatrix σl σm Δ ε G₁ G₂).det =
      (μ + σl + Δ * I / 2) ^ Fintype.card a *
        (scalar b ((μ + σl + Δ * I / 2) * (μ + σm - Δ * I / 2)) -
          ((ε ^ 2 / 4 : ℝ) : ℂ) • (G₂ * G₁)).det := by
  set α := μ + σl + Δ * I / 2
  set β := μ + σm - Δ * I / 2
  set c : ℂ := (ε : ℂ) / 2
  have hc : ((ε ^ 2 / 4 : ℝ) : ℂ) = c * c := by simp only [c]; push_cast; ring
  have hN : scalar (a ⊕ b) μ - clusterMatrix σl σm Δ ε G₁ G₂ =
      fromBlocks (α • 1) (-(c • G₁)) (-(c • G₂)) (β • 1) := by
    ext (i | i) (j | j) <;>
      simp only [clusterMatrix, scalar_apply, Matrix.sub_apply, diagonal_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.smul_apply, one_apply, Matrix.neg_apply, smul_eq_mul, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ite_false, α, β, c] <;>
      (try split_ifs) <;> ring
  refine ⟨?_, ?_⟩
  · have hT : (fromBlocks (α • 1) (-(c • G₁)) (-(c • G₂)) (β • 1)) *
        fromBlocks (β • (1 : Matrix a a ℂ)) 0 (c • G₂) 1 =
        fromBlocks (scalar a (α * β) - ((ε ^ 2 / 4 : ℝ) : ℂ) • (G₁ * G₂)) (-(c • G₁)) 0
          (β • 1) := by
      rw [fromBlocks_multiply, hc]
      congr 1
      · simp [smul_smul, scalar_apply, smul_one_eq_diagonal, sub_eq_add_neg]
      · simp
      · simp [smul_smul, mul_comm]
      · simp
    have := congrArg det hT
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one,
      det_one, mul_one, mul_one, mul_one] at this
    rw [hN]
    linear_combination this
  · have hT : (fromBlocks (α • 1) (-(c • G₁)) (-(c • G₂)) (β • 1)) *
        fromBlocks (1 : Matrix a a ℂ) (c • G₁) 0 (α • (1 : Matrix b b ℂ)) =
        fromBlocks (α • 1) 0 (-(c • G₂))
          (scalar b (α * β) - ((ε ^ 2 / 4 : ℝ) : ℂ) • (G₂ * G₁)) := by
      rw [fromBlocks_multiply, hc]
      congr 1
      · simp
      · simp [smul_smul, mul_comm]
      · simp
      · simp [smul_smul, scalar_apply, smul_one_eq_diagonal, mul_comm, sub_eq_add_neg,
          add_comm]
    have := congrArg det hT
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_smul, det_one,
      det_one, mul_one, one_mul, mul_one] at this
    rw [hN]
    linear_combination this

/-- Proposition `prop:cluster`, Schur complement: the characteristic polynomial of `M` is
`(X + σ_m − jΔ/2)^{k_m − k_l} p_{(ε²/4)𝒦}((X + σ_l + jΔ/2)(X + σ_m − jΔ/2))` for `k_l ≤ k_m`, with
`𝒦 = G₁ G₂`, and `(X + σ_l + jΔ/2)^{k_l − k_m} p_{(ε²/4) G₂G₁}(…)` for `k_m ≤ k_l`: the factor
`|k_l − k_m|` is the excess multiplicity of the exceptional eigenvalue. -/
@[tmio T, powerlib_foundation] theorem charpoly_clusterMatrix (σl σm Δ ε : ℝ) (G₁ : Matrix a b ℂ)
    (G₂ : Matrix b a ℂ) :
    (Fintype.card a ≤ Fintype.card b →
      (clusterMatrix σl σm Δ ε G₁ G₂).charpoly =
        (X - C (-(σm : ℂ) + Δ * I / 2)) ^ (Fintype.card b - Fintype.card a) *
          (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₁ * G₂)).charpoly.comp
            ((X - C (-(σl : ℂ) - Δ * I / 2)) * (X - C (-(σm : ℂ) + Δ * I / 2)))) ∧
    (Fintype.card b ≤ Fintype.card a →
      (clusterMatrix σl σm Δ ε G₁ G₂).charpoly =
        (X - C (-(σl : ℂ) - Δ * I / 2)) ^ (Fintype.card a - Fintype.card b) *
          (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₂ * G₁)).charpoly.comp
            ((X - C (-(σl : ℂ) - Δ * I / 2)) * (X - C (-(σm : ℂ) + Δ * I / 2)))) := by
  set cl : ℂ := -(σl : ℂ) - Δ * I / 2
  set cm : ℂ := -(σm : ℂ) + Δ * I / 2
  have el : ∀ μ : ℂ, μ - cl = μ + σl + Δ * I / 2 := fun μ => by simp only [cl]; ring
  have em : ∀ μ : ℂ, μ - cm = μ + σm - Δ * I / 2 := fun μ => by simp only [cm]; ring
  have h1 : (X - C cm) ^ Fintype.card a * (clusterMatrix σl σm Δ ε G₁ G₂).charpoly =
      (X - C cm) ^ Fintype.card b * (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₁ * G₂)).charpoly.comp
        ((X - C cl) * (X - C cm)) := by
    refine Polynomial.funext fun μ => ?_
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_comp, eval_charpoly, el, em]
    exact (det_cluster σl σm Δ ε G₁ G₂ μ).1
  have h2 : (X - C cl) ^ Fintype.card b * (clusterMatrix σl σm Δ ε G₁ G₂).charpoly =
      (X - C cl) ^ Fintype.card a * (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₂ * G₁)).charpoly.comp
        ((X - C cl) * (X - C cm)) := by
    refine Polynomial.funext fun μ => ?_
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_comp, eval_charpoly, el, em]
    exact (det_cluster σl σm Δ ε G₁ G₂ μ).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine mul_left_cancel₀ (pow_ne_zero (Fintype.card a) (X_sub_C_ne_zero cm)) ?_
    rw [h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  · refine mul_left_cancel₀ (pow_ne_zero (Fintype.card b) (X_sub_C_ne_zero cl)) ?_
    rw [h2, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- Proposition `prop:cluster`, the source's proof: if `𝒦 x = κ x`, `x ≠ 0`, and `μ` solves
`(μ + σ_l + jΔ/2)(μ + σ_m − jΔ/2) = ε²κ/4` with `μ ≠ −σ_m + jΔ/2`, then
`[x; (ε/2) G₂ x/(μ + σ_m − jΔ/2)]` is an eigenvector of `M` for `μ`. -/
@[tmio T, powerlib_foundation] theorem eigen_of_cluster {σl σm Δ ε : ℝ} {G₁ : Matrix a b ℂ}
    {G₂ : Matrix b a ℂ} {κ μ : ℂ} {x : a → ℂ} (hx : x ≠ 0) (hκ : (G₁ * G₂) *ᵥ x = κ • x)
    (hμ : charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0)
    (hm : μ ≠ -(σm : ℂ) + Δ * I / 2) :
    ∃ v, v ≠ 0 ∧ clusterMatrix σl σm Δ ε G₁ G₂ *ᵥ v = μ • v := by
  have hβ : μ + σm - Δ * I / 2 ≠ 0 := fun h => hm (by linear_combination h)
  set β := μ + σm - Δ * I / 2
  set c : ℂ := (ε : ℂ) / 2
  have hc : ((ε ^ 2 / 4 : ℝ) : ℂ) = c * c := by simp only [c]; push_cast; ring
  have hroot : (μ + σl + Δ * I / 2) * β = c * c * κ := by
    rw [charFun, hc] at hμ
    linear_combination hμ
  refine ⟨Sum.elim x ((c / β) • (G₂ *ᵥ x)), fun h => hx ?_, ?_⟩
  · funext i
    simpa using congrFun h (Sum.inl i)
  · rw [clusterMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have e1 : ((-(σl : ℂ) - Δ * I / 2) • (1 : Matrix a a ℂ)) *ᵥ x +
        (c • G₁) *ᵥ ((c / β) • (G₂ *ᵥ x)) = μ • x := by
      rw [smul_mulVec, one_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, hκ,
        smul_smul, smul_smul, ← add_smul]
      congr 1
      have h3 : c * c * κ / β = μ + σl + Δ * I / 2 := by
        rw [← hroot, mul_div_assoc, div_self hβ, mul_one]
      linear_combination h3
    have e2 : (c • G₂) *ᵥ x + ((-(σm : ℂ) + Δ * I / 2) • (1 : Matrix b b ℂ)) *ᵥ
        ((c / β) • (G₂ *ᵥ x)) = μ • ((c / β) • (G₂ *ᵥ x)) := by
      rw [smul_mulVec, smul_mulVec, one_mulVec, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      simp only [β]
      ring
    rw [e1, e2]
    funext i
    cases i <;> rfl

/-- Proposition `prop:cluster`, converse: every eigenvalue of `M` is a root of the scalar equation
for an eigenvalue `κ` of `𝒦 = G₁ G₂`, or one of `−σ_l − jΔ/2`, `−σ_m + jΔ/2`. -/
@[tmio T, powerlib_foundation] theorem eigen_cluster_cases {σl σm Δ ε : ℝ} {G₁ : Matrix a b ℂ}
    {G₂ : Matrix b a ℂ} {μ : ℂ} (h : ∃ v, v ≠ 0 ∧ clusterMatrix σl σm Δ ε G₁ G₂ *ᵥ v = μ • v) :
    (∃ κ, (∃ x, x ≠ 0 ∧ (G₁ * G₂) *ᵥ x = κ • x) ∧
        charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0) ∨
      μ = -(σl : ℂ) - Δ * I / 2 ∨ μ = -(σm : ℂ) + Δ * I / 2 := by
  obtain ⟨v, hv, hMv⟩ := h
  set c : ℂ := (ε : ℂ) / 2
  have hc : ((ε ^ 2 / 4 : ℝ) : ℂ) = c * c := by simp only [c]; push_cast; ring
  set y := v ∘ Sum.inl
  set z := v ∘ Sum.inr
  rw [clusterMatrix, fromBlocks_mulVec] at hMv
  have hy : (μ + σl + Δ * I / 2) • y = c • (G₁ *ᵥ z) := by
    have := congrArg (· ∘ Sum.inl) hMv
    simp only [Sum.elim_comp_inl, smul_mulVec, one_mulVec] at this
    have h2 : (μ • v) ∘ Sum.inl = μ • y := rfl
    rw [h2] at this
    linear_combination (norm := module) -this
  have hz : (μ + σm - Δ * I / 2) • z = c • (G₂ *ᵥ y) := by
    have := congrArg (· ∘ Sum.inr) hMv
    simp only [Sum.elim_comp_inr, smul_mulVec, one_mulVec] at this
    have h2 : (μ • v) ∘ Sum.inr = μ • z := rfl
    rw [h2] at this
    linear_combination (norm := module) -this
  by_cases hy0 : y = 0
  · right; right
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hv
      funext i
      cases i with
      | inl i => exact congrFun hy0 i
      | inr i => exact congrFun hz0 i
    rw [hy0, mulVec_zero, smul_zero] at hz
    have := (smul_eq_zero.mp hz).resolve_right hz0
    linear_combination this
  · by_cases hε : c = 0
    · right; left
      rw [hε, zero_smul] at hy
      have := (smul_eq_zero.mp hy).resolve_right hy0
      linear_combination this
    · left
      refine ⟨(μ + σl + Δ * I / 2) * (μ + σm - Δ * I / 2) / (c * c), ⟨y, hy0, ?_⟩, ?_⟩
      · have key : ((μ + σl + Δ * I / 2) * (μ + σm - Δ * I / 2)) • y =
            (c * c) • ((G₁ * G₂) *ᵥ y) := by
          rw [mul_comm, mul_smul, hy, smul_comm, ← mulVec_smul, hz, mulVec_smul, ← mulVec_mulVec,
            smul_smul]
        have hcc : c * c ≠ 0 := mul_ne_zero hε hε
        calc (G₁ * G₂) *ᵥ y = (c * c)⁻¹ • ((c * c) • ((G₁ * G₂) *ᵥ y)) := by
              rw [smul_smul, inv_mul_cancel₀ hcc, one_smul]
          _ = _ := by
              rw [← key, smul_smul]
              congr 1
              field_simp
      · rw [charFun, hc]
        field_simp
        ring

/-- Proposition `prop:cluster`, "舌是各 `κ_i` 对应标量舌的并": for `σ_l, σ_m ≥ 0`, `M` has an
eigenvalue with `Re μ > 0` iff the scalar equation of some eigenvalue `κ` of `𝒦` has such a root. -/
@[tmio T, powerlib_foundation] theorem cluster_unstable_iff {σl σm : ℝ} (hl : 0 ≤ σl) (hm : 0 ≤ σm)
    (Δ ε : ℝ) (G₁ : Matrix a b ℂ) (G₂ : Matrix b a ℂ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ clusterMatrix σl σm Δ ε G₁ G₂ *ᵥ v = μ • v) ∧ 0 < μ.re) ↔
      ∃ κ, (∃ x, x ≠ 0 ∧ (G₁ * G₂) *ᵥ x = κ • x) ∧
        ∃ μ, charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0 ∧ 0 < μ.re := by
  constructor
  · rintro ⟨μ, hμ, hre⟩
    rcases eigen_cluster_cases hμ with ⟨κ, hκ, hr⟩ | rfl | rfl
    · exact ⟨κ, hκ, μ, hr, hre⟩
    · simp at hre; linarith
    · simp at hre; linarith
  · rintro ⟨κ, ⟨x, hx, hκ⟩, μ, hr, hre⟩
    refine ⟨μ, eigen_of_cluster hx hκ hr fun h => ?_, hre⟩
    rw [h] at hre
    simp at hre
    linarith

/-- The excess root is not an eigenvalue: `k_l = 2`, `k_m = 1`, `G₁ = [1; 0]`, `G₂ = [1, 0]`,
`σ_l = 1`, `σ_m = Δ = 0`, `ε = 2`. `𝒦 = diag(1, 0)` has `κ = 0` (eigenvector `(0, 1)`), and
`μ = 0 = −σ_m + jΔ/2` solves the scalar equation for `κ = 0`, but `0` is not an eigenvalue of
`M`. -/
@[tmio T, powerlib_foundation] theorem cluster_excess_counterexample :
    ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ)) *ᵥ
        (![0, 1] : Fin 2 → ℂ) = (0 : ℂ) • (![0, 1] : Fin 2 → ℂ) ∧
      charFun 1 0 0 (((2 ^ 2 / 4 : ℝ) : ℂ) * 0) 0 = 0 ∧
      ¬ ∃ v, v ≠ 0 ∧ clusterMatrix 1 0 0 2 (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) *ᵥ v = (0 : ℂ) • v := by
  refine ⟨by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two],
    by simp [charFun], ?_⟩
  rintro ⟨v, hv, h⟩
  have e : ∀ i, (clusterMatrix 1 0 0 2 (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) *ᵥ v) i = 0 :=
    fun i => by rw [h]; simp
  have h1 := e (Sum.inl 0)
  have h2 := e (Sum.inl 1)
  have h3 := e (Sum.inr 0)
  simp [clusterMatrix, mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
  rw [h3, neg_zero, zero_add] at h1
  apply hv
  funext i
  rcases i with i | i
  · fin_cases i
    · exact h3
    · exact h2
  · fin_cases i
    exact h1

open scoped Matrix.Norms.L2Operator ComplexOrder

/-- `‖Q Qᴴ‖₂ = ‖Q‖₂²`. -/
@[tmio T, powerlib_foundation] theorem norm_mul_conjTranspose (Q : Matrix a b ℂ) :
    ‖Q * Qᴴ‖ = ‖Q‖ ^ 2 := by
  have := l2_opNorm_conjTranspose_mul_self Qᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at this
  rw [this, sq]

/-- The eigenvalues of `Q Qᴴ` are real and lie in `[0, ‖Q‖₂²]`. -/
@[tmio T, powerlib_foundation] private theorem eig_mul_conjTranspose {Q : Matrix a b ℂ} {κ : ℂ}
    {x : a → ℂ} (hx : x ≠ 0) (h : (Q * Qᴴ) *ᵥ x = κ • x) :
    κ = (κ.re : ℂ) ∧ 0 ≤ κ.re ∧ κ.re ≤ ‖Q‖ ^ 2 := by
  have hs : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
  have ht : 0 ≤ star (Qᴴ *ᵥ x) ⬝ᵥ (Qᴴ *ᵥ x) := dotProduct_star_self_nonneg _
  have heq : κ * (star x ⬝ᵥ x) = star (Qᴴ *ᵥ x) ⬝ᵥ (Qᴴ *ᵥ x) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, h,
      dotProduct_smul, smul_eq_mul]
  rw [Complex.pos_iff] at hs
  rw [Complex.nonneg_iff] at ht
  have hre := congrArg re heq
  have him := congrArg im heq
  simp only [mul_re, mul_im, ← hs.2] at hre him
  simp only [mul_zero, sub_zero, zero_add, ← ht.2] at hre him
  have hκi : κ.im = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact h0
    · linarith [hs.1]
  have hκr : 0 ≤ κ.re := by
    by_contra hneg
    push Not at hneg
    nlinarith [hs.1, ht.1]
  refine ⟨Complex.ext (by simp) (by simp [hκi]), hκr, ?_⟩
  have hne : Nonempty a := by
    by_contra hn
    exact hx (funext fun i => (hn ⟨i⟩).elim)
  have : Nontrivial (Matrix a a ℂ) := inferInstance
  have hmem : κ ∈ spectrum ℂ (Q * Qᴴ) := LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨x, hx, h⟩
  have := spectrum.norm_le_norm_of_mem hmem
  rw [norm_mul_conjTranspose] at this
  exact (Complex.re_le_norm κ).trans this

/-- `‖Q‖₂²` is an eigenvalue of `Q Qᴴ` (the spectral radius of a self-adjoint element is its
norm). -/
@[tmio T, powerlib_foundation] private theorem exists_eig_mul_conjTranspose [Nonempty a]
    (Q : Matrix a b ℂ) :
    ∃ x : a → ℂ, x ≠ 0 ∧ (Q * Qᴴ) *ᵥ x = ((‖Q‖ ^ 2 : ℝ) : ℂ) • x := by
  have hsa : IsSelfAdjoint (Q * Qᴴ) := (isHermitian_mul_conjTranspose_self Q).isSelfAdjoint
  obtain ⟨k, hk, hkn⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty (Q * Qᴴ))
  rw [IsSelfAdjoint.spectralRadius_eq_nnnorm hsa, ENNReal.coe_inj] at hkn
  have hkn' : ‖k‖ = ‖Q‖ ^ 2 := by
    rw [← norm_mul_conjTranspose]
    exact congrArg NNReal.toReal hkn
  obtain ⟨x, hx, hxk⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hk
  obtain ⟨hk1, hk2, -⟩ := eig_mul_conjTranspose hx hxk
  refine ⟨x, hx, ?_⟩
  rw [hxk, ← hkn']
  congr 1
  rw [hk1, Complex.norm_real, Real.norm_of_nonneg hk2]

/-- Corollary (83)–(84), `𝒦 ⪰ 0`: for `c ≥ 0`, `c Q Qᴴ` is positive semidefinite, its eigenvalues
are real in `[0, c ‖Q‖₂²]`, and `c ‖Q‖₂²` is an eigenvalue. -/
@[tmio T, powerlib_foundation] theorem eig_smul_mul_conjTranspose {c : ℝ} (hc : 0 ≤ c)
    (Q : Matrix a b ℂ) :
    ((c : ℂ) • (Q * Qᴴ)).PosSemidef ∧
    (∀ κ : ℂ, (∃ x, x ≠ 0 ∧ ((c : ℂ) • (Q * Qᴴ)) *ᵥ x = κ • x) →
      κ = (κ.re : ℂ) ∧ 0 ≤ κ.re ∧ κ.re ≤ c * ‖Q‖ ^ 2) ∧
    (Nonempty a → ∃ x, x ≠ 0 ∧ ((c : ℂ) • (Q * Qᴴ)) *ᵥ x = ((c * ‖Q‖ ^ 2 : ℝ) : ℂ) • x) := by
  refine ⟨(posSemidef_self_mul_conjTranspose Q).smul (Complex.zero_le_real.mpr hc), ?_, ?_⟩
  · rintro κ ⟨x, hx, h⟩
    rw [smul_mulVec] at h
    rcases hc.eq_or_lt with rfl | hc'
    · rw [Complex.ofReal_zero, zero_smul, eq_comm, smul_eq_zero] at h
      rcases h with rfl | h
      · simp
      · exact absurd h hx
    · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc'.ne'
      have h' : (Q * Qᴴ) *ᵥ x = (κ / c) • x := by
        rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      obtain ⟨h1, h2, h3⟩ := eig_mul_conjTranspose hx h'
      rw [Complex.div_ofReal_re] at h1 h2 h3
      have hκ : κ = c * (κ / c) := by field_simp
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [hκ, h1]
        push_cast
        field_simp
      · have := mul_nonneg hc h2
        rwa [mul_div_cancel₀ _ hc'.ne'] at this
      · rwa [div_le_iff₀ hc', mul_comm] at h3
  · intro hne
    obtain ⟨x, hx, h⟩ := exists_eig_mul_conjTranspose Q
    refine ⟨x, hx, ?_⟩
    rw [smul_mulVec, h, smul_smul]
    push_cast
    ring_nf

/-- Corollary (83)–(84), the widest tongue: if `𝒦 = c Q Qᴴ` (`c ≥ 0`), the undamped cluster flow
has an eigenvalue with `Re μ > 0` iff `|Δ| < |ε| √c ‖Q‖₂`. -/
@[tmio T, powerlib_foundation] theorem cluster_tongue_psd [Nonempty a] {c : ℝ} (hc : 0 ≤ c)
    (Δ ε : ℝ) {G₁ : Matrix a b ℂ} {G₂ : Matrix b a ℂ} {Q : Matrix a b ℂ}
    (hG : G₁ * G₂ = (c : ℂ) • (Q * Qᴴ)) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ clusterMatrix 0 0 Δ ε G₁ G₂ *ᵥ v = μ • v) ∧ 0 < μ.re) ↔
      |Δ| < |ε| * (√c * ‖Q‖) := by
  have hsq : √(c * ‖Q‖ ^ 2) = √c * ‖Q‖ := by
    rw [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨-, hall, hmax⟩ := eig_smul_mul_conjTranspose hc Q
  rw [cluster_unstable_iff le_rfl le_rfl, hG]
  constructor
  · rintro ⟨κ, hκ, μ, hr, hre⟩
    obtain ⟨h1, -, h3⟩ := hall κ hκ
    rw [h1] at hr
    have := (Combination.undamped_unstable_iff_real Δ ε κ.re).mp ⟨μ, hr, hre⟩
    rw [← hsq]
    exact this.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (abs_nonneg ε))
  · intro h
    refine ⟨_, hmax inferInstance, ?_⟩
    exact (Combination.undamped_unstable_iff_real Δ ε (c * ‖Q‖ ^ 2)).mpr (by rwa [hsq])

variable {n : Type*} [Fintype n] [DecidableEq n]

open NetworkOscillator (modMatrix modeVec)
open Krein (kreinLeft)
open Element (pump)

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq n] in
/-- The entries of `Q = V_lᴴ P V̄_m` (rows `v`): `Q_ij = v_{l,i}ᴴ P v̄_{m,j}`. -/
@[tmio T, powerlib_foundation] theorem cluster_entry {P : Matrix n n ℂ} {Vl : Matrix a n ℂ}
    {Vm : Matrix b n ℂ} (i : a) (j : b) :
    (Vl.map conj * P * Vmᴴ) i j = star (Vl i) ⬝ᵥ (P *ᵥ star (Vm j)) := by
  simp only [mul_apply, dotProduct, mulVec, map_apply, conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
/-- Corollary (83)–(84) for the paper's modes: with `R = [V; jΩ V]` (rows of `V` unit vectors),
left rows `Krein.kreinLeft` and `A₁ = J P̂` (`Pᵀ = P`), `G_lm = (j/(2Ω_l)) Q` and
`Ḡ_ml = (−j/(2Ω_m)) Qᴴ` with `Q = V_lᴴ P V̄_m` (`V_l.map conj * P * V_mᴴ` in rows). -/
@[tmio T, powerlib_foundation] theorem cluster_paper {P : Matrix n n ℂ} (hP : Pᵀ = P) {Ωl Ωm : ℝ}
    {Vl : Matrix a n ℂ} {Vm : Matrix b n ℂ} (hVl : ∀ i, star (Vl i) ⬝ᵥ Vl i = 1)
    (hVm : ∀ j, star (Vm j) ⬝ᵥ Vm j = 1) :
    of (fun i j => pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl (Vl i)))
        (modeVec Ωm (Vm j))) = (I / (2 * Ωl)) • (Vl.map conj * P * Vmᴴ) ∧
      of (fun j i => conj (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm (Vm j)))
        (modeVec Ωl (Vl i)))) = (-I / (2 * Ωm)) • (Vl.map conj * P * Vmᴴ)ᴴ := by
  have hQ := cluster_entry (P := P) (Vl := Vl) (Vm := Vm)
  refine ⟨?_, ?_⟩
  · ext i j
    rw [of_apply, (NetworkOscillator.pump_modeVec (hVl i) P Ωm (Vm j)).1, Matrix.smul_apply, hQ,
      smul_eq_mul]
  · ext j i
    rw [of_apply, (NetworkOscillator.pump_modeVec (hVm j) P Ωl (Vl i)).1, Matrix.smul_apply,
      conjTranspose_apply, hQ, smul_eq_mul, map_mul]
    have hs : conj (I / (2 * (Ωm : ℂ))) = -I / (2 * Ωm) := by
      rw [map_div₀, Complex.conj_I, map_mul, Complex.conj_ofReal, map_ofNat]
    have hPe : ∀ k k', P k k' = P k' k := fun k k' => by
      rw [← transpose_apply P k' k, hP]
    have hd : conj (star (Vm j) ⬝ᵥ (P *ᵥ star (Vl i))) =
        star (star (Vl i) ⬝ᵥ (P *ᵥ star (Vm j))) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Complex.conj_conj, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hPe]; ring
    rw [hs, hd]

/-- Corollary (83)–(84), the widest slope: for the paper's modes, along `Δ = s ε` (`ε ≠ 0`) the
undamped cluster flow is unstable iff `|s| < a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))`, `Q = V_lᴴ P V̄_m`. -/
@[tmio T, powerlib_foundation] theorem cluster_tongue_paper [Nonempty a] {P : Matrix n n ℂ}
    (hP : Pᵀ = P) {Ωl Ωm : ℝ} (hΩl : 0 < Ωl) (hΩm : 0 < Ωm) {Vl : Matrix a n ℂ} {Vm : Matrix b n ℂ}
    (hVl : ∀ i, star (Vl i) ⬝ᵥ Vl i = 1) (hVm : ∀ j, star (Vm j) ⬝ᵥ Vm j = 1) {ε : ℝ}
    (hε : ε ≠ 0) (s : ℝ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl (Vl i)))
          (modeVec Ωm (Vm j)))
        (of fun j i => conj (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm (Vm j)))
          (modeVec Ωl (Vl i)))) *ᵥ v = μ • v) ∧ 0 < μ.re) ↔
      |s| < ‖Vl.map conj * P * Vmᴴ‖ / (2 * √(Ωl * Ωm)) := by
  obtain ⟨h1, h2⟩ := cluster_paper hP (Ωl := Ωl) (Ωm := Ωm) hVl hVm
  have hc : (0 : ℝ) ≤ 1 / (4 * Ωl * Ωm) := by positivity
  have hG : (I / (2 * Ωl)) • (Vl.map conj * P * Vmᴴ) * ((-I / (2 * Ωm)) •
      (Vl.map conj * P * Vmᴴ)ᴴ) = ((1 / (4 * Ωl * Ωm) : ℝ) : ℂ) •
        ((Vl.map conj * P * Vmᴴ) * (Vl.map conj * P * Vmᴴ)ᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have h1 : (Ωl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩl.ne'
    have h2 : (Ωm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩm.ne'
    push_cast
    field_simp
    linear_combination (-4 : ℂ) * I_sq
  rw [h1, h2, cluster_tongue_psd hc _ _ hG, abs_mul, mul_comm |s|,
    mul_lt_mul_iff_of_pos_left (abs_pos.mpr hε),
    Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 4 * Ωl * Ωm),
    Real.sqrt_one, mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [one_div_mul_eq_div]

omit [Fintype b] [DecidableEq a] [DecidableEq b] in
/-- `Xᴴ X = Σ |X_i|²`. -/
@[tmio T, powerlib_foundation] private theorem star_dotProduct_self (X : a → ℂ) :
    star X ⬝ᵥ X = ((∑ i, ‖X i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- The spectral norm of a rank-one matrix: `‖x yᵀ‖₂ = ‖x‖ ‖y‖`. -/
@[tmio T, powerlib_foundation] theorem norm_vecMulVec [Nonempty a] (X : a → ℂ) (Y : b → ℂ) :
    ‖vecMulVec X Y‖ = √(∑ i, ‖X i‖ ^ 2) * √(∑ j, ‖Y j‖ ^ 2) := by
  set sX := ∑ i, ‖X i‖ ^ 2
  set sY := ∑ j, ‖Y j‖ ^ 2
  have hsX : 0 ≤ sX := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsY : 0 ≤ sY := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmv : ∀ x : a → ℂ, (vecMulVec X Y * (vecMulVec X Y)ᴴ) *ᵥ x =
      ((sY : ℂ) * (star X ⬝ᵥ x)) • X := by
    intro x
    rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mulVec, smul_dotProduct,
      dotProduct_comm Y, star_dotProduct_self, smul_eq_mul, op_smul_eq_smul]
  have hup : ‖vecMulVec X Y‖ ^ 2 ≤ sX * sY := by
    obtain ⟨x, hx, h⟩ := exists_eig_mul_conjTranspose (vecMulVec X Y)
    rw [hmv] at h
    have h2 := congrArg (star X ⬝ᵥ ·) h
    simp only [dotProduct_smul, star_dotProduct_self, smul_eq_mul] at h2
    by_cases hX : star X ⬝ᵥ x = 0
    · rw [hX, mul_zero, zero_smul, eq_comm, smul_eq_zero] at h
      rcases h with h | h
      · rw [Complex.ofReal_eq_zero] at h
        rw [h]
        positivity
      · exact absurd h hx
    · have : (sY : ℂ) * (sX : ℂ) = ((‖vecMulVec X Y‖ ^ 2 : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hX
        linear_combination h2
      rw [mul_comm]
      exact_mod_cast this.symm.le
  have hlo : sX * sY ≤ ‖vecMulVec X Y‖ ^ 2 := by
    by_cases hX : X = 0
    · have : sX = 0 := by simp [sX, hX]
      rw [this, zero_mul]
      positivity
    · have h := hmv X
      rw [star_dotProduct_self] at h
      have := (eig_mul_conjTranspose hX h).2.2
      rw [← Complex.ofReal_mul, Complex.ofReal_re] at this
      linarith
  rw [← Real.sqrt_mul hsX, ← Real.sqrt_sq (norm_nonneg (vecMulVec X Y)), le_antisymm hup hlo]


omit [DecidableEq n] in
/-- The paper's slope (84): `‖V_m* P V_l‖₂ = ‖Q‖₂` for real `V_m` and Hermitian `P`
(`V_m* P V_l = Qᴴ`). -/
@[tmio T, powerlib_foundation] theorem norm_cluster_eq {P : Matrix n n ℂ} (hP : Pᴴ = P)
    {Vl : Matrix a n ℂ} {Vm : Matrix b n ℂ} (hVm : Vm.map conj = Vm) :
    ‖Vm.map conj * P * Vlᵀ‖ = ‖Vl.map conj * P * Vmᴴ‖ := by
  have h : Vm.map conj * P * Vlᵀ = (Vl.map conj * P * Vmᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP, hVm,
      Matrix.mul_assoc]
    congr 2
    ext i j
    simp
  rw [h, l2_opNorm_conjTranspose]

/-- (84) needs real bases: for the unit row `v_l = v_m = (1, j)/√2` and `P = I`,
`Q = V_lᴴ P V̄_m = 0` while `V_m* P V_l = 1`. -/
@[tmio T, powerlib_foundation] theorem cluster_norm_counterexample {V : Matrix (Fin 1) (Fin 2) ℂ}
    (hV : V = of ![![((√2 : ℝ) : ℂ)⁻¹, ((√2 : ℝ) : ℂ)⁻¹ * I]]) :
    star (V 0) ⬝ᵥ V 0 = 1 ∧ V.map conj * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ = 0 ∧
      V.map conj * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᵀ = 1 := by
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  subst hV
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]
    linear_combination (1 - I ^ 2) * h2 - (1 / 2 : ℂ) * I_sq
  · ext i j
    fin_cases i; fin_cases j
    simp [mul_apply, Fin.sum_univ_two]
    linear_combination (((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹) * I_sq
  · ext i j
    fin_cases i; fin_cases j
    simp [mul_apply, Fin.sum_univ_two]
    linear_combination (1 - I ^ 2) * h2 - (1 / 2 : ℂ) * I_sq

end powerlib.ParametricResonance.ModeCluster
