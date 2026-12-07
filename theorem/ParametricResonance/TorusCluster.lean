import theorem.ParametricResonance.IdenticalNetwork

/-! # The torus with half modes `2l_i = N_i`: distinct flips, cluster norm and tongue

On the torus `ℤ_{N_1} × ⋯ × ℤ_{N_d}`, the `2^d` sign flips `m_i ↦ N_i − m_i` of a mode `m` are
distinct only if `2m_i ≠ N_i` for every direction (`IdenticalNetwork.torus_flip`). In a direction
with `2m_i = N_i` the flip fixes `m_i`, so with `h = #{i : 2m_i = N_i}` the flips of `m` are
`2^{d−h}` distinct modes. This file indexes them by the choices on the directions with
`2m_i ≠ N_i` (`halfFlip`), proves that they are orthonormal eigenvectors of `μ_m`, that they span
its eigenspace under the cosine-sum condition of `IdenticalNetwork.torus_eigenspace`, and gives
the cluster-matrix norm and the cluster tongue of one modulated edge: the factor `2^d` of
`IdenticalNetwork.torus_cluster_norm` becomes `√(2^{d−h_l}) √(2^{d−h_m})`.

Model boundary.
* Torus, modes, flips, incidence and Laplacian as in `IdenticalNetwork` (nodes
  `∀ i : Fin d, Fin N_i`, `N_i ≥ 1`, `torusMode`, `torusFlip`, `torusCluster`, `torusIncidence`);
  modes with `0 < m_i < N_i`, where `2m_i = N_i` is allowed.
* Distinct flips: index type `{i // 2m_i ≠ N_i} → Bool`, extended by "no flip" on the directions
  with `2m_i = N_i` (`halfFlip`); `h_m = Fintype.card {i // 2m_i = N_i}`.
* Eigenspace: the condition that every mode with the same cosine sum is a flip is kept as a
  hypothesis-free equivalence (`torus_half_eigenspace`), as in `IdenticalNetwork.torus_eigenspace`;
  it is not decided in closed form (it fails for equal sizes and permuted `m`,
  `IdenticalNetwork.torus_perm_eig`).
* Cluster norm and tongue: one modulated edge `e₀ = (i₀, q₀)`, the paper's device and the
  undamped cluster slow flow of `ModeCluster` along `Δ = s ε` (`ε ≠ 0`, `d ≥ 1`), as in
  `IdenticalNetwork.torus_cluster_tongue`.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §8 (Proposition
`prop:kron` and the ring paragraph: "`m = N/2` 时单重", the factors `ν ∈ {1, √2, 2}`; the list
item "重数使舌变宽……`d` 维格子重数 `2^d`"). It restates Chikmagalur & Bamieh,
arXiv:2406.11117v1, §IV-B (torus) and §IV-C (connectivity and multiplicity).

Results.
* Definition: `halfFlip`.
* `torus_half_flips`: every flip of `m` is one of the `halfFlip` flips, these are pairwise
  distinct, there are `2^{d−h}` of them, they are orthonormal, and every flip is an eigenvector of
  the torus Laplacian for `μ_m = Σ_i (2 − 2cos(2πm_i/N_i))`.
* `torus_half_eigenspace`: the eigenspace of `μ_m` is the span of the `2^{d−h}` distinct flips iff
  every mode with the same cosine sum is a flip (`IdenticalNetwork.torus_flips_eigenspace`).
* `torus_half_cluster_norm`: the cluster matrix of the distinct flips of `l`, `m` and one edge
  has norm `√(2^{d−h_l}) √(2^{d−h_m})` times the single-mode network factor
  (`IdenticalNetwork.torus_flips_norm`).
* `torus_half_cluster_tongue`: the cluster tongue of the distinct flips: unstable iff
  `|s| < √(2^{d−h_l}) √(2^{d−h_m}) |1 − e^{j2πl_{i₀}/N_{i₀}}| |1 − e^{j2πm_{i₀}/N_{i₀}}|/
  ((N_1 ⋯ N_d) 2√(Ω_lΩ_m))` (`IdenticalNetwork.torus_flips_tongue`). For `d = 1` this is the
  ring's factor `√(k_l k_m)` with `k = 1` at `2l = N`.

Corrections.
None: the source states the multiplicity `2^d` for the generic lattice mode and the single
cluster `m = N/2` on the ring; for the torus with `2l_i = N_i` the multiplicity is `2^{d−h}`, the
case the source leaves implicit.

Family and connection conclusions.
None: network-factor statements for identical devices (foundation); the device enters only
through `IdenticalNetwork`'s paper device.
-/

noncomputable section
namespace powerlib.ParametricResonance.TorusCluster

open Matrix Complex ComplexConjugate
open scoped Real
open IdenticalNetwork (torusIncidence torusMode torusFlip torusCluster)
open NetworkOscillator (modMatrix modeVec)
open Krein (kreinLeft)
open Element (pump)

variable {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)]

/-- The flips of `m` without repetition: a choice `t` on the directions with `2m_i ≠ N_i`, and
no flip where `2m_i = N_i` (there `N_i − m_i = m_i`). -/
def halfFlip (m : Fin d → ℕ) (t : {i // 2 * m i ≠ N i} → Bool) : Fin d → Bool :=
  fun i => if h : 2 * m i ≠ N i then t ⟨i, h⟩ else false

variable {N}

/-- **The distinct flips of a torus mode.** For `0 < m_i < N_i` (`2m_i = N_i` allowed): every
flip `flip_s m` equals some `flip_{halfFlip t} m`; these are pairwise distinct; there are
`2^{d−h}` of them, `h = #{i : 2m_i = N_i}`; their modes are orthonormal; and every flip of `m` is
an eigenvector of the torus Laplacian for `μ_m` (`IdenticalNetwork.torus_eig`,
`IdenticalNetwork.cos_sub_eq`). -/
@[tmio T, powerlib_foundation] theorem torus_half_flips {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i ∧ m i < N i) :
    (∀ s, ∃ t, torusFlip N m s = torusFlip N m (halfFlip N m t)) ∧
      Function.Injective (fun t => torusFlip N m (halfFlip N m t)) ∧
      Fintype.card ({i // 2 * m i ≠ N i} → Bool) =
        2 ^ (d - Fintype.card {i // 2 * m i = N i}) ∧
      (∀ t t', star (torusCluster N m (halfFlip N m t)) ⬝ᵥ torusCluster N m (halfFlip N m t') =
        if t = t' then 1 else 0) ∧
      ∀ s, Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ torusCluster N m s =
        ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • torusCluster N m s := by
  have hlt : ∀ s i, torusFlip N m s i < N i := fun s i => by
    have := hm i
    show (if s i then N i - m i else m i) < N i
    cases s i <;> simp <;> omega
  have hcov : ∀ s, ∃ t, torusFlip N m s = torusFlip N m (halfFlip N m t) := by
    intro s
    refine ⟨fun i => s i.1, funext fun i => ?_⟩
    show (if s i then N i - m i else m i) =
      (if (if h : 2 * m i ≠ N i then s i else false) then N i - m i else m i)
    by_cases h : 2 * m i ≠ N i
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      have := hm i
      cases s i
      · simp
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        omega
  have hinj : Function.Injective (fun t => torusFlip N m (halfFlip N m t)) := by
    intro t t' h
    refine funext fun i => ?_
    have h1 : (if (if h : 2 * m i.1 ≠ N i.1 then t ⟨i.1, h⟩ else false) then N i.1 - m i.1
        else m i.1) = (if (if h : 2 * m i.1 ≠ N i.1 then t' ⟨i.1, h⟩ else false)
          then N i.1 - m i.1 else m i.1) := congrFun h i.1
    rw [dite_eq_left i.2, dite_eq_left i.2] at h1
    have := hm i.1
    have := i.2
    cases ht : t i <;> cases ht' : t' i <;> simp [ht, ht'] at h1 ⊢ <;> omega
  refine ⟨hcov, hinj, ?_, fun t t' => ?_, fun s => ?_⟩
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
  · show star (torusMode N (torusFlip N m (halfFlip N m t))) ⬝ᵥ
      torusMode N (torusFlip N m (halfFlip N m t')) = _
    rw [IdenticalNetwork.torusMode_orthonormal (hlt _) (hlt _)]
    exact if_congr hinj.eq_iff rfl rfl
  · show Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ
      torusMode N (torusFlip N m s) = _ • torusMode N (torusFlip N m s)
    rw [IdenticalNetwork.torus_eig]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    show 2 - 2 * Real.cos (2 * π * ((if s i then N i - m i else m i : ℕ) : ℝ) / N i) = _
    cases s i
    · rfl
    · show 2 - 2 * Real.cos (2 * π * ((N i - m i : ℕ) : ℝ) / N i) = _
      rw [IdenticalNetwork.cos_sub_eq (hm i).2.le]

/-- **The eigenspace of a torus mode with half directions.** For `0 < m_i < N_i`, the eigenspace
of `μ_m` is the span of the `2^{d−h}` distinct flips iff every `m'` (`m'_i < N_i`) with
`Σ_i cos(2πm'_i/N_i) = Σ_i cos(2πm_i/N_i)` is a flip of `m`
(`IdenticalNetwork.torus_flips_eigenspace`). -/
@[tmio T, powerlib_foundation] theorem torus_half_eigenspace {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i ∧ m i < N i) :
    (∀ x, Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ x =
        ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • x →
        x = ∑ t, (star (torusCluster N m (halfFlip N m t)) ⬝ᵥ x) •
          torusCluster N m (halfFlip N m t)) ↔
      ∀ m' : Fin d → ℕ, (∀ i, m' i < N i) →
        ∑ i, Real.cos (2 * π * m' i / N i) = ∑ i, Real.cos (2 * π * m i / N i) →
        ∃ s, m' = torusFlip N m s :=
  IdenticalNetwork.torus_flips_eigenspace hm (halfFlip N m) (torus_half_flips hm).2.1
    (torus_half_flips hm).1

open scoped Matrix.Norms.L2Operator in
/-- **The cluster-matrix norm with half directions.** For one modulated edge `e₀ = (i₀, q₀)` and
the distinct flips of `l`, `m` (`0 < l_i, m_i < N_i`), the cluster matrix `V_lᴴ E V̄_m` has norm
`√(2^{d−h_l}) √(2^{d−h_m}) |1 − e^{j2πl_{i₀}/N_{i₀}}| |1 − e^{j2πm_{i₀}/N_{i₀}}|/(N_1 ⋯ N_d)`
(`IdenticalNetwork.torus_flips_norm`). -/
@[tmio T, powerlib_foundation] theorem torus_half_cluster_norm {l m : Fin d → ℕ}
    (hl : ∀ i, 0 < l i ∧ l i < N i)
    (hm : ∀ i, 0 < m i ∧ m i < N i) (e₀ : Fin d × ∀ j, Fin (N j)) :
    ‖((torusCluster N l).submatrix (halfFlip N l) id).map conj *
        Linear.complexify (torusIncidence N * diagonal (Pi.single e₀ (1 : ℝ)) *
          (torusIncidence N)ᵀ) * ((torusCluster N m).submatrix (halfFlip N m) id)ᴴ‖ =
      √((2 : ℝ) ^ (d - Fintype.card {i // 2 * l i = N i})) *
        √((2 : ℝ) ^ (d - Fintype.card {i // 2 * m i = N i})) *
        (‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ * ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ /
          ∏ i, (N i : ℝ)) := by
  rw [IdenticalNetwork.torus_flips_norm (fun i => (hl i).2.le) (fun i => (hm i).2.le),
    (torus_half_flips hl).2.2.1, (torus_half_flips hm).2.2.1]
  push_cast
  rfl

/-- **The torus cluster tongue with half directions.** For one modulated edge, the distinct flip
clusters of `l`, `m` (`0 < l_i, m_i < N_i`, `d ≥ 1`) and the paper's device, the undamped
cluster slow flow is unstable along `Δ = s ε` iff `|s|` is below `√(2^{d−h_l}) √(2^{d−h_m})`
times the single-mode slope (`IdenticalNetwork.torus_flips_tongue`, `torus_half_flips`). When
`torus_half_eigenspace`'s condition holds for `l` and `m`, this is the tongue of the eigenvalue
pair `μ_l`, `μ_m`. -/
@[tmio T, powerlib_foundation] theorem torus_half_cluster_tongue (hd : 0 < d) {l m : Fin d → ℕ}
    (hl : ∀ i, 0 < l i ∧ l i < N i) (hm : ∀ i, 0 < m i ∧ m i < N i)
    (e₀ : Fin d × ∀ j, Fin (N j)) {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ ModeCluster.clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix (Linear.complexify (torusIncidence N *
            diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ)))
          (kreinLeft (-J (∀ j, Fin (N j)) ℂ)
            (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))))
              (torusCluster N l (halfFlip N l i))))
          (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))
            (torusCluster N m (halfFlip N m j))))
        (of fun j i => conj (pump (modMatrix (Linear.complexify (torusIncidence N *
            diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ)))
          (kreinLeft (-J (∀ j, Fin (N j)) ℂ)
            (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))
              (torusCluster N m (halfFlip N m j))))
          (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))))
            (torusCluster N l (halfFlip N l i))))) *ᵥ v = μ • v) ∧ 0 < μ.re) ↔
      |s| < √((2 : ℝ) ^ (d - Fintype.card {i // 2 * l i = N i})) *
        √((2 : ℝ) ^ (d - Fintype.card {i // 2 * m i = N i})) *
        (‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ *
          ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ / ∏ i, (N i : ℝ)) /
        (2 * √(√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))) *
          √(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))) := by
  have h := IdenticalNetwork.torus_flips_tongue hd hl hm (halfFlip N l) (halfFlip N m) e₀ hε s
  rw [(torus_half_flips hl).2.2.1, (torus_half_flips hm).2.2.1] at h
  push_cast at h
  exact h

end powerlib.ParametricResonance.TorusCluster
