import theorem.ParametricResonance.ForcedOrbitClusterMultiplicity
import theorem.LinearAlgebra.SemisimplePerturbation

/-! # Every multiplier of a block monodromy: counts and rates away from `−1`

`theorem/ParametricResonance/ClusterMultiplicity.lean` and
`theorem/ParametricResonance/ForcedOrbitClusterMultiplicity.lean` count the multipliers near `−1`
(two simple ones, `μ_c` and `μ_o`); the others were located only pseudospectrally
(`BlockCritical.block_noncritical_multipliers`: their multiplicities are those of the decoupled
block `S + X Q = E + O(ε)`, `BlockDecoupling.decoupled_block_second`). All the block monodromies
of these files are `O(ε)`-perturbations of `M₀ = diag(−I₂, E)`: at the block level
`Φ − M₀ = [[P + I, Q], [R, S − E]]`, at the frame, core, physical and forced-orbit levels
`Φ = diag(−I, E) Φ_z(T)` (up to a conjugation) with `‖Φ_z(T) − I‖ ≤ cε`. The counting theorem of
`theorem/LinearAlgebra/SpectralGroupCounting.lean` applied to `M₀` (whose spectrum is
`{−1} ∪ σ(E)`, `charpoly M₀ = (X + 1)² charpoly E`, `rootsIn_frame0`) locates and counts them all
(`multiplier_count_of_near`): for every disc `B(a, ρ)` whose boundary avoids `−1` and `σ(E)`, for
all small `ε > 0`,
`#{multipliers in B(a, ρ)} = #{eigenvalues of E in B(a, ρ)} + 2·[−1 ∈ B(a, ρ)]`,
with algebraic multiplicity. With the two simple multipliers of the cluster theorems this
accounts for every multiplier. A simple eigenvalue `e ≠ −1` of `E` (`E r = e r`, `l E = e l`,
`l r = 1`) is a simple eigenvalue of `M₀`, so if `Φ = M₀ + εM₁ + O(ε²)` exactly one multiplier
lies near `e`, at `e + ε l (M₁)₂₂ r + O(ε²)` (`simple_multiplier_of_near`,
`Semisimple.simple_eigenvalue_first_order`); at the block level `(M₁)₂₂ = S₁`, at the frame level
`(M₁)₂₂ = E (∫₀ᵀ F)₂₂`. A semisimple eigenvalue of `E` gives its multipliers by the compressed
matrix `W (M₁)₂₂ V` (`semisimple_multipliers_of_near`), a defective one of index `q` moves by
`O(ε^{1/q})` (`theorem/ParametricResonance/DefectiveMultipliers.lean`).

Levels:
* block: `block_multiplier_count`, `block_simple_multiplier`, `block_semisimple_multipliers`;
* frame `diag(−I, E) Φ_z(T)`: `frame_multiplier_count`, `frame_simple_multiplier`;
* cores `BlockAveraging.fullN … B 0 ε` (`B = 0` without first-order shift):
  `averagingB_multiplier_count`;
* the forced-orbit levels of `ForcedOrbitClusterMultiplicity`: `frame_second_multiplier_count`,
  `averagingR2_multiplier_count`, `physicalR2_multiplier_count`, `orbit_multiplier_count`,
  `smooth_orbit_multiplier_count`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` with the operator `L∞` norm; the characteristic
  polynomial of the complexified monodromy, roots counted with multiplicity
  (`SpectralCount.rootsIn`); for the counts no condition on `E` beyond the disc (its boundary
  avoids `−1` and `σ(E)`; `ρ(E) < 1` is used only where the forced orbit is constructed), and
  no boundary condition on the critical block; statements for all sufficiently small `ε > 0`.
* Rates are instantiated here at the block and frame levels (the cores are frames with
  `F = BlockAveraging.Fzc …`). The second-order frame (`εF + ε²G + ε³H_ε`) has the same simple and
  semisimple rates, and every block, frame and core level the defective rate `O(ε^{1/q})` (`q` the
  index of `e` in `E`), in `theorem/ParametricResonance/DefectiveMultipliers.lean`; the
  first-order monodromy term of the forced-orbit levels, `S₁ = ∫₀ᵀ e^{(T−s)A} A₁(s) e^{sA} ds`,
  its modal reading and the simple, semisimple and index-`q` rates there (with the index of `e` in
  `E` in modal coordinates) are in `theorem/ParametricResonance/ForcedOrbitMultiplierRates.lean`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ClusterMultiplicity.lean` (Scope: "the
multipliers away from `−1` (pseudospectral localization only …)"); the argument principle count
`SpectralCount.rootsIn_charpoly_ball_eq`; first-order perturbation of a simple / semisimple
eigenvalue `Semisimple.simple_eigenvalue_first_order`, `Semisimple.semisimple_first_order_count`;
`Averaging.norm_transition_sub_one_le`, `Averaging.norm_transition_sub_integral_le`,
`BlockAveraging.transition_fullN`, `transition_conj`,
`ForcedOrbitCluster.charpoly_conj_eq`, `ForcedOrbitSecond.orbit_variational_second`,
`ForcedOrbit.smooth_estimates`.

Results.
* `simple_of_expansion`, `semisimple_of_expansion` — the simple and semisimple first-order rates
  near any real matrix `M₀` (complexified; `Semisimple.simple_eigenvalue_first_order`,
  `Semisimple.semisimple_first_order_count`).
* `map_frame0`, `rootMultiplicity_frame0`, `block_sub_frame0` — the frame `diag(−I, E)`:
  complexification, root multiplicities away from `−1`, block difference.
* `rootsIn_frame0`, `multiplier_count_of_near`, `simple_multiplier_of_near`,
  `semisimple_multipliers_of_near`, `norm_fromBlocks_le`.
* `block_multiplier_count`, `block_simple_multiplier`, `block_semisimple_multipliers`.
* `frame_multiplier_count`, `frame_simple_multiplier`, `averagingB_multiplier_count`.
* `frame_second_multiplier_count`, `averagingR2_multiplier_count`,
  `physicalR2_multiplier_count`, `orbit_multiplier_count`, `smooth_orbit_multiplier_count`.

Corrections.
None: an extension (the multiplicities left open away from `−1`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.Noncritical

open Matrix Complex Set Filter Topology Polynomial Metric
open scoped Matrix.Norms.Operator
open LinearAlgebra.SpectralCount (rootsIn)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## First-order rates near a real matrix -/

section Rates

variable {X : Type*} [Fintype X] [DecidableEq X]

@[tmio T, powerlib_foundation] private theorem norm_map_sub (Φ M₀ S₁ : Matrix X X ℝ) (ε : ℝ) :
    ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ) - (ε : ℂ) • S₁.map (algebraMap ℝ ℂ)‖ =
      ‖Φ - M₀ - ε • S₁‖ := by
  have e1 : Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ) -
      (ε : ℂ) • S₁.map (algebraMap ℝ ℂ) = (Φ - M₀ - ε • S₁).map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [e1, LTI.norm_map_algebraMap]

/-- **A simple eigenvalue to first order, real matrices.** Let `e` be a simple eigenvalue of the
complexified `M₀` (`M₀ r = e r`, `l M₀ = e l`, `l r = 1`). There are `ρ > 0` and `K` such that for
all small `ε > 0` every real `Φ` with `‖Φ − M₀ − εS₁‖ ≤ Cε²` has exactly one eigenvalue `μ` in
`B(e, ρ)`, with `|μ − (e + ε l S₁ r)| ≤ Kε²` (`Semisimple.simple_eigenvalue_first_order`). -/
@[tmio T, powerlib_foundation] theorem simple_of_expansion {M₀ S₁ : Matrix X X ℝ} {e : ℂ}
    {r l : X → ℂ} (hr : M₀.map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* M₀.map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix X X ℝ,
      ‖Φ - M₀ - ε • S₁‖ ≤ C * ε ^ 2 →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
        ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (S₁.map (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤ K * ε ^ 2 := by
  obtain ⟨ρ, hρ, h⟩ := LinearAlgebra.Semisimple.simple_eigenvalue_first_order hr hl hlr hsimple
    (S₁.map (algebraMap ℝ ℂ)) hC
  refine ⟨ρ, (∑ i, ‖l i‖) * (‖r‖ * C + ‖LinearAlgebra.Semisimple.reducedResolvent
    (M₀.map (algebraMap ℝ ℂ)) e (replicateCol Unit r) (replicateRow Unit l)‖ *
      ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1) * (‖S₁.map (algebraMap ℝ ℂ)‖ + C) ^ 2), hρ, ?_⟩
  filter_upwards [h] with ε hε
  intro Φ hΦ
  exact hε _ (by rw [norm_map_sub]; exact hΦ)

/-- **A semisimple eigenvalue to first order, real matrices.** Let `e` be a semisimple eigenvalue
of the complexified `M₀` of multiplicity `m` (`M₀ V = eV`, `W M₀ = eW`, `W V = I`) and let no
eigenvalue of `W S₁ V` lie on `|ζ − ν| = ρ'`. For all small `ε > 0` every real `Φ` with
`‖Φ − M₀ − εS₁‖ ≤ Cε²` has in `B(e + εν, ερ')` as many eigenvalues as `W S₁ V` in `B(ν, ρ')`
(`Semisimple.semisimple_first_order_count`). -/
@[tmio T, powerlib_foundation] theorem semisimple_of_expansion {m : Type*} [Fintype m]
    [DecidableEq m] {M₀ S₁ : Matrix X X ℝ} {e : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hEV : M₀.map (algebraMap ℝ ℂ) * V = e • V) (hWE : W * M₀.map (algebraMap ℝ ℂ) = e • W)
    (hWV : W * V = 1)
    (hmult : (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m) {C : ℝ}
    (hC : 0 ≤ C) {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * S₁.map (algebraMap ℝ ℂ) * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix X X ℝ, ‖Φ - M₀ - ε • S₁‖ ≤ C * ε ^ 2 →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
        rootsIn (W * S₁.map (algebraMap ℝ ℂ) * V).charpoly (ball ν ρ') := by
  have h := LinearAlgebra.Semisimple.semisimple_first_order_count hEV hWE hWV hmult
    (S₁.map (algebraMap ℝ ℂ)) hC hρ' hν
  filter_upwards [h] with ε hε
  intro Φ hΦ
  exact hε _ (by rw [norm_map_sub]; exact hΦ)

end Rates

/-! ## Perturbations of `diag(−I, E)` -/

section Generic

omit [Fintype Y] [DecidableEq Y] in
/-- The complexification of `diag(−I, E)` is `diag(−I, E_ℂ)`. -/
@[tmio T, powerlib_foundation] theorem map_frame0 (E : Matrix Y Y ℝ) :
    (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).map (algebraMap ℝ ℂ) =
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (E.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.fromBlocks_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

@[tmio T, powerlib_foundation] private theorem root_neg_one {β : ℂ}
    (h : (-1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot β) : β = -1 := by
  have h1 := LinearAlgebra.SpectralCount.norm_sub_le_of_isRoot_charpoly h (-1)
  rw [neg_one_smul, sub_self, norm_zero] at h1
  rw [← sub_eq_zero, ← norm_le_zero_iff, sub_neg_eq_add]
  simpa [sub_neg_eq_add] using h1

open Classical in
/-- **The multipliers of `diag(−I₂, E)`.** In every set `s`, `diag(−I₂, E)` has the eigenvalues
of `E` in `s` and, if `−1 ∈ s`, two more. -/
@[tmio T, powerlib_foundation] theorem rootsIn_frame0 (E : Matrix Y Y ℝ) (s : Set ℂ) :
    rootsIn ((fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).map (algebraMap ℝ ℂ)).charpoly s =
      rootsIn (E.map (algebraMap ℝ ℂ)).charpoly s + if (-1 : ℂ) ∈ s then 2 else 0 := by
  rw [map_frame0, Matrix.charpoly_fromBlocks_zero₁₂,
    LinearAlgebra.SpectralCount.rootsIn_mul ((Matrix.charpoly_monic _).mul
      (Matrix.charpoly_monic _)).ne_zero, add_comm]
  congr 1
  split_ifs with h
  · rw [LinearAlgebra.SpectralCount.rootsIn_eq_natDegree fun β hβ => (root_neg_one hβ) ▸ h,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · exact LinearAlgebra.SpectralCount.rootsIn_eq_zero fun z hz h0 => h ((root_neg_one h0) ▸ hz)

open Classical in
/-- **Counting the multipliers near `diag(−I₂, E)`.** For every disc `B(a, ρ)` whose boundary
circle contains neither `−1` nor an eigenvalue of `E`, and every `c`, for all small `ε > 0`
every real block matrix `Φ` with `‖Φ − diag(−I₂, E)‖ ≤ cε` has in `B(a, ρ)` exactly the
eigenvalues of `E` in `B(a, ρ)` plus, if `−1 ∈ B(a, ρ)`, two more (with algebraic multiplicity;
`SpectralCount.rootsIn_charpoly_ball_eq` with the resolvent bound of `diag(−I₂, E)` on the
circle, `SpectralCount.exists_resolvent_bound`). -/
@[tmio T, powerlib_foundation] theorem multiplier_count_of_near (E : Matrix Y Y ℝ) {a : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ (E.map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) (c : ℝ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ,
      ‖Φ - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ ≤ c * ε →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
        rootsIn (E.map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
          if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E with hM₀
  have hoff : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ (M₀.map (algebraMap ℝ ℂ)) := by
    intro z hz hzM
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hM₀, map_frame0,
      Matrix.charpoly_fromBlocks_zero₁₂, IsRoot, eval_mul, mul_eq_zero] at hzM
    rcases hzM with h | h
    · exact h1 ((root_neg_one h) ▸ hz)
    · exact hE z hz (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr h)
  obtain ⟨K, hK0, hK⟩ := LinearAlgebra.SpectralCount.exists_resolvent_bound _
    (isCompact_sphere a ρ) hoff
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((K + 1) * (|c| + 1)) by positivity)] with
    ε ⟨hε0, hεlt⟩
  intro Φ hΦ
  rw [← rootsIn_frame0]
  refine LinearAlgebra.SpectralCount.rootsIn_charpoly_ball_eq hρ hK ?_
  have e1 : Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ) = (Φ - M₀).map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [e1, LTI.norm_map_algebraMap]
  rw [lt_div_iff₀ (by positivity)] at hεlt
  have hc : c * ε ≤ |c| * ε := mul_le_mul_of_nonneg_right (le_abs_self c) hε0.le
  calc K * ‖Φ - M₀‖ ≤ K * (|c| * ε) := mul_le_mul_of_nonneg_left (hΦ.trans hc) hK0
    _ ≤ (K + 1) * ((|c| + 1) * ε) := by
        gcongr
        · linarith
        · linarith [abs_nonneg c]
    _ < 1 := by nlinarith

/-- Away from `−1`, the root multiplicities of the characteristic polynomial of `diag(−I, E)` are
those of `E`. -/
@[tmio T, powerlib_foundation] theorem rootMultiplicity_frame0 (E : Matrix Y Y ℝ)
    {e : ℂ} (he : e ≠ -1) :
    (((fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).map
      (algebraMap ℝ ℂ)).charpoly).rootMultiplicity e =
        (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e := by
  rw [map_frame0, Matrix.charpoly_fromBlocks_zero₁₂, rootMultiplicity_mul
    ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero,
    rootMultiplicity_eq_zero fun h => he (root_neg_one h), zero_add]

/-- **A simple eigenvalue of `E` gives one multiplier, to first order.** Let `E r = e r`,
`l E = e l`, `l r = 1` (complexified `E`), `e` a simple root of `charpoly E`, `e ≠ −1`. There are
`ρ > 0` and `K` such that for all small `ε > 0` every real block matrix `Φ` with
`‖Φ − diag(−I₂, E) − εM₁‖ ≤ Cε²` has exactly one eigenvalue `μ` in `B(e, ρ)`, and
`|μ − (e + ε l (M₁)₂₂ r)| ≤ Kε²` (`simple_of_expansion` for the simple eigenvalue `e` of
`diag(−I₂, E)`, eigenvectors `(0, r)`, `(0, l)`). -/
@[tmio T, powerlib_foundation] theorem simple_multiplier_of_near {E : Matrix Y Y ℝ} {e : ℂ}
    {r l : Y → ℂ} (hr : E.map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* E.map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) (he : e ≠ -1)
    (M₁ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ,
      ‖Φ - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E - ε • M₁‖ ≤ C * ε ^ 2 →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
        ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (M₁.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤
            K * ε ^ 2 := by
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E with hM₀
  set r' : Fin 2 ⊕ Y → ℂ := Sum.elim 0 r with hr'
  set l' : Fin 2 ⊕ Y → ℂ := Sum.elim 0 l with hl'
  have hr0 : M₀.map (algebraMap ℝ ℂ) *ᵥ r' = e • r' := by
    rw [hM₀, map_frame0]
    funext i
    rcases i with i | i
    · simp [hr', Matrix.fromBlocks_mulVec]
    · simp only [hr', Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.smul_apply]
      rw [show (Sum.elim 0 r ∘ Sum.inl : Fin 2 → ℂ) = 0 from rfl,
        show (Sum.elim 0 r ∘ Sum.inr : Y → ℂ) = r from rfl, hr]
      simp
  have hl0 : l' ᵥ* M₀.map (algebraMap ℝ ℂ) = e • l' := by
    rw [hM₀, map_frame0]
    funext j
    rcases j with j | j
    · simp [hl', Matrix.vecMul, dotProduct, Fintype.sum_sum_type, fromBlocks]
    · have := congrFun hl j
      simpa [hl', Matrix.vecMul, dotProduct, Fintype.sum_sum_type, fromBlocks] using this
  have hlr0 : l' ⬝ᵥ r' = 1 := by
    rw [← hlr]; simp [hl', hr', dotProduct, Fintype.sum_sum_type]
  have hs0 : (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1 := by
    rw [hM₀, rootMultiplicity_frame0 E he, hsimple]
  obtain ⟨ρ, K, hρ, h⟩ := simple_of_expansion (S₁ := M₁) hr0 hl0 hlr0 hs0 hC
  refine ⟨ρ, K, hρ, ?_⟩
  filter_upwards [h] with ε hε
  intro Φ hΦ
  obtain ⟨hcount, hloc⟩ := hε Φ hΦ
  have hcoef : l' ⬝ᵥ (M₁.map (algebraMap ℝ ℂ) *ᵥ r') =
      l ⬝ᵥ (M₁.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ r) := by
    simp [hl', hr', dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₂₂]
  refine ⟨hcount, fun μ hμ hμb => ?_⟩
  have := hloc μ hμ hμb
  rwa [hcoef] at this

/-- **A semisimple eigenvalue of `E`: first-order count of its multipliers.** Let `e ≠ −1` be a
semisimple eigenvalue of the complexified `E` of multiplicity `m` (`E V = e V`, `W E = e W`,
`W V = I`, root multiplicity `m`), and let no eigenvalue of the compressed matrix `W (M₁)₂₂ V`
lie on the circle `|ζ − ν| = ρ'`. For all small `ε > 0` every real block matrix `Φ` with
`‖Φ − diag(−I₂, E) − εM₁‖ ≤ Cε²` has in `B(e + εν, ερ')` as many eigenvalues as `W (M₁)₂₂ V` in
`B(ν, ρ')` (`semisimple_of_expansion` for `diag(−I₂, E)`, with `(0; V)`, `(0, W)`). -/
@[tmio T, powerlib_foundation] theorem semisimple_multipliers_of_near {m : Type*} [Fintype m]
    [DecidableEq m] {E : Matrix Y Y ℝ} {e : ℂ} {V : Matrix Y m ℂ} {W : Matrix m Y ℂ}
    (hEV : E.map (algebraMap ℝ ℂ) * V = e • V) (hWE : W * E.map (algebraMap ℝ ℂ) = e • W)
    (hWV : W * V = 1)
    (hmult : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    (he : e ≠ -1) (M₁ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {C : ℝ} (hC : 0 ≤ C) {ν : ℂ}
    {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * M₁.toBlocks₂₂.map (algebraMap ℝ ℂ) * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ,
      ‖Φ - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E - ε • M₁‖ ≤ C * ε ^ 2 →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
        rootsIn (W * M₁.toBlocks₂₂.map (algebraMap ℝ ℂ) * V).charpoly (ball ν ρ') := by
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E with hM₀
  set V' : Matrix (Fin 2 ⊕ Y) m ℂ := Matrix.fromRows 0 V with hV'
  set W' : Matrix m (Fin 2 ⊕ Y) ℂ := Matrix.fromCols 0 W with hW'
  have hEV' : M₀.map (algebraMap ℝ ℂ) * V' = e • V' := by
    rw [hM₀, map_frame0, hV', Matrix.fromBlocks_mul_fromRows, hEV]
    ext (i | i) j <;> simp
  have hWE' : W' * M₀.map (algebraMap ℝ ℂ) = e • W' := by
    rw [hM₀, map_frame0, hW', Matrix.fromCols_mul_fromBlocks, hWE]
    ext i (j | j) <;> simp
  have hWV' : W' * V' = 1 := by
    rw [hW', hV', Matrix.fromCols_mul_fromRows, hWV]; simp
  have hmult' : (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m := by
    rw [hM₀, rootMultiplicity_frame0 E he, hmult]
  have hcomp : W' * M₁.map (algebraMap ℝ ℂ) * V' = W * M₁.toBlocks₂₂.map (algebraMap ℝ ℂ) * V := by
    rw [hW', hV', ← Matrix.fromBlocks_toBlocks (M₁.map (algebraMap ℝ ℂ)),
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero]
    rfl
  have h := semisimple_of_expansion (S₁ := M₁) hEV' hWE' hWV' hmult' hC hρ'
    (by rw [hcomp]; exact hν)
  rw [hcomp] at h
  exact h

@[tmio T, powerlib_foundation] private theorem row_le_nnnorm {p q : Type*} [Fintype p] [Fintype q]
    (X : Matrix p q ℝ) (i : p) : ∑ j, ‖X i j‖₊ ≤ ‖X‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  exact Finset.le_sup (f := fun i => ∑ j, ‖X i j‖₊) (Finset.mem_univ i)

/-- The operator `L∞` norm of a block matrix is at most the sum of the norms of its blocks. -/
@[tmio T, powerlib_foundation] theorem norm_fromBlocks_le {l m n o : Type*} [Fintype l]
    [Fintype m] [Fintype n] [Fintype o] (A : Matrix n l ℝ) (B : Matrix n m ℝ)
    (C : Matrix o l ℝ) (D : Matrix o m ℝ) :
    ‖fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have h : ‖fromBlocks A B C D‖₊ ≤ ‖A‖₊ + ‖B‖₊ + ‖C‖₊ + ‖D‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => ?_
    rcases i with i | i
    · rw [Fintype.sum_sum_type]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂]
      have h1 := row_le_nnnorm A i
      have h2 := row_le_nnnorm B i
      calc ∑ j, ‖A i j‖₊ + ∑ j, ‖B i j‖₊ ≤ ‖A‖₊ + ‖B‖₊ := add_le_add h1 h2
        _ ≤ _ := le_add_right (le_add_right le_rfl)
    · rw [Fintype.sum_sum_type]
      simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      have h1 := row_le_nnnorm C i
      have h2 := row_le_nnnorm D i
      calc ∑ j, ‖C i j‖₊ + ∑ j, ‖D i j‖₊ ≤ ‖C‖₊ + ‖D‖₊ := add_le_add h1 h2
        _ ≤ _ := by
            rw [add_assoc _ ‖C‖₊]
            exact le_add_left le_rfl
  exact_mod_cast h

end Generic

/-! ## The block level -/

section Block

omit [Fintype Y] [DecidableEq Y] in
/-- `[[P, Q], [R, S]] − diag(−I, E) = [[P + I, Q], [R, S − E]]`. -/
@[tmio T, powerlib_foundation] theorem block_sub_frame0 (P : Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S E : Matrix Y Y ℝ) :
    fromBlocks P Q R S - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E =
      fromBlocks (P + 1) Q R (S - E) := by
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg]

open Classical in
/-- **Every multiplier of a block monodromy is counted.** For `Φ = [[P, Q], [R, S]]` with
`P = −(I + εT M + ε² N) + O(ε³)`, `Q = εQ₁ + O(ε²)`, `R = εR₁ + O(ε²)`, `S = E + O(ε)` (constant
`C`; no condition on `M`, `E`) and every disc `B(a, ρ)` whose boundary avoids `−1` and the
eigenvalues of `E`: for all small `ε > 0` the number of multipliers in `B(a, ρ)`, with
multiplicity, is that of the eigenvalues of `E` plus `2` if `−1 ∈ B(a, ρ)` (`‖Φ − diag(−I, E)‖ =
O(ε)`, `multiplier_count_of_near`). With `ClusterMultiplicity.block_cluster_simple` (on the
boundary): the two multipliers near `−1` are `μ_c`, `μ_o`, simple, and all others are counted
by `E`. -/
@[tmio T, powerlib_foundation] theorem block_multiplier_count {T : ℝ}
    {M N : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ : Matrix (Fin 2) Y ℝ} {R₁ : Matrix Y (Fin 2) ℝ}
    {E : Matrix Y Y ℝ} {C : ℝ} (hC : 0 ≤ C) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ (E.map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 → ‖Q - ε • Q₁‖ ≤ C * ε ^ 2 →
      ‖R - ε • R₁‖ ≤ C * ε ^ 2 → ‖S - E‖ ≤ C * ε →
      rootsIn ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
        rootsIn (E.map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
          if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  set c := (C + |T| * ‖M‖ + ‖N‖) + (‖Q₁‖ + C) + (‖R₁‖ + C) + C with hc
  filter_upwards [multiplier_count_of_near E hρ hE h1 c, Ioo_mem_nhdsGT one_pos] with
    ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS
  refine hε _ ?_
  rw [block_sub_frame0]
  refine (norm_fromBlocks_le _ _ _ _).trans ?_
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  have hP1 : ‖P + 1‖ ≤ (C + |T| * ‖M‖ + ‖N‖) * ε := by
    have e : P + 1 = (P + 1 + (ε * T) • M + ε ^ 2 • N) - (ε * T) • M - ε ^ 2 • N := by abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hP le_rfl))
      le_rfl) |>.trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul,
      abs_of_pos hε0]
    nlinarith [norm_nonneg M, norm_nonneg N, abs_nonneg T, mul_le_mul_of_nonneg_left hε3 hC,
      mul_le_mul_of_nonneg_left hε2 (norm_nonneg N)]
  have hQ1 : ‖Q‖ ≤ (‖Q₁‖ + C) * ε := by
    have e : Q = (Q - ε • Q₁) + ε • Q₁ := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [mul_le_mul_of_nonneg_left hε2 hC]
  have hR1 : ‖R‖ ≤ (‖R₁‖ + C) * ε := by
    have e : R = (R - ε • R₁) + ε • R₁ := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [mul_le_mul_of_nonneg_left hε2 hC]
  rw [hc]
  nlinarith

@[tmio T, powerlib_foundation] private theorem block_first_order {T : ℝ}
    {M N : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ : Matrix (Fin 2) Y ℝ} {R₁ : Matrix Y (Fin 2) ℝ}
    {E S₁ : Matrix Y Y ℝ} {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {P : Matrix (Fin 2) (Fin 2) ℝ} {Q : Matrix (Fin 2) Y ℝ} {R : Matrix Y (Fin 2) ℝ}
    {S : Matrix Y Y ℝ} (hP : ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3)
    (hQ : ‖Q - ε • Q₁‖ ≤ C * ε ^ 2) (hR : ‖R - ε • R₁‖ ≤ C * ε ^ 2)
    (hS : ‖S - E - ε • S₁‖ ≤ C * ε ^ 2) :
    ‖fromBlocks P Q R S - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E -
      ε • fromBlocks (-(T • M)) Q₁ R₁ S₁‖ ≤ (4 * C + ‖N‖) * ε ^ 2 := by
  have e1 : fromBlocks P Q R S - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E -
      ε • fromBlocks (-(T • M)) Q₁ R₁ S₁ =
      fromBlocks (P + 1 + (ε * T) • M + ε ^ 2 • N - ε ^ 2 • N) (Q - ε • Q₁) (R - ε • R₁)
        (S - E - ε • S₁) := by
    ext (i | i) (j | j) <;> simp [Matrix.sub_apply, Matrix.add_apply, fromBlocks]
    ring
  rw [e1]
  refine (norm_fromBlocks_le _ _ _ _).trans ?_
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hN2 : ‖ε ^ 2 • N‖ = ε ^ 2 * ‖N‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖P + 1 + (ε * T) • M + ε ^ 2 • N - ε ^ 2 • N‖ ≤ C * ε ^ 3 + ε ^ 2 * ‖N‖ :=
    (norm_sub_le _ _).trans (add_le_add hP hN2.le)
  nlinarith [mul_le_mul_of_nonneg_left hε3 hC]

/-- **A simple eigenvalue of `E`: one multiplier at `e + ε l S₁ r + O(ε²)`.** For
`Φ = [[P, Q], [R, S]]` with `P = −(I + εT M + ε² N) + O(ε³)`, `Q = εQ₁ + O(ε²)`,
`R = εR₁ + O(ε²)`, `S = E + εS₁ + O(ε²)` and a simple eigenvalue `e ≠ −1` of the complexified
`E` (`E r = e r`, `l E = e l`, `l r = 1`): there are `ρ > 0` and `K` such that for all small
`ε > 0` exactly one multiplier lies in `B(e, ρ)`, and it is within `Kε²` of `e + ε l S₁ r`
(`simple_multiplier_of_near` with `M₁ = [[−T M, Q₁], [R₁, S₁]]`). -/
@[tmio T, powerlib_foundation] theorem block_simple_multiplier {T : ℝ}
    {M N : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ : Matrix (Fin 2) Y ℝ} {R₁ : Matrix Y (Fin 2) ℝ}
    {E S₁ : Matrix Y Y ℝ} {C : ℝ} (hC : 0 ≤ C) {e : ℂ} {r l : Y → ℂ}
    (hr : E.map (algebraMap ℝ ℂ) *ᵥ r = e • r) (hl : l ᵥ* E.map (algebraMap ℝ ℂ) = e • l)
    (hlr : l ⬝ᵥ r = 1) (hsimple : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1)
    (he : e ≠ -1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 → ‖Q - ε • Q₁‖ ≤ C * ε ^ 2 →
      ‖R - ε • R₁‖ ≤ C * ε ^ 2 → ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 →
      rootsIn ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
        ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (S₁.map (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤ K * ε ^ 2 := by
  obtain ⟨ρ, K, hρ, h⟩ := simple_multiplier_of_near hr hl hlr hsimple he
    (fromBlocks (-(T • M)) Q₁ R₁ S₁) (C := 4 * C + ‖N‖) (by positivity)
  refine ⟨ρ, K, hρ, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS
  have h2 := hε _ (block_first_order hC hε0 hε1 hP hQ hR hS)
  rwa [Matrix.toBlocks_fromBlocks₂₂] at h2

/-- **A semisimple eigenvalue of `E`: its multipliers to first order.** Under the expansions of
`block_simple_multiplier`, for a semisimple eigenvalue `e ≠ −1` of the complexified `E` of
multiplicity `m` (`E V = e V`, `W E = e W`, `W V = I`) and a circle `|ζ − ν| = ρ'` free of
eigenvalues of `W S₁ V`: for all small `ε > 0` the number of multipliers in `B(e + εν, ερ')` is
that of the eigenvalues of `W S₁ V` in `B(ν, ρ')`, with multiplicity. -/
@[tmio T, powerlib_foundation] theorem block_semisimple_multipliers {m : Type*} [Fintype m]
    [DecidableEq m] {T : ℝ} {M N : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ : Matrix (Fin 2) Y ℝ}
    {R₁ : Matrix Y (Fin 2) ℝ} {E S₁ : Matrix Y Y ℝ} {C : ℝ} (hC : 0 ≤ C) {e : ℂ}
    {V : Matrix Y m ℂ} {W : Matrix m Y ℂ} (hEV : E.map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * E.map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    (he : e ≠ -1) {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * S₁.map (algebraMap ℝ ℂ) * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 → ‖Q - ε • Q₁‖ ≤ C * ε ^ 2 →
      ‖R - ε • R₁‖ ≤ C * ε ^ 2 → ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 →
      rootsIn ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
        rootsIn (W * S₁.map (algebraMap ℝ ℂ) * V).charpoly (ball ν ρ') := by
  have h := semisimple_multipliers_of_near hEV hWE hWV hmult he
    (fromBlocks (-(T • M)) Q₁ R₁ S₁) (C := 4 * C + ‖N‖) (by positivity) hρ'
    (by rw [Matrix.toBlocks_fromBlocks₂₂]; exact hν)
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS
  rw [hε _ (block_first_order hC hε0 hε1 hP hQ hR hS), Matrix.toBlocks_fromBlocks₂₂]

end Block

/-! ## Frame monodromies and the `n`-state cores -/

section Frame

@[tmio T, powerlib_foundation] private theorem frame_near_one (E : Matrix Y Y ℝ)
    {Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} :
    ‖fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁) (E * Φ.toBlocks₂₂) -
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ ≤
        ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * ‖Φ - 1‖ := by
  rw [← BlockAveraging.fromBlocks_neg_one_mul,
      show fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * Φ -
    fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E =
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * (Φ - 1) by
    rw [Matrix.mul_sub, Matrix.mul_one]]
  exact norm_mul_le _ _

@[tmio T, powerlib_foundation] private theorem monodromy_near_one
    {A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hA : Continuous A) {a T : ℝ} (ha : 0 ≤ a)
    (hT : 0 ≤ T) (hAb : ∀ t, ‖A t‖ ≤ a) :
    ‖Periodic.monodromy A T 0 - 1‖ ≤
      a * (T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (a * T))) := by
  rw [Periodic.monodromy, zero_add]
  have h := Averaging.norm_transition_sub_one_le hA hAb ha hT
  calc _ ≤ a * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (a * T)) := h
    _ = _ := by ring

open Classical in
/-- **Every multiplier of a frame monodromy is counted.** Let the monodromy of `X ε` be
`diag(−I, E) Φ_z(T)`, `Φ_z` the transition matrix of `ż = εF(t) z` (`F` continuous, `‖F‖ ≤ M_F`,
`T ≥ 0`, `0 < ε ≤ 1`). For every disc `B(a, ρ)` whose boundary avoids `−1` and `σ(E)`, for all
small `ε > 0` the multipliers in `B(a, ρ)` are those of `E` plus two if `−1 ∈ B(a, ρ)`, with
multiplicity (`‖Φ_z(T) − I‖ ≤ ε M_F T ‖I‖ e^{M_F T}`, `multiplier_count_of_near`). -/
@[tmio T, powerlib_foundation] theorem frame_multiplier_count
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hF : Continuous F) {MF : ℝ} (hM0 : 0 ≤ MF) (hM : ∀ t, ‖F t‖ ≤ MF)
    {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ (E.map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
        rootsIn (E.map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
          if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  set c := ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
    (MF * (T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))) with hc
  filter_upwards [multiplier_count_of_near E hρ hE h1 c, Ioo_mem_nhdsGT one_pos] with
    ε hε ⟨hε0, hε1⟩
  refine hε _ ?_
  rw [hmono ε hε0 hε1.le]
  refine (frame_near_one E).trans ?_
  have hb := monodromy_near_one (A := fun t => ε • F t) (by fun_prop)
    (mul_nonneg hε0.le hM0) hT (fun t => by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]; exact mul_le_mul_of_nonneg_left (hM t) hε0.le)
  have hexp : Real.exp (ε * MF * T) ≤ Real.exp (MF * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM0 hT])
  calc ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
        ‖Periodic.monodromy (fun t => ε • F t) T 0 - 1‖
      ≤ ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * MF * (T *
          (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (ε * MF * T)))) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * MF * (T *
          (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))) := by gcongr
    _ = c * ε := by rw [hc]; ring

/-- **A simple eigenvalue of `E`: one frame multiplier, to first order.** Under the hypotheses of
`frame_multiplier_count`, for a simple eigenvalue `e ≠ −1` of the complexified `E`
(`E r = e r`, `l E = e l`, `l r = 1`) there are `ρ > 0` and `K` such that for all small `ε > 0`
exactly one multiplier lies in `B(e, ρ)`, within `Kε²` of `e + ε l E (∫₀ᵀ F)₂₂ r`
(`Φ_z(T) = I + ε ∫₀ᵀ F + O(ε²)`, `Averaging.norm_transition_sub_integral_le`). -/
@[tmio T, powerlib_foundation] theorem frame_simple_multiplier
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hF : Continuous F) {MF : ℝ} (hM0 : 0 ≤ MF) (hM : ∀ t, ‖F t‖ ≤ MF)
    {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    {e : ℂ} {r l : Y → ℂ} (hr : E.map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* E.map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) (he : e ≠ -1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
        ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ ((E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂).map
          (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤ K * ε ^ 2 := by
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E with hM₀
  set M₁ := M₀ * ∫ t in (0 : ℝ)..T, F t with hM₁
  have hM₁b : M₁.toBlocks₂₂ = E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂ := by
    rw [hM₁, hM₀, BlockAveraging.fromBlocks_neg_one_mul, Matrix.toBlocks_fromBlocks₂₂]
  set c := ‖M₀‖ * (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
    Real.exp (MF * T)))) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨ρ, K, hρ, h⟩ := simple_multiplier_of_near hr hl hlr hsimple he M₁ hc0
  refine ⟨ρ, K, hρ, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  rw [← hM₁b]
  refine hε _ ?_
  rw [hmono ε hε0 hε1.le, ← BlockAveraging.fromBlocks_neg_one_mul, ← hM₀]
  set Φ := Periodic.monodromy (fun t => ε • F t) T 0 with hΦ
  have e1 : M₀ * Φ - M₀ - ε • M₁ = M₀ * (Φ - 1 - ∫ t in (0 : ℝ)..T, ε • F t) := by
    rw [intervalIntegral.integral_smul, hM₁, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul]
  rw [e1]
  refine (norm_mul_le _ _).trans ?_
  have hb := Averaging.norm_transition_sub_integral_le (A := fun t => ε • F t)
    (by fun_prop) (M := ε * MF) (fun t => by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]; exact mul_le_mul_of_nonneg_left (hM t) hε0.le)
    (mul_nonneg hε0.le hM0) hT
  rw [← zero_add T, ← Periodic.monodromy, zero_add, ← hΦ] at hb
  have hexp : Real.exp (ε * MF * T) ≤ Real.exp (MF * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM0 hT])
  calc ‖M₀‖ * ‖Φ - 1 - ∫ t in (0 : ℝ)..T, ε • F t‖
      ≤ ‖M₀‖ * (ε * MF * T * (ε * MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
          Real.exp (ε * MF * T)))) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖M₀‖ * (ε * MF * T * (ε * MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
          Real.exp (MF * T)))) := by gcongr
    _ = c * ε ^ 2 := by rw [hc]; ring

open TwoToOne (left right)
open Transform (rot)
open BlockAveraging (fullN Fzc expS Psi)

open Classical in
/-- **Every multiplier of the `n`-state core with a first-order shift is counted.** For
`BlockAveraging.fullN s d ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`; `B = 0` is the core without
shift; no boundary or stability condition) and every disc `B(a, ρ)` whose boundary avoids `−1`
and `σ(e^{TA_s})`: for all small
`ε > 0` the Floquet multipliers in `B(a, ρ)` are the eigenvalues of `e^{TA_s}` there plus two if
`−1 ∈ B(a, ρ)`, with multiplicity. -/
@[tmio T, powerlib_foundation] theorem averagingB_multiplier_count {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
      rootsIn ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
        if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, hM0, hM⟩ := BlockAveraging.exists_bound_Fzc s d ω hT.le As A B
  exact frame_multiplier_count (X := fullN s d ω As A B 0) hT.le
    (BlockAveraging.continuous_Fzc s d ω _ As A B) hM0 hM
    (fun ε _ _ => BlockAveraging.monodromy_fullB_frame s d hω As A B ε) hρ hE h1

end Frame

/-! ## The forced-orbit levels -/

section Forced

open Classical in
/-- **Every multiplier is counted: frame monodromies with second-order data.** The monodromy of
`X ε` is `diag(−I, E) Φ_z(T)`, `Φ_z` the transition matrix of `ż = (εF + ε²G + ε³H_ε) z`
(continuous, bounded by `M_F`, `M_G`, `M_H` for `0 < ε ≤ ε₁`), the setting of
`ForcedOrbitCluster.frame_second_cluster_simple` without its boundary and stability conditions.
For every disc `B(a, ρ)` whose boundary avoids `−1` and `σ(E)`, for all small `ε > 0` the
multipliers in `B(a, ρ)` are those of `E` plus two if `−1 ∈ B(a, ρ)`. -/
@[tmio T, powerlib_foundation] theorem frame_second_multiplier_count
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {H : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH : ℝ} (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (H ε)) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hMH0 : 0 ≤ MH) (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG)
    (hMH : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖H ε t‖ ≤ MH) {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Periodic.monodromy (X ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₂))
    {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ (E.map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
        rootsIn (E.map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
          if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  set L := MF + MG + MH with hL
  have hL0 : 0 ≤ L := by positivity
  set c := ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
    (L * (T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)))) with hc
  filter_upwards [multiplier_count_of_near E hρ hE h1 c, Ioo_mem_nhdsGT (lt_min hε₁ one_pos)]
    with ε hε ⟨hε0, hεm⟩
  have hεe : ε ≤ ε₁ := hεm.le.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hεm.le.trans (min_le_right _ _)
  refine hε _ ?_
  rw [hmono ε hε0 hεe]
  refine (frame_near_one E).trans ?_
  have hHc := hH ε hε0 hεe
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  have hAb : ∀ t, ‖ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t‖ ≤ ε * L := fun t => by
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hε0.le,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hL]
    nlinarith [hMF t, hMG t, hMH ε hε0 hεe t, norm_nonneg (F t), norm_nonneg (G t),
      norm_nonneg (H ε t), mul_le_mul_of_nonneg_right hε2 hMG0,
      mul_le_mul_of_nonneg_right hε3 hMH0]
  have hb := monodromy_near_one (A := fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t)
    (by fun_prop) (mul_nonneg hε0.le hL0) hT hAb
  have hexp : Real.exp (ε * L * T) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0 hT])
  calc ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
        ‖Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0 - 1‖
      ≤ ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * L * (T *
          (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (ε * L * T)))) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * L * (T *
          (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)))) := by gcongr
    _ = c * ε := by rw [hc]; ring

open TwoToOne (left right)
open Transform (rot)
open BlockAveraging (fullN Fzc Gzc Gz expS Psi PsiInv shiftRe shiftIm clampT)
open RemainderSecond (frameConj)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Every multiplier is counted: the `n`-state core with an expanded remainder.** For
`BlockAveraging.fullN s d ω A_s A B R`, `R ε t = R₂(t) + ε R₃,ε(t)` (`R₂` continuous, `R₃,ε`
continuous and bounded for `0 < ε ≤ ε₁`; no boundary or stability condition), `T = 2π/ω`, and
every disc whose boundary avoids `−1` and `σ(e^{TA_s})`: for all small `ε > 0` the multipliers
in the disc are the eigenvalues of `e^{TA_s}` there plus two if it contains `−1`. -/
@[tmio T, powerlib_foundation] theorem averagingR2_multiplier_count {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {R₂ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {R₃ : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {ε₁ CR : ℝ} (hε₁ : 0 < ε₁)
    (hR₂ : Continuous R₂) (hR₃c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₃ ε))
    (hR₃b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₃ ε t‖ ≤ CR) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fullN s d ω As A B (fun ε t => R₂ t + ε • R₃ ε t) ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
      rootsIn ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
        if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, hMF0, hMF⟩ := BlockAveraging.exists_bound_Fzc s d ω hT.le As A B
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hR₂.continuousOn
  set MG := CP * max C2 0 * CP with hMG
  set MH := CP * max CR 0 * CP with hMH
  have hMG0 : 0 ≤ MG := by positivity
  have hMH0 : 0 ≤ MH := by positivity
  have hG : ∀ t, ‖frameConj ω T As R₂ t‖ ≤ MG := fun t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t ht => (hC2 t ht).trans (le_max_left _ _)) t
  have hH : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖frameConj ω T As (R₃ ε) t‖ ≤ MH := fun ε h0 h1 t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t _ => (hR₃b ε h0 h1 t).trans (le_max_left _ _)) t
  have hpsiT : Psi ω As T = fromBlocks (-1) 0 0 (expS As T) := by
    have h : ω * T / 2 = Real.pi := by rw [hTdef]; field_simp
    rw [BlockAveraging.Psi, h]
    congr 1
    simp [Transform.rot_eq_cos_add_sin_J]
  have hmono : ∀ ε, 0 < ε → ε ≤ ε₁ →
      Periodic.monodromy (fullN s d ω As A B (fun ε t => R₂ t + ε • R₃ ε t) ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • Fzc s d ω T As A B t + ε ^ 2 • frameConj ω T As R₂ t +
          ε ^ 3 • frameConj ω T As (R₃ ε) t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • Fzc s d ω T As A B t + ε ^ 2 • frameConj ω T As R₂ t +
          ε ^ 3 • frameConj ω T As (R₃ ε) t) T 0).toBlocks₁₂)
        (expS As T * (Periodic.monodromy (fun t => ε • Fzc s d ω T As A B t +
          ε ^ 2 • frameConj ω T As R₂ t + ε ^ 3 • frameConj ω T As (R₃ ε) t) T 0).toBlocks₂₁)
        (expS As T * (Periodic.monodromy (fun t => ε • Fzc s d ω T As A B t +
          ε ^ 2 • frameConj ω T As R₂ t + ε ^ 3 • frameConj ω T As (R₃ ε) t) T 0).toBlocks₂₂) := by
    intro ε h0 h1
    have hRc : Continuous ((fun ε t => R₂ t + ε • R₃ ε t) ε) :=
      hR₂.add ((hR₃c ε h0 h1).const_smul ε)
    have hfz : (fun t => ε • (Fzc s d ω T As A B t + ε • Gzc ω T As (fun ε t => R₂ t + ε • R₃ ε t) ε
        t)) =
        fun t => ε • Fzc s d ω T As A B t + ε ^ 2 • frameConj ω T As R₂ t +
          ε ^ 3 • frameConj ω T As (R₃ ε) t := by
      funext t
      simp only [Gzc, Gz, frameConj, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      module
    rw [Periodic.monodromy, zero_add, BlockAveraging.transition_fullN s d ω hT.le As A B _ ε hRc,
      hfz, hpsiT]
    set Φ := Periodic.transition (fun t => ε • Fzc s d ω T As A B t +
      ε ^ 2 • frameConj ω T As R₂ t + ε ^ 3 • frameConj ω T As (R₃ ε) t) T 0 with hΦ
    rw [Periodic.monodromy, zero_add, ← hΦ, ← fromBlocks_toBlocks Φ, fromBlocks_multiply]
    simp
  exact frame_second_multiplier_count hT.le hε₁ (BlockAveraging.continuous_Fzc s d ω T As A B)
    (RemainderSecond.continuous_frameConj ω T As hR₂)
    (fun ε h0 h1 => RemainderSecond.continuous_frameConj ω T As (hR₃c ε h0 h1))
    hMF0 hMG0 hMH0 hMF hG hH hmono hρ hE h1

end Forced

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

open TwoToOne (left right)
open Transform (complexSymm)
open BlockAveraging (fullN expS physJ physLeft physRight)
open TwoToOne (modReal)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Every multiplier is counted: physical coordinates.** For the variational matrix
`BlockAveraging.physJ A₀ᶜ A₀' A₁ (R₂ + εR₃) ω ε` in physical coordinates
(`Q A₀ᶜ P = diag(complexSymm(0, ω/2), A_s)`, `P Q = I = Q P`; no boundary or stability condition),
`T = 2π/ω`: for every disc whose boundary avoids `−1` and `σ(e^{TA_s})`, for all small `ε > 0`
the multipliers in the disc are the eigenvalues of `e^{TA_s}` there plus two if it contains
`−1` (the monodromy is `P Φ Q` with `Φ` that of `averagingR2_multiplier_count`, and conjugate
matrices have the same characteristic polynomial, `ForcedOrbitCluster.charpoly_conj_eq`). -/
@[tmio T, powerlib_foundation] theorem physicalR2_multiplier_count {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R₂ : ℝ → Matrix X X ℝ} {R₃ : ℝ → ℝ → Matrix X X ℝ} {ε₁ CR : ℝ}
    (hε₁ : 0 < ε₁) (hR₂ : Continuous R₂) (hR₃c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₃ ε))
    (hR₃b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₃ ε t‖ ≤ CR) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ z ∈ sphere a ρ, z ∉ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (h1 : (-1 : ℂ) ∉ sphere a ρ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (physJ A0c A0' A1 (fun ε t => R₂ t + ε • R₃ ε t) ω ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
      rootsIn ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
        if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  set B := Q * A0' * P with hBd
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  have hrem : (fun ε t => Q * (R₂ t + ε • R₃ ε t) * P) =
      fun ε t => (fun t => Q * R₂ t * P) t + ε • (fun ε t => Q * R₃ ε t * P) ε t := by
    funext ε t
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨hR₃c', hR₃b'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hR₃c hR₃b
  have hR₂' : Continuous (fun t => Q * R₂ t * P) :=
    (continuous_const.matrix_mul hR₂).matrix_mul continuous_const
  have h := averagingR2_multiplier_count (s := 0) (d := 0) hω As Am B hε₁ hR₂' hR₃c' hR₃b' hρ
    hE h1
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  have hfun : ∀ ε, physJ A0c A0' A1 (fun ε t => R₂ t + ε • R₃ ε t) ω ε = fun t =>
      P * fullN 0 0 ω As Am B (fun ε t => (fun t => Q * R₂ t * P) t +
        ε • (fun ε t => Q * R₃ ε t * P) ε t) ε t * Q := fun ε =>
    funext fun t => by rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 _ ε t, ← hrem]
  filter_upwards [h, Ioo_mem_nhdsGT hε₁] with ε hε ⟨hε0, hεe⟩
  have hRc : Continuous ((fun ε t => (fun t => Q * R₂ t * P) t +
      ε • (fun ε t => Q * R₃ ε t * P) ε t) ε) := hR₂'.add ((hR₃c' ε hε0 hεe.le).const_smul ε)
  have hchar : ((Periodic.monodromy
      (physJ A0c A0' A1 (fun ε t => R₂ t + ε • R₃ ε t) ω ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)).charpoly = ((Periodic.monodromy (fullN 0 0 ω As Am B
          (fun ε t => (fun t => Q * R₂ t * P) t + ε • (fun ε t => Q * R₃ ε t * P) ε t) ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly := by
    rw [hfun, Periodic.monodromy, zero_add, BlockAveraging.transition_conj
      (BlockAveraging.continuous_fullN _ _ _ _ _ _ _ _ hRc) hPQ hQP hT,
      ForcedOrbitCluster.charpoly_conj_eq hPQ hQP, Periodic.monodromy, zero_add]
  rw [hchar]
  exact hε

open ForcedOrbitSecond (orbitMixed)

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Every multiplier is counted: the forced orbit.** For the forced system
`ẏ = A y + ε b(t) + N_ε(t, y)` under the hypotheses of
`ForcedOrbitCluster.orbit_cluster_simple` without its boundary and stability conditions (the
orbit and its variational expansion, `ForcedOrbitSecond.orbit_variational_second`): there is
`c ≥ 0` such that for all small `ε > 0` a `T`-periodic orbit with `‖y‖ ≤ cε` exists, and for
every disc `B(a, ρ)` whose boundary avoids `−1` and `σ(e^{TA_s})`, for all small `ε > 0` the
variational equation `ξ̇ = J_f(ε, t, y(t)) ξ` along every such orbit has in `B(a, ρ)` the
eigenvalues of `e^{TA_s}` there plus two multipliers if `−1 ∈ B(a, ρ)`, with multiplicity. -/
@[tmio T, powerlib_foundation] theorem orbit_multiplier_count {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ₀ ε0 : ℝ} (hK : 0 ≤ K) (hρ₀ : 0 < ρ₀) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ₀))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ₀ → ‖y2‖ ≤ ρ₀ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ₀))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ₀ → ‖y'‖ ≤ ρ₀ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ B₂ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hB₂ : Continuous B₂)
    (hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t) - A - ε • A₁ t - ε ^ 2 • B₂ t‖ ≤ KJ * ε ^ 3)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (hlink : ∀ t, A₁ t = A0' + modReal A1 ω t) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ (a : ℂ) (ρ : ℝ), 0 < ρ →
        (∀ z ∈ sphere a ρ, z ∉ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))) →
        (-1 : ℂ) ∉ sphere a ρ →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
          (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
            (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
          rootsIn ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
            if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  obtain ⟨c, ε1, CR, hc, hε1, R₃, hR₃c, hR₃b, hmain⟩ :=
    ForcedOrbitSecond.orbit_variational_second hT hL hR hb hbp hK hρ₀ hε0 hNc hNp hN0 hNL h₁p
      h₁d h₂c h₂p hN₂ h₂yp h₂d hKJ hKD hDx hJc hJL hA₁ hB₂ hJ₂
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  have hR₂c : Continuous (fun t => Dx (y₂ t) + B₂ t) :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₂c).add hB₂
  have hJeq : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) →
      (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
      (fun t => Jf ε t (y t)) =
        physJ A A0' A1 (fun ε t => (Dx (y₂ t) + B₂ t) + ε • R₃ ε t) ω ε := by
    intro ε h0 h1 y hy1 hy2 hy3
    rw [(hmain ε h0 h1).2 y hy1 hy2 hy3]
    funext t
    simp only [physJ, BlockAveraging.physJ, hlink, smul_add, smul_smul]
    module
  refine ⟨c, hc, ?_, fun a ρ hρ hE h1 => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · have hph := physicalR2_multiplier_count hω hPQ hQP As hA0 A0' A1 hε1 hR₂c hR₃c hR₃b hρ hE h1
    filter_upwards [hph, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [hJeq ε h0 h1.le y hy1 hy2 hy3, hTω]
    exact hε

end Physical

section SmoothOrbit

variable {X : Type*} [Fintype X] [DecidableEq X]

open Metric
open Transform (complexSymm)
open BlockAveraging (expS physJ physLeft physRight)
open TwoToOne (modReal)
open ForcedOrbit (jacX matX smDx smB smN smJ smDu smA1 harm smooth_estimates smooth_link
  exists_minv_of_modal smN_rhs)
open ForcedOrbitSecond (orbitMixed smK smH2 smB2 smooth_h2_bound smooth_B2_bound smooth_jac_lip
  continuous_smH2 continuous_smB2 smH2_periodic)


set_option maxHeartbeats 8000000 in
open Classical in
/-- **Every multiplier is counted: the forced orbit of a `C⁴` field.** Under the hypotheses of
`ForcedOrbitCluster.smooth_orbit_cluster_simple` without the boundary conditions (`F(x₀, w₀) = 0`,
drive `w₀ + εV̂ cos ωt`, state perturbation `εA₀'`, real modal coordinates with the pair `±jω/2`,
`ρ(e^{TA_s}) < 1`, `T = 2π/ω`): for all small `ε > 0` the forced orbit exists, and for every
disc `B(a, ρ)` whose boundary avoids `−1` and `σ(e^{TA_s})`, for all small `ε > 0` the
variational equation `ξ̇ = smJ(t, y(t)) ξ` along every such orbit has in `B(a, ρ)` the
eigenvalues of `e^{TA_s}` there plus two multipliers if `−1 ∈ B(a, ρ)`, with multiplicity
(`orbit_multiplier_count` on the estimates of `ForcedOrbit.smooth_estimates`). -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_multiplier_count
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 4 F q0)
    (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) ∧
      ∀ (a : ℂ) (ρ : ℝ), 0 < ρ →
        (∀ z ∈ sphere a ρ, z ∉ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))) →
        (-1 : ℂ) ∉ sphere a ρ →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
          (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
            ε • (A0' *ᵥ y t)) t) →
          rootsIn ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω)
            0).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) =
          rootsIn ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly (ball a ρ) +
            if (-1 : ℂ) ∈ ball a ρ then 2 else 0 := by
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.of_le (by norm_num)
  obtain ⟨K, ρ, ε0, -, KD, hK, hρ, hε0, -, hKD, hNc, hN0, hNL, hDx, hJc, -⟩ :=
    smooth_estimates hF3 hF0 Vh ω A0'
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨r1, L1, hr1, hL1, hN2b⟩ := smooth_h2_bound hF3 hF0 Vh ω A0' z
  obtain ⟨r2, L2, hr2, hL2, hJ2b⟩ := smooth_B2_bound hF Vh ω A0' z
  obtain ⟨r3, L3, hr3, hL3, hJLb⟩ := smooth_jac_lip hF3 Vh ω A0'
  obtain ⟨Bk, hBk0, hBk⟩ := ForcedOrbitSecond.exists_bound_smK z Vh hω
  set a := |Vh| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set ρ' := min ρ (r3 / 3) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by positivity)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'3 : ρ' ≤ r3 / 3 := min_le_right _ _
  set ε0' := min (min ε0 1) (min (r1 / (Bk + 1)) (min (r2 / (Bk + 1)) (r3 / (3 * (a + 1)))))
    with hε0'
  have hε0'p : 0 < ε0' := lt_min (lt_min hε0 one_pos)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε0'a : ε0' ≤ ε0 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0'1 : ε0' ≤ r1 / (Bk + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε0'2 : ε0' ≤ r2 / (Bk + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε0'3 : ε0' ≤ r3 / (3 * (a + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hkn : ∀ ε t, 0 ≤ ε → ‖ε • smK z Vh ω t‖ ≤ ε * Bk := fun ε t hε => by
    rw [norm_smul, Real.norm_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hBk t) hε
  have hεBk : ∀ ε r, 0 ≤ ε → 0 < r → ε ≤ r / (Bk + 1) → ε * Bk ≤ r := fun ε r hε hr h => by
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hcube : ∀ ε t (L : ℝ), 0 ≤ ε → 0 ≤ L → L * ‖ε • smK z Vh ω t‖ ^ 3 ≤ L * Bk ^ 3 * ε ^ 3 :=
    fun ε t L hε hL0 => by
      have h1 := hkn ε t hε
      have h2 : ‖ε • smK z Vh ω t‖ ^ 3 ≤ (ε * Bk) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 3
      calc L * ‖ε • smK z Vh ω t‖ ^ 3 ≤ L * (ε * Bk) ^ 3 := mul_le_mul_of_nonneg_left h2 hL0
        _ = L * Bk ^ 3 * ε ^ 3 := by ring
  have hNc' : ∀ ε, 0 ≤ ε → ε ≤ ε0' →
      ContinuousOn (fun p : ℝ × (X → ℝ) => smN F q0 Vh ω A0' ε p.1 p.2)
      (Set.univ ×ˢ closedBall 0 ρ') := fun ε h0 h1 =>
    (hNc ε h0 (h1.trans hε0'a)).mono (Set.prod_mono le_rfl (closedBall_subset_closedBall hρ'ρ))
  have hN0' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t, ‖smN F q0 Vh ω A0' ε t 0‖ ≤ K * ε ^ 2 :=
    fun ε h0 h1 => hN0 ε h0 (h1.trans hε0'a)
  have hNL' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t y1 y2, ‖y1‖ ≤ ρ' → ‖y2‖ ≤ ρ' →
      ‖smN F q0 Vh ω A0' ε t y1 - smN F q0 Vh ω A0' ε t y2‖ ≤
        K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖ := fun ε h0 h1 t y1 y2 hy1 hy2 =>
    hNL ε h0 (h1.trans hε0'a) t y1 y2 (hy1.trans hρ'ρ) (hy2.trans hρ'ρ)
  have hJc' : ∀ ε, 0 ≤ ε → ε ≤ ε0' →
      ContinuousOn (fun p : ℝ × (X → ℝ) => smJ F q0 Vh ω A0' ε p.1 p.2)
      (Set.univ ×ˢ closedBall 0 ρ') := fun ε h0 h1 =>
    (hJc ε h0 (h1.trans hε0'a)).mono (Set.prod_mono le_rfl (closedBall_subset_closedBall hρ'ρ))
  have hN₂ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t, ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t) -
      ε ^ 2 • smH2 F q0 Vh ω A0' z t‖ ≤ (L1 * Bk ^ 3) * ε ^ 3 := fun ε h0 h1 t =>
    (hN2b ε t ((hkn ε t h0.le).trans (hεBk ε r1 h0.le hr1 (h1.trans hε0'1)))).trans
      (hcube ε t L1 h0.le hL1)
  set KJ := L3 * (1 + a) + L2 * Bk ^ 3 with hKJ
  have hKJ0 : 0 ≤ KJ := by positivity
  have hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t, ‖smJ F q0 Vh ω A0' ε t (ε • harm z ω t) - matX F q0 -
      ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) - ε ^ 2 • smB2 F q0 Vh ω z t‖ ≤
        KJ * ε ^ 3 := fun ε h0 h1 t => by
    refine (hJ2b ε t ((hkn ε t h0.le).trans (hεBk ε r2 h0.le hr2 (h1.trans hε0'2)))).trans
      ((hcube ε t L2 h0.le hL2).trans ?_)
    have : L2 * Bk ^ 3 ≤ KJ := by rw [hKJ]; nlinarith [mul_nonneg hL3 (by linarith : (0:ℝ) ≤ 1 + a)]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t (y y' : X → ℝ), ‖y‖ ≤ ρ' → ‖y'‖ ≤ ρ' →
      ‖smJ F q0 Vh ω A0' ε t y - smJ F q0 Vh ω A0' ε t y' - smDx F q0 (y - y')‖ ≤
        KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖ := fun ε h0 h1 t y y' hy hy' => by
    have hεa : ε * a ≤ r3 / 3 := by
      have h := h1.trans hε0'3
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hm : ‖y‖ + ‖y'‖ + ε * a ≤ r3 := by linarith
    refine (hJLb ε t y y' h0 hm).trans ?_
    have hd0 := norm_nonneg (y - y')
    have hk : L3 * (‖y‖ + ‖y'‖ + ε * a) ≤ KJ * (‖y‖ + ‖y'‖ + ε) := by
      have hy0 := norm_nonneg y
      have hy'0 := norm_nonneg y'
      have h2 : L3 * (‖y‖ + ‖y'‖ + ε * a) ≤ L3 * (1 + a) * (‖y‖ + ‖y'‖ + ε) := by
        nlinarith [mul_nonneg hL3 ha0, mul_nonneg (mul_nonneg hL3 ha0) (add_nonneg hy0 hy'0)]
      have h3 : L3 * (1 + a) * (‖y‖ + ‖y'‖ + ε) ≤ KJ * (‖y‖ + ‖y'‖ + ε) :=
        mul_le_mul_of_nonneg_right (by rw [hKJ]; nlinarith [pow_nonneg hBk0 3]) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hk hd0
  have hA₁ : Continuous (fun t => smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) :=
    ((LinearMap.continuous_of_finiteDimensional (smDx F q0)).comp
      (ForcedOrbit.continuous_harm z ω)).add hDu
  have h := orbit_multiplier_count (by positivity : (0 : ℝ) < 2 * Real.pi / ω) hL hR hb hbp
    hK hρ'0 hε0'p hNc' hNp hN0' hNL' hpp hpd (continuous_smH2 F q0 Vh ω A0' z)
    (smH2_periodic F q0 Vh hω.ne' A0' z) hN₂ h₂yp h₂d hKJ0 hKD hDx hJc' hJL hA₁
    (continuous_smB2 F q0 Vh ω z) hJ₂ hω rfl hPQ hQP As hA0 A0' (smA1 F q0 Vh z) hlink
  simp only [smN_rhs] at h
  exact h

end SmoothOrbit

end powerlib.ParametricResonance.Noncritical
