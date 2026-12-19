import theorem.Periodic.NeimarkSackerHigherReduction
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! # A pair of critical multipliers at every order: the polynomial candidate surface

`theorem/Periodic/NeimarkSackerHigherReduction.lean` decides a fixed point of a map on `ℝⁿ`, and a
periodic orbit through its Poincaré map, with a complex pair `μ, μ̄` of critical multipliers at
every order `N`, but takes the candidate centre surface `x ↦ p + V x + φ(x)` (defect
`O(‖x‖^N)`) and the complex expansion `Pf` of the planar map along it as hypotheses; they were
constructed only at order three (`NeimarkSackerReduction.exists_bilin_homological`). This module
constructs both at every order, the two-dimensional analog of `FoldReduction.exists_jetCandidate`,
so the every-order verdicts hold with the candidate constructed.

* **The homological equation of every degree** (`exists_multilin_homological`): for an isometry
  `A` of the plane onto itself and `L : E → E` with arbitrarily small powers,
  `H ↦ H(A·, …, A·) − L H` is injective on continuous `J`-linear maps `(ℝ²)ᴶ → E` (a solution of
  the homogeneous equation is `H(v) = Lᵏ H(v')` with `‖v'ᵢ‖ = ‖vᵢ‖`, for every `k`), hence onto,
  `E` being finite-dimensional. No non-resonance condition on `A` is needed.
* **The leading term** (`exists_leading_multilin`): an analytic `D = O(‖x‖^J)` is
  `G(x, …, x) + O(‖x‖^{J+1})` with the `J`-th term `G` of its power series; the lower terms vanish
  (`multilin_eq_zero_of_isBigO`).
* **The recursion** (`exists_pairJetCandidate`): for `T` analytic at `0`, `T(0) = 0`, `DT(0) = M`,
  `M V = V A`, `W M = A W`, `W V = I` and the powers of `L = M − V A W` arbitrarily small, the
  candidate `φ(x) = ∑_{2 ≤ j ≤ N−1} Hⱼ(x, …, x)` (`pairJetGraph`, `W Hⱼ = 0`) with defect
  `Q T(γ) − φ(W T(γ)) = O(‖x‖^N)` (`pairJetDefect`, `γ = V x + φ(x)`, `Q = I − V W`) is built
  degree by degree: adding `κ` in degree `J` changes the defect by `M κ(x, …, x) − κ(A x, …, A x)`
  up to `O(‖x‖^{J+1})` (`pairJetDefect_step`), so with the leading term `G` of the defect the
  homological equation `κ(A·, …, A·) − L κ = Q G` removes the degree `J`.
* **The complex expansion** (`exists_cplx_expansion`): an analytic planar map `F` with
  `F(0) = 0`, `DF(0) = rotCLM μ` has `cplx(F x) = Pf(cplx x) + O(‖x‖^{N+1})`, `Pf = μ z + O(|z|²)`
  the partial sum of its power series written in `z, z̄` (`multilinPoly`: a `J`-linear map on the
  diagonal in the coordinates `x₀ = (z + z̄)/2`, `x₁ = (z − z̄)/(2i)`, `coordPoly`).
* **The verdicts with the candidate constructed.** `exists_neimarkSacker_higher` (a fixed point
  of a map on `ℝⁿ`, the Taylor polynomial `jetMap M Pj N`),
  `orbit_of_neimarkSacker_higher_constructed` (a periodic orbit, the Taylor polynomial
  `jetPoly Mm Π N` of its Poincaré map), `orbit_of_neimarkSacker_higher_field_constructed` (from
  a field of class `C^{N+1}`): the candidate and `Pf` exist, and for every `Pf` with the
  expansion property the first nonvanishing radial coefficient `ρ_j` (`2j + 1 ≤ N`) of every
  normal form of it supplied by the caller (one exists) decides, `ρ_j < 0` stable and attracting,
  `ρ_j > 0` unstable. The non-resonance
  `μᵐ ≠ 1`, `m ≤ N + 1`, enters only through the planar normal form
  (`Map.NeimarkSackerHigher.exists_normalForm`).

Scope.
* The map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)`; periodic orbits of `ẋ = f(x)` on
  `Fin n → ℝ` under the hypotheses of `theorem/Periodic/AndronovWittDegenerate.lean` (a global
  Lipschitz bound, a return time, the section). The expansion of order `N` of the map (of the
  Poincaré map) is a hypothesis at the map and orbit levels and derived at the field level.
* The `Hⱼ` are not unique off the diagonal, and the theorems accept every `Pf` with the expansion
  property and every normal form of it; the first normal-form coefficient is the same for all
  (`a₁ = Map.nsCoeff μ g`), the higher ones are not (`theorem/Map/NeimarkSackerFirstCoeff.lean`).
* No rate at the orbit level (for planar maps: `theorem/Map/NeimarkSackerRate.lean`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 (centre manifolds of
maps, the projection method: the homological equations order by order), §4.7 and Ch. 9 (the
normal form of the restricted map); Carr, *Applications of Centre Manifold Theory* (1981), Ch. 2;
Iooss, *Bifurcation of Maps and Applications* (1979); the open item of
`theorem/Periodic/NeimarkSackerHigherReduction.lean` (Scope: "The candidate `φ` of order `N` …
and the complex expansion `Pf` … are hypotheses").

Results.
* The homological equation: `exists_multilin_homological`.
* Analytic functions: `multilin_eq_zero_of_isBigO`, `exists_leading_multilin`,
  `isBigO_analytic_sub`, `isBigO_analytic_sub_norm`, `exists_series_of_analyticAt`.
* The candidate: `pairJetGraph`, `pairJetDefect`, `pairJetGraph_zero`, `pairJetGraph_zero_coeffs`,
  `analyticAt_pairJetGraph`, `isBigO_pairJetGraph`, `hasStrictFDerivAt_pairJetGraph`,
  `W_pairJetGraph`, `pairJetGraph_add_single`, `W_pairJetDefect`, `analyticAt_pairJetDefect`,
  `pairJetDefect_step`, `pairJetDefect_zero`, **`exists_pairJetCandidate`**,
  `planar_along_candidate`.
* The complex expansion: `coordPoly`, `ev_coordPoly`, `ordGE_coordPoly`, `ordGE_prod`,
  `multilinPoly`, `multilin_diag_eq_sum`, `cplx_smul`, `cplx_sum`, `ev_multilinPoly`,
  `ordGE_multilinPoly`, **`exists_cplx_expansion`**.
* The Taylor polynomial: `jetMap`, `jetMap_zero`, `analyticAt_jetMap`, `hasFDerivAt_jetMap`,
  `candidate_of_jetMap` (the defect and the planar expansion of `T` hold for the map).
* **The verdicts**: `exists_neimarkSacker_higher`, `orbit_of_neimarkSacker_higher_constructed`,
  `orbit_of_neimarkSacker_higher_field_constructed`.

Corrections.
None: the construction the brief asked for (no non-resonance is needed for the candidate; it is
needed only for the planar normal form).

Family and connection conclusions.
None: static evidence on maps and autonomous ODEs.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Periodic.NeimarkSackerJetCandidate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The homological equation of every degree -/

section Homological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The homological equation of degree `J` is solvable.** Let `E` be finite-dimensional,
`L : E → E` with arbitrarily small powers and `A` an isometry of `ℝ²` onto itself. For every
continuous `J`-linear `R : (ℝ²)ᴶ → E` there is a `J`-linear `H` with
`H(A v₁, …, A v_J) − L H(v₁, …, v_J) = R(v₁, …, v_J)`: a solution of the homogeneous equation is
`H(v) = Lᵏ H(v')` with `‖v'ᵢ‖ = ‖vᵢ‖` for every `k`, hence zero, so `H ↦ H(A·, …, A·) − L H` is
injective on the finite-dimensional space of `J`-linear maps, hence onto. No non-resonance is
needed. -/
@[tmio T, powerlib_foundation] theorem exists_multilin_homological [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} (hL : ∀ δ > 0, ∃ k : ℕ, ‖L ^ k‖ < δ) {A : ℝ² →L[ℝ] ℝ²}
    (hAn : ∀ x, ‖A x‖ = ‖x‖) (hAs : Function.Surjective A) {J : ℕ}
    (R : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E) :
    ∃ H : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E,
      ∀ v : Fin J → ℝ², H (fun i => A (v i)) - L (H v) = R v := by
  have : Module.Free ℝ E := Module.Free.of_divisionRing ℝ E
  have : IsNoetherian ℝ (MultilinearMap ℝ (fun _ : Fin J => ℝ²) E) :=
    IsNoetherian.iff_fg.mpr inferInstance
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E) :=
    Module.Finite.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ)
        (M₁ := fun _ : Fin J => ℝ²) (M₂ := E))
      fun f g h => by ext v; exact congrArg (fun F : MultilinearMap ℝ _ E => F v) h
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E :=
    { toFun := fun B => B.compContinuousLinearMap (fun _ => A) - L.compContinuousMultilinearMap B
      map_add' := fun B B' => by
        ext v
        simp only [sub_apply, add_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_add]
        abel
      map_smul' := fun c B => by
        ext v
        simp only [sub_apply, smul_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_smul,
          RingHom.id_apply, smul_sub] }
  have hT : ∀ B v, T B v = B (fun i => A (v i)) - L (B v) := fun B v => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro B hB
    have h0 : ∀ v : Fin J → ℝ², B (fun i => A (v i)) = L (B v) := fun v => by
      have := hT B v
      rw [hB] at this
      exact (sub_eq_zero.mp this.symm)
    have hpow : ∀ (k : ℕ) (v : Fin J → ℝ²), ∃ v' : Fin J → ℝ², (∀ i, ‖v' i‖ = ‖v i‖) ∧
        B v = (L ^ k) (B v') := by
      intro k
      induction k with
      | zero => intro v; exact ⟨v, fun _ => rfl, by simp⟩
      | succ k ih =>
        intro v
        obtain ⟨v', hv', he⟩ := ih v
        refine ⟨fun i => Function.surjInv hAs (v' i), fun i => ?_, ?_⟩
        · rw [← hv' i, ← hAn, Function.surjInv_eq hAs]
        · have hB' : B v' = L (B fun i => Function.surjInv hAs (v' i)) := by
            rw [← h0]; congr 1; funext i; exact (Function.surjInv_eq hAs _).symm
          rw [he, hB', pow_succ]; rfl
    ext v
    simp only [zero_apply]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
    set C := ‖B‖ * ∏ i, ‖v i‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨k, hk⟩ := hL (δ / C) (by positivity)
    obtain ⟨v', hv', he⟩ := hpow k v
    rw [zero_add, he]
    calc ‖(L ^ k) (B v')‖ ≤ ‖L ^ k‖ * ‖B v'‖ := (L ^ k).le_opNorm _
      _ ≤ ‖L ^ k‖ * (‖B‖ * ∏ i, ‖v i‖) := by
          gcongr
          calc ‖B v'‖ ≤ ‖B‖ * ∏ i, ‖v' i‖ := B.le_opNorm v'
            _ = ‖B‖ * ∏ i, ‖v i‖ := by simp_rw [hv']
      _ ≤ ‖L ^ k‖ * C := by gcongr; linarith
      _ ≤ δ / C * C := by gcongr
      _ = δ := by field_simp
  obtain ⟨H, hH⟩ := (LinearMap.injective_iff_surjective.mp hinj) R
  exact ⟨H, fun v => by rw [← hT, hH]⟩

end Homological

/-! ## The leading term of an analytic function -/

section Leading

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **Homogeneous terms of degree `< J` that are `O(‖x‖^J)` vanish.** If
`∑_{i < J} pᵢ(x, …, x) = O(‖x‖^J)` near `0`, every term `pᵢ(x, …, x)`, `i < J`, is zero (the
lowest one is `O(‖x‖^{i+1})`, `Asymptotics.IsBigO.continuousMultilinearMap_apply_eq_zero`). -/
@[tmio T, powerlib_foundation] theorem multilin_eq_zero_of_isBigO
    (p : FormalMultilinearSeries ℝ F G) {J : ℕ}
    (h : (fun x => ∑ i ∈ Finset.range J, p i (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ J) :
    ∀ i < J, ∀ x, p i (fun _ => x) = 0 := by
  induction J with
  | zero => intro i hi; omega
  | succ J ih =>
    have hJ : (fun x : F => p J (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ J := by
      have h1 := FlipReduction.isBigO_multilin (p J) (FlipReduction.isBigO_diag (ι := Fin J)
        ((isBigO_refl (fun x : F => x) (𝓝 0)).norm_right))
      rwa [Fintype.card_fin] at h1
    have hS : (fun x => ∑ i ∈ Finset.range J, p i (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ J := by
      have h2 := h.trans (FlipReduction.isBigO_norm_pow_of_le (E := F) (Nat.le_succ J))
      refine (h2.sub hJ).congr_left fun x => ?_
      rw [Finset.sum_range_succ]; abel
    have ih' := ih hS
    have hS0 : ∀ x, ∑ i ∈ Finset.range J, p i (fun _ => x) = 0 := fun x =>
      Finset.sum_eq_zero fun i hi => ih' i (Finset.mem_range.mp hi) x
    have hJ0 : ∀ x, p J (fun _ => x) = 0 := by
      refine Asymptotics.IsBigO.continuousMultilinearMap_apply_eq_zero ?_
      refine h.congr_left fun x => ?_
      rw [Finset.sum_range_succ, hS0, zero_add]
    intro i hi x
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih' i hi x
    · subst hi; exact hJ0 x

/-- **The leading term of an analytic function.** If `D` is analytic at `0` and `O(‖x‖^J)`, then
`D(x) = G(x, …, x) + O(‖x‖^{J+1})` with the continuous `J`-linear map `G` of its power series. -/
@[tmio T, powerlib_foundation] theorem exists_leading_multilin {D : F → G}
    (hD : AnalyticAt ℝ D 0) {J : ℕ} (hO : D =O[𝓝 0] fun x => ‖x‖ ^ J) :
    ∃ g : ContinuousMultilinearMap ℝ (fun _ : Fin J => F) G,
      (fun x => D x - g (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ (J + 1) := by
  obtain ⟨p, hp⟩ := hD
  have hR := hp.isBigO_sub_partialSum_pow (J + 1)
  simp only [zero_add] at hR
  have hJ : (fun x : F => p J (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ J := by
    have h1 := FlipReduction.isBigO_multilin (p J) (FlipReduction.isBigO_diag (ι := Fin J)
      ((isBigO_refl (fun x : F => x) (𝓝 0)).norm_right))
    rwa [Fintype.card_fin] at h1
  have hS : (fun x => ∑ i ∈ Finset.range J, p i (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ J := by
    refine ((hO.sub (hR.trans (FlipReduction.isBigO_norm_pow_of_le (E := F)
      (Nat.le_succ J)))).sub hJ).congr_left fun x => ?_
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]; abel
  have h0 := multilin_eq_zero_of_isBigO p hS
  refine ⟨p J, hR.congr_left fun x => ?_⟩
  rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_range.mp hi) x, zero_add]

/-- **An analytic map at two nearby points.** If `f` has the power series `p` at `0` and
`α, β → 0` are `O(g)`, then `f(α) − f(β) − p₁(α − β) = O(g ‖α − β‖)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_analytic_sub {f : F → G}
    {p : FormalMultilinearSeries ℝ F G} (hf : HasFPowerSeriesAt f p 0) {Z : Type*} {l : Filter Z}
    {α β : Z → F} {g : Z → ℝ} (hα : α =O[l] g) (hβ : β =O[l] g) (hα0 : Tendsto α l (𝓝 0))
    (hβ0 : Tendsto β l (𝓝 0)) :
    (fun z => f (α z) - f (β z) - p 1 (fun _ => α z - β z)) =O[l]
      fun z => g z * ‖α z - β z‖ := by
  have h1 := hf.isBigO_image_sub_norm_mul_norm_sub.comp_tendsto (hα0.prodMk_nhds hβ0)
  refine h1.trans ?_
  have hsum : (fun z => ‖((α z, β z) : F × F) - (0, 0)‖) =O[l] g := by
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)).trans
      (hα.norm_left.add hβ.norm_left)
    rw [Prod.mk_sub_mk, sub_zero, sub_zero, norm_norm, one_mul, Prod.norm_def,
      Real.norm_of_nonneg (by positivity)]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hsum.mul (isBigO_refl _ _)

/-- An analytic map at two points tending to `0`: `f(α) − f(β) = O(‖α − β‖)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_analytic_sub_norm {f : F → G}
    (hf : AnalyticAt ℝ f 0) {Z : Type*} {l : Filter Z} {α β : Z → F}
    (hα0 : Tendsto α l (𝓝 0)) (hβ0 : Tendsto β l (𝓝 0)) :
    (fun z => f (α z) - f (β z)) =O[l] fun z => ‖α z - β z‖ := by
  obtain ⟨p, hp⟩ := hf
  have h1 := isBigO_analytic_sub hp (hα0.isBigO_one ℝ) (hβ0.isBigO_one ℝ) hα0 hβ0
  have h2 : (fun z => p 1 (fun _ => α z - β z)) =O[l] fun z => ‖α z - β z‖ := by
    have := FlipReduction.isBigO_multilin (p 1) (FlipReduction.isBigO_diag (ι := Fin 1)
      ((isBigO_refl (fun z => α z - β z) l).norm_right))
    rw [Fintype.card_fin] at this
    exact this.congr_right fun z => pow_one _
  exact ((h1.congr_right fun z => one_mul _).add h2).congr_left fun z => by abel

/-- The power series of an analytic map with derivative `L`: its linear term is `L`. -/
@[tmio T, powerlib_foundation] theorem exists_series_of_analyticAt {f : F → G} {L : F →L[ℝ] G}
    (hf : AnalyticAt ℝ f 0) (hfL : HasFDerivAt f L 0) :
    ∃ p : FormalMultilinearSeries ℝ F G, HasFPowerSeriesAt f p 0 ∧
      ∀ v, p 1 (fun _ => v) = L v := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p, hp, fun v => ?_⟩
  have h := hp.hasFDerivAt.unique hfL
  have := congrArg (fun L' : F →L[ℝ] G => L' v) h
  simp only [continuousMultilinearCurryFin1_apply] at this
  rw [← this]
  congr 1

end Leading

/-! ## The polynomial candidate surface and its defect -/

section Candidate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial candidate `φ(x) = ∑_{2 ≤ j ≤ N−1} Hⱼ(x, …, x)` (`Hⱼ` continuous `j`-linear). -/
def pairJetGraph (H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) E) (N : ℕ)
    (x : ℝ²) : E :=
  ∑ j ∈ Finset.Icc 2 (N - 1), H j (fun _ => x)

/-- The invariance defect of the surface `x ↦ V x + φ(x)` under `T`:
`Q T(γ) − φ(W T(γ))`, `γ = V x + φ(x)`, `Q = I − V W`. -/
def pairJetDefect (T : E → E) (V : ℝ² →L[ℝ] E) (W : E →L[ℝ] ℝ²)
    (H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) E) (N : ℕ) (x : ℝ²) : E :=
  T (V x + pairJetGraph H N x) - V (W (T (V x + pairJetGraph H N x))) -
    pairJetGraph H N (W (T (V x + pairJetGraph H N x)))

variable (H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) E) (N : ℕ)

@[tmio T, powerlib_foundation] theorem pairJetGraph_zero : pairJetGraph H N 0 = 0 :=
  Finset.sum_eq_zero fun j hj => (H j).map_coord_zero (⟨0, by
    have := (Finset.mem_Icc.mp hj).1; omega⟩ : Fin j) rfl

@[tmio T, powerlib_foundation] theorem pairJetGraph_zero_coeffs (x : ℝ²) :
    pairJetGraph (0 : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) E) N x = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

@[tmio T, powerlib_foundation] theorem analyticAt_pairJetGraph (x : ℝ²) :
    AnalyticAt ℝ (pairJetGraph H N) x := by
  have : ∀ j, AnalyticAt ℝ (fun x : ℝ² => H j (fun _ => x)) x := fun j =>
    (H j).analyticAt.comp
      ((ContinuousLinearMap.pi fun _ : Fin j => ContinuousLinearMap.id ℝ ℝ²).analyticAt x)
  have h := Finset.analyticAt_sum (Finset.Icc 2 (N - 1)) fun j _ => this j
  convert h using 1
  funext y
  rw [Finset.sum_apply]
  rfl

/-- The candidate is of order two: `φ(x) = O(‖x‖²)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_pairJetGraph :
    pairJetGraph H N =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
  have hx : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ := (isBigO_refl _ _).norm_right
  have hj : ∀ j ∈ Finset.Icc 2 (N - 1), (fun x : ℝ² => H j (fun _ => x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 2 := fun j hj => by
    have h1 := FlipReduction.isBigO_multilin (H j) (FlipReduction.isBigO_diag (ι := Fin j) hx)
    rw [Fintype.card_fin] at h1
    exact h1.trans (FlipReduction.isBigO_norm_pow_of_le (Finset.mem_Icc.mp hj).1)
  exact (IsBigO.sum hj).congr_left fun x => by rw [Finset.sum_apply]; rfl

/-- The candidate is tangent to the centre plane: `Dφ(0) = 0`. -/
@[tmio T, powerlib_foundation] theorem hasStrictFDerivAt_pairJetGraph :
    HasStrictFDerivAt (pairJetGraph H N) (0 : ℝ² →L[ℝ] E) 0 := by
  have hd : HasFDerivAt (pairJetGraph H N) (0 : ℝ² →L[ℝ] E) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine ((isBigO_pairJetGraph H N).trans_isLittleO
      (isLittleO_norm_pow_id one_lt_two)).congr_left fun x => ?_
    simp [pairJetGraph_zero]
  have h := (analyticAt_pairJetGraph H N 0).hasStrictFDerivAt
  rwa [hd.fderiv] at h

@[tmio T, powerlib_foundation] theorem W_pairJetGraph {W : E →L[ℝ] ℝ²}
    (hWH : ∀ j v, W (H j v) = 0) (x : ℝ²) : W (pairJetGraph H N x) = 0 := by
  rw [pairJetGraph, map_sum]
  exact Finset.sum_eq_zero fun j _ => hWH j _

/-- Adding a term `κ` of degree `J ∈ [2, N − 1]` adds `κ(x, …, x)` to the candidate. -/
@[tmio T, powerlib_foundation] theorem pairJetGraph_add_single {J : ℕ}
    (hJ : J ∈ Finset.Icc 2 (N - 1)) (κ : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E)
    (x : ℝ²) :
    pairJetGraph (H + Pi.single J κ) N x = pairJetGraph H N x + κ (fun _ => x) := by
  simp only [pairJetGraph, Pi.add_apply, add_apply,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single J (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; rfl)
    (fun h => absurd hJ h), Pi.single_eq_same]

variable {T : E → E} {M : E →L[ℝ] E} {V : ℝ² →L[ℝ] E} {W : E →L[ℝ] ℝ²} {A : ℝ² →L[ℝ] ℝ²}

/-- The defect lies in `ker W`. -/
@[tmio T, powerlib_foundation] theorem W_pairJetDefect (hWV : ∀ x, W (V x) = x)
    (hWH : ∀ j v, W (H j v) = 0) (x : ℝ²) : W (pairJetDefect T V W H N x) = 0 := by
  rw [pairJetDefect, map_sub, map_sub, hWV, W_pairJetGraph H N hWH, sub_self, sub_zero]

/-- The defect of an analytic map is analytic. -/
@[tmio T, powerlib_foundation] theorem analyticAt_pairJetDefect (hT : AnalyticAt ℝ T 0) :
    AnalyticAt ℝ (pairJetDefect T V W H N) 0 := by
  have hγ : AnalyticAt ℝ (fun x => V x + pairJetGraph H N x) 0 :=
    (V.analyticAt 0).add (analyticAt_pairJetGraph H N 0)
  have hγ0 : V 0 + pairJetGraph H N 0 = 0 := by rw [map_zero, pairJetGraph_zero, add_zero]
  have hTγ : AnalyticAt ℝ (fun x => T (V x + pairJetGraph H N x)) 0 :=
    AnalyticAt.comp_of_eq (g := T) (f := fun x => V x + pairJetGraph H N x) hT hγ hγ0
  have hWT : AnalyticAt ℝ (fun x => W (T (V x + pairJetGraph H N x))) 0 :=
    (W.analyticAt _).comp hTγ
  have hφW : AnalyticAt ℝ (fun x => pairJetGraph H N (W (T (V x + pairJetGraph H N x)))) 0 := by
    exact AnalyticAt.comp (g := pairJetGraph H N)
      (f := fun x => W (T (V x + pairJetGraph H N x))) (analyticAt_pairJetGraph H N _) hWT
  exact (hTγ.sub ((V.analyticAt _).comp hWT)).sub hφW

/-- **One step of the recursion.** Adding to the candidate a term `κ` of degree
`J ∈ [2, N − 1]` with `W κ = 0` changes the defect by `M κ(x, …, x) − κ(A x, …, A x)` up to
`O(‖x‖^{J+1})`: `T` changes by `M κ + O(‖x‖^{J+1})`, the centre coordinate `W T(γ)` by
`O(‖x‖^{J+1})`, and `W T(γ) = A x + O(‖x‖²)`. -/
@[tmio T, powerlib_foundation] theorem pairJetDefect_step {pT : FormalMultilinearSeries ℝ E E}
    (hT : HasFPowerSeriesAt T pT 0) (hT0 : T 0 = 0) (hp1 : ∀ v, pT 1 (fun _ => v) = M v)
    (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x) (hWH : ∀ j v, W (H j v) = 0)
    {J : ℕ} (hJ : J ∈ Finset.Icc 2 (N - 1))
    (κ : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E) (hWκ : ∀ v, W (κ v) = 0) :
    (fun x => pairJetDefect T V W (H + Pi.single J κ) N x - pairJetDefect T V W H N x -
      (M (κ (fun _ => x)) - κ (fun _ => A x))) =O[𝓝 0] fun x => ‖x‖ ^ (J + 1) := by
  have hJ2 : 2 ≤ J := (Finset.mem_Icc.mp hJ).1
  have hφ' : ∀ x, pairJetGraph (H + Pi.single J κ) N x = pairJetGraph H N x + κ (fun _ => x) :=
    pairJetGraph_add_single H N hJ κ
  have hg0 : Tendsto (fun x : ℝ² => ‖x‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hx : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ := (isBigO_refl _ _).norm_right
  have hpow : ∀ i j : ℕ, i ≤ j → (fun x : ℝ² => ‖x‖ ^ j) =O[𝓝 0] fun x => ‖x‖ ^ i :=
    fun i j hij => FlipReduction.isBigO_norm_pow_of_le hij
  have hg1 : ∀ j, 1 ≤ j → (fun x : ℝ² => ‖x‖ ^ j) =O[𝓝 0] fun x => ‖x‖ := fun j hj =>
    (hpow 1 j hj).congr_right fun x => pow_one _
  have hφO : pairJetGraph H N =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_pairJetGraph H N).trans (hg1 2 (by norm_num))
  have hκO : (fun x : ℝ² => κ (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ J := by
    have h1 := FlipReduction.isBigO_multilin κ (FlipReduction.isBigO_diag (ι := Fin J) hx)
    rwa [Fintype.card_fin] at h1
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] fun x => ‖x‖ := (V.isBigO_comp _ _).trans hx
  have hγO : (fun x => V x + pairJetGraph H N x) =O[𝓝 0] fun x => ‖x‖ := hVO.add hφO
  have hγ'O : (fun x => V x + (pairJetGraph H N x + κ (fun _ => x))) =O[𝓝 0] fun x => ‖x‖ :=
    hVO.add (hφO.add (hκO.trans (hg1 J (by omega))))
  have hγ0 := hγO.trans_tendsto hg0
  have hγ'0 := hγ'O.trans_tendsto hg0
  -- `T` along the two surfaces
  have hδ : (fun x => T (V x + (pairJetGraph H N x + κ (fun _ => x))) -
      T (V x + pairJetGraph H N x) - M (κ (fun _ => x))) =O[𝓝 0] fun x => ‖x‖ ^ (J + 1) := by
    have h1 := isBigO_analytic_sub hT hγ'O hγO hγ'0 hγ0
    have hd : ∀ x, V x + (pairJetGraph H N x + κ (fun _ => x)) - (V x + pairJetGraph H N x) =
        κ (fun _ => x) := fun x => by abel
    simp only [hd, hp1] at h1
    exact h1.trans (((isBigO_refl (fun x : ℝ² => ‖x‖) _).mul hκO.norm_left).congr_right
      fun x => by ring)
  have hTγ : (fun x => T (V x + pairJetGraph H N x) - M (V x + pairJetGraph H N x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 2 := by
    have h1 := isBigO_analytic_sub hT hγO (isBigO_zero _ _) hγ0 tendsto_const_nhds
    simp only [hT0, sub_zero, hp1] at h1
    exact h1.trans (((isBigO_refl (fun x : ℝ² => ‖x‖) _).mul hγO.norm_left).congr_right
      fun x => by ring)
  -- the centre coordinates `y = W T(γ)`, `y' = W T(γ')`
  have hWγ : ∀ x, W (V x + pairJetGraph H N x) = x := fun x => by
    rw [map_add, hWV, W_pairJetGraph H N hWH, add_zero]
  have hyA : (fun x => W (T (V x + pairJetGraph H N x)) - A x) =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    ((W.isBigO_comp _ _).trans hTγ).congr_left fun x => by rw [map_sub, hWM, hWγ]
  have hyy : (fun x => W (T (V x + (pairJetGraph H N x + κ (fun _ => x)))) -
      W (T (V x + pairJetGraph H N x))) =O[𝓝 0] fun x => ‖x‖ ^ (J + 1) :=
    ((W.isBigO_comp _ _).trans hδ).congr_left fun x => by
      rw [map_sub, map_sub, hWM, hWκ, map_zero, sub_zero]
  have hy'A : (fun x => W (T (V x + (pairJetGraph H N x + κ (fun _ => x)))) - A x) =O[𝓝 0]
      fun x => ‖x‖ ^ 2 :=
    ((hyy.trans (hpow 2 (J + 1) (by omega))).add hyA).congr_left fun x => by abel
  have hAO : (fun x : ℝ² => A x) =O[𝓝 0] fun x => ‖x‖ := (A.isBigO_comp _ _).trans hx
  have hyO : (fun x => W (T (V x + pairJetGraph H N x))) =O[𝓝 0] fun x => ‖x‖ :=
    ((hyA.trans (hg1 2 (by norm_num))).add hAO).congr_left fun x => sub_add_cancel _ _
  have hy'O : (fun x => W (T (V x + (pairJetGraph H N x + κ (fun _ => x))))) =O[𝓝 0]
      fun x => ‖x‖ :=
    ((hy'A.trans (hg1 2 (by norm_num))).add hAO).congr_left fun x => sub_add_cancel _ _
  have hy0 := hyO.trans_tendsto hg0
  have hy'0 := hy'O.trans_tendsto hg0
  -- the candidate and the new term at the centre coordinates
  have hφy := (isBigO_analytic_sub_norm (analyticAt_pairJetGraph H N 0) hy'0 hy0).trans
    hyy.norm_left
  have hκy : (fun x => κ (fun _ => W (T (V x + (pairJetGraph H N x + κ (fun _ => x))))) -
      κ (fun _ => A x)) =O[𝓝 0] fun x => ‖x‖ ^ (J + 1) := by
    have hαβ : (fun x => (fun _ : Fin J => W (T (V x + (pairJetGraph H N x +
        κ (fun _ => x))))) - fun _ => A x) =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
      (FlipReduction.isBigO_diag (ι := Fin J) hy'A).congr_left fun x => by funext i; simp
    have h1 := FlipReduction.isBigO_multilin_sub κ (FlipReduction.isBigO_diag (ι := Fin J) hy'O)
      (FlipReduction.isBigO_diag (ι := Fin J) hAO) hαβ
    rw [Fintype.card_fin] at h1
    exact h1.congr_right fun x => by rw [← pow_add]; congr 1; omega
  refine (((hδ.sub ((V.isBigO_comp _ _).trans hyy)).sub hφy).sub hκy).congr_left fun x => ?_
  simp only [pairJetDefect, hφ', map_sub]
  abel

/-- **The base of the recursion.** With `M V = V A` the zero candidate has defect
`Q T(V x) = Q (T(V x) − M V x) = O(‖x‖²)`. -/
@[tmio T, powerlib_foundation] theorem pairJetDefect_zero {pT : FormalMultilinearSeries ℝ E E}
    (hT : HasFPowerSeriesAt T pT 0) (hT0 : T 0 = 0) (hp1 : ∀ v, pT 1 (fun _ => v) = M v)
    (hMV : ∀ x, M (V x) = V (A x)) (hWV : ∀ x, W (V x) = x) :
    (fun x => pairJetDefect T V W (0 : (j : ℕ) → ContinuousMultilinearMap ℝ
      (fun _ : Fin j => ℝ²) E) N x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
  have hx : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ := (isBigO_refl _ _).norm_right
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] fun x => ‖x‖ := (V.isBigO_comp _ _).trans hx
  have h1 := isBigO_analytic_sub hT hVO (isBigO_zero _ _)
    (hVO.trans_tendsto tendsto_norm_zero) tendsto_const_nhds
  simp only [hT0, sub_zero, hp1] at h1
  have h2 : (fun x => T (V x) - M (V x)) =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    h1.trans (((isBigO_refl (fun x : ℝ² => ‖x‖) _).mul hVO.norm_left).congr_right
      fun x => by ring)
  refine (h2.sub ((V.isBigO_comp _ _).trans ((W.isBigO_comp _ _).trans h2))).congr_left
    fun x => ?_
  simp only [pairJetDefect, pairJetGraph_zero_coeffs, add_zero, map_sub, hMV, hWV]
  abel

/-- **The polynomial candidate of every order exists.** Let `E` be finite-dimensional, `T : E → E`
analytic at `0` with `T(0) = 0` and derivative `M`, and let `V`, `W` split off the centre plane
of `M` with an isometry `A` of `ℝ²` onto itself (`M V = V A`, `W M = A W`, `W V = I`) and a power
of `L = M − V A W` arbitrarily small. For every `N` there are `j`-linear `Hⱼ` with values in
`ker W` whose candidate `φ(x) = ∑_{2 ≤ j ≤ N−1} Hⱼ(x, …, x)` has invariance defect
`Q T(V x + φ x) − φ(W T(V x + φ x)) = O(‖x‖^N)`: order by order, if the defect is
`G(x, …, x) + O(‖x‖^{J+1})` (`exists_leading_multilin`, projected to `ker W`), the solution `κ`
of the homological equation `κ(A·, …, A·) − L κ = Q G` (`exists_multilin_homological`) removes
the degree `J` (`pairJetDefect_step`). No non-resonance condition on `A` is needed. -/
@[tmio T, powerlib_foundation] theorem exists_pairJetCandidate [FiniteDimensional ℝ E]
    (hT : AnalyticAt ℝ T 0) (hT0 : T 0 = 0) (hTM : HasFDerivAt T M 0)
    (hMV : ∀ x, M (V x) = V (A x)) (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x)
    (hAn : ∀ x, ‖A x‖ = ‖x‖) (hAs : Function.Surjective A)
    (hL : ∀ δ > 0, ∃ k : ℕ, ‖(M - V.comp (A.comp W)) ^ k‖ < δ) (N : ℕ) :
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) E,
      (∀ j v, W (H j v) = 0) ∧
        (fun x => pairJetDefect T V W H N x) =O[𝓝 0] fun x => ‖x‖ ^ N := by
  obtain ⟨pT, hp, hp1⟩ := exists_series_of_analyticAt hT hTM
  set L := M - V.comp (A.comp W) with hLdef
  have hLa : ∀ e, L e = M e - V (A (W e)) := fun e => rfl
  have hWL : ∀ e, W (L e) = 0 := fun e => by rw [hLa, map_sub, hWM, hWV, sub_self]
  set Q := ContinuousLinearMap.id ℝ E - V.comp W with hQ
  have hQa : ∀ e, Q e = e - V (W e) := fun e => rfl
  have hWQ : ∀ e, W (Q e) = 0 := fun e => by rw [hQa, map_sub, hWV, sub_self]
  -- the recursion
  have key : ∀ J, 2 ≤ J → J ≤ N → ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ
      (fun _ : Fin j => ℝ²) E, (∀ j v, W (H j v) = 0) ∧
        (fun x => pairJetDefect T V W H N x) =O[𝓝 0] fun x => ‖x‖ ^ J := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => intro _; exact ⟨0, fun _ _ => map_zero W, pairJetDefect_zero N hp hT0 hp1 hMV hWV⟩
    | succ J hJ ih =>
      intro hJN
      obtain ⟨H, hWH, hD⟩ := ih (by omega)
      obtain ⟨G, hG⟩ := exists_leading_multilin (analyticAt_pairJetDefect H N hT) hD
      -- the leading term projected to `ker W`
      have hG' : (fun x => pairJetDefect T V W H N x - Q.compContinuousMultilinearMap G
          (fun _ => x)) =O[𝓝 0] fun x => ‖x‖ ^ (J + 1) := by
        refine ((Q.isBigO_comp _ _).trans hG).congr_left fun x => ?_
        rw [map_sub, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          hQa (pairJetDefect T V W H N x), W_pairJetDefect H N hWV hWH, map_zero, sub_zero]
      obtain ⟨κ, hκ⟩ := exists_multilin_homological hL
        hAn hAs (Q.compContinuousMultilinearMap G)
      have hWκ : ∀ v, W (κ v) = 0 := by
        have hA' : ∀ v : Fin J → ℝ², W (κ (fun i => A (v i))) = 0 := fun v => by
          have := congrArg W (hκ v)
          rwa [map_sub, hWL, sub_zero, ContinuousLinearMap.compContinuousMultilinearMap_coe,
            Function.comp_apply, hWQ] at this
        intro v
        have hv : v = fun i => A (Function.surjInv hAs (v i)) := by
          funext i; exact (Function.surjInv_eq hAs _).symm
        rw [hv]; exact hA' _
      have hJ' : J ∈ Finset.Icc 2 (N - 1) := Finset.mem_Icc.mpr ⟨hJ, by omega⟩
      refine ⟨H + Pi.single J κ, fun j v => ?_, ?_⟩
      · rw [Pi.add_apply, add_apply, map_add, hWH, zero_add]
        by_cases h : j = J
        · subst h; rw [Pi.single_eq_same]; exact hWκ v
        · rw [Pi.single_eq_of_ne h]; exact map_zero W
      · have hstep := pairJetDefect_step H N hp hT0 hp1 hWM hWV hWH hJ' κ hWκ
        refine (hstep.add hG').congr_left fun x => ?_
        have h1 := hκ (fun _ => x)
        have hMκ : M (κ fun _ => x) = L (κ fun _ => x) := by
          rw [hLa, hWκ, map_zero, map_zero, sub_zero]
        rw [hMκ, ← h1]
        abel
  rcases le_or_gt 2 N with hN | hN
  · exact key N hN le_rfl
  · exact ⟨0, fun _ _ => map_zero W, (pairJetDefect_zero N hp hT0 hp1 hMV hWV).trans
      (FlipReduction.isBigO_norm_pow_of_le (by omega))⟩

/-- The planar map along the candidate is analytic, fixes `0` and has derivative `A`. -/
@[tmio T, powerlib_foundation] theorem planar_along_candidate {M' : E →L[ℝ] E}
    {V' : ℝ² →L[ℝ] E} {W' : E →L[ℝ] ℝ²} (hT : AnalyticAt ℝ T 0)
    (hT0 : T 0 = 0) (hTM : HasFDerivAt T M' 0) (hWM : ∀ e, W' (M' e) = A (W' e))
    (hWV : ∀ x, W' (V' x) = x) (H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) E)
    (N : ℕ) :
    AnalyticAt ℝ (fun x => W' (T (V' x + pairJetGraph H N x))) 0 ∧
      W' (T (V' 0 + pairJetGraph H N 0)) = 0 ∧
      HasFDerivAt (fun x => W' (T (V' x + pairJetGraph H N x))) A 0 := by
  have hγ0 : V' 0 + pairJetGraph H N 0 = 0 := by rw [map_zero, pairJetGraph_zero, add_zero]
  refine ⟨(W'.analyticAt _).comp (AnalyticAt.comp_of_eq (g := T)
    (f := fun x => V' x + pairJetGraph H N x) hT ((V'.analyticAt 0).add
      (analyticAt_pairJetGraph H N 0)) hγ0), by rw [hγ0, hT0, map_zero], ?_⟩
  have hγ : HasFDerivAt (fun x => V' x + pairJetGraph H N x) V' 0 := by
    have h := V'.hasFDerivAt.add (hasStrictFDerivAt_pairJetGraph H N).hasFDerivAt
    rwa [add_zero] at h
  have hTγ : HasFDerivAt (fun x => T (V' x + pairJetGraph H N x)) (M'.comp V') 0 := by
    rw [← hγ0] at hTM
    exact hTM.comp 0 hγ
  have hA : W'.comp (M'.comp V') = A := by
    ext1 x; simp only [ContinuousLinearMap.comp_apply, hWM, hWV]
  rw [← hA]
  exact W'.hasFDerivAt.comp 0 hTγ

end Candidate

/-! ## The complex expansion of an analytic planar map -/

section ComplexJet

open MvPolynomial Map.NeimarkSackerHigher

/-- The real coordinates `x₀ = (z + z̄)/2`, `x₁ = (z − z̄)/(2i)` as polynomials in `z, z̄`. -/
def coordPoly : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![C (1 / 2 : ℂ) * (X 0 + X 1), C (-(Complex.I / 2)) * (X 0 - X 1)]

@[tmio T, powerlib_foundation] theorem ev_coordPoly (x : ℝ²) (l : Fin 2) :
    ev (coordPoly l) (Map.cplx x) = (x l : ℂ) := by
  fin_cases l
  · simp only [coordPoly, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ev_mul, ev_C, ev_add,
      ev_X0, ev_X1, Map.cplx]
    apply Complex.ext <;> simp
    ring
  · simp only [coordPoly, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      ev_mul, ev_C, ev_sub, ev_X0, ev_X1, Map.cplx]
    apply Complex.ext <;> simp
    ring

@[tmio T, powerlib_foundation] theorem ordGE_coordPoly (l : Fin 2) : OrdGE 1 (coordPoly l) := by
  fin_cases l
  · exact ((ordGE_X 0).add (ordGE_X 1)).C_mul _
  · exact ((ordGE_X 0).sub (ordGE_X 1)).C_mul _

@[tmio T, powerlib_foundation] theorem ordGE_prod {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (h : ∀ i ∈ S, OrdGE 1 (f i)) :
    OrdGE S.card (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ordGE_zero (1 : MvPolynomial (Fin 2) ℂ)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    exact (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A continuous `J`-linear map of the plane into the plane on the diagonal, as a polynomial in
`z, z̄`: `∑_r cplx(G(e_{r₁}, …, e_{r_J})) ∏ₖ x_{rₖ}` with `x_l = coordPoly l`. -/
def multilinPoly {J : ℕ} (G : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) ℝ²) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ r : Fin J → Fin 2,
    C (Map.cplx (G fun k => EuclideanSpace.single (r k) (1 : ℝ))) * ∏ k, coordPoly (r k)

/-- A multilinear map on the diagonal, expanded in the standard basis. -/
@[tmio T, powerlib_foundation] theorem multilin_diag_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : ℕ} (G : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) E)
    (x : ℝ²) : G (fun _ => x) = ∑ r : Fin J → Fin 2,
      (∏ k, x (r k)) • G (fun k => EuclideanSpace.single (r k) (1 : ℝ)) := by
  have hx : x = ∑ l : Fin 2, x l • EuclideanSpace.single l (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hx]
  rw [G.map_sum (fun _ l => x l • EuclideanSpace.single l (1 : ℝ))]
  exact Finset.sum_congr rfl fun r _ => G.map_smul_univ (fun k => x (r k))
    (fun k => EuclideanSpace.single (r k) (1 : ℝ))

@[tmio T, powerlib_foundation] theorem cplx_smul (c : ℝ) (y : ℝ²) :
    Map.cplx (c • y) = (c : ℂ) * Map.cplx y := by
  simp only [Map.cplx, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

@[tmio T, powerlib_foundation] theorem cplx_sum {ι : Type*} (S : Finset ι) (y : ι → ℝ²) :
    Map.cplx (∑ i ∈ S, y i) = ∑ i ∈ S, Map.cplx (y i) :=
  map_sum Complex.orthonormalBasisOneI.repr.symm y S

@[tmio T, powerlib_foundation] theorem ev_multilinPoly {J : ℕ}
    (G : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) ℝ²) (x : ℝ²) :
    ev (multilinPoly G) (Map.cplx x) = Map.cplx (G fun _ => x) := by
  rw [multilin_diag_eq_sum G x, cplx_sum, multilinPoly, ev_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ev_mul, ev_C, cplx_smul, mul_comm, Complex.ofReal_prod]
  congr 1
  rw [show ev (∏ k, coordPoly (r k)) (Map.cplx x) = ∏ k, ev (coordPoly (r k)) (Map.cplx x) from
    map_prod (MvPolynomial.eval _) _ _]
  exact Finset.prod_congr rfl fun k _ => ev_coordPoly x (r k)

@[tmio T, powerlib_foundation] theorem ordGE_multilinPoly {J : ℕ}
    (G : ContinuousMultilinearMap ℝ (fun _ : Fin J => ℝ²) ℝ²) : OrdGE J (multilinPoly G) := by
  refine ordGE_sum _ _ fun r _ => ?_
  have h := ordGE_prod Finset.univ (fun k => coordPoly (r k)) fun k _ => ordGE_coordPoly (r k)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.C_mul _

/-- **The complex expansion of an analytic planar map.** If `F : ℝ² → ℝ²` is analytic at `0`,
`F(0) = 0` and `DF(0) = rotCLM μ` (`z ↦ μ z`), then for every `N ≥ 1` there is a polynomial
`Pf(z, z̄) = μ z + O(|z|²)` with `cplx(F x) = Pf(cplx x) + O(‖x‖^{N+1})` (the partial sum of the
power series, `multilinPoly` of its terms). -/
@[tmio T, powerlib_foundation] theorem exists_cplx_expansion {F : ℝ² → ℝ²}
    (hF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0) {μ : ℂ} (hFd : HasFDerivAt F (Map.rotCLM μ) 0)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) ∧
      (fun x => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) := by
  obtain ⟨p, hp, hp1⟩ := exists_series_of_analyticAt hF hFd
  refine ⟨C μ * X 0 + ∑ j ∈ Finset.Icc 2 N, multilinPoly (p j), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact ordGE_sum _ _ fun j hj => (ordGE_multilinPoly (p j)).mono (Finset.mem_Icc.mp hj).1
  · have hR := hp.isBigO_sub_partialSum_pow (N + 1)
    simp only [zero_add] at hR
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans hR
    have hsplit : p.partialSum (N + 1) x = p 0 (fun _ => x) + p 1 (fun _ => x) +
        ∑ j ∈ Finset.Icc 2 N, p j (fun _ => x) := by
      rw [FormalMultilinearSeries.partialSum, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (show 0 ≤ 2 by norm_num) (show 2 ≤ N + 1 by omega),
        Finset.Ico_add_one_right_eq_Icc]
      simp [Finset.sum_range_succ]
    have hc : Map.cplx (F x) - ev (C μ * X 0 + ∑ j ∈ Finset.Icc 2 N, multilinPoly (p j))
        (Map.cplx x) = Map.cplx (F x - p.partialSum (N + 1) x) := by
      rw [hsplit, hp.coeff_zero, hF0, hp1, ev_add, ev_mul, ev_C, ev_X0, ev_sum, Map.cplx_sub,
        Map.cplx_add, Map.cplx_add, cplx_sum, Map.rotCLM_apply, Map.cplx_ofCplx]
      simp only [ev_multilinPoly]
      have h0 : Map.cplx 0 = 0 := by simp [Map.cplx]
      rw [h0]
      ring
    rw [hc, Map.norm_cplx, one_mul]

end ComplexJet

/-! ## The Taylor polynomial of a map -/

section JetMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor polynomial `T(e) = M e + ∑_{2 ≤ j ≤ N} Pⱼ(e, …, e)` of order `N`. -/
def jetMap (M : E →L[ℝ] E) (Pj : FormalMultilinearSeries ℝ E E) (N : ℕ) (e : E) : E :=
  M e + ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)

variable (M : E →L[ℝ] E) (Pj : FormalMultilinearSeries ℝ E E) (N : ℕ)

@[tmio T, powerlib_foundation] theorem jetMap_zero : jetMap M Pj N 0 = 0 := by
  rw [jetMap, map_zero, zero_add]
  exact Finset.sum_eq_zero fun j hj => (Pj j).map_coord_zero (⟨0, by
    have := (Finset.mem_Icc.mp hj).1; omega⟩ : Fin j) rfl

@[tmio T, powerlib_foundation] theorem analyticAt_jetMap (e : E) :
    AnalyticAt ℝ (jetMap M Pj N) e := by
  have h : ∀ j, AnalyticAt ℝ (fun e : E => Pj j (fun _ => e)) e := fun j =>
    (Pj j).analyticAt.comp
      ((ContinuousLinearMap.pi fun _ : Fin j => ContinuousLinearMap.id ℝ E).analyticAt e)
  have hs := Finset.analyticAt_sum (Finset.Icc 2 N) fun j _ => h j
  have hs' : AnalyticAt ℝ (fun e : E => ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)) e := by
    convert hs using 1
    funext y
    rw [Finset.sum_apply]
  exact (M.analyticAt e).add hs'

@[tmio T, powerlib_foundation] theorem hasFDerivAt_jetMap : HasFDerivAt (jetMap M Pj N) M 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hx : (fun e : E => e) =O[𝓝 0] fun e => ‖e‖ := (isBigO_refl _ _).norm_right
  have hj : ∀ j ∈ Finset.Icc 2 N, (fun e : E => Pj j (fun _ => e)) =O[𝓝 0]
      fun e => ‖e‖ ^ 2 := fun j hj => by
    have h1 := FlipReduction.isBigO_multilin (Pj j) (FlipReduction.isBigO_diag (ι := Fin j) hx)
    rw [Fintype.card_fin] at h1
    exact h1.trans (FlipReduction.isBigO_norm_pow_of_le (Finset.mem_Icc.mp hj).1)
  refine ((IsBigO.sum hj).trans_isLittleO (isLittleO_norm_pow_id one_lt_two)).congr_left
    fun e => ?_
  rw [Finset.sum_apply, zero_add, jetMap_zero, sub_zero, jetMap, add_sub_cancel_left]

end JetMap

/-! ## A fixed point of a map on `ℝⁿ`, with the candidate constructed -/

section MapLevel

open NeimarkSackerReduction Map.NeimarkSackerHigher MvPolynomial

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- **From the Taylor polynomial to the map.** Let `P` have the expansion of order `N` at its
fixed point `p` with Taylor polynomial `T = jetMap M Pj N`, `W M = A W`, `W V = I`
(`A = rotCLM μ`), and `φ = pairJetGraph H N`. If the defect of `T` along `x ↦ V x + φ x` is
`O(‖x‖^N)` and the planar polynomial `W T(V x + φ x)` has the complex expansion `Pf` to order `N`,
then the same holds for `P`: the defect `Q(P(p + V x + φ x) − p) − φ(W(P(p + V x + φ x) − p))` is
`O(‖x‖^N)` and `cplx(W(P(p + V x + φ x) − p)) = Pf(cplx x) + O(‖x‖^{N+1})` (the remainder
`P − p − T` is `O(‖x‖^{N+1})` along the candidate). -/
@[tmio T, powerlib_foundation] theorem candidate_of_jetMap {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {N : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (N + 1))
    (H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) ℝⁿ)
    (hD : (fun x : ℝ² => jetMap M Pj N (V x + pairJetGraph H N x) -
        V (W (jetMap M Pj N (V x + pairJetGraph H N x))) -
        pairJetGraph H N (W (jetMap M Pj N (V x + pairJetGraph H N x)))) =O[𝓝 0]
          (fun x => ‖x‖ ^ N))
    {Pf : MvPolynomial (Fin 2) ℂ}
    (hs : (fun x : ℝ² => Map.cplx (W (jetMap M Pj N (V x + pairJetGraph H N x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) :
    (fun x : ℝ² => pairProj V W (P (p + (V x + pairJetGraph H N x)) - p) -
      pairJetGraph H N (W (P (p + (V x + pairJetGraph H N x)) - p))) =O[𝓝 0]
        (fun x => ‖x‖ ^ N) ∧
    (fun x : ℝ² => Map.cplx (W (P (p + (V x + pairJetGraph H N x)) - p)) -
      ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) := by
  set T := jetMap M Pj N with hTdef
  have hT := analyticAt_jetMap M Pj N 0
  have hT0 := jetMap_zero M Pj N
  have hTM := hasFDerivAt_jetMap M Pj N
  obtain ⟨hσa, hσ0, -⟩ := planar_along_candidate hT hT0 hTM hWM hWV H N
  set φ := pairJetGraph H N with hφdef
  -- the map and its Taylor polynomial along the candidate
  have hx : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ := (isBigO_refl _ _).norm_right
  have hγ : (fun x : ℝ² => V x + φ x) =O[𝓝 0] fun x => ‖x‖ :=
    ((V.isBigO_comp _ _).trans hx).add ((isBigO_pairJetGraph H N).trans
      (FlipReduction.isBigO_norm_pow_of_le (by norm_num)) |>.congr_right fun x => pow_one _)
  have hT' : ∀ e, ‖e‖ ≤ ρ₀ → ‖(fun e => P (p + e) - p - M e) e -
      ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ K * ‖e‖ ^ (N + 1) := fun e he => hTay e he
  have hR : (fun x : ℝ² => (P (p + (V x + φ x)) - p) - T (V x + φ x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) :=
    (FoldReduction.isBigO_taylor_order hρ₀ hT' tendsto_norm_zero hγ).congr_left fun x => by
      simp only [hTdef, jetMap]; abel
  have hWR := (W.isBigO_comp _ _).trans hR
  have hβ0 : Tendsto (fun x : ℝ² => W (T (V x + φ x))) (𝓝 0) (𝓝 0) := by
    have := hσa.continuousAt.tendsto
    rwa [hσ0] at this
  have htn : Tendsto (fun x : ℝ² => ‖x‖ ^ (N + 1)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := ℝ²)).pow (N + 1)
  have hα0 : Tendsto (fun x : ℝ² => W (P (p + (V x + φ x)) - p)) (𝓝 0) (𝓝 0) := by
    have h := hβ0.add (hWR.trans_tendsto htn)
    rw [add_zero] at h
    refine h.congr fun x => ?_
    rw [← map_add]; congr 1; abel
  have hφd := (isBigO_analytic_sub_norm (analyticAt_pairJetGraph H N 0) hα0 hβ0).trans
    ((hWR.norm_left).congr_left fun x => by rw [← map_sub])
  have hDP : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ N := by
    have h1 := (hR.sub ((V.isBigO_comp _ _).trans hWR)).sub hφd
    refine (hD.add (h1.trans (FlipReduction.isBigO_norm_pow_of_le (Nat.le_succ N)))).congr_left
      fun x => ?_
    simp only [pairProj_apply, map_sub]
    abel
  have hsP : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := by
    have h1 : (fun x : ℝ² => Map.cplx (W ((P (p + (V x + φ x)) - p) - T (V x + φ x)))) =O[𝓝 0]
        fun x => ‖x‖ ^ (N + 1) :=
      (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, one_mul])).trans
        hWR
    refine (hs.add h1).congr_left fun x => ?_
    rw [map_sub, Map.cplx_sub]
    ring
  exact ⟨hDP, hsP⟩

/-- **A pair of critical multipliers of a map on `ℝⁿ` at every order, with the candidate
constructed.** Under the hypotheses of
`NeimarkSackerHigherReduction.neimarkSacker_higher_of_candidate` without the candidate and the
planar expansion (`|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`, `M V = V A`, `W M = A W`, `W V = I`,
`A = rotCLM μ`, a power of `M − V A W` of norm below one, the expansion of order `N` of `P` with
Taylor polynomial `T = jetMap M Pj N`): there are `j`-linear `Hⱼ` (`W Hⱼ = 0`) whose polynomial
candidate `φ = ∑_{2 ≤ j ≤ N−1} Hⱼ(x, …, x)` solves the homological equations, the defect of `T`
along it being `O(‖x‖^N)` (`exists_pairJetCandidate`); the planar polynomial `W T(V x + φ x)`
has a complex expansion `Pf = μ z + O(|z|²)` to order `N` (`exists_cplx_expansion`); and for
every such `Pf` has a normal form, and the first nonvanishing radial coefficient of every
normal form `U, a, K` of `Pf` supplied by the caller decides `P`: `ρ_j < 0` ⇒ locally
asymptotically stable, `ρ_j > 0` ⇒ unstable (`2j + 1 ≤ N`). -/
@[tmio T, powerlib_foundation] theorem exists_neimarkSacker_higher {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (N + 1)) :
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) ℝⁿ,
      (∀ j v, W (H j v) = 0) ∧
      (fun x : ℝ² => jetMap M Pj N (V x + pairJetGraph H N x) -
        V (W (jetMap M Pj N (V x + pairJetGraph H N x))) -
        pairJetGraph H N (W (jetMap M Pj N (V x + pairJetGraph H N x)))) =O[𝓝 0]
          (fun x => ‖x‖ ^ N) ∧
      (∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) ∧
        (fun x : ℝ² => Map.cplx (W (jetMap M Pj N (V x + pairJetGraph H N x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) ∧
      ∀ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) →
        (fun x : ℝ² => Map.cplx (W (jetMap M Pj N (V x + pairJetGraph H N x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ (N + 1)) →
        (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
          (∀ k, N ≤ 2 * k → a k = 0) ∧
          (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
            (fun z => ‖z‖ ^ (N + 1))) ∧
        ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - X 0) → a 0 = μ →
          (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0]
            (fun z => ‖z‖ ^ (N + 1)) →
          ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
            (radialCoeff a K j < 0 → Map.LocalAsymptoticStable P p) ∧
              (0 < radialCoeff a K j → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set T := jetMap M Pj N with hTdef
  have hT := analyticAt_jetMap M Pj N 0
  have hT0 := jetMap_zero M Pj N
  have hTM := hasFDerivAt_jetMap M Pj N
  obtain ⟨H, hWH, hD⟩ := exists_pairJetCandidate hT hT0 hTM hMV hWM hWV hAn hAs
    (pow_norm_small hLm) N
  obtain ⟨hσa, hσ0, hσd⟩ := planar_along_candidate hT hT0 hTM hWM hWV H N
  refine ⟨H, hWH, hD, exists_cplx_expansion hσa hσ0 hσd hN, fun Pf hPf hs => ?_⟩
  obtain ⟨hDP, hsP⟩ := candidate_of_jetMap hWM hWV hρ₀ hTay H hD hs
  exact NeimarkSackerHigherReduction.neimarkSacker_higher_of_candidate hμ hN hres hP hPp hMV hWM
    hWV hm hLm hρ₀ hTay (hasStrictFDerivAt_pairJetGraph H N) (pairJetGraph_zero H N)
    (W_pairJetGraph H N hWH) hDP hPf hsP

end MapLevel

/-! ## A periodic orbit, with the candidate constructed -/

section OrbitLevel

open Set Matrix Function PoincareSection AndronovWittCritical PoincareMapJet FlowDerivative
  NeimarkSackerHigherReduction Map.NeimarkSackerHigher
open scoped Matrix.Norms.Operator

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-- **A complex pair of critical multipliers of a periodic orbit at every order, with the
candidate constructed.** Under the hypotheses of
`NeimarkSackerHigherReduction.orbit_of_neimarkSacker_higher` without the candidate and the planar
expansion (the Poincaré map `Π` of the orbit, `DΠ(p) = Mm` with the centre plane split off by
`V`, `W`, `A = rotCLM μ`, `|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`, `Lm = Mm − V A W` Schur
stable, the expansion of order `N` of `Π` with Taylor polynomial `T = jetPoly Mm Π N`): there
are `j`-linear `Hⱼ` (`W Hⱼ = 0`) whose candidate `φ = ∑_{2 ≤ j ≤ N−1} Hⱼ(x, …, x)` has defect
`O(‖x‖^N)` for `T`, the planar polynomial `W T(V x + φ x)` has a complex expansion
`Pf = μ z + O(|z|²)` to order `N`, and for every such `Pf` the first nonvanishing radial
coefficient `ρ_j` (`2j + 1 ≤ N`) of every normal form of `Pf` supplied by the caller (one
exists) decides the orbit: `ρ_j < 0` ⇒ `Π` locally asymptotically stable at `p` and the orbit
orbitally stable and attracting, `ρ_j > 0` ⇒ `Π` unstable at `p` and the orbit orbitally
unstable (`Π` read on `ℝⁿ` by `euclidMap`). -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_higher_constructed
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ}
    {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1)) :
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) (Fin n → ℝ),
      (∀ j v, W (H j v) = 0) ∧
      (fun x : ℝ² => jetPoly Mm Pj N (V x + pairJetGraph H N x) -
        V (W (jetPoly Mm Pj N (V x + pairJetGraph H N x))) -
        pairJetGraph H N (W (jetPoly Mm Pj N (V x + pairJetGraph H N x)))) =O[𝓝 0]
          (fun x => ‖x‖ ^ N) ∧
      (∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0) ∧
        (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj N (V x + pairJetGraph H N x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) ∧
      ∀ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0) →
        (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj N (V x + pairJetGraph H N x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ (N + 1)) →
        (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧
          (∀ k, N ≤ 2 * k → a k = 0) ∧
          (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
            (fun z => ‖z‖ ^ (N + 1))) ∧
        ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
          a 0 = μ → (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0]
            (fun z => ‖z‖ ^ (N + 1)) →
          ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
            (radialCoeff a K j < 0 →
              Map.LocalAsymptoticStable (FlipOrbit.euclidMap (poincareMap hfK τ))
                ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
              (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
                Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
                  Metric.infDist (x t) (range xs) < ε) ∧
              ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
                Metric.infDist (x 0) (range xs) < c →
                  Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
            (0 < radialCoeff a K j →
              Map.Unstable (FlipOrbit.euclidMap (poincareMap hfK τ))
                ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
              ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
                ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨hAn, hAs⟩ := NeimarkSackerReduction.rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set Mc := (Matrix.toLin' Mm).toContinuousLinearMap with hMc
  have hMV' : ∀ x, Mc (V x) = V (A x) := hMV
  have hWM' : ∀ e, W (Mc e) = A (W e) := hWM
  have hLc : Mc - V.comp (A.comp W) = (Matrix.toLin' Lm).toContinuousLinearMap := by
    ext1 e
    exact (hL e).symm
  have hsmall : ∀ δ > 0, ∃ k : ℕ, ‖(Mc - V.comp (A.comp W)) ^ k‖ < δ := by
    rw [hLc]; exact NeimarkSackerReduction.pow_toLin_norm_small hS
  have hTa := analyticAt_jetMap Mc Pj N 0
  have hT0 := jetMap_zero Mc Pj N
  have hTM := hasFDerivAt_jetMap Mc Pj N
  obtain ⟨H, hWH, hD⟩ := exists_pairJetCandidate hTa hT0 hTM hMV' hWM' hWV hAn hAs hsmall N
  obtain ⟨hσa, hσ0, hσd⟩ := planar_along_candidate hTa hT0 hTM hWM' hWV H N
  refine ⟨H, hWH, hD, exists_cplx_expansion hσa hσ0 hσd hN, fun Pf hPf hs => ?_⟩
  exact orbit_of_neimarkSacker_higher hfK hxs hT hper hne hr hsT hsec hPp hPD hμ hN hres hMV hWM
    hWV hL hS hρ₀ hTay (hasStrictFDerivAt_pairJetGraph H N) (pairJetGraph_zero H N)
    (W_pairJetGraph H N hWH) hD hPf hs

/-- **A complex pair of critical multipliers at every order, from the field, with the candidate
constructed.** `orbit_of_neimarkSacker_higher_constructed` for `f` of class `C^{N+1}`,
`Mm = sectionMatrix M f(p)` (`M` the monodromy) and `Πⱼ = PoincareMapJet.poincareJet f x_* T j`
(`AndronovWittDegenerateField.exists_jet_poincareMap`): there are a return time `τ` and a radius
`r` with the section property, `Π p = p`, `DΠ(p) = Mm` and the expansion of order `N` of
`Π = poincareMap τ` (exposed so that the verdicts on `Π` can be stated), the candidate `φ` and
the complex expansion `Pf` exist, and the first nonvanishing radial coefficient of every normal
form (supplied by the caller) of any such `Pf` decides `Π` at `p` and the orbit. -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_higher_field_constructed {N : ℕ}
    (hf : ContDiff ℝ (N + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {μ : ℂ} (hμ : ‖μ‖ = 1) (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ V x =
      V (Map.rotCLM μ x))
    (hWM : ∀ e, W (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e) =
      Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
      V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm) :
    ∃ τ : (Fin n → ℝ) → ℝ, ∃ r s : ℝ, 0 < r ∧ s ≤ T / 2 ∧
    (∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
    poincareMap hfK τ (xs 0) = xs 0 ∧
    HasStrictFDerivAt (poincareMap hfK τ)
      (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
        (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
    (∃ Cp ρ : ℝ, 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
      ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
        sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
        ∑ j ∈ Finset.Icc 2 N, poincareJet f xs T j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ (N + 1)) ∧
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) (Fin n → ℝ),
      (∀ j v, W (H j v) = 0) ∧
      (fun x : ℝ² =>
        jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) N (V x + pairJetGraph H N x) -
        V (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) N (V x + pairJetGraph H N x))) -
        pairJetGraph H N (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0))) (poincareJet f xs T) N (V x + pairJetGraph H N x)))) =O[𝓝 0]
            (fun x => ‖x‖ ^ N) ∧
      (∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0) ∧
        (fun x : ℝ² => Map.cplx (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs)
          T 0) (f (xs 0))) (poincareJet f xs T) N (V x + pairJetGraph H N x))) -
            ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) ∧
      ∀ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0) →
        (fun x : ℝ² => Map.cplx (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs)
          T 0) (f (xs 0))) (poincareJet f xs T) N (V x + pairJetGraph H N x))) -
            ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ (N + 1)) →
        (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧
          (∀ k, N ≤ 2 * k → a k = 0) ∧
          (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
            (fun z => ‖z‖ ^ (N + 1))) ∧
        ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
          a 0 = μ → (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0]
            (fun z => ‖z‖ ^ (N + 1)) →
          ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
            (radialCoeff a K j < 0 →
              Map.LocalAsymptoticStable (FlipOrbit.euclidMap (poincareMap hfK τ))
                ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
              (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
                Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
                  Metric.infDist (x t) (range xs) < ε) ∧
              ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
                Metric.infDist (x 0) (range xs) < c →
                  Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
            (0 < radialCoeff a K j →
              Map.Unstable (FlipOrbit.euclidMap (poincareMap hfK τ))
                ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
              ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
                ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    AndronovWittDegenerateField.exists_jet_poincareMap (N := N) hf hfK hxs hT hper hne hN
  refine ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨C, ρ, hρ, hTay⟩, ?_⟩
  exact orbit_of_neimarkSacker_higher_constructed hfK hxs hT hper hne hr hsT hsec hPp hPD hμ hN
    hres hMV hWM hWV hL hS hρ hTay

end OrbitLevel

end powerlib.Periodic.NeimarkSackerJetCandidate
