import theorem.Periodic.FoldReduction
import theorem.Map.DegenerateFlipCoefficients
import theorem.Map.DegenerateFold
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # A simple multiplier `±1` at any order: the centre map from a candidate curve

`theorem/Periodic/FoldReduction.lean` decides a fixed point `p` of a map `P : ℝⁿ → ℝⁿ` with a
simple multiplier `+1` and a stable complement through the fold coefficient `a` and the cubic
coefficient `b`; `a = b = 0` was left open. This module decides it at every order, and the
multiplier `−1` likewise at every odd order of the second iterate.

* **The centre manifold near a candidate at `μ = ±1`.** If a curve `t ↦ p + t v + η(t)`
  (`w ∘ η = 0`, `η'(0) = 0`) is invariant up to `O(t^q)`, the stable coordinate of the centre
  manifold is `η + O(x^q)` and the restricted map is `r(x) = μ x + w N(x v + y(x))`
  (`exists_reduced_map_near_candidate_at`, the proof of
  `FlipReduction.exists_reduced_map_near_candidate` in the coordinates of the reflected monodromy,
  `FoldReduction.coordMap_conj_at`). With an expansion of order `q` of `P`,
  `r(x) = w(P(p + x v + η(x)) − p) + O(x^{q+1})` (`exists_reduced_map_of_candidate_taylor`; the
  nonlinearity changes by `O(x · x^q)`, `isBigO_sub_of_taylor_order`).
* **Decisions.** At `+1`, if the scalar map along the candidate is `t + c t^k + O(t^{k+1})`,
  `c ≠ 0`, the first nonvanishing coefficient decides (`Map.firstCoeff_decides`): `k` even or
  `c > 0` — unstable; `k` odd and `c < 0` — locally asymptotically, not exponentially, stable
  (`firstCoeff_of_candidate`). At `−1`, if its second iterate is `t − κ t^{2j+1} + O(t^{2j+2})`,
  `κ > 0` gives local asymptotic stability, `κ < 0` instability (`flip_of_candidate`, through
  `Map.localAsymptoticStable_of_iterate_two`, `Map.unstable_of_iterate_two`).
* **The coefficients from the Taylor expansion.** For
  `‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{q+1}` and the polynomial candidate
  `η(t) = ∑_{2 ≤ j ≤ q−1} tʲ kⱼ` of the projection method (`jetGraph`, `kⱼ ∈ ker w`), the
  map along the candidate is the scalar polynomial `σ(t) = μ t + w N₀(t)` and its invariance
  defect is the polynomial `D₀(t) = M η(t) + Q N₀(t) − η(σ(t))`, both up to `O(t^{q+1})`, where
  `N₀(t) = ∑_{2 ≤ i ≤ q} Pᵢ(γ(t), …, γ(t))`, `γ(t) = t v + η(t)` (`jetNonlin`, `jetScalar`,
  `jetDefect`, `jet_expansion`). The coefficient of `tʲ` in `D₀` is
  `(M − μʲ) kⱼ + Q nⱼ − ∑_{2 ≤ i < j} [tʲ](σⁱ) kᵢ` with `nⱼ = [tʲ] N₀` (which reads only
  `k₂, …, k_{j−1}`): `D₀ = O(t^q)` is the recursion `(μʲ − M) kⱼ = Q nⱼ − ∑_{i<j} [tʲ](σⁱ) kᵢ`,
  `j = 2, …, q − 1`, and the coefficients of the restricted map are `rⱼ = [tʲ] σ = w nⱼ`. So the
  theorems take `D₀ = O(t^q)` and `σ = μ t + c t^q + O(t^{q+1})` (resp. the expansion of `σ∘σ`)
  as conditions on explicit polynomials in `M`, `Pⱼ`, `v`, `w`, `kⱼ`
  (`firstCoeff_of_jet`, `flip_of_jet`); the change of coordinates is `jet_conj`.

Scope.
* The setting of `theorem/Periodic/FoldReduction.lean`: the map semantics on
  `ℝⁿ = EuclideanSpace ℝ (Fin n)`, a map `P` with fixed point `p` and strict derivative `M`
  there, the spectral hypothesis in projector form (`M v = μ v`, `w ∘ M = μ w`, `w v = 1`,
  `|μ| = 1`, a power of `M − μ v wᵀ` of norm below one). For a period or Poincaré map, `P` and its
  expansion of order `q` are **hypotheses** (`Pⱼ` homogeneous `j`-linear, a
  `FormalMultilinearSeries`, not assumed symmetric).
* The `kⱼ` exist (`exists_jetCandidate`): order by order the defect is `t^J d + O(t^{J+1})` with
  `d ∈ ker w` (the leading coefficient of a smooth function, by Taylor's theorem), and
  `(μ^J − M) k_J = d` is solvable in `ker w` since every other multiplier lies inside the unit
  circle (`exists_homological_pow`); the theorems accept any `kⱼ ∈ ker w` with
  `D₀ = O(t^q)`, and every such choice gives the verdict on `P`, so the parity of `q` and the
  sign of `c` do not depend on it (`exists_jet_firstCoeff`, `exists_jet_flip`: the verdicts with
  the candidate constructed).
* If every coefficient of the restricted map vanishes (a flat jet) nothing is decided
  (`Map.flat_jet_undecided`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), Ch. 4 and Ch. 9 (the
fold and its degeneracies, normal forms `η ↦ η + c ηᵏ`), §5.4 (restricted maps by the projection
method: homological equations order by order); Carr, *Applications of Centre Manifold Theory*
(1981), Ch. 2 (Theorem 3, the approximation theorem); Whitley, Bull. London Math. Soc. 15 (1983);
the open item of `theorem/Periodic/FoldReduction.lean` (Scope: "`a = b = 0` is not decided (the
quartic and higher coefficients are needed …)").

Results.
* Taylor expansions of any order: `isBigO_taylor_order`, `isBigO_sub_of_taylor_order`.
* The reduction at `μ = ±1`: `exists_reduced_map_near_candidate_at`,
  `exists_reduced_map_of_candidate_taylor`.
* **Decisions from a candidate**: `firstCoeff_of_candidate` (`+1`, any order),
  `flip_of_candidate` (`−1`, any odd order of the second iterate).
* The polynomial candidate: `jetGraph`, `jetNonlin`, `jetScalar`, `jetDefect`, `jetGraph_zero`,
  `w_jetGraph`, `hasStrictDerivAt_jetGraph`, `norm_jetGraph_sub_le`, `jet_expansion`;
  `conjSeries`, `conjSeries_apply`, `jet_conj` (change of coordinates).
* **Decisions from the Taylor coefficients**: `firstCoeff_of_jet`, `flip_of_jet`.
* **The candidate exists**: `exists_homological_pow` (the homological equation of order `J`),
  `exists_jetCandidate` (the recursion); `exists_jet_firstCoeff`, `exists_jet_flip` (the
  decisions with the candidate constructed).

Corrections.
None: an extension (the degenerate fold `a = b = 0` of `theorem/Periodic/FoldReduction.lean` and
the flip at every odd order).

Family and connection conclusions.
None: static evidence on maps (the period or Poincaré map of a periodic orbit).
-/

noncomputable section

open Filter Topology Asymptotics

namespace powerlib.Periodic.FoldReduction

open FlipReduction

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-! ## Taylor expansions of any order along curves -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Taylor remainder of order `q` along a function of order one.** If
`‖N e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{q+1}` near `0`, `α = O(g)` and `g → 0`, then the
remainder along `α` is `O(g^{q+1})`. -/
@[tmio T, powerlib_foundation] theorem isBigO_taylor_order {N : E → E}
    {Pj : FormalMultilinearSeries ℝ E E} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖N e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ K * ‖e‖ ^ (q + 1))
    {Z : Type*} {l : Filter Z} {g : Z → ℝ} (hg : Tendsto g l (𝓝 0)) {α : Z → E}
    (hα : α =O[l] g) :
    (fun z => N (α z) - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => α z)) =O[l]
      fun z => g z ^ (q + 1) := by
  have hR0 : (fun e => N e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e))
      =O[𝓝 (0 : E)] fun e => ‖e‖ ^ (q + 1) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hρ₀] with e he
    rw [Metric.mem_closedBall, dist_zero_right] at he
    rw [norm_pow, norm_norm]
    exact hTay e he
  exact (hR0.comp_tendsto (hα.trans_tendsto hg)).trans (hα.norm_left.pow (q + 1))

/-- **The map at two nearby points, from an expansion of order `q`.** If `α, β = O(g)`,
`α − β = O(g^q)` and `g → 0`, then `N(α) − N(β) = O(g^{q+1})`: the homogeneous terms of degree
`j ≥ 2` change by `O(g^{j−1} g^q)`, the remainders are `O(g^{q+1})`. -/
@[tmio T, powerlib_foundation] theorem isBigO_sub_of_taylor_order {N : E → E}
    {Pj : FormalMultilinearSeries ℝ E E} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖N e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ K * ‖e‖ ^ (q + 1))
    {Z : Type*} {l : Filter Z} {g : Z → ℝ} (hg : Tendsto g l (𝓝 0)) {α β : Z → E}
    (hα : α =O[l] g) (hβ : β =O[l] g) (hαβ : (fun z => α z - β z) =O[l] fun z => g z ^ q) :
    (fun z => N (α z) - N (β z)) =O[l] fun z => g z ^ (q + 1) := by
  have hj : ∀ j ∈ Finset.Icc 2 q, (fun z => Pj j (fun _ => α z) - Pj j (fun _ => β z)) =O[l]
      fun z => g z ^ (q + 1) := fun j hj => by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hαβ' : (fun z => (fun _ : Fin j => α z) - fun _ => β z) =O[l] fun z => g z ^ q :=
      (isBigO_diag hαβ).congr_left fun z => by funext i; simp
    have h := isBigO_multilin_sub (Pj j) (isBigO_diag hα) (isBigO_diag hβ) hαβ'
    rw [Fintype.card_fin] at h
    exact h.trans ((Dynamics.isBigO_pow_of_tendsto hg (by omega : q + 1 ≤ j - 1 + q)).congr_left
      fun z => by rw [pow_add])
  have hsum : (fun z => ∑ j ∈ Finset.Icc 2 q, (Pj j (fun _ => α z) - Pj j (fun _ => β z)))
      =O[l] fun z => g z ^ (q + 1) :=
    (IsBigO.sum hj).congr_left fun z => Finset.sum_apply z _ _
  have hRα := isBigO_taylor_order hρ₀ hTay hg hα
  have hRβ := isBigO_taylor_order hρ₀ hTay hg hβ
  refine ((hRα.sub hRβ).add hsum).congr_left fun z => ?_
  rw [Finset.sum_sub_distrib]
  abel

end Taylor

/-! ## The centre manifold near a candidate curve, at a multiplier `μ = ±1` -/

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {v : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {μ : ℝ}

/-- **The centre manifold near a candidate curve, at a simple multiplier `μ = ±1`.** Let
`P : ℝⁿ → ℝⁿ` fix `p` with strict derivative `M`, `M v = μ v`, `w ∘ M = μ w`, `w v = 1`,
`|μ| = 1`, and a power of the deflated map `M − μ v wᵀ` of norm below one. Let `η : ℝ → ℝⁿ`
(`η(0) = 0`, `η'(0) = 0` strictly, `w ∘ η = 0`) describe a candidate curve `t ↦ p + t v + η(t)`
whose invariance defect `Q(P(p + t v + η t) − p) − η(w(P(p + t v + η t) − p))` is `O(t^q)`
(`Q e = e − (w e) v`, `q ≥ 1`). Then there are a map `r : ℝ¹ → ℝ¹` (the map restricted to a
centre manifold, in the coordinate `w`) and the stable coordinate `y` of that centre manifold,
with `y(x) = η(x) + O(‖x‖^q)` and `r(x) = μ x + w N(x v + y(x))` near `0`
(`N e = P(p + e) − p − M e`), whose local asymptotic stability gives that of `P` at `p`, and
which is Lyapunov stable exactly when `P` is. At `μ = −1` this is
`FlipReduction.exists_reduced_map_near_candidate`; the coordinates are those of the reflected
monodromy (`coordMap_conj_at`). -/
@[tmio T, powerlib_foundation] theorem exists_reduced_map_near_candidate_at {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} (hμ : |μ| = 1) (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = μ • v)
    (hw : ∀ e, w (M e) = μ * w e) (hwv : w v = 1) {m : ℕ} (hm : 0 < m)
    (hLm : ‖deflateAt M v w μ ^ m‖ < 1) {η : ℝ → ℝⁿ} (hη : HasStrictDerivAt η 0 0)
    (hη0 : η 0 = 0) (hwη : ∀ t, w (η t) = 0) {q : ℕ} (hq : 1 ≤ q)
    (hD : (fun t : ℝ => specProj v w (P (p + (t • v + η t)) - p) -
      η (w (P (p + (t • v + η t)) - p))) =O[𝓝 0] fun t => t ^ q) :
    ∃ r : ℝ¹ → ℝ¹, ∃ y : ℝ¹ → ℝⁿ,
      (fun x : ℝ¹ => y x - η (x 0)) =O[𝓝 0] (fun x => ‖x‖ ^ q) ∧
      (∀ᶠ x in 𝓝 0, r x 0 = μ * x 0 + w (nonlin P p M (x 0 • v + y x))) ∧
      (Map.LocalAsymptoticStable r 0 → Map.LocalAsymptoticStable P p) ∧
      (Map.LyapunovStable r 0 ↔ Map.LyapunovStable P p) := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hv' : reflect M v w μ v = -v := reflect_self hv hwv
  have hw' : ∀ e, w (reflect M v w μ e) = -w e := w_reflect hw hwv
  rw [← deflate_reflect] at hLm
  set Ld := deflate (reflect M v w μ) v w with hLdef
  have hLd : ∀ e, Ld e = M e - (μ * w e) • v := fun e => by
    rw [hLdef, deflate_reflect, deflateAt_apply]
  obtain ⟨θ, hθ0, hθ1, hθm⟩ := exists_rate hm hLm
  -- the size of the nonlinearities
  have hεr : 0 < (1 - θ) / (2 * ((q : ℝ) + 2)) := div_pos (by linarith) (by positivity)
  let ε : NNReal := ⟨(1 - θ) / (2 * ((q : ℝ) + 2)), hεr.le⟩
  have hεe : (ε : ℝ) = (1 - θ) / (2 * ((q : ℝ) + 2)) := rfl
  have hε0 : 0 < ε := by rw [← NNReal.coe_pos, hεe]; exact hεr
  have hqε : ((q : ℝ) + 2) * ε = (1 - θ) / 2 := by rw [hεe]; field_simp
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hεpos : (0 : ℝ) < ε := hεr
  have h3ε : 3 * (ε : ℝ) ≤ (1 - θ) / 2 := by nlinarith
  have hgap : θ + 3 * ε < 1 := by linarith
  have hθ2 : θ + 2 * ε < 1 := by linarith
  have hεa : (ε : ℝ) < 1 := by linarith
  have hκ1 : θ + ε < 1 - ε := by linarith
  have hκq : θ + ε < (1 - ε) ^ q := by
    have hb := one_add_mul_le_pow (a := -(ε : ℝ)) (by linarith) q
    rw [← sub_eq_add_neg] at hb
    nlinarith
  -- coordinates and the linear part
  set Φ := coordMap (reflect M v w μ) v w m θ with hΦ
  set Ψ := coordInv (n := n) v hm with hΨ
  set B := orbitShift m hm θ Ld with hBdef
  set A : ℝ¹ →L[ℝ] ℝ¹ := μ • ContinuousLinearMap.id ℝ ℝ¹ with hAdef
  have hAs : Function.Surjective A := fun x => ⟨μ⁻¹ • x, by
    rw [hAdef, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hμ0, one_smul]⟩
  have hA : ∀ x, 1 * ‖x‖ ≤ ‖A x‖ := fun x => by
    rw [hAdef, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, hμ]
  have hB : ∀ u, ‖B u‖ ≤ θ * ‖u‖ := norm_orbitShift_le hm hθ0 hθm
  -- the cut-off nonlinearity
  obtain ⟨hN', hN0⟩ := nonlin_spec hP hPp
  set ε' : NNReal := ε / ((‖Φ‖₊ + 1) * (‖Ψ‖₊ + 1)) with hε'
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨ρ₁, hρ₁, Nc, hNcl, hNc0, hNcN⟩ :=
    Map.CenterManifold.exists_lipschitz_cutoff hN' hN0 hε'0
  set f := cutF (reflect M v w μ) v w hm θ Nc with hfdef
  set g := cutG (reflect M v w μ) v w hm θ Nc with hgdef
  have hK : ‖Φ‖₊ * ε' * ‖Ψ‖₊ ≤ ε := by
    rw [hε', ← NNReal.coe_le_coe]
    push_cast
    have ha := norm_nonneg Φ
    have hb := norm_nonneg Ψ
    have hε := ε.coe_nonneg
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε ha, mul_nonneg hε hb, mul_nonneg (mul_nonneg hε ha) hb]
  have hfl : LipschitzWith ε f := (lipschitzWith_cut hm θ hNcl).1.weaken hK
  have hgl : LipschitzWith ε g := (lipschitzWith_cut hm θ hNcl).2.weaken hK
  have hf0 : f 0 = 0 := by simp [hfdef, cutF, hNc0]
  have hg0 : g 0 = 0 := by simp [hgdef, cutG, hNc0]
  -- the centre manifold, its range and its graph
  set h := Map.CenterManifold.centreGraph A B f g with hhdef
  obtain ⟨hh, hh0, hinv⟩ :=
    Map.CenterManifold.centreGraph_spec hAs hA hB hθ0.le hfl hgl hf0 hg0 (by simpa using hgap)
  set T : ℝⁿ →L[ℝ] (Fin m → ℝⁿ) := (orbitEmb m θ Ld).comp (specProj v w) with hTdef
  set Kr : Submodule ℝ (Fin m → ℝⁿ) := LinearMap.range (T : ℝⁿ →ₗ[ℝ] (Fin m → ℝⁿ)) with hKr
  have hKc : IsClosed (Kr : Set (Fin m → ℝⁿ)) := Submodule.closed_of_finiteDimensional _
  have hBK : ∀ y ∈ Kr, B y ∈ Kr := by
    rintro _ ⟨z, rfl⟩
    refine ⟨reflect M v w μ z, ?_⟩
    simp only [hTdef, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
      Function.comp_apply, hBdef]
    rw [orbitShift_orbitEmb hm hθ0.ne', (deflate_specProj hv' hw' hwv z).1]
  have hgK : ∀ x, ∀ y ∈ Kr, g (x, y) ∈ Kr := fun x y _ => ⟨Nc (Ψ (x, y)), rfl⟩
  have hhK : ∀ x, h x ∈ Kr := fun x =>
    Map.CenterManifold.centreGraph_mem hKc hBK hgK hAs hA hB hθ0.le hfl hgl hf0 hg0
      (by simpa using hgap) x
  have hgraph : ∀ x, Φ (Ψ (x, h x)) = (x, h x) := fun x => by
    obtain ⟨z, hz⟩ := hhK x
    rw [← hz]
    exact coordMap_coordInv hwv hm θ x z
  -- the map read in the coordinates
  have hG : ∀ e, ‖e‖ < ρ₁ →
      Φ ((fun e => P (p + e) - p) e) = Map.CenterManifold.splitMap A B f g (Φ e) :=
    fun e he => coordMap_conj_at hv hw hwv hm hθ0.ne' (hNcN e he.le)
  -- identities along a curve `e = t v + y`, `w y = 0`
  have hPe : ∀ e, P (p + e) - p = M e + nonlin P p M e := fun e => by simp only [nonlin]; abel
  have hwP : ∀ (t : ℝ) (y : ℝ¹ → ℝⁿ) (x : ℝ¹), w (y x) = 0 →
      w (P (p + (t • v + y x)) - p) = μ * t + w (nonlin P p M (t • v + y x)) :=
    fun t y x hy => by
      rw [hPe, map_add, hw]
      simp [map_add, map_smul, hwv, hy]
  -- the candidate graph in the coordinates
  set φ : ℝ¹ → (Fin m → ℝⁿ) := fun x => orbitEmb m θ Ld (η (x 0)) with hφdef
  have hφ0 : φ 0 = 0 := by simp [hφdef, hη0]
  have hp0 : HasStrictFDerivAt (fun x : ℝ¹ => x 0)
      (EuclideanSpace.proj (0 : Fin 1) : ℝ¹ →L[ℝ] ℝ) 0 := by
    have e : (fun x : ℝ¹ => x 0) = ⇑(EuclideanSpace.proj (0 : Fin 1) : ℝ¹ →L[ℝ] ℝ) := by
      funext x; simp
    rw [e]
    exact ContinuousLinearMap.hasStrictFDerivAt (EuclideanSpace.proj (0 : Fin 1) : ℝ¹ →L[ℝ] ℝ)
  have hφ : HasStrictFDerivAt φ (0 : ℝ¹ →L[ℝ] (Fin m → ℝⁿ)) 0 := by
    have h2 : HasStrictFDerivAt η (0 : ℝ →L[ℝ] ℝⁿ) ((fun x : ℝ¹ => x 0) 0) := by
      have := hη.hasStrictFDerivAt
      simpa using this
    have h3 := (orbitEmb m θ Ld).hasStrictFDerivAt.comp (0 : ℝ¹) (h2.comp (0 : ℝ¹) hp0)
    convert h3 using 1
    ext x
    simp
  have hx0lim : Tendsto (fun x : ℝ¹ => x 0) (𝓝 0) (𝓝 0) := by
    simpa using hp0.continuousAt.tendsto
  have hu1' : (fun x : ℝ¹ => x 0) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
    simpa using isBigO_coord_pow 1
  have hηO : (fun x : ℝ¹ => η (x 0)) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
    have h1 : η =O[𝓝 0] fun t : ℝ => t := by
      have := hη.hasDerivAt.isLittleO
      simp only [hη0, sub_zero, smul_zero] at this
      exact this.isBigO
    exact (h1.comp_tendsto hx0lim).trans hu1'
  have heη : (fun x : ℝ¹ => x 0 • v + η (x 0)) =O[𝓝 0] fun x => ‖x‖ ^ 1 :=
    (isBigO_smul_const hu1' v).add hηO
  have hnorm0 : Tendsto (fun x : ℝ¹ => ‖x‖ ^ 1) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := ℝ¹)).pow 1
  have hevη : ∀ᶠ x : ℝ¹ in 𝓝 0, ‖x 0 • v + η (x 0)‖ ≤ ρ₁ := by
    have := (heη.trans_tendsto hnorm0).eventually (Metric.closedBall_mem_nhds 0 hρ₁)
    filter_upwards [this] with x hx
    simpa using hx
  -- its invariance defect is `−T D` with the defect `D` in `ℝⁿ`
  have hDc : (fun x => φ (A x + f (x, φ x)) - B (φ x) - g (x, φ x)) =O[𝓝 0]
      fun x => ‖x‖ ^ q := by
    have hD' := ((hD.comp_tendsto hx0lim).trans (isBigO_coord_pow q))
    refine (((orbitEmb m θ Ld).isBigO_comp _ _).trans hD').neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hevη] with x hx1
    have hΨφ : coordInv v hm (x, φ x) = x 0 • v + η (x 0) := by
      rw [coordInv_apply]
      show x 0 • v + orbitEmb m θ Ld (η (x 0)) ⟨0, hm⟩ = _
      rw [orbitEmb_zero]
    have hNe := hNcN _ hx1
    have hfφ : f (x, φ x) = centreCoord w (nonlin P p M (x 0 • v + η (x 0))) := by
      simp only [hfdef, cutF, hΨφ, hNe]; rfl
    have hgφ : g (x, φ x) =
        orbitEmb m θ Ld (specProj v w (nonlin P p M (x 0 • v + η (x 0)))) := by
      simp only [hgdef, cutG, hΨφ, hNe]; rfl
    have hc : (A x + f (x, φ x)) 0 = μ * x 0 + w (nonlin P p M (x 0 • v + η (x 0))) := by
      rw [hfφ]; simp [hAdef, centreCoord_apply_zero]
    have hQP : specProj v w (P (p + (x 0 • v + η (x 0))) - p) =
        Ld (η (x 0)) + specProj v w (nonlin P p M (x 0 • v + η (x 0))) := by
      rw [hPe, map_add, specProj_apply (e := M _), hw, hLd, hwη]
      simp only [map_add, map_smul, hv, hwv, hwη, smul_eq_mul, mul_one, add_zero, mul_zero,
        zero_smul, sub_zero]
      module
    have hwP' := hwP (x 0) (fun x => η (x 0)) x (hwη _)
    show -(orbitEmb m θ Ld (specProj v w (P (p + (x 0 • v + η (x 0))) - p) -
        η (w (P (p + (x 0 • v + η (x 0))) - p)))) =
      orbitEmb m θ Ld (η ((A x + f (x, φ x)) 0)) - B (orbitEmb m θ Ld (η (x 0))) - g (x, φ x)
    rw [hc, hBdef, orbitShift_orbitEmb hm hθ0.ne', hgφ, hQP, hwP']
    simp only [map_sub, map_add]
    abel
  -- the approximation of the centre manifold by the candidate
  have happrox := Map.CenterManifold.isBigO_sub_of_defect hAs hA hB hθ0.le hfl hgl hf0 hg0
    (by simpa using hεa) hh hh0 hinv hφ hφ0 hq hDc (by simpa using hκq) (by simpa using hκ1)
  set π₀ : (Fin m → ℝⁿ) →L[ℝ] ℝⁿ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) ⟨0, hm⟩
    with hπ₀
  have hy : (fun x : ℝ¹ => h x ⟨0, hm⟩ - η (x 0)) =O[𝓝 0] fun x => ‖x‖ ^ q := by
    refine ((π₀.isBigO_comp _ _).trans happrox).congr_left fun x => ?_
    show (h x - orbitEmb m θ Ld (η (x 0))) ⟨0, hm⟩ = _
    rw [Pi.sub_apply, orbitEmb_zero]
  have heh : (fun x : ℝ¹ => x 0 • v + h x ⟨0, hm⟩) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
    have := heη.add (hy.trans (isBigO_norm_pow_of_le hq))
    refine this.congr_left fun x => ?_
    abel
  have hevh : ∀ᶠ x : ℝ¹ in 𝓝 0, ‖x 0 • v + h x ⟨0, hm⟩‖ ≤ ρ₁ := by
    have := (heh.trans_tendsto hnorm0).eventually (Metric.closedBall_mem_nhds 0 hρ₁)
    filter_upwards [this] with x hx
    simpa using hx
  refine ⟨Map.CenterManifold.reducedMap A f h, fun x => h x ⟨0, hm⟩, hy, ?_,
    fun hr => localAsymptoticStable_of_translate
      (Map.CenterManifold.localAsymptoticStable_of_reduced hB hθ0.le hfl hgl hθ2 hh hh0 hinv
        (coordInv_coordMap hm θ) hρ₁ hG hr),
    fun hr => lyapunovStable_of_translate
      (Map.CenterManifold.lyapunovStable_of_reduced hAs hA hB hθ0.le hfl hgl
        (by simpa using hgap) hθ2 hh hh0 hinv (coordInv_coordMap hm θ) hρ₁ hG hr),
    fun hLS => Map.CenterManifold.lyapunovStable_reduced hh hh0 hinv hgraph hρ₁ hG
      (lyapunovStable_translate hLS)⟩
  filter_upwards [hevh] with x hxh
  have hΨh : coordInv v hm (x, h x) = x 0 • v + h x ⟨0, hm⟩ := by rw [coordInv_apply]
  have hfh : f (x, h x) = centreCoord w (nonlin P p M (x 0 • v + h x ⟨0, hm⟩)) := by
    simp only [hfdef, cutF, hΨh, hNcN _ hxh]; rfl
  rw [Map.CenterManifold.reducedMap, hfh]
  simp [hAdef, centreCoord_apply_zero]

/-- **The restricted map is the scalar map along the candidate.** Under the hypotheses of
`exists_reduced_map_near_candidate_at`, let `P` have an expansion of order `q`,
`‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{q+1}` on `‖e‖ ≤ ρ₀`. Then the map
`r` restricted to the centre manifold satisfies `r(x) = w(P(p + x v + η(x)) − p) + O(‖x‖^{q+1})`:
the centre manifold and the candidate differ by `O(‖x‖^q)` and the nonlinearity changes by
`O(‖x‖ · ‖x‖^q)` (`isBigO_sub_of_taylor_order`). No Lipschitz flatness of `N` is assumed
(compare `FlipReduction.exists_reduced_map_of_candidate`). -/
@[tmio T, powerlib_foundation] theorem exists_reduced_map_of_candidate_taylor {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} (hμ : |μ| = 1) (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = μ • v)
    (hw : ∀ e, w (M e) = μ * w e) (hwv : w v = 1) {m : ℕ} (hm : 0 < m)
    (hLm : ‖deflateAt M v w μ ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    {η : ℝ → ℝⁿ} (hη : HasStrictDerivAt η 0 0) (hη0 : η 0 = 0) (hwη : ∀ t, w (η t) = 0)
    (hq : 1 ≤ q)
    (hD : (fun t : ℝ => specProj v w (P (p + (t • v + η t)) - p) -
      η (w (P (p + (t • v + η t)) - p))) =O[𝓝 0] fun t => t ^ q) :
    ∃ r : ℝ¹ → ℝ¹,
      (fun x : ℝ¹ => r x 0 - w (P (p + (x 0 • v + η (x 0))) - p)) =O[𝓝 0]
        (fun x => ‖x‖ ^ (q + 1)) ∧
      (Map.LocalAsymptoticStable r 0 → Map.LocalAsymptoticStable P p) ∧
      (Map.LyapunovStable r 0 ↔ Map.LyapunovStable P p) := by
  obtain ⟨r, y, hy, hr, hLAS, hLS⟩ :=
    exists_reduced_map_near_candidate_at hμ hP hPp hv hw hwv hm hLm hη hη0 hwη hq hD
  refine ⟨r, ?_, hLAS, hLS⟩
  have hTay' : ∀ e, ‖e‖ ≤ ρ₀ → ‖nonlin P p M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1) := hTay
  have hg : Tendsto (fun x : ℝ¹ => ‖x‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hx0 : (fun x : ℝ¹ => x 0) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_eq_abs, norm_norm, ← NormalForm.norm_state1])
  have hx0lim : Tendsto (fun x : ℝ¹ => x 0) (𝓝 0) (𝓝 0) := hx0.trans_tendsto hg
  have hηO : (fun x : ℝ¹ => η (x 0)) =O[𝓝 0] fun x => ‖x‖ := by
    have h1 : η =O[𝓝 0] fun t : ℝ => t := by
      have := hη.hasDerivAt.isLittleO
      simp only [hη0, sub_zero, smul_zero] at this
      exact this.isBigO
    exact (h1.comp_tendsto hx0lim).trans hx0
  have hy' : (fun x : ℝ¹ => y x - η (x 0)) =O[𝓝 0] fun x => ‖x‖ :=
    hy.trans ((isBigO_norm_pow_of_le hq).congr_right fun x => pow_one _)
  have hyO : y =O[𝓝 0] fun x => ‖x‖ := (hy'.add hηO).congr_left fun x => sub_add_cancel _ _
  have hα : (fun x : ℝ¹ => x 0 • v + y x) =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_smul_const hx0 v).add hyO
  have hβ : (fun x : ℝ¹ => x 0 • v + η (x 0)) =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_smul_const hx0 v).add hηO
  have hαβ : (fun x : ℝ¹ => (x 0 • v + y x) - (x 0 • v + η (x 0))) =O[𝓝 0]
      fun x => ‖x‖ ^ q := hy.congr_left fun x => by abel
  have hN := isBigO_sub_of_taylor_order hρ₀ hTay' hg hα hβ hαβ
  have hPe : ∀ e, P (p + e) - p = M e + nonlin P p M e := fun e => by simp only [nonlin]; abel
  refine ((w.isBigO_comp _ _).trans hN).congr' ?_ (Eventually.of_forall fun x => by simp)
  filter_upwards [hr] with x hx
  rw [hx, hPe, map_add, hw, map_sub]
  simp only [map_add, map_smul, hwv, hwη, smul_eq_mul, mul_one, add_zero]
  ring

/-- A bound `r(x) − R(x 0) = O(‖x‖^j)` near `0` read as an explicit remainder on a ball. -/
@[tmio T, powerlib_foundation] private theorem bound_of_isBigO {r : ℝ¹ → ℝ¹} {R : ℝ → ℝ}
    {j : ℕ} (h : (fun x : ℝ¹ => r x 0 - R (x 0)) =O[𝓝 0] fun x => ‖x‖ ^ j) :
    ∃ ρ > 0, ∃ K, ∀ y : ℝ¹, ‖y‖ ≤ ρ → |r y 0 - R (y 0)| ≤ K * |y 0| ^ j := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨r₀, hr₀, hCb⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨r₀ / 2, half_pos hr₀, C, fun y hy => ?_⟩
  have := hCb (show dist y 0 < r₀ by rw [dist_zero_right]; linarith)
  rwa [Real.norm_eq_abs, norm_pow, norm_norm, NormalForm.norm_state1] at this

/-- **A simple multiplier `+1` decided at any order, from a candidate curve.** Let `P : ℝⁿ → ℝⁿ`
fix `p` with strict derivative `M`, `M v = v`, `w ∘ M = w`, `w v = 1`, a power of `M − v wᵀ` of
norm below one (every other multiplier strictly inside the unit circle), and an expansion of order
`k ≥ 2`, `‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ k} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{k+1}`. Let a candidate curve
`t ↦ p + t v + η(t)` (`η(0) = 0`, `η'(0) = 0` strictly, `w ∘ η = 0`) have invariance defect
`O(t^k)` and let the scalar map along it be `w(P(p + t v + η(t)) − p) = t + c t^k + O(t^{k+1})`
with `c ≠ 0`. Then: `k` even ⇒ `p` is unstable; `k` odd, `c > 0` ⇒ unstable; `k` odd, `c < 0` ⇒
locally asymptotically, not exponentially, stable (`Map.firstCoeff_decides` for the map
restricted to a centre manifold, `exists_reduced_map_of_candidate_taylor`). -/
@[tmio T, powerlib_foundation] theorem firstCoeff_of_candidate {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = v) (hw : ∀ e, w (M e) = w e)
    (hwv : w v = 1) {m : ℕ} (hm : 0 < m) (hLm : ‖deflateAt M v w 1 ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {k : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 k, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (k + 1))
    {η : ℝ → ℝⁿ} (hη : HasStrictDerivAt η 0 0) (hη0 : η 0 = 0) (hwη : ∀ t, w (η t) = 0)
    (hk : 2 ≤ k)
    (hD : (fun t : ℝ => specProj v w (P (p + (t • v + η t)) - p) -
      η (w (P (p + (t • v + η t)) - p))) =O[𝓝 0] fun t => t ^ k)
    {c : ℝ} (hc : c ≠ 0)
    (hs : (fun t : ℝ => w (P (p + (t • v + η t)) - p) - (t + c * t ^ k)) =O[𝓝 0]
      fun t => t ^ (k + 1)) :
    (Even k → Map.Unstable P p) ∧ (Odd k → 0 < c → Map.Unstable P p) ∧
      (Odd k → c < 0 → Map.LocalAsymptoticStable P p ∧ ¬ Map.LocallyExponentiallyStable P p) := by
  obtain ⟨r, hrO, hLAS, hLS⟩ := exists_reduced_map_of_candidate_taylor (μ := 1) (by norm_num) hP
    hPp (by rw [hv, one_smul]) (fun e => by rw [hw, one_mul]) hwv hm hLm hρ₀ hTay hη hη0 hwη
    (by omega) hD
  have hx0lim : Tendsto (fun x : ℝ¹ => x 0) (𝓝 0) (𝓝 0) := by
    have : Continuous fun x : ℝ¹ => x 0 := (EuclideanSpace.proj (0 : Fin 1)).continuous
    simpa using this.tendsto 0
  have hrc : (fun x : ℝ¹ => r x 0 - (x 0 + c * x 0 ^ k)) =O[𝓝 0] fun x => ‖x‖ ^ (k + 1) := by
    have h2 := (hs.comp_tendsto hx0lim).trans (isBigO_coord_pow (k + 1))
    exact (hrO.add h2).congr_left fun x => by simp only [Function.comp_apply]; ring
  obtain ⟨ρ, hρ, K', hK'⟩ := bound_of_isBigO (R := fun t => t + c * t ^ k) hrc
  obtain ⟨hev, hodd, hst⟩ := Map.firstCoeff_decides hρ hk hc hK'
  have hv0 : v ≠ 0 := by rintro rfl; simp at hwv
  have hnotLES : ¬ Map.LocallyExponentiallyStable P p :=
    Map.not_locallyExponentiallyStable_of_eigenvector hP.hasFDerivAt hPp hv0 (μ := 1)
      (by rw [hv, one_smul]) (by norm_num)
  refine ⟨fun he hP' => hev he (hLS.mpr hP'), fun ho hc' hP' => hodd ho hc' (hLS.mpr hP'),
    fun ho hc' => ⟨hLAS (hst ho hc').1, hnotLES⟩⟩

/-- The scalar map along a curve through `p` is Lipschitz near `0`: it is strictly
differentiable at `0`. -/
@[tmio T, powerlib_foundation] private theorem scalar_lipschitz {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) {η : ℝ → ℝⁿ} (hη : HasStrictDerivAt η 0 0)
    (hη0 : η 0 = 0) :
    ∃ ρ₁ > 0, ∃ L : ℝ, ∀ a b : ℝ, |a| ≤ ρ₁ / 2 → |b| ≤ ρ₁ / 2 →
      |w (P (p + (a • v + η a)) - p) - w (P (p + (b • v + η b)) - p)| ≤ L * |a - b| := by
  set s : ℝ → ℝ := fun t => w (P (p + (t • v + η t)) - p) with hsdef
  have hsd : HasStrictFDerivAt s ((w.comp M).comp (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) v)) 0 := by
    have hγ : HasStrictFDerivAt (fun t : ℝ => p + (t • v + η t))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) 0 := by
      have h1 : HasStrictFDerivAt (fun t : ℝ => t • v)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) 0 :=
        (hasStrictFDerivAt_id (0 : ℝ)).smul_const v
      have h2 := h1.add hη.hasStrictFDerivAt
      have h3 := h2.const_add p
      convert h3 using 1
      ext; simp
    have hγ0 : p + ((0 : ℝ) • v + η 0) = p := by simp [hη0]
    have hPc : HasStrictFDerivAt P M (p + ((0 : ℝ) • v + η 0)) := by rw [hγ0]; exact hP
    exact (w.hasStrictFDerivAt).comp _ ((hPc.comp (0 : ℝ) hγ).sub_const p)
  obtain ⟨L, U, hU, hLip⟩ := hsd.exists_lipschitzOnWith
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ρ₁, hρ₁, L, fun a b ha hb => ?_⟩
  have hmem : ∀ c : ℝ, |c| ≤ ρ₁ / 2 → c ∈ U := fun c hc => hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have := hLip.dist_le_mul a (hmem a ha) b (hmem b hb)
  rwa [Real.dist_eq, Real.dist_eq] at this

/-- **A simple multiplier `−1` decided at any odd order, from a candidate curve.** Under the
hypotheses of `exists_reduced_map_of_candidate_taylor` at `μ = −1` (`M v = −v`, `w ∘ M = −w`,
`w v = 1`, a power of `M + v wᵀ` of norm below one, an expansion of order `q`, a candidate of
defect `O(t^q)`), let the scalar map `s(t) = w(P(p + t v + η(t)) − p)` along the candidate have
the second iterate `s(s(t)) = t − κ t^{2j+1} + O(t^{2j+2})` with `j ≥ 1`, `2j + 1 ≤ q`. Then
`κ > 0` ⇒ `p` is locally asymptotically, not exponentially, stable; `κ < 0` ⇒ unstable. The
first nonvanishing coefficient of `s∘s − id` always has odd order (`Map.odd_of_jet`); the flip
theorems of `FlipReduction` and `DegenerateFlipReduction` are `2j + 1 = 3, 5`. -/
@[tmio T, powerlib_foundation] theorem flip_of_candidate {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = -v) (hw : ∀ e, w (M e) = -w e)
    (hwv : w v = 1) {m : ℕ} (hm : 0 < m) (hLm : ‖deflate M v w ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    {η : ℝ → ℝⁿ} (hη : HasStrictDerivAt η 0 0) (hη0 : η 0 = 0) (hwη : ∀ t, w (η t) = 0)
    (hq : 1 ≤ q)
    (hD : (fun t : ℝ => specProj v w (P (p + (t • v + η t)) - p) -
      η (w (P (p + (t • v + η t)) - p))) =O[𝓝 0] fun t => t ^ q)
    {κ : ℝ} {j : ℕ} (hj : 0 < j) (hjq : 2 * j + 1 ≤ q)
    (hs2 : (fun t : ℝ => w (P (p + (w (P (p + (t • v + η t)) - p) • v +
        η (w (P (p + (t • v + η t)) - p)))) - p) - (t - κ * t ^ (2 * j + 1))) =O[𝓝 0]
      fun t => t ^ (2 * j + 2)) :
    (0 < κ → Map.LocalAsymptoticStable P p ∧ ¬ Map.LocallyExponentiallyStable P p) ∧
      (κ < 0 → Map.Unstable P p) := by
  have hdef : deflateAt M v w (-1) = deflate M v w := deflateAt_neg_one M v w
  obtain ⟨r, hrO, hLAS, hLS⟩ := exists_reduced_map_of_candidate_taylor (μ := -1) (by norm_num)
    hP hPp (by rw [hv, neg_one_smul]) (fun e => by rw [hw, neg_one_mul]) hwv hm
    (by rw [hdef]; exact hLm) hρ₀ hTay hη hη0 hwη hq hD
  set s : ℝ → ℝ := fun t => w (P (p + (t • v + η t)) - p) with hsdef
  have hs0 : s 0 = 0 := by simp [hsdef, hη0, hPp]
  obtain ⟨ρ₁, hρ₁, L, hsL⟩ := scalar_lipschitz (v := v) (w := w) hP hη hη0
  -- the restricted map and its second iterate
  obtain ⟨ρ₂, hρ₂, K₂, hK₂⟩ := bound_of_isBigO (R := s) hrO
  have hρ₃ : 0 < min ρ₂ (ρ₁ / 2) := lt_min hρ₂ (half_pos hρ₁)
  obtain ⟨ρ₄, hρ₄, K₄, hK₄⟩ := Map.iterate_two_sub_le (F := r) (P := s) (m := q + 1)
    (by omega) hρ₃ hs0 (fun a b ha hb => hsL a b (ha.trans (min_le_right _ _))
      (hb.trans (min_le_right _ _)))
    (fun y hy => hK₂ y (hy.trans (min_le_left _ _)))
  have hx0lim : Tendsto (fun x : ℝ¹ => x 0) (𝓝 0) (𝓝 0) := by
    have : Continuous fun x : ℝ¹ => x 0 := (EuclideanSpace.proj (0 : Fin 1)).continuous
    simpa using this.tendsto 0
  obtain ⟨ρ₅, hρ₅, K₅, hK₅⟩ := bound_of_isBigO (r := fun y => EuclideanSpace.single 0 (s (s (y 0))))
    (R := fun t => t - κ * t ^ (2 * j + 1)) (j := 2 * j + 2) (by
      have := (hs2.comp_tendsto hx0lim).trans (isBigO_coord_pow (2 * j + 2))
      refine this.congr_left fun x => ?_
      simp [hsdef])
  set ρ₆ := min (min ρ₄ ρ₅) 1 with hρ₆
  have hρ₆0 : 0 < ρ₆ := lt_min (lt_min hρ₄ hρ₅) one_pos
  have hF2 : ∀ y : ℝ¹, ‖y‖ ≤ ρ₆ →
      |r^[2] y 0 - (y 0 - κ * y 0 ^ (2 * j + 1))| ≤ (|K₄| + K₅) * |y 0| ^ (2 * j + 2) := by
    intro y hy
    have hy1 : |y 0| ≤ 1 := by
      rw [← NormalForm.norm_state1]; exact hy.trans (min_le_right _ _)
    have h1 := hK₄ y (hy.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := hK₅ y (hy.trans ((min_le_left _ _).trans (min_le_right _ _)))
    simp only [PiLp.single_apply, ite_true] at h2
    have hpow : |y 0| ^ (q + 1) ≤ |y 0| ^ (2 * j + 2) :=
      pow_le_pow_of_le_one (abs_nonneg _) hy1 (by omega)
    have h1' : |r^[2] y 0 - s (s (y 0))| ≤ |K₄| * |y 0| ^ (2 * j + 2) :=
      h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self K₄) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg K₄)))
    calc |r^[2] y 0 - (y 0 - κ * y 0 ^ (2 * j + 1))|
        = |(r^[2] y 0 - s (s (y 0))) + (s (s (y 0)) - (y 0 - κ * y 0 ^ (2 * j + 1)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ |r^[2] y 0 - s (s (y 0))| + |s (s (y 0)) - (y 0 - κ * y 0 ^ (2 * j + 1))| :=
          abs_add_le _ _
      _ ≤ |K₄| * |y 0| ^ (2 * j + 2) + K₅ * |y 0| ^ (2 * j + 2) := add_le_add h1' h2
      _ = (|K₄| + K₅) * |y 0| ^ (2 * j + 2) := by ring
  have hv0 : v ≠ 0 := by rintro rfl; simp at hwv
  refine ⟨fun hκ => ⟨hLAS ?_, Map.not_locallyExponentiallyStable_of_eigenvector hP.hasFDerivAt hPp
    hv0 (μ := -1) (by rw [hv, neg_one_smul]) (by norm_num)⟩,
    fun hκ hP' => Map.unstable_of_iterate_two hρ₆0 hκ hF2 (hLS.mpr hP')⟩
  -- one step of `r` is bounded linearly near `0`
  have hρ₇ : 0 < min ρ₂ (ρ₁ / 2) := hρ₃
  refine Map.localAsymptoticStable_of_iterate_two (C := L + |K₂|) hj hρ₆0 hκ
    (lt_min hρ₇ one_pos) (fun y hy => ?_) hF2
  have hy2 : ‖y‖ ≤ ρ₂ := hy.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy1 : |y 0| ≤ ρ₁ / 2 := by
    rw [← NormalForm.norm_state1]; exact hy.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hyl : |y 0| ≤ 1 := by rw [← NormalForm.norm_state1]; exact hy.le.trans (min_le_right _ _)
  have h1 := hK₂ y hy2
  have h2 : |s (y 0) - s 0| ≤ L * |y 0 - 0| := hsL (y 0) 0 hy1 (by rw [abs_zero]; linarith)
  rw [hs0, sub_zero, sub_zero] at h2
  have hpow : |y 0| ^ (q + 1) ≤ |y 0| := pow_le_of_le_one (abs_nonneg _) hyl (by omega)
  rw [NormalForm.norm_state1, NormalForm.norm_state1]
  calc |r y 0| = |(r y 0 - s (y 0)) + s (y 0)| := by rw [sub_add_cancel]
    _ ≤ |r y 0 - s (y 0)| + |s (y 0)| := abs_add_le _ _
    _ ≤ |K₂| * |y 0| + L * |y 0| := by
        gcongr
        · exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self K₂) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hpow (abs_nonneg K₂)))
    _ = (L + |K₂|) * |y 0| := by ring

/-! ## The polynomial candidate of the projection method -/

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial candidate `η(t) = ∑_{2 ≤ j ≤ q−1} tʲ kⱼ` of order `q` (the coefficients `kⱼ` of
the projection method). -/
def jetGraph (k : ℕ → E) (q : ℕ) (t : ℝ) : E := ∑ j ∈ Finset.Icc 2 (q - 1), t ^ j • k j

/-- The Taylor polynomial of the nonlinearity of order `q` along the candidate curve:
`N₀(t) = ∑_{2 ≤ i ≤ q} Pᵢ(γ(t), …, γ(t))`, `γ(t) = t v + η(t)`. -/
def jetNonlin (Pj : FormalMultilinearSeries ℝ E E) (q : ℕ) (v : E) (k : ℕ → E) (t : ℝ) : E :=
  ∑ i ∈ Finset.Icc 2 q, Pj i (fun _ => t • v + jetGraph k q t)

/-- The scalar polynomial `σ(t) = μ t + w N₀(t)`: the map along the candidate in the coordinate
`w`, to order `q`. -/
def jetScalar (μ : ℝ) (w : E →L[ℝ] ℝ) (Pj : FormalMultilinearSeries ℝ E E) (q : ℕ) (v : E)
    (k : ℕ → E) (t : ℝ) : ℝ :=
  μ * t + w (jetNonlin Pj q v k t)

/-- The polynomial invariance defect `D₀(t) = M η(t) + Q N₀(t) − η(σ(t))`, `Q e = e − (w e) v`:
the defect of the candidate to order `q`. Its vanishing to order `q − 1` is the system of
homological equations `(μʲ − M) kⱼ = Q nⱼ − ∑_{2 ≤ i < j} [tʲ](σⁱ) kᵢ`, `nⱼ = [tʲ] N₀`. -/
def jetDefect (M : E →L[ℝ] E) (μ : ℝ) (w : E →L[ℝ] ℝ) (Pj : FormalMultilinearSeries ℝ E E)
    (q : ℕ) (v : E) (k : ℕ → E) (t : ℝ) : E :=
  M (jetGraph k q t) + (jetNonlin Pj q v k t - w (jetNonlin Pj q v k t) • v) -
    jetGraph k q (jetScalar μ w Pj q v k t)

@[tmio T, powerlib_foundation] theorem jetGraph_zero (k : ℕ → E) (q : ℕ) :
    jetGraph k q 0 = 0 :=
  Finset.sum_eq_zero fun j hj => by
    rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), zero_smul]

@[tmio T, powerlib_foundation] theorem w_jetGraph {w : E →L[ℝ] ℝ} {k : ℕ → E}
    (hwk : ∀ j, w (k j) = 0) (q : ℕ) (t : ℝ) : w (jetGraph k q t) = 0 := by
  simp [jetGraph, map_sum, map_smul, hwk]

/-- The candidate is tangent to the curve `t ↦ t v`: `η'(0) = 0` strictly. -/
@[tmio T, powerlib_foundation] theorem hasStrictDerivAt_jetGraph (k : ℕ → E) (q : ℕ) :
    HasStrictDerivAt (jetGraph k q) 0 0 := by
  have h : ∀ j ∈ Finset.Icc 2 (q - 1), HasStrictDerivAt (fun t : ℝ => t ^ j • k j) 0 0 :=
    fun j hj => by
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have := (hasStrictDerivAt_pow j (0 : ℝ)).smul_const (k j)
      simpa [zero_pow (by omega : j - 1 ≠ 0)] using this
  have := HasStrictDerivAt.fun_sum h
  have e : jetGraph k q = fun y => ∑ i ∈ Finset.Icc 2 (q - 1), y ^ i • k i := rfl
  rw [e]
  simpa using this

/-- The candidate is Lipschitz on `[−1, 1]`: `‖η(a) − η(b)‖ ≤ (∑ⱼ j ‖kⱼ‖) |a − b|`. -/
@[tmio T, powerlib_foundation] theorem norm_jetGraph_sub_le (k : ℕ → E) (q : ℕ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖jetGraph k q a - jetGraph k q b‖ ≤
      (∑ j ∈ Finset.Icc 2 (q - 1), j * ‖k j‖) * |a - b| := by
  rw [jetGraph, jetGraph, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hmax : max |a| |b| ^ (j - 1) ≤ 1 := pow_le_one₀ (le_max_of_le_left (abs_nonneg a))
    (max_le ha hb)
  calc |a ^ j - b ^ j| * ‖k j‖ ≤ (|a - b| * j * max |a| |b| ^ (j - 1)) * ‖k j‖ :=
        mul_le_mul_of_nonneg_right (abs_pow_sub_pow_le a b j) (norm_nonneg _)
    _ ≤ (|a - b| * j * 1) * ‖k j‖ := by gcongr
    _ = j * ‖k j‖ * |a - b| := by ring

/-- The curve `γ(t) = t v + η(t)` is `O(t)`. -/
@[tmio T, powerlib_foundation] private theorem isBigO_jetCurve (v : E) (k : ℕ → E) (q : ℕ) :
    (fun t : ℝ => t • v + jetGraph k q t) =O[𝓝 0] fun t => t := by
  have h1 : jetGraph k q =O[𝓝 0] fun t : ℝ => t := by
    have := (hasStrictDerivAt_jetGraph k q).hasDerivAt.isLittleO
    simp only [jetGraph_zero, sub_zero, smul_zero] at this
    exact this.isBigO
  exact (isBigO_smul_const (isBigO_refl _ _) v).add h1

/-- The Taylor polynomial along the curve is `O(t)` (each term is `O(tⁱ)`, `i ≥ 2`). -/
@[tmio T, powerlib_foundation] private theorem isBigO_jetNonlin
    (Pj : FormalMultilinearSeries ℝ E E) (q : ℕ) (v : E) (k : ℕ → E) :
    jetNonlin Pj q v k =O[𝓝 0] fun t => t := by
  have hγ := isBigO_jetCurve v k q
  have hi : ∀ i ∈ Finset.Icc 2 q,
      (fun t : ℝ => Pj i (fun _ => t • v + jetGraph k q t)) =O[𝓝 0] fun t => t := fun i hi => by
    have h := isBigO_multilin (Pj i) (isBigO_diag (ι := Fin i) hγ)
    rw [Fintype.card_fin] at h
    exact h.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_id
      (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ i)).congr_right fun t => pow_one t)
  exact ((IsBigO.sum hi).congr_left fun t => Finset.sum_apply t _ _)

/-- **The map along the polynomial candidate, from its expansion of order `q`.** If
`‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{q+1}` near `0`, `M v = μ v`,
`w ∘ M = μ w`, `w v = 1` and `w kⱼ = 0`, then along `γ(t) = t v + η(t)`, `η = jetGraph k q`:
`w(P(p + γ(t)) − p) = σ(t) + O(t^{q+1})` and the invariance defect
`Q(P(p + γ(t)) − p) − η(w(P(p + γ(t)) − p)) = D₀(t) + O(t^{q+1})`, with the polynomials
`σ = jetScalar`, `D₀ = jetDefect` built from `M`, `Pⱼ`, `v`, `w`, `kⱼ` alone. -/
@[tmio T, powerlib_foundation] theorem jet_expansion {P : E → E} {p : E} {M : E →L[ℝ] E}
    {w : E →L[ℝ] ℝ} {v : E} {μ : ℝ} (hv : M v = μ • v) (hw : ∀ e, w (M e) = μ * w e)
    (hwv : w v = 1) {Pj : FormalMultilinearSeries ℝ E E} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    {k : ℕ → E} (hwk : ∀ j, w (k j) = 0) :
    (fun t : ℝ => w (P (p + (t • v + jetGraph k q t)) - p) - jetScalar μ w Pj q v k t) =O[𝓝 0]
        (fun t => t ^ (q + 1)) ∧
      (fun t : ℝ => ((P (p + (t • v + jetGraph k q t)) - p) -
          w (P (p + (t • v + jetGraph k q t)) - p) • v -
          jetGraph k q (w (P (p + (t • v + jetGraph k q t)) - p))) -
        jetDefect M μ w Pj q v k t) =O[𝓝 0] (fun t => t ^ (q + 1)) := by
  set γ : ℝ → E := fun t => t • v + jetGraph k q t with hγdef
  set N : E → E := fun e => P (p + e) - p - M e with hNdef
  have hTay' : ∀ e, ‖e‖ ≤ ρ₀ → ‖N e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1) := hTay
  have hγ := isBigO_jetCurve v k q
  have hR := isBigO_taylor_order hρ₀ hTay' tendsto_id hγ
  -- `N(γ t) − N₀(t) = O(t^{q+1})`
  have hR' : (fun t => N (γ t) - jetNonlin Pj q v k t) =O[𝓝 0] fun t => t ^ (q + 1) := hR
  have hwγ : ∀ t, w (γ t) = t := fun t => by
    simp [hγdef, map_add, map_smul, hwv, w_jetGraph hwk]
  have hPγ : ∀ t, P (p + γ t) - p = M (γ t) + N (γ t) := fun t => by simp [hNdef]
  have hs : ∀ t, w (P (p + γ t) - p) = μ * t + w (N (γ t)) := fun t => by
    rw [hPγ, map_add, hw, hwγ]
  -- the scalar map
  have h1 : (fun t : ℝ => w (P (p + γ t) - p) - jetScalar μ w Pj q v k t) =O[𝓝 0]
      fun t => t ^ (q + 1) :=
    ((w.isBigO_comp _ _).trans hR').congr_left fun t => by
      simp only [hs, jetScalar, map_sub]; ring
  refine ⟨h1, ?_⟩
  -- the defect: the two terms in `N` and the change of `η` between the two scalars
  have hσ : (fun t => jetScalar μ w Pj q v k t) =O[𝓝 0] fun t => t :=
    ((isBigO_refl (fun t : ℝ => t) _).const_mul_left μ).add
      ((w.isBigO_comp _ _).trans (isBigO_jetNonlin Pj q v k))
  have hσ0 : Tendsto (fun t => jetScalar μ w Pj q v k t) (𝓝 0) (𝓝 0) := hσ.trans_tendsto tendsto_id
  have hs0 : Tendsto (fun t : ℝ => w (P (p + γ t) - p)) (𝓝 0) (𝓝 0) := by
    have := (h1.trans_tendsto (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow (q + 1))).add
      hσ0
    simpa using this
  have hη : (fun t => jetGraph k q (w (P (p + γ t) - p)) - jetGraph k q (jetScalar μ w Pj q v k t))
      =O[𝓝 0] fun t => t ^ (q + 1) := by
    refine IsBigO.trans ?_ h1
    refine IsBigO.of_bound (∑ j ∈ Finset.Icc 2 (q - 1), j * ‖k j‖) ?_
    have hb1 := hs0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    have hb2 := hσ0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [hb1, hb2] with t ht1 ht2
    rw [dist_zero_right, Real.norm_eq_abs] at ht1 ht2
    rw [Real.norm_eq_abs]
    exact norm_jetGraph_sub_le k q ht1 ht2
  have hQ : (fun t => (N (γ t) - jetNonlin Pj q v k t) -
      w (N (γ t) - jetNonlin Pj q v k t) • v) =O[𝓝 0] fun t => t ^ (q + 1) :=
    hR'.sub (isBigO_smul_const ((w.isBigO_comp _ _).trans hR') v)
  refine (hQ.sub hη).congr_left fun t => ?_
  have hMγ : M (γ t) = t • (μ • v) + M (jetGraph k q t) := by
    simp [hγdef, map_add, map_smul, hv]
  show (N (γ t) - jetNonlin Pj q v k t) - w (N (γ t) - jetNonlin Pj q v k t) • v -
      (jetGraph k q (w (P (p + γ t) - p)) - jetGraph k q (jetScalar μ w Pj q v k t)) =
    ((P (p + γ t) - p) - w (P (p + γ t) - p) • v - jetGraph k q (w (P (p + γ t) - p))) -
      jetDefect M μ w Pj q v k t
  rw [hs t, hPγ t, hMγ]
  simp only [jetDefect, jetScalar, map_sub]
  module

end Jet

/-! ## The decisions from the Taylor coefficients -/

/-- **A simple multiplier `+1` decided at any order, from the Taylor coefficients.** Let
`P : ℝⁿ → ℝⁿ` fix `p` with strict derivative `M`, `M v = v`, `w ∘ M = w`, `w v = 1`, a power of
`M − v wᵀ` of norm below one, and the expansion of order `q ≥ 2`,
`‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{q+1}` near `0` (`Pⱼ` homogeneous
`j`-linear, not assumed symmetric). Let `kⱼ ∈ ker w` (`2 ≤ j ≤ q − 1`) solve the homological
equations to order `q − 1`, in the form: the polynomial defect
`D₀(t) = M η(t) + Q N₀(t) − η(σ(t))` (`jetDefect`, `η = jetGraph k q`, `N₀ = jetNonlin`,
`σ = jetScalar`, `Q e = e − (w e) v`) is `O(t^q)`. If the scalar polynomial
`σ(t) = t + w N₀(t)` is `t + c t^q + O(t^{q+1})` with `c ≠ 0` — `c` is the first nonvanishing
coefficient of the map restricted to a centre manifold — then: `q` even ⇒ `p` is unstable; `q`
odd, `c > 0` ⇒ unstable; `q` odd, `c < 0` ⇒ locally asymptotically, not exponentially, stable. -/
@[tmio T, powerlib_foundation] theorem firstCoeff_of_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = v) (hw : ∀ e, w (M e) = w e)
    (hwv : w v = 1) {m : ℕ} (hm : 0 < m) (hLm : ‖deflateAt M v w 1 ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) {k : ℕ → ℝⁿ} (hwk : ∀ j, w (k j) = 0)
    (hD : jetDefect M 1 w Pj q v k =O[𝓝 0] fun t => t ^ q) {c : ℝ} (hc : c ≠ 0)
    (hσ : (fun t => jetScalar 1 w Pj q v k t - (t + c * t ^ q)) =O[𝓝 0]
      fun t => t ^ (q + 1)) :
    (Even q → Map.Unstable P p) ∧ (Odd q → 0 < c → Map.Unstable P p) ∧
      (Odd q → c < 0 → Map.LocalAsymptoticStable P p ∧ ¬ Map.LocallyExponentiallyStable P p) := by
  obtain ⟨h1, h2⟩ := jet_expansion (μ := 1) (by rw [hv, one_smul]) (fun e => by rw [hw, one_mul])
    hwv hρ₀ hTay hwk
  have hD' : (fun t : ℝ => specProj v w (P (p + (t • v + jetGraph k q t)) - p) -
      jetGraph k q (w (P (p + (t • v + jetGraph k q t)) - p))) =O[𝓝 0] fun t => t ^ q :=
    ((h2.trans (isBigO_pow_of_le (by omega))).add hD).congr_left fun t => by
      rw [specProj_apply]; abel
  have hs : (fun t : ℝ => w (P (p + (t • v + jetGraph k q t)) - p) - (t + c * t ^ q)) =O[𝓝 0]
      fun t => t ^ (q + 1) := (h1.add hσ).congr_left fun t => by ring
  exact firstCoeff_of_candidate hP hPp hv hw hwv hm hLm hρ₀ hTay (hasStrictDerivAt_jetGraph k q)
    (jetGraph_zero k q) (w_jetGraph hwk q) hq hD' hc hs

/-- **A simple multiplier `−1` decided at any odd order, from the Taylor coefficients.** Let
`P : ℝⁿ → ℝⁿ` fix `p` with strict derivative `M`, `M v = −v`, `w ∘ M = −w`, `w v = 1`, a power
of `M + v wᵀ` of norm below one, and the expansion of order `q`. Let `kⱼ ∈ ker w` solve the
homological equations to order `q − 1` (the polynomial defect `D₀ = jetDefect M (−1) …` is
`O(t^q)`), and let the scalar polynomial `σ(t) = −t + w N₀(t)` (`jetScalar (−1) …`) have the
second iterate `σ(σ(t)) = t − κ t^{2j+1} + O(t^{2j+2})`, `j ≥ 1`, `2j + 1 ≤ q`. Then `κ > 0` ⇒
`p` is locally asymptotically, not exponentially, stable; `κ < 0` ⇒ unstable. With `q = 3` and
`q = 5` these are the flip and degenerate-flip coefficients (`κ = 2(a² + b)`,
`κ = 2(c₅ + 3c₂c₄ − 2c₂⁴)`, `theorem/Map/DegenerateFlip.lean`). -/
@[tmio T, powerlib_foundation] theorem flip_of_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = -v) (hw : ∀ e, w (M e) = -w e)
    (hwv : w v = 1) {m : ℕ} (hm : 0 < m) (hLm : ‖deflate M v w ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    {k : ℕ → ℝⁿ} (hwk : ∀ j, w (k j) = 0)
    (hD : jetDefect M (-1) w Pj q v k =O[𝓝 0] fun t => t ^ q)
    {κ : ℝ} {j : ℕ} (hj : 0 < j) (hjq : 2 * j + 1 ≤ q)
    (hσ : (fun t => jetScalar (-1) w Pj q v k (jetScalar (-1) w Pj q v k t) -
      (t - κ * t ^ (2 * j + 1))) =O[𝓝 0] fun t => t ^ (2 * j + 2)) :
    (0 < κ → Map.LocalAsymptoticStable P p ∧ ¬ Map.LocallyExponentiallyStable P p) ∧
      (κ < 0 → Map.Unstable P p) := by
  obtain ⟨h1, h2⟩ := jet_expansion (μ := -1) (by rw [hv, neg_one_smul])
    (fun e => by rw [hw, neg_one_mul]) hwv hρ₀ hTay hwk
  have hD' : (fun t : ℝ => specProj v w (P (p + (t • v + jetGraph k q t)) - p) -
      jetGraph k q (w (P (p + (t • v + jetGraph k q t)) - p))) =O[𝓝 0] fun t => t ^ q :=
    ((h2.trans (isBigO_pow_of_le (by omega))).add hD).congr_left fun t => by
      rw [specProj_apply]; abel
  set η := jetGraph k q with hηdef
  set s : ℝ → ℝ := fun t => w (P (p + (t • v + η t)) - p) with hsdef
  set σ : ℝ → ℝ := jetScalar (-1) w Pj q v k with hσdef
  have hσO : σ =O[𝓝 0] fun t => t :=
    ((isBigO_refl (fun t : ℝ => t) _).const_mul_left (-1)).add
      ((w.isBigO_comp _ _).trans (isBigO_jetNonlin Pj q v k))
  have hσ0 : Tendsto σ (𝓝 0) (𝓝 0) := hσO.trans_tendsto tendsto_id
  have hs0 : Tendsto s (𝓝 0) (𝓝 0) := by
    have h3 := (h1.trans_tendsto (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow (q + 1))).add
      hσ0
    rw [add_zero] at h3
    exact h3.congr fun t => sub_add_cancel _ _
  obtain ⟨ρ₁, hρ₁, L, hsL⟩ := scalar_lipschitz (v := v) (w := w) hP
    (hasStrictDerivAt_jetGraph k q) (jetGraph_zero k q)
  -- `s∘s − σ∘σ = O(t^{q+1})`
  have hA : (fun t => s (s t) - s (σ t)) =O[𝓝 0] fun t => t ^ (q + 1) := by
    refine IsBigO.trans ?_ h1
    refine IsBigO.of_bound L ?_
    have hb1 := hs0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hρ₁))
    have hb2 := hσ0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hρ₁))
    filter_upwards [hb1, hb2] with t ht1 ht2
    rw [dist_zero_right, Real.norm_eq_abs] at ht1 ht2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hsL _ _ ht1 ht2
  have hB : (fun t => s (σ t) - σ (σ t)) =O[𝓝 0] fun t => t ^ (q + 1) :=
    (h1.comp_tendsto hσ0).trans (hσO.pow (q + 1))
  have hs2 : (fun t : ℝ => s (s t) - (t - κ * t ^ (2 * j + 1))) =O[𝓝 0]
      fun t => t ^ (2 * j + 2) :=
    (((hA.add hB).trans (isBigO_pow_of_le (by omega))).add hσ).congr_left fun t => by ring
  exact flip_of_candidate hP hPp hv hw hwv hm hLm hρ₀ hTay (hasStrictDerivAt_jetGraph k q)
    (jetGraph_zero k q) (w_jetGraph hwk q) (by omega) hD' hj hjq hs2

/-! ## The polynomial candidate read through a linear isomorphism -/

section Conj

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The homogeneous terms of a map read through a linear isomorphism `φ : E ≃ F`:
`(φ ∘ Pᵢ ∘ (φ⁻¹, …, φ⁻¹))ᵢ`. -/
def conjSeries (φ : E ≃L[ℝ] F) (Pj : FormalMultilinearSeries ℝ E E) :
    FormalMultilinearSeries ℝ F F :=
  fun i => (φ : E →L[ℝ] F).compContinuousMultilinearMap
    ((Pj i).compContinuousLinearMap fun _ => (φ.symm : F →L[ℝ] E))

@[tmio T, powerlib_foundation] theorem conjSeries_apply (φ : E ≃L[ℝ] F)
    (Pj : FormalMultilinearSeries ℝ E E) (i : ℕ) (e : F) :
    conjSeries φ Pj i (fun _ => e) = φ (Pj i (fun _ => φ.symm e)) := rfl

/-- **The candidate and its polynomials commute with a linear change of coordinates.** Read
through `φ` (the data `φ M φ⁻¹`, `w ∘ φ⁻¹`, `conjSeries φ Pj`, `φ v`, `φ kⱼ`), the candidate is
`φ η`, the scalar polynomial `σ` is unchanged and the polynomial defect is `φ D₀`. -/
@[tmio T, powerlib_foundation] theorem jet_conj (φ : E ≃L[ℝ] F) (M : E →L[ℝ] E) (μ : ℝ)
    (w : E →L[ℝ] ℝ) (Pj : FormalMultilinearSeries ℝ E E) (q : ℕ) (v : E) (k : ℕ → E) (t : ℝ) :
    jetGraph (fun j => φ (k j)) q t = φ (jetGraph k q t) ∧
      jetScalar μ (w.comp (φ.symm : F →L[ℝ] E)) (conjSeries φ Pj) q (φ v) (fun j => φ (k j)) t =
        jetScalar μ w Pj q v k t ∧
      jetDefect ((φ : E →L[ℝ] F).comp (M.comp (φ.symm : F →L[ℝ] E))) μ
          (w.comp (φ.symm : F →L[ℝ] E)) (conjSeries φ Pj) q (φ v) (fun j => φ (k j)) t =
        φ (jetDefect M μ w Pj q v k t) := by
  have hG : ∀ t, jetGraph (fun j => φ (k j)) q t = φ (jetGraph k q t) := fun t => by
    simp [jetGraph, map_sum, map_smul]
  have hN : ∀ t, jetNonlin (conjSeries φ Pj) q (φ v) (fun j => φ (k j)) t =
      φ (jetNonlin Pj q v k t) := fun t => by
    simp only [jetNonlin, map_sum, conjSeries_apply, hG]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext l
    simp [map_add, map_smul]
  have hS : ∀ t, jetScalar μ (w.comp (φ.symm : F →L[ℝ] E)) (conjSeries φ Pj) q (φ v)
      (fun j => φ (k j)) t = jetScalar μ w Pj q v k t := fun t => by
    simp [jetScalar, hN]
  refine ⟨hG t, hS t, ?_⟩
  simp only [jetDefect, hS, hN, hG, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_sub, map_add,
    map_smul]

end Conj

/-! ## The homological equations are solvable: the polynomial candidate exists -/

section Exist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polynomial `∑_{i<J} tⁱ cᵢ` that is `O(t^J)` near `0` (off `0`) has no coefficient below
degree `J`. -/
@[tmio T, powerlib_foundation] private theorem coeff_eq_zero_of_isBigO : ∀ (J : ℕ) (c : ℕ → E),
    (fun t : ℝ => ∑ i ∈ Finset.range J, t ^ i • c i) =O[𝓝[≠] 0] (fun t => t ^ J) →
      ∀ i < J, c i = 0 := by
  intro J
  induction J with
  | zero => intro c _ i hi; omega
  | succ J ih =>
    intro c h
    have hsplit : ∀ t : ℝ, ∑ i ∈ Finset.range (J + 1), t ^ i • c i =
        t • ∑ i ∈ Finset.range J, t ^ i • c (i + 1) + c 0 := fun t => by
      rw [Finset.sum_range_succ', Finset.smul_sum]
      simp only [pow_zero, one_smul, pow_succ, mul_comm, mul_smul]
    -- the constant term
    have hc0 : c 0 = 0 := by
      have hcont : Continuous fun t : ℝ => ∑ i ∈ Finset.range (J + 1), t ^ i • c i := by
        fun_prop
      have h1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      have h0 : ∑ i ∈ Finset.range (J + 1), (0 : ℝ) ^ i • c i = c 0 := by
        rw [hsplit]; simp
      rw [h0] at h1
      have h2 : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range (J + 1), t ^ i • c i) (𝓝[≠] 0)
          (𝓝 0) := h.trans_tendsto (by
            have := ((continuous_pow (J + 1)).tendsto (0 : ℝ)).mono_left
              (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
            simpa using this)
      exact tendsto_nhds_unique h1 h2
    -- the remaining polynomial divided by `t`
    have hq : (fun t : ℝ => ∑ i ∈ Finset.range J, t ^ i • c (i + 1)) =O[𝓝[≠] 0]
        fun t => t ^ J := by
      obtain ⟨C, hC⟩ := h.bound
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, self_mem_nhdsWithin] with t ht ht0
      rw [hsplit, hc0, add_zero, norm_smul, norm_pow, pow_succ] at ht
      have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      rw [norm_pow]
      have : ‖t‖ * ‖∑ i ∈ Finset.range J, t ^ i • c (i + 1)‖ ≤ ‖t‖ * (C * ‖t‖ ^ J) := by
        calc _ ≤ C * (‖t‖ ^ J * ‖t‖) := ht
          _ = ‖t‖ * (C * ‖t‖ ^ J) := by ring
      exact le_of_mul_le_mul_left this htn
    have hrest := ih (fun i => c (i + 1)) hq
    intro i hi
    rcases i with _ | i
    · exact hc0
    · exact hrest i (by omega)

/-- **The leading coefficient of a smooth function of order `J`.** If `g` is smooth and
`g = O(t^J)` near `0`, then `g(t) = t^J d + O(t^{J+1})` with `d = g^{(J)}(0)/J!` (Taylor's
theorem `taylor_isLittleO_univ`; the coefficients below `J` vanish,
`coeff_eq_zero_of_isBigO`). -/
@[tmio T, powerlib_foundation] private theorem exists_leading {g : ℝ → E} {J : ℕ}
    (hg : ContDiff ℝ ⊤ g) (hO : g =O[𝓝 0] fun t => t ^ J) :
    ∃ d : E, (fun t => g t - t ^ J • d) =O[𝓝 0] fun t => t ^ (J + 1) := by
  have hT := taylor_isLittleO_univ (f := g) (x₀ := 0) (n := J + 1) (hg.of_le le_top)
  set c : ℕ → E := fun i => ((i.factorial : ℝ)⁻¹) • iteratedDerivWithin i g Set.univ 0 with hc
  have hTe : ∀ x, taylorWithinEval g (J + 1) Set.univ 0 x =
      ∑ i ∈ Finset.range (J + 2), x ^ i • c i := by
    intro x
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc, sub_zero, smul_smul, mul_comm]
  have hR : (fun x => g x - ∑ i ∈ Finset.range (J + 2), x ^ i • c i) =O[𝓝 0]
      fun x => x ^ (J + 1) :=
    hT.isBigO.congr (fun x => by rw [hTe]) (fun x => by simp)
  set p : ℝ → E := fun x => ∑ i ∈ Finset.range J, x ^ i • c i with hpdef
  have hsplit : ∀ x : ℝ, ∑ i ∈ Finset.range (J + 2), x ^ i • c i =
      p x + x ^ J • c J + x ^ (J + 1) • c (J + 1) := fun x => by
    simp only [hpdef, Finset.sum_range_succ]
  have hJ : (fun x : ℝ => x ^ J • c J) =O[𝓝 0] fun x => x ^ J :=
    isBigO_smul_const (isBigO_refl _ _) (c J)
  have hJ1 : (fun x : ℝ => x ^ (J + 1) • c (J + 1)) =O[𝓝 0] fun x => x ^ J :=
    isBigO_smul_const (isBigO_pow_of_le (by omega)) (c (J + 1))
  have hp : p =O[𝓝 0] fun x => x ^ J := by
    refine (((hO.sub (hR.trans (isBigO_pow_of_le (by omega)))).sub hJ).sub hJ1).congr_left
      fun x => ?_
    rw [hsplit]; abel
  have hc0 := coeff_eq_zero_of_isBigO J c (hp.mono nhdsWithin_le_nhds)
  have hp0 : ∀ x, p x = 0 := fun x =>
    Finset.sum_eq_zero fun i hi => by rw [hc0 i (Finset.mem_range.mp hi), smul_zero]
  refine ⟨c J, (hR.add (isBigO_smul_const (isBigO_refl (fun x : ℝ => x ^ (J + 1)) _)
    (c (J + 1)))).congr_left fun x => ?_⟩
  rw [hsplit, hp0]; abel

/-- The polynomial defect is smooth. -/
@[tmio T, powerlib_foundation] private theorem contDiff_jetDefect (M : E →L[ℝ] E) (μ : ℝ)
    (w : E →L[ℝ] ℝ) (Pj : FormalMultilinearSeries ℝ E E) (q : ℕ) (v : E) (k : ℕ → E) :
    ContDiff ℝ ⊤ (jetDefect M μ w Pj q v k) := by
  have hG : ContDiff ℝ ⊤ (jetGraph k q) := by
    unfold jetGraph
    exact ContDiff.sum fun j _ => (contDiff_id.pow j).smul contDiff_const
  have hγ : ContDiff ℝ ⊤ fun t : ℝ => t • v + jetGraph k q t :=
    (contDiff_id.smul contDiff_const).add hG
  have hN : ContDiff ℝ ⊤ (jetNonlin Pj q v k) := by
    unfold jetNonlin
    exact ContDiff.sum fun i _ => (ContinuousMultilinearMap.contDiff _).comp
      (contDiff_pi.2 fun _ => hγ)
  have hS : ContDiff ℝ ⊤ (jetScalar μ w Pj q v k) := by
    unfold jetScalar
    exact (contDiff_const.mul contDiff_id).add (w.contDiff.comp hN)
  unfold jetDefect
  exact ((M.contDiff.comp hG).add (hN.sub ((w.contDiff.comp hN).smul contDiff_const))).sub
    (hG.comp hS)

/-- The Taylor polynomial along the curve is `O(t²)`. -/
@[tmio T, powerlib_foundation] private theorem isBigO_jetNonlin_sq
    (Pj : FormalMultilinearSeries ℝ E E) (q : ℕ) (v : E) (k : ℕ → E) :
    jetNonlin Pj q v k =O[𝓝 0] fun t => t ^ 2 := by
  have hγ := isBigO_jetCurve v k q
  have hi : ∀ i ∈ Finset.Icc 2 q,
      (fun t : ℝ => Pj i (fun _ => t • v + jetGraph k q t)) =O[𝓝 0] fun t => t ^ 2 :=
    fun i hi => by
      have h := isBigO_multilin (Pj i) (isBigO_diag (ι := Fin i) hγ)
      rw [Fintype.card_fin] at h
      exact h.trans (isBigO_pow_of_le (Finset.mem_Icc.mp hi).1)
  exact ((IsBigO.sum hi).congr_left fun t => Finset.sum_apply t _ _)

/-- Changing the candidate at the index `J` (where it vanished) by `κ`. -/
@[tmio T, powerlib_foundation] private theorem jetGraph_update {k : ℕ → E} {q J : ℕ}
    (hJ : J ∈ Finset.Icc 2 (q - 1)) (hkJ : k J = 0) (κ : E) (t : ℝ) :
    jetGraph (Function.update k J κ) q t = jetGraph k q t + t ^ J • κ := by
  unfold jetGraph
  have e : ∀ j, t ^ j • Function.update k J κ j =
      Function.update (fun j => t ^ j • k j) J (t ^ J • κ) j := fun j => by
    by_cases h : j = J
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp only [e]
  rw [Finset.sum_update_of_mem hJ, ← Finset.add_sum_erase _ _ hJ, hkJ, smul_zero, zero_add,
    Finset.sdiff_singleton_eq_erase, add_comm]

/-- **One step of the recursion.** Changing the coefficient `k_J` (which vanished,
`2 ≤ J ≤ q − 1`) by `κ` changes the polynomial defect by `t^J (M κ − μ^J κ) + O(t^{J+1})`. -/
@[tmio T, powerlib_foundation] private theorem jetDefect_step {M : E →L[ℝ] E} {μ : ℝ}
    {w : E →L[ℝ] ℝ} {v : E} (Pj : FormalMultilinearSeries ℝ E E) {q : ℕ} {k : ℕ → E} {J : ℕ}
    (hJ2 : 2 ≤ J) (hJq : J + 1 ≤ q) (hkJ : k J = 0) (κ : E) :
    (fun t => jetDefect M μ w Pj q v (Function.update k J κ) t - jetDefect M μ w Pj q v k t -
      t ^ J • (M κ - μ ^ J • κ)) =O[𝓝 0] fun t => t ^ (J + 1) := by
  set k' := Function.update k J κ with hk'
  have hJ : J ∈ Finset.Icc 2 (q - 1) := Finset.mem_Icc.mpr ⟨hJ2, by omega⟩
  have hupd : ∀ t, jetGraph k' q t = jetGraph k q t + t ^ J • κ := jetGraph_update hJ hkJ κ
  have hγO := isBigO_jetCurve v k q
  have hγ'O := isBigO_jetCurve v k' q
  -- the Taylor polynomials differ by `O(t^{J+1})`
  have hN : (fun t => jetNonlin Pj q v k' t - jetNonlin Pj q v k t) =O[𝓝 0]
      fun t => t ^ (J + 1) := by
    have hj : ∀ i ∈ Finset.Icc 2 q, (fun t : ℝ => Pj i (fun _ => t • v + jetGraph k' q t) -
        Pj i (fun _ => t • v + jetGraph k q t)) =O[𝓝 0] fun t => t ^ (J + 1) := fun i hi => by
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hαβ : (fun t : ℝ => (fun _ : Fin i => t • v + jetGraph k' q t) -
          fun _ => t • v + jetGraph k q t) =O[𝓝 0] fun t => t ^ J :=
        (isBigO_diag (isBigO_smul_const (isBigO_refl (fun t : ℝ => t ^ J) _) κ)).congr_left
          fun t => by funext l; simp [hupd]
      have h := isBigO_multilin_sub (Pj i) (isBigO_diag hγ'O) (isBigO_diag hγO) hαβ
      rw [Fintype.card_fin] at h
      exact h.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_id
        (by omega : J + 1 ≤ i - 1 + J)).congr_left fun t => by simp [pow_add])
    exact ((IsBigO.sum hj).congr_left fun t => by
      rw [Finset.sum_apply, jetNonlin, jetNonlin, Finset.sum_sub_distrib])
  have hQ : (fun t => (jetNonlin Pj q v k' t - jetNonlin Pj q v k t) -
      w (jetNonlin Pj q v k' t - jetNonlin Pj q v k t) • v) =O[𝓝 0] fun t => t ^ (J + 1) :=
    hN.sub (isBigO_smul_const ((w.isBigO_comp _ _).trans hN) v)
  -- the scalar polynomials
  have hσO : ∀ k₀ : ℕ → E, (fun t => jetScalar μ w Pj q v k₀ t) =O[𝓝 0] fun t => t := fun k₀ =>
    ((isBigO_refl (fun t : ℝ => t) _).const_mul_left μ).add
      ((w.isBigO_comp _ _).trans (isBigO_jetNonlin Pj q v k₀))
  have hσ0 := (hσO k).trans_tendsto tendsto_id
  have hσ'0 := (hσO k').trans_tendsto tendsto_id
  have hσσ : (fun t => jetScalar μ w Pj q v k' t - jetScalar μ w Pj q v k t) =O[𝓝 0]
      fun t => t ^ (J + 1) :=
    ((w.isBigO_comp _ _).trans hN).congr_left fun t => by simp only [jetScalar, map_sub]; ring
  -- the candidate at the two scalars
  have hη : (fun t => jetGraph k q (jetScalar μ w Pj q v k' t) -
      jetGraph k q (jetScalar μ w Pj q v k t)) =O[𝓝 0] fun t => t ^ (J + 1) := by
    refine IsBigO.trans ?_ hσσ
    refine IsBigO.of_bound (∑ j ∈ Finset.Icc 2 (q - 1), j * ‖k j‖) ?_
    have hb1 := hσ'0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    have hb2 := hσ0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [hb1, hb2] with t ht1 ht2
    rw [dist_zero_right, Real.norm_eq_abs] at ht1 ht2
    rw [Real.norm_eq_abs]
    exact norm_jetGraph_sub_le k q ht1 ht2
  -- the power `σ'^J` against `(μ t)^J`
  have hpow : (fun t => jetScalar μ w Pj q v k' t ^ J - (μ * t) ^ J) =O[𝓝 0]
      fun t => t ^ (J + 1) := by
    have hab : (fun t => jetScalar μ w Pj q v k' t - μ * t) =O[𝓝 0] fun t => t ^ 2 :=
      ((w.isBigO_comp _ _).trans (isBigO_jetNonlin_sq Pj q v k')).congr_left fun t => by
        simp only [jetScalar]; ring
    have hμt : (fun t : ℝ => μ * t) =O[𝓝 0] fun t => t :=
      (isBigO_refl (fun t : ℝ => t) _).const_mul_left μ
    have hsum : (fun t => ∑ i ∈ Finset.range J, jetScalar μ w Pj q v k' t ^ i *
        (μ * t) ^ (J - 1 - i)) =O[𝓝 0] fun t => t ^ (J - 1) := by
      have hi : ∀ i ∈ Finset.range J, (fun t => jetScalar μ w Pj q v k' t ^ i *
          (μ * t) ^ (J - 1 - i)) =O[𝓝 0] fun t => t ^ (J - 1) := fun i hi => by
        have hiJ : i < J := Finset.mem_range.mp hi
        exact (((hσO k').pow i).mul (hμt.pow (J - 1 - i))).congr_right fun t => by
          rw [← pow_add, show i + (J - 1 - i) = J - 1 by omega]
      exact (IsBigO.sum hi).congr_left fun t => Finset.sum_apply t _ _
    refine ((hsum.mul hab).congr_left fun t => geom_sum₂_mul _ _ J).congr_right fun t => ?_
    rw [← pow_add, show J - 1 + 2 = J + 1 by omega]
  refine ((hQ.sub hη).sub (isBigO_smul_const hpow κ)).congr_left fun t => ?_
  simp only [jetDefect, hupd, map_add, map_sub, map_smul, mul_pow]
  module

end Exist

/-- **The homological equation of order `J` is solvable.** Under the projector hypothesis at
`μ = ±1` (a power of `L = M − μ v wᵀ` of norm below one), for every `d ∈ ker w` there is
`κ ∈ ker w` with `μ^J κ − M κ = d`: `μ^J − L` is invertible (`exists_sub_apply_eq` for
`μ^{−J} L`) and `M = L` on `ker w`. -/
@[tmio T, powerlib_foundation] theorem exists_homological_pow (hμ : |μ| = 1)
    (hw : ∀ e, w (M e) = μ * w e) (hwv : w v = 1) {m : ℕ} (hLm : ‖deflateAt M v w μ ^ m‖ < 1)
    (J : ℕ) {d : ℝⁿ} (hd : w d = 0) : ∃ κ : ℝⁿ, w κ = 0 ∧ μ ^ J • κ - M κ = d := by
  set c : ℝ := μ ^ J with hc
  have hc1 : |c| = 1 := by rw [hc, abs_pow, hμ, one_pow]
  have hc0 : c ≠ 0 := by rintro h; rw [h, abs_zero] at hc1; exact zero_ne_one hc1
  set L := deflateAt M v w μ with hL
  set S : ℝⁿ →ₗ[ℝ] ℝⁿ := c • LinearMap.id - (L : ℝⁿ →ₗ[ℝ] ℝⁿ) with hS
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 : c • z - L z = 0 := by simpa [hS] using hz
    exact eq_zero_of_apply_eq_smul hLm hc1 (sub_eq_zero.mp h1).symm
  obtain ⟨κ, hκS⟩ := (LinearMap.injective_iff_surjective.mp hinj) d
  have hκ' : c • κ - L κ = d := by simpa [hS] using hκS
  have hwκ : w κ = 0 := by
    have h1 := congrArg w hκ'
    rw [map_sub, map_smul, w_deflateAt hw hwv, sub_zero, hd, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc0
  refine ⟨κ, hwκ, ?_⟩
  have hML : M κ = L κ := by rw [hL, deflateAt_apply, hwκ, mul_zero, zero_smul, sub_zero]
  rw [hML]; exact hκ'

/-- The polynomial defect takes values in `ker w` when `w kⱼ = 0`. -/
@[tmio T, powerlib_foundation] private theorem w_jetDefect (hw : ∀ e, w (M e) = μ * w e)
    (hwv : w v = 1) (Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ) (q : ℕ) {k : ℕ → ℝⁿ}
    (hwk : ∀ j, w (k j) = 0) (t : ℝ) : w (jetDefect M μ w Pj q v k t) = 0 := by
  simp only [jetDefect, map_add, map_sub, map_smul, hw, w_jetGraph hwk, hwv, smul_eq_mul]
  ring

/-- **The polynomial candidate exists (the recursion).** Under the projector hypothesis at a
simple multiplier `μ = ±1` (`w ∘ M = μ w`, `w v = 1`, a power of `M − μ v wᵀ` of norm below
one), for every family `Pⱼ` and every order `q ≥ 2` there are `kⱼ ∈ ker w` with
`jetDefect M μ w Pj q v k = O(t^q)`: order by order, if the defect is `t^J d + O(t^{J+1})`
(`d ∈ ker w`), the coefficient `k_J` with `(μ^J − M) k_J = d` removes `t^J` and changes nothing
below. -/
@[tmio T, powerlib_foundation] theorem exists_jetCandidate (hμ : |μ| = 1)
    (hw : ∀ e, w (M e) = μ * w e) (hwv : w v = 1) {m : ℕ}
    (hLm : ‖deflateAt M v w μ ^ m‖ < 1) (Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ) {q : ℕ}
    (hq : 2 ≤ q) :
    ∃ k : ℕ → ℝⁿ, (∀ j, w (k j) = 0) ∧ jetDefect M μ w Pj q v k =O[𝓝 0] fun t => t ^ q := by
  suffices h : ∀ J, 2 ≤ J → J ≤ q → ∃ k : ℕ → ℝⁿ, (∀ j, w (k j) = 0) ∧ (∀ j, J ≤ j → k j = 0) ∧
      jetDefect M μ w Pj q v k =O[𝓝 0] fun t => t ^ J by
    obtain ⟨k, hwk, -, hD⟩ := h q hq le_rfl
    exact ⟨k, hwk, hD⟩
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    intro _
    refine ⟨0, fun j => by simp, fun j _ => rfl, ?_⟩
    have hN := isBigO_jetNonlin_sq Pj q v (0 : ℕ → ℝⁿ)
    refine (hN.sub (isBigO_smul_const ((w.isBigO_comp _ _).trans hN) v)).congr_left fun t => ?_
    have h0 : ∀ s : ℝ, jetGraph (0 : ℕ → ℝⁿ) q s = 0 := fun s => by simp [jetGraph]
    simp only [jetDefect, h0, map_zero, zero_add, sub_zero]
  | succ J hJ ih =>
    intro hJq
    obtain ⟨k, hwk, hk0, hD⟩ := ih (by omega)
    obtain ⟨d, hd⟩ := exists_leading (contDiff_jetDefect M μ w Pj q v k) hD
    -- the leading coefficient projected to `ker w`
    have hd' : (fun t => jetDefect M μ w Pj q v k t - t ^ J • specProj v w d) =O[𝓝 0]
        fun t => t ^ (J + 1) := by
      refine (((specProj v w).isBigO_comp _ _).trans hd).congr_left fun t => ?_
      simp only [map_sub, map_smul]
      rw [specProj_apply (e := jetDefect M μ w Pj q v k t), w_jetDefect hw hwv Pj q hwk t,
        zero_smul, sub_zero]
    obtain ⟨κ, hwκ, hκ⟩ := exists_homological_pow hμ hw hwv hLm J (w_specProj hwv d)
    refine ⟨Function.update k J κ, fun j => ?_, fun j hj => ?_, ?_⟩
    · by_cases h : j = J
      · subst h; simpa using hwκ
      · rw [Function.update_of_ne h]; exact hwk j
    · rw [Function.update_of_ne (by omega)]; exact hk0 j (by omega)
    · have hstep := jetDefect_step (M := M) (μ := μ) (w := w) (v := v) Pj hJ (by omega)
        (hk0 J le_rfl) κ
      refine (hstep.add hd').congr_left fun t => ?_
      rw [← hκ]
      module

/-- **A simple multiplier `+1` at any order, with the candidate constructed.** Under the
hypotheses of `firstCoeff_of_jet` without the coefficients `kⱼ`: there are `kⱼ ∈ ker w` solving
the homological equations to order `q − 1` (`exists_jetCandidate`), and for them, if the scalar
polynomial is `σ(t) = t + c t^q + O(t^{q+1})` with `c ≠ 0`, the verdicts of `firstCoeff_of_jet`
hold. -/
@[tmio T, powerlib_foundation] theorem exists_jet_firstCoeff {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = v) (hw : ∀ e, w (M e) = w e)
    (hwv : w v = 1) {m : ℕ} (hm : 0 < m) (hLm : ‖deflateAt M v w 1 ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) :
    ∃ k : ℕ → ℝⁿ, (∀ j, w (k j) = 0) ∧ jetDefect M 1 w Pj q v k =O[𝓝 0] (fun t => t ^ q) ∧
      ∀ c : ℝ, c ≠ 0 → (fun t => jetScalar 1 w Pj q v k t - (t + c * t ^ q)) =O[𝓝 0]
        (fun t => t ^ (q + 1)) →
        (Even q → Map.Unstable P p) ∧ (Odd q → 0 < c → Map.Unstable P p) ∧
        (Odd q → c < 0 → Map.LocalAsymptoticStable P p ∧ ¬ Map.LocallyExponentiallyStable P p) := by
  obtain ⟨k, hwk, hD⟩ := exists_jetCandidate (μ := 1) (by norm_num)
    (fun e => by rw [hw, one_mul]) hwv hLm Pj hq
  exact ⟨k, hwk, hD, fun c hc hσ =>
    firstCoeff_of_jet hP hPp hv hw hwv hm hLm hρ₀ hTay hq hwk hD hc hσ⟩

/-- **A simple multiplier `−1` at any odd order, with the candidate constructed.** Under the
hypotheses of `flip_of_jet` without the `kⱼ`: there are `kⱼ ∈ ker w` solving the homological
equations to order `q − 1`, and for them, if `σ(σ(t)) = t − κ t^{2j+1} + O(t^{2j+2})`
(`j ≥ 1`, `2j + 1 ≤ q`), the verdicts of `flip_of_jet` hold. -/
@[tmio T, powerlib_foundation] theorem exists_jet_flip {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hv : M v = -v) (hw : ∀ e, w (M e) = -w e)
    (hwv : w v = 1) {m : ℕ} (hm : 0 < m) (hLm : ‖deflate M v w ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) :
    ∃ k : ℕ → ℝⁿ, (∀ j, w (k j) = 0) ∧ jetDefect M (-1) w Pj q v k =O[𝓝 0] (fun t => t ^ q) ∧
      ∀ (κ : ℝ) (j : ℕ), 0 < j → 2 * j + 1 ≤ q →
        (fun t => jetScalar (-1) w Pj q v k (jetScalar (-1) w Pj q v k t) -
          (t - κ * t ^ (2 * j + 1))) =O[𝓝 0] (fun t => t ^ (2 * j + 2)) →
        (0 < κ → Map.LocalAsymptoticStable P p ∧ ¬ Map.LocallyExponentiallyStable P p) ∧
          (κ < 0 → Map.Unstable P p) := by
  obtain ⟨k, hwk, hD⟩ := exists_jetCandidate (μ := -1) (by norm_num)
    (fun e => by rw [hw, neg_one_mul]) hwv (by rw [deflateAt_neg_one]; exact hLm) Pj hq
  exact ⟨k, hwk, hD, fun κ j hj hjq hσ =>
    flip_of_jet hP hPp hv hw hwv hm hLm hρ₀ hTay hwk hD hj hjq hσ⟩

end powerlib.Periodic.FoldReduction
