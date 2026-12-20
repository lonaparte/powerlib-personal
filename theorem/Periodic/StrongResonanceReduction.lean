import theorem.Periodic.AndronovWittDegenerate
import theorem.Map.StrongResonance
import theorem.Periodic.ReturnRate

/-! # Strong resonances of a map on `ℝⁿ` and of a periodic orbit

`theorem/Periodic/NeimarkSackerReduction.lean` reduces a fixed point `p` of `P : ℝⁿ → ℝⁿ` with a
critical pair `μ, μ̄` (`|μ| = 1`) and a stable complement to a planar map, and decides it by
`Map.neimarkSacker_planar` when `μᵏ ≠ 1`, `k ≤ 4`. The reduction itself
(`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`) and the quadratic
candidate (`NeimarkSackerReduction.exists_bilin_homological`) use no non-resonance; only the
planar step does. This file replaces that step by `theorem/Map/StrongResonance.lean`.

* **What changes.** At `1:4` and at `1:3` with `g₀₂ = 0` nothing but the planar theorem: along
  the quadratic candidate the defect is `O(‖x‖³)` and the restricted map has the planar
  polynomial `σ(x) = A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, `γ = V x + H(x, x)`, as its jet of order
  three (`candidate_jet`; the steps of `NeimarkSackerReduction.neimarkSacker_of_jet`, stated
  once); `Map.resonance14` and `Map.resonance14_unstable_of_pos` (`resonance14_of_jet`, with `H`
  constructed `exists_resonance14`, `exists_candidate`: `|d| < |c₁|`, `ℓ₁ < 0` ⇒ stable, with
  `‖Pᵏ(p + e) − p‖ = O(k^{−1/2})` for every orbit and `≍ k^{−1/2}` on the invariant surface;
  `ℓ₁ > 0` ⇒ unstable for every `d`; `|c₁| < |d|` ⇒ unstable) and `Map.resonance13_cubic`
  (`resonance13_cubic_of_jet`) then decide `p`.
  At `1:3` with `g₀₂ ≠ 0` the expansion of order two suffices and no candidate is needed: the
  linear candidate `φ = 0` has defect `O(‖x‖²)`, the restricted map is
  `A x + W P₂(V x, V x) + O(‖x‖³)`, and `Map.resonance13_unstable` gives instability
  (`resonance13_unstable_of_jet`).
* **Periodic orbits** (the pattern of `theorem/Periodic/AndronovWittDegenerate.lean`): for the
  Poincaré map `Π` of a periodic orbit of `ẋ = f(x)` read on `Fin n → ℝ` (`euclid_data`, the
  reading `NeimarkSackerReduction.euclidMap_expansion`), `orbit_of_resonance14` (the conditions
  above: orbitally stable and attracting, or orbitally unstable), `orbit_of_resonance13_cubic`
  (both with the quadratic candidate constructed; with `H` assumed:
  `orbit_of_resonance14_of_candidate`, `orbit_of_resonance13_cubic_of_candidate`) and
  `orbit_unstable_of_resonance13`; in the stable cases the returns satisfy
  `‖Πᵏ(p + e) − p‖² (1 + A k ‖e‖²) ≤ B ‖e‖²` (`‖Πᵏ(p + e) − p‖ = O(k^{−1/2})`), the rate of the
  map on `ℝⁿ` read on `Fin n → ℝ` (`rate_of_euclidMap`), and on the invariant surface
  `x ↦ p + V x + y(x)` of `Π` (`y − H(x, x) = O(‖x‖³)`, `W y = 0`) the lower bound
  `‖V x + y x‖² ≤ B ‖Πᵏ(p + V x + y x) − p‖² (1 + B k ‖V x + y x‖²)`, so the returns from the
  surface are `≍ k^{−1/2}` (`surface_of_euclidMap`, `lower_rate_of_euclidMap`); an upper rate
  of the map on `ℝⁿ` from the surface for the orbits that keep a condition `Q` on their centre
  coordinate is read on `Fin n → ℝ` likewise (`upper_rate_of_euclidMap`). **Off the surface**
  (`ReducedMapRate.dichotomy_of_reduced`, through the asymptotic phase): every start `p + e` near
  `p` either converges geometrically, `‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖`, or keeps the lower rate
  `a ≤ k ‖Pᵏ(p + e) − p‖²` for large `k` (`resonance14_of_jet`, `resonance13_cubic_of_jet`; read
  on `Fin n → ℝ` by `dichotomy_of_euclidMap`), so with the upper rate `‖Pᵏ(p + e) − p‖ ≍ k^{−1/2}`.
* **Continuous time** (`flow_rate_of_poincareMap`, `flow_rate_of_surface`): a solution `X` on `ℝ`
  from a point of the surface passes the returns at `t_k = ∑_{j<k} τ(Πʲ(X 0))`
  (`AndronovWitt.iterate_poincareMap`; the flight times lie in `[T/2, 3T/2]` by the section
  bound `|τ − T| < s ≤ T/2`), the upper and lower bounds of the returns of that one start give
  `a ≤ k ‖Πᵏ − p‖^q ≤ b` for large `k`, and `ReturnRate.rate_between_returns` gives
  `A ≤ σ ‖X σ − x_*(σ − t_k)‖^q ≤ B` and `σ · dist(X σ, x_*(ℝ))^q ≤ B` on `[t_k, t_{k+1}]`
  (`q = 2` in the stable cases here); returns that converge geometrically give exponential
  convergence between them (`ReturnRate.geom_between_returns`), so every start near the orbit
  converges exponentially or has the two-sided rate (`flow_dichotomy_of_poincareMap`); along an
  invariant surface, a start that keeps a condition or the lower rate eventually keeps the
  condition or has the two-sided rate (`flow_dichotomy_of_surface`), and when a condition
  characterizes the starts without the slow lower rate at `q` and gives them an eventual upper
  rate at `q'`, every start on the surface has the two-sided rate at `q'` (the condition, `x ≠ 0`)
  or at `q` (not the condition) (`flow_char_of_surface`); a start `p + e` off the surface that is
  shadowed by the point `p + V(ψ e) + y(ψ e)` of the surface (the asymptotic phase, read on
  `Fin n → ℝ` by `shadow_of_euclidMap`) has the rate of that point: exponential (`ψ e = 0`), or
  the two-sided rate at `q'` or at `q` (`flow_char_of_shadow`); which case holds is read on the
  returns of `p + e` itself (geometric decay iff `ψ e = 0`; the slow lower rate at `q` iff not
  the condition at `ψ e`; `lower_of_shadow` moves a lower rate along a geometric shadowing).

Scope.
* As in `theorem/Periodic/NeimarkSackerReduction.lean` and
  `theorem/Periodic/AndronovWittDegenerate.lean`: the map semantics on
  `ℝⁿ = EuclideanSpace ℝ (Fin n)`; the expansion of `P` (of `Π`) of order three (two for
  `resonance13_unstable_of_jet`, `orbit_unstable_of_resonance13`) is a **hypothesis**; the
  spectral hypothesis is the splitting `(V, W)` with `A = Map.rotCLM μ` and the rest of the
  spectrum inside the unit circle; the complex coefficients `g` are those of the planar
  polynomial `σ` (in `Map.cplx`).
* `H` exists by `NeimarkSackerReduction.exists_bilin_homological` (no non-resonance), as in
  `AndronovWittDegenerate.orbit_of_neimarkSacker`. On `ℝⁿ` the verdicts and, in the stable
  cases, the algebraic rates are transferred (`ReducedMapRate.rate_of_reduced`); at the periodic
  orbit the verdicts, the upper rate of the returns (`rate_of_euclidMap`) and their lower rate
  on the invariant surface of `Π` (`lower_rate_of_euclidMap`); off the surface there is no lower
  bound `‖e‖^q ≲ ‖Πᵏ(p + e) − p‖^q (1 + k ‖e‖^q)` uniform in the start (an orbit on the strong
  stable fibre converges geometrically), only the dichotomy of every start
  (`dichotomy_of_euclidMap`), whose eventual lower constant `a` is uniform on the ball
  (`ReducedMapRate.dichotomy_of_reduced`). In continuous time: the two-sided rate for the
  solutions on `ℝ` from the surface (`flow_rate_of_surface`) and, from every start near the
  orbit, exponential convergence or the two-sided rate (`flow_dichotomy_of_poincareMap`), with
  which alternative holds decided by the asymptotic phase (not exposed here). The
  continuous-time constants are explicit in the constants of the returns
  (`flow_rate_of_poincareMap`), so every continuous-time theorem here whose hypotheses give lower
  and upper constants uniform on a ball (`flow_rate_of_surface`, `flow_dichotomy_of_poincareMap`,
  `flow_dichotomy_of_surface`, `flow_char_of_surface`, `flow_char_of_shadow`) has `A`, `B`
  uniform in the start; the threshold in `k` cannot be uniform: it tends to infinity as the
  start tends to the orbit, in discrete and in continuous time
  (`Map.AlgebraicRate.tendsto_threshold_of_lower_rate`,
  `ReturnRate.tendsto_threshold_between_returns`).
  At `1:4`
  the cases `ℓ₁ < 0`, `|d| = |c₁| > 0` and `ℓ₁ = 0`, `|d| ≤ |c₁|` are not decided by the cubic
  jet (`Map.resonance14_equal_undecided`, `Map.ns_lyapunov_zero_undecided`); the fifth-order
  verdict on the band `ℓ₁ < 0`, `|d| = |c₁|` for a map on `ℝⁿ` (candidate of order five, planar
  jet of degree five) is `theorem/Periodic/StrongResonanceBoundaryReduction.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §35;
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 and §9.5; the open item of
`theorem/Map/NeimarkSacker.lean` (Scope: the strong resonances `1:3`, `1:4` excluded);
`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`,
`NeimarkSackerReduction.exists_bilin_homological`,
`AndronovWittCritical.orbit_stable_of_poincareMap`,
`AndronovWittCritical.orbit_attracts_of_poincareMap`,
`AndronovWittCritical.orbit_unstable_of_poincareMap`, `AndronovWitt.iterate_poincareMap`,
`ReturnRate.rate_between_returns`.

Results.
* `candidate_jet`, `exists_candidate` — the restricted map along the quadratic candidate.
* `resonance14_of_jet`, `exists_resonance14`, `resonance13_cubic_of_jet`,
  `resonance13_unstable_of_jet` — the fixed point on `ℝⁿ`.
* `rate_of_euclidMap`, `surface_of_euclidMap`, `lower_rate_of_euclidMap`,
  `upper_rate_of_euclidMap`, `dichotomy_of_euclidMap`, `surface_dichotomy_of_euclidMap`,
  `surface_char_of_euclidMap`, `shadow_of_euclidMap` — a rate, an invariant surface, a lower
  rate and an upper rate (for the orbits that keep a condition) along it, the dichotomy off it,
  the dichotomy along it (keep a condition or the lower rate), an exact-rate characterization
  along it (a condition on the centre coordinates of the orbit ⟺ no eventual lower rate, and
  then an eventual upper rate) and the shadowing by the asymptotic phase, of
  `FlipOrbit.euclidMap F` read for `F`.
* `flow_rate_of_poincareMap`, `flow_rate_of_surface`, `flow_dichotomy_of_poincareMap`,
  `flow_dichotomy_of_surface`, `flow_char_of_surface`, `flow_char_of_shadow` — the return rates
  in continuous time.
* `orbit_of_resonance14_of_candidate`, `orbit_of_resonance13_cubic_of_candidate`,
  `orbit_of_resonance14`, `orbit_of_resonance13_cubic`, `orbit_unstable_of_resonance13` — the
  periodic orbit.

Corrections.
None: an extension (the strong resonances excluded by
`theorem/Periodic/NeimarkSackerReduction.lean` and `theorem/Periodic/AndronovWittDegenerate.lean`).

Family and connection conclusions.
None: static evidence on maps and on autonomous ODEs (orbital stability of a periodic orbit).
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Periodic.StrongResonanceReduction

open FlipReduction NeimarkSackerReduction

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-! ## The quadratic candidate and the planar polynomial -/

/-- The diagonal `x ↦ H(x, x)` of a bilinear map is tangent to `0` at `0`. -/
@[tmio T, powerlib_foundation] private theorem hasStrictFDerivAt_diag
    (H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ) :
    HasStrictFDerivAt (fun x : ℝ² => H x x) (0 : ℝ² →L[ℝ] ℝⁿ) 0 := by
  have hb := H.isBoundedBilinearMap
  have h1 := hb.hasStrictFDerivAt ((0 : ℝ²), (0 : ℝ²))
  have h2 : HasStrictFDerivAt (fun x : ℝ² => (x, x))
      ((ContinuousLinearMap.id ℝ ℝ²).prod (ContinuousLinearMap.id ℝ ℝ²)) 0 :=
    (hasStrictFDerivAt_id 0).prodMk (hasStrictFDerivAt_id 0)
  have h3 := HasStrictFDerivAt.comp (0 : ℝ²) (f := fun x : ℝ² => (x, x)) h1 h2
  convert h3 using 1
  ext x
  simp

/-- **The map along the quadratic candidate.** Let `M V = V A`, `W M = A W`, `W V = I`
(`A = Map.rotCLM μ`), let `P` have the expansion of order three at its fixed point `p`, and let
`H` (`W H(x, x) = 0`) solve `H(A x, A x) − L H(x, x) = Q P₂(V x, V x)` (`L = M − V A W`,
`Q = I − V W`). Then along `γ(x) = V x + H(x, x)` the defect of the candidate is `O(‖x‖³)` and
`W(P(p + γ) − p) = A x + W(P₂(γ, γ) + P₃(γ, γ, γ)) + O(‖x‖⁴)`: the restricted map has the planar
polynomial `σ` as its jet of order three (no non-resonance is used). -/
@[tmio T, powerlib_foundation] theorem candidate_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x)) (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4)
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) -
      pairDeflate M V W (Map.rotCLM μ) (H x x) = pairProj V W (Pj 2 (fun _ => V x))) :
    (fun x : ℝ² => pairProj V W (P (p + (V x + H x x)) - p) -
      H (W (P (p + (V x + H x x)) - p)) (W (P (p + (V x + H x x)) - p))) =O[𝓝 0]
        (fun x => ‖x‖ ^ 3) ∧
    (fun x : ℝ² => W (P (p + (V x + H x x)) - p) - (Map.rotCLM μ x +
      W (Pj 2 (fun _ => V x + H x x) + Pj 3 (fun _ => V x + H x x)))) =O[𝓝 0]
        (fun x => ‖x‖ ^ 4) := by
  set A := Map.rotCLM μ with hAdef
  set φ : ℝ² → ℝⁿ := fun x => H x x with hφdef
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  -- the expansion and the sizes along the candidate
  set N : ℝⁿ → ℝⁿ := nonlin P p M with hNdef
  have hT : ∀ e, ‖e‖ ≤ ρ₀ → ‖N e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ K * ‖e‖ ^ (3 + 1) :=
    hTay
  have hsum : ∀ e : ℝⁿ, ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e) =
      Pj 2 (fun _ => e) + Pj 3 (fun _ => e) := fun e => by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  set G : ℝ² → ℝ := fun x => ‖x‖ with hG
  have hG0 : Tendsto G (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hx : (fun x : ℝ² => x) =O[𝓝 0] G := (isBigO_refl _ _).norm_right
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] G := (V.isBigO_comp _ _).trans hx
  have hφO2 : φ =O[𝓝 0] fun x => G x * G x := isBigO_bilin H hx hx
  have hpow : ∀ i j : ℕ, i ≤ j → (fun x => G x ^ j) =O[𝓝 0] fun x => G x ^ i :=
    fun i j hij => Dynamics.isBigO_pow_of_tendsto hG0 hij
  have hφO : φ =O[𝓝 0] G := (hφO2.congr_right fun x => (sq _).symm).trans
    ((hpow 1 2 (by norm_num)).congr_right fun x => pow_one _)
  have hγ : (fun x : ℝ² => V x + φ x) =O[𝓝 0] G := hVO.add hφO
  have hR := FoldReduction.isBigO_taylor_order hρ₀ hT hG0 hγ
  -- `N(γ) − P₂(V x) = O(‖x‖³)` and `N(γ) = O(‖x‖²)`
  have hP2 : (fun x : ℝ² => Pj 2 (fun _ => V x + φ x) - Pj 2 (fun _ => V x)) =O[𝓝 0]
      fun x => G x ^ 3 := by
    have hαβ : (fun x : ℝ² => (fun _ : Fin 2 => V x + φ x) - fun _ => V x) =O[𝓝 0]
        fun x => G x * G x :=
      (isBigO_diag hφO2).congr_left fun x => by funext i; simp
    have h := isBigO_multilin_sub (Pj 2) (isBigO_diag (ι := Fin 2) hγ)
      (isBigO_diag (ι := Fin 2) hVO) hαβ
    rw [Fintype.card_fin] at h
    exact h.congr_right fun x => by ring
  have hP3 : (fun x : ℝ² => Pj 3 (fun _ => V x + φ x)) =O[𝓝 0] fun x => G x ^ 3 := by
    have h := isBigO_multilin (Pj 3) (isBigO_diag (ι := Fin 3) hγ)
    rwa [Fintype.card_fin] at h
  have hP2V : (fun x : ℝ² => Pj 2 (fun _ => V x)) =O[𝓝 0] fun x => G x ^ 2 := by
    have h := isBigO_multilin (Pj 2) (isBigO_diag (ι := Fin 2) hVO)
    rwa [Fintype.card_fin] at h
  have hN3 : (fun x : ℝ² => N (V x + φ x) - Pj 2 (fun _ => V x)) =O[𝓝 0] fun x => G x ^ 3 := by
    refine (((hR.trans (hpow 3 (3 + 1) (by norm_num))).add hP2).add hP3).congr_left
      fun x => ?_
    rw [hsum]; abel
  have hN2 : (fun x : ℝ² => N (V x + φ x)) =O[𝓝 0] fun x => G x ^ 2 :=
    ((hN3.trans (hpow 2 3 (by norm_num))).add hP2V).congr_left fun x => sub_add_cancel _ _
  -- identities along the candidate
  have hPe : ∀ e, P (p + e) - p = M e + N e := fun e => by simp only [hNdef, nonlin]; abel
  have hWP : ∀ x : ℝ², W (P (p + (V x + φ x)) - p) = A x + W (N (V x + φ x)) := fun x => by
    rw [hPe, map_add, hWM, map_add, hWV, hWH, add_zero]
  have hLV : ∀ x : ℝ², pairDeflate M V W A (V x) = 0 := fun x => by
    rw [pairDeflate_apply, hMV, hWV, sub_self]
  have hQP : ∀ x : ℝ², pairProj V W (P (p + (V x + φ x)) - p) =
      pairDeflate M V W A (φ x) + pairProj V W (N (V x + φ x)) := fun x => by
    rw [hPe, map_add, (pairDeflate_spec hMV hWM hWV _).1, (pairDeflate_spec hMV hWM hWV _).2.1,
      map_add, hLV, zero_add]
  -- the defect is `O(‖x‖³)`
  have hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    have hδ : (fun x : ℝ² => W (N (V x + φ x))) =O[𝓝 0] fun x => G x ^ 2 :=
      (W.isBigO_comp _ _).trans hN2
    have hAx : (fun x : ℝ² => A x) =O[𝓝 0] G := (A.isBigO_comp _ _).trans hx
    have hAδ : (fun x : ℝ² => A x + W (N (V x + φ x))) =O[𝓝 0] G :=
      hAx.add (hδ.trans ((hpow 1 2 (by norm_num)).congr_right fun x => pow_one _))
    have e1 := (isBigO_bilin H hδ hAδ).congr_right (fun x => by ring : ∀ x,
      G x ^ 2 * G x = G x ^ 3)
    have e2 := (isBigO_bilin H hAx hδ).congr_right (fun x => by ring : ∀ x,
      G x * G x ^ 2 = G x ^ 3)
    have e3 := (pairProj V W).isBigO_comp _ _ |>.trans hN3
    refine ((e3.sub (e1.add e2)).congr_left fun x => ?_)
    rw [hQP, hWP]
    have hH' := hH x
    simp only [hφdef, map_add, add_apply]
    rw [← sub_eq_zero]
    rw [map_sub]
    linear_combination (norm := abel_nf) hH'
  refine ⟨hD, ?_⟩
  refine ((W.isBigO_comp _ _).trans (hR.congr_left fun x => by rw [hsum])).congr_left
    fun x => ?_
  rw [hWP]
  simp only [map_sub, map_add]
  abel

/-! ## The verdicts at the strong resonances -/

/-- The restricted map along the quadratic candidate, with its planar jet of order three. -/
@[tmio T, powerlib_foundation] private theorem reduced_planar {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hP : HasStrictFDerivAt P M p) (hPp : P p = p)
    (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x)) (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4)
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) -
      pairDeflate M V W (Map.rotCLM μ) (H x x) = pairProj V W (Pj 2 (fun _ => V x)))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
      Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4) :
    ∃ (r : ℝ² → ℝ²) (C ρ : ℝ), 0 < ρ ∧
      (∀ x, ‖x‖ ≤ ρ → ‖Map.cplx (r x) - Map.nsJet μ g (Map.cplx x)‖ ≤ C * ‖x‖ ^ 4) ∧
      (Map.LocalAsymptoticStable r 0 → Map.LocalAsymptoticStable P p) ∧
      (Map.LyapunovStable r 0 ↔ Map.LyapunovStable P p) ∧
      ∃ y : ℝ² → ℝⁿ, (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧ (∀ x, W (y x) = 0) ∧
        (∃ ρ' > 0, ∀ x, ‖V x + y x‖ < ρ' → P (p + (V x + y x)) =
          p + (V (W (P (p + (V x + y x)) - p)) + y (W (P (p + (V x + y x)) - p)))) ∧
        (Map.LyapunovStable P p →
          ((∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖r^[k] x‖ ^ 2 * (1 + A * k * ‖x‖ ^ 2) ≤ B * ‖x‖ ^ 2) →
            ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
              ‖P^[k] (p + e) - p‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤ B * ‖e‖ ^ 2) ∧
          ((∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖x‖ ^ 2 ≤ B * ‖r^[k] x‖ ^ 2 * (1 + B * k * ‖x‖ ^ 2)) →
            ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤
                B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
          ((∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖x‖ ^ 2 ≤ B * ‖r^[k] x‖ ^ 2 * (1 + B * k * ‖x‖ ^ 2)) →
            ∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
              (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
                ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ 2)) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨hD, hs⟩ := candidate_jet hMV hWM hWV hρ₀ hTay hWH hH
  obtain ⟨r, hrO, hLAS, hLS, y, hy, -, hWy, hy0, -, hrate, ρ', hρ', hcj, ψ, Cs, ϑ, hϑ0, hϑ1,
    hψ, hsh⟩ :=
    exists_reduced_map_of_candidate_pair_taylor (q := 3) hP hPp
    hMV hWM hWV hAn hAs hm hLm hρ₀ hTay (hasStrictFDerivAt_diag H) (by simp) hWH
    (by norm_num) hD
  have hcpx : ∀ {f : ℝ² → ℝ²} {k : ℕ}, f =O[𝓝 0] (fun x => ‖x‖ ^ k) →
      (fun x => Map.cplx (f x)) =O[𝓝 0] fun x => ‖x‖ ^ k := fun hf =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [one_mul, Map.norm_cplx])).trans hf
  have hc : (fun x : ℝ² => Map.cplx (r x) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 4 := by
    refine ((hcpx hrO).add ((hcpx hs).add hσ)).congr_left fun x => ?_
    simp only [Map.cplx_sub, Map.cplx_add]
    ring
  obtain ⟨C, hC⟩ := hc.bound
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨r, C, ρ / 2, half_pos hρ, fun x hx => ?_, hLAS, hLS, y, hy, hWy,
    ⟨ρ', hρ', fun x hx => ?_⟩, fun h => ⟨(hrate h 2 (by norm_num)).1,
      (hrate h 2 (by norm_num)).2, fun hlo => by
        obtain ⟨δ, hδ, a, ha, hdi⟩ := ReducedMapRate.dichotomy_of_reduced hWV hWy hy0 hρ' hcj
          hϑ0 hϑ1 hψ hsh h (by norm_num : 0 < 2) hlo
        exact ⟨δ, hδ, Cs, ϑ, hϑ0, hϑ1, a, ha, fun e he => (hdi e he).1⟩⟩⟩
  · have := hball (show dist x 0 < ρ by rw [dist_zero_right]; linarith [half_lt_self hρ])
    rwa [norm_pow, norm_norm] at this
  · have hW' : W (P (p + (V x + y x)) - p) = r x := by
      rw [hcj x hx, add_sub_cancel_left, map_add, hWV, hWy, add_zero]
    rw [hW']
    exact hcj x hx

/-- **The strong resonance `1:4` of a map on `ℝⁿ`.** In the setting of
`NeimarkSackerReduction.neimarkSacker_of_jet` with `μ = ±i` (`|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`) in
place of the non-resonance (a fixed point `p` of `P` with strict derivative `M`, `M V = V A`,
`W M = A W`, `W V = I`, `A = Map.rotCLM μ`, a power of `L = M − V A W` of norm below one, the
expansion of order three, the quadratic candidate `H`, and `g` the complex Taylor coefficients
to third order of the planar polynomial `A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, `γ = V x + H(x, x)`):
with `c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g`, `|d| < |c₁|` and `Re(μ̄ c₁) < 0` give local
asymptotic stability of `p`, `Re(μ̄ c₁) > 0` instability (for every `d`), `|c₁| < |d|`
instability (`Map.resonance14`, `Map.resonance14_unstable_of_pos` for the restricted map). In the
stable case the algebraic rate of `Map.resonance14` transfers through the reduction
(`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`,
`ReducedMapRate.rate_of_reduced`): `‖Pᵏ(p + e) − p‖² (1 + A k ‖e‖²) ≤ B ‖e‖²` for `‖e‖ < δ`
(every orbit, `O(k^{−1/2})`), and on the invariant surface `x ↦ p + V x + y(x)`
(`y − H(x, x) = O(‖x‖³)`, `W y = 0`) the lower bound
`‖V x + y x‖² ≤ B ‖Pᵏ(p + V x + y x) − p‖² (1 + B k ‖V x + y x‖²)`, so
`‖Pᵏ(p + V x + y x) − p‖ ≍ k^{−1/2}` there; off the surface every `‖e‖ < δ` either converges
geometrically, `‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖`, or has `a ≤ k ‖Pᵏ(p + e) − p‖²` for large `k`
(`ReducedMapRate.dichotomy_of_reduced`, the asymptotic phase). -/
@[tmio T, powerlib_foundation] theorem resonance14_of_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) (hP : HasStrictFDerivAt P M p)
    (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4)
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) -
      pairDeflate M V W (Map.rotCLM μ) (H x x) = pairProj V W (Pj 2 (fun _ => V x)))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
      Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4) :
    (‖Map.r14Coeff μ g‖ < ‖Map.nsCoeff μ g‖ → (conj μ * Map.nsCoeff μ g).re < 0 →
        Map.LocalAsymptoticStable P p ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
            ‖P^[k] (p + e) - p‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤ B * ‖e‖ ^ 2) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
            (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ 2) ∧
          ∃ y : ℝ² → ℝⁿ, (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧ (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) =
              p + (V (W (P (p + (V x + y x)) - p)) + y (W (P (p + (V x + y x)) - p)))) ∧
            ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤
                B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
      (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable P p) ∧
      (‖Map.nsCoeff μ g‖ < ‖Map.r14Coeff μ g‖ → Map.Unstable P p) := by
  obtain ⟨r, C, ρ, hρ, hF, hLAS, hLS, y, hy, hWy, hinv, hrate⟩ :=
    reduced_planar hμ hP hPp hMV hWM hWV hm hLm hρ₀ hTay hWH hH hσ
  obtain ⟨h1, -, h3⟩ := Map.resonance14 hμ h4 h2 hρ hF
  refine ⟨fun a b => ?_,
    fun a hP' => Map.resonance14_unstable_of_pos hμ h4 h2 hρ hF a (hLS.mpr hP'),
    fun a hP' => h3 a (hLS.mpr hP')⟩
  obtain ⟨hr, δ, hδ, A, hA, B, hB, hrB⟩ := h1 a b
  have hP' := hLAS hr
  obtain ⟨hup, hlo, hdi⟩ := hrate hP'.1
  exact ⟨hP', hup ⟨δ, hδ, A, hA, B, hB, fun x hx k => (hrB x hx k).1⟩,
    hdi ⟨δ, hδ, B, hB, fun x hx k => (hrB x hx k).2⟩, y, hy, hWy, hinv,
    hlo ⟨δ, hδ, B, hB, fun x hx k => (hrB x hx k).2⟩⟩

/-- **The strong resonance `1:3` without `z̄²` of a map on `ℝⁿ`.** In the setting of
`resonance14_of_jet` with `μ³ = 1`, `μ ≠ 1` in place of `μ⁴ = 1`, `μ² ≠ 1`, and `g₀₂ = 0`:
`Re(μ̄ c₁) < 0` gives local asymptotic stability of `p`, with the algebraic rates of
`resonance14_of_jet` (upper for every orbit, lower on the invariant surface), `> 0` instability
(`Map.resonance13_cubic` for the restricted map). -/
@[tmio T, powerlib_foundation] theorem resonance13_cubic_of_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h3 : μ ^ 3 = 1) (h1 : μ ≠ 1) (hP : HasStrictFDerivAt P M p)
    (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4)
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) -
      pairDeflate M V W (Map.rotCLM μ) (H x x) = pairProj V W (Pj 2 (fun _ => V x)))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
      Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4)
    (hb : g 0 2 = 0) :
    ((conj μ * Map.nsCoeff μ g).re < 0 →
        Map.LocalAsymptoticStable P p ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
            ‖P^[k] (p + e) - p‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤ B * ‖e‖ ^ 2) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
            (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ 2) ∧
          ∃ y : ℝ² → ℝⁿ, (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧ (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) =
              p + (V (W (P (p + (V x + y x)) - p)) + y (W (P (p + (V x + y x)) - p)))) ∧
            ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤
                B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
      (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable P p) := by
  obtain ⟨r, C, ρ, hρ, hF, hLAS, hLS, y, hy, hWy, hinv, hrate⟩ :=
    reduced_planar hμ hP hPp hMV hWM hWV hm hLm hρ₀ hTay hWH hH hσ
  obtain ⟨hs, hu⟩ := Map.resonance13_cubic hμ h3 h1 hρ hF hb
  refine ⟨fun a => ?_, fun a hP' => hu a (hLS.mpr hP')⟩
  obtain ⟨hr, δ, hδ, A, hA, B, hB, hrB⟩ := hs a
  have hP' := hLAS hr
  obtain ⟨hup, hlo, hdi⟩ := hrate hP'.1
  exact ⟨hP', hup ⟨δ, hδ, A, hA, B, hB, fun x hx k => (hrB x hx k).1⟩,
    hdi ⟨δ, hδ, B, hB, fun x hx k => (hrB x hx k).2⟩, y, hy, hWy, hinv,
    hlo ⟨δ, hδ, B, hB, fun x hx k => (hrB x hx k).2⟩⟩

/-- **The quadratic candidate exists at every resonance.** Under the splitting hypotheses (no
non-resonance): there is a bilinear `H` with `W H(x, x) = 0` and
`H(A x, A x) − L H(x, x) = Q P₂(V x, V x)` (`NeimarkSackerReduction.exists_bilin_homological`). -/
@[tmio T, powerlib_foundation] theorem exists_candidate {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x)) (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {m : ℕ} (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1)
    (Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ) :
    ∃ H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ, (∀ x, W (H x x) = 0) ∧
      ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) -
        pairDeflate M V W (Map.rotCLM μ) (H x x) = pairProj V W (Pj 2 (fun _ => V x)) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set R : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ := ((ContinuousLinearMap.compL ℝ ℝⁿ ℝⁿ ℝⁿ (pairProj V W)).comp
    (DegenerateFlipOrbit.bilin (Pj 2))).bilinearComp V V with hR
  have hRa : ∀ x y, R x y = pairProj V W (DegenerateFlipOrbit.bilin (Pj 2) (V x) (V y)) :=
    fun x y => by simp [hR]
  obtain ⟨H, hH⟩ := exists_bilin_homological (pow_norm_small hLm) hAn hAs R
  have hW : ∀ x y, W (H x y) = 0 := by
    have hA' : ∀ x y, W (H (A x) (A y)) = 0 := fun x y => by
      have := congrArg W (hH x y)
      rwa [map_sub, (pairDeflate_spec hMV hWM hWV _).2.2, sub_zero, hRa,
        (pairProj_spec hWV).1] at this
    intro x y
    obtain ⟨x', rfl⟩ := hAs x
    obtain ⟨y', rfl⟩ := hAs y
    exact hA' x' y'
  exact ⟨H, fun x => hW x x, fun x => by rw [hH, hRa, DegenerateFlipOrbit.bilin_diag]⟩

/-- **The strong resonance `1:4` of a map on `ℝⁿ`, with the candidate constructed.** Under the
hypotheses of `resonance14_of_jet` without `H`: there is `H` (`exists_candidate`), and for it,
with `g` the third-order complex Taylor coefficients of the planar polynomial
`A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, Arnold's conditions decide `p` (with the algebraic rates of
`resonance14_of_jet` in the stable case). -/
@[tmio T, powerlib_foundation] theorem exists_resonance14 {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) (hP : HasStrictFDerivAt P M p)
    (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4) :
    ∃ H : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ, (∀ x, W (H x x) = 0) ∧
      (∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) -
        pairDeflate M V W (Map.rotCLM μ) (H x x) = pairProj V W (Pj 2 (fun _ => V x))) ∧
      ∀ g : ℕ → ℕ → ℂ, (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
          Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
            (fun x => ‖x‖ ^ 4) →
        (‖Map.r14Coeff μ g‖ < ‖Map.nsCoeff μ g‖ → (conj μ * Map.nsCoeff μ g).re < 0 →
            Map.LocalAsymptoticStable P p ∧
              (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
                ‖P^[k] (p + e) - p‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤ B * ‖e‖ ^ 2) ∧
              (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
                (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
                  ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ 2) ∧
              ∃ y : ℝ² → ℝⁿ, (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
                (∀ x, W (y x) = 0) ∧
                (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) =
                  p + (V (W (P (p + (V x + y x)) - p)) + y (W (P (p + (V x + y x)) - p)))) ∧
                ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
                  ‖V x + y x‖ ^ 2 ≤
                    B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
          (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable P p) ∧
          (‖Map.nsCoeff μ g‖ < ‖Map.r14Coeff μ g‖ → Map.Unstable P p) := by
  obtain ⟨H, hWH, hH⟩ := exists_candidate hμ hMV hWM hWV hLm Pj
  exact ⟨H, hWH, hH, fun g hσ =>
    resonance14_of_jet hμ h4 h2 hP hPp hMV hWM hWV hm hLm hρ₀ hTay hWH hH hσ⟩

/-- **The strong resonance `1:3` with `g₀₂ ≠ 0` of a map on `ℝⁿ`: unstable from the quadratic
terms alone.** Let `p` be a fixed point of `P` with strict derivative `M`, the splitting
`M V = V A`, `W M = A W`, `W V = I` (`A = Map.rotCLM μ`, `|μ| = 1`, `μ³ = 1`, `μ ≠ 1`), a power
of `L = M − V A W` of norm below one, and the expansion of order two
`‖P(p + e) − p − M e − P₂(e, e)‖ ≤ K ‖e‖³`. If the planar polynomial `A x + W P₂(V x, V x)` has
in the complex coordinate the Taylor polynomial `nsJet μ g` to second order with `g₀₂ ≠ 0`, `p`
is unstable. No candidate is needed: the linear candidate `φ = 0` has defect `O(‖x‖²)` and the
restricted map is `A x + W P₂(V x, V x) + O(‖x‖³)` (`Map.resonance13_unstable`). -/
@[tmio T, powerlib_foundation] theorem resonance13_unstable_of_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h3 : μ ^ 3 = 1) (h1 : μ ≠ 1) (hP : HasStrictFDerivAt P M p)
    (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 2, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 3)
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x))) -
      Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 3)
    (hb : g 0 2 ≠ 0) : Map.Unstable P p := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  set N : ℝⁿ → ℝⁿ := nonlin P p M with hNdef
  have hsum : ∀ e : ℝⁿ, ∑ j ∈ Finset.Icc 2 2, Pj j (fun _ => e) = Pj 2 (fun _ => e) :=
    fun e => by rw [Finset.Icc_self, Finset.sum_singleton]
  have hT : ∀ e, ‖e‖ ≤ ρ₀ → ‖N e - ∑ j ∈ Finset.Icc 2 2, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (2 + 1) := hTay
  set G : ℝ² → ℝ := fun x => ‖x‖ with hG
  have hG0 : Tendsto G (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hx : (fun x : ℝ² => x) =O[𝓝 0] G := (isBigO_refl _ _).norm_right
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] G := (V.isBigO_comp _ _).trans hx
  have hR := FoldReduction.isBigO_taylor_order hρ₀ hT hG0 hVO
  have hP2V : (fun x : ℝ² => Pj 2 (fun _ => V x)) =O[𝓝 0] fun x => G x ^ 2 := by
    have h := isBigO_multilin (Pj 2) (isBigO_diag (ι := Fin 2) hVO)
    rwa [Fintype.card_fin] at h
  have hN2 : (fun x : ℝ² => N (V x)) =O[𝓝 0] fun x => G x ^ 2 :=
    (((hR.congr_left fun x => by rw [hsum]).trans
      (Dynamics.isBigO_pow_of_tendsto hG0 (by norm_num : 2 ≤ 2 + 1))).add hP2V).congr_left
      fun x => sub_add_cancel _ _
  have hPe : ∀ e, P (p + e) - p = M e + N e := fun e => by simp only [hNdef, nonlin]; abel
  have hD : (fun x : ℝ² => pairProj V W (P (p + (V x + (fun _ => (0 : ℝⁿ)) x)) - p) -
      (fun _ => (0 : ℝⁿ)) (W (P (p + (V x + (fun _ => (0 : ℝⁿ)) x)) - p))) =O[𝓝 0]
        fun x => ‖x‖ ^ 2 := by
    refine (((pairProj V W).isBigO_comp _ _).trans hN2).congr_left fun x => ?_
    simp only [add_zero, sub_zero]
    rw [hPe, map_add, hMV, (pairProj_spec hWV).2, zero_add]
  obtain ⟨r, hrO, -, hLS, -⟩ := exists_reduced_map_of_candidate_pair_taylor (q := 2) hP hPp
    hMV hWM hWV hAn hAs hm hLm hρ₀ hTay (hasStrictFDerivAt_const (0 : ℝⁿ) (0 : ℝ²))
    rfl (fun _ => map_zero W) (by norm_num) hD
  have hcpx : ∀ {f : ℝ² → ℝ²} {k : ℕ}, f =O[𝓝 0] (fun x => ‖x‖ ^ k) →
      (fun x => Map.cplx (f x)) =O[𝓝 0] fun x => ‖x‖ ^ k := fun hf =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [one_mul, Map.norm_cplx])).trans hf
  have hWN : (fun x : ℝ² => W (N (V x)) - W (Pj 2 (fun _ => V x))) =O[𝓝 0]
      fun x => ‖x‖ ^ 3 :=
    ((W.isBigO_comp _ _).trans (hR.congr_left fun x => by rw [hsum])).congr_left
      fun x => by rw [map_sub]
  have hc : (fun x : ℝ² => Map.cplx (r x) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 3 := by
    refine ((hcpx hrO).add ((hcpx hWN).add hσ)).congr_left fun x => ?_
    have hWP : W (P (p + (V x + 0)) - p) = Map.rotCLM μ x + W (N (V x)) := by
      rw [add_zero, hPe, map_add, hWM, hWV]
    simp only [hWP, Map.cplx_sub, Map.cplx_add]
    ring
  obtain ⟨C, hC⟩ := hc.bound
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  have hun := Map.resonance13_unstable (F := r) (K := C) (ρ := ρ / 2) hμ h3 h1 (half_pos hρ)
    (fun x hx => by
      have := hball (show dist x 0 < ρ by rw [dist_zero_right]; linarith [half_lt_self hρ])
      rwa [norm_pow, norm_norm] at this) hb
  exact fun hP' => hun (hLS.mpr hP')


/-! ## Periodic orbits at the strong resonances -/

section Orbit

open Set Matrix Function
open FlowDerivative FlipOrbit PoincareSection AndronovWittCritical FoldReduction

variable {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

set_option maxHeartbeats 1000000 in
/-- **The splitting and the candidate read on `ℝⁿ`.** The data of `resonance14_of_jet` in the
coordinates `Fin n → ℝ` (`Mm V = V A`, `W Mm = A W`, `W V = I`, `Lm = Mm − V A W` Schur stable,
the expansion of order three, `H` with `W H(x, x) = 0` and `H(A x, A x) − Lm H(x, x) = Q Π₂(V x,
V x)`, and the planar jet `hσ`) give the same data for `euclidMap F` on `ℝⁿ`, with
`V_E = ε⁻¹ ∘ V`, `W_E = W ∘ ε`, `H_E = ε⁻¹ ∘ H` (`ε = EuclideanSpace.equiv`). -/
@[tmio T, powerlib_foundation] private theorem euclid_data {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) (hFp : F p = p)
    {μ : ℂ} {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (3 + 1))
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ)} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
      Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x))))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
      Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4) :
    ∃ (VE : ℝ² →L[ℝ] ℝⁿ) (WE : ℝⁿ →L[ℝ] ℝ²) (HE : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ)
      (PjE : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ) (m : ℕ) (ρ C' : ℝ), 0 < ρ ∧
      HasStrictFDerivAt (euclidMap F) (Linear.op Mm) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) ∧
      euclidMap F ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
        (EuclideanSpace.equiv (Fin n) ℝ).symm p ∧
      (∀ x, Linear.op Mm (VE x) = VE (Map.rotCLM μ x)) ∧
      (∀ e, WE (Linear.op Mm e) = Map.rotCLM μ (WE e)) ∧ (∀ x, WE (VE x) = x) ∧ 0 < m ∧
      ‖pairDeflate (Linear.op Mm) VE WE (Map.rotCLM μ) ^ m‖ < 1 ∧
      (∀ e, ‖e‖ ≤ ρ → ‖euclidMap F ((EuclideanSpace.equiv (Fin n) ℝ).symm p + e) -
        (EuclideanSpace.equiv (Fin n) ℝ).symm p - Linear.op Mm e -
        ∑ j ∈ Finset.Icc 2 3, PjE j (fun _ => e)‖ ≤ C' * ‖e‖ ^ 4) ∧
      (∀ x, WE (HE x x) = 0) ∧
      (∀ x, HE (Map.rotCLM μ x) (Map.rotCLM μ x) -
        pairDeflate (Linear.op Mm) VE WE (Map.rotCLM μ) (HE x x) =
          pairProj VE WE (PjE 2 (fun _ => VE x))) ∧
      (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + WE (PjE 2 (fun _ => VE x + HE x x) +
        PjE 3 (fun _ => VE x + HE x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
          (fun x => ‖x‖ ^ 4) ∧
      VE = (((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) ∧
      WE = W.comp ((EuclideanSpace.equiv (Fin n) ℝ : ℝⁿ →L[ℝ] (Fin n → ℝ))) ∧
      ∀ x y, HE x y = (EuclideanSpace.equiv (Fin n) ℝ).symm (H x y) := by
  obtain ⟨ρ, C', hρ, hP', hPp', hTay'⟩ :=
    NeimarkSackerReduction.euclidMap_expansion hF hFp hρ₀ hTay
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set A := Map.rotCLM μ with hA
  set VE : ℝ² →L[ℝ] ℝⁿ := εS.comp V with hVE
  set WE : ℝⁿ →L[ℝ] ℝ² := W.comp εL with hWE
  set HE : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ :=
    (ContinuousLinearMap.compL ℝ ℝ² (Fin n → ℝ) ℝⁿ εS).comp H with hHE
  set PjE := conjSeries ε.symm Pj with hPjE
  have hop : ∀ y, Linear.op Mm y = ε.symm (Mm *ᵥ ε y) := fun y => rfl
  have hVEa : ∀ x, VE x = ε.symm (V x) := fun x => rfl
  have hWEa : ∀ y, WE y = W (ε y) := fun y => rfl
  have hHEa : ∀ x y, HE x y = ε.symm (H x y) := fun x y => by simp [hHE, hεS]
  have hPjEa : ∀ j (z : Fin n → ℝ), PjE j (fun _ => ε.symm z) = ε.symm (Pj j (fun _ => z)) :=
    fun j z => by
      rw [hPjE, conjSeries_apply, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearEquiv.apply_symm_apply]
  have hMV' : ∀ x, Linear.op Mm (VE x) = VE (A x) := fun x => by
    rw [hop, hVEa, ContinuousLinearEquiv.apply_symm_apply, hMV]; rfl
  have hWM' : ∀ e, WE (Linear.op Mm e) = A (WE e) := fun e => by
    rw [hWEa, hop, ContinuousLinearEquiv.apply_symm_apply, hWM]; rfl
  have hWV' : ∀ x, WE (VE x) = x := fun x => by
    rw [hWEa, hVEa, ContinuousLinearEquiv.apply_symm_apply, hWV]
  have hLop : Linear.op Lm = NeimarkSackerReduction.pairDeflate (Linear.op Mm) VE WE A := by
    ext1 y
    rw [NeimarkSackerReduction.pairDeflate_apply, hop, hVEa, hWEa]
    show ε.symm (Lm *ᵥ ε y) = _
    rw [hL, map_sub]
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hLop] at hLm
  have hWH' : ∀ x, WE (HE x x) = 0 := fun x => by
    rw [hWEa, hHEa, ContinuousLinearEquiv.apply_symm_apply, hWH]
  have hH' : ∀ x, HE (A x) (A x) - NeimarkSackerReduction.pairDeflate (Linear.op Mm) VE WE A
      (HE x x) = NeimarkSackerReduction.pairProj VE WE (PjE 2 (fun _ => VE x)) := fun x => by
    rw [← hLop, NeimarkSackerReduction.pairProj_apply, hHEa, hHEa]
    show ε.symm (H (A x) (A x)) - ε.symm (Lm *ᵥ ε (ε.symm (H x x))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ← map_sub, hH x, hVEa, hPjEa, hWEa, hVEa,
      ContinuousLinearEquiv.apply_symm_apply, map_sub]
  have hσ' : (fun x : ℝ² => Map.cplx (A x + WE (PjE 2 (fun _ => VE x + HE x x) +
      PjE 3 (fun _ => VE x + HE x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 4 := by
    refine hσ.congr_left fun x => ?_
    have e1 : VE x + HE x x = ε.symm (V x + H x x) := by rw [hVEa, hHEa, map_add]
    rw [e1, hPjEa, hPjEa, ← map_add, hWEa, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨VE, WE, HE, PjE, m, ρ, C', hρ, hP', hPp', hMV', hWM', hWV', hm, hLm, hTay', hWH', hH',
    hσ', hVE, hWE, hHEa⟩

/-- **A rate of `euclidMap F` read for `F`.** If the iterates of `FlipOrbit.euclidMap F` (the map
`F` of `Fin n → ℝ` read on `ℝⁿ`) satisfy `‖Pᵏ(p + e) − p‖^q (1 + A k ‖e‖^q) ≤ B ‖e‖^q` near the
fixed point `ε⁻¹ p`, then the iterates of `F` satisfy the same bound near `p`, with other
constants (the two norms are equivalent; `FlipOrbit.iterate_euclidMap`). -/
@[tmio T, powerlib_foundation] theorem rate_of_euclidMap {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {q : ℕ}
    (h : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
      ‖(euclidMap F)^[k] ((EuclideanSpace.equiv (Fin n) ℝ).symm p + e) -
          (EuclideanSpace.equiv (Fin n) ℝ).symm p‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q) :
    ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
      ‖F^[k] (p + e) - p‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q := by
  obtain ⟨δ, hδ, A, hA, B, hB, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set a := ‖εL‖ + 1 with ha
  set b := ‖εS‖ + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hεa : ∀ z : ℝⁿ, ‖ε z‖ ≤ a * ‖z‖ := fun z =>
    (εL.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨δ / b, div_pos hδ hb0, A / a ^ q, div_pos hA (pow_pos ha0 q), a ^ q * B * b ^ q,
    by positivity, fun e he k => ?_⟩
  set E := ε.symm e with hE
  have hEδ : ‖E‖ < δ := by
    have := hεb e
    rw [lt_div_iff₀ hb0] at he
    linarith [mul_comm b ‖e‖]
  have hit : F^[k] (p + e) - p = ε ((euclidMap F)^[k] (ε.symm p + E) - ε.symm p) := by
    rw [iterate_euclidMap, hE, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  set X := (euclidMap F)^[k] (ε.symm p + E) - ε.symm p with hX
  have hD : ‖F^[k] (p + e) - p‖ ^ q ≤ a ^ q * ‖X‖ ^ q := by
    rw [hit, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεa X) q
  have he' : ‖e‖ ^ q ≤ a ^ q * ‖E‖ ^ q := by
    have : ‖e‖ = ‖ε E‖ := by rw [hE, ContinuousLinearEquiv.apply_symm_apply]
    rw [this, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεa E) q
  have hE' : ‖E‖ ^ q ≤ b ^ q * ‖e‖ ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεb e) q
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfac : 1 + A / a ^ q * k * ‖e‖ ^ q ≤ 1 + A * k * ‖E‖ ^ q := by
    have h1 : A / a ^ q * ‖e‖ ^ q ≤ A * ‖E‖ ^ q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos ha0 q)]
      nlinarith [mul_le_mul_of_nonneg_left he' hA.le]
    nlinarith [mul_le_mul_of_nonneg_right h1 hk0]
  have hr' := hr E hEδ k
  calc ‖F^[k] (p + e) - p‖ ^ q * (1 + A / a ^ q * k * ‖e‖ ^ q)
      ≤ a ^ q * ‖X‖ ^ q * (1 + A * k * ‖E‖ ^ q) :=
        mul_le_mul hD hfac (by positivity) (by positivity)
    _ = a ^ q * (‖X‖ ^ q * (1 + A * k * ‖E‖ ^ q)) := by ring
    _ ≤ a ^ q * (B * ‖E‖ ^ q) := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ ≤ a ^ q * (B * (b ^ q * ‖e‖ ^ q)) := by gcongr
    _ = a ^ q * B * b ^ q * ‖e‖ ^ q := by ring

local notation "εE" => EuclideanSpace.equiv (Fin n) ℝ

/-- **An invariant surface of `euclidMap F` read for `F`.** If the surface
`x ↦ ε⁻¹ p + ε⁻¹ V x + y(x)` of `FlipOrbit.euclidMap F` (`ε = EuclideanSpace.equiv`) is close to
`ε⁻¹ ∘ φ` and invariant near `ε⁻¹ p` (`P(ε⁻¹ p + ε⁻¹ V x + y x) = ε⁻¹ p + ε⁻¹ V w + y w`,
`w = W(ε(P(…) − ε⁻¹ p))`), then `ε ∘ y` is as close to `φ` and the surface
`x ↦ p + V x + ε(y x)` of `F` on `Fin n → ℝ` is invariant near `p` in the same sense. -/
@[tmio T, powerlib_foundation] theorem surface_of_euclidMap {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    {φ : ℝ² → Fin n → ℝ} {N : ℕ} {y : ℝ² → ℝⁿ}
    (hy : (fun x => y x - (εE).symm (φ x)) =O[𝓝 0] fun x => ‖x‖ ^ N)
    (hinv : ∃ ρ > 0, ∀ x, ‖(εE).symm (V x) + y x‖ < ρ →
      euclidMap F ((εE).symm p + ((εE).symm (V x) + y x)) = (εE).symm p +
        ((εE).symm (V (W (εE (euclidMap F ((εE).symm p + ((εE).symm (V x) + y x)) -
          (εE).symm p)))) +
        y (W (εE (euclidMap F ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p))))) :
    (fun x => εE (y x) - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧
      ∃ ρ > 0, ∀ x, ‖V x + εE (y x)‖ < ρ →
        F (p + (V x + εE (y x))) = p + (V (W (F (p + (V x + εE (y x))) - p)) +
          εE (y (W (F (p + (V x + εE (y x))) - p)))) := by
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  obtain ⟨ρ, hρ, hcj⟩ := hinv
  set b := ‖εS‖ + 1 with hb
  have hb0 : 0 < b := by positivity
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨((εL.isBigO_comp _ _).trans hy).congr_left fun x => ?_, ρ / b, div_pos hρ hb0,
    fun x hx => ?_⟩
  · show ε (y x - ε.symm (φ x)) = ε (y x) - φ x
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  · set z := V x + ε (y x) with hzdef
    have hz : ε.symm z = ε.symm (V x) + y x := by
      rw [hzdef, map_add, ContinuousLinearEquiv.symm_apply_apply]
    have hxρ : ‖ε.symm (V x) + y x‖ < ρ := by
      rw [← hz]
      calc ‖ε.symm z‖ ≤ b * ‖z‖ := hεb z
        _ < b * (ρ / b) := mul_lt_mul_of_pos_left hx hb0
        _ = ρ := by field_simp
    have hE : euclidMap F (ε.symm p + (ε.symm (V x) + y x)) = ε.symm (F (p + z)) := by
      rw [← hz, ← map_add]
      show ε.symm (F (ε (ε.symm (p + z)))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have h := hcj x hxρ
    have hw : ε (ε.symm (F (p + z)) - ε.symm p) = F (p + z) - p := by
      rw [← map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rw [hE, hw] at h
    have h' := congrArg ε h
    rwa [ContinuousLinearEquiv.apply_symm_apply, map_add, map_add,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h'

/-- **A lower rate along a surface of `euclidMap F` read for `F`.** If the returns of
`FlipOrbit.euclidMap F` from the surface `x ↦ ε⁻¹ p + ε⁻¹ V x + y(x)` satisfy
`‖ε⁻¹ V x + y x‖^q ≤ B ‖Pᵏ(ε⁻¹ p + ε⁻¹ V x + y x) − ε⁻¹ p‖^q (1 + B k ‖ε⁻¹ V x + y x‖^q)` for
`‖x‖ < δ` with `Q x`, then the iterates of `F` from `x ↦ p + V x + ε(y x)` satisfy the same bound
for `‖x‖ < δ` with `Q x`, with another constant (the two norms are equivalent). -/
@[tmio T, powerlib_foundation] theorem lower_rate_of_euclidMap {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {V : ℝ² →L[ℝ] (Fin n → ℝ)} {y : ℝ² → ℝⁿ} {q : ℕ} {Q : ℝ² → Prop}
    (h : ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → Q x → ∀ k : ℕ,
      ‖(εE).symm (V x) + y x‖ ^ q ≤
        B * ‖(euclidMap F)^[k] ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p‖ ^ q *
          (1 + B * k * ‖(εE).symm (V x) + y x‖ ^ q)) :
    ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → Q x → ∀ k : ℕ,
      ‖V x + εE (y x)‖ ^ q ≤
        B * ‖F^[k] (p + (V x + εE (y x))) - p‖ ^ q * (1 + B * k * ‖V x + εE (y x)‖ ^ q) := by
  obtain ⟨δ, hδ, B, hB, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set a := ‖εL‖ + 1 with ha
  set b := ‖εS‖ + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hεa : ∀ z : ℝⁿ, ‖ε z‖ ≤ a * ‖z‖ := fun z =>
    (εL.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set B' := max (a ^ q * B * b ^ q) (B * b ^ q) with hB'
  have hbq : 0 < b ^ q := pow_pos hb0 q
  refine ⟨δ, hδ, B', lt_max_of_lt_right (mul_pos hB hbq), fun x hx hQ k => ?_⟩
  set z := V x + ε (y x) with hzdef
  have hz : ε.symm z = ε.symm (V x) + y x := by
    rw [hzdef, map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hit : (euclidMap F)^[k] (ε.symm p + ε.symm z) - ε.symm p = ε.symm (F^[k] (p + z) - p) := by
    rw [iterate_euclidMap, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub]
  have hr' := hr x hx hQ k
  rw [← hz, hit] at hr'
  have hzZ : ‖z‖ ≤ a * ‖ε.symm z‖ := by
    have := hεa (ε.symm z); rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  have h1 : ‖z‖ ^ q ≤ a ^ q * ‖ε.symm z‖ ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzZ q
  have h2 : ‖ε.symm (F^[k] (p + z) - p)‖ ^ q ≤ b ^ q * ‖F^[k] (p + z) - p‖ ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεb _) q
  have h3 : ‖ε.symm z‖ ^ q ≤ b ^ q * ‖z‖ ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεb _) q
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc ‖z‖ ^ q ≤ a ^ q * ‖ε.symm z‖ ^ q := h1
    _ ≤ a ^ q * (B * ‖ε.symm (F^[k] (p + z) - p)‖ ^ q * (1 + B * k * ‖ε.symm z‖ ^ q)) :=
        mul_le_mul_of_nonneg_left hr' (by positivity)
    _ ≤ a ^ q * (B * (b ^ q * ‖F^[k] (p + z) - p‖ ^ q) * (1 + B * k * (b ^ q * ‖z‖ ^ q))) := by
        gcongr
    _ = (a ^ q * B * b ^ q) * ‖F^[k] (p + z) - p‖ ^ q * (1 + (B * b ^ q) * k * ‖z‖ ^ q) := by
        ring
    _ ≤ B' * ‖F^[k] (p + z) - p‖ ^ q * (1 + B' * k * ‖z‖ ^ q) := by
        have e1 : a ^ q * B * b ^ q ≤ B' := le_max_left _ _
        have e2 : B * b ^ q ≤ B' := le_max_right _ _
        gcongr

/-- **An upper rate along a surface of `euclidMap F`, for the orbits that keep a condition, read
for `F`.** If the returns of `FlipOrbit.euclidMap F` from the surface
`x ↦ ε⁻¹ p + ε⁻¹ V x + y(x)` (`ε = EuclideanSpace.equiv`) satisfy
`‖Pᵏ(ε⁻¹ p + ε⁻¹ V x + y x) − ε⁻¹ p‖^q (1 + A k ‖ε⁻¹ V x + y x‖^q) ≤ B ‖ε⁻¹ V x + y x‖^q` for
`‖x‖ < δ` whenever `Q (W (ε (Pʲ(…) − ε⁻¹ p)))` for every `j`, then the iterates of `F` from
`x ↦ p + V x + ε(y x)` satisfy the same bound for `‖x‖ < δ` whenever
`Q (W (Fʲ(p + V x + ε(y x)) − p))` for every `j`, with other constants (the two norms are
equivalent; the orbits correspond by `FlipOrbit.iterate_euclidMap`, so the conditions agree). -/
@[tmio T, powerlib_foundation] theorem upper_rate_of_euclidMap {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²} {y : ℝ² → ℝⁿ}
    {q : ℕ} {Q : ℝ² → Prop}
    (h : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
      (∀ j : ℕ, Q (W (εE ((euclidMap F)^[j] ((εE).symm p + ((εE).symm (V x) + y x)) -
        (εE).symm p)))) → ∀ k : ℕ,
      ‖(euclidMap F)^[k] ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p‖ ^ q *
        (1 + A * k * ‖(εE).symm (V x) + y x‖ ^ q) ≤ B * ‖(εE).symm (V x) + y x‖ ^ q) :
    ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
      (∀ j : ℕ, Q (W (F^[j] (p + (V x + εE (y x))) - p))) → ∀ k : ℕ,
      ‖F^[k] (p + (V x + εE (y x))) - p‖ ^ q * (1 + A * k * ‖V x + εE (y x)‖ ^ q) ≤
        B * ‖V x + εE (y x)‖ ^ q := by
  obtain ⟨δ, hδ, A, hA, B, hB, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set a := ‖εL‖ + 1 with ha
  set b := ‖εS‖ + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hεa : ∀ z : ℝⁿ, ‖ε z‖ ≤ a * ‖z‖ := fun z =>
    (εL.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨δ, hδ, A / a ^ q, div_pos hA (pow_pos ha0 q), a ^ q * B * b ^ q, by positivity,
    fun x hx hQ k => ?_⟩
  set z := V x + ε (y x) with hzdef
  have hz : ε.symm z = ε.symm (V x) + y x := by
    rw [hzdef, map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hit : ∀ k, (euclidMap F)^[k] (ε.symm p + ε.symm z) - ε.symm p =
      ε.symm (F^[k] (p + z) - p) := fun k => by
    rw [iterate_euclidMap, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub]
  have hQ' : ∀ j : ℕ, Q (W (ε ((euclidMap F)^[j] (ε.symm p + (ε.symm (V x) + y x)) -
      ε.symm p))) := fun j => by
    rw [← hz, hit, ContinuousLinearEquiv.apply_symm_apply]; exact hQ j
  have hr' := hr x hx hQ' k
  rw [← hz, hit] at hr'
  set X := ε.symm (F^[k] (p + z) - p) with hX
  set Z := ε.symm z with hZ
  have hD : ‖F^[k] (p + z) - p‖ ^ q ≤ a ^ q * ‖X‖ ^ q := by
    have : ‖F^[k] (p + z) - p‖ ≤ a * ‖X‖ := by
      have := hεa X; rwa [hX, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) this q
  have hz' : ‖z‖ ^ q ≤ a ^ q * ‖Z‖ ^ q := by
    have : ‖z‖ ≤ a * ‖Z‖ := by
      have := hεa Z; rwa [hZ, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) this q
  have hZ' : ‖Z‖ ^ q ≤ b ^ q * ‖z‖ ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεb z) q
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfac : 1 + A / a ^ q * k * ‖z‖ ^ q ≤ 1 + A * k * ‖Z‖ ^ q := by
    have h1 : A / a ^ q * ‖z‖ ^ q ≤ A * ‖Z‖ ^ q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos ha0 q)]
      nlinarith [mul_le_mul_of_nonneg_left hz' hA.le]
    nlinarith [mul_le_mul_of_nonneg_right h1 hk0]
  calc ‖F^[k] (p + z) - p‖ ^ q * (1 + A / a ^ q * k * ‖z‖ ^ q)
      ≤ a ^ q * ‖X‖ ^ q * (1 + A * k * ‖Z‖ ^ q) :=
        mul_le_mul hD hfac (by positivity) (by positivity)
    _ = a ^ q * (‖X‖ ^ q * (1 + A * k * ‖Z‖ ^ q)) := by ring
    _ ≤ a ^ q * (B * ‖Z‖ ^ q) := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ ≤ a ^ q * (B * (b ^ q * ‖z‖ ^ q)) := by gcongr
    _ = a ^ q * B * b ^ q * ‖z‖ ^ q := by ring

/-- **A dichotomy along a surface of `euclidMap F` read for `F`.** If every start
`ε⁻¹ p + ε⁻¹ V x + y(x)`, `‖x‖ < δ`, of `FlipOrbit.euclidMap F` (`ε = EuclideanSpace.equiv`)
either keeps a condition, `Q (W (ε (Pʲ(…) − ε⁻¹ p)))` for every `j`, or keeps the lower rate
`a ≤ k ‖Pᵏ(…) − ε⁻¹ p‖^q` for all large `k` (`a > 0` the same for every start), then every start
`p + V x + ε(y x)`, `‖x‖ < δ`, of `F` keeps `Q (W (Fʲ(p + V x + ε(y x)) − p))` for every `j` or
has `a' ≤ k ‖Fᵏ(…) − p‖^q` for all large `k`, `a' = a/(‖ε⁻¹‖ + 1)^q` (the orbits correspond by
`FlipOrbit.iterate_euclidMap`, the norms are equivalent). -/
@[tmio T, powerlib_foundation] theorem surface_dichotomy_of_euclidMap
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {V : ℝ² →L[ℝ] (Fin n → ℝ)}
    {W : (Fin n → ℝ) →L[ℝ] ℝ²} {y : ℝ² → ℝⁿ} {q : ℕ} {Q : ℝ² → Prop}
    (h : ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
      (∀ j : ℕ, Q (W (εE ((euclidMap F)^[j] ((εE).symm p + ((εE).symm (V x) + y x)) -
        (εE).symm p)))) ∨
      ∀ᶠ k : ℕ in atTop,
        a ≤ k * ‖(euclidMap F)^[k] ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p‖ ^ q) :
    ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
      (∀ j : ℕ, Q (W (F^[j] (p + (V x + εE (y x))) - p))) ∨
      ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] (p + (V x + εE (y x))) - p‖ ^ q := by
  obtain ⟨δ, hδ, a, ha, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set b := ‖εS‖ + 1 with hb
  have hb0 : 0 < b := by positivity
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨δ, hδ, a / b ^ q, div_pos ha (pow_pos hb0 q), fun x hx => ?_⟩
  set z := V x + ε (y x) with hzdef
  have hz : ε.symm z = ε.symm (V x) + y x := by
    rw [hzdef, map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hit : ∀ k, (euclidMap F)^[k] (ε.symm p + ε.symm z) - ε.symm p =
      ε.symm (F^[k] (p + z) - p) := fun k => by
    rw [iterate_euclidMap, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub]
  rcases hr x hx with hQ | hl
  · left
    intro j
    have := hQ j
    rwa [← hz, hit, ContinuousLinearEquiv.apply_symm_apply] at this
  · right
    refine hl.mono fun k hk => ?_
    rw [← hz, hit] at hk
    rw [div_le_iff₀ (pow_pos hb0 q)]
    have h1 : ‖ε.symm (F^[k] (p + z) - p)‖ ^ q ≤ b ^ q * ‖F^[k] (p + z) - p‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεb _) q
    calc a ≤ k * ‖ε.symm (F^[k] (p + z) - p)‖ ^ q := hk
      _ ≤ k * (b ^ q * ‖F^[k] (p + z) - p‖ ^ q) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = k * ‖F^[k] (p + z) - p‖ ^ q * b ^ q := by ring

/-- **An exact-rate characterization along a surface of `euclidMap F` read for `F`.** Let `R` be
any condition on the sequence of centre coordinates of an orbit. If for every start
`ε⁻¹ p + ε⁻¹ V x + y(x)`, `‖x‖ < δ`, of `FlipOrbit.euclidMap F` (`ε = EuclideanSpace.equiv`)
the condition `R (j ↦ W (ε (Pʲ(…) − ε⁻¹ p)))` holds exactly when there is no `a' > 0` with
`a' ≤ k ‖Pᵏ(…) − ε⁻¹ p‖^q` for all large `k`, implies `k ‖Pᵏ(…) − ε⁻¹ p‖^{q'} ≤ b` for every `k`,
and its failure gives `a ≤ k ‖Pᵏ(…) − ε⁻¹ p‖^q` for all large `k` (`a > 0`, `b` uniform on the
ball), then the same holds for `F` from `p + V x + ε(y x)` with the condition
`R (j ↦ W (Fʲ(…) − p))` and other uniform constants (the orbits correspond by
`FlipOrbit.iterate_euclidMap`, so the centre coordinates agree; the norms are equivalent, so the
bounds transfer with the constants multiplied by powers of `‖ε‖ + 1`, `‖ε⁻¹‖ + 1`). -/
@[tmio T, powerlib_foundation] theorem surface_char_of_euclidMap
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {V : ℝ² →L[ℝ] (Fin n → ℝ)}
    {W : (Fin n → ℝ) →L[ℝ] ℝ²} {y : ℝ² → ℝⁿ} {q q' : ℕ} {R : (ℕ → ℝ²) → Prop}
    (h : ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ², ‖x‖ < δ →
      (R (fun j => W (εE ((euclidMap F)^[j] ((εE).symm p + ((εE).symm (V x) + y x)) -
          (εE).symm p))) ↔
        ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop, a' ≤ k *
          ‖(euclidMap F)^[k] ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p‖ ^ q) ∧
      (R (fun j => W (εE ((euclidMap F)^[j] ((εE).symm p + ((εE).symm (V x) + y x)) -
          (εE).symm p))) → ∀ k : ℕ, k *
          ‖(euclidMap F)^[k] ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p‖ ^ q' ≤ b) ∧
      (¬ R (fun j => W (εE ((euclidMap F)^[j] ((εE).symm p + ((εE).symm (V x) + y x)) -
          (εE).symm p))) → ∀ᶠ k : ℕ in atTop, a ≤ k *
          ‖(euclidMap F)^[k] ((εE).symm p + ((εE).symm (V x) + y x)) - (εE).symm p‖ ^ q)) :
    ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ², ‖x‖ < δ →
      (R (fun j => W (F^[j] (p + (V x + εE (y x))) - p)) ↔
        ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop, a' ≤ k * ‖F^[k] (p + (V x + εE (y x))) - p‖ ^ q) ∧
      (R (fun j => W (F^[j] (p + (V x + εE (y x))) - p)) →
        ∀ k : ℕ, k * ‖F^[k] (p + (V x + εE (y x))) - p‖ ^ q' ≤ b) ∧
      (¬ R (fun j => W (F^[j] (p + (V x + εE (y x))) - p)) →
        ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] (p + (V x + εE (y x))) - p‖ ^ q) := by
  obtain ⟨δ, hδ, a₀, ha₀, b₀, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set a := ‖εL‖ + 1 with ha
  set b := ‖εS‖ + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hεa : ∀ z : ℝⁿ, ‖ε z‖ ≤ a * ‖z‖ := fun z =>
    (εL.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  -- an eventual lower rate transfers along `‖u‖ ≤ c ‖v‖`
  have hlo : ∀ {u v : ℕ → ℝ} {c : ℝ}, 0 < c → (∀ k, 0 ≤ u k) → (∀ k, u k ≤ c * v k) →
      ∀ {m : ℕ}, (∃ a > 0, ∀ᶠ k : ℕ in atTop, a ≤ k * u k ^ m) →
        ∃ a > 0, ∀ᶠ k : ℕ in atTop, a ≤ k * v k ^ m := by
    intro u v c hc hu huv m ⟨a', ha', hl⟩
    refine ⟨a' / c ^ m, div_pos ha' (pow_pos hc m), hl.mono fun k hk => ?_⟩
    rw [div_le_iff₀ (pow_pos hc m)]
    have h1 : u k ^ m ≤ c ^ m * v k ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (hu k) (huv k) m
    calc a' ≤ k * u k ^ m := hk
      _ ≤ k * (c ^ m * v k ^ m) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = k * v k ^ m * c ^ m := by ring
  refine ⟨δ, hδ, a₀ / b ^ q, div_pos ha₀ (pow_pos hb0 q), a ^ q' * b₀, fun x hx => ?_⟩
  set z := V x + ε (y x) with hzdef
  have hz : ε.symm z = ε.symm (V x) + y x := by
    rw [hzdef, map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hit : ∀ k, (euclidMap F)^[k] (ε.symm p + ε.symm z) - ε.symm p =
      ε.symm (F^[k] (p + z) - p) := fun k => by
    rw [iterate_euclidMap, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub]
  have hW : (fun j => W (ε ((euclidMap F)^[j] (ε.symm p + (ε.symm (V x) + y x)) -
      ε.symm p))) = fun j => W (F^[j] (p + z) - p) := funext fun j => by
    rw [← hz, hit, ContinuousLinearEquiv.apply_symm_apply]
  have hXa : ∀ k, ‖F^[k] (p + z) - p‖ ≤ a * ‖ε.symm (F^[k] (p + z) - p)‖ := fun k => by
    have := hεa (ε.symm (F^[k] (p + z) - p))
    rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  obtain ⟨hiff, hup, hslow⟩ := hr x hx
  rw [hW, ← hz] at hiff hup hslow
  simp only [hit] at hiff hup hslow
  refine ⟨hiff.trans (not_congr ⟨fun h => hlo hb0 (fun _ => norm_nonneg _) (fun k => hεb _) h,
    fun h => hlo ha0 (fun _ => norm_nonneg _) hXa h⟩), fun hR k => ?_, fun hR =>
      (hslow hR).mono fun k hk => ?_⟩
  swap
  · rw [div_le_iff₀ (pow_pos hb0 q)]
    have h1 : ‖ε.symm (F^[k] (p + z) - p)‖ ^ q ≤ b ^ q * ‖F^[k] (p + z) - p‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hεb _) q
    calc a₀ ≤ k * ‖ε.symm (F^[k] (p + z) - p)‖ ^ q := hk
      _ ≤ k * (b ^ q * ‖F^[k] (p + z) - p‖ ^ q) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = k * ‖F^[k] (p + z) - p‖ ^ q * b ^ q := by ring
  have hk := hup hR k
  have h1 : ‖F^[k] (p + z) - p‖ ^ q' ≤ a ^ q' * ‖ε.symm (F^[k] (p + z) - p)‖ ^ q' := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hXa k) q'
  calc (k : ℝ) * ‖F^[k] (p + z) - p‖ ^ q' ≤
        k * (a ^ q' * ‖ε.symm (F^[k] (p + z) - p)‖ ^ q') :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
    _ = a ^ q' * (k * ‖ε.symm (F^[k] (p + z) - p)‖ ^ q') := by ring
    _ ≤ a ^ q' * b₀ := mul_le_mul_of_nonneg_left hk (by positivity)

/-- **The shadowing of the asymptotic phase of `euclidMap F` read for `F`.** If every start
`ε⁻¹ p + e`, `‖e‖ < δ`, of `FlipOrbit.euclidMap F` (`ε = EuclideanSpace.equiv`) is shadowed by
the start `ε⁻¹ p + ε⁻¹ V(ψ e) + y(ψ e)` of a surface, `‖Pᵏ(ε⁻¹ p + e) − Pᵏ(…)‖ ≤ C ϑᵏ ‖e‖`, with
`‖ψ e‖ ≤ C ‖e‖`, then every start `p + e` of `F` on `Fin n → ℝ`, `‖e‖ < δ'`, is shadowed by
`p + V(ψ(ε⁻¹ e)) + ε(y(ψ(ε⁻¹ e)))`, with another constant `C'` and the same `ϑ` (the orbits
correspond by `FlipOrbit.iterate_euclidMap`, the norms are equivalent). -/
@[tmio T, powerlib_foundation] theorem shadow_of_euclidMap {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {V : ℝ² →L[ℝ] (Fin n → ℝ)} {y : ℝ² → ℝⁿ} {ψ : ℝⁿ → ℝ²} {C ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ)
    (h : ∃ δ > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ‖ψ e‖ ≤ C * ‖e‖ ∧ ∀ k : ℕ,
      ‖(euclidMap F)^[k] ((εE).symm p + e) -
        (euclidMap F)^[k] ((εE).symm p + ((εE).symm (V (ψ e)) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) :
    ∃ δ > 0, ∃ C' : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ → ‖ψ ((εE).symm e)‖ ≤ C' * ‖e‖ ∧ ∀ k : ℕ,
      ‖F^[k] (p + e) - F^[k] (p + (V (ψ ((εE).symm e)) + εE (y (ψ ((εE).symm e)))))‖ ≤
        C' * ϑ ^ k * ‖e‖ := by
  obtain ⟨δ, hδ, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set a := ‖εL‖ + 1 with ha
  set b := ‖εS‖ + 1 with hb
  have ha1 : 1 ≤ a := by linarith [norm_nonneg εL]
  have hb0 : 0 < b := by positivity
  have hεa : ∀ z : ℝⁿ, ‖ε z‖ ≤ a * ‖z‖ := fun z =>
    (εL.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hit : ∀ k (z : Fin n → ℝ), (euclidMap F)^[k] (ε.symm p + ε.symm z) =
      ε.symm (F^[k] (p + z)) := fun k z => by
    rw [iterate_euclidMap, ← map_add, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨δ / b, div_pos hδ hb0, a * |C| * b, fun e he => ?_⟩
  have hEδ : ‖ε.symm e‖ < δ := by
    have := hεb e
    rw [lt_div_iff₀ hb0] at he
    linarith [mul_comm b ‖e‖]
  obtain ⟨hψ, hsh⟩ := hr (ε.symm e) hEδ
  have hCb : |C| * ‖ε.symm e‖ ≤ |C| * (b * ‖e‖) :=
    mul_le_mul_of_nonneg_left (hεb e) (abs_nonneg C)
  refine ⟨?_, fun k => ?_⟩
  · calc ‖ψ (ε.symm e)‖ ≤ C * ‖ε.symm e‖ := hψ
      _ ≤ |C| * ‖ε.symm e‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * (b * ‖e‖) := hCb
      _ = 1 * |C| * b * ‖e‖ := by ring
      _ ≤ a * |C| * b * ‖e‖ := by gcongr
  · set x := ψ (ε.symm e) with hx
    have hz : ε.symm (V x) + y x = ε.symm (V x + ε (y x)) := by
      rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
    have h2 := hsh k
    rw [hz, hit, hit, ← map_sub] at h2
    have hϑk : 0 ≤ ϑ ^ k := pow_nonneg hϑ0 k
    calc ‖F^[k] (p + e) - F^[k] (p + (V x + ε (y x)))‖ =
        ‖ε (ε.symm (F^[k] (p + e) - F^[k] (p + (V x + ε (y x)))))‖ := by
          rw [ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ a * ‖ε.symm (F^[k] (p + e) - F^[k] (p + (V x + ε (y x))))‖ := hεa _
      _ ≤ a * (C * ϑ ^ k * ‖ε.symm e‖) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ a * (|C| * ϑ ^ k * (b * ‖e‖)) := by
          gcongr
          · exact le_abs_self C
          · exact hεb e
      _ = a * |C| * b * ϑ ^ k * ‖e‖ := by ring

/-- **The dichotomy of the asymptotic phase of `euclidMap F` read for `F`.** If every start
`ε⁻¹ p + e`, `‖e‖ < δ`, of `FlipOrbit.euclidMap F` (`ε = EuclideanSpace.equiv`) either converges
geometrically, `‖Pᵏ(ε⁻¹ p + e) − ε⁻¹ p‖ ≤ C ϑᵏ ‖e‖`, or keeps the lower rate
`a ≤ k ‖Pᵏ(ε⁻¹ p + e) − ε⁻¹ p‖^q` for all large `k` (`a > 0` the same for every start), then the
same holds for the iterates of `F` from `p + e` on `Fin n → ℝ`, with other `δ`, `C` and `a` (again
uniform) and the same `ϑ` (the two norms are equivalent; `FlipOrbit.iterate_euclidMap`). -/
@[tmio T, powerlib_foundation] theorem dichotomy_of_euclidMap {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {q : ℕ}
    (h : ∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
      (∀ k : ℕ, ‖(euclidMap F)^[k] ((εE).symm p + e) - (εE).symm p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
        ∀ᶠ k : ℕ in atTop,
          a ≤ k * ‖(euclidMap F)^[k] ((εE).symm p + e) - (εE).symm p‖ ^ q) :
    ∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
      (∀ k : ℕ, ‖F^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
        ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] (p + e) - p‖ ^ q := by
  obtain ⟨δ, hδ, C, ϑ, hϑ0, hϑ1, c, hc, hr⟩ := h
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set a := ‖εL‖ + 1 with ha
  set b := ‖εS‖ + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hεa : ∀ z : ℝⁿ, ‖ε z‖ ≤ a * ‖z‖ := fun z =>
    (εL.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hεb : ∀ v : Fin n → ℝ, ‖ε.symm v‖ ≤ b * ‖v‖ := fun v =>
    (εS.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨δ / b, div_pos hδ hb0, a * |C| * b, ϑ, hϑ0, hϑ1, c / b ^ q, div_pos hc (pow_pos hb0 q),
    fun e he => ?_⟩
  set E := ε.symm e with hE
  have hEδ : ‖E‖ < δ := by
    have := hεb e
    rw [lt_div_iff₀ hb0] at he
    linarith [mul_comm b ‖e‖]
  have hit : ∀ k, F^[k] (p + e) - p = ε ((euclidMap F)^[k] (ε.symm p + E) - ε.symm p) :=
    fun k => by
    rw [iterate_euclidMap, hE, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hXa : ∀ k, ‖F^[k] (p + e) - p‖ ≤ a * ‖(euclidMap F)^[k] (ε.symm p + E) - ε.symm p‖ :=
    fun k => by rw [hit]; exact hεa _
  have hXb : ∀ k, ‖(euclidMap F)^[k] (ε.symm p + E) - ε.symm p‖ ≤ b * ‖F^[k] (p + e) - p‖ :=
    fun k => by
    have := hεb (F^[k] (p + e) - p)
    rw [hit, ContinuousLinearEquiv.symm_apply_apply] at this
    rw [hit]; exact this
  rcases hr E hEδ with h | h
  · left
    intro k
    have hϑk : 0 ≤ ϑ ^ k := pow_nonneg hϑ0 k
    calc ‖F^[k] (p + e) - p‖ ≤ a * ‖(euclidMap F)^[k] (ε.symm p + E) - ε.symm p‖ := hXa k
      _ ≤ a * (C * ϑ ^ k * ‖E‖) := mul_le_mul_of_nonneg_left (h k) ha0.le
      _ ≤ a * (|C| * ϑ ^ k * (b * ‖e‖)) := by
          gcongr
          · exact le_abs_self C
          · exact hεb e
      _ = a * |C| * b * ϑ ^ k * ‖e‖ := by ring
  · right
    refine h.mono fun k hk => ?_
    rw [div_le_iff₀ (pow_pos hb0 q)]
    have h1 : ‖(euclidMap F)^[k] (ε.symm p + E) - ε.symm p‖ ^ q ≤
        b ^ q * ‖F^[k] (p + e) - p‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hXb k) q
    calc c ≤ k * ‖(euclidMap F)^[k] (ε.symm p + E) - ε.symm p‖ ^ q := hk
      _ ≤ k * (b ^ q * ‖F^[k] (p + e) - p‖ ^ q) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = k * ‖F^[k] (p + e) - p‖ ^ q * b ^ q := by ring

/-- An eventual lower rate from a uniform bound: `Z ≤ B' u_k (1 + B' k Z)` for every `k`
(`Z > 0`) gives `1/(2B'²) ≤ k u_k` for all large `k`. -/
@[tmio T, powerlib_foundation] private theorem lower_of_bound {u : ℕ → ℝ} {Z B' : ℝ}
    (hZ : 0 < Z) (hB' : 0 < B') (hu : ∀ k, 0 ≤ u k)
    (hlo : ∀ k : ℕ, Z ≤ B' * u k * (1 + B' * k * Z)) :
    ∀ᶠ k : ℕ in atTop, 1 / (2 * B' ^ 2) ≤ k * u k := by
  filter_upwards [eventually_ge_atTop ⌈1 / (B' * Z)⌉₊] with k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hBZ : 0 < B' * Z := mul_pos hB' hZ
  have hk1 : 1 ≤ B' * k * Z := by
    have h1 : 1 / (B' * Z) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hBZ] at h1
    linarith
  have h2 := hlo k
  have h3 : Z ≤ B' * u k * (2 * (B' * k * Z)) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB'.le (hu k)))
  rw [div_le_iff₀ (by positivity)]
  have h4 : Z * 1 ≤ Z * (k * u k * (2 * B' ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left h4 hZ

/-- A two-sided eventual rate from uniform bounds: `u_k (1 + A k Z) ≤ B Z` and
`Z ≤ B' u_k (1 + B' k Z)` for every `k` (`Z > 0`) give `1/(2B'²) ≤ k u_k ≤ B/A` for all large
`k`. -/
@[tmio T, powerlib_foundation] private theorem two_sided_of_bounds {u : ℕ → ℝ} {Z A B B' : ℝ}
    (hZ : 0 < Z) (hA : 0 < A) (hB' : 0 < B') (hu : ∀ k, 0 ≤ u k)
    (hup : ∀ k : ℕ, u k * (1 + A * k * Z) ≤ B * Z)
    (hlo : ∀ k : ℕ, Z ≤ B' * u k * (1 + B' * k * Z)) :
    ∀ᶠ k : ℕ in atTop, 1 / (2 * B' ^ 2) ≤ k * u k ∧ (k : ℝ) * u k ≤ B / A := by
  refine (lower_of_bound hZ hB' hu hlo).mono fun k hk => ⟨hk, ?_⟩
  rw [le_div_iff₀ hA]
  have h2 := hup k
  have h3 : u k * (A * k * Z) ≤ B * Z := by nlinarith [hu k]
  have h4 : Z * (k * u k * A) ≤ Z * B := by nlinarith
  exact le_of_mul_le_mul_left h4 hZ

/-- **The rate of the returns in continuous time.** Let `x_*` be a solution on `ℝ` of `ẋ = f(x)`
(`f` `K`-Lipschitz), `Π` the Poincaré map with return time `τ`, `|τ ξ − T| < s ≤ T/2` on the
`r`-ball around `p = x_*(0)`, and let `e`, `(B + 1) ‖e‖ < r`, have the upper rate
`‖Πᵏ(p + e) − p‖^q (1 + A k ‖e‖^q) ≤ B ‖e‖^q` (for this one start only). Then every solution
`X` on `ℝ` with `X 0 = p + e` passes the returns at `t_k = ∑_{j<k} τ(Πʲ(p + e))`
(`Πᵏ(p + e) = X(t_k)`, `AndronovWitt.iterate_poincareMap`; the flight times lie in
`[T/2, 3T/2]`), and
* if the returns converge geometrically, `‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ` (`0 ≤ ϑ < 1`), then
  `‖X σ − x_*(σ − t_k)‖ ≤ C' e^{−l σ}` and `dist(X σ, x_*(ℝ)) ≤ C' e^{−l σ}` on `[t_k, t_{k+1}]`
  for every `k`, with `l > 0` (`ReturnRate.geom_between_returns`);
* if they keep the lower rate, `a ≤ k ‖Πᵏ(p + e) − p‖^q` for all large `k` (`a > 0`; e.g. from
  `‖e‖^q ≤ B' ‖Πᵏ(p + e) − p‖^q (1 + B' k ‖e‖^q)` for every `k`), then
  `A' ≤ σ ‖X σ − x_*(σ − t_k)‖^q ≤ B''` and `σ · dist(X σ, x_*(ℝ))^q ≤ B''` for all large
  `k` and `σ ∈ [t_k, t_{k+1}]`, with `A' = (T/4) a G^{−q}`, `B'' = 3T G^q B/A`,
  `G = e^{3KT/2}` (`ReturnRate.rate_between_returns`; `k ‖Πᵏ(p + e) − p‖^q ≤ B/A` by the upper
  rate);
* if they have a two-sided rate at any exponent `m`, `a ≤ k ‖Πᵏ(p + e) − p‖^m ≤ b` for all large
  `k` (`a > 0`), then `A' ≤ σ ‖X σ − x_*(σ − t_k)‖^m ≤ B''` and `σ · dist(X σ, x_*(ℝ))^m ≤ B''`
  for all large `k` and `σ ∈ [t_k, t_{k+1}]`, with `A' = (T/4) a G^{−m}`, `B'' = 3T G^m b` (here
  the upper rate at `q` only keeps the returns near the orbit).
The constants `A'`, `B''` depend on the start only through `a`, `b` (and `A`, `B`), so lower and
upper constants uniform over a set of starts give uniform continuous-time constants; the
threshold in `k` is never uniform (`Map.AlgebraicRate.tendsto_threshold_of_lower_rate`; in
continuous time `ReturnRate.tendsto_threshold_between_returns`). -/
@[tmio T, powerlib_foundation] theorem flow_rate_of_poincareMap (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s) {q : ℕ} (hq : 0 < q) {A B : ℝ} (hA : 0 < A)
    {e : Fin n → ℝ} (hup : ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q)
    (her : (B + 1) * ‖e‖ < r)
    {X : ℝ → Fin n → ℝ} (hX : ∀ t, HasDerivAt X (f (X t)) t) (hX0 : X 0 = xs 0 + e) :
    (∀ k : ℕ, (poincareMap hfK τ)^[k] (xs 0 + e) =
      X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))) ∧
    (∀ C ϑ : ℝ, 0 ≤ ϑ → ϑ < 1 →
      (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k) →
      ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))
          (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (xs 0 + e))),
        ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))‖ ≤
          C' * Real.exp (-(l * σ)) ∧
        Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∧
    (∀ a > 0, (∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q) →
      ∀ᶠ k : ℕ in atTop,
      ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))
          (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (xs 0 + e))),
        T / 4 * (a / Real.exp (K * (3 * T / 2)) ^ q) ≤
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))‖ ^ q ∧
        σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))‖ ^ q ≤
          3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (B / A)) ∧
        σ * Metric.infDist (X σ) (range xs) ^ q ≤
          3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (B / A))) ∧
    (∀ m : ℕ, ∀ a b : ℝ, 0 < a → (∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ m ∧
        (k : ℝ) * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ m ≤ b) →
      ∀ᶠ k : ℕ in atTop,
      ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))
          (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (xs 0 + e))),
        T / 4 * (a / Real.exp (K * (3 * T / 2)) ^ m) ≤
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))‖ ^ m ∧
        σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (xs 0 + e)))‖ ^ m ≤
          3 * T * (Real.exp (K * (3 * T / 2)) ^ m * b) ∧
        σ * Metric.infDist (X σ) (range xs) ^ m ≤
          3 * T * (Real.exp (K * (3 * T / 2)) ^ m * b)) := by
  set P := poincareMap hfK τ with hPdef
  set tt : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, τ (P^[j] (xs 0 + e)) with htt
  have hle : ∀ k, ‖P^[k] (xs 0 + e) - xs 0‖ ^ q ≤ B * ‖e‖ ^ q := fun k => by
    have h1 := hup k
    have h0 : 0 ≤ ‖P^[k] (xs 0 + e) - xs 0‖ ^ q := by positivity
    have : 0 ≤ A * k * ‖e‖ ^ q := by positivity
    nlinarith
  -- the returns stay in the `r`-ball
  have hstay : ∀ k, ‖P^[k] (xs 0 + e) - xs 0‖ < r := by
    intro k
    have h2 := hle k
    by_cases he0 : e = 0
    · have h3 : ‖P^[k] (xs 0 + e) - xs 0‖ ^ q ≤ 0 := by
        simpa [he0, zero_pow hq.ne'] using h2
      have h4 : ‖P^[k] (xs 0 + e) - xs 0‖ = 0 :=
        (pow_eq_zero_iff hq.ne').1 (le_antisymm h3 (by positivity))
      rw [h4]; exact hr
    have hZ : 0 < ‖e‖ ^ q := pow_pos (norm_pos_iff.2 he0) q
    have hB0 : 0 ≤ B := by
      have h3 : 0 ≤ B * ‖e‖ ^ q := (by positivity : (0 : ℝ) ≤ _).trans h2
      exact nonneg_of_mul_nonneg_left h3 hZ
    have h3 : B * ‖e‖ ^ q ≤ ((B + 1) * ‖e‖) ^ q := by
      rw [mul_pow]
      have : B ≤ (B + 1) ^ q := by
        have := one_le_pow₀ (M₀ := ℝ) (n := q) (by linarith : (1 : ℝ) ≤ B + 1)
        nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ B + 1) hq.ne']
      exact mul_le_mul_of_nonneg_right this hZ.le
    have h4 : ((B + 1) * ‖e‖) ^ q < r ^ q :=
      pow_lt_pow_left₀ her (by positivity) hq.ne'
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hq.ne').1 ((h2.trans h3).trans_lt h4)
  -- the flight times
  have hτ : ∀ k, T / 2 ≤ τ (P^[k] (xs 0 + e)) ∧ τ (P^[k] (xs 0 + e)) ≤ 3 * T / 2 := by
    intro k
    have h := abs_lt.1 (hsec _ (hstay k))
    constructor <;> linarith [h.1, h.2]
  have hXi : IsIntegralCurveOn X (fun _ => f) (Ici 0) := fun t _ => (hX t).hasDerivWithinAt
  have hret : ∀ k, P^[k] (xs 0 + e) = X (tt k) := by
    intro k
    have h := AndronovWitt.iterate_poincareMap hfK τ hXi k (fun j _ => by
      rw [hX0]; linarith [(hτ j).1])
    rw [hX0] at h
    exact h
  have hfl : ∀ k, T / 2 ≤ tt (k + 1) - tt k ∧ tt (k + 1) - tt k ≤ 3 * T / 2 := by
    intro k
    have : tt (k + 1) - tt k = τ (P^[k] (xs 0 + e)) := by
      simp only [htt, Finset.sum_range_succ]; ring
    rw [this]; exact hτ k
  have htt0 : tt 0 = 0 := by simp [htt]
  have hgen : ∀ (m : ℕ) (a b : ℝ), 0 < a → (∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖P^[k] (xs 0 + e) - xs 0‖ ^ m ∧ (k : ℝ) * ‖P^[k] (xs 0 + e) - xs 0‖ ^ m ≤ b) →
      ∀ᶠ k : ℕ in atTop, ∀ σ ∈ Icc (tt k) (tt (k + 1)),
        T / 4 * (a / Real.exp (K * (3 * T / 2)) ^ m) ≤ σ * ‖X σ - xs (σ - tt k)‖ ^ m ∧
        σ * ‖X σ - xs (σ - tt k)‖ ^ m ≤ 3 * T * (Real.exp (K * (3 * T / 2)) ^ m * b) ∧
        σ * Metric.infDist (X σ) (range xs) ^ m ≤
          3 * T * (Real.exp (K * (3 * T / 2)) ^ m * b) := by
    intro m a b ha hab
    have h := ReturnRate.rate_between_returns hfK hX hxs (by positivity : 0 < T / 2) hfl ha
      (hab.mono fun k hk => by rw [← hret]; exact hk)
    rw [htt0, abs_zero, zero_add, show T / 2 / 2 = T / 4 by ring,
      show 2 * (3 * T / 2) = 3 * T by ring] at h
    exact h
  refine ⟨hret, fun C ϑ hϑ0 hϑ1 hgeo => ?_, fun a ha hlo => ?_, hgen⟩
  · exact ReturnRate.geom_between_returns hfK hX hxs (by positivity : 0 < 3 * T / 2)
      (fun k => (hfl k).2) hϑ0 hϑ1 (fun k => by rw [← hret]; exact hgeo k)
  -- the start is not `p`, and the upper rate gives `k ‖Πᵏ − p‖^q ≤ B / A`
  have he0 : e ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hlo.exists
    have h3 : ‖P^[k] (xs 0 + 0) - xs 0‖ ^ q ≤ 0 := by
      simpa [zero_pow hq.ne'] using hle k
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hZ : 0 < ‖e‖ ^ q := pow_pos (norm_pos_iff.2 he0) q
  have hrate' : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖X (tt k) - xs 0‖ ^ q ∧
      (k : ℝ) * ‖X (tt k) - xs 0‖ ^ q ≤ B / A := hlo.mono fun k hk => by
    rw [← hret]
    refine ⟨hk, ?_⟩
    rw [le_div_iff₀ hA]
    have h2 := hup k
    have h0 : 0 ≤ ‖P^[k] (xs 0 + e) - xs 0‖ ^ q := by positivity
    have h3 : ‖P^[k] (xs 0 + e) - xs 0‖ ^ q * (A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q := by nlinarith
    have h4 : ‖e‖ ^ q * (k * ‖P^[k] (xs 0 + e) - xs 0‖ ^ q * A) ≤ ‖e‖ ^ q * B := by nlinarith
    exact le_of_mul_le_mul_left h4 hZ
  exact hgen q a (B / A) ha (hrate'.mono fun k hk => by rw [hret]; exact hk)

/-- **Every start near the orbit in continuous time: geometric convergence or the two-sided
rate.** In the setting of `flow_rate_of_poincareMap`, let the returns satisfy the upper rate
`‖Πᵏ(p + e) − p‖^q (1 + A k ‖e‖^q) ≤ B ‖e‖^q` for `‖e‖ < δ`, and let every `‖e‖ < δ` either
converge geometrically, `‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` (`0 ≤ ϑ < 1`), or keep the lower rate,
`a ≤ k ‖Πᵏ(p + e) − p‖^q` for all large `k`, with `a > 0` the same for every start (the dichotomy
of the asymptotic phase, `ReducedMapRate.dichotomy_of_reduced`, read on `Fin n → ℝ` by
`dichotomy_of_euclidMap`). Then there are `δ' > 0`, `A' > 0` and `B'`, independent of the start,
such that every solution `X` on `ℝ` from `p + e`, `‖e‖ < δ'`, passes the returns
at `t_k = ∑_{j<k} τ(Πʲ(X 0))` and either converges exponentially to the orbit,
`‖X σ − x_*(σ − t_k)‖ ≤ C' e^{−l σ}` and `dist(X σ, x_*(ℝ)) ≤ C' e^{−l σ}` on `[t_k, t_{k+1}]`
(`l > 0`), or has `A' ≤ σ ‖X σ − x_*(σ − t_k)‖^q ≤ B'` and `σ · dist(X σ, x_*(ℝ))^q ≤ B'` on
`[t_k, t_{k+1}]` for all large `k` (`A' = (T/4) a G^{−q}`, `B' = 3T G^q B/A`, `G = e^{3KT/2}`,
`flow_rate_of_poincareMap`; only the threshold in `k` depends on the start). -/
@[tmio T, powerlib_foundation] theorem flow_dichotomy_of_poincareMap (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s) {q : ℕ} (hq : 0 < q)
    (hup : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q)
    (hdi : ∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
      (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
        ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q) :
    ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ X : ℝ → Fin n → ℝ,
      (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
      (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
        X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
      ((∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤
            C' * Real.exp (-(l * σ)) ∧
          Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∨
      ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q ≤ B) := by
  obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hupF⟩ := hup
  obtain ⟨δd, hδd, C, ϑ, hϑ0, hϑ1, a, ha, hdiF⟩ := hdi
  have hB1 : 0 < Bu + 1 := by linarith
  refine ⟨min (min δu δd) (r / (Bu + 1)), lt_min (lt_min hδu hδd) (div_pos hr hB1),
    T / 4 * (a / Real.exp (K * (3 * T / 2)) ^ q), by positivity,
    3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (Bu / Au)), fun e he X hX hX0 => ?_⟩
  have heu : ‖e‖ < δu := he.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hed : ‖e‖ < δd := he.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have her : (Bu + 1) * ‖e‖ < r := by
    have := he.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hB1] at this
    linarith
  obtain ⟨hret, hgeo, halg, -⟩ := flow_rate_of_poincareMap hfK hxs hT hr hsT hsec hq hAu
    (hupF e heu) her hX hX0
  rw [hX0]
  refine ⟨hret, ?_⟩
  rcases hdiF e hed with h | h
  · exact Or.inl (hgeo (C * ‖e‖) ϑ hϑ0 hϑ1 fun k => by
      have := h k; rwa [mul_right_comm] at this)
  · exact Or.inr (halg a ha h)

/-- A surface `x ↦ V x + y x` with `y − φ = O(‖x‖^N)` (`N > 0`) and `φ → 0` at `0` is small near
`0`: for every `c > 0` there is `ε > 0` with `‖V x + y x‖ < c` for `‖x‖ < ε`. -/
@[tmio T, powerlib_foundation] private theorem small_on_surface {V : ℝ² →L[ℝ] (Fin n → ℝ)}
    {y φ : ℝ² → Fin n → ℝ} {N : ℕ} (hN : 0 < N)
    (hyφ : (fun x => y x - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N) (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    {c : ℝ} (hc : 0 < c) : ∃ ε > 0, ∀ x : ℝ², ‖x‖ < ε → ‖V x + y x‖ < c := by
  have hNt : Tendsto (fun x : ℝ² => ‖x‖ ^ N) (𝓝 0) (𝓝 0) := by
    have := (tendsto_norm_zero (E := ℝ²)).pow N
    simpa [hN.ne'] using this
  have h1 : Tendsto (fun x => y x - φ x) (𝓝 0) (𝓝 0) := hyφ.trans_tendsto hNt
  have hsurf : Tendsto (fun x => V x + y x) (𝓝 0) (𝓝 0) := by
    have h2 := (V.continuous.tendsto 0).add (h1.add hφ)
    simpa using h2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_norm_zero.comp hsurf).eventually (gt_mem_nhds hc))
  exact ⟨ε, hε, fun x hx => hball (by rwa [dist_zero_right])⟩

/-- **The rate of the returns from an invariant surface in continuous time.** In the setting of
`flow_rate_of_poincareMap`, let the returns from the surface `x ↦ p + V x + y(x)` (`W V = I`,
`W y = 0`, `y − φ = O(‖x‖^N)`, `N > 0`, `φ → 0` at `0`) satisfy, for the `x` with `Q x`, the upper
rate `‖Πᵏ(p + V x + y x) − p‖^q (1 + A k ‖V x + y x‖^q) ≤ B ‖V x + y x‖^q` for `‖x‖ < δ`,
`‖V x + y x‖ < δ` (a uniform rate `‖Πᵏ(p + e) − p‖^q (1 + A k ‖e‖^q) ≤ B ‖e‖^q` for `‖e‖ < δ`
gives it for every `Q`), and the lower rate
`‖V x + y x‖^q ≤ B ‖Πᵏ(p + V x + y x) − p‖^q (1 + B k ‖V x + y x‖^q)` for `‖x‖ < δ`. Then there
are `δ' > 0`, `A' > 0` and `B'`, independent of the start, such that every solution `X` on `ℝ`
from `p + V x + y x`, `0 < ‖x‖ < δ'`, `Q x`, passes the returns at `t_k = ∑_{j<k} τ(Πʲ(X 0))` and
has `A' ≤ σ ‖X σ − x_*(σ − t_k)‖^q ≤ B'` and `σ · dist(X σ, x_*(ℝ))^q ≤ B'` on `[t_k, t_{k+1}]`
for all large `k` (`A' = (T/4)/(2B²) G^{−q}`, `B' = 3T G^q B/A`, `G = e^{3KT/2}`). -/
@[tmio T, powerlib_foundation] theorem flow_rate_of_surface (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s) {V : ℝ² →L[ℝ] (Fin n → ℝ)}
    {W : (Fin n → ℝ) →L[ℝ] ℝ²} (hWV : ∀ x, W (V x) = x) {y φ : ℝ² → Fin n → ℝ}
    (hWy : ∀ x, W (y x) = 0) {N : ℕ} (hN : 0 < N)
    (hyφ : (fun x => y x - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N) (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    {q : ℕ} (hq : 0 < q)
    {Q : ℝ² → Prop}
    (hup : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ‖V x + y x‖ < δ → Q x → ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q *
        (1 + A * k * ‖V x + y x‖ ^ q) ≤ B * ‖V x + y x‖ ^ q)
    (hlo : ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → Q x → ∀ k : ℕ,
      ‖V x + y x‖ ^ q ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q *
        (1 + B * k * ‖V x + y x‖ ^ q)) :
    ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → Q x → ∀ X : ℝ → Fin n → ℝ,
      (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
      (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
        X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
      ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q ≤ B := by
  obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hupF⟩ := hup
  obtain ⟨δl, hδl, Bl, hBl, hloF⟩ := hlo
  obtain ⟨ε, hε, hball⟩ := small_on_surface (V := V) hN hyφ hφ
    (lt_min hδu (div_pos hr (by linarith) : 0 < r / (Bu + 1)))
  refine ⟨min (min ε δu) δl, lt_min (lt_min hε hδu) hδl,
    T / 4 * (1 / (2 * Bl ^ 2) / Real.exp (K * (3 * T / 2)) ^ q), by positivity,
    3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (Bu / Au)), fun x hx0 hx hQ X hX hX0 => ?_⟩
  have he : ‖V x + y x‖ < min δu (r / (Bu + 1)) :=
    hball x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hne : V x + y x ≠ 0 := fun h => hx0 (by
    have := congrArg W h
    rwa [map_add, hWV, hWy, add_zero, map_zero] at this)
  have her : (Bu + 1) * ‖V x + y x‖ < r := by
    have := he.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hupx := hupF x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (he.trans_le (min_le_left _ _)) hQ
  have hrate := two_sided_of_bounds (u := fun k =>
    ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q)
    (pow_pos (norm_pos_iff.2 hne) q) hAu hBl (fun k => by positivity) hupx
    (hloF x (hx.trans_le (min_le_right _ _)) hQ)
  obtain ⟨hret, -, halg, -⟩ := flow_rate_of_poincareMap hfK hxs hT hr hsT hsec hq hAu hupx her hX
    hX0
  rw [hX0]
  exact ⟨hret, halg _ (by positivity) (hrate.mono fun k hk => hk.1)⟩

/-- **The dichotomy along an invariant surface in continuous time.** In the setting of
`flow_rate_of_surface`, let the returns satisfy the uniform upper rate
`‖Πᵏ(p + e) − p‖^q (1 + A k ‖e‖^q) ≤ B ‖e‖^q` for `‖e‖ < δ`, and let every start
`p + V x + y x`, `‖x‖ < δ`, either satisfy a condition `Q x` or keep the lower rate
`a ≤ k ‖Πᵏ(p + V x + y x) − p‖^q` for all large `k` (`a > 0` the same for every start). Then
there are `δ' > 0`, `A' > 0` and `B'`, independent of the start, such that every solution `X` on
`ℝ` from `p + V x + y x`, `‖x‖ < δ'`, passes the returns at `t_k = ∑_{j<k} τ(Πʲ(X 0))` and either
`Q x` holds or `A' ≤ σ ‖X σ − x_*(σ − t_k)‖^q ≤ B'` and `σ · dist(X σ, x_*(ℝ))^q ≤ B'` on
`[t_k, t_{k+1}]` for all large `k` (`flow_rate_of_poincareMap` for that start:
`A' = (T/4) a G^{−q}`, `B' = 3T G^q B/A`, `G = e^{3KT/2}`). -/
@[tmio T, powerlib_foundation] theorem flow_dichotomy_of_surface (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s) {V : ℝ² →L[ℝ] (Fin n → ℝ)}
    {y φ : ℝ² → Fin n → ℝ} {N : ℕ} (hN : 0 < N)
    (hyφ : (fun x => y x - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N) (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    {q : ℕ} (hq : 0 < q) {Q : ℝ² → Prop}
    (hup : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q)
    (hdi : ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ → Q x ∨ ∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q) :
    ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ → ∀ X : ℝ → Fin n → ℝ,
      (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
      (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
        X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
      (Q x ∨ ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q ≤ B) := by
  obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hupF⟩ := hup
  obtain ⟨δd, hδd, a, ha, hdiF⟩ := hdi
  obtain ⟨ε, hε, hball⟩ := small_on_surface (V := V) hN hyφ hφ
    (lt_min hδu (div_pos hr (by linarith) : 0 < r / (Bu + 1)))
  refine ⟨min ε δd, lt_min hε hδd, T / 4 * (a / Real.exp (K * (3 * T / 2)) ^ q), by positivity,
    3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (Bu / Au)), fun x hx X hX hX0 => ?_⟩
  have he := hball x (hx.trans_le (min_le_left _ _))
  have her : (Bu + 1) * ‖V x + y x‖ < r := by
    have := he.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨hret, -, halg, -⟩ := flow_rate_of_poincareMap hfK hxs hT hr hsT hsec hq hAu
    (hupF _ (he.trans_le (min_le_left _ _))) her hX hX0
  rw [hX0]
  exact ⟨hret, (hdiF x (hx.trans_le (min_le_right _ _))).imp id (halg a ha)⟩

/-- **The exact-rate classification along an invariant surface in continuous time.** In the
setting of `flow_rate_of_surface`, let the returns satisfy the uniform upper rate
`‖Πᵏ(p + e) − p‖^q (1 + A k ‖e‖^q) ≤ B ‖e‖^q` for `‖e‖ < δ`, the surface the lower rate
`‖V x + y x‖^{q'} ≤ B ‖Πᵏ(p + V x + y x) − p‖^{q'} (1 + B k ‖V x + y x‖^{q'})` for `‖x‖ < δ`, and
let a condition `Q` split the starts with constants uniform on the ball: for `‖x‖ < δ`, `Q x`
gives `k ‖Πᵏ(p + V x + y x) − p‖^{q'} ≤ b` and not `Q x` gives
`a ≤ k ‖Πᵏ(p + V x + y x) − p‖^q` for all large `k` (`a > 0`, `b` independent of `x`; e.g. `Q`
the condition that characterizes the starts without the slow lower rate). Then there are
`δ' > 0`, `A > 0` and `B` such that every solution `X` on `ℝ` from `p + V x + y x`, `‖x‖ < δ'`,
passes the returns at `t_k = ∑_{j<k} τ(Πʲ(X 0))`, and on `[t_k, t_{k+1}]` for all large `k`
(the threshold depends on `x`, `ReturnRate.tendsto_threshold_between_returns`): if `Q x` and
`x ≠ 0`, `A ≤ σ ‖X σ − x_*(σ − t_k)‖^{q'} ≤ B` and `σ · dist(X σ, x_*(ℝ))^{q'} ≤ B`; if not
`Q x`, `A ≤ σ ‖X σ − x_*(σ − t_k)‖^q ≤ B` and `σ · dist(X σ, x_*(ℝ))^q ≤ B` (the lower constant
`1/(2B²)` of `lower_of_bound` and the upper `B/A` are uniform, and `flow_rate_of_poincareMap`
keeps them uniform). -/
@[tmio T, powerlib_foundation] theorem flow_char_of_surface (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s) {V : ℝ² →L[ℝ] (Fin n → ℝ)}
    {W : (Fin n → ℝ) →L[ℝ] ℝ²} (hWV : ∀ x, W (V x) = x) {y φ : ℝ² → Fin n → ℝ}
    (hWy : ∀ x, W (y x) = 0) {N : ℕ} (hN : 0 < N)
    (hyφ : (fun x => y x - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N) (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    {q q' : ℕ} (hq : 0 < q) {Q : ℝ² → Prop}
    (hup : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q)
    (hlo : ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
      ‖V x + y x‖ ^ q' ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q' *
        (1 + B * k * ‖V x + y x‖ ^ q'))
    (hch : ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ², ‖x‖ < δ →
      (Q x → ∀ᶠ k : ℕ in atTop,
        k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q' ≤ b) ∧
      (¬ Q x → ∀ᶠ k : ℕ in atTop,
        a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q)) :
    ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ → ∀ X : ℝ → Fin n → ℝ,
      (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
      (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
        X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
      (Q x → x ≠ 0 → ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q' ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q' ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q' ≤ B) ∧
      (¬ Q x → ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q ≤ B) := by
  obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hupF⟩ := hup
  obtain ⟨δl, hδl, Bl, hBl, hloF⟩ := hlo
  obtain ⟨δc, hδc, ac, hac, bc, hchF⟩ := hch
  obtain ⟨ε, hε, hball⟩ := small_on_surface (V := V) hN hyφ hφ
    (lt_min hδu (div_pos hr (by linarith) : 0 < r / (Bu + 1)))
  refine ⟨min (min ε δl) δc, lt_min (lt_min hε hδl) hδc,
    min (T / 4 * (1 / (2 * Bl ^ 2) / Real.exp (K * (3 * T / 2)) ^ q'))
      (T / 4 * (ac / Real.exp (K * (3 * T / 2)) ^ q)), by positivity,
    max (3 * T * (Real.exp (K * (3 * T / 2)) ^ q' * bc))
      (3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (Bu / Au))), fun x hx X hX hX0 => ?_⟩
  have he := hball x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have her : (Bu + 1) * ‖V x + y x‖ < r := by
    have := he.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨hret, -, halg, hgen⟩ := flow_rate_of_poincareMap hfK hxs hT hr hsT hsec hq hAu
    (hupF _ (he.trans_le (min_le_left _ _))) her hX hX0
  obtain ⟨hfast, hslow⟩ := hchF x (hx.trans_le (min_le_right _ _))
  rw [hX0]
  refine ⟨hret, fun hQ hx0 => ?_, fun hQ => (halg ac hac (hslow hQ)).mono fun k hk σ hσ =>
    ⟨(min_le_right _ _).trans (hk σ hσ).1, (hk σ hσ).2.1.trans (le_max_right _ _),
      (hk σ hσ).2.2.trans (le_max_right _ _)⟩⟩
  have hne : V x + y x ≠ 0 := fun h => hx0 (by
    have := congrArg W h
    rwa [map_add, hWV, hWy, add_zero, map_zero] at this)
  have hl := lower_of_bound (u := fun k =>
    ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q')
    (pow_pos (norm_pos_iff.2 hne) q') hBl (fun k => by positivity)
    (hloF x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  exact (hgen q' _ bc (by positivity) ((hl.and (hfast hQ)).mono fun k hk => ⟨hk.1, hk.2⟩)).mono
    fun k hk σ hσ => ⟨(min_le_left _ _).trans (hk σ hσ).1, (hk σ hσ).2.1.trans (le_max_left _ _),
      (hk σ hσ).2.2.trans (le_max_left _ _)⟩

/-- One-sided transfer along a geometric shadowing: if `‖u_k − v_k‖ ≤ c ϑᵏ` (`0 ≤ ϑ < 1`) and
`a ≤ k ‖v_k‖^m` for all large `k` (`a > 0`, `m > 0`), then `a/2^m ≤ k ‖u_k‖^m` for all large `k`
(`k (ϑ^m)ᵏ → 0`, so the error is eventually at most `‖v_k‖/2`). -/
@[tmio T, powerlib_foundation] private theorem lower_of_shadow {u v : ℕ → Fin n → ℝ} {c ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hsh : ∀ k, ‖u k - v k‖ ≤ c * ϑ ^ k) {m : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : 0 < a) (hab : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖v k‖ ^ m) :
    ∀ᶠ k : ℕ in atTop, a / 2 ^ m ≤ k * ‖u k‖ ^ m := by
  have ht : Tendsto (fun k : ℕ => (2 * |c|) ^ m * ((k : ℝ) * (ϑ ^ m) ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (pow_nonneg hϑ0 m)
      (pow_lt_one₀ hϑ0 hϑ1 hm.ne')).const_mul ((2 * |c|) ^ m)
  filter_upwards [hab, ht.eventually (gt_mem_nhds ha)] with k hk hs
  have hk0 : (0 : ℝ) < k := by
    rcases (Nat.cast_nonneg (α := ℝ) k).eq_or_lt with h | h
    · rw [← h, zero_mul] at hk
      linarith
    · exact h
  have hsmall : 2 * (|c| * ϑ ^ k) < ‖v k‖ := by
    have hpow : (ϑ ^ k) ^ m = (ϑ ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h1 : (k : ℝ) * (2 * (|c| * ϑ ^ k)) ^ m < k * ‖v k‖ ^ m := by
      calc (k : ℝ) * (2 * (|c| * ϑ ^ k)) ^ m = (2 * |c|) ^ m * (k * (ϑ ^ m) ^ k) := by
            rw [mul_pow, mul_pow, hpow, mul_pow]; ring
        _ < a := hs
        _ ≤ k * ‖v k‖ ^ m := hk
    have h2 := lt_of_mul_lt_mul_left h1 hk0.le
    exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) hm.ne').1 h2
  have hd : ‖u k - v k‖ ≤ |c| * ϑ ^ k :=
    (hsh k).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hϑ0 k))
  have hlo : ‖v k‖ / 2 ≤ ‖u k‖ := by
    have := norm_sub_norm_le (v k) (u k)
    rw [norm_sub_rev] at this
    linarith
  have h1 : (‖v k‖ / 2) ^ m ≤ ‖u k‖ ^ m := pow_le_pow_left₀ (by positivity) hlo m
  rw [div_pow] at h1
  rw [div_le_iff₀ (by positivity)]
  calc a ≤ k * ‖v k‖ ^ m := hk
    _ = k * (‖v k‖ ^ m / 2 ^ m) * 2 ^ m := by field_simp
    _ ≤ k * ‖u k‖ ^ m * 2 ^ m := by gcongr

/-- A shadowed sequence keeps an eventual two-sided rate: if `‖u_k − v_k‖ ≤ c ϑᵏ` (`0 ≤ ϑ < 1`)
and `a ≤ k ‖v_k‖^m ≤ b` for all large `k` (`a > 0`, `m > 0`), then
`a / 2^m ≤ k ‖u_k‖^m ≤ 2^m b` for all large `k` (`k (ϑ^m)ᵏ → 0`, so the error is eventually at
most half of `‖v_k‖`). -/
@[tmio T, powerlib_foundation] private theorem rate_of_shadow {u v : ℕ → Fin n → ℝ} {c ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hsh : ∀ k, ‖u k - v k‖ ≤ c * ϑ ^ k) {m : ℕ} (hm : 0 < m)
    {a b : ℝ} (ha : 0 < a)
    (hab : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖v k‖ ^ m ∧ (k : ℝ) * ‖v k‖ ^ m ≤ b) :
    ∀ᶠ k : ℕ in atTop, a / 2 ^ m ≤ k * ‖u k‖ ^ m ∧ (k : ℝ) * ‖u k‖ ^ m ≤ 2 ^ m * b := by
  have ht : Tendsto (fun k : ℕ => (2 * |c|) ^ m * ((k : ℝ) * (ϑ ^ m) ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (pow_nonneg hϑ0 m)
      (pow_lt_one₀ hϑ0 hϑ1 hm.ne')).const_mul ((2 * |c|) ^ m)
  filter_upwards [hab, ht.eventually (gt_mem_nhds ha)] with k hk hs
  have hk0 : (0 : ℝ) < k := by
    rcases (Nat.cast_nonneg (α := ℝ) k).eq_or_lt with h | h
    · have := hk.1
      rw [← h, zero_mul] at this
      linarith
    · exact h
  have hsmall : 2 * (|c| * ϑ ^ k) < ‖v k‖ := by
    have hpow : (ϑ ^ k) ^ m = (ϑ ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h1 : (k : ℝ) * (2 * (|c| * ϑ ^ k)) ^ m < k * ‖v k‖ ^ m := by
      calc (k : ℝ) * (2 * (|c| * ϑ ^ k)) ^ m = (2 * |c|) ^ m * (k * (ϑ ^ m) ^ k) := by
            rw [mul_pow, mul_pow, hpow, mul_pow]; ring
        _ < a := hs
        _ ≤ k * ‖v k‖ ^ m := hk.1
    have h2 := lt_of_mul_lt_mul_left h1 hk0.le
    exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) hm.ne').1 h2
  have hd : ‖u k - v k‖ ≤ |c| * ϑ ^ k :=
    (hsh k).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hϑ0 k))
  have hlo : ‖v k‖ / 2 ≤ ‖u k‖ := by
    have := norm_sub_norm_le (v k) (u k)
    rw [norm_sub_rev] at this
    linarith
  have hhi : ‖u k‖ ≤ 2 * ‖v k‖ := by
    have : ‖u k‖ ≤ ‖u k - v k‖ + ‖v k‖ := by
      simpa using norm_add_le (u k - v k) (v k)
    linarith
  constructor
  · have h1 : (‖v k‖ / 2) ^ m ≤ ‖u k‖ ^ m := pow_le_pow_left₀ (by positivity) hlo m
    rw [div_pow] at h1
    rw [div_le_iff₀ (by positivity)]
    calc a ≤ k * ‖v k‖ ^ m := hk.1
      _ = k * (‖v k‖ ^ m / 2 ^ m) * 2 ^ m := by field_simp
      _ ≤ k * ‖u k‖ ^ m * 2 ^ m := by gcongr
  · have h1 : ‖u k‖ ^ m ≤ (2 * ‖v k‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) hhi m
    rw [mul_pow] at h1
    calc (k : ℝ) * ‖u k‖ ^ m ≤ k * (2 ^ m * ‖v k‖ ^ m) := mul_le_mul_of_nonneg_left h1 hk0.le
      _ = 2 ^ m * (k * ‖v k‖ ^ m) := by ring
      _ ≤ 2 ^ m * b := mul_le_mul_of_nonneg_left hk.2 (by positivity)

/-- **The exact-rate classification off an invariant surface in continuous time (asymptotic
phase).** In the setting of `flow_char_of_surface` (`Π p = p`, `y 0 = 0`; the uniform upper rate
at `q`, the lower rate at `q'` on the surface, and a condition `Q` that characterizes the
starts on the surface without the slow lower rate at `q`, gives them an eventual upper rate
`k ‖Πᵏ − p‖^{q'} ≤ b` at `q'`, and gives the others an eventual lower rate `a ≤ k ‖Πᵏ − p‖^q`,
with `a > 0` and `b` uniform on the ball), let every start `p + e`, `‖e‖ < δ`, be shadowed by
the start `p + V(ψ e) + y(ψ e)` of the surface: `‖ψ e‖ ≤ C ‖e‖` and
`‖Πᵏ(p + e) − Πᵏ(p + V(ψ e) + y(ψ e))‖ ≤ C ϑᵏ ‖e‖` (`0 ≤ ϑ < 1`). Then there are `δ' > 0`,
`A > 0` and `B`, uniform in `e`, such that for `‖e‖ < δ'` the case is read on the returns
of `p + e` itself: `ψ e = 0` exactly when `‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` for every `k`, and
`Q (ψ e)` fails exactly when `a ≤ k ‖Πᵏ(p + e) − p‖^q` for large `k` for some `a > 0`; and every
solution `X` on `ℝ` from `p + e` passes the returns at `t_k = ∑_{j<k} τ(Πʲ(X 0))` and
* `ψ e = 0`: `‖X σ − x_*(σ − t_k)‖ ≤ C' e^{−l σ}` and `dist(X σ, x_*(ℝ)) ≤ C' e^{−l σ}` on
  `[t_k, t_{k+1}]` for every `k` (`l > 0`);
* `Q (ψ e)`, `ψ e ≠ 0`: `A ≤ σ ‖X σ − x_*(σ − t_k)‖^{q'} ≤ B` and
  `σ · dist(X σ, x_*(ℝ))^{q'} ≤ B` on `[t_k, t_{k+1}]` for all large `k`;
* not `Q (ψ e)`: the same with the exponent `q`
(the eventual two-sided rate of the returns from the surface start `ψ e` carries over to `p + e`
because the shadowing error decays geometrically, `flow_rate_of_poincareMap`; the lower rate
carries over both ways by `lower_of_shadow`). Only the threshold in `k` depends on `e`; it cannot
be uniform (`ReturnRate.tendsto_threshold_between_returns`). -/
@[tmio T, powerlib_foundation] theorem flow_char_of_shadow (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s) (hPp : poincareMap hfK τ (xs 0) = xs 0)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²} (hWV : ∀ x, W (V x) = x)
    {y φ : ℝ² → Fin n → ℝ} (hWy : ∀ x, W (y x) = 0) (hy0 : y 0 = 0) {N : ℕ} (hN : 0 < N)
    (hyφ : (fun x => y x - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N) (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') {Q : ℝ² → Prop}
    (hup : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q)
    (hlo : ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
      ‖V x + y x‖ ^ q' ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q' *
        (1 + B * k * ‖V x + y x‖ ^ q'))
    (hch : ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ², ‖x‖ < δ →
      (Q x ↔ ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop,
        a' ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q) ∧
      (Q x → ∀ᶠ k : ℕ in atTop,
        k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q' ≤ b) ∧
      (¬ Q x → ∀ᶠ k : ℕ in atTop,
        a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ q))
    {ψ : (Fin n → ℝ) → ℝ²} {C ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hsh : ∃ δ > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ‖ψ e‖ ≤ C * ‖e‖ ∧ ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) -
        (poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) :
    ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ →
      (ψ e = 0 ↔ ∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∧
      (¬ Q (ψ e) ↔ ∃ a > 0, ∀ᶠ k : ℕ in atTop,
        a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q) ∧
      ∀ X : ℝ → Fin n → ℝ, (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
      (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
        X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
      (ψ e = 0 → ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤
            C' * Real.exp (-(l * σ)) ∧
          Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∧
      (Q (ψ e) → ψ e ≠ 0 → ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q' ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q' ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q' ≤ B) ∧
      (¬ Q (ψ e) → ∀ᶠ k : ℕ in atTop,
        ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
            (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
          A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ∧
          σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ q ≤ B ∧
          σ * Metric.infDist (X σ) (range xs) ^ q ≤ B) := by
  obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hupF⟩ := hup
  obtain ⟨δl, hδl, Bl, hBl, hloF⟩ := hlo
  obtain ⟨δc, hδc, ac, hac, bc, hchF⟩ := hch
  obtain ⟨δs, hδs, hshF⟩ := hsh
  obtain ⟨ε, hε, hball⟩ := small_on_surface (V := V) hN hyφ hφ hδu
  have hC₁ : 0 < |C| + 1 := by positivity
  have hm : 0 < min (min ε δl) δc := lt_min (lt_min hε hδl) hδc
  have hB1 : 0 < Bu + 1 := by linarith
  refine ⟨min (min δs δu) (min (r / (Bu + 1)) (min (min ε δl) δc / (|C| + 1))),
    lt_min (lt_min hδs hδu) (lt_min (div_pos hr hB1) (div_pos hm hC₁)),
    min (T / 4 * (1 / (2 * Bl ^ 2) / 2 ^ q' / Real.exp (K * (3 * T / 2)) ^ q'))
      (T / 4 * (ac / 2 ^ q / Real.exp (K * (3 * T / 2)) ^ q)), by positivity,
    max (3 * T * (Real.exp (K * (3 * T / 2)) ^ q' * (2 ^ q' * bc)))
      (3 * T * (Real.exp (K * (3 * T / 2)) ^ q * (2 ^ q * (Bu / Au)))), fun e he => ?_⟩
  have hes : ‖e‖ < δs := he.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heu : ‖e‖ < δu := he.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have her : (Bu + 1) * ‖e‖ < r := by
    have := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ hB1] at this
    linarith
  obtain ⟨hψe, hshk⟩ := hshF e hes
  have hxm : ‖ψ e‖ < min (min ε δl) δc := by
    have := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hC₁] at this
    calc ‖ψ e‖ ≤ C * ‖e‖ := hψe
      _ ≤ (|C| + 1) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg e)
      _ < _ := by linarith
  have hzu := hball _ (hxm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hiff, hfast, hslow⟩ := hchF _ (hxm.trans_le (min_le_right _ _))
  have hsh' : ∀ k : ℕ, ‖((poincareMap hfK τ)^[k] (xs 0 + e) - xs 0) -
      ((poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)‖ ≤ C * ‖e‖ * ϑ ^ k :=
    fun k => by
    rw [sub_sub_sub_cancel_right]
    calc _ ≤ C * ϑ ^ k * ‖e‖ := hshk k
      _ = C * ‖e‖ * ϑ ^ k := by ring
  have hsh'' : ∀ k : ℕ, ‖((poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0) -
      ((poincareMap hfK τ)^[k] (xs 0 + e) - xs 0)‖ ≤ C * ‖e‖ * ϑ ^ k :=
    fun k => by rw [norm_sub_rev]; exact hsh' k
  -- the slow case is read on the returns from `p + e`
  have hS : ¬ Q (ψ e) ↔ ∃ a > 0, ∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ q := by
    constructor
    · intro hQ
      obtain ⟨a, ha, hlo'⟩ : ∃ a > 0, ∀ᶠ k : ℕ in atTop,
          a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q :=
        not_not.1 fun h => hQ (hiff.2 h)
      exact ⟨a / 2 ^ q, by positivity, lower_of_shadow hϑ0 hϑ1 hsh' hq ha hlo'⟩
    · rintro ⟨a, ha, hlo'⟩ hQ
      exact hiff.1 hQ ⟨a / 2 ^ q, by positivity, lower_of_shadow hϑ0 hϑ1 hsh'' hq ha hlo'⟩
  -- the strong stable fibre is read on the returns from `p + e`: geometric decay
  have hE : ψ e = 0 ↔ ∀ k : ℕ,
      ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖ := by
    constructor
    · intro h0 k
      have h1 := hshk k
      rwa [h0, map_zero, hy0, add_zero, add_zero, Function.iterate_fixed hPp] at h1
    · intro hgeo
      by_contra hx0
      have hnot : ∀ m : ℕ, 0 < m → ∀ a > 0, ¬ ∀ᶠ k : ℕ in atTop,
          a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ m := by
        intro m hm a ha h
        have h0 := lower_of_shadow (u := fun _ => (0 : Fin n → ℝ)) hϑ0 hϑ1 (fun k => by
          rw [zero_sub, norm_neg]
          calc _ ≤ C * ϑ ^ k * ‖e‖ := hgeo k
            _ = C * ‖e‖ * ϑ ^ k := by ring) hm ha h
        obtain ⟨k, hk⟩ := h0.exists
        rw [norm_zero, zero_pow hm.ne', mul_zero] at hk
        have : 0 < a / 2 ^ m := by positivity
        linarith
      by_cases hQ : Q (ψ e)
      · have hne : V (ψ e) + y (ψ e) ≠ 0 := fun h => hx0 (by
          have := congrArg W h
          rwa [map_add, hWV, hWy, add_zero, map_zero] at this)
        have hl := lower_of_bound (u := fun k =>
          ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q')
          (pow_pos (norm_pos_iff.2 hne) q') hBl (fun k => by positivity)
          (hloF _ (hxm.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
        exact hnot q' hq' _ (by positivity) (lower_of_shadow hϑ0 hϑ1 hsh' hq' (by positivity) hl)
      · obtain ⟨a, ha, h⟩ := hS.1 hQ
        exact hnot q hq a ha h
  refine ⟨hE, hS, fun X hX hX0 => ?_⟩
  obtain ⟨hret, hgeo, -, hgen⟩ := flow_rate_of_poincareMap hfK hxs hT hr hsT hsec hq hAu
    (hupF e heu) her hX hX0
  rw [hX0]
  refine ⟨hret, fun h0 => ?_, fun hQ hx0 => ?_, fun hQ => ?_⟩
  -- the strong stable fibre: geometric convergence
  · refine hgeo (C * ‖e‖) ϑ hϑ0 hϑ1 fun k => ?_
    have h1 := hshk k
    rw [h0, map_zero, hy0, add_zero, add_zero, Function.iterate_fixed hPp] at h1
    calc _ ≤ C * ϑ ^ k * ‖e‖ := h1
      _ = C * ‖e‖ * ϑ ^ k := by ring
  -- the shadowed start keeps the condition: the two-sided rate at `q'`
  · have hne : V (ψ e) + y (ψ e) ≠ 0 := fun h => hx0 (by
      have := congrArg W h
      rwa [map_add, hWV, hWy, add_zero, map_zero] at this)
    have hb := hfast hQ
    have hl := lower_of_bound (u := fun k =>
      ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q')
      (pow_pos (norm_pos_iff.2 hne) q') hBl (fun k => by positivity)
      (hloF _ (hxm.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    exact (hgen q' _ _ (by positivity) (rate_of_shadow hϑ0 hϑ1 hsh' hq' (by positivity)
      ((hl.and hb).mono fun k hk => ⟨hk.1, hk.2⟩))).mono fun k hk σ hσ =>
      ⟨(min_le_left _ _).trans (hk σ hσ).1, (hk σ hσ).2.1.trans (le_max_left _ _),
        (hk σ hσ).2.2.trans (le_max_left _ _)⟩
  -- otherwise: the two-sided rate at `q`
  · have hlo' := hslow hQ
    have hb : ∀ k : ℕ, (k : ℝ) *
        ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q ≤ Bu / Au :=
      fun k => by
      rw [le_div_iff₀ hAu]
      have h0 : 0 ≤ ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q := by
        positivity
      have h1 := hupF _ hzu k
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rcases (pow_nonneg (norm_nonneg (V (ψ e) + y (ψ e))) q).eq_or_lt with hZ | hZ
      · rw [← hZ] at h1
        have h2 : ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q = 0 := by
          nlinarith
        rw [h2]
        linarith
      · have h3 : ‖V (ψ e) + y (ψ e)‖ ^ q *
            (k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0‖ ^ q * Au) ≤
            ‖V (ψ e) + y (ψ e)‖ ^ q * Bu := by nlinarith
        exact le_of_mul_le_mul_left h3 hZ
    exact (hgen q _ _ (by positivity) (rate_of_shadow hϑ0 hϑ1 hsh' hq hac
      ((hlo'.and (Eventually.of_forall hb)).mono fun k hk => ⟨hk.1, hk.2⟩))).mono fun k hk σ hσ =>
      ⟨(min_le_right _ _).trans (hk σ hσ).1, (hk σ hσ).2.1.trans (le_max_right _ _),
        (hk σ hσ).2.2.trans (le_max_right _ _)⟩

/-- **A periodic orbit at the strong resonance `1:4`.** Let `x_*`, `τ` and the Poincaré map `Π`
be as in `AndronovWittDegenerate.orbit_unstable_of_neimarkSacker` (`Π` on the section, `f(p) ≠ 0`,
`p = x_*(0)`), with `DΠ(p) = Mm` having the pair `μ, μ̄ = ±i` (`|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`) split
off by `V`, `W` (`A = Map.rotCLM μ`), the rest of the spectrum inside the unit circle
(`Lm = Mm − V A W` Schur stable), the expansion of order three (a **hypothesis**), the quadratic
candidate `H` and the third-order complex Taylor coefficients `g` of the planar polynomial
`A x + W(Π₂(γ, γ) + Π₃(γ, γ, γ))`, `γ = V x + H(x, x)`. With `c₁ = Map.nsCoeff μ g`,
`d = Map.r14Coeff μ g`: `|d| < |c₁|`, `Re(μ̄ c₁) < 0` ⇒ orbitally stable and attracting, with the
return rate `‖Πᵏ(p + e) − p‖² (1 + A k ‖e‖²) ≤ B ‖e‖²` for `‖e‖ < δ` (`rate_of_euclidMap`) and,
on an invariant surface `x ↦ p + V x + y(x)` of `Π` (`y − H(x, x) = O(‖x‖³)`, `W y = 0`), the
lower bound `‖V x + y x‖² ≤ B ‖Πᵏ(p + V x + y x) − p‖² (1 + B k ‖V x + y x‖²)`
(`surface_of_euclidMap`, `lower_rate_of_euclidMap`), off it the dichotomy of every start:
`‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` or `a ≤ k ‖Πᵏ(p + e) − p‖²` for large `k` (`dichotomy_of_euclidMap`),
in continuous time from every start `p + e`, `‖e‖ < δ`, exponential convergence to the orbit or
the two-sided rate `A ≤ σ ‖X σ − x_*(σ − t_k)‖² ≤ B` (`flow_dichotomy_of_poincareMap`), and in
continuous time, for every solution
`X` on `ℝ` from `p + V x + y x`, `0 < ‖x‖ < δ`, with the return times
`t_k = ∑_{j<k} τ(Πʲ(X 0))` (`Πᵏ(X 0) = X(t_k)`): `A ≤ σ ‖X σ − x_*(σ − t_k)‖² ≤ B` and
`σ · dist(X σ, x_*(ℝ))² ≤ B` on `[t_k, t_{k+1}]` for all large `k` (`flow_rate_of_surface`);
`Re(μ̄ c₁) > 0` ⇒ orbitally unstable (every `d`); `|c₁| < |d|` ⇒ orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance14_of_candidate (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (3 + 1))
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ)} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
      Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x))))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
      Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4) :
    (‖Map.r14Coeff μ g‖ < ‖Map.nsCoeff μ g‖ → (conj μ * Map.nsCoeff μ g).re < 0 →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) < ε) ∧
      (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < c →
          Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
      (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
        ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤
          B * ‖e‖ ^ 2) ∧
      (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
        (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
          ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
      (∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ X : ℝ → Fin n → ℝ,
        (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
        (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
          X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
        ((∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
          ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
              (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
            ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
              τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤ C' * Real.exp (-(l * σ)) ∧
            Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∨
        ∀ᶠ k : ℕ in atTop,
          ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
              (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
            A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
              τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
            σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
              τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
            σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B)) ∧
      ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
        (∀ x, W (y x) = 0) ∧
        (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
          xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
            y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
        (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
          ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
            (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
        ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → ∀ X : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
          (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
            X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
          ∀ᶠ k : ℕ in atTop,
            ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
              A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
              σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
              σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
    (0 < (conj μ * Map.nsCoeff μ g).re →
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
        ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) ∧
    (‖Map.nsCoeff μ g‖ < ‖Map.r14Coeff μ g‖ →
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
        ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨VE, WE, HE, PjE, m, ρ, C', hρ, hP', hPp', hMV', hWM', hWV', hm, hLm, hTay', hWH',
    hH', hσ', rfl, rfl, hHEa⟩ := euclid_data hPD hPp hMV hWM hWV hL hS hρ₀ hTay hWH hH hσ
  obtain ⟨hst, hun1, hun2⟩ :=
    resonance14_of_jet hμ h4 h2 hP' hPp' hMV' hWM' hWV' hm hLm hρ hTay' hWH' hH' hσ'
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨hmap, hup, hdiE, yE, hyE, hWyE, hinvE, δ, hδ, B, hB, hloE⟩ := hst a b
    obtain ⟨hyF, hinvF⟩ := surface_of_euclidMap (F := poincareMap hfK τ) (p := xs 0) (V := V)
      (W := W) (φ := fun x => H x x) (hyE.congr_left fun x => by rw [hHEa]) hinvE
    obtain ⟨δ', hδ', B', hB', hlo⟩ := lower_rate_of_euclidMap (F := poincareMap hfK τ)
      (p := xs 0) (V := V) (Q := fun _ => True) ⟨δ, hδ, B, hB, fun x hx _ => hloE x hx⟩
    refine ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap.1, orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap, rate_of_euclidMap hup, dichotomy_of_euclidMap hdiE,
      flow_dichotomy_of_poincareMap hfK hxs hT hr hsT (fun ξ hξ => (hsec ξ hξ).1) (q := 2)
        (by norm_num) (rate_of_euclidMap hup) (dichotomy_of_euclidMap hdiE),
      fun x => εE (yE x), hyF, hWyE, hinvF,
      ⟨δ', hδ', B', hB', fun x hx => hlo x hx trivial⟩, ?_⟩
    have hHt : Tendsto (fun x : ℝ² => H x x) (𝓝 0) (𝓝 0) :=
      (H.continuous₂.comp (continuous_id.prodMk continuous_id)).tendsto' 0 0 (by simp)
    obtain ⟨δc, hδc, Ac, hAc, Bc, hc⟩ := flow_rate_of_surface hfK hxs hT hr hsT
      (fun ξ hξ => (hsec ξ hξ).1)
      hWV (y := fun x => εE (yE x)) hWyE (N := 3) (by norm_num) hyF hHt (q := 2) (by norm_num)
      (Q := fun _ => True) (by
        obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hu⟩ := rate_of_euclidMap hup
        exact ⟨δu, hδu, Au, hAu, Bu, hBu, fun x _ hx _ => hu _ hx⟩) ⟨δ', hδ', B', hB', hlo⟩
    exact ⟨δc, hδc, Ac, hAc, Bc, fun x h0 hx => hc x h0 hx trivial⟩
  · exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
      (hun1 a)
  · exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
      (hun2 a)

/-- **A periodic orbit at the strong resonance `1:3` without `z̄²`.** In the setting of
`orbit_of_resonance14_of_candidate` with `μ³ = 1`, `μ ≠ 1` in place of `μ⁴ = 1`, `μ² ≠ 1`, and
`g₀₂ = 0`:
`Re(μ̄ c₁) < 0` ⇒ orbitally stable and attracting (with the return rates of
`orbit_of_resonance14_of_candidate`: upper for every return sequence, lower on the invariant
surface, and the two-sided rate in continuous time from the surface), `> 0` ⇒ orbitally
unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance13_cubic_of_candidate
    (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h3 : μ ^ 3 = 1) (h1 : μ ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (3 + 1))
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ)} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
      Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x))))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
      Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4)
    (hb : g 0 2 = 0) :
    ((conj μ * Map.nsCoeff μ g).re < 0 →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) < ε) ∧
      (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < c →
          Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
      (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
        ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤
          B * ‖e‖ ^ 2) ∧
      (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
        (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
          ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
      (∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ X : ℝ → Fin n → ℝ,
        (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
        (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
          X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
        ((∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
          ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
              (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
            ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
              τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤ C' * Real.exp (-(l * σ)) ∧
            Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∨
        ∀ᶠ k : ℕ in atTop,
          ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
              (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
            A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
              τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
            σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
              τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
            σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B)) ∧
      ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
        (∀ x, W (y x) = 0) ∧
        (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
          xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
            y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
        (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
          ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
            (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
        ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → ∀ X : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
          (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
            X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
          ∀ᶠ k : ℕ in atTop,
            ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
              A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
              σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
              σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
    (0 < (conj μ * Map.nsCoeff μ g).re →
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
        ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨VE, WE, HE, PjE, m, ρ, C', hρ, hP', hPp', hMV', hWM', hWV', hm, hLm, hTay', hWH',
    hH', hσ', rfl, rfl, hHEa⟩ := euclid_data hPD hPp hMV hWM hWV hL hS hρ₀ hTay hWH hH hσ
  obtain ⟨hst, hun⟩ :=
    resonance13_cubic_of_jet hμ h3 h1 hP' hPp' hMV' hWM' hWV' hm hLm hρ hTay' hWH' hH' hσ' hb
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨hmap, hup, hdiE, yE, hyE, hWyE, hinvE, δ, hδ, B, hB, hloE⟩ := hst a
    obtain ⟨hyF, hinvF⟩ := surface_of_euclidMap (F := poincareMap hfK τ) (p := xs 0) (V := V)
      (W := W) (φ := fun x => H x x) (hyE.congr_left fun x => by rw [hHEa]) hinvE
    obtain ⟨δ', hδ', B', hB', hlo⟩ := lower_rate_of_euclidMap (F := poincareMap hfK τ)
      (p := xs 0) (V := V) (Q := fun _ => True) ⟨δ, hδ, B, hB, fun x hx _ => hloE x hx⟩
    refine ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap.1, orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap, rate_of_euclidMap hup, dichotomy_of_euclidMap hdiE,
      flow_dichotomy_of_poincareMap hfK hxs hT hr hsT (fun ξ hξ => (hsec ξ hξ).1) (q := 2)
        (by norm_num) (rate_of_euclidMap hup) (dichotomy_of_euclidMap hdiE),
      fun x => εE (yE x), hyF, hWyE, hinvF,
      ⟨δ', hδ', B', hB', fun x hx => hlo x hx trivial⟩, ?_⟩
    have hHt : Tendsto (fun x : ℝ² => H x x) (𝓝 0) (𝓝 0) :=
      (H.continuous₂.comp (continuous_id.prodMk continuous_id)).tendsto' 0 0 (by simp)
    obtain ⟨δc, hδc, Ac, hAc, Bc, hc⟩ := flow_rate_of_surface hfK hxs hT hr hsT
      (fun ξ hξ => (hsec ξ hξ).1)
      hWV (y := fun x => εE (yE x)) hWyE (N := 3) (by norm_num) hyF hHt (q := 2) (by norm_num)
      (Q := fun _ => True) (by
        obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hu⟩ := rate_of_euclidMap hup
        exact ⟨δu, hδu, Au, hAu, Bu, hBu, fun x _ hx _ => hu _ hx⟩) ⟨δ', hδ', B', hB', hlo⟩
    exact ⟨δc, hδc, Ac, hAc, Bc, fun x h0 hx => hc x h0 hx trivial⟩
  · exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
      (hun a)

/-- **A periodic orbit at the strong resonance `1:4`, with the quadratic candidate
constructed.** Under the hypotheses of `orbit_of_resonance14_of_candidate` without `H`, `g`:
there is a bilinear `H` (`W H(x, x) = 0`) solving `H(A x, A x) − Lm H(x, x) = Q Π₂(V x, V x)`
(`NeimarkSackerReduction.exists_bilin_homological`; no non-resonance is needed), and for it,
with `g` the third-order complex Taylor coefficients of the planar polynomial
`A x + W(Π₂(γ, γ) + Π₃(γ, γ, γ))`, `γ = V x + H(x, x)`: `|d| < |c₁|`, `Re(μ̄ c₁) < 0` ⇒
orbitally stable and attracting (with the return rates of `orbit_of_resonance14_of_candidate`);
`Re(μ̄ c₁) > 0` ⇒ orbitally unstable; `|c₁| < |d|` ⇒ orbitally
unstable (`c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g`). -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance14 (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (h2 : μ ^ 2 ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (3 + 1)) :
    ∃ H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ), (∀ x, W (H x x) = 0) ∧
      (∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
        Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x)))) ∧
      ∀ g : ℕ → ℕ → ℂ, (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
          Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
            (fun x => ‖x‖ ^ 4) →
        (‖Map.r14Coeff μ g‖ < ‖Map.nsCoeff μ g‖ → (conj μ * Map.nsCoeff μ g).re < 0 →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
            ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤
              B * ‖e‖ ^ 2) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
            (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
          (∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ X : ℝ → Fin n → ℝ,
            (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
            (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
              X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
            ((∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤ C' * Real.exp (-(l * σ)) ∧
                Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∨
            ∀ᶠ k : ℕ in atTop,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B)) ∧
          ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
              xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
                y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
            (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
            ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ∀ᶠ k : ℕ in atTop,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                  σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                  σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
        (0 < (conj μ * Map.nsCoeff μ g).re →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) ∧
        (‖Map.nsCoeff μ g‖ < ‖Map.r14Coeff μ g‖ →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨hAn, hAs⟩ := NeimarkSackerReduction.rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set Qf : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.id ℝ (Fin n → ℝ) - V.comp W
    with hQf
  set R : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ) :=
    ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) (Fin n → ℝ) Qf).comp
      (DegenerateFlipOrbit.bilin (Pj 2))).bilinearComp V V with hR
  have hRa : ∀ x y, R x y = DegenerateFlipOrbit.bilin (Pj 2) (V x) (V y) -
      V (W (DegenerateFlipOrbit.bilin (Pj 2) (V x) (V y))) := fun x y => by simp [hR, hQf]
  obtain ⟨H, hH⟩ := NeimarkSackerReduction.exists_bilin_homological
    (L := (Matrix.toLin' Lm).toContinuousLinearMap) (NeimarkSackerReduction.pow_toLin_norm_small hS)
    hAn hAs R
  have hWL : ∀ e, W (Lm *ᵥ e) = 0 := fun e => by rw [hL, map_sub, hWM, hWV, sub_self]
  have hW : ∀ x y, W (H x y) = 0 := by
    have hA' : ∀ x y, W (H (A x) (A y)) = 0 := fun x y => by
      have := congrArg W (hH x y)
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
      rwa [map_sub, hWL, sub_zero, hRa, map_sub, hWV, sub_self] at this
    intro x y
    obtain ⟨x', rfl⟩ := hAs x
    obtain ⟨y', rfl⟩ := hAs y
    exact hA' x' y'
  have hHd : ∀ x, H (A x) (A x) - Lm *ᵥ H x x =
      Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x))) := fun x => by
    have := hH x x
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
    rw [this, hRa, DegenerateFlipOrbit.bilin_diag]
  exact ⟨H, fun x => hW x x, hHd, fun g hσ => orbit_of_resonance14_of_candidate hfK hxs hT
    hper hne hr hsT hsec hPp hPD hμ h4 h2 hMV hWM hWV hL hS hρ₀ hTay (fun x => hW x x) hHd hσ⟩

/-- **A periodic orbit at the strong resonance `1:3` without `z̄²`, with the quadratic candidate
constructed.** Under the hypotheses of `orbit_of_resonance13_cubic_of_candidate` without `H`,
`g`: there is `H` as in `orbit_of_resonance14`, and for it, if `g₀₂ = 0`, `Re(μ̄ c₁) < 0` ⇒
orbitally stable and attracting (with the return rates of `orbit_of_resonance14_of_candidate`),
`> 0` ⇒ orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance13_cubic (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h3 : μ ^ 3 = 1)
    (h1 : μ ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (3 + 1)) :
    ∃ H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ), (∀ x, W (H x x) = 0) ∧
      (∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
        Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x)))) ∧
      ∀ g : ℕ → ℕ → ℂ, (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x + H x x) +
          Pj 3 (fun _ => V x + H x x))) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
            (fun x => ‖x‖ ^ 4) →
        g 0 2 = 0 →
        ((conj μ * Map.nsCoeff μ g).re < 0 →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
            ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2 * (1 + A * k * ‖e‖ ^ 2) ≤
              B * ‖e‖ ^ 2) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
            (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
          (∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ X : ℝ → Fin n → ℝ,
            (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
            (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
              X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
            ((∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤ C' * Real.exp (-(l * σ)) ∧
                Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∨
            ∀ᶠ k : ℕ in atTop,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B)) ∧
          ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
              xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
                y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
            (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
            ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ∀ᶠ k : ℕ in atTop,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                  σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                  σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
        (0 < (conj μ * Map.nsCoeff μ g).re →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨hAn, hAs⟩ := NeimarkSackerReduction.rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set Qf : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.id ℝ (Fin n → ℝ) - V.comp W
    with hQf
  set R : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ) :=
    ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) (Fin n → ℝ) Qf).comp
      (DegenerateFlipOrbit.bilin (Pj 2))).bilinearComp V V with hR
  have hRa : ∀ x y, R x y = DegenerateFlipOrbit.bilin (Pj 2) (V x) (V y) -
      V (W (DegenerateFlipOrbit.bilin (Pj 2) (V x) (V y))) := fun x y => by simp [hR, hQf]
  obtain ⟨H, hH⟩ := NeimarkSackerReduction.exists_bilin_homological
    (L := (Matrix.toLin' Lm).toContinuousLinearMap) (NeimarkSackerReduction.pow_toLin_norm_small hS)
    hAn hAs R
  have hWL : ∀ e, W (Lm *ᵥ e) = 0 := fun e => by rw [hL, map_sub, hWM, hWV, sub_self]
  have hW : ∀ x y, W (H x y) = 0 := by
    have hA' : ∀ x y, W (H (A x) (A y)) = 0 := fun x y => by
      have := congrArg W (hH x y)
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
      rwa [map_sub, hWL, sub_zero, hRa, map_sub, hWV, sub_self] at this
    intro x y
    obtain ⟨x', rfl⟩ := hAs x
    obtain ⟨y', rfl⟩ := hAs y
    exact hA' x' y'
  have hHd : ∀ x, H (A x) (A x) - Lm *ᵥ H x x =
      Pj 2 (fun _ => V x) - V (W (Pj 2 (fun _ => V x))) := fun x => by
    have := hH x x
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
    rw [this, hRa, DegenerateFlipOrbit.bilin_diag]
  exact ⟨H, fun x => hW x x, hHd, fun g hσ hb => orbit_of_resonance13_cubic_of_candidate hfK
    hxs hT hper hne hr hsT hsec hPp hPD hμ h3 h1 hMV hWM hWV hL hS hρ₀ hTay (fun x => hW x x) hHd
    hσ hb⟩

set_option maxHeartbeats 1000000 in
/-- **A periodic orbit at the strong resonance `1:3` with `g₀₂ ≠ 0` is orbitally unstable.** Let
`x_*`, `τ`, `Π` be as in `orbit_of_resonance14_of_candidate` with `μ³ = 1`, `μ ≠ 1`, the
splitting `V`, `W`,
`Lm` Schur stable, and only the expansion of order two
`‖Π(p + e) − p − Mm e − Π₂(e, e)‖ ≤ C ‖e‖³` (a **hypothesis**). If the planar polynomial
`A x + W Π₂(V x, V x)` has in the complex coordinate the Taylor polynomial `nsJet μ g` to second
order with `g₀₂ ≠ 0`, the orbit is orbitally unstable (`resonance13_unstable_of_jet`). -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_resonance13 (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h3 : μ ^ 3 = 1) (h1 : μ ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 2, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (2 + 1))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (Pj 2 (fun _ => V x))) -
      Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 3)
    (hb : g 0 2 ≠ 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨ρ, C', hρ, hP', hPp', hTay'⟩ :=
    NeimarkSackerReduction.euclidMap_expansion hPD hPp hρ₀ hTay
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set A := Map.rotCLM μ with hA
  set VE : ℝ² →L[ℝ] ℝⁿ := εS.comp V with hVE
  set WE : ℝⁿ →L[ℝ] ℝ² := W.comp εL with hWE
  set PjE := conjSeries ε.symm Pj with hPjE
  have hop : ∀ y, Linear.op Mm y = ε.symm (Mm *ᵥ ε y) := fun y => rfl
  have hVEa : ∀ x, VE x = ε.symm (V x) := fun x => rfl
  have hWEa : ∀ y, WE y = W (ε y) := fun y => rfl
  have hPjEa : ∀ j (z : Fin n → ℝ), PjE j (fun _ => ε.symm z) = ε.symm (Pj j (fun _ => z)) :=
    fun j z => by
      rw [hPjE, conjSeries_apply, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearEquiv.apply_symm_apply]
  have hMV' : ∀ x, Linear.op Mm (VE x) = VE (A x) := fun x => by
    rw [hop, hVEa, ContinuousLinearEquiv.apply_symm_apply, hMV]; rfl
  have hWM' : ∀ e, WE (Linear.op Mm e) = A (WE e) := fun e => by
    rw [hWEa, hop, ContinuousLinearEquiv.apply_symm_apply, hWM]; rfl
  have hWV' : ∀ x, WE (VE x) = x := fun x => by
    rw [hWEa, hVEa, ContinuousLinearEquiv.apply_symm_apply, hWV]
  have hLop : Linear.op Lm = NeimarkSackerReduction.pairDeflate (Linear.op Mm) VE WE A := by
    ext1 y
    rw [NeimarkSackerReduction.pairDeflate_apply, hop, hVEa, hWEa]
    show ε.symm (Lm *ᵥ ε y) = _
    rw [hL, map_sub]
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hLop] at hLm
  have hσ' : (fun x : ℝ² => Map.cplx (A x + WE (PjE 2 (fun _ => VE x))) -
      Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    refine hσ.congr_left fun x => ?_
    rw [hVEa, hPjEa, hWEa, ContinuousLinearEquiv.apply_symm_apply]
  exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
    (resonance13_unstable_of_jet hμ h3 h1 hP' hPp' hMV' hWM' hWV' hm hLm hρ hTay' hσ' hb)

end Orbit

end powerlib.Periodic.StrongResonanceReduction
