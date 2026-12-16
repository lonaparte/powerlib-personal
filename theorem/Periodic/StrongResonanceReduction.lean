import theorem.Periodic.AndronovWittDegenerate
import theorem.Map.StrongResonance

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
  surface are `≍ k^{−1/2}` (`surface_of_euclidMap`, `lower_rate_of_euclidMap`).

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
  rate in general (an orbit on the strong stable fibre converges geometrically). Not stated: a
  rate in continuous time (`ReturnRate.rate_between_returns` needs the two-sided rate at the
  returns, solutions on all of `ℝ` and flight times read off `τ` along the orbit). At `1:4`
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
`AndronovWittCritical.orbit_unstable_of_poincareMap`.

Results.
* `candidate_jet`, `exists_candidate` — the restricted map along the quadratic candidate.
* `resonance14_of_jet`, `exists_resonance14`, `resonance13_cubic_of_jet`,
  `resonance13_unstable_of_jet` — the fixed point on `ℝⁿ`.
* `rate_of_euclidMap`, `surface_of_euclidMap`, `lower_rate_of_euclidMap` — a rate, an invariant
  surface and a lower rate along it of `FlipOrbit.euclidMap F` read for `F`.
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
                B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2))) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨hD, hs⟩ := candidate_jet hMV hWM hWV hρ₀ hTay hWH hH
  obtain ⟨r, hrO, hLAS, hLS, y, hy, -, hWy, -, -, hrate, ρ', hρ', hcj, -⟩ :=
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
    ⟨ρ', hρ', fun x hx => ?_⟩, fun h => hrate h 2 (by norm_num)⟩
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
`‖Pᵏ(p + V x + y x) − p‖ ≍ k^{−1/2}` there. -/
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
  obtain ⟨hup, hlo⟩ := hrate hP'.1
  exact ⟨hP', hup ⟨δ, hδ, A, hA, B, hB, fun x hx k => (hrB x hx k).1⟩, y, hy, hWy, hinv,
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
  obtain ⟨hup, hlo⟩ := hrate hP'.1
  exact ⟨hP', hup ⟨δ, hδ, A, hA, B, hB, fun x hx k => (hrB x hx k).1⟩, y, hy, hWy, hinv,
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
(`surface_of_euclidMap`, `lower_rate_of_euclidMap`);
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
      ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
        (∀ x, W (y x) = 0) ∧
        (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
          xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
            y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
        ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
          ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
            (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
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
  · obtain ⟨hmap, hup, yE, hyE, hWyE, hinvE, δ, hδ, B, hB, hloE⟩ := hst a b
    obtain ⟨hyF, hinvF⟩ := surface_of_euclidMap (F := poincareMap hfK τ) (p := xs 0) (V := V)
      (W := W) (φ := fun x => H x x) (hyE.congr_left fun x => by rw [hHEa]) hinvE
    obtain ⟨δ', hδ', B', hB', hlo⟩ := lower_rate_of_euclidMap (F := poincareMap hfK τ)
      (p := xs 0) (V := V) (Q := fun _ => True) ⟨δ, hδ, B, hB, fun x hx _ => hloE x hx⟩
    exact ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap.1, orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap, rate_of_euclidMap hup, fun x => εE (yE x), hyF, hWyE, hinvF, δ', hδ', B', hB',
      fun x hx => hlo x hx trivial⟩
  · exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
      (hun1 a)
  · exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
      (hun2 a)

/-- **A periodic orbit at the strong resonance `1:3` without `z̄²`.** In the setting of
`orbit_of_resonance14_of_candidate` with `μ³ = 1`, `μ ≠ 1` in place of `μ⁴ = 1`, `μ² ≠ 1`, and
`g₀₂ = 0`:
`Re(μ̄ c₁) < 0` ⇒ orbitally stable and attracting (with the return rates of
`orbit_of_resonance14_of_candidate`: upper for every return sequence, lower on the invariant
surface), `> 0` ⇒ orbitally unstable. -/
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
      ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
        (∀ x, W (y x) = 0) ∧
        (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
          xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
            y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
        ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
          ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
            (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
    (0 < (conj μ * Map.nsCoeff μ g).re →
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
        ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨VE, WE, HE, PjE, m, ρ, C', hρ, hP', hPp', hMV', hWM', hWV', hm, hLm, hTay', hWH',
    hH', hσ', rfl, rfl, hHEa⟩ := euclid_data hPD hPp hMV hWM hWV hL hS hρ₀ hTay hWH hH hσ
  obtain ⟨hst, hun⟩ :=
    resonance13_cubic_of_jet hμ h3 h1 hP' hPp' hMV' hWM' hWV' hm hLm hρ hTay' hWH' hH' hσ' hb
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨hmap, hup, yE, hyE, hWyE, hinvE, δ, hδ, B, hB, hloE⟩ := hst a
    obtain ⟨hyF, hinvF⟩ := surface_of_euclidMap (F := poincareMap hfK τ) (p := xs 0) (V := V)
      (W := W) (φ := fun x => H x x) (hyE.congr_left fun x => by rw [hHEa]) hinvE
    obtain ⟨δ', hδ', B', hB', hlo⟩ := lower_rate_of_euclidMap (F := poincareMap hfK τ)
      (p := xs 0) (V := V) (Q := fun _ => True) ⟨δ, hδ, B, hB, fun x hx _ => hloE x hx⟩
    exact ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap.1, orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap, rate_of_euclidMap hup, fun x => εE (yE x), hyF, hWyE, hinvF, δ', hδ', B', hB',
      fun x hx => hlo x hx trivial⟩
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
          ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
              xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
                y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
            ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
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
          ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - H x x) =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
              xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
                y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
            ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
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
