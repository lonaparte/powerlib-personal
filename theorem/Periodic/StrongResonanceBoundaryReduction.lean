import theorem.Periodic.NeimarkSackerJetCandidate
import theorem.Map.StrongResonanceNormalForm

/-! # Strong resonance `1:4` on the band `|d| = |c₁|` for a map on `ℝⁿ`

`theorem/Map/StrongResonanceNormalForm.lean` decides the band `ℓ₁ < 0`, `|d| = |c₁|` of the
strong resonance `1:4` for a planar map from its Taylor polynomial `Pf` of degree five
(`StrongResonanceNormalForm.resonance14_boundary_of_jet`), and
`theorem/Periodic/StrongResonanceReduction.lean` transfers the cubic `1:4` verdicts from a map on
`ℝⁿ` through the restriction to a centre manifold, with the planar jet of order three only. This
module transfers the fifth-order verdict: the restriction of
`theorem/Periodic/NeimarkSackerReduction.lean` along a candidate surface of order five gives the
planar map up to `O(‖x‖⁶)`.

* **With the candidate and the planar expansion as hypotheses**
  (`resonance14_boundary_of_candidate`): `P : ℝⁿ → ℝⁿ` fixes `p` with a critical pair `μ = ±i`
  (`|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`) split off by `V`, `W` (`A = rotCLM μ`, a power of the deflated
  map of norm below one), the expansion of order five, a candidate `x ↦ p + V x + φ(x)` with
  defect `O(‖x‖⁵)` and `cplx(W(P(p + V x + φ x) − p)) = Pf(cplx x) + O(‖x‖⁶)`. The restricted map
  `r` (`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor` with `q = 5`) has the
  same planar expansion, and `StrongResonanceNormalForm.resonance14_boundary_of_jet` decides `r`,
  hence `P` (the reduction principle: `r` LAS ⇒ `P` LAS, `r` LS ⇔ `P` LS). The cubic quantities
  are the closed formulas `c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g` of `Map.resonance14`
  (`StrongResonanceNormalForm.nf14Coeff_cubic`, `gⱼₖ = Pf.coeff (mono j k)`); the fifth-order
  ones are `nf14Coeff μ Pf 3 2`, `1 4`, `5 0`: `ℓ₁ = Re(μ̄ c₁) < 0`, `|d| = |c₁|`,
  `Λ = r14BoundaryCoeff c₁ d c₂ e₁ e₀ > 0` ⇒ `p` locally asymptotically stable, `Λ < 0` ⇒
  unstable.
* **With the candidate constructed** (`exists_resonance14_boundary`): the polynomial candidate
  `φ = ∑_{2 ≤ j ≤ 4} Hⱼ(x, …, x)` of `NeimarkSackerJetCandidate.exists_pairJetCandidate` (no
  non-resonance is needed for it) and a complex expansion `Pf` of the planar Taylor polynomial
  `W T(V x + φ x)` (`T = jetMap M Pj 5`) exist, and every such `Pf` decides `P` as above
  (`NeimarkSackerJetCandidate.candidate_of_jetMap` reads the hypotheses on `T` as hypotheses on
  `P`).

Scope.
* The map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)`; the expansion of order five of `P` at
  `p` is a hypothesis; the spectral hypothesis is the splitting `(V, W)` with `A = rotCLM μ` and
  the deflated map of norm below one after some power.
* Periodic orbits (the Poincaré map read on `Fin n → ℝ`, as in
  `NeimarkSackerHigherReduction.orbit_of_neimarkSacker_higher`) are not treated here; the
  conversion would be `NeimarkSackerHigherReduction.euclid_candidate` and
  `AndronovWittCritical.orbit_stable_of_poincareMap`, `orbit_attracts_of_poincareMap`,
  `orbit_unstable_of_poincareMap`. `Λ = 0` and the band `ℓ₁ = 0` are not decided (as in the plane:
  `theorem/Map/StrongResonanceDegenerate.lean`).
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §35;
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 (centre manifolds of maps),
§9.5.4; the open item of `theorem/Map/StrongResonanceNormalForm.lean` (Scope: "the fifth-order
planar jet of the restricted map is not formalized").

Results.
* **`resonance14_boundary_of_candidate`** — the map on `ℝⁿ`, candidate and `Pf` given.
* **`exists_resonance14_boundary`** — the map on `ℝⁿ`, candidate and `Pf` constructed.

Corrections.
None: an extension (the band `|d| = |c₁|` on `ℝⁿ`).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Periodic.StrongResonanceBoundaryReduction

open NeimarkSackerReduction Map.NeimarkSackerHigher NeimarkSackerJetCandidate
open Map.StrongResonanceNormalForm Map.StrongResonanceBoundary
open Map.NeimarkSackerFirstCoeff (mono)

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- **The strong resonance `1:4` of a map on `ℝⁿ` on the band `|d| = |c₁|`.** Let `P : ℝⁿ → ℝⁿ`
fix `p` with strict derivative `M`, `|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`, `V`, `W` split off the centre
plane with `A = rotCLM μ` (`M V = V A`, `W M = A W`, `W V = I`, a power of `M − V A W` of norm
below one), the expansion of order five of `P`, a candidate `x ↦ p + V x + φ(x)` (`φ(0) = 0`,
`Dφ(0) = 0`, `W φ = 0`) with defect `O(‖x‖⁵)` and the planar expansion
`cplx(W(P(p + V x + φ x) − p)) = Pf(cplx x) + O(‖x‖⁶)` (`Pf = μ z + O(|z|²)`, coefficients
`gⱼₖ`). With `c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g` and the fifth-order coefficients
`nf14Coeff μ Pf 3 2`, `1 4`, `5 0`: if `ℓ₁ = Re(μ̄ c₁) < 0` and `|d| = |c₁|`, then `Λ > 0` ⇒ `p`
is locally asymptotically stable and `Λ < 0` ⇒ `p` is unstable
(`Λ = r14BoundaryCoeff c₁ d c₂ e₁ e₀`; the restricted map of
`exists_reduced_map_of_candidate_pair_taylor` and
`StrongResonanceNormalForm.resonance14_boundary_of_jet`). -/
@[tmio T, powerlib_foundation] theorem resonance14_boundary_of_candidate {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 6)
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ 5)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 6)
    (hl : (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re < 0)
    (hdc : ‖Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))‖ =
      ‖Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))‖) :
    (0 < r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
        (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
        (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) → Map.LocalAsymptoticStable P p) ∧
      (r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
        (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
        (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨r, hrO, hLAS, hLS, -⟩ := exists_reduced_map_of_candidate_pair_taylor (q := 5) hP hPp
    hMV hWM hWV hAn hAs hm hLm hρ₀ hTay hφ hφ0 hWφ (by norm_num) hD
  have hF : (fun x : ℝ² => Map.cplx (r x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 6 := by
    have h1 : (fun x : ℝ² => Map.cplx (r x) - Map.cplx (W (P (p + (V x + φ x)) - p))) =O[𝓝 0]
        fun x => ‖x‖ ^ (5 + 1) := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans hrO
      rw [one_mul, ← Map.cplx_sub, Map.norm_cplx]
    exact (h1.add hs).congr_left fun x => by ring
  obtain ⟨hc, hd⟩ := nf14Coeff_cubic hμ h4 h2 hPf
  rw [← hc] at hl hdc ⊢
  rw [← hd] at hdc ⊢
  obtain ⟨hst, hun⟩ := resonance14_boundary_of_jet hμ h4 h2 hPf hF hl hdc
  exact ⟨fun h => hLAS (hst h), fun h hP' => hun h (hLS.mpr hP')⟩

/-- **The strong resonance `1:4` of a map on `ℝⁿ` on the band `|d| = |c₁|`, with the candidate
constructed.** Under the hypotheses of `resonance14_boundary_of_candidate` without the candidate
and the planar expansion (Taylor polynomial `T = jetMap M Pj 5`): there are `j`-linear `Hⱼ`
(`W Hⱼ = 0`) whose candidate `φ = pairJetGraph H 5` has defect `O(‖x‖⁵)` for `T`
(`NeimarkSackerJetCandidate.exists_pairJetCandidate`), the planar polynomial `W T(V x + φ x)` has
a complex expansion `Pf = μ z + O(|z|²)` to order five
(`NeimarkSackerJetCandidate.exists_cplx_expansion`), and for every such `Pf`, with
`c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g`, `ℓ₁ = Re(μ̄ c₁) < 0` and `|d| = |c₁|`:
`Λ > 0` ⇒ `p` locally asymptotically stable, `Λ < 0` ⇒ unstable. -/
@[tmio T, powerlib_foundation] theorem exists_resonance14_boundary {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 6) :
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) ℝⁿ,
      (∀ j v, W (H j v) = 0) ∧
      (fun x : ℝ² => jetMap M Pj 5 (V x + pairJetGraph H 5 x) -
        V (W (jetMap M Pj 5 (V x + pairJetGraph H 5 x))) -
        pairJetGraph H 5 (W (jetMap M Pj 5 (V x + pairJetGraph H 5 x)))) =O[𝓝 0]
          (fun x => ‖x‖ ^ 5) ∧
      (∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) ∧
        (fun x : ℝ² => Map.cplx (W (jetMap M Pj 5 (V x + pairJetGraph H 5 x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 6) ∧
      ∀ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) →
        (fun x : ℝ² => Map.cplx (W (jetMap M Pj 5 (V x + pairJetGraph H 5 x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ 6) →
        (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re < 0 →
        ‖Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))‖ =
          ‖Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))‖ →
        (0 < r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
            (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) → Map.LocalAsymptoticStable P p) ∧
          (r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
            (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  have hT := analyticAt_jetMap M Pj 5 0
  have hT0 := jetMap_zero M Pj 5
  have hTM := hasFDerivAt_jetMap M Pj 5
  obtain ⟨H, hWH, hD⟩ := exists_pairJetCandidate hT hT0 hTM hMV hWM hWV hAn hAs
    (pow_norm_small hLm) 5
  obtain ⟨hσa, hσ0, hσd⟩ := planar_along_candidate hT hT0 hTM hWM hWV H 5
  refine ⟨H, hWH, hD, exists_cplx_expansion hσa hσ0 hσd (by norm_num), fun Pf hPf hs hl hdc => ?_⟩
  obtain ⟨hDP, hsP⟩ := candidate_of_jetMap hWM hWV hρ₀ hTay H hD hs
  exact resonance14_boundary_of_candidate hμ h4 h2 hP hPp hMV hWM hWV hm hLm hρ₀ hTay
    (hasStrictFDerivAt_pairJetGraph H 5) (pairJetGraph_zero H 5) (W_pairJetGraph H 5 hWH) hDP hPf
    hsP hl hdc

end powerlib.Periodic.StrongResonanceBoundaryReduction
