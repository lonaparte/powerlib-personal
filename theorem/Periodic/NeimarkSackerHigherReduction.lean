import theorem.Periodic.AndronovWittDegenerateField
import theorem.Map.NeimarkSackerRate

/-! # A pair of critical multipliers at every order: the reduction to the centre plane

`theorem/Map/NeimarkSackerHigher.lean` decides a planar map with multipliers `μ, μ̄`
(`|μ| = 1`) at every order `N` by the first nonvanishing radial coefficient of its resonant
normal form. This module transfers that verdict to a fixed point of a map on `ℝⁿ` with the
critical pair split off and the rest of the spectrum inside the unit circle, and to a periodic
orbit through its Poincaré map, also from the field, on the model of
`theorem/Periodic/NeimarkSackerReduction.lean` (order three).

* **The map on `ℝⁿ`** (`neimarkSacker_higher_of_candidate`): for a candidate surface
  `x ↦ p + V x + φ(x)` with defect `O(‖x‖^N)` the restricted map on the centre manifold is the
  planar map along the candidate up to `O(‖x‖^{N+1})`
  (`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor` with `q = N`); a
  complex polynomial expansion `Pf` of that planar map is a hypothesis; `Pf` has a normal form
  (`Map.NeimarkSackerHigher.exists_normalForm`), and **every** normal form of `Pf` supplied by
  the caller decides `P` (`Map.NeimarkSackerRate.conj_of_expansion`,
  `Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`, the reduction principle).
* **The periodic orbit** (`orbit_of_neimarkSacker_higher`): the same in the coordinates
  `Fin n → ℝ` for the Poincaré map `Π`, with the defect and the planar expansion stated for the
  Taylor polynomial `T = jetPoly Mm Π N` of `Π` (the remainder of `Π − T` along the candidate is
  `O(‖x‖^{N+1})` and `φ` is Lipschitz near `0`), the verdicts transferred by
  `AndronovWittCritical.orbit_stable_of_poincareMap`, `orbit_attracts_of_poincareMap`,
  `orbit_unstable_of_poincareMap`.
* **From the field** (`orbit_of_neimarkSacker_higher_field`): `f` of class `C^{N+1}`,
  `Mm = sectionMatrix M f(p)`, `Πⱼ = PoincareMapJet.poincareJet f x_* T j`
  (`AndronovWittDegenerateField.exists_jet_poincareMap`).

Scope.
* The normal form is supplied by the caller (as in `NeimarkSackerRateReduction`): the theorems
  assert that `Pf` has one and give the verdict for every normal form `U, a, K` of `Pf`
  (`U − z` of order two, `a₀ = μ`, `U ∘ Pf − nfPoly a K ∘ U = O(|z|^{N+1})`), so a caller who
  knows one in closed form reads its radial coefficients directly, without comparing them with
  those of another normal form (`Map.NeimarkSackerEscape.radialCoeff_unique`).
* The map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)`; periodic orbits of `ẋ = f(x)` on
  `Fin n → ℝ` under the hypotheses of `theorem/Periodic/AndronovWittDegenerate.lean` (a global
  Lipschitz bound, a return time, the section). The spectral hypothesis is the splitting
  `(V, W)` with `A = rotCLM μ` and the deflated map of norm below one (resp. `Lm` Schur stable);
  non-resonance `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`.
* The candidate `φ` of order `N` (defect `O(‖x‖^N)`) and the complex expansion `Pf` of the planar
  map along it are **hypotheses** here. They exist at every order (a polynomial `φ` of degree
  `N − 1` solving the homological equations `φ_j(A x) − L φ_j(x) = (known)` degree by degree, and
  the partial sum of the planar map along it); the verdicts with both constructed are
  `theorem/Periodic/NeimarkSackerJetCandidate.lean` (`exists_neimarkSacker_higher`,
  `orbit_of_neimarkSacker_higher_constructed`, `orbit_of_neimarkSacker_higher_field_constructed`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7, §5.4 (centre
manifolds of maps, the restricted map), Ch. 9 (the second Lyapunov coefficient of maps); Carr,
*Applications of Centre Manifold Theory* (1981), Ch. 2; the open items of
`theorem/Periodic/NeimarkSackerReduction.lean` ("`Re(μ̄ c₁) = 0` is not decided") and
`theorem/Periodic/AndronovWittDegenerate.lean` ("A vanishing coefficient at the order of the
expansion is not decided"); wave-14 brief H5e, item 3 (the normal form supplied by the caller).

Results.
* `neimarkSacker_higher_of_candidate` — the map on `ℝⁿ`.
* `jetMap` (the Taylor polynomial `M e + ∑_{2 ≤ j ≤ N} Pⱼ(e, …, e)` of a map on a normed space),
  `jetPoly` (`jetMap` of a matrix), `jetPoly_apply`, `euclid_candidate` (the hypotheses on a map
  of `Fin n → ℝ` read on `ℝⁿ`), `orbit_of_neimarkSacker_higher` — the periodic orbit from its
  Poincaré map.
* `orbit_of_neimarkSacker_higher_field` — from a field of class `C^{N+1}`.

Corrections.
None: an extension (the complex pair beyond the first Lyapunov coefficient).

Family and connection conclusions.
None: static evidence on maps and autonomous ODEs.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Periodic.NeimarkSackerHigherReduction

open NeimarkSackerReduction Map.NeimarkSackerHigher

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The Taylor polynomial of a map -/

section JetMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor polynomial `T(e) = M e + ∑_{2 ≤ j ≤ N} Pⱼ(e, …, e)` of order `N`. -/
def jetMap (M : E →L[ℝ] E) (Pj : FormalMultilinearSeries ℝ E E) (N : ℕ) (e : E) : E :=
  M e + ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)

end JetMap
local notation "εE" => EuclideanSpace.equiv (Fin n) ℝ

/-! ## A fixed point of a map on `ℝⁿ` -/

section MapLevel

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- **A pair of critical multipliers of a map on `ℝⁿ` at every order.** Let `P : ℝⁿ → ℝⁿ` fix
`p` with strict derivative `M`, `|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`, `V`, `W` split off the
centre plane with `A = rotCLM μ` (`M V = V A`, `W M = A W`, `W V = I`, a power of `M − V A W` of
norm below one), the expansion of order `N` of `P`, and a candidate surface
`x ↦ p + V x + φ(x)` (`φ(0) = 0`, `Dφ(0) = 0`, `W φ = 0`) with defect `O(‖x‖^N)`. If the planar
map along the candidate has the complex expansion
`cplx (W(P(p + V x + φ x) − p)) = Pf(cplx x) + O(‖x‖^{N+1})` (`Pf = μ z + O(|z|²)` a polynomial
in `z, z̄`), then `Pf` has a normal form (`Map.NeimarkSackerHigher.exists_normalForm`), and
**every** normal form `U, a, K` of `Pf` supplied by the caller (`U − z` of order two, `a₀ = μ`,
`U ∘ Pf − nfPoly a K ∘ U = O(|z|^{N+1})`) decides `P`: for every `j` with `2j + 1 ≤ N` and
`ρ₁ = … = ρ_{j−1} = 0` (`ρᵢ = radialCoeff a K i`), `ρ_j < 0` ⇒ `p` is locally asymptotically
stable, `ρ_j > 0` ⇒ unstable (the restricted map of
`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`,
`Map.NeimarkSackerRate.conj_of_expansion` and
`Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`). -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_higher_of_candidate {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (N + 1))
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧
      (∀ k, N ≤ 2 * k → a k = 0) ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
    ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
      a 0 = μ →
      (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        (radialCoeff a K j < 0 → Map.LocalAsymptoticStable P p) ∧
          (0 < radialCoeff a K j → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨r, hrO, hLAS, hLS, -⟩ := exists_reduced_map_of_candidate_pair_taylor (q := N) hP hPp
    hMV hWM hWV hAn hAs hm hLm hρ₀ hTay hφ hφ0 hWφ hN hD
  have hF : (fun x : ℝ² => Map.cplx (r x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := by
    have h1 : (fun x : ℝ² => Map.cplx (r x) - Map.cplx (W (P (p + (V x + φ x)) - p))) =O[𝓝 0]
        fun x => ‖x‖ ^ (N + 1) := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans hrO
      rw [one_mul, ← Map.cplx_sub, Map.norm_cplx]
    exact (h1.add hs).congr_left fun x => by ring
  obtain ⟨U, a, hU, ha0, haz, R, hR, hid⟩ := exists_normalForm hμ hN hres hPf
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hconjP : (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ (N + 1) := by
    simp_rw [hid]; exact isBigO_ev hR hz tendsto_id
  refine ⟨⟨U, a, hU, ha0, haz, hconjP⟩, fun U a K hU ha0 hconj j hj hjN hρ => ?_⟩
  -- the normal form supplied by the caller decides the restricted map
  obtain ⟨hstep, hconj'⟩ := Map.NeimarkSackerRate.conj_of_expansion hPf hF hU hconj
  have hv := neimarkSacker_of_normalForm hμ hU ha0 hstep hconj' hj hjN hρ
  exact ⟨fun h => hLAS (hv.1 h), fun h hP' => hv.2 h (hLS.mpr hP')⟩

end MapLevel

/-! ## A periodic orbit -/

section OrbitLevel

open Set Matrix Function PoincareSection AndronovWittCritical PoincareMapJet FlowDerivative
  FlipOrbit FoldReduction FlipReduction
open scoped Matrix.Norms.Operator

variable {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-- The Taylor polynomial `T(e) = Mm e + ∑_{2 ≤ j ≤ N} Πⱼ(e, …, e)` of order `N` of a map on
`Fin n → ℝ` with derivative matrix `Mm`: `jetMap` of `Mm` read as a linear map. -/
abbrev jetPoly (Mm : Matrix (Fin n) (Fin n) ℝ)
    (Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)) (N : ℕ) : (Fin n → ℝ) → Fin n → ℝ :=
  jetMap (Matrix.toLin' Mm).toContinuousLinearMap Pj N

/-- `jetPoly Mm Π N e = Mm e + ∑_{2 ≤ j ≤ N} Πⱼ(e, …, e)`. -/
@[tmio T, powerlib_foundation] theorem jetPoly_apply (Mm : Matrix (Fin n) (Fin n) ℝ)
    (Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)) (N : ℕ) (e : Fin n → ℝ) :
    jetPoly Mm Pj N e = Mm *ᵥ e + ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e) :=
  rfl

/-- **A map of `Fin n → ℝ` read on `ℝⁿ`.** The hypotheses of `orbit_of_neimarkSacker_higher` on a
map `F` of `Fin n → ℝ` (a Poincaré map in coordinates) give, through `ε = EuclideanSpace.equiv`,
those of `neimarkSacker_higher_of_candidate` for `euclidMap F` at `ε⁻¹ p` with `ε⁻¹ ∘ V`, `W ∘ ε`,
`ε⁻¹ ∘ φ`: a power of the deflated map of norm below one, the expansion of order `N`, the
splitting, the candidate, its defect `O(‖x‖^N)` and the planar expansion `O(‖x‖^{N+1})`. -/
@[tmio T, powerlib_foundation] theorem euclid_candidate {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ} (hPp : F p = p)
    (hPD : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) {μ : ℂ} {N : ℕ}
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1))
    {φ : ℝ² → (Fin n → ℝ)} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] (Fin n → ℝ)) 0)
    (hφ0 : φ 0 = 0) (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => jetPoly Mm Pj N (V x + φ x) - V (W (jetPoly Mm Pj N (V x + φ x))) -
      φ (W (jetPoly Mm Pj N (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ}
    (hs : (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj N (V x + φ x))) - ev Pf (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) :
    ∃ (m : ℕ) (ρ C' : ℝ), 0 < m ∧
      ‖pairDeflate (Linear.op Mm) (((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V)
        (W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ))) (Map.rotCLM μ) ^ m‖ < 1 ∧ 0 < ρ ∧
      HasStrictFDerivAt (euclidMap F) (Linear.op Mm) ((εE).symm p) ∧
      euclidMap F ((εE).symm p) = (εE).symm p ∧
      (∀ e, ‖e‖ ≤ ρ → ‖euclidMap F ((εE).symm p + e) - (εE).symm p - Linear.op Mm e -
        ∑ j ∈ Finset.Icc 2 N, conjSeries (εE).symm Pj j (fun _ => e)‖ ≤ C' * ‖e‖ ^ (N + 1)) ∧
      (∀ x, Linear.op Mm ((((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) x) =
        (((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) (Map.rotCLM μ x)) ∧
      (∀ e, (W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ))) (Linear.op Mm e) =
        Map.rotCLM μ ((W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ))) e)) ∧
      (∀ x, (W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ)))
        ((((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) x) = x) ∧
      HasStrictFDerivAt (fun x => (εE).symm (φ x)) (0 : ℝ² →L[ℝ] ℝⁿ) 0 ∧
      (fun x => (εE).symm (φ x)) 0 = 0 ∧
      (∀ x, (W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ))) ((fun x => (εE).symm (φ x)) x) = 0) ∧
      (fun x : ℝ² => pairProj (((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V)
          (W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ)))
          (euclidMap F ((εE).symm p + ((((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) x +
            (fun x => (εE).symm (φ x)) x)) - (εE).symm p) -
        (fun x => (εE).symm (φ x)) ((W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ)))
          (euclidMap F ((εE).symm p + ((((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) x +
            (fun x => (εE).symm (φ x)) x)) - (εE).symm p))) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧
      (fun x : ℝ² => Map.cplx ((W.comp (εE : ℝⁿ →L[ℝ] (Fin n → ℝ)))
          (euclidMap F ((εE).symm p + ((((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) x +
            (fun x => (εE).symm (φ x)) x)) - (εE).symm p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
        (fun x => ‖x‖ ^ (N + 1)) := by
  obtain ⟨ρ, C', hρ, hP', hPp', hTay'⟩ :=
    NeimarkSackerReduction.euclidMap_expansion hPD hPp hρ₀ hTay
  obtain ⟨-, ⟨m, hm, hLm⟩, hMV', hWM', hWV'⟩ := euclid_splitting hMV hWM hWV hL hS
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set A := Map.rotCLM μ with hA
  set VE : ℝ² →L[ℝ] ℝⁿ := εS.comp V with hVE
  set WE : ℝⁿ →L[ℝ] ℝ² := W.comp εL with hWE
  set φE : ℝ² → ℝⁿ := fun x => ε.symm (φ x) with hφE
  have hVEa : ∀ x, VE x = ε.symm (V x) := fun x => rfl
  have hWEa : ∀ y, WE y = W (ε y) := fun y => rfl
  -- the candidate on `ℝⁿ`
  have hφE' : HasStrictFDerivAt φE (0 : ℝ² →L[ℝ] ℝⁿ) 0 := by
    have h := (ε.symm.hasStrictFDerivAt (x := φ 0)).comp (0 : ℝ²) hφ
    simpa [hφE] using h
  have hφE0 : φE 0 = 0 := by simp [hφE, hφ0]
  have hWφE : ∀ x, WE (φE x) = 0 := fun x => by
    rw [hWEa, hφE]; simp only [ContinuousLinearEquiv.apply_symm_apply]; exact hWφ x
  -- the Poincaré map along the candidate, read on `Fin n → ℝ`
  have hPME : ∀ x, euclidMap F (ε.symm p + (VE x + φE x)) - ε.symm p =
      ε.symm (F (p + (V x + φ x)) - p) := fun x => by
    show ε.symm (F (ε (ε.symm p + (VE x + φE x)))) - ε.symm p = _
    rw [hVEa, hφE, map_add, map_add, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, map_sub]
  -- the remainder of the jet along the candidate
  set Rm : ℝ² → (Fin n → ℝ) := fun x => F (p + (V x + φ x)) - p - jetPoly Mm Pj N (V x + φ x)
    with hRm
  have hx : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ := (isBigO_refl _ _).norm_right
  have hφO : φ =O[𝓝 0] fun x => ‖x‖ := by
    have h1 := hφ.hasFDerivAt.isLittleO
    have h2 : φ =O[𝓝 0] fun x : ℝ² => x := by
      refine (h1.isBigO.congr_left fun x => ?_).congr_right fun x => ?_ <;> simp [hφ0]
    exact h2.norm_right
  have hγ : (fun x : ℝ² => V x + φ x) =O[𝓝 0] fun x => ‖x‖ :=
    ((V.isBigO_comp _ _).trans hx).add hφO
  have hRO : Rm =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) := by
    have hT' : ∀ e, ‖e‖ ≤ ρ₀ → ‖(fun e => F (p + e) - p - Mm *ᵥ e) e -
        ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1) := fun e he => hTay e he
    have := FoldReduction.isBigO_taylor_order hρ₀ hT' tendsto_norm_zero hγ
    refine this.congr_left fun x => ?_
    simp only [hRm, jetPoly_apply]
    abel
  -- `φ` is Lipschitz near `0`
  obtain ⟨Kφ, sφ, hsφ, hLip⟩ := hφ.exists_lipschitzOnWith
  have hJ0 : Tendsto (fun x : ℝ² => W (jetPoly Mm Pj N (V x + φ x))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun e : Fin n → ℝ => W (jetPoly Mm Pj N e) := by
      simp only [jetPoly_apply]
      fun_prop
    have h0 : W (jetPoly Mm Pj N 0) = 0 := by
      rw [jetPoly_apply, Matrix.mulVec_zero, zero_add, Finset.sum_eq_zero, map_zero]
      intro j hj
      have hj2 : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
      exact (Pj j).map_coord_zero (⟨0, hj2⟩ : Fin j) rfl
    have hγ0 : Tendsto (fun x : ℝ² => V x + φ x) (𝓝 0) (𝓝 0) :=
      hγ.trans_tendsto tendsto_norm_zero
    have := (hc.tendsto 0).comp hγ0
    rw [h0] at this
    exact this
  have hWR0 : Tendsto (fun x : ℝ² => W (Rm x)) (𝓝 0) (𝓝 0) := by
    have := (W.isBigO_comp _ _).trans hRO |>.trans_tendsto
      (by simpa using (tendsto_norm_zero (E := ℝ²)).pow (N + 1))
    exact this
  have hφdiff : (fun x : ℝ² => φ (W (F (p + (V x + φ x)) - p)) -
      φ (W (jetPoly Mm Pj N (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) := by
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), W (jetPoly Mm Pj N (V x + φ x)) ∈ sφ ∧
        W (jetPoly Mm Pj N (V x + φ x)) + W (Rm x) ∈ sφ := by
      have h1 := hJ0 hsφ
      have h2 := (hJ0.add hWR0) (by simpa using hsφ)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, by simpa using hx2⟩
    refine (IsBigO.of_bound Kφ ?_).trans ((W.isBigO_comp _ _).trans hRO)
    filter_upwards [hev] with x hx
    have he : W (F (p + (V x + φ x)) - p) = W (jetPoly Mm Pj N (V x + φ x)) + W (Rm x) := by
      rw [← map_add]; congr 1; simp only [hRm]; abel
    rw [he]
    have := hLip.norm_sub_le hx.2 hx.1
    rw [add_sub_cancel_left] at this
    simpa using this
  -- the defect of `Π` along the candidate
  have hDPM : (fun x : ℝ² => (F (p + (V x + φ x)) - p) - V (W (F (p + (V x + φ x)) - p)) -
      φ (W (F (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ N := by
    have h1 : (fun x : ℝ² => Rm x - V (W (Rm x))) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) :=
      hRO.sub ((V.isBigO_comp _ _).trans ((W.isBigO_comp _ _).trans hRO))
    have h2 := (h1.sub hφdiff).trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
      (Nat.le_succ N))
    refine (hD.add h2).congr_left fun x => ?_
    have he : F (p + (V x + φ x)) - p = jetPoly Mm Pj N (V x + φ x) + Rm x := by
      simp only [hRm]; abel
    rw [he, map_add, map_add]
    abel
  have hDE : (fun x : ℝ² => pairProj VE WE (euclidMap F (ε.symm p + (VE x + φE x)) - ε.symm p) -
      φE (WE (euclidMap F (ε.symm p + (VE x + φE x)) - ε.symm p))) =O[𝓝 0]
      fun x => ‖x‖ ^ N := by
    refine ((εS.isBigO_comp _ _).trans hDPM).congr_left fun x => ?_
    rw [hPME, pairProj_apply, hWEa, hVEa, hφE]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_sub, hεS]
    rfl
  have hsE : (fun x : ℝ² => Map.cplx (WE (euclidMap F (ε.symm p + (VE x + φE x)) - ε.symm p)) -
      ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) := by
    have h1 : (fun x : ℝ² => Map.cplx (W (Rm x))) =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) :=
      (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, one_mul])).trans
        ((W.isBigO_comp _ _).trans hRO)
    refine (hs.add h1).congr_left fun x => ?_
    rw [hPME, hWEa, ContinuousLinearEquiv.apply_symm_apply]
    have he : F (p + (V x + φ x)) - p = jetPoly Mm Pj N (V x + φ x) + Rm x := by
      simp only [hRm]; abel
    rw [he, map_add, Map.cplx_add]
    ring
  exact ⟨m, ρ, C', hm, hLm, hρ, hP', hPp', hTay', hMV', hWM', hWV', hφE', hφE0, hWφE, hDE, hsE⟩

/-- **A complex pair of critical multipliers of a periodic orbit at every order.** Let `x_*`,
`τ` and the Poincaré map `Π` be as in `AndronovWittDegenerate.orbit_of_neimarkSacker` (`Π` on
the section, `f(p) ≠ 0`, `p = x_*(0)`), `DΠ(p) = Mm` with the centre plane split off by `V`, `W`
(`A = rotCLM μ`, `|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`, `Lm = Mm − V A W` Schur stable), the
expansion of order `N` of `Π` (a **hypothesis**) with Taylor polynomial `T = jetPoly Mm Π N`, a
candidate `φ` (`φ(0) = 0`, `Dφ(0) = 0`, `W φ = 0`) whose defect for `T`,
`Q T(V x + φ x) − φ(W T(V x + φ x))`, is `O(‖x‖^N)`, and a polynomial `Pf = μ z + O(|z|²)` with
`cplx (W T(V x + φ x)) = Pf(cplx x) + O(‖x‖^{N+1})`. Then `Pf` has a normal form, and every
normal form `U, a, K` of `Pf` supplied by the caller decides the orbit: for `2j + 1 ≤ N` with
`ρ₁ = … = ρ_{j−1} = 0`, `ρ_j < 0` ⇒ `Π` locally asymptotically stable at `p` and the orbit
orbitally stable and attracting, `ρ_j > 0` ⇒ `Π` unstable at `p` and the orbit orbitally
unstable (`Π` read on `ℝⁿ` by `euclidMap`). -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_higher (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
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
      ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1))
    {φ : ℝ² → (Fin n → ℝ)} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] (Fin n → ℝ)) 0)
    (hφ0 : φ 0 = 0) (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => jetPoly Mm Pj N (V x + φ x) - V (W (jetPoly Mm Pj N (V x + φ x))) -
      φ (W (jetPoly Mm Pj N (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj N (V x + φ x))) - ev Pf (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) :
    (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧
      (∀ k, N ≤ 2 * k → a k = 0) ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
    ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
      a 0 = μ →
      (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        (radialCoeff a K j < 0 →
          Map.LocalAsymptoticStable (euclidMap (poincareMap hfK τ))
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
        (0 < radialCoeff a K j →
          Map.Unstable (euclidMap (poincareMap hfK τ))
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨m, ρ, C', hm, hLm, hρ, hP', hPp', hTay', hMV', hWM', hWV', hφE', hφE0, hWφE, hDE,
    hsE⟩ := euclid_candidate hPp hPD hMV hWM hWV hL hS hρ₀ hTay hφ hφ0 hWφ hD hs
  obtain ⟨hNF, hv⟩ := neimarkSacker_higher_of_candidate hμ hN hres hP'
    hPp' hMV' hWM' hWV' hm hLm hρ hTay' hφE' hφE0 hWφE hDE hPf hsE
  refine ⟨hNF, fun U a K hU ha0 hconj j hj hjN hρ' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hmap := (hv U a K hU ha0 hconj j hj hjN hρ').1 h
    exact ⟨hmap, orbit_stable_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap.1, orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
        hmap⟩
  · exact ⟨(hv U a K hU ha0 hconj j hj hjN hρ').2 h, orbit_unstable_of_poincareMap hfK hxs hT
      hper hne hr hsT hsec hPp hPD.hasFDerivAt ((hv U a K hU ha0 hconj j hj hjN hρ').2 h)⟩

/-- **A complex pair of critical multipliers at every order, from the field.**
`orbit_of_neimarkSacker_higher` for `f` of class `C^{N+1}`, `Mm = sectionMatrix M f(p)`
(`M` the monodromy) and `Πⱼ = PoincareMapJet.poincareJet f x_* T j`: the expansion of the
Poincaré map is derived from the field (`AndronovWittDegenerateField.exists_jet_poincareMap`;
the return time `τ`, the section property, `Π p = p`, `DΠ(p) = Mm` and the expansion of
`Π = poincareMap τ` are exposed, so that the verdicts on `Π` can be stated), and for a
candidate `φ` with defect `O(‖x‖^N)` for the Taylor polynomial and the complex expansion `Pf` of
the planar map along it, the first nonvanishing radial coefficient of every
normal form of `Pf` supplied by the caller decides `Π` at `p` and the orbit. -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_higher_field {N : ℕ}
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
      V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {φ : ℝ² → (Fin n → ℝ)} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] (Fin n → ℝ)) 0)
    (hφ0 : φ 0 = 0) (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² =>
      jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) N (V x + φ x) -
        V (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) N (V x + φ x))) -
        φ (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) N (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs)
      T 0) (f (xs 0))) (poincareJet f xs T) N (V x + φ x))) - ev Pf (Map.cplx x))
        =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) :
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
    (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧
      (∀ k, N ≤ 2 * k → a k = 0) ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
    ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
      a 0 = μ →
      (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        (radialCoeff a K j < 0 →
          Map.LocalAsymptoticStable (euclidMap (poincareMap hfK τ))
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
        (0 < radialCoeff a K j →
          Map.Unstable (euclidMap (poincareMap hfK τ))
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    AndronovWittDegenerateField.exists_jet_poincareMap (N := N) hf hfK hxs hT hper hne hN
  refine ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨C, ρ, hρ, hTay⟩, ?_⟩
  exact orbit_of_neimarkSacker_higher hfK hxs hT hper hne hr hsT hsec hPp hPD hμ hN hres hMV hWM
    hWV hL hS hρ hTay hφ hφ0 hWφ hD hPf hs

end OrbitLevel

end powerlib.Periodic.NeimarkSackerHigherReduction
