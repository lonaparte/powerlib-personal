import theorem.Map.Defs
import Mathlib.Topology.Connected.Clopen

/-! # The Ważewski principle for maps along a connected family of starts

An orbit that stays forever in a set `S` is often found by a topological exit argument rather
than by a contraction: the starts whose orbits leave `S` through one exit set `L` and those
whose orbits leave it through another exit set `R` form two disjoint open sets of starts, so a
connected family of starts that meets both cannot be covered by them, and some start of the
family never leaves `S`.

* **The exit argument** (`exists_stay_of_exits`): let `F : X → X` be continuous, `γ : Y → X`
  continuous and `s ⊆ Y` preconnected; let `L`, `R ⊆ X` be open; let every point of every orbit
  `Fʲ(γ t)`, `t ∈ s`, lie in `S`, `L` or `R`; let no orbit from `γ(s)` meet both `L` and `R`;
  and let the orbit of some `γ t₀` meet `L` and the orbit of some `γ t₁` meet `R` (`t₀, t₁ ∈ s`).
  Then some `t ∈ s` has `Fʲ(γ t) ∈ S` for every `j`. The starts whose orbits meet `L`,
  `⋃ⱼ (Fʲ ∘ γ)⁻¹(L)`, and those whose orbits meet `R` are open (continuity of the iterates),
  disjoint on `s` and both meet `s`; preconnectedness forbids that they cover `s`.

Scope.
* Topological spaces; `F` continuous on all of `X` (a map continuous only near a fixed point is
  restricted to an invariant neighbourhood, or its exit sets are taken inside a ball the orbits
  do not leave). The exit sets need not be absorbing: the hypothesis is only that no orbit from
  the family meets both. The theorem gives existence, not uniqueness, of a start that stays.
* Intended use: the strong resonance `1:4` on the band `|d| = |c₁|`
  (`theorem/Map/StrongResonanceBoundary.lean`), where the orbits that stay in the closed sectors
  around the fast ray are characterized (`StrongResonanceBoundary.resonance14_boundary_dichotomy`)
  but their existence beyond `0` is not proved; on either side of one sector the off-sector
  region lies in a different sign class of `Re u`, `Im u` (rotating-frame coordinate `u`), and
  these classes would be the exit sets. The quantitative part of that application (forward
  invariance of each sign class, continuity of `F` and of the normal-form coordinate) is not
  formalized here.
* Generic; nothing here describes a physical system (foundation).

Source: T. Ważewski, *Sur un principe topologique de l'examen de l'allure asymptotique des
intégrales des équations différentielles ordinaires*, Ann. Soc. Polon. Math. 20 (1947); C. Conley,
*Isolated Invariant Sets and the Morse Index* (1978), §II.

Results.
* **`exists_stay_of_exits`** — a connected family of starts meeting two disjoint exit sets has a
  start whose orbit never leaves `S`.

Corrections.
None.

Family and connection conclusions.
None: static evidence on maps (orbits of a continuous self-map).
-/

namespace powerlib.Map.Wazewski

open Set Function

/-- **The Ważewski principle along a connected family of starts.** Let `F : X → X` and
`γ : Y → X` be continuous, `s ⊆ Y` preconnected, `L`, `R ⊆ X` open, and `S ⊆ X` such that every
point `Fʲ(γ t)` of an orbit from `γ(s)` lies in `S ∪ L ∪ R`. If no orbit from `γ(s)` meets both
`L` and `R`, the orbit of some `γ t₀` meets `L` and the orbit of some `γ t₁` meets `R`
(`t₀, t₁ ∈ s`), then some `t ∈ s` has `Fʲ(γ t) ∈ S` for every `j`: the starts whose orbits meet
`L` (resp. `R`) form the open set `⋃ⱼ (Fʲ ∘ γ)⁻¹(L)` (resp. `R`), these two sets are disjoint on
`s` and both meet `s`, so they cannot cover the preconnected `s`. -/
@[tmio T, powerlib_foundation] theorem exists_stay_of_exits {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : X → X} (hF : Continuous F) {γ : Y → X} (hγ : Continuous γ)
    {s : Set Y} (hs : IsPreconnected s) {S L R : Set X} (hL : IsOpen L) (hR : IsOpen R)
    (hcov : ∀ t ∈ s, ∀ j : ℕ, F^[j] (γ t) ∈ S ∨ F^[j] (γ t) ∈ L ∨ F^[j] (γ t) ∈ R)
    (hLR : ∀ t ∈ s, ∀ i j : ℕ, F^[i] (γ t) ∈ L → F^[j] (γ t) ∉ R)
    {t₀ t₁ : Y} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) (h₀ : ∃ j : ℕ, F^[j] (γ t₀) ∈ L)
    (h₁ : ∃ j : ℕ, F^[j] (γ t₁) ∈ R) :
    ∃ t ∈ s, ∀ j : ℕ, F^[j] (γ t) ∈ S := by
  set u := ⋃ j : ℕ, (F^[j] ∘ γ) ⁻¹' L with hu
  set v := ⋃ j : ℕ, (F^[j] ∘ γ) ⁻¹' R with hv
  have hit : ∀ j : ℕ, Continuous (F^[j] ∘ γ) := fun j => (hF.iterate j).comp hγ
  have hu' : IsOpen u := isOpen_iUnion fun j => hL.preimage (hit j)
  have hv' : IsOpen v := isOpen_iUnion fun j => hR.preimage (hit j)
  by_contra hno
  push Not at hno
  have hsub : s ⊆ u ∪ v := by
    intro t ht
    obtain ⟨j, hj⟩ := hno t ht
    rcases hcov t ht j with h | h | h
    · exact absurd h hj
    · exact Or.inl (mem_iUnion.2 ⟨j, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  obtain ⟨j₀, hj₀⟩ := h₀
  obtain ⟨j₁, hj₁⟩ := h₁
  obtain ⟨t, hts, htu, htv⟩ := hs u v hu' hv' hsub ⟨t₀, ht₀, mem_iUnion.2 ⟨j₀, hj₀⟩⟩
    ⟨t₁, ht₁, mem_iUnion.2 ⟨j₁, hj₁⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 htu
  obtain ⟨j, hj⟩ := mem_iUnion.1 htv
  exact hLR t hts i j hi hj

end powerlib.Map.Wazewski
