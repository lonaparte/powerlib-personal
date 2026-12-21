import theorem.Periodic.NeimarkSackerJetCandidate
import theorem.Map.StrongResonanceNormalForm
import theorem.Periodic.StrongResonanceReduction

/-! # Strong resonance `1:4` on the band `|d| = |c₁|` for a map on `ℝⁿ` and a periodic orbit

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
  `Λ = r14BoundaryCoeff c₁ d c₂ e₁ e₀ > 0` ⇒ `p` locally asymptotically stable, with the upper
  rate `‖Pᵏ(p + e) − p‖⁴ (1 + A k ‖e‖⁴) ≤ B ‖e‖⁴` for every orbit near `p` (`O(k^{−1/4})`; the
  planar rate of `StrongResonanceBoundary.resonance14_boundary` transferred by
  `ReducedMapRate.rate_of_reduced`, part of the reduction package) and, on the invariant surface
  `x ↦ p + V x + y(x)` (`y − φ = O(‖x‖⁵)`), the lower rate
  `‖V x + y x‖² ≤ B ‖Pᵏ(p + V x + y x) − p‖² (1 + B k ‖V x + y x‖²)` (`≳ k^{−1/2}`), and, for
  every `λ > 0`, `‖V x + y x‖⁴ ≤ B ‖Pᵏ(p + V x + y x) − p‖⁴ (1 + B k ‖V x + y x‖⁴)`
  (`≳ k^{−1/4}`) for the `x` off the sector around the fast ray, read in the constructed
  normal-form coordinate `U = ev (nfSeq μ Pf 4).1 ∘ cplx` of the restricted map:
  `λ · quartic (−c₁/d) (U x) ≤ quartic (μ² c̄₁/d) (U x)` (the sector rate of
  `StrongResonanceBoundary.resonance14_boundary`, transferred along the surface by
  `ReducedMapRate.rate_of_reduced`), while the starts on the surface whose returns stay in the
  closed sector (`quartic (μ² c̄₁/d) (U (W(Pʲ(p + V x + y x) − p))) ≤ λ · quartic (−c₁/d) (…)`
  for every `j`) decay like `k^{−1/2}`:
  `‖Pᵏ(p + V x + y x) − p‖² (1 + A k ‖V x + y x‖²) ≤ B ‖V x + y x‖²`; off the surface every
  start `p + e` near `p` converges geometrically (`‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖`) or has
  `a ≤ k ‖Pᵏ(p + e) − p‖²` for large `k` (`ReducedMapRate.dichotomy_of_reduced`, the asymptotic
  phase), and the asymptotic phase `ψ` is exposed: `‖ψ e‖ ≤ C ‖e‖`,
  `‖Pᵏ(p + e) − Pᵏ(p + V(ψ e) + y(ψ e))‖ ≤ C ϑᵏ ‖e‖`, and the geometric branch holds iff
  `ψ e = 0`; on the surface every start either has returns that stay in a closed sector around the
  fast ray or keeps `a ≤ k ‖Pᵏ(p + V x + y x) − p‖⁴` for large `k`, and
  `liminf k^{1/4} ‖Pᵏ(p + V x + y x) − p‖ > 0` holds exactly when the returns are not eventually
  in every closed sector, the others being `≍ k^{−1/2}`
  (`StrongResonanceBoundary.resonance14_boundary_dichotomy` read along the surface by
  `ReducedMapRate.surface_orbit_of_reduced`); `Λ < 0` ⇒ unstable.
* **With the candidate constructed** (`exists_resonance14_boundary`): the polynomial candidate
  `φ = ∑_{2 ≤ j ≤ 4} Hⱼ(x, …, x)` of `NeimarkSackerJetCandidate.exists_pairJetCandidate` (no
  non-resonance is needed for it) and a complex expansion `Pf` of the planar Taylor polynomial
  `W T(V x + φ x)` (`T = jetMap M Pj 5`) exist, and every such `Pf` decides `P` as above
  (`NeimarkSackerJetCandidate.candidate_of_jetMap` reads the hypotheses on `T` as hypotheses on
  `P`).
* **A periodic orbit** (`orbit_of_resonance14_boundary`, with the candidate and `Pf` given for
  the Taylor polynomial `T = jetPoly Mm Π 5` of the Poincaré map `Π` read on `Fin n → ℝ`;
  `orbit_of_resonance14_boundary_constructed`, with them constructed): the same verdict for the
  orbit, `Λ > 0` ⇒ orbitally stable and attracting, with the return rate
  `‖Πᵏ(p + e) − p‖⁴ (1 + A k ‖e‖⁴) ≤ B ‖e‖⁴` (`O(k^{−1/4})`,
  `StrongResonanceReduction.rate_of_euclidMap`) and, on an invariant surface `x ↦ p + V x + y(x)`
  of `Π` (`y − φ = O(‖x‖⁵)`, `W y = 0`), the lower rates of the map on `ℝⁿ` read on
  `Fin n → ℝ`: `≳ k^{−1/2}` from every point of the surface and `≳ k^{−1/4}` off every sector
  around the fast ray (`StrongResonanceReduction.surface_of_euclidMap`,
  `StrongResonanceReduction.lower_rate_of_euclidMap`), off the surface the dichotomy of every
  start (geometric convergence or `≳ k^{−1/2}`, `StrongResonanceReduction.dichotomy_of_euclidMap`),
  and off every sector around the fast ray the two-sided
  rate `σ ‖X σ − x_*(σ − t_k)‖⁴ ≍ 1` in continuous time for the solutions on `ℝ` from the
  surface (`StrongResonanceReduction.flow_rate_of_surface`); the starts on the surface whose
  returns stay in a closed sector around the fast ray have `‖Πᵏ(p + V x + y x) − p‖ = O(k^{−1/2})`
  on `Fin n → ℝ` (`StrongResonanceReduction.upper_rate_of_euclidMap`), so `≍ k^{−1/2}` with the
  lower rate on the surface, and the two-sided rate `σ ‖X σ − x_*(σ − t_k)‖² ≍ 1` in continuous
  time, while every other start on the surface keeps `a ≤ k ‖Πᵏ(p + V x + y x) − p‖⁴` for large
  `k` (`StrongResonanceReduction.surface_dichotomy_of_euclidMap`) and then has the two-sided rate
  `σ ‖X σ − x_*(σ − t_k)‖⁴ ≍ 1` in continuous time
  (`StrongResonanceReduction.flow_dichotomy_of_surface`); the exact-rate characterization is read
  on `Fin n → ℝ` (`StrongResonanceReduction.surface_char_of_euclidMap`: the returns are eventually
  in every closed sector around the fast ray ⟺ no `a > 0` with `a ≤ k ‖Πᵏ(p + V x + y x) − p‖⁴`
  for large `k`, and then `k ‖Πᵏ(p + V x + y x) − p‖² ≤ b` for every `k`, `a`, `b` uniform), and
  in continuous time every start `x ≠ 0` on the surface has `σ ‖X σ − x_*(σ − t_k)‖² ≍ 1`
  (returns eventually in every closed sector) or `σ ‖X σ − x_*(σ − t_k)‖⁴ ≍ 1` (the others)
  (`StrongResonanceReduction.flow_char_of_surface`); off the surface, the asymptotic phase `ψ`
  and its shadowing are read on `Fin n → ℝ` (`StrongResonanceReduction.shadow_of_euclidMap`), and
  every solution `X` on `ℝ` from `p + e` near `p` converges exponentially (`ψ e = 0`), or has
  `σ ‖X σ − x_*(σ − t_k)‖² ≍ 1` (`ψ e ≠ 0` and the returns from the shadowed point
  `p + V(ψ e) + y(ψ e)` are eventually in every closed sector), or has
  `σ ‖X σ − x_*(σ − t_k)‖⁴ ≍ 1` (the others), the case being read on the returns of `p + e`
  (geometric decay iff `ψ e = 0`; `a ≤ k ‖Πᵏ(p + e) − p‖⁴` eventually iff the sector condition
  fails) (`StrongResonanceReduction.flow_char_of_shadow`);
  `Λ < 0` ⇒ orbitally unstable
  (`NeimarkSackerHigherReduction.euclid_candidate`,
  `AndronovWittCritical.orbit_stable_of_poincareMap`, `orbit_attracts_of_poincareMap`,
  `orbit_unstable_of_poincareMap`); from a field of class `C⁶`
  (`orbit_of_resonance14_boundary_field`, `Mm = sectionMatrix M f(p)`,
  `Πⱼ = PoincareMapJet.poincareJet f x_* T j`), with the return time `τ` and the Poincaré map
  exposed and all the rates above for them.

Scope.
* The map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)`; the expansion of order five of `P` at
  `p` is a hypothesis; the spectral hypothesis is the splitting `(V, W)` with `A = rotCLM μ` and
  the deflated map of norm below one after some power.
* Periodic orbits: the expansion of order five of the Poincaré map `Π` is a hypothesis in
  `orbit_of_resonance14_boundary`, `orbit_of_resonance14_boundary_constructed`, and is derived
  from a field of class `C⁶` in `orbit_of_resonance14_boundary_field`
  (`AndronovWittDegenerateField.exists_jet_poincareMap`). `Λ = 0` and the band `ℓ₁ = 0` are not
  decided (as in the plane: `theorem/Map/StrongResonanceDegenerate.lean`). At the orbit: the
  lower rates of the returns hold on the invariant surface of `Π` uniformly (off it only
  eventually: an orbit on the strong stable fibre converges geometrically, the others keep
  `a ≤ k ‖Πᵏ(p + e) − p‖²` from an index that depends on the start, with `a` uniform; uniform
  `k^{−1/4}` is false even on the surface: `StrongResonanceBoundary.r14Example_fast_ray`). In
  continuous time: the two-sided rate `k^{−1/4}` for the starts on the surface off a sector around
  the fast ray, and the two-sided rate `k^{−1/2}` for the starts on the surface whose returns stay
  in a closed sector around the fast ray. A start on the surface whose returns leave the closed
  sector at some return falls under the dichotomy of
  `StrongResonanceBoundary.resonance14_boundary_dichotomy` from that return on; this is stated for
  the map on `ℝⁿ` (`resonance14_boundary_of_candidate`,
  `exists_resonance14_boundary`, with the exact-rate characterization), for the returns on
  `Fin n → ℝ` (the orbit theorems: the dichotomy for every `λ` and the exact-rate
  characterization) and in continuous time (the orbit theorems: for every `λ`, returns that stay
  in the closed sector or the two-sided rate `k^{−1/4}`; for every start `x ≠ 0` on the surface,
  the two-sided rate `k^{−1/2}` or `k^{−1/4}`, decided by whether the returns are eventually in
  every closed sector). No constant depends on the start: the lower constant of the dichotomy
  for one `λ` and its continuous-time `A`, `B`
  (`StrongResonanceBoundary.resonance14_boundary_dichotomy`, first part;
  `StrongResonanceReduction.flow_dichotomy_of_surface`), and those of the exact-rate
  characterization: the lower constant of
  `a ≤ k ‖Πᵏ(p + V x + y x) − p‖⁴` (returns not eventually in every closed sector), the bound
  `k ‖Πᵏ(p + V x + y x) − p‖² ≤ b` for every `k` (the others) and the continuous-time constants
  `A`, `B` are uniform on a ball (`StrongResonanceBoundary.resonance14_boundary_dichotomy`,
  second part; `StrongResonanceReduction.flow_char_of_surface`). Only the threshold in `k`
  depends on the start, and it cannot be uniform
  (`Map.AlgebraicRate.tendsto_threshold_of_lower_rate`,
  `ReturnRate.tendsto_threshold_between_returns`).
  Starts off the invariant surface: the asymptotic phase `ψ` (`ReducedMapRate.dichotomy_of_reduced`:
  geometric iff `ψ e = 0`) is exposed, and the continuous-time rate of `p + e` is that of the
  shadowed point `p + V(ψ e) + y(ψ e)` of the surface (exponential, `k^{−1/2}` or `k^{−1/4}`); which
  case holds is also read on the returns of `p + e` itself: `ψ e = 0` iff
  `‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` for every `k`, and the returns from `p + V(ψ e) + y(ψ e)` fail to
  be eventually in every closed sector iff `a ≤ k ‖Πᵏ(p + e) − p‖⁴` for large `k`, some `a > 0`;
  the continuous-time constants `A`, `B` are uniform in `e`
  (`StrongResonanceReduction.flow_char_of_shadow`).
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §35;
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 (centre manifolds of maps),
§9.5.4; the open item of `theorem/Map/StrongResonanceNormalForm.lean` (Scope: "the fifth-order
planar jet of the restricted map is not formalized").

Results.
* **`resonance14_boundary_of_candidate`** — the map on `ℝⁿ`, candidate and `Pf` given.
* **`exists_resonance14_boundary`** — the map on `ℝⁿ`, candidate and `Pf` constructed.
* **`orbit_of_resonance14_boundary`**, **`orbit_of_resonance14_boundary_constructed`**,
  **`orbit_of_resonance14_boundary_field`** — the periodic orbit through its Poincaré map.

Corrections.
None: an extension (the band `|d| = |c₁|` on `ℝⁿ`).

Family and connection conclusions.
None: static evidence on maps and on autonomous ODEs (orbital stability of a periodic orbit).
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Periodic.StrongResonanceBoundaryReduction

open NeimarkSackerReduction Map.NeimarkSackerHigher NeimarkSackerJetCandidate
open NeimarkSackerHigherReduction (jetMap)
open Map.StrongResonanceNormalForm Map.StrongResonanceBoundary
open Map.NeimarkSackerFirstCoeff (mono)

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "εE" => EuclideanSpace.equiv (Fin n) ℝ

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
is locally asymptotically stable, with `‖Pᵏ(p + e) − p‖⁴ (1 + A k ‖e‖⁴) ≤ B ‖e‖⁴` for `‖e‖ < δ`
(`O(k^{−1/4})`) and, on the invariant surface `x ↦ p + V x + y(x)` (`y − φ = O(‖x‖⁵)`,
`W y = 0`), `‖V x + y x‖² ≤ B ‖Pᵏ(p + V x + y x) − p‖² (1 + B k ‖V x + y x‖²)` (`≳ k^{−1/2}`)
and, for every `λ > 0` and the `x` with `λ · quartic (−c₁/d) (U x) ≤ quartic (μ² c̄₁/d) (U x)`
(off the sector around the fast ray in the normal-form coordinate `U = ev (nfSeq μ Pf 4).1 ∘ cplx`
of `StrongResonanceNormalForm.resonance14_boundary_of_jet`),
`‖V x + y x‖⁴ ≤ B ‖Pᵏ(p + V x + y x) − p‖⁴ (1 + B k ‖V x + y x‖⁴)` (`≳ k^{−1/4}`), while for the
`x` whose returns stay in the closed sector
(`quartic (μ² c̄₁/d) (U (W(Pʲ(p + V x + y x) − p))) ≤ λ · quartic (−c₁/d) (U (…))` for every `j`)
`‖Pᵏ(p + V x + y x) − p‖² (1 + A k ‖V x + y x‖²) ≤ B ‖V x + y x‖²` (`O(k^{−1/2})`), and
every `‖e‖ < δ` converges geometrically, `‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖`, or has
`a ≤ k ‖Pᵏ(p + e) − p‖²` for large `k` (`a` uniform, `ReducedMapRate.dichotomy_of_reduced`),
with the asymptotic phase `ψ` exposed (`‖ψ e‖ ≤ C ‖e‖`,
`‖Pᵏ(p + e) − Pᵏ(p + V(ψ e) + y(ψ e))‖ ≤ C ϑᵏ ‖e‖`, geometric iff `ψ e = 0`); on the surface,
for every `λ > 0`, every small `x` either has returns that stay in the closed sector or has
`a ≤ k ‖Pᵏ(p + V x + y x) − p‖⁴` for large `k` (`a` uniform;
`StrongResonanceBoundary.resonance14_boundary_dichotomy` read along the surface by
`ReducedMapRate.surface_orbit_of_reduced`), and exactly the `x` whose
returns are eventually in every closed sector have no such `a`; those have
`k ‖Pᵏ(p + V x + y x) − p‖² ≤ b` for every `k` (so `≍ k^{−1/2}` with the lower rate above), the
others `a ≤ k ‖Pᵏ(p + V x + y x) − p‖⁴` for large `k`, with `a > 0` and `b` uniform on a ball;
`Λ < 0` ⇒ `p` is unstable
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
        (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) →
        Map.LocalAsymptoticStable P p ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
            ‖P^[k] (p + e) - p‖ ^ 4 * (1 + A * k * ‖e‖ ^ 4) ≤ B * ‖e‖ ^ 4) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
            (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ 2) ∧
          ∃ y : ℝ² → ℝⁿ, (fun x => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ 5) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ →
              P (p + (V x + y x)) =
                p + (V (W (P (p + (V x + y x)) - p)) + y (W (P (p + (V x + y x)) - p)))) ∧
            (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤
                B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ k : ℕ,
                ‖V x + y x‖ ^ 4 ≤
                  B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 * (1 + B * k * ‖V x + y x‖ ^ 4)) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) → ∀ k : ℕ,
                ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + A * k * ‖V x + y x‖ ^ 2) ≤
                  B * ‖V x + y x‖ ^ 2) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) ∧
            (∃ ψ : ℝⁿ → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ δ > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
              ‖ψ e‖ ≤ C * ‖e‖ ∧
              (∀ k : ℕ, ‖P^[k] (p + e) - P^[k] (p + (V (ψ e) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) ∧
              (ψ e = 0 ↔ ∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖)) ∧
            ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ², ‖x‖ < δ →
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                  quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) ↔
                ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop, a' ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                  quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) →
                ∀ k : ℕ, k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 ≤ b) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                  quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) →
                ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4)) ∧
      (r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
        (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
        (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨r, hrO, hLAS, hLS, y, hy, hyL, hWy, hy0, -, hrate, ρ', hρ', hcj, ψ, C, ϑ, hϑ0, hϑ1,
    hψ, hsh⟩ := exists_reduced_map_of_candidate_pair_taylor (q := 5) hP hPp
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
  refine ⟨fun h => ?_, fun h hP' => hun h (hLS.mpr hP')⟩
  obtain ⟨hr, ⟨δ, hδ, A, hA, B, hB, hrB⟩, hsec, hfast, -⟩ := hst h
  have hP' := hLAS hr
  obtain ⟨hUx, hDn, hFx, -⟩ := resonance14_nf14_of_jet hμ h4 h2 hPf hF
  obtain ⟨hdich, ⟨δc, hδc, ac, hac, bc, hchar⟩, -⟩ :=
    resonance14_boundary_dichotomy hμ h4 hUx hDn hFx hl hdc h
  obtain ⟨δo, hδo, horb⟩ :=
    ReducedMapRate.surface_orbit_of_reduced hWV hWy hyL hy0 hρ' hcj hP'.1
  set Mw := ‖W‖ + 1 with hMw
  set Lv := ‖V‖ + 1 with hLv
  have hMw0 : 0 < Mw := by positivity
  have hLv0 : 0 < Lv := by positivity
  obtain ⟨δd, hδd, ad, had, hdi'⟩ := ReducedMapRate.dichotomy_of_reduced hWV hWy hy0 hρ' hcj
    hϑ0 hϑ1 hψ hsh hP'.1 (by norm_num : 0 < 2) ⟨δ, hδ, B, hB, fun x hx k => (hrB x hx k).2⟩
  have hdi : ∀ e : ℝⁿ, ‖e‖ < δd → (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
      ∀ᶠ k : ℕ in atTop, ad ≤ k * ‖P^[k] (p + e) - p‖ ^ 2 :=
    fun e he => (hdi' e he).1
  refine ⟨hP', (hrate hP'.1 4 (by norm_num)).1 ⟨δ, hδ, A, hA, B, hB, fun x hx k => (hrB x hx k).1⟩,
    ⟨δd, hδd, C, ϑ, hϑ0, hϑ1, ad, had, hdi⟩, y, hy, hWy, ⟨ρ', hρ', fun x hx => ?_⟩,
    (hrate hP'.1 2 (by norm_num)).2 ⟨δ, hδ, B, hB, fun x hx k => (hrB x hx k).2⟩,
    fun lam hlam => (ReducedMapRate.rate_of_reduced hWV hWy hyL hy0 hρ' hcj hϑ0 hϑ1 hψ hsh hP'.1
      (by norm_num : 0 < 4)).2.1 _ (hsec lam hlam),
    fun lam hlam => (ReducedMapRate.rate_of_reduced hWV hWy hyL hy0 hρ' hcj hϑ0 hϑ1 hψ hsh hP'.1
      (by norm_num : 0 < 2)).2.2
        (fun z => quartic (μ ^ 2 * conj (nf14Coeff μ Pf 2 1) / nf14Coeff μ Pf 0 3)
          (ev (nfSeq μ Pf 4).1 (Map.cplx z)) ≤
          lam * quartic (-nf14Coeff μ Pf 2 1 / nf14Coeff μ Pf 0 3)
            (ev (nfSeq μ Pf 4).1 (Map.cplx z))) (hfast lam hlam), fun lam hlam => ?_,
    ⟨ψ, C, ϑ, hϑ0, hϑ1, ?_⟩, ?_⟩
  · have hW' : W (P (p + (V x + y x)) - p) = r x := by
      rw [hcj x hx, add_sub_cancel_left, map_add, hWV, hWy, add_zero]
    rw [hW']
    exact hcj x hx
  -- the planar dichotomy read on the surface
  · obtain ⟨δp, hδp, a, ha, hd⟩ := hdich lam hlam
    refine ⟨min δp δo, lt_min hδp hδo, a / Mw ^ 4, div_pos ha (pow_pos hMw0 4), fun x hx => ?_⟩
    have ho := horb x (hx.trans_le (min_le_right _ _))
    rcases hd x (hx.trans_le (min_le_left _ _)) with hs | hlo
    · left
      intro j
      rw [(ho j).1]
      exact hs j
    · right
      refine hlo.mono fun k hk => ?_
      rw [div_le_iff₀ (pow_pos hMw0 4)]
      have h1 : ‖r^[k] x‖ ^ 4 ≤ Mw ^ 4 * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ho k).2.1 4
      calc a ≤ k * ‖r^[k] x‖ ^ 4 := hk
        _ ≤ k * (Mw ^ 4 * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 * Mw ^ 4 := by ring
  -- the asymptotic phase: the shadowed point lies on the surface
  · obtain ⟨δ₁, hδ₁, hLSδ⟩ := hP'.1 ρ' hρ'
    have hyn : ∀ x, ‖y x‖ ≤ ‖x‖ := fun x => by
      have := hyL.dist_le_mul x 0
      simpa [hy0, dist_eq_norm] using this
    have hL : ∀ x, ‖V x + y x‖ ≤ Lv * ‖x‖ := fun x => by
      calc ‖V x + y x‖ ≤ ‖V x‖ + ‖y x‖ := norm_add_le _ _
        _ ≤ ‖V‖ * ‖x‖ + ‖x‖ := add_le_add (V.le_opNorm x) (hyn x)
        _ = Lv * ‖x‖ := by rw [hLv]; ring
    have hC1 : 0 < Lv * (|C| + 1) := by positivity
    refine ⟨min (min δ₁ δd) (δ₁ / (Lv * (|C| + 1))),
      lt_min (lt_min hδ₁ hδd) (div_pos hδ₁ hC1), fun e he => ⟨hψ e, fun k => ?_, ?_⟩⟩
    · have he₁ : ‖e‖ < δ₁ := he.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hx : ‖V (ψ e) + y (ψ e)‖ < δ₁ := by
        have h1 := he.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ hC1] at h1
        calc ‖V (ψ e) + y (ψ e)‖ ≤ Lv * ‖ψ e‖ := hL _
          _ ≤ Lv * ((|C| + 1) * ‖e‖) := mul_le_mul_of_nonneg_left ((hψ e).trans
              (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg e)))
              hLv0.le
          _ < δ₁ := by linarith
      have hsurf : ∀ j, P^[j] (p + (V (ψ e) + y (ψ e))) =
          p + (V (r^[j] (ψ e)) + y (r^[j] (ψ e))) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hj := hLSδ (p + (V (ψ e) + y (ψ e))) (by rwa [add_sub_cancel_left]) j
          rw [ih, add_sub_cancel_left] at hj
          rw [Function.iterate_succ_apply', ih, hcj _ hj, Function.iterate_succ_apply']
      have h1 := hsh e k fun j _ => hLSδ (p + e) (by rwa [add_sub_cancel_left]) j
      rw [hsurf k]
      calc ‖P^[k] (p + e) - (p + (V (r^[k] (ψ e)) + y (r^[k] (ψ e))))‖ =
          ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ := by rw [sub_sub]
        _ ≤ C * ϑ ^ k * ‖e‖ := h1
    · exact (hdi' e (he.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2.1
  -- the exact rate of every orbit on the surface
  · refine ⟨min δc δo, lt_min hδc hδo, ac / Mw ^ 4, div_pos hac (pow_pos hMw0 4), Lv ^ 2 * bc,
      fun x hx => ?_⟩
    have ho := horb x (hx.trans_le (min_le_right _ _))
    obtain ⟨hiff, hb, -, hslow⟩ := hchar x (hx.trans_le (min_le_left _ _))
    have hW : ∀ j, W (P^[j] (p + (V x + y x)) - p) = r^[j] x := fun j => (ho j).1
    simp only [hW]
    have hlim : (∃ a > 0, ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) ↔
        ∃ a > 0, ∀ᶠ k : ℕ in atTop, a ≤ k * ‖r^[k] x‖ ^ 4 := by
      constructor
      · rintro ⟨a, ha, hl⟩
        refine ⟨a / Lv ^ 4, div_pos ha (pow_pos hLv0 4), hl.mono fun k hk => ?_⟩
        rw [div_le_iff₀ (pow_pos hLv0 4)]
        have h1 : ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 ≤ Lv ^ 4 * ‖r^[k] x‖ ^ 4 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ho k).2.2 4
        calc a ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 := hk
          _ ≤ k * (Lv ^ 4 * ‖r^[k] x‖ ^ 4) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          _ = k * ‖r^[k] x‖ ^ 4 * Lv ^ 4 := by ring
      · rintro ⟨a, ha, hl⟩
        refine ⟨a / Mw ^ 4, div_pos ha (pow_pos hMw0 4), hl.mono fun k hk => ?_⟩
        rw [div_le_iff₀ (pow_pos hMw0 4)]
        have h1 : ‖r^[k] x‖ ^ 4 ≤ Mw ^ 4 * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ho k).2.1 4
        calc a ≤ k * ‖r^[k] x‖ ^ 4 := hk
          _ ≤ k * (Mw ^ 4 * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          _ = k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 * Mw ^ 4 := by ring
    rw [hlim]
    refine ⟨hiff, fun hev k => ?_, fun hno => (hslow hno).mono fun k hk => ?_⟩
    swap
    · rw [div_le_iff₀ (pow_pos hMw0 4)]
      have h1 : ‖r^[k] x‖ ^ 4 ≤ Mw ^ 4 * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ho k).2.1 4
      calc ac ≤ k * ‖r^[k] x‖ ^ 4 := hk
        _ ≤ k * (Mw ^ 4 * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 * Mw ^ 4 := by ring
    have hk := hb hev k
    have h1 : ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 ≤ Lv ^ 2 * ‖r^[k] x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ho k).2.2 2
    calc (k : ℝ) * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 ≤ k * (Lv ^ 2 * ‖r^[k] x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = Lv ^ 2 * (k * ‖r^[k] x‖ ^ 2) := by ring
      _ ≤ Lv ^ 2 * bc := mul_le_mul_of_nonneg_left hk (by positivity)

/-- **The strong resonance `1:4` of a map on `ℝⁿ` on the band `|d| = |c₁|`, with the candidate
constructed.** Under the hypotheses of `resonance14_boundary_of_candidate` without the candidate
and the planar expansion (Taylor polynomial `T = jetMap M Pj 5`): there are `j`-linear `Hⱼ`
(`W Hⱼ = 0`) whose candidate `φ = pairJetGraph H 5` has defect `O(‖x‖⁵)` for `T`
(`NeimarkSackerJetCandidate.exists_pairJetCandidate`), the planar polynomial `W T(V x + φ x)` has
a complex expansion `Pf = μ z + O(|z|²)` to order five
(`NeimarkSackerJetCandidate.exists_cplx_expansion`), and for every such `Pf`, with
`c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g`, `ℓ₁ = Re(μ̄ c₁) < 0` and `|d| = |c₁|`:
`Λ > 0` ⇒ `p` locally asymptotically stable (with the rates of
`resonance14_boundary_of_candidate`), `Λ < 0` ⇒ unstable. -/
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
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) →
            Map.LocalAsymptoticStable P p ∧
              (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
                ‖P^[k] (p + e) - p‖ ^ 4 * (1 + A * k * ‖e‖ ^ 4) ≤ B * ‖e‖ ^ 4) ∧
              (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
                (∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
                  ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ 2) ∧
              ∃ y : ℝ² → ℝⁿ, (fun x => y x - pairJetGraph H 5 x) =O[𝓝 0] (fun x => ‖x‖ ^ 5) ∧
                (∀ x, W (y x) = 0) ∧
                (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ →
                  P (p + (V x + y x)) =
                    p + (V (W (P (p + (V x + y x)) - p)) + y (W (P (p + (V x + y x)) - p)))) ∧
                (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
                  ‖V x + y x‖ ^ 2 ≤
                    B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
                (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
                    quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ k : ℕ,
                    ‖V x + y x‖ ^ 4 ≤
                      B * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4 * (1 + B * k * ‖V x + y x‖ ^ 4)) ∧
                (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
                  (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                    lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) → ∀ k : ℕ,
                    ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 * (1 + A * k * ‖V x + y x‖ ^ 2) ≤
                      B * ‖V x + y x‖ ^ 2) ∧
                (∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
                  (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                    lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) ∨
                  ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) ∧
                (∃ ψ : ℝⁿ → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ δ > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
                  ‖ψ e‖ ≤ C * ‖e‖ ∧
                  (∀ k : ℕ, ‖P^[k] (p + e) - P^[k] (p + (V (ψ e) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) ∧
                  (ψ e = 0 ↔ ∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖)) ∧
                ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ², ‖x‖ < δ →
                  ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                      quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                    lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) ↔
                    ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop,
                      a' ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4) ∧
                  ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                      quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                    lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) →
                    ∀ k : ℕ, k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 2 ≤ b) ∧
                  (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                      quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p)))) ≤
                    lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                      Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                      (ev (nfSeq μ Pf 4).1 (Map.cplx (W (P^[j] (p + (V x + y x)) - p))))) →
                    ∀ᶠ k : ℕ in atTop, a ≤ k * ‖P^[k] (p + (V x + y x)) - p‖ ^ 4)) ∧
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

/-! ## A periodic orbit on the band `|d| = |c₁|` -/

section Orbit

open Set Matrix Function PoincareSection AndronovWittCritical NeimarkSackerHigherReduction
open PoincareMapJet FlowDerivative

variable {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-- **A periodic orbit at the strong resonance `1:4` on the band `|d| = |c₁|`.** Let `x_*`, `τ`
and the Poincaré map `Π` be as in `StrongResonanceReduction.orbit_of_resonance14_of_candidate`
(`Π` on the section, `f(p) ≠ 0`, `p = x_*(0)`), `DΠ(p) = Mm` with the pair `μ, μ̄ = ±i`
(`|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`) split off by `V`, `W` (`A = Map.rotCLM μ`, `Lm = Mm − V A W`
Schur stable), the expansion of order five of `Π` (a **hypothesis**) with Taylor polynomial
`T = jetPoly Mm Π 5`, a candidate `φ` (`φ(0) = 0`, `Dφ(0) = 0`, `W φ = 0`) whose defect for `T`
is `O(‖x‖⁵)`, and `Pf = μ z + O(|z|²)` with `cplx(W T(V x + φ x)) = Pf(cplx x) + O(‖x‖⁶)`.
With `c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g` (`gⱼₖ = Pf.coeff (mono j k)`),
`ℓ₁ = Re(μ̄ c₁) < 0` and `|d| = |c₁|`: `Λ > 0` ⇒ orbitally stable and attracting (returns
`‖Πᵏ(p + e) − p‖⁴ (1 + A k ‖e‖⁴) ≤ B ‖e‖⁴`, `StrongResonanceReduction.rate_of_euclidMap`; every
`‖e‖ < δ` has `‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` or `a ≤ k ‖Πᵏ(p + e) − p‖²` for large `k`,
`StrongResonanceReduction.dichotomy_of_euclidMap`; on an
invariant surface `x ↦ p + V x + y(x)` of `Π`, `y − φ = O(‖x‖⁵)`, `W y = 0`, the lower bounds
`‖V x + y x‖² ≤ B ‖Πᵏ(p + V x + y x) − p‖² (1 + B k ‖V x + y x‖²)` and, for every `λ > 0` and
`λ · quartic (−c₁/d) (U x) ≤ quartic (μ² c̄₁/d) (U x)` (`U = ev (nfSeq μ Pf 4).1 ∘ cplx`),
`‖V x + y x‖⁴ ≤ B ‖Πᵏ(p + V x + y x) − p‖⁴ (1 + B k ‖V x + y x‖⁴)`; for these `x ≠ 0` every
solution `X` on `ℝ` from `p + V x + y x` has, with `t_k = ∑_{j<k} τ(Πʲ(X 0))`,
`A ≤ σ ‖X σ − x_*(σ − t_k)‖⁴ ≤ B` and `σ · dist(X σ, x_*(ℝ))⁴ ≤ B` on `[t_k, t_{k+1}]` for large
`k`, `StrongResonanceReduction.flow_rate_of_surface`; and for the `x` whose returns stay in the
closed sector, `quartic (μ² c̄₁/d) (U (W(Πʲ(p + V x + y x) − p))) ≤ λ · quartic (−c₁/d) (U (…))`
for every `j`, `‖Πᵏ(p + V x + y x) − p‖² (1 + A k ‖V x + y x‖²) ≤ B ‖V x + y x‖²`
(`StrongResonanceReduction.upper_rate_of_euclidMap`) and, for `x ≠ 0`,
`A ≤ σ ‖X σ − x_*(σ − t_k)‖² ≤ B`, `σ · dist(X σ, x_*(ℝ))² ≤ B` on `[t_k, t_{k+1}]` for large
`k`; for every `λ > 0` every small `x` has returns that stay in that sector or
`a ≤ k ‖Πᵏ(p + V x + y x) − p‖⁴` for large `k` (`a` uniform),
`StrongResonanceReduction.surface_dichotomy_of_euclidMap`, and in continuous time returns that
stay in that sector or `A ≤ σ ‖X σ − x_*(σ − t_k)‖⁴ ≤ B`, `σ · dist(X σ, x_*(ℝ))⁴ ≤ B` on
`[t_k, t_{k+1}]` for large `k` (`A`, `B` uniform),
`StrongResonanceReduction.flow_dichotomy_of_surface`; for every small `x` the returns are eventually
in every closed sector exactly when there is no `a > 0` with `a ≤ k ‖Πᵏ(p + V x + y x) − p‖⁴` for
large `k`, and then `k ‖Πᵏ(p + V x + y x) − p‖² ≤ b` for every `k`, while the others keep
`a ≤ k ‖Πᵏ(p + V x + y x) − p‖⁴` for large `k` (`a`, `b` uniform),
`StrongResonanceReduction.surface_char_of_euclidMap`, and every solution `X` from `p + V x + y x`
has the two-sided rate with exponent `2` (those returns, `x ≠ 0`) or `4` (the
others) on `[t_k, t_{k+1}]` for large `k`, with `A`, `B` uniform in `x`,
`StrongResonanceReduction.flow_char_of_surface`; off
the surface, with a phase `ψ` (`‖ψ e‖ ≤ C ‖e‖`,
`‖Πᵏ(p + e) − Πᵏ(p + V(ψ e) + y(ψ e))‖ ≤ C ϑᵏ ‖e‖`), every solution `X` from `p + e`, `‖e‖ < δ`,
converges exponentially (`ψ e = 0`) or has the two-sided rate with exponent `2` (`ψ e ≠ 0` and
the returns from `p + V(ψ e) + y(ψ e)` eventually in every closed sector) or `4` (the others),
and these cases are read on the returns of `p + e`: `ψ e = 0` iff
`‖Πᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` for all `k`, and the sector condition fails iff
`a ≤ k ‖Πᵏ(p + e) − p‖⁴` for large `k`, some `a > 0`; the constants `A`, `B` of the
continuous-time rates are uniform in `e`, `StrongResonanceReduction.flow_char_of_shadow`),
`Λ < 0` ⇒
orbitally unstable (`Λ = r14BoundaryCoeff c₁ d c₂ e₁ e₀`;
`NeimarkSackerHigherReduction.euclid_candidate` and `resonance14_boundary_of_candidate`). -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance14_boundary (hfK : LipschitzWith K f)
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
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {Cp ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ 6)
    {φ : ℝ² → (Fin n → ℝ)} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] (Fin n → ℝ)) 0)
    (hφ0 : φ 0 = 0) (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => jetPoly Mm Pj 5 (V x + φ x) - V (W (jetPoly Mm Pj 5 (V x + φ x))) -
      φ (W (jetPoly Mm Pj 5 (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ 5)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj 5 (V x + φ x))) - ev Pf (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hl : (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re < 0)
    (hdc : ‖Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))‖ =
      ‖Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))‖) :
    (0 < r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
        (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
        (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) < ε) ∧
      (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < c →
          Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
      (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
        ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4 * (1 + A * k * ‖e‖ ^ 4) ≤
          B * ‖e‖ ^ 4) ∧
      (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
        (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
          ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
      ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ 5) ∧
        (∀ x, W (y x) = 0) ∧
        (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
          xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
            y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
        (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
          ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
            (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
          lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ k : ℕ,
            ‖V x + y x‖ ^ 4 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4 *
              (1 + B * k * ‖V x + y x‖ ^ 4)) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
          lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ X : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
          (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
            X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
          ∀ᶠ k : ℕ in atTop,
            ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
              A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
              σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
              σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
          (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
            lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
          ∀ k : ℕ,
          ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
            (1 + A * k * ‖V x + y x‖ ^ 2) ≤ B * ‖V x + y x‖ ^ 2) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
          (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
            lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ∨
          ∀ᶠ k : ℕ in atTop,
            a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
          (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
            lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
          ∀ X : ℝ → Fin n → ℝ,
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
        (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ →
          ∀ X : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
          (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
            X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
          ((∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
            lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
              Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
              (ev (nfSeq μ Pf 4).1
                (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ∨
          ∀ᶠ k : ℕ in atTop,
            ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
              A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
              σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
              σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
        (∃ ψ : (Fin n → ℝ) → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ δ > 0, ∃ A > 0, ∃ B : ℝ,
          ∀ e : Fin n → ℝ, ‖e‖ < δ →
          ‖ψ e‖ ≤ C * ‖e‖ ∧
          (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) -
            (poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) ∧
          (ψ e = 0 ↔ ∀ k : ℕ,
            ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∧
          (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) ↔
            ∃ a > 0, ∀ᶠ k : ℕ in atTop,
              a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4) ∧
          ∀ X : ℝ → Fin n → ℝ, (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
          (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
            X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
          (ψ e = 0 → ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
            ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
              ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤
                C' * Real.exp (-(l * σ)) ∧
              Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∧
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) → ψ e ≠ 0 →
            ∀ᶠ k : ℕ in atTop,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
          (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) →
            ∀ᶠ k : ℕ in atTop,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
        ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ →
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ↔
            ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop,
              a' ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
            ∀ k : ℕ,
              k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 ≤ b) ∧
          (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
              ∀ᶠ k : ℕ in atTop,
                a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
          ∀ X : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
          (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
            X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) → x ≠ 0 →
            ∀ᶠ k : ℕ in atTop,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
          (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
            quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                (ev (nfSeq μ Pf 4).1
                  (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
            ∀ᶠ k : ℕ in atTop,
              ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                  (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                  τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
      (r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
        (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
        (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 →
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
        ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨m, ρ, C', hm, hLm, hρ, hP', hPp', hTay', hMV', hWM', hWV', hφE', hφE0, hWφE, hDE,
    hsE⟩ := euclid_candidate (N := 5) hPp hPD hMV hWM hWV hL hS hρ₀ hTay hφ hφ0 hWφ hD hs
  obtain ⟨hst, hun⟩ := resonance14_boundary_of_candidate hμ h4 h2 hP' hPp' hMV' hWM' hWV' hm hLm
    hρ hTay' hφE' hφE0 hWφE hDE hPf hsE hl hdc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hmap, hup, hdiE, yE, hyE, hWyE, hinvE, ⟨δ, hδ, B, hB, hloE⟩, hsecE, hfastE,
      hD1E, hshE, hchE⟩ := hst h
    obtain ⟨hyF, hinvF⟩ := StrongResonanceReduction.surface_of_euclidMap
      (F := poincareMap hfK τ) (p := xs 0) (V := V) (W := W) (φ := φ) hyE hinvE
    obtain ⟨δ', hδ', B', hB', hlo⟩ := StrongResonanceReduction.lower_rate_of_euclidMap
      (F := poincareMap hfK τ) (p := xs 0) (V := V) (Q := fun _ => True)
      ⟨δ, hδ, B, hB, fun x hx _ => hloE x hx⟩
    have hupF : ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
        ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4 * (1 + A * k * ‖e‖ ^ 4) ≤
          B * ‖e‖ ^ 4 := StrongResonanceReduction.rate_of_euclidMap hup
    have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφ.continuousAt.tendsto
    set Qf : ℝ → ℝ² → Prop := fun lam w =>
      quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
          Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (ev (nfSeq μ Pf 4).1 (Map.cplx w)) ≤
        lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
          Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (ev (nfSeq μ Pf 4).1 (Map.cplx w))
      with hQf
    have hch := StrongResonanceReduction.surface_char_of_euclidMap (F := poincareMap hfK τ)
      (p := xs 0) (V := V) (W := W) (y := yE) (q := 4) (q' := 2)
      (R := fun w => ∀ lam > 0, ∀ᶠ j : ℕ in atTop, Qf lam (w j)) hchE
    have hfastF := fun lam (hlam : 0 < lam) =>
      StrongResonanceReduction.upper_rate_of_euclidMap (F := poincareMap hfK τ) (p := xs 0)
        (V := V) (W := W) (q := 2) (Q := Qf lam) (hfastE lam hlam)
    refine ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
      hmap.1, orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1)
        hmap, hupF, StrongResonanceReduction.dichotomy_of_euclidMap hdiE, fun x => εE (yE x),
      hyF, hWyE,
      hinvF, ⟨δ', hδ', B', hB', fun x hx => hlo x hx trivial⟩, fun lam hlam =>
        StrongResonanceReduction.lower_rate_of_euclidMap (F := poincareMap hfK τ) (p := xs 0)
          (V := V) (hsecE lam hlam), fun lam hlam =>
        StrongResonanceReduction.flow_rate_of_surface hfK hxs hT hr hsT
          (fun ξ hξ => (hsec ξ hξ).1) hWV (y := fun x => εE (yE x)) hWyE (N := 5) (by norm_num)
          hyF hφt (q := 4) (by norm_num)
          (by
            obtain ⟨δu, hδu, Au, hAu, Bu, hBu, hu⟩ := hupF
            exact ⟨δu, hδu, Au, hAu, Bu, hBu, fun x _ hx _ => hu _ hx⟩)
          (StrongResonanceReduction.lower_rate_of_euclidMap (F := poincareMap hfK τ) (p := xs 0)
            (V := V) (hsecE lam hlam)), hfastF, fun lam hlam =>
        StrongResonanceReduction.surface_dichotomy_of_euclidMap (F := poincareMap hfK τ)
          (p := xs 0) (V := V) (W := W) (q := 4) (Q := Qf lam) (hD1E lam hlam),
      fun lam hlam => ?_, fun lam hlam => ?_, ?_, ?_⟩
    · obtain ⟨δf, hδf, Af, hAf, Bf, hBf, hf⟩ := hfastF lam hlam
      exact StrongResonanceReduction.flow_rate_of_surface hfK hxs hT hr hsT
        (fun ξ hξ => (hsec ξ hξ).1) hWV (y := fun x => εE (yE x)) hWyE (N := 5) (by norm_num)
        hyF hφt (q := 2) (by norm_num)
        (Q := fun x => ∀ j : ℕ, Qf lam (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + εE (yE x))) -
          xs 0)))
        ⟨δf, hδf, Af, hAf, Bf, hBf, fun x hx _ hQ => hf x hx hQ⟩
        ⟨δ', hδ', B', hB', fun x hx _ => hlo x hx trivial⟩
    -- the returns that leave the sector: the two-sided rate `k^{−1/4}` in continuous time
    · exact StrongResonanceReduction.flow_dichotomy_of_surface hfK hxs hT hr hsT
        (fun ξ hξ => (hsec ξ hξ).1) (V := V) (y := fun x => εE (yE x)) (N := 5) (by norm_num)
        hyF hφt (q := 4) (by norm_num)
        (Q := fun x => ∀ j : ℕ, Qf lam (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + εE (yE x))) -
          xs 0))) hupF
        (StrongResonanceReduction.surface_dichotomy_of_euclidMap (F := poincareMap hfK τ)
          (p := xs 0) (V := V) (W := W) (q := 4) (Q := Qf lam) (hD1E lam hlam))
    -- off the surface: the asymptotic phase and the classification in continuous time
    · obtain ⟨ψE, CE, ϑE, hϑ0, hϑ1, hshE'⟩ := hshE
      obtain ⟨δs, hδs, CF, hsF⟩ := StrongResonanceReduction.shadow_of_euclidMap
        (F := poincareMap hfK τ) (p := xs 0) (V := V) (y := yE) (ψ := ψE) hϑ0
        (by
          obtain ⟨δ, hδ, h⟩ := hshE'
          exact ⟨δ, hδ, fun e he => ⟨(h e he).1, (h e he).2.1⟩⟩)
      have hy0 : (fun x => εE (yE x)) 0 = 0 := by
        have h := hyF.eq_zero_imp.self_of_nhds (by simp)
        rw [hφ0, sub_zero] at h
        exact h
      obtain ⟨δf, hδf, Af, hAf, Bf, hfl⟩ := StrongResonanceReduction.flow_char_of_shadow hfK hxs
        hT hr hsT
        (fun ξ hξ => (hsec ξ hξ).1) hPp hWV (y := fun x => εE (yE x)) hWyE hy0 (N := 5)
        (by norm_num) hyF hφt (q := 4) (q' := 2) (by norm_num) (by norm_num)
        (Q := fun x => ∀ lam > 0, ∀ᶠ j : ℕ in atTop,
          Qf lam (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + εE (yE x))) - xs 0))) hupF
        ⟨δ', hδ', B', hB', fun x hx => hlo x hx trivial⟩
        (by
          obtain ⟨δc, hδc, ac, hac, bc, hc⟩ := hch
          exact ⟨δc, hδc, ac, hac, bc, fun x hx => ⟨(hc x hx).1,
            fun hQ => Eventually.of_forall ((hc x hx).2.1 hQ), (hc x hx).2.2⟩⟩)
        (ψ := fun e => ψE ((εE).symm e)) hϑ0 hϑ1 ⟨δs, hδs, hsF⟩
      exact ⟨fun e => ψE ((εE).symm e), CF, ϑE, hϑ0, hϑ1, min δs δf, lt_min hδs hδf, Af, hAf, Bf,
        fun e he => ⟨(hsF e (he.trans_le (min_le_left _ _))).1,
          (hsF e (he.trans_le (min_le_left _ _))).2, hfl e (he.trans_le (min_le_right _ _))⟩⟩
    -- the exact-rate characterization on `Fin n → ℝ` and the classification in continuous time
    · obtain ⟨δc, hδc, ac, hac, bc, hc⟩ := hch
      obtain ⟨δf, hδf, Af, hAf, Bf, hfl⟩ := StrongResonanceReduction.flow_char_of_surface hfK hxs
        hT hr hsT
        (fun ξ hξ => (hsec ξ hξ).1) hWV (y := fun x => εE (yE x)) hWyE (N := 5) (by norm_num)
        hyF hφt (q := 4) (q' := 2) (by norm_num)
        (Q := fun x => ∀ lam > 0, ∀ᶠ j : ℕ in atTop,
          Qf lam (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + εE (yE x))) - xs 0))) hupF
        ⟨δ', hδ', B', hB', fun x hx => hlo x hx trivial⟩
        ⟨δc, hδc, ac, hac, bc, fun x hx =>
          ⟨fun hQ => Eventually.of_forall ((hc x hx).2.1 hQ), (hc x hx).2.2⟩⟩
      exact ⟨min δc δf, lt_min hδc hδf, ac, hac, bc, Af, hAf, Bf, fun x hx =>
        ⟨(hc x (hx.trans_le (min_le_left _ _))).1, (hc x (hx.trans_le (min_le_left _ _))).2.1,
          (hc x (hx.trans_le (min_le_left _ _))).2.2, hfl x (hx.trans_le (min_le_right _ _))⟩⟩
  · exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
      (hun h)

/-- **A periodic orbit at the strong resonance `1:4` on the band `|d| = |c₁|`, with the
candidate constructed.** Under the hypotheses of `orbit_of_resonance14_boundary` without `φ`
and `Pf`: there are `j`-linear `Hⱼ` (`W Hⱼ = 0`) whose candidate `φ = pairJetGraph H 5` has
defect `O(‖x‖⁵)` for the Taylor polynomial `T = jetPoly Mm Π 5`
(`NeimarkSackerJetCandidate.exists_pairJetCandidate`, no non-resonance), the planar polynomial
`W T(V x + φ x)` has a complex expansion `Pf = μ z + O(|z|²)` to order five, and for every such
`Pf` with `ℓ₁ = Re(μ̄ c₁) < 0` and `|d| = |c₁|`: `Λ > 0` ⇒ orbitally stable and attracting
(with the return rates of `orbit_of_resonance14_boundary`), `Λ < 0` ⇒ orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance14_boundary_constructed
    (hfK : LipschitzWith K f)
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
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {Cp ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ 6) :
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) (Fin n → ℝ),
      (∀ j v, W (H j v) = 0) ∧
      (fun x : ℝ² => jetPoly Mm Pj 5 (V x + pairJetGraph H 5 x) -
        V (W (jetPoly Mm Pj 5 (V x + pairJetGraph H 5 x))) -
        pairJetGraph H 5 (W (jetPoly Mm Pj 5 (V x + pairJetGraph H 5 x)))) =O[𝓝 0]
          (fun x => ‖x‖ ^ 5) ∧
      (∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) ∧
        (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj 5 (V x + pairJetGraph H 5 x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 6) ∧
      ∀ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) →
        (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj 5 (V x + pairJetGraph H 5 x))) -
          ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ 6) →
        (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re < 0 →
        ‖Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))‖ =
          ‖Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))‖ →
        (0 < r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
            (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
            ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4 * (1 + A * k * ‖e‖ ^ 4) ≤
              B * ‖e‖ ^ 4) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
            (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
          ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - pairJetGraph H 5 x) =O[𝓝 0] (fun x => ‖x‖ ^ 5) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
              xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
                y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
            (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ k : ℕ,
                ‖V x + y x‖ ^ 4 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4 *
                  (1 + B * k * ‖V x + y x‖ ^ 4)) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ∀ᶠ k : ℕ in atTop,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                  σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                  σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
              ∀ k : ℕ,
              ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + A * k * ‖V x + y x‖ ^ 2) ≤ B * ‖V x + y x‖ ^ 2) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ∨
              ∀ᶠ k : ℕ in atTop,
                a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
              ∀ X : ℝ → Fin n → ℝ,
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
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ →
              ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ((∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ∨
              ∀ᶠ k : ℕ in atTop,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                  σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                  σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
            (∃ ψ : (Fin n → ℝ) → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ δ > 0, ∃ A > 0, ∃ B : ℝ,
              ∀ e : Fin n → ℝ, ‖e‖ < δ →
              ‖ψ e‖ ≤ C * ‖e‖ ∧
              (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) -
                (poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) ∧
              (ψ e = 0 ↔ ∀ k : ℕ,
                ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) ↔
                ∃ a > 0, ∀ᶠ k : ℕ in atTop,
                  a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4) ∧
              ∀ X : ℝ → Fin n → ℝ, (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              (ψ e = 0 → ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤
                    C' * Real.exp (-(l * σ)) ∧
                  Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) →
                ψ e ≠ 0 →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
            ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ →
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ↔
                ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop,
                  a' ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                ∀ k : ℕ,
                  k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 ≤ b) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                  ∀ᶠ k : ℕ in atTop,
                    a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
              ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                x ≠ 0 →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
          (r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
            (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  set Mc := (Matrix.toLin' Mm).toContinuousLinearMap with hMc
  have hLc : Mc - V.comp ((Map.rotCLM μ).comp W) = (Matrix.toLin' Lm).toContinuousLinearMap := by
    ext1 e
    exact (hL e).symm
  have hsmall : ∀ δ > 0, ∃ k : ℕ, ‖(Mc - V.comp ((Map.rotCLM μ).comp W)) ^ k‖ < δ := by
    rw [hLc]; exact pow_toLin_norm_small hS
  have hTa := analyticAt_jetMap Mc Pj 5 0
  have hT0 := jetMap_zero Mc Pj 5
  have hTM := hasFDerivAt_jetMap Mc Pj 5
  obtain ⟨H, hWH, hD⟩ := exists_pairJetCandidate hTa hT0 hTM hMV hWM hWV hAn hAs hsmall 5
  obtain ⟨hσa, hσ0, hσd⟩ := planar_along_candidate hTa hT0 hTM hWM hWV H 5
  refine ⟨H, hWH, hD, exists_cplx_expansion hσa hσ0 hσd (by norm_num),
    fun Pf hPf hs hl hdc => ?_⟩
  exact orbit_of_resonance14_boundary hfK hxs hT hper hne hr hsT hsec hPp hPD hμ h4 h2 hMV hWM
    hWV hL hS hρ₀ hTay (hasStrictFDerivAt_pairJetGraph H 5) (pairJetGraph_zero H 5)
    (W_pairJetGraph H 5 hWH) hD hPf hs hl hdc

/-- **A periodic orbit at the strong resonance `1:4` on the band `|d| = |c₁|`, from the field.**
`orbit_of_resonance14_boundary_constructed` for `f` of class `C⁶`, `Mm = sectionMatrix M f(p)`
(`M` the monodromy) and `Πⱼ = PoincareMapJet.poincareJet f x_* T j`: there are a return time `τ`
and a radius `r` with `|τ ξ − T| < s ≤ T/2` and `Π ξ` on the section for `‖ξ − p‖ < r`, `Π p = p`,
`DΠ(p) = Mm` and the expansion of order five of the Poincaré map `Π = poincareMap τ`
(`AndronovWittDegenerateField.exists_jet_poincareMap`, exposed so that the rates can be stated),
the candidate and `Pf` exist, and for every such `Pf` with `ℓ₁ < 0`, `|d| = |c₁|`: `Λ > 0` ⇒
orbitally stable and attracting, with all the rates of `orbit_of_resonance14_boundary` for this
`Π` and `τ` (the returns `O(k^{−1/4})`; on the invariant surface of `Π` the lower rates
`≳ k^{−1/2}` and, off every sector around the fast ray, `≳ k^{−1/4}`; `O(k^{−1/2})` for the starts
whose returns stay in a closed sector around the fast ray; and the two-sided continuous-time
rates of the solutions from the surface with the return times `t_k = ∑_{j<k} τ(Πʲ(X 0))`),
`Λ < 0` ⇒ orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_resonance14_boundary_field
    (hf : ContDiff ℝ (5 + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1)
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
        ∑ j ∈ Finset.Icc 2 5, poincareJet f xs T j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ 6) ∧
    ∃ H : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ²) (Fin n → ℝ),
      (∀ j v, W (H j v) = 0) ∧
      (fun x : ℝ² =>
        jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) 5 (V x + pairJetGraph H 5 x) -
        V (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)))
          (poincareJet f xs T) 5 (V x + pairJetGraph H 5 x))) -
        pairJetGraph H 5 (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0))) (poincareJet f xs T) 5 (V x + pairJetGraph H 5 x)))) =O[𝓝 0]
            (fun x => ‖x‖ ^ 5) ∧
      (∃ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) ∧
        (fun x : ℝ² => Map.cplx (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs)
          T 0) (f (xs 0))) (poincareJet f xs T) 5 (V x + pairJetGraph H 5 x))) -
            ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 6) ∧
      ∀ Pf : MvPolynomial (Fin 2) ℂ, OrdGE 2 (Pf - C μ * X 0) →
        (fun x : ℝ² => Map.cplx (W (jetPoly (sectionMatrix (monodromy (variationalMatrix f xs)
          T 0) (f (xs 0))) (poincareJet f xs T) 5 (V x + pairJetGraph H 5 x))) -
            ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ 6) →
        (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re < 0 →
        ‖Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))‖ =
          ‖Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))‖ →
        (0 < r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
            (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          (∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k : ℕ,
            ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4 * (1 + A * k * ‖e‖ ^ 4) ≤
              B * ‖e‖ ^ 4) ∧
          (∃ δ > 0, ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ a > 0, ∀ e : Fin n → ℝ, ‖e‖ < δ →
            (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∨
              ∀ᶠ k : ℕ in atTop, a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 2) ∧
          ∃ y : ℝ² → (Fin n → ℝ), (fun x => y x - pairJetGraph H 5 x) =O[𝓝 0] (fun x => ‖x‖ ^ 5) ∧
            (∀ x, W (y x) = 0) ∧
            (∃ ρ > 0, ∀ x, ‖V x + y x‖ < ρ → poincareMap hfK τ (xs 0 + (V x + y x)) =
              xs 0 + (V (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)) +
                y (W (poincareMap hfK τ (xs 0 + (V x + y x)) - xs 0)))) ∧
            (∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ 2 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + B * k * ‖V x + y x‖ ^ 2)) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ k : ℕ,
                ‖V x + y x‖ ^ 4 ≤ B * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4 *
                  (1 + B * k * ‖V x + y x‖ ^ 4)) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
              lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) ≤
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1 (Map.cplx x)) → ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ∀ᶠ k : ℕ in atTop,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                  σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                  σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
              ∀ k : ℕ,
              ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 *
                (1 + A * k * ‖V x + y x‖ ^ 2) ≤ B * ‖V x + y x‖ ^ 2) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ x : ℝ², ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ∨
              ∀ᶠ k : ℕ in atTop,
                a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
              (∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
              ∀ X : ℝ → Fin n → ℝ,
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
            (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ →
              ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ((∀ j : ℕ, quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                  Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                  (ev (nfSeq μ Pf 4).1
                    (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ∨
              ∀ᶠ k : ℕ in atTop,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                  σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                    τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                  σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
            (∃ ψ : (Fin n → ℝ) → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∃ δ > 0, ∃ A > 0, ∃ B : ℝ,
              ∀ e : Fin n → ℝ, ‖e‖ < δ →
              ‖ψ e‖ ≤ C * ‖e‖ ∧
              (∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (xs 0 + e) -
                (poincareMap hfK τ)^[k] (xs 0 + (V (ψ e) + y (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖) ∧
              (ψ e = 0 ↔ ∀ k : ℕ,
                ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ≤ C * ϑ ^ k * ‖e‖) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) ↔
                ∃ a > 0, ∀ᶠ k : ℕ in atTop,
                  a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + e) - xs 0‖ ^ 4) ∧
              ∀ X : ℝ → Fin n → ℝ, (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + e →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              (ψ e = 0 → ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ,
                ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                    (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                  ‖X σ - xs (σ - ∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))‖ ≤
                    C' * Real.exp (-(l * σ)) ∧
                  Metric.infDist (X σ) (range xs) ≤ C' * Real.exp (-(l * σ))) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) →
                ψ e ≠ 0 →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1 (Map.cplx
                      (W ((poincareMap hfK τ)^[j] (xs 0 + (V (ψ e) + y (ψ e))) - xs 0))))) →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
            ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∃ A > 0, ∃ B : ℝ, ∀ x : ℝ², ‖x‖ < δ →
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) ↔
                ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop,
                  a' ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                ∀ k : ℕ,
                  k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 2 ≤ b) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                  ∀ᶠ k : ℕ in atTop,
                    a ≤ k * ‖(poincareMap hfK τ)^[k] (xs 0 + (V x + y x)) - xs 0‖ ^ 4) ∧
              ∀ X : ℝ → Fin n → ℝ,
              (∀ t, HasDerivAt X (f (X t)) t) → X 0 = xs 0 + (V x + y x) →
              (∀ k : ℕ, (poincareMap hfK τ)^[k] (X 0) =
                X (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))) ∧
              ((∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                x ≠ 0 →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 2 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 2 ≤ B) ∧
              (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop,
                quartic (μ ^ 2 * conj (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0)))) ≤
                  lam * quartic (-Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) /
                    Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)))
                    (ev (nfSeq μ Pf 4).1
                      (Map.cplx (W ((poincareMap hfK τ)^[j] (xs 0 + (V x + y x)) - xs 0))))) →
                ∀ᶠ k : ℕ in atTop,
                  ∀ σ ∈ Icc (∑ j ∈ Finset.range k, τ ((poincareMap hfK τ)^[j] (X 0)))
                      (∑ j ∈ Finset.range (k + 1), τ ((poincareMap hfK τ)^[j] (X 0))),
                    A ≤ σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ∧
                    σ * ‖X σ - xs (σ - ∑ j ∈ Finset.range k,
                      τ ((poincareMap hfK τ)^[j] (X 0)))‖ ^ 4 ≤ B ∧
                    σ * Metric.infDist (X σ) (range xs) ^ 4 ≤ B)) ∧
          (r14BoundaryCoeff (Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)))
            (Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) (nf14Coeff μ Pf 3 2)
            (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, Cp, ρ, hρ, hTay⟩ :=
    AndronovWittDegenerateField.exists_jet_poincareMap (N := 5) hf hfK hxs hT hper hne
      (by norm_num)
  exact ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨Cp, ρ, hρ, hTay⟩,
    orbit_of_resonance14_boundary_constructed hfK hxs hT hper hne hr hsT hsec hPp hPD hμ h4 h2
      hMV hWM hWV hL hS hρ hTay⟩

end Orbit

end powerlib.Periodic.StrongResonanceBoundaryReduction
