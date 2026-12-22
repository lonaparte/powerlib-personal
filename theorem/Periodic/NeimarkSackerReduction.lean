import theorem.Periodic.DegenerateFoldReduction
import theorem.Periodic.DegenerateFlipOrbit
import theorem.Map.NeimarkSacker
import theorem.Periodic.ReducedMapRate

/-! # A pair of critical multipliers `e^{±iθ}` of a map on `ℝⁿ`: the two-dimensional centre map

A fixed point `p` of a map `P : ℝⁿ → ℝⁿ` whose derivative `M` has a complex pair `μ, μ̄` of
multipliers on the unit circle and the rest of its spectrum inside has a two-dimensional centre
manifold, and the map restricted to it is a planar map with the rotation `z ↦ μ z` as linear
part; `theorem/Map/NeimarkSacker.lean` decides that planar map by the first Lyapunov coefficient.
This module builds the reduction, on the model of the one-dimensional reductions of
`theorem/Periodic/FlipReduction.lean` and `theorem/Periodic/DegenerateFoldReduction.lean`.

* **Splitting.** `V : ℝ² → ℝⁿ`, `W : ℝⁿ → ℝ²` with `M V = V A`, `W M = A W`, `W V = I`
  (`A = rotCLM μ` in the theorems); `Q = I − V W` (`pairProj`), `L = M − V A W` (`pairDeflate`):
  `Q M = L Q = L`, `L V = 0`, `W L = 0` (`pairDeflate_spec`). If `M ζ = μ ζ` for `ζ ∈ ℂⁿ`,
  `V x = x₀ Re ζ − x₁ Im ζ` satisfies `M V = V A`.
* **Coordinates** `Φ e = (W e, T Q e)` with the weighted orbit embedding `T` of `L`
  (`pairCoord`, `pairInv`; `FlipReduction.orbitEmb`), in which `P` reads
  `(x, u) ↦ (A x + f(x, u), B̂ u + g(x, u))` (`pairCoord_conj`); the centre manifold of the cut-off
  map (`theorem/Map/CenterManifold.lean`, `A` an isometry), the reduction principle and the
  approximation theorem (`theorem/Map/CenterReduction.lean`) give, for a candidate surface
  `x ↦ p + V x + φ(x)` with defect `O(‖x‖^q)`, the restricted map
  `r(x) = A x + W N(V x + y(x))`, `y = φ + O(‖x‖^q)` (`exists_reduced_map_near_candidate_pair`),
  and with an expansion of order `q` of `P`, `r(x) = W(P(p + V x + φ(x)) − p) + O(‖x‖^{q+1})`
  (`exists_reduced_map_of_candidate_pair_taylor`). `r` is the map restricted to the invariant
  surface `x ↦ p + V x + y(x)` (`P(p + V x + y x) = p + V(r x) + y(r x)` near `p`, `y`
  `1`-Lipschitz, `W ∘ y = 0`), and every orbit of `P` that stays near `p` is shadowed at a
  geometric rate by the `r`-orbit on the surface from its asymptotic phase
  (`Map.CenterManifold.norm_iterate_sub_asymptoticPhase_le`). Two-sided algebraic rates of `r`
  of the form `‖rᵏ x‖^q (1 + A k ‖x‖^q) ≤ B ‖x‖^q` transfer to every orbit of `P` near a Lyapunov
  stable `p` (upper) and along the surface (lower; `ReducedMapRate.rate_of_reduced`, part of
  `exists_reduced_map_of_candidate_pair_taylor`); the exact rate `k ‖w_k‖^{2j} → 1/(j |ρ_j|)` and
  the escape time are `theorem/Periodic/NeimarkSackerRateReduction.lean`.
* **The decision.** With `q = 3` the planar polynomial of the restricted map decides through
  `Map.neimarkSacker_planar` (`neimarkSacker_of_candidate`). With the quadratic candidate
  `φ(x) = H(x, x)`, `H(A x, A x) − L H(x, x) = Q P₂(V x, V x)`, the defect is `O(‖x‖³)` and the
  planar map along the candidate is `σ(x) = A x + W(P₂(γ, γ) + P₃(γ, γ, γ)) + O(‖x‖⁴)`,
  `γ = V x + H(x, x)`: its complex Taylor coefficients `g` to third order give
  `c₁ = nsCoeff μ g`, and `Re(μ̄ c₁) < 0` gives local asymptotic stability, `> 0` instability
  (`neimarkSacker_of_jet`).

Scope.
* The map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, a map `P` with fixed point `p` and strict
  derivative `M`; its expansion of order three
  `‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ 3} Pⱼ(e, …, e)‖ ≤ K ‖e‖⁴` (`Pⱼ` homogeneous `j`-linear, not
  assumed symmetric) is a **hypothesis**. The spectral hypothesis is the splitting `(V, W)` with
  a power of `L` of norm below one (every multiplier off the critical pair strictly inside the
  unit circle); no resonance `μᵏ = 1` (`k ≤ 4`); the strong resonances `k = 3, 4` are
  `theorem/Periodic/StrongResonanceReduction.lean`.
* The coefficients `g` enter as the third-order Taylor polynomial of an explicit planar
  polynomial in `P₂`, `P₃`, `V`, `W`, `H` (in the complex coordinate `Map.cplx`). The solution `H`
  of the homological equation exists (`exists_bilin_homological`: `H ↦ H(A·, A·) − L H` is
  injective since `A` is an isometry and the powers of `L` tend to `0`, hence onto; no
  non-resonance is needed for it), and `exists_neimarkSacker` states the verdict with `H`
  constructed. Kuznetsov's formula with the resolvents `(I − M)⁻¹`, `(μ² I − M)⁻¹` on the
  complexification is `theorem/Periodic/NeimarkSackerResolvent.lean`
  (`NeimarkSackerResolvent.kz_nsCoeff`, `NeimarkSackerResolvent.neimarkSacker_resolvent`).
* `Re(μ̄ c₁) = 0` is not decided by `c₁` (`Map.ns_coeff_zero_undecided` for `c₁ = 0`,
  `Map.ns_lyapunov_zero_undecided` for `c₁ ≠ 0`); the next orders decide
  by the first nonvanishing radial coefficient of the normal form
  (`theorem/Map/NeimarkSackerHigher.lean`, `theorem/Periodic/NeimarkSackerHigherReduction.lean`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (Neimark–Sacker
normal form) and §5.4 (centre manifolds of maps; the restricted map by the projection method);
Carr, *Applications of Centre Manifold Theory* (1981), Ch. 2; Iooss, *Bifurcation of Maps and
Applications* (1979); the open items of `theorem/Periodic/FoldReduction.lean` (Scope: "… or
complex pairs") and `theorem/Periodic/AndronovWittCritical.lean` (Scope: "a pair of complex
critical multipliers [is] not treated").

Results.
* The splitting: `pairProj`, `pairDeflate`, `pairProj_apply`, `pairDeflate_apply`,
  `pairProj_spec`, `pairDeflate_spec`.
* Coordinates: `pairCoord`, `pairInv`, `pairInv_apply`, `pairInv_pairCoord`, `pairCoord_pairInv`,
  `pairCoord_linear`, `pairF`, `pairG`, `lipschitzWith_pairCut`, `pairCoord_conj`.
* The reduction: `exists_reduced_map_near_candidate_pair`,
  `exists_reduced_map_of_candidate_pair_taylor`; `rotCLM_spec` (the rotation is an isometry onto
  the plane).
* **The decisions**: `neimarkSacker_of_candidate`, `neimarkSacker_of_jet`.
* **The candidate exists**: `pow_norm_small`, `exists_bilin_homological`; the decision with the
  candidate constructed, `exists_neimarkSacker`.
* Maps of `Fin n → ℝ` (a Poincaré map in coordinates) read on `ℝⁿ`: `euclid_splitting` (the
  splitting and its deflated map), `euclidMap_expansion` (fixed
  point, strict derivative and expansion of `FlipOrbit.euclidMap F`), `pow_toLin_norm_small`
  (the powers of a Schur stable matrix on `Fin n → ℝ` become arbitrarily small).

Corrections.
None: an extension (the complex pair of critical multipliers of a fixed point with a stable
complement, decided beyond the linearization).

Family and connection conclusions.
None: static evidence on maps (the period or Poincaré map of a periodic orbit).
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Periodic.NeimarkSackerReduction

open FlipReduction

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The splitting along a two-dimensional centre space -/

/-- The projection `Q = I − V W` onto `ker W` along the centre space `range V`. -/
def pairProj (V : ℝ² →L[ℝ] ℝⁿ) (W : ℝⁿ →L[ℝ] ℝ²) : ℝⁿ →L[ℝ] ℝⁿ :=
  ContinuousLinearMap.id ℝ ℝⁿ - V.comp W

/-- The deflated map `L = M − V A W`: `M` on `ker W`, `0` on the centre space. -/
def pairDeflate (M : ℝⁿ →L[ℝ] ℝⁿ) (V : ℝ² →L[ℝ] ℝⁿ) (W : ℝⁿ →L[ℝ] ℝ²) (A : ℝ² →L[ℝ] ℝ²) :
    ℝⁿ →L[ℝ] ℝⁿ :=
  M - V.comp (A.comp W)

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

@[tmio T, powerlib_foundation] theorem pairProj_apply (e : ℝⁿ) :
    pairProj V W e = e - V (W e) := by simp [pairProj]

@[tmio T, powerlib_foundation] theorem pairDeflate_apply (e : ℝⁿ) :
    pairDeflate M V W A e = M e - V (A (W e)) := by simp [pairDeflate]

/-- `W Q = 0` and `Q V = 0` when `W V = I`. -/
@[tmio T, powerlib_foundation] theorem pairProj_spec (hWV : ∀ x, W (V x) = x) :
    (∀ e, W (pairProj V W e) = 0) ∧ (∀ x, pairProj V W (V x) = 0) := by
  refine ⟨fun e => ?_, fun x => ?_⟩
  · rw [pairProj_apply, map_sub, hWV, sub_self]
  · rw [pairProj_apply, hWV, sub_self]

/-- **The deflated map commutes with the splitting.** With `M V = V A`, `W M = A W`, `W V = I`:
`Q M = L Q = L`, `L V = 0`, `W L = 0`. -/
@[tmio T, powerlib_foundation] theorem pairDeflate_spec (hMV : ∀ x, M (V x) = V (A x))
    (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x) (e : ℝⁿ) :
    pairProj V W (M e) = pairDeflate M V W A (pairProj V W e) ∧
      pairDeflate M V W A (pairProj V W e) = pairDeflate M V W A e ∧
      W (pairDeflate M V W A e) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [pairProj_apply, pairDeflate_apply, map_sub, hMV, hWV, hWM, sub_self, sub_zero]
  · simp only [pairProj_apply, pairDeflate_apply, map_sub, hMV, hWV, sub_self, sub_zero]
  · rw [pairDeflate_apply, map_sub, hWM, hWV, sub_self]

/-! ## Coordinates -/

/-- The coordinates `Φ e = (W e, T (Q e))` on `ℝ² × (Fin m → ℝⁿ)`, with the weighted orbit
embedding `T` of the deflated map. -/
def pairCoord (M : ℝⁿ →L[ℝ] ℝⁿ) (V : ℝ² →L[ℝ] ℝⁿ) (W : ℝⁿ →L[ℝ] ℝ²) (A : ℝ² →L[ℝ] ℝ²)
    (m : ℕ) (θ : ℝ) : ℝⁿ →L[ℝ] ℝ² × (Fin m → ℝⁿ) :=
  W.prod ((orbitEmb m θ (pairDeflate M V W A)).comp (pairProj V W))

/-- Its left inverse `Ψ (x, u) = V x + u₀`. -/
def pairInv (V : ℝ² →L[ℝ] ℝⁿ) {m : ℕ} (hm : 0 < m) : ℝ² × (Fin m → ℝⁿ) →L[ℝ] ℝⁿ :=
  V.comp (ContinuousLinearMap.fst ℝ ℝ² (Fin m → EuclideanSpace ℝ (Fin n))) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n))
      ⟨0, hm⟩).comp (ContinuousLinearMap.snd ℝ ℝ² (Fin m → EuclideanSpace ℝ (Fin n)))

@[tmio T, powerlib_foundation] theorem pairInv_apply {m : ℕ} (hm : 0 < m)
    (q : ℝ² × (Fin m → ℝⁿ)) : pairInv V hm q = V q.1 + q.2 ⟨0, hm⟩ := by
  simp [pairInv]

/-- `Ψ ∘ Φ = id`. -/
@[tmio T, powerlib_foundation] theorem pairInv_pairCoord {m : ℕ} (hm : 0 < m) (θ : ℝ)
    (e : ℝⁿ) : pairInv V hm (pairCoord M V W A m θ e) = e := by
  rw [pairInv_apply]
  simp only [pairCoord, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, orbitEmb_zero, pairProj_apply]
  abel

/-- Points `(x, T (Q y))` are in the range of `Φ`. -/
@[tmio T, powerlib_foundation] theorem pairCoord_pairInv (hWV : ∀ x, W (V x) = x) {m : ℕ}
    (hm : 0 < m) (θ : ℝ) (x : ℝ²) (y : ℝⁿ) :
    pairCoord M V W A m θ (pairInv V hm (x, orbitEmb m θ (pairDeflate M V W A)
      (pairProj V W y))) = (x, orbitEmb m θ (pairDeflate M V W A) (pairProj V W y)) := by
  obtain ⟨hWQ, hQV⟩ := pairProj_spec hWV
  rw [pairInv_apply]
  simp only [pairCoord, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, orbitEmb_zero]
  refine Prod.ext ?_ ?_
  · simp only [map_add, hWV, hWQ, add_zero]
  · simp only [map_add, hQV, zero_add]
    congr 1
    rw [pairProj_apply (e := pairProj V W y), hWQ, map_zero, sub_zero]

/-- The linear part in the coordinates: `Φ (M e) = (A (Φ e)₁, B̂ (Φ e)₂)`. -/
@[tmio T, powerlib_foundation] theorem pairCoord_linear (hMV : ∀ x, M (V x) = V (A x))
    (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ : θ ≠ 0) (e : ℝⁿ) :
    pairCoord M V W A m θ (M e) = (A (pairCoord M V W A m θ e).1,
      orbitShift m hm θ (pairDeflate M V W A) (pairCoord M V W A m θ e).2) := by
  simp only [pairCoord, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  refine Prod.ext ?_ ?_
  · exact hWM e
  · simp only
    rw [orbitShift_orbitEmb hm hθ, (pairDeflate_spec hMV hWM hWV e).1]

/-- The nonlinearity read in the coordinates, centre component. -/
def pairF (M : ℝⁿ →L[ℝ] ℝⁿ) (V : ℝ² →L[ℝ] ℝⁿ) (W : ℝⁿ →L[ℝ] ℝ²) (A : ℝ² →L[ℝ] ℝ²) {m : ℕ}
    (hm : 0 < m) (θ : ℝ) (Nc : ℝⁿ → ℝⁿ) (q : ℝ² × (Fin m → ℝⁿ)) : ℝ² :=
  (pairCoord M V W A m θ (Nc (pairInv V hm q))).1

/-- The nonlinearity read in the coordinates, stable component. -/
def pairG (M : ℝⁿ →L[ℝ] ℝⁿ) (V : ℝ² →L[ℝ] ℝⁿ) (W : ℝⁿ →L[ℝ] ℝ²) (A : ℝ² →L[ℝ] ℝ²) {m : ℕ}
    (hm : 0 < m) (θ : ℝ) (Nc : ℝⁿ → ℝⁿ) (q : ℝ² × (Fin m → ℝⁿ)) : Fin m → ℝⁿ :=
  (pairCoord M V W A m θ (Nc (pairInv V hm q))).2

@[tmio T, powerlib_foundation] theorem lipschitzWith_pairCut {m : ℕ} (hm : 0 < m) (θ : ℝ)
    {Nc : ℝⁿ → ℝⁿ} {ε' : NNReal} (hN : LipschitzWith ε' Nc) :
    LipschitzWith (‖pairCoord M V W A m θ‖₊ * ε' * ‖pairInv V hm‖₊) (pairF M V W A hm θ Nc) ∧
      LipschitzWith (‖pairCoord M V W A m θ‖₊ * ε' * ‖pairInv V hm‖₊)
        (pairG M V W A hm θ Nc) := by
  have h := ((pairCoord M V W A m θ).lipschitzWith.comp hN).comp (pairInv V hm).lipschitzWith
  refine ⟨?_, ?_⟩
  · have := LipschitzWith.prod_fst.comp h
    rw [one_mul] at this
    exact this
  · have := LipschitzWith.prod_snd.comp h
    rw [one_mul] at this
    exact this

/-- **The map in the coordinates.** Where the cut-off `Ñ` equals the nonlinearity, the map
`G e = P(p + e) − p` is read through `Φ` as the split map with linear part `(A, B̂)`. -/
@[tmio T, powerlib_foundation] theorem pairCoord_conj {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hMV : ∀ x, M (V x) = V (A x)) (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x)
    {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : θ ≠ 0) {Nc : ℝⁿ → ℝⁿ} {e : ℝⁿ}
    (he : Nc e = nonlin P p M e) :
    pairCoord M V W A m θ (P (p + e) - p) =
      Map.CenterManifold.splitMap A (orbitShift m hm θ (pairDeflate M V W A))
        (pairF M V W A hm θ Nc) (pairG M V W A hm θ Nc) (pairCoord M V W A m θ e) := by
  have hG : P (p + e) - p = M e + Nc (pairInv V hm (pairCoord M V W A m θ e)) := by
    rw [pairInv_pairCoord hm θ e, he, nonlin]; abel
  rw [hG, map_add, pairCoord_linear hMV hWM hWV hm hθ e]
  simp only [Map.CenterManifold.splitMap, pairF, pairG]
  rfl

/-! ## The centre manifold near a candidate surface -/

/-- **The centre manifold near a candidate surface.** Let `P : ℝⁿ → ℝⁿ` fix `p` with strict
derivative `M`, and let `V : ℝ² → ℝⁿ`, `W : ℝⁿ → ℝ²` split off a two-dimensional centre space:
`M V = V A`, `W M = A W`, `W V = I`, `A` an isometry of `ℝ²` onto itself, and a power of the
deflated map `L = M − V A W` of norm below one. Let `φ : ℝ² → ℝⁿ` (`φ(0) = 0`, `Dφ(0) = 0`
strictly, `W ∘ φ = 0`) describe a candidate surface `x ↦ p + V x + φ(x)` whose invariance defect
`Q(P(p + V x + φ x) − p) − φ(W(P(p + V x + φ x) − p))` is `O(‖x‖^q)` (`Q = I − V W`, `q ≥ 1`).
Then there are a map `r : ℝ² → ℝ²` (the map restricted to a centre manifold, in the coordinate
`W`) and the stable coordinate `y` of that centre manifold, with `y(x) = φ(x) + O(‖x‖^q)` and
`r(x) = A x + W N(V x + y(x))` near `0` (`N e = P(p + e) − p − M e`), whose local asymptotic
stability gives that of `P` at `p` and which is Lyapunov stable exactly when `P` is. Moreover `r`
**is** the map restricted to the surface `x ↦ p + V x + y(x)` (`y` is `1`-Lipschitz, `W ∘ y = 0`,
`y(0) = 0`, `r(0) = 0`): on a ball `‖V x + y(x)‖ < ρ`, `P(p + V x + y x) = p + V(r x) + y(r x)`;
and every orbit of `P` that stays in that ball is shadowed by an orbit of `r` on the surface, from
its asymptotic phase `ψ(e)` (`‖ψ e‖ ≤ C ‖e‖`):
`‖Pᵏ(p + e) − p − (V(rᵏ(ψ e)) + y(rᵏ(ψ e)))‖ ≤ C ϑᵏ ‖e‖` with `ϑ < 1`. -/
@[tmio T, powerlib_foundation] theorem exists_reduced_map_near_candidate_pair {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (A x))
    (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x) (hAn : ∀ x, ‖A x‖ = ‖x‖)
    (hAs : Function.Surjective A) {m : ℕ} (hm : 0 < m) (hLm : ‖pairDeflate M V W A ^ m‖ < 1)
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0) {q : ℕ} (hq : 1 ≤ q)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ q) :
    ∃ r : ℝ² → ℝ², ∃ y : ℝ² → ℝⁿ,
      (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ q) ∧
      (∀ᶠ x in 𝓝 0, r x = A x + W (nonlin P p M (V x + y x))) ∧
      (Map.LocalAsymptoticStable r 0 → Map.LocalAsymptoticStable P p) ∧
      (Map.LyapunovStable r 0 ↔ Map.LyapunovStable P p) ∧
      LipschitzWith 1 y ∧ (∀ x, W (y x) = 0) ∧ y 0 = 0 ∧ r 0 = 0 ∧
      ∃ ρ > 0, (∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x))) ∧
        ∃ ψ : ℝⁿ → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ (∀ e, ‖ψ e‖ ≤ C * ‖e‖) ∧
          ∀ e k, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) →
            ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖ := by
  set Ld := pairDeflate M V W A with hLdef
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
  set Φ := pairCoord M V W A m θ with hΦ
  set Ψ := pairInv (n := n) V hm with hΨ
  set B := orbitShift m hm θ Ld with hBdef
  have hA : ∀ x, 1 * ‖x‖ ≤ ‖A x‖ := fun x => by rw [hAn, one_mul]
  have hB : ∀ u, ‖B u‖ ≤ θ * ‖u‖ := norm_orbitShift_le hm hθ0 hθm
  -- the cut-off nonlinearity
  obtain ⟨hN', hN0⟩ := nonlin_spec hP hPp
  set ε' : NNReal := ε / ((‖Φ‖₊ + 1) * (‖Ψ‖₊ + 1)) with hε'
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨ρ₁, hρ₁, Nc, hNcl, hNc0, hNcN⟩ :=
    Map.CenterManifold.exists_lipschitz_cutoff hN' hN0 hε'0
  set f := pairF M V W A hm θ Nc with hfdef
  set g := pairG M V W A hm θ Nc with hgdef
  have hK : ‖Φ‖₊ * ε' * ‖Ψ‖₊ ≤ ε := by
    rw [hε', ← NNReal.coe_le_coe]
    push_cast
    have ha := norm_nonneg Φ
    have hb := norm_nonneg Ψ
    have hε := ε.coe_nonneg
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε ha, mul_nonneg hε hb, mul_nonneg (mul_nonneg hε ha) hb]
  have hfl : LipschitzWith ε f := (lipschitzWith_pairCut hm θ hNcl).1.weaken hK
  have hgl : LipschitzWith ε g := (lipschitzWith_pairCut hm θ hNcl).2.weaken hK
  have hf0 : f 0 = 0 := by simp [hfdef, pairF, hNc0]
  have hg0 : g 0 = 0 := by simp [hgdef, pairG, hNc0]
  -- the centre manifold, its range and its graph
  set h := Map.CenterManifold.centreGraph A B f g with hhdef
  obtain ⟨hh, hh0, hinv⟩ :=
    Map.CenterManifold.centreGraph_spec hAs hA hB hθ0.le hfl hgl hf0 hg0 (by simpa using hgap)
  set T : ℝⁿ →L[ℝ] (Fin m → ℝⁿ) := (orbitEmb m θ Ld).comp (pairProj V W) with hTdef
  set Kr : Submodule ℝ (Fin m → ℝⁿ) := LinearMap.range (T : ℝⁿ →ₗ[ℝ] (Fin m → ℝⁿ)) with hKr
  have hKc : IsClosed (Kr : Set (Fin m → ℝⁿ)) := Submodule.closed_of_finiteDimensional _
  have hBK : ∀ y ∈ Kr, B y ∈ Kr := by
    rintro _ ⟨z, rfl⟩
    refine ⟨M z, ?_⟩
    simp only [hTdef, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
      Function.comp_apply, hBdef]
    rw [orbitShift_orbitEmb hm hθ0.ne', (pairDeflate_spec hMV hWM hWV z).1]
  have hgK : ∀ x, ∀ y ∈ Kr, g (x, y) ∈ Kr := fun x y _ => ⟨Nc (Ψ (x, y)), rfl⟩
  have hhK : ∀ x, h x ∈ Kr := fun x =>
    Map.CenterManifold.centreGraph_mem hKc hBK hgK hAs hA hB hθ0.le hfl hgl hf0 hg0
      (by simpa using hgap) x
  have hgraph : ∀ x, Φ (Ψ (x, h x)) = (x, h x) := fun x => by
    obtain ⟨z, hz⟩ := hhK x
    rw [← hz]
    exact pairCoord_pairInv hWV hm θ x z
  -- the map read in the coordinates
  have hG : ∀ e, ‖e‖ < ρ₁ →
      Φ ((fun e => P (p + e) - p) e) = Map.CenterManifold.splitMap A B f g (Φ e) :=
    fun e he => pairCoord_conj hMV hWM hWV hm hθ0.ne' (hNcN e he.le)
  -- identities along a surface `e = V x + y`, `W y = 0`
  have hPe : ∀ e, P (p + e) - p = M e + nonlin P p M e := fun e => by simp only [nonlin]; abel
  have hWP : ∀ (x : ℝ²) (y : ℝⁿ), W y = 0 →
      W (P (p + (V x + y)) - p) = A x + W (nonlin P p M (V x + y)) := fun x y hy => by
    rw [hPe, map_add, hWM, map_add, hWV, hy, add_zero]
  -- the candidate graph in the coordinates
  set φc : ℝ² → (Fin m → ℝⁿ) := fun x => orbitEmb m θ Ld (φ x) with hφcdef
  have hφc0 : φc 0 = 0 := by simp [hφcdef, hφ0]
  have hφc : HasStrictFDerivAt φc (0 : ℝ² →L[ℝ] (Fin m → ℝⁿ)) 0 := by
    have h3 := (orbitEmb m θ Ld).hasStrictFDerivAt.comp (0 : ℝ²) hφ
    simpa using h3
  have hx1 : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
    simpa using (isBigO_refl (fun x : ℝ² => x) (𝓝 0)).norm_right
  have hφO : φ =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
    have h1 := hφ.hasFDerivAt.isLittleO
    have h2 : φ =O[𝓝 0] fun x : ℝ² => x := by
      refine (h1.isBigO.congr_left fun x => ?_).congr_right fun x => ?_ <;> simp [hφ0]
    exact h2.norm_right.congr_right fun x => (pow_one _).symm
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] fun x => ‖x‖ ^ 1 := (V.isBigO_comp _ _).trans hx1
  have heφ : (fun x : ℝ² => V x + φ x) =O[𝓝 0] fun x => ‖x‖ ^ 1 := hVO.add hφO
  have hnorm0 : Tendsto (fun x : ℝ² => ‖x‖ ^ 1) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := ℝ²)).pow 1
  have hevφ : ∀ᶠ x : ℝ² in 𝓝 0, ‖V x + φ x‖ ≤ ρ₁ := by
    have := (heφ.trans_tendsto hnorm0).eventually (Metric.closedBall_mem_nhds 0 hρ₁)
    filter_upwards [this] with x hx
    simpa using hx
  -- its invariance defect is `−T D` with the defect `D` in `ℝⁿ`
  have hDc : (fun x => φc (A x + f (x, φc x)) - B (φc x) - g (x, φc x)) =O[𝓝 0]
      fun x => ‖x‖ ^ q := by
    refine (((orbitEmb m θ Ld).isBigO_comp _ _).trans hD).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hevφ] with x hx1
    have hΨφ : pairInv V hm (x, φc x) = V x + φ x := by
      rw [pairInv_apply]
      show V x + orbitEmb m θ Ld (φ x) ⟨0, hm⟩ = _
      rw [orbitEmb_zero]
    have hNe := hNcN _ hx1
    have hfφ : f (x, φc x) = W (nonlin P p M (V x + φ x)) := by
      simp only [hfdef, pairF, hΨφ, hNe]; rfl
    have hgφ : g (x, φc x) = orbitEmb m θ Ld (pairProj V W (nonlin P p M (V x + φ x))) := by
      simp only [hgdef, pairG, hΨφ, hNe]; rfl
    have hc : A x + f (x, φc x) = W (P (p + (V x + φ x)) - p) := by
      rw [hfφ, hWP x (φ x) (hWφ x)]
    have hQP : pairProj V W (P (p + (V x + φ x)) - p) =
        Ld (φ x) + pairProj V W (nonlin P p M (V x + φ x)) := by
      rw [hPe, map_add, (pairDeflate_spec hMV hWM hWV _).1, (pairDeflate_spec hMV hWM hWV _).2.1]
      rw [hLdef, pairDeflate_apply, pairDeflate_apply, map_add, hMV, map_add, hWV, hWφ, add_zero]
      simp only [map_zero, sub_zero]
      abel
    show -(orbitEmb m θ Ld (pairProj V W (P (p + (V x + φ x)) - p) -
        φ (W (P (p + (V x + φ x)) - p)))) =
      orbitEmb m θ Ld (φ (A x + f (x, φc x))) - B (orbitEmb m θ Ld (φ x)) - g (x, φc x)
    rw [hc, hBdef, orbitShift_orbitEmb hm hθ0.ne', hgφ, hQP]
    simp only [map_sub, map_add]
    abel
  -- the approximation of the centre manifold by the candidate
  have happrox := Map.CenterManifold.isBigO_sub_of_defect hAs hA hB hθ0.le hfl hgl hf0 hg0
    (by simpa using hεa) hh hh0 hinv hφc hφc0 hq hDc (by simpa using hκq) (by simpa using hκ1)
  set π₀ : (Fin m → ℝⁿ) →L[ℝ] ℝⁿ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) ⟨0, hm⟩
    with hπ₀
  have hy : (fun x : ℝ² => h x ⟨0, hm⟩ - φ x) =O[𝓝 0] fun x => ‖x‖ ^ q := by
    refine ((π₀.isBigO_comp _ _).trans happrox).congr_left fun x => ?_
    show (h x - orbitEmb m θ Ld (φ x)) ⟨0, hm⟩ = _
    rw [Pi.sub_apply, orbitEmb_zero]
  have heh : (fun x : ℝ² => V x + h x ⟨0, hm⟩) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
    have := heφ.add (hy.trans (isBigO_norm_pow_of_le hq))
    refine this.congr_left fun x => ?_
    abel
  have hevh : ∀ᶠ x : ℝ² in 𝓝 0, ‖V x + h x ⟨0, hm⟩‖ ≤ ρ₁ := by
    have := (heh.trans_tendsto hnorm0).eventually (Metric.closedBall_mem_nhds 0 hρ₁)
    filter_upwards [this] with x hx
    simpa using hx
  refine ⟨Map.CenterManifold.reducedMap A f h, fun x => h x ⟨0, hm⟩, hy, ?_,
    fun hr => localAsymptoticStable_of_translate
      (Map.CenterManifold.localAsymptoticStable_of_reduced hB hθ0.le hfl hgl hθ2 hh hh0 hinv
        (pairInv_pairCoord hm θ) hρ₁ hG hr),
    ⟨fun hr => lyapunovStable_of_translate
      (Map.CenterManifold.lyapunovStable_of_reduced hAs hA hB hθ0.le hfl hgl
        (by simpa using hgap) hθ2 hh hh0 hinv (pairInv_pairCoord hm θ) hρ₁ hG hr),
    fun hLS => Map.CenterManifold.lyapunovStable_reduced hh hh0 hinv hgraph hρ₁ hG
      (lyapunovStable_translate hLS)⟩, ?_, fun x => ?_, ?_, ?_, ρ₁, hρ₁,
    fun x hx => ?_, ?_⟩
  · filter_upwards [hevh] with x hxh
    have hΨh : pairInv V hm (x, h x) = V x + h x ⟨0, hm⟩ := by rw [pairInv_apply]
    have hfh : f (x, h x) = W (nonlin P p M (V x + h x ⟨0, hm⟩)) := by
      simp only [hfdef, pairF, hΨh, hNcN _ hxh]; rfl
    rw [Map.CenterManifold.reducedMap, hfh]
  -- the surface `y` is `1`-Lipschitz and lies in `ker W`
  · refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    calc ‖h x ⟨0, hm⟩ - h x' ⟨0, hm⟩‖ = ‖(h x - h x') ⟨0, hm⟩‖ := rfl
      _ ≤ ‖h x - h x'‖ := norm_le_pi_norm _ _
      _ ≤ ‖x - x'‖ := by simpa using hh.norm_sub_le x x'
  · obtain ⟨z, hz⟩ := hhK x
    show W (h x ⟨0, hm⟩) = 0
    rw [← hz]
    show W (orbitEmb m θ Ld (pairProj V W z) ⟨0, hm⟩) = 0
    rw [orbitEmb_zero]
    exact (pairProj_spec hWV).1 z
  · show h 0 ⟨0, hm⟩ = 0
    rw [show h 0 = 0 from hh0]
    rfl
  · show A 0 + f (0, h 0) = 0
    rw [show h 0 = 0 from hh0, map_zero, zero_add, Prod.mk_zero_zero]
    exact hf0
  -- the conjugacy on the surface
  · have hΨh : Ψ (x, h x) = V x + h x ⟨0, hm⟩ := by rw [hΨ, pairInv_apply]
    have hΨr : Ψ (Map.CenterManifold.reducedMap A f h x,
        h (Map.CenterManifold.reducedMap A f h x)) =
        V (Map.CenterManifold.reducedMap A f h x) +
          h (Map.CenterManifold.reducedMap A f h x) ⟨0, hm⟩ := by rw [hΨ, pairInv_apply]
    have h1 : Φ (P (p + Ψ (x, h x)) - p) = (Map.CenterManifold.reducedMap A f h x,
        h (Map.CenterManifold.reducedMap A f h x)) := by
      have := hG (Ψ (x, h x)) (by rw [hΨh]; exact hx)
      rw [hgraph x, Map.CenterManifold.splitMap_graph hinv] at this
      exact this
    have h2 : P (p + Ψ (x, h x)) - p = Ψ (Map.CenterManifold.reducedMap A f h x,
        h (Map.CenterManifold.reducedMap A f h x)) := by
      rw [← h1, hΨ, pairInv_pairCoord hm θ]
    show P (p + (V x + h x ⟨0, hm⟩)) = p + (V (Map.CenterManifold.reducedMap A f h x) +
      h (Map.CenterManifold.reducedMap A f h x) ⟨0, hm⟩)
    rw [← hΨh, ← hΨr, ← h2]
    abel
  -- the asymptotic phase
  · have hgap1 : θ + 3 * (ε : ℝ) < 1 := by simpa using hgap
    have hd : 0 < 1 - θ - 3 * (ε : ℝ) := by linarith
    have hε0 := ε.coe_nonneg
    have hκ₁0 : 0 ≤ 1 + 2 * (ε : ℝ) / (1 - θ - 3 * ε) := by positivity
    have hκ₂0 : 0 ≤ 1 + (ε : ℝ) / (1 - θ - 3 * ε) := by positivity
    have hΦ0 := norm_nonneg Φ
    have hΨ0 := norm_nonneg Ψ
    refine ⟨fun e => Map.CenterManifold.asymptoticPhase A B f g h (Φ e),
      (1 + 2 * ε / (1 - θ - 3 * ε)) * ‖Φ‖ + 2 * ‖Ψ‖ * ((1 + ε / (1 - θ - 3 * ε)) * ‖Φ‖),
      θ + 2 * ε, by positivity, hθ2, fun e => ?_, fun e k hk => ?_⟩
    · have h1 : ‖Map.CenterManifold.asymptoticPhase A B f g h (Φ e)‖ ≤
          (1 + 2 * ε / (1 - θ - 3 * ε)) * ‖Φ e‖ :=
        Map.CenterManifold.norm_asymptoticPhase_le hAs hA hB hθ0.le hfl hgl
          (by simpa using hgap) hh hh0 hinv (Φ e)
      have h2 := mul_le_mul_of_nonneg_left (Φ.le_opNorm e) hκ₁0
      have h3 : 0 ≤ 2 * ‖Ψ‖ * ((1 + ε / (1 - θ - 3 * ε)) * ‖Φ‖) * ‖e‖ := by positivity
      show ‖Map.CenterManifold.asymptoticPhase A B f g h (Φ e)‖ ≤ _
      generalize ‖Map.CenterManifold.asymptoticPhase A B f g h (Φ e)‖ = u at h1 ⊢
      generalize (1 + 2 * (ε : ℝ) / (1 - θ - 3 * ε)) = κ₁ at h1 h2 ⊢
      generalize 2 * ‖Ψ‖ * ((1 + ε / (1 - θ - 3 * ε)) * ‖Φ‖) = κ₃ at h3 ⊢
      calc u ≤ κ₁ * (‖Φ‖ * ‖e‖) := h1.trans h2
        _ = κ₁ * ‖Φ‖ * ‖e‖ := by ring
        _ ≤ (κ₁ * ‖Φ‖ + κ₃) * ‖e‖ := by rw [add_mul]; exact le_add_of_nonneg_right h3
    · have hsmall : ∀ j < k, ‖(fun e => P (p + e) - p)^[j] e‖ < ρ₁ := fun j hj => by
        rw [iterate_translate]; exact hk j hj
      have hc := Map.CenterManifold.iterate_conj_of_norm_lt' hG hsmall
      rw [iterate_translate] at hc
      have hsh : ‖(Map.CenterManifold.splitMap A B f g)^[k] (Φ e) -
          (Map.CenterManifold.splitMap A B f g)^[k]
            (Map.CenterManifold.asymptoticPhase A B f g h (Φ e),
              h (Map.CenterManifold.asymptoticPhase A B f g h (Φ e)))‖ ≤
          (1 + ε / (1 - θ - 3 * ε)) * (θ + 2 * ε) ^ k * ‖(Φ e).2 - h (Φ e).1‖ :=
        Map.CenterManifold.norm_iterate_sub_asymptoticPhase_le hAs hA hB hθ0.le hfl
          hgl (by simpa using hgap) hh hinv (Φ e) k
      rw [Map.CenterManifold.splitMap_iterate_graph hinv, ← hc] at hsh
      generalize hz : (Map.CenterManifold.reducedMap A f h)^[k]
        (Map.CenterManifold.asymptoticPhase A B f g h (Φ e)) = z at hsh
      have hΨz : Ψ (z, h z) = V z + h z ⟨0, hm⟩ := by rw [hΨ, pairInv_apply]
      have he : P^[k] (p + e) - p - (V z + h z ⟨0, hm⟩) =
          Ψ (Φ (P^[k] (p + e) - p) - (z, h z)) := by
        rw [map_sub, hΨ, pairInv_pairCoord hm θ, ← hΨ, hΨz]
      have hq : ‖(Φ e).2 - h (Φ e).1‖ ≤ 2 * (‖Φ‖ * ‖e‖) := by
        have h1 : ‖h (Φ e).1‖ ≤ ‖(Φ e).1‖ := by
          have : ‖h (Φ e).1 - h 0‖ ≤ (1 : NNReal) * ‖(Φ e).1 - 0‖ := hh.norm_sub_le (Φ e).1 0
          rwa [show h 0 = 0 from hh0, sub_zero, sub_zero, NNReal.coe_one, one_mul] at this
        have h2 := norm_fst_le (Φ e)
        have h3 := norm_snd_le (Φ e)
        have h4 := Φ.le_opNorm e
        calc ‖(Φ e).2 - h (Φ e).1‖ ≤ ‖(Φ e).2‖ + ‖h (Φ e).1‖ := norm_sub_le _ _
          _ ≤ 2 * (‖Φ‖ * ‖e‖) := by linarith
      have hϑ : 0 ≤ (θ + 2 * (ε : ℝ)) ^ k := by positivity
      show ‖P^[k] (p + e) - p - (V z + h z ⟨0, hm⟩)‖ ≤ _
      rw [he]
      have hΨb := Ψ.le_opNorm (Φ (P^[k] (p + e) - p) - (z, h z))
      have k1 := mul_le_mul_of_nonneg_left hsh hΨ0
      have k2 : ‖Ψ‖ * ((1 + ε / (1 - θ - 3 * ε)) * (θ + 2 * ε) ^ k *
          ‖(Φ e).2 - h (Φ e).1‖) ≤ ‖Ψ‖ * ((1 + ε / (1 - θ - 3 * ε)) * (θ + 2 * ε) ^ k *
          (2 * (‖Φ‖ * ‖e‖))) := by gcongr
      have k3 : 0 ≤ (1 + 2 * ε / (1 - θ - 3 * ε)) * ‖Φ‖ * (θ + 2 * ε) ^ k * ‖e‖ := by
        positivity
      refine (hΨb.trans (k1.trans k2)).trans ?_
      generalize (1 + 2 * (ε : ℝ) / (1 - θ - 3 * ε)) = κ₁ at k3 ⊢
      generalize (1 + (ε : ℝ) / (1 - θ - 3 * ε)) = κ₂
      generalize (θ + 2 * (ε : ℝ)) ^ k = t at k3 ⊢
      calc ‖Ψ‖ * (κ₂ * t * (2 * (‖Φ‖ * ‖e‖))) = 2 * ‖Ψ‖ * (κ₂ * ‖Φ‖) * t * ‖e‖ := by ring
        _ ≤ (κ₁ * ‖Φ‖ + 2 * ‖Ψ‖ * (κ₂ * ‖Φ‖)) * t * ‖e‖ := by
          rw [add_mul, add_mul]; exact le_add_of_nonneg_left k3

/-- **The restricted map is the planar map along the candidate.** Under the hypotheses of
`exists_reduced_map_near_candidate_pair`, let `P` have an expansion of order `q`,
`‖P(p + e) − p − M e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ K ‖e‖^{q+1}` on `‖e‖ ≤ ρ₀`. Then the map
`r` restricted to the centre manifold satisfies `r(x) = W(P(p + V x + φ(x)) − p) + O(‖x‖^{q+1})`
(`FoldReduction.isBigO_sub_of_taylor_order`); the surface `y`, the conjugacy on it and the
asymptotic phase are those of `exists_reduced_map_near_candidate_pair`. If `p` is Lyapunov
stable for `P`, the algebraic rates of `r` transfer (`ReducedMapRate.rate_of_reduced`): an upper
rate `‖rᵏ x‖^q' (1 + A k ‖x‖^q') ≤ B ‖x‖^q'` gives the same form for every orbit of `P` near `p`,
a lower rate `‖x‖^q' ≤ B ‖rᵏ x‖^q' (1 + B k ‖x‖^q')` the same form along the surface. -/
@[tmio T, powerlib_foundation] theorem exists_reduced_map_of_candidate_pair_taylor
    {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} (hP : HasStrictFDerivAt P M p) (hPp : P p = p)
    (hMV : ∀ x, M (V x) = V (A x)) (hWM : ∀ e, W (M e) = A (W e)) (hWV : ∀ x, W (V x) = x)
    (hAn : ∀ x, ‖A x‖ = ‖x‖) (hAs : Function.Surjective A) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W A ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {q : ℕ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1))
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0) (hq : 1 ≤ q)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ q) :
    ∃ r : ℝ² → ℝ²,
      (fun x : ℝ² => r x - W (P (p + (V x + φ x)) - p)) =O[𝓝 0] (fun x => ‖x‖ ^ (q + 1)) ∧
      (Map.LocalAsymptoticStable r 0 → Map.LocalAsymptoticStable P p) ∧
      (Map.LyapunovStable r 0 ↔ Map.LyapunovStable P p) ∧
      ∃ y : ℝ² → ℝⁿ, (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ q) ∧
        LipschitzWith 1 y ∧ (∀ x, W (y x) = 0) ∧ y 0 = 0 ∧ r 0 = 0 ∧
        (Map.LyapunovStable P p → ∀ q' : ℕ, 0 < q' →
          ((∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖r^[k] x‖ ^ q' * (1 + A * k * ‖x‖ ^ q') ≤ B * ‖x‖ ^ q') →
            ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
              ‖P^[k] (p + e) - p‖ ^ q' * (1 + A * k * ‖e‖ ^ q') ≤ B * ‖e‖ ^ q') ∧
          ((∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖x‖ ^ q' ≤ B * ‖r^[k] x‖ ^ q' * (1 + B * k * ‖x‖ ^ q')) →
            ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
              ‖V x + y x‖ ^ q' ≤
                B * ‖P^[k] (p + (V x + y x)) - p‖ ^ q' * (1 + B * k * ‖V x + y x‖ ^ q'))) ∧
        ∃ ρ > 0, (∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x))) ∧
          ∃ ψ : ℝⁿ → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ (∀ e, ‖ψ e‖ ≤ C * ‖e‖) ∧
            ∀ e k, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) →
              ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖ := by
  obtain ⟨r, y, hy, hr, hLAS, hLS, hyL, hWy, hy0, hr0, ρ, hρ, hcj, ψ, C, ϑ, hϑ0, hϑ1, hψ,
    hsh⟩ :=
    exists_reduced_map_near_candidate_pair hP hPp hMV hWM hWV hAn hAs hm hLm hφ hφ0 hWφ hq hD
  refine ⟨r, ?_, hLAS, hLS, y, hy, hyL, hWy, hy0, hr0,
    fun hLS' q' hq' => ?_, ρ, hρ, hcj, ψ, C, ϑ, hϑ0, hϑ1, hψ, hsh⟩
  rotate_left
  · have hrr := ReducedMapRate.rate_of_reduced hWV hWy hyL hy0 hρ hcj hϑ0 hϑ1 hψ hsh hLS' hq'
    refine ⟨hrr.1, fun ⟨δ, hδ, B, hB, hlo⟩ => ?_⟩
    obtain ⟨δ', hδ', B', hB', h'⟩ :=
      hrr.2.1 (fun _ => True) ⟨δ, hδ, B, hB, fun x hx _ => hlo x hx⟩
    exact ⟨δ', hδ', B', hB', fun x hx => h' x hx trivial⟩
  have hTay' : ∀ e, ‖e‖ ≤ ρ₀ → ‖nonlin P p M e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (q + 1) := hTay
  have hg : Tendsto (fun x : ℝ² => ‖x‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hx : (fun x : ℝ² => x) =O[𝓝 0] fun x => ‖x‖ := (isBigO_refl _ _).norm_right
  have hφO : φ =O[𝓝 0] fun x => ‖x‖ := by
    have h1 := hφ.hasFDerivAt.isLittleO
    have h2 : φ =O[𝓝 0] fun x : ℝ² => x := by
      refine (h1.isBigO.congr_left fun x => ?_).congr_right fun x => ?_ <;> simp [hφ0]
    exact h2.norm_right
  have hy' : (fun x : ℝ² => y x - φ x) =O[𝓝 0] fun x => ‖x‖ :=
    hy.trans ((isBigO_norm_pow_of_le hq).congr_right fun x => pow_one _)
  have hyO : y =O[𝓝 0] fun x => ‖x‖ := (hy'.add hφO).congr_left fun x => sub_add_cancel _ _
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] fun x => ‖x‖ := (V.isBigO_comp _ _).trans hx
  have hα : (fun x : ℝ² => V x + y x) =O[𝓝 0] fun x => ‖x‖ := hVO.add hyO
  have hβ : (fun x : ℝ² => V x + φ x) =O[𝓝 0] fun x => ‖x‖ := hVO.add hφO
  have hαβ : (fun x : ℝ² => (V x + y x) - (V x + φ x)) =O[𝓝 0] fun x => ‖x‖ ^ q :=
    hy.congr_left fun x => by abel
  have hN := FoldReduction.isBigO_sub_of_taylor_order hρ₀ hTay' hg hα hβ hαβ
  have hPe : ∀ e, P (p + e) - p = M e + nonlin P p M e := fun e => by simp only [nonlin]; abel
  refine ((W.isBigO_comp _ _).trans hN).congr' ?_ (Eventually.of_forall fun x => by simp)
  filter_upwards [hr] with x hx
  rw [hx, hPe, map_add, hWM, map_add, hWV, hWφ, add_zero, map_sub]
  abel

/-- The rotation `rotCLM μ` of the plane is an isometry onto the plane when `|μ| = 1`. -/
@[tmio T, powerlib_foundation] theorem rotCLM_spec {μ : ℂ} (hμ : ‖μ‖ = 1) :
    (∀ x, ‖Map.rotCLM μ x‖ = ‖x‖) ∧ Function.Surjective (Map.rotCLM μ) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  refine ⟨fun x => ?_, fun y => ⟨Map.ofCplx (conj μ * Map.cplx y), ?_⟩⟩
  · rw [Map.rotCLM_apply, Map.norm_ofCplx, norm_mul, hμ, one_mul, Map.norm_cplx]
  · rw [Map.rotCLM_apply, Map.cplx_ofCplx, ← mul_assoc, hμc, one_mul]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply y

/-- **A pair of critical multipliers `μ, μ̄`, decided from a candidate surface.** Let `P : ℝⁿ → ℝⁿ`
fix `p` with strict derivative `M`, `|μ| = 1`, `μᵏ ≠ 1` for `k = 1, …, 4`, and let `V`, `W`
split off the centre space of `μ, μ̄` with the rotation `A = rotCLM μ` (`z ↦ μ z` in the complex
coordinate): `M V = V A`, `W M = A W`, `W V = I`, a power of `M − V A W` of norm below one (the
other multipliers inside the unit circle). Let `P` have an expansion of order three
(`‖P(p + e) − p − M e − P₂(e, e) − P₃(e, e, e)‖ ≤ K ‖e‖⁴`, `Pⱼ = Pj j`), let the candidate
surface `x ↦ p + V x + φ(x)` (`φ(0) = 0`, `Dφ(0) = 0`, `W ∘ φ = 0`) have defect `O(‖x‖³)`, and
let the planar map along it have, in the complex coordinate, the Taylor polynomial `nsJet μ g`
to third order: `cplx(W(P(p + V x + φ(x)) − p)) = nsJet μ g (cplx x) + O(‖x‖⁴)`. Then
`Re(μ̄ c₁) < 0` (`c₁ = nsCoeff μ g`) ⇒ `p` is locally asymptotically stable; `> 0` ⇒ unstable
(`Map.neimarkSacker_planar` for the restricted map). -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_of_candidate {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4)
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ 3)
    {g : ℕ → ℕ → ℂ}
    (hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - Map.nsJet μ g (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ 4) :
    ((conj μ * Map.nsCoeff μ g).re < 0 → Map.LocalAsymptoticStable P p) ∧
      (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨r, hrO, hLAS, hLS, -⟩ := exists_reduced_map_of_candidate_pair_taylor (q := 3) hP hPp
    hMV hWM hWV hAn hAs hm hLm hρ₀ hTay hφ hφ0 hWφ (by norm_num) hD
  -- the restricted map in the complex coordinate
  have hc : (fun x : ℝ² => Map.cplx (r x) - Map.nsJet μ g (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ 4 := by
    have h1 : (fun x : ℝ² => Map.cplx (r x) - Map.cplx (W (P (p + (V x + φ x)) - p))) =O[𝓝 0]
        fun x => ‖x‖ ^ 4 := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans hrO
      rw [one_mul, show Map.cplx (r x) - Map.cplx (W (P (p + (V x + φ x)) - p)) =
        Map.cplx (r x - W (P (p + (V x + φ x)) - p)) from
        (map_sub Complex.orthonormalBasisOneI.repr.symm _ _).symm, Map.norm_cplx]
    exact (h1.add hs).congr_left fun x => by ring
  obtain ⟨C, hC⟩ := hc.bound
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  obtain ⟨hst, hun⟩ := Map.neimarkSacker_planar (F := r) (K := C) (ρ := ρ / 2) hμ hres
    (half_pos hρ) fun x hx => by
      have := hball (show dist x 0 < ρ by rw [dist_zero_right]; linarith [half_lt_self hρ])
      rwa [norm_pow, norm_norm] at this
  exact ⟨fun hl => hLAS (hst hl).1, fun hl hP' => hun hl (hLS.mpr hP')⟩

/-- **A pair of critical multipliers `μ, μ̄`, decided from the Taylor coefficients.** In the
setting of `neimarkSacker_of_candidate` (`|μ| = 1`, `μᵏ ≠ 1` for `k ≤ 4`, `M V = V A`,
`W M = A W`, `W V = I`, `A = rotCLM μ`, a power of `L = M − V A W` of norm below one, the
expansion of order three with `P₂ = Pj 2`, `P₃ = Pj 3`), let the quadratic candidate
`φ(x) = H(x, x)` (`H` bilinear, `W H(x, x) = 0`) solve the homological equation
`H(A x, A x) − L H(x, x) = Q P₂(V x, V x)` (`Q = I − V W`). If the planar polynomial
`σ(x) = A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, `γ = V x + H(x, x)`, has in the complex coordinate the
Taylor polynomial `nsJet μ g` to third order — so `g` are the quadratic coefficients of
`W P₂(V·, V·)` and the cubic coefficients of `W(P₃(V·, V·, V·) + P₂(V·, H(·, ·)) +
P₂(H(·, ·), V·))` — then `Re(μ̄ c₁) < 0` (`c₁ = nsCoeff μ g`) ⇒ `p` is locally asymptotically
stable, and `> 0` ⇒ unstable. -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_of_jet {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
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
    ((conj μ * Map.nsCoeff μ g).re < 0 → Map.LocalAsymptoticStable P p) ∧
      (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable P p) := by
  set A := Map.rotCLM μ with hAdef
  set φ : ℝ² → ℝⁿ := fun x => H x x with hφdef
  -- the candidate is tangent to the centre space
  have hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0 := by
    have hb := H.isBoundedBilinearMap
    have h1 := hb.hasStrictFDerivAt ((0 : ℝ²), (0 : ℝ²))
    have h2 : HasStrictFDerivAt (fun x : ℝ² => (x, x))
        ((ContinuousLinearMap.id ℝ ℝ²).prod (ContinuousLinearMap.id ℝ ℝ²)) 0 :=
      (hasStrictFDerivAt_id 0).prodMk (hasStrictFDerivAt_id 0)
    have h3 := HasStrictFDerivAt.comp (0 : ℝ²) (f := fun x : ℝ² => (x, x)) h1 h2
    convert h3 using 1
    ext x
    simp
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
  have hφO2 : φ =O[𝓝 0] fun x => G x * G x := Dynamics.isBigO_bilin H hx hx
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
    have e1 := (Dynamics.isBigO_bilin H hδ hAδ).congr_right (fun x => by ring : ∀ x,
      G x ^ 2 * G x = G x ^ 3)
    have e2 := (Dynamics.isBigO_bilin H hAx hδ).congr_right (fun x => by ring : ∀ x,
      G x * G x ^ 2 = G x ^ 3)
    have e3 := (pairProj V W).isBigO_comp _ _ |>.trans hN3
    refine ((e3.sub (e1.add e2)).congr_left fun x => ?_)
    rw [hQP, hWP]
    have hH' := hH x
    simp only [hφdef, map_add, add_apply]
    rw [← sub_eq_zero]
    rw [map_sub]
    linear_combination (norm := abel_nf) hH'
  -- the planar map along the candidate
  have hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - Map.nsJet μ g (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ 4 := by
    have h1 : (fun x : ℝ² => Map.cplx (W (N (V x + φ x) - (Pj 2 (fun _ => V x + φ x) +
        Pj 3 (fun _ => V x + φ x))))) =O[𝓝 0] fun x => ‖x‖ ^ 4 := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans
        ((W.isBigO_comp _ _).trans (hR.congr_left fun x => by rw [hsum]))
      rw [one_mul, Map.norm_cplx]
    refine (h1.add hσ).congr_left fun x => ?_
    rw [hWP]
    simp only [Map.cplx_add, Map.cplx_sub, map_add, map_sub]
    ring
  exact neimarkSacker_of_candidate hμ hres hP hPp hMV hWM hWV hm hLm hρ₀ hTay hφ hφ0 hWH hD hs

/-! ## The quadratic candidate exists -/

/-- A power of norm below one makes the powers arbitrarily small. -/
@[tmio T, powerlib_foundation] theorem pow_norm_small {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] E} {m : ℕ} (hLm : ‖L ^ m‖ < 1) :
    ∀ δ > 0, ∃ k : ℕ, ‖L ^ k‖ < δ := by
  intro δ hδ
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ hLm
  refine ⟨m * (j + 1), ?_⟩
  rw [pow_mul]
  calc ‖(L ^ m) ^ (j + 1)‖ ≤ ‖L ^ m‖ ^ (j + 1) := norm_pow_le' _ (Nat.succ_pos j)
    _ ≤ ‖L ^ m‖ ^ j := pow_le_pow_of_le_one (norm_nonneg _) hLm.le (Nat.le_succ j)
    _ < δ := hj

/-- **The homological equation of a quadratic centre-manifold coefficient is solvable.** Let `E`
be finite-dimensional, `L : E → E` with arbitrarily small powers (spectrum inside the unit
circle) and `A` an isometry of `ℝ²` onto itself. Then for every bilinear `R : ℝ² × ℝ² → E` there
is a bilinear `H` with `H(A x, A y) − L H(x, y) = R(x, y)`: the operator `H ↦ H(A·, A·) − L H` is
injective (a solution of the homogeneous equation is `H(x, y) = Lᵏ H(x', y')` with
`‖x'‖ = ‖x‖`, `‖y'‖ = ‖y‖`, for every `k`), hence onto. No non-resonance condition on `A` is
needed. -/
@[tmio T, powerlib_foundation] theorem exists_bilin_homological {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E}
    (hL : ∀ δ > 0, ∃ k : ℕ, ‖L ^ k‖ < δ) {A : ℝ² →L[ℝ] ℝ²} (hAn : ∀ x, ‖A x‖ = ‖x‖)
    (hAs : Function.Surjective A) (R : ℝ² →L[ℝ] ℝ² →L[ℝ] E) :
    ∃ H : ℝ² →L[ℝ] ℝ² →L[ℝ] E, ∀ x y, H (A x) (A y) - L (H x y) = R x y := by
  let T : (ℝ² →L[ℝ] ℝ² →L[ℝ] E) →ₗ[ℝ] (ℝ² →L[ℝ] ℝ² →L[ℝ] E) :=
    { toFun := fun B => B.bilinearComp A A - (ContinuousLinearMap.compL ℝ ℝ² E E L).comp B
      map_add' := fun B B' => by
        ext x y; simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply,
          add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.compL_apply, map_add]; abel
      map_smul' := fun c B => by
        ext x y; simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply,
          smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.compL_apply, map_smul, RingHom.id_apply, smul_sub] }
  have hT : ∀ B x y, T B x y = B (A x) (A y) - L (B x y) := fun B x y => by
    simp [T]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro B hB
    have h0 : ∀ x y, B (A x) (A y) = L (B x y) := fun x y => by
      have := hT B x y
      rw [hB] at this
      simp only [zero_apply] at this
      exact (sub_eq_zero.mp this.symm)
    have hpow : ∀ (k : ℕ) (x y : ℝ²), ∃ x' y' : ℝ², ‖x'‖ = ‖x‖ ∧ ‖y'‖ = ‖y‖ ∧
        B x y = (L ^ k) (B x' y') := by
      intro k
      induction k with
      | zero => intro x y; exact ⟨x, y, rfl, rfl, by simp⟩
      | succ k ih =>
        intro x y
        obtain ⟨x', y', hx', hy', he⟩ := ih x y
        obtain ⟨x'', rfl⟩ := hAs x'
        obtain ⟨y'', rfl⟩ := hAs y'
        refine ⟨x'', y'', by rw [← hx', hAn], by rw [← hy', hAn], ?_⟩
        rw [he, h0, pow_succ]; rfl
    ext x y
    simp only [zero_apply]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
    set C := ‖B‖ * ‖x‖ * ‖y‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨k, hk⟩ := hL (δ / C) (by positivity)
    obtain ⟨x', y', hx', hy', he⟩ := hpow k x y
    rw [zero_add, he]
    calc ‖(L ^ k) (B x' y')‖ ≤ ‖L ^ k‖ * ‖B x' y'‖ := (L ^ k).le_opNorm _
      _ ≤ ‖L ^ k‖ * (‖B‖ * ‖x‖ * ‖y‖) := by
          gcongr
          calc ‖B x' y'‖ ≤ ‖B x'‖ * ‖y'‖ := (B x').le_opNorm y'
            _ ≤ ‖B‖ * ‖x'‖ * ‖y'‖ := by gcongr; exact B.le_opNorm x'
            _ = ‖B‖ * ‖x‖ * ‖y‖ := by rw [hx', hy']
      _ ≤ ‖L ^ k‖ * C := by gcongr; linarith
      _ ≤ δ / C * C := by gcongr
      _ = δ := by field_simp
  obtain ⟨H, hH⟩ := (LinearMap.injective_iff_surjective.mp hinj) R
  exact ⟨H, fun x y => by rw [← hT, hH]⟩

/-- **A pair of critical multipliers, with the quadratic candidate constructed.** Under the
hypotheses of `neimarkSacker_of_jet` without `H`: there is a bilinear `H` with `W H(x, x) = 0`
solving `H(A x, A x) − L H(x, x) = Q P₂(V x, V x)` (`exists_bilin_homological`), and for it, if
`g` are the third-order complex Taylor coefficients of the planar polynomial
`A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, `γ = V x + H(x, x)`, then `Re(μ̄ c₁) < 0` gives local asymptotic
stability and `> 0` instability. -/
@[tmio T, powerlib_foundation] theorem exists_neimarkSacker {P : ℝⁿ → ℝⁿ} {p : ℝⁿ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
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
        ((conj μ * Map.nsCoeff μ g).re < 0 → Map.LocalAsymptoticStable P p) ∧
          (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable P p) := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set R : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝⁿ := ((ContinuousLinearMap.compL ℝ ℝⁿ ℝⁿ ℝⁿ (pairProj V W)).comp
    (PeriodMapJet.bilin (Pj 2))).bilinearComp V V with hR
  have hRa : ∀ x y, R x y = pairProj V W (PeriodMapJet.bilin (Pj 2) (V x) (V y)) :=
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
  have hHd : ∀ x, H (A x) (A x) - pairDeflate M V W A (H x x) =
      pairProj V W (Pj 2 (fun _ => V x)) := fun x => by
    rw [hH, hRa, PeriodMapJet.bilin_diag]
  exact ⟨H, fun x => hW x x, hHd, fun g hσ =>
    neimarkSacker_of_jet hμ hres hP hPp hMV hWM hWV hm hLm hρ₀ hTay (fun x => hW x x) hHd hσ⟩

/-! ## Maps of `Fin n → ℝ` read on `ℝⁿ` -/

section Coords

open FlipOrbit FoldReduction
open scoped Matrix Matrix.Norms.Operator

/-- **A splitting read on `ℝⁿ`.** A splitting `Mm V = V A`, `W Mm = A W`, `W V = I` of a matrix
on `Fin n → ℝ` with Schur stable deflation `Lm = Mm − V A W` gives, through
`ε = EuclideanSpace.equiv`, the splitting `ε⁻¹ ∘ V`, `W ∘ ε` of `Linear.op Mm` on `ℝⁿ`: its
deflated map is `Linear.op Lm`, and a power of it has norm below one. -/
@[tmio T, powerlib_foundation] theorem euclid_splitting {Mm Lm : Matrix (Fin n) (Fin n) ℝ}
    {A : ℝ² →L[ℝ] ℝ²} {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (A x)) (hWM : ∀ e, W (Mm *ᵥ e) = A (W e))
    (hWV : ∀ x, W (V x) = x) (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (A (W e)))
    (hS : LTI.SchurStable Lm) :
    Linear.op Lm = pairDeflate (Linear.op Mm)
        (((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V)
        (W.comp ((EuclideanSpace.equiv (Fin n) ℝ) : ℝⁿ →L[ℝ] (Fin n → ℝ))) A ∧
      (∃ m : ℕ, 0 < m ∧ ‖pairDeflate (Linear.op Mm)
        (((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V)
        (W.comp ((EuclideanSpace.equiv (Fin n) ℝ) : ℝⁿ →L[ℝ] (Fin n → ℝ))) A ^ m‖ < 1) ∧
      (∀ x, Linear.op Mm ((((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp
        V) x) = (((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) (A x)) ∧
      (∀ e, (W.comp ((EuclideanSpace.equiv (Fin n) ℝ) : ℝⁿ →L[ℝ] (Fin n → ℝ))) (Linear.op Mm e) =
        A ((W.comp ((EuclideanSpace.equiv (Fin n) ℝ) : ℝⁿ →L[ℝ] (Fin n → ℝ))) e)) ∧
      (∀ x, (W.comp ((EuclideanSpace.equiv (Fin n) ℝ) : ℝⁿ →L[ℝ] (Fin n → ℝ)))
        ((((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp V) x) = x) := by
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set VE : ℝ² →L[ℝ] ℝⁿ := εS.comp V with hVE
  set WE : ℝⁿ →L[ℝ] ℝ² := W.comp εL with hWE
  have hop : ∀ y, Linear.op Mm y = ε.symm (Mm *ᵥ ε y) := fun y => rfl
  have hVEa : ∀ x, VE x = ε.symm (V x) := fun x => rfl
  have hWEa : ∀ y, WE y = W (ε y) := fun y => rfl
  have hMV' : ∀ x, Linear.op Mm (VE x) = VE (A x) := fun x => by
    rw [hop, hVEa, ContinuousLinearEquiv.apply_symm_apply, hMV]; rfl
  have hWM' : ∀ e, WE (Linear.op Mm e) = A (WE e) := fun e => by
    rw [hWEa, hop, ContinuousLinearEquiv.apply_symm_apply, hWM]; rfl
  have hWV' : ∀ x, WE (VE x) = x := fun x => by
    rw [hWEa, hVEa, ContinuousLinearEquiv.apply_symm_apply, hWV]
  have hLop : Linear.op Lm = pairDeflate (Linear.op Mm) VE WE A := by
    ext1 y
    rw [pairDeflate_apply, hop, hVEa, hWEa]
    show ε.symm (Lm *ᵥ ε y) = _
    rw [hL, map_sub]
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hLop] at hLm
  exact ⟨hLop, ⟨m, hm, hLm⟩, hMV', hWM', hWV'⟩

/-- **The map data read on `ℝⁿ`.** For a map `F` of `Fin n → ℝ` with fixed point `p`, strict
derivative `Mm` and an expansion of order `q`, the map `FlipOrbit.euclidMap F` on `ℝⁿ` has the
fixed point, the strict derivative `Linear.op Mm` and the expansion with the terms
`FoldReduction.conjSeries` read through `(EuclideanSpace.equiv (Fin n) ℝ).symm`. -/
@[tmio T, powerlib_foundation] theorem euclidMap_expansion {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) (hFp : F p = p)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1)) :
    ∃ ρ C' : ℝ, 0 < ρ ∧
      HasStrictFDerivAt (euclidMap F) (Linear.op Mm) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) ∧
      euclidMap F ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
        (EuclideanSpace.equiv (Fin n) ℝ).symm p ∧
      ∀ e, ‖e‖ ≤ ρ → ‖euclidMap F ((EuclideanSpace.equiv (Fin n) ℝ).symm p + e) -
        (EuclideanSpace.equiv (Fin n) ℝ).symm p - Linear.op Mm e -
        ∑ j ∈ Finset.Icc 2 q,
          conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj j (fun _ => e)‖ ≤
            C' * ‖e‖ ^ (q + 1) := by
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  have hop : ∀ y, Linear.op Mm y = ε.symm (Mm *ᵥ ε y) := fun y => rfl
  refine ⟨ρ₀ / (‖εL‖ + 1), ‖εS‖ * max C 0 * ‖εL‖ ^ (q + 1), by positivity, ?_, ?_, ?_⟩
  · have h1 : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap (ε (ε.symm p)) := by
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    have h := (ε.symm.hasStrictFDerivAt (x := F (ε (ε.symm p)))).comp (ε.symm p)
      (h1.comp (ε.symm p) ε.hasStrictFDerivAt)
    have hfun : euclidMap F = fun x => ε.symm (F (ε x)) := rfl
    have hM' : Linear.op Mm = (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp
        ((Matrix.toLin' Mm).toContinuousLinearMap.comp (ε : ℝⁿ →L[ℝ] (Fin n → ℝ))) := by
      ext1 y; rfl
    rw [hfun, hM']
    exact h
  · show ε.symm (F (ε (ε.symm p))) = ε.symm p
    rw [ContinuousLinearEquiv.apply_symm_apply, hFp]
  · intro e he
    have hεe : ‖ε e‖ ≤ ρ₀ := by
      have h1 : ‖ε e‖ ≤ ‖εL‖ * ‖e‖ := εL.le_opNorm e
      have h2 : ‖εL‖ * ‖e‖ ≤ (‖εL‖ + 1) * ‖e‖ := by nlinarith [norm_nonneg e]
      have h3 : (‖εL‖ + 1) * ‖e‖ ≤ ρ₀ := by
        rw [le_div_iff₀ (by positivity)] at he; linarith
      linarith
    have hid : euclidMap F (ε.symm p + e) - ε.symm p - Linear.op Mm e -
        ∑ j ∈ Finset.Icc 2 q, conjSeries ε.symm Pj j (fun _ => e) =
        ε.symm (F (p + ε e) - p - Mm *ᵥ ε e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => ε e)) := by
      have hE : euclidMap F (ε.symm p + e) = ε.symm (F (p + ε e)) := by
        show ε.symm (F (ε (ε.symm p + e))) = _
        rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
      rw [hE, hop]
      simp only [conjSeries_apply, map_sub, map_sum, ContinuousLinearEquiv.symm_symm]
    rw [hid]
    have hT0 : ‖F (p + ε e) - p - Mm *ᵥ ε e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => ε e)‖ ≤
        max C 0 * ‖ε e‖ ^ (q + 1) :=
      (hTay _ hεe).trans (by gcongr; exact le_max_left _ _)
    have hC : 0 ≤ max C 0 := le_max_right _ _
    calc ‖ε.symm (F (p + ε e) - p - Mm *ᵥ ε e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => ε e))‖
        ≤ ‖εS‖ * ‖F (p + ε e) - p - Mm *ᵥ ε e - ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => ε e)‖ :=
          εS.le_opNorm _
      _ ≤ ‖εS‖ * (max C 0 * ‖ε e‖ ^ (q + 1)) := by gcongr
      _ ≤ ‖εS‖ * (max C 0 * (‖εL‖ * ‖e‖) ^ (q + 1)) := by gcongr; exact εL.le_opNorm e
      _ = ‖εS‖ * max C 0 * ‖εL‖ ^ (q + 1) * ‖e‖ ^ (q + 1) := by ring

/-- The powers of a Schur stable matrix acting on `Fin n → ℝ` (sup norm) become arbitrarily
small (the geometric bound `LTI.SchurStable.exists_pow_bound` of the operator norm). -/
@[tmio T, powerlib_foundation] theorem pow_toLin_norm_small
    {Lm : Matrix (Fin n) (Fin n) ℝ} (hS : LTI.SchurStable Lm) :
    ∀ δ > 0, ∃ k : ℕ, ‖(Matrix.toLin' Lm).toContinuousLinearMap ^ k‖ < δ := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := hS.exists_pow_bound
  intro δ hδ
  have hlim : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  have hpow : ∀ (j : ℕ) (y : Fin n → ℝ),
      ((Matrix.toLin' Lm).toContinuousLinearMap ^ j) y = Lm ^ j *ᵥ y := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [pow_succ]
      change ((Matrix.toLin' Lm).toContinuousLinearMap ^ j)
        ((Matrix.toLin' Lm).toContinuousLinearMap y) = _
      rw [ih, pow_succ, ← Matrix.mulVec_mulVec]
      simp
  refine ⟨k, lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun y => ?_) hk⟩
  rw [hpow]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))

end Coords

end powerlib.Periodic.NeimarkSackerReduction
