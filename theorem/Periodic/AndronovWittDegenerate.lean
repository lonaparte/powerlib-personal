import theorem.Periodic.AndronovWittCritical
import theorem.Periodic.DegenerateFlipOrbit
import theorem.Periodic.DegenerateFoldReduction
import theorem.Periodic.NeimarkSackerReduction

/-! # Periodic orbits at degenerate critical multipliers: the Poincaré map decides

`theorem/Periodic/AndronovWittCritical.lean` transfers the verdict of the Poincaré map `Π` of a
transverse section of a nonconstant periodic orbit `x_*` of `ẋ = f(x)` to the orbit, and decides
the nondegenerate critical cases (a simple nontrivial multiplier `−1` with flip coefficient
`a² + b ≠ 0`; a simple nontrivial multiplier `+1` with `a ≠ 0`, or `a = 0`, `b ≠ 0`). This module
decides the degenerate cases, with the Taylor expansion of `Π` at `p = x_*(0)` of order `q` as a
hypothesis in the shape `‖Π(p + e) − p − Mm e − ∑_{2 ≤ j ≤ q} Πⱼ(e, …, e)‖ ≤ C ‖e‖^{q+1}` with
homogeneous `j`-linear `Πⱼ` (a `FormalMultilinearSeries`).

* **Degenerate flip `a² + b = 0`.** At a simple eigenvalue `−1` of `DΠ(p) = Mm` with the rest of
  the spectrum inside the unit circle, the fifth-order coefficient `c₅ + 3c₂c₄ − 2c₂⁴` of
  `theorem/Map/DegenerateFlipCoefficients.lean` (in the coordinates `Fin n → ℝ`:
  `DegenerateFlipOrbit.localAsymptoticStable_of_degenerateFlip_coord`,
  `DegenerateFlipOrbit.unstable_of_degenerateFlip_coord`) decides `Π`, and the transfer theorems
  of `AndronovWittCritical` decide the orbit: positive — orbitally stable and attracting
  (`orbit_stable_of_degenerateFlip`), negative — orbitally unstable
  (`orbit_unstable_of_degenerateFlip`).
* **Degenerate fold `a = b = 0`, every order.** At a simple eigenvalue `+1` of `DΠ(p)` (a double
  trivial multiplier of the monodromy) the first nonvanishing coefficient `c` of the map
  restricted to a centre manifold, `r(x) = x + c x^q + O(x^{q+1})`, decides: `q` odd and `c < 0` —
  orbitally stable and attracting (`orbit_stable_of_firstCoeff_neg`); `q` even, or `c > 0` —
  orbitally unstable (`orbit_unstable_of_firstCoeff`). The coefficients come from the
  homological equations of `theorem/Periodic/DegenerateFoldReduction.lean`: `kⱼ ∈ ker wm` with
  polynomial defect `jetDefect = O(t^q)`, and `c` from the scalar polynomial `jetScalar`.
* **The flip at every odd order.** At `−1`, the first nonvanishing coefficient of the second
  iterate, `σ(σ(t)) = t − κ t^{2j+1} + O(t^{2j+2})` for the scalar polynomial `σ`, decides:
  `κ > 0` — orbitally stable and attracting (`orbit_stable_of_flipJet`), `κ < 0` — orbitally
  unstable (`orbit_unstable_of_flipJet`). The flip and the degenerate flip are `2j + 1 = 3, 5`.
* **A complex pair `e^{±iθ}`.** If `DΠ(p)` has a complex pair `μ, μ̄` on the unit circle with no
  strong resonance (`μᵏ ≠ 1`, `k = 1, …, 4`) and the rest of its spectrum inside, split off by
  `V`, `W` with the rotation `A = Map.rotCLM μ`, the first Lyapunov coefficient `Re(μ̄ c₁)` of
  the two-dimensional centre map (`theorem/Periodic/NeimarkSackerReduction.lean`,
  `theorem/Map/NeimarkSacker.lean`) decides: negative — orbitally stable and attracting
  (`orbit_stable_of_neimarkSacker`), positive — orbitally unstable
  (`orbit_unstable_of_neimarkSacker`). The multipliers alone decide nothing and `c₁ = 0` leaves
  it open (`Map.ns_multipliers_do_not_decide`, `Map.ns_coeff_zero_undecided`, for the planar map
  that the Poincaré map reduces to). The strong resonances `1:3`, `1:4`:
  `theorem/Periodic/StrongResonanceReduction.lean`.

Scope.
* As in `theorem/Periodic/AndronovWittCritical.lean`: `ẋ = f(x)` on `ℝ^{Fin n}` with the sup
  norm, `f` globally `K`-Lipschitz, `x_*` a global `T`-periodic solution (`f(x_*(0)) ≠ 0` on the
  unstable side), a return time `τ` with `|τ(ξ) − T| < s ≤ T/2` near `p` (for instability with
  `Π` on the section `f(p) ⬝ (ξ − p) = 0`), e.g. the one of `PoincareSection.exists_poincareMap`.
  Orbital stability, attraction and instability are written out in the statements; only the
  stable/unstable verdicts are transferred (no rate, no asymptotic phase).
* The Taylor expansion of `Π` at `p` (of order `5` for the degenerate flip, `3` for the complex
  pair, of order `q` in general) is a **hypothesis**, discharged from the field in
  `theorem/Periodic/AndronovWittDegenerateField.lean`; `Πⱼ` need not be symmetric (`Π₂` is read
  bilinearly through `DegenerateFlipOrbit.bilin` for the closed forms of the degenerate flip).
  The spectral hypothesis is the projector form (`Mm vm = ±vm`, `wmᵀ Mm = ±wmᵀ`, `wm ⬝ vm = 1`,
  `Mm ∓ vm wmᵀ` Schur stable; the eigenvalue `0` of `DΠ(p)` on `f(p)` belongs to the stable
  rest). `k₂, k₃, k₄` of the degenerate flip are any solutions of its homological equations
  (`DegenerateFlipOrbit.exists_homological_coord`: they exist and are unique); the `kⱼ` of the
  order-`q` theorems are any solutions of the polynomial condition `jetDefect = O(t^q)`; they
  exist (`FoldReduction.exists_jetCandidate`), and `orbit_of_firstCoeff`, `orbit_of_flipJet`
  state the verdicts with them constructed. For the complex pair: the splitting `(V, W)` with the
  deflated matrix `Lm = Mm − V A W` Schur stable; the solution `H` of the homological equation
  exists (`NeimarkSackerReduction.exists_bilin_homological`), and `orbit_of_neimarkSacker`
  states the verdict with it constructed.
* A vanishing coefficient at the order of the expansion is not decided here: the next order
  decides (for `±1` at every order from the field, `orbit_of_firstCoeff_field`,
  `orbit_of_flipJet_field`; for the complex pair at every order, with the candidate constructed,
  `NeimarkSackerJetCandidate.orbit_of_neimarkSacker_higher_field_constructed`), and only a flat
  jet leaves it open (`Map.flat_jet_undecided`, `Map.flat_fold_undecided`,
  `Map.NeimarkSackerHigher.flat_ns_undecided`).
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the Poincaré map of a
cycle decides its stability), §4.7 (the Neimark–Sacker normal form), §5.4 (the projection
method), Ch. 9 (degenerate folds and flips of maps, §9.5); Kuznetsov and Meijer, SIAM J. Sci.
Comput. 26 (2005) (the fifth-order coefficient of the degenerate flip); the open item of
`theorem/Periodic/AndronovWittCritical.lean` (Scope: "The degenerate cases `a² + b = 0`,
`a = b = 0` and a pair of complex critical multipliers are not treated").

Results.
* **Degenerate flip**: `orbit_stable_of_degenerateFlip`, `orbit_unstable_of_degenerateFlip`.
* **Degenerate fold, every order**: `orbit_stable_of_firstCoeff_neg`,
  `orbit_unstable_of_firstCoeff`.
* **Flip, every odd order**: `orbit_stable_of_flipJet`, `orbit_unstable_of_flipJet`.
* **A complex pair**: `orbit_stable_of_neimarkSacker`, `orbit_unstable_of_neimarkSacker`.
* **With the candidates constructed**: `orbit_of_firstCoeff`, `orbit_of_flipJet`,
  `orbit_of_neimarkSacker`.

Corrections.
None: an extension (the degenerate critical cases of the Andronov–Witt theorem, which
`theorem/Periodic/AndronovWittCritical.lean` left open).

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a periodic orbit).
-/

noncomputable section
namespace powerlib.Periodic.AndronovWittDegenerate

open Set Matrix Function Filter Topology ComplexConjugate
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection AndronovWittCritical DegenerateFlipOrbit
  FlipReduction FoldReduction

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-! ## The degenerate flip -/

/-- The fifth-order expansion of `Π` in the shape of a sum over the homogeneous terms is the
expansion of `DegenerateFlipOrbit` with the terms written out (`Π₂` read bilinearly). -/
@[tmio T, powerlib_foundation] private theorem taylor_five_terms
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ}
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ}
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ 6) :
    ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e - bilin (Pj 2) e e - Pj 3 (fun _ => e) -
      Pj 4 (fun _ => e) - Pj 5 (fun _ => e)‖ ≤ C * ‖e‖ ^ 6 := by
  intro e he
  have h := hTay e he
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
    ← bilin_diag] at h
  convert h using 2
  abel

/-- **A degenerate flip of the Poincaré map, stable side.** Let `x_*` be a `T`-periodic solution
of `ẋ = f(x)` (`f` globally `K`-Lipschitz), `τ` a return time with `|τ(ξ) − T| < s ≤ T/2` on the
ball `‖ξ − x_*(0)‖ < r`, and let the Poincaré map `Π` fix `p = x_*(0)` with strict derivative `Mm`
there, `Mm vm = −vm`, `wmᵀ Mm = −wmᵀ`, `wm ⬝ vm = 1`, `Mm + vm wmᵀ` Schur stable (a simple
eigenvalue `−1`, the rest of the spectrum inside the unit circle), and
`‖Π(p + e) − p − Mm e − ∑_{2 ≤ j ≤ 5} Πⱼ(e, …, e)‖ ≤ C ‖e‖⁶` on `‖e‖ ≤ ρ₀` (a **hypothesis**). With
`P₂ = bilin Π₂`, `Pⱼ = Πⱼ`, let `k₂, k₃, k₄` solve the homological equations of
`DegenerateFlipOrbit.localAsymptoticStable_of_degenerateFlip_coord`
(`(I − Mm) k₂ = Q P₂(vm, vm)`, `(−I − Mm) k₃ = Q n₃ + 2c₂ k₂`, `wm ⬝ k₃ = 0`,
`(I − Mm) k₄ = Q n₄ − (c₂² − 2c₃) k₂ − 3c₂ k₃`, `nⱼ = curveCoeffⱼ`, `c₂ = wm ⬝ P₂(vm, vm)`,
`cⱼ = wm ⬝ nⱼ`). If the flip coefficient vanishes, `c₂² + c₃ = 0`, and
`c₅ + 3c₂c₄ − 2c₂⁴ > 0`, the orbit is orbitally stable and attracting (no rate, no phase). -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_degenerateFlip (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = -vm) (hw : wm ᵥ* Mm = -wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm + vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ 6)
    {P₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {P₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) (Fin n → ℝ)}
    {P₄ : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin n → ℝ) (Fin n → ℝ)}
    {P₅ : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => Fin n → ℝ) (Fin n → ℝ)}
    (hP₂ : P₂ = bilin (Pj 2)) (hP₃ : P₃ = Pj 3) (hP₄ : P₄ = Pj 4) (hP₅ : P₅ = Pj 5)
    {k₂ k₃ k₄ : Fin n → ℝ} (hk₂ : k₂ - Mm *ᵥ k₂ = P₂ vm vm - (wm ⬝ᵥ P₂ vm vm) • vm)
    (hk₃ : -k₃ - Mm *ᵥ k₃ = curveCoeff₃ P₂ P₃ vm k₂ - (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂) • vm +
      (2 * (wm ⬝ᵥ P₂ vm vm)) • k₂)
    (hwk₃ : wm ⬝ᵥ k₃ = 0)
    (hk₄ : k₄ - Mm *ᵥ k₄ = curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃ -
      (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) • vm -
      ((wm ⬝ᵥ P₂ vm vm) ^ 2 - 2 * (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂)) • k₂ -
      (3 * (wm ⬝ᵥ P₂ vm vm)) • k₃)
    (hdeg : (wm ⬝ᵥ P₂ vm vm) ^ 2 + wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂ = 0)
    (hκ : 0 < wm ⬝ᵥ curveCoeff₅ P₂ P₃ P₄ P₅ vm k₂ k₃ k₄ +
      3 * (wm ⬝ᵥ P₂ vm vm) * (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) - 2 * (wm ⬝ᵥ P₂ vm vm) ^ 4) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  subst hP₂ hP₃ hP₄ hP₅
  have hmap := (localAsymptoticStable_of_degenerateFlip_coord hPD hPp hv hw hwv hS hρ₀
    (taylor_five_terms hTay) hk₂ hk₃ hwk₃ hk₄ hdeg hκ).1
  exact ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT hsec hmap.1,
    orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT hsec hmap⟩

/-- **A degenerate flip of the Poincaré map, unstable side.** Under the hypotheses of
`orbit_stable_of_degenerateFlip`, with `Π` on the section `f(p) ⬝ (ξ − p) = 0` near `p` and
`f(p) ≠ 0` (as in `AndronovWittCritical.orbit_unstable_of_poincareMap`), if `c₂² + c₃ = 0` and
`c₅ + 3c₂c₄ − 2c₂⁴ < 0`, the orbit is orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_degenerateFlip (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = -vm) (hw : wm ᵥ* Mm = -wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm + vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 5, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ 6)
    {P₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {P₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) (Fin n → ℝ)}
    {P₄ : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin n → ℝ) (Fin n → ℝ)}
    {P₅ : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => Fin n → ℝ) (Fin n → ℝ)}
    (hP₂ : P₂ = bilin (Pj 2)) (hP₃ : P₃ = Pj 3) (hP₄ : P₄ = Pj 4) (hP₅ : P₅ = Pj 5)
    {k₂ k₃ k₄ : Fin n → ℝ} (hk₂ : k₂ - Mm *ᵥ k₂ = P₂ vm vm - (wm ⬝ᵥ P₂ vm vm) • vm)
    (hk₃ : -k₃ - Mm *ᵥ k₃ = curveCoeff₃ P₂ P₃ vm k₂ - (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂) • vm +
      (2 * (wm ⬝ᵥ P₂ vm vm)) • k₂)
    (hwk₃ : wm ⬝ᵥ k₃ = 0)
    (hk₄ : k₄ - Mm *ᵥ k₄ = curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃ -
      (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) • vm -
      ((wm ⬝ᵥ P₂ vm vm) ^ 2 - 2 * (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂)) • k₂ -
      (3 * (wm ⬝ᵥ P₂ vm vm)) • k₃)
    (hdeg : (wm ⬝ᵥ P₂ vm vm) ^ 2 + wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂ = 0)
    (hκ : wm ⬝ᵥ curveCoeff₅ P₂ P₃ P₄ P₅ vm k₂ k₃ k₄ +
      3 * (wm ⬝ᵥ P₂ vm vm) * (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) - 2 * (wm ⬝ᵥ P₂ vm vm) ^ 4 < 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  subst hP₂ hP₃ hP₄ hP₅
  exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
    (unstable_of_degenerateFlip_coord hPD hPp hv hw hwv hS hρ₀ (taylor_five_terms hTay) hk₂ hk₃
      hwk₃ hk₄ hdeg hκ)

/-! ## A simple critical multiplier `±1` at any order -/

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **The data of a simple multiplier `μ` and an expansion of order `q`, read on `ℝⁿ`.** For a
map `F` of `Fin n → ℝ` with fixed point `p`, strict derivative `Mm`, `Mm vm = μ vm`,
`wmᵀ Mm = μ wmᵀ`, `wm ⬝ vm = 1` and the expansion
`‖F(p + e) − p − Mm e − ∑_{2 ≤ j ≤ q} Pⱼ(e, …, e)‖ ≤ C ‖e‖^{q+1}`: the hypotheses of
`FoldReduction.firstCoeff_of_jet` for `euclidMap F` on `ℝⁿ` (through
`φ = (EuclideanSpace.equiv (Fin n) ℝ).symm`), with the polynomials `σ` and `D₀` of a candidate
read through `φ` (`FoldReduction.jet_conj`). -/
@[tmio T, powerlib_foundation] private theorem jet_coords {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) (hFp : F p = p)
    {μ : ℝ} {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = μ • vm) (hw : wm ᵥ* Mm = μ • wm)
    (hwv : wm ⬝ᵥ vm = 1) {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ}
    {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1)) :
    ∃ (wE : ℝⁿ →L[ℝ] ℝ) (ρ C' : ℝ), 0 < ρ ∧
      HasStrictFDerivAt (euclidMap F) (Linear.op Mm) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) ∧
      euclidMap F ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
        (EuclideanSpace.equiv (Fin n) ℝ).symm p ∧
      Linear.op Mm ((EuclideanSpace.equiv (Fin n) ℝ).symm vm) =
        μ • (EuclideanSpace.equiv (Fin n) ℝ).symm vm ∧
      (∀ e, wE (Linear.op Mm e) = μ * wE e) ∧ wE ((EuclideanSpace.equiv (Fin n) ℝ).symm vm) = 1 ∧
      Linear.op (Mm - μ • vecMulVec vm wm) =
        deflateAt (Linear.op Mm) ((EuclideanSpace.equiv (Fin n) ℝ).symm vm) wE μ ∧
      (∀ e, ‖e‖ ≤ ρ → ‖euclidMap F ((EuclideanSpace.equiv (Fin n) ℝ).symm p + e) -
        (EuclideanSpace.equiv (Fin n) ℝ).symm p - Linear.op Mm e -
        ∑ j ∈ Finset.Icc 2 q,
          conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj j (fun _ => e)‖ ≤
            C' * ‖e‖ ^ (q + 1)) ∧
      (∀ y, wE y = wm ⬝ᵥ (EuclideanSpace.equiv (Fin n) ℝ) y) ∧
      ∀ k : ℕ → Fin n → ℝ,
        ((∀ j, wm ⬝ᵥ k j = 0) → ∀ j, wE ((EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) = 0) ∧
        ∀ t, jetScalar μ wE (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
            ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
            (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) t =
          jetScalar μ (dotCLM wm) Pj q vm k t ∧
          jetDefect (Linear.op Mm) μ wE (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
            ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
            (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) t =
          (EuclideanSpace.equiv (Fin n) ℝ).symm
            (jetDefect (Matrix.toLin' Mm).toContinuousLinearMap μ (dotCLM wm) Pj q vm k t) := by
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set wE : ℝⁿ →L[ℝ] ℝ := (dotCLM wm).comp (ε.symm.symm : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hwE
  have hwEa : ∀ y, wE y = wm ⬝ᵥ ε y := fun y => rfl
  have hop : ∀ y, Linear.op Mm y = ε.symm (Mm *ᵥ ε y) := fun y => rfl
  have hM : Linear.op Mm = (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).comp
      ((Matrix.toLin' Mm).toContinuousLinearMap.comp
        (ε.symm.symm : ℝⁿ →L[ℝ] (Fin n → ℝ))) := by
    ext1 y; rfl
  refine ⟨wE, ρ₀ / (‖εL‖ + 1), ‖εS‖ * max C 0 * ‖εL‖ ^ (q + 1), by positivity, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hwEa, fun k => ⟨fun hk j => by rw [hwEa, ContinuousLinearEquiv.apply_symm_apply,
      hk], fun t => ?_⟩⟩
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
  · rw [hop, ContinuousLinearEquiv.apply_symm_apply, hv, map_smul]
  · intro e
    rw [hwEa, hwEa, hop, ContinuousLinearEquiv.apply_symm_apply, Matrix.dotProduct_mulVec, hw,
      smul_dotProduct, smul_eq_mul]
  · rw [hwEa, ContinuousLinearEquiv.apply_symm_apply, hwv]
  · ext1 y
    rw [deflateAt_apply]
    show ε.symm ((Mm - μ • vecMulVec vm wm) *ᵥ ε y) =
      ε.symm (Mm *ᵥ ε y) - (μ * (wm ⬝ᵥ ε y)) • ε.symm vm
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, map_sub, map_smul,
      op_smul_eq_smul, map_smul, smul_smul]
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
  · obtain ⟨-, h2, h3⟩ := jet_conj ε.symm (Matrix.toLin' Mm).toContinuousLinearMap μ (dotCLM wm)
      Pj q vm k t
    rw [hM]
    exact ⟨h2, h3⟩

/-- **A simple nontrivial multiplier `+1` at any order, stable side.** Let `x_*`, `τ` and the
Poincaré map `Π` be as in `orbit_stable_of_degenerateFlip`, with `DΠ(p) = Mm`, `Mm vm = vm`,
`wmᵀ Mm = wmᵀ`, `wm ⬝ vm = 1`, `Mm − vm wmᵀ` Schur stable (a simple eigenvalue `+1`, i.e. the
trivial multiplier `1` of the monodromy is double, and the rest inside the unit circle), and the
expansion of order `q ≥ 2`, `‖Π(p + e) − p − Mm e − ∑_{2 ≤ j ≤ q} Πⱼ(e, …, e)‖ ≤ C ‖e‖^{q+1}`
(a **hypothesis**). Let `kⱼ` (`wm ⬝ kⱼ = 0`) solve the homological equations to order `q − 1`:
the polynomial defect `D₀ = jetDefect Mm 1 wm Π q vm k` is `O(t^q)`. If `q` is odd and the
scalar polynomial `σ = jetScalar 1 wm Π q vm k` is `t + c t^q + O(t^{q+1})` with `c < 0` (the
first nonvanishing coefficient of the Poincaré map restricted to a centre manifold), the orbit is
orbitally stable and attracting. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_firstCoeff_neg (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = vm) (hw : wm ᵥ* Mm = wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm - vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' Mm).toContinuousLinearMap 1 (dotCLM wm) Pj q vm k =O[𝓝 0]
      fun t => t ^ q)
    (hodd : Odd q) {c : ℝ} (hc : c < 0)
    (hσ : (fun t => jetScalar 1 (dotCLM wm) Pj q vm k t - (t + c * t ^ q)) =O[𝓝 0]
      fun t => t ^ (q + 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨wE, ρ, C', hρ, hP', hPp', hv', hw', hwv', hL, hTay', -, hk⟩ := jet_coords (μ := 1) hPD hPp
    (by rw [hv, one_smul]) (by rw [hw, one_smul]) hwv hρ₀ hTay
  rw [one_smul] at hv' hL
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hL] at hLm
  obtain ⟨hwkE, hjk⟩ := hk k
  have hDE : jetDefect (Linear.op Mm) 1 wE
      (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
      ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
      (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) =O[𝓝 0] fun t => t ^ q :=
    ((((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).isBigO_comp _ _).trans
      hD).congr_left fun t => ((hjk t).2).symm
  have hσE : (fun t => jetScalar 1 wE (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
      ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
      (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) t - (t + c * t ^ q)) =O[𝓝 0]
      fun t => t ^ (q + 1) := hσ.congr_left fun t => by rw [(hjk t).1]
  have hmap := ((firstCoeff_of_jet hP' hPp' hv' (fun e => by rw [hw', one_mul]) hwv' hm hLm hρ
    hTay' hq (hwkE hwk) hDE hc.ne hσE).2.2 hodd hc).1
  exact ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT hsec hmap.1,
    orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT hsec hmap⟩

/-- **A simple nontrivial multiplier `+1` at any order, unstable side.** Under the hypotheses of
`orbit_stable_of_firstCoeff_neg` (with `Π` on the section and `f(p) ≠ 0`, as in
`AndronovWittCritical.orbit_unstable_of_poincareMap`), if the first nonvanishing coefficient
`c ≠ 0` of the scalar polynomial (`σ(t) = t + c t^q + O(t^{q+1})`) has even order `q`, or is
positive, the orbit is orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_firstCoeff (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = vm) (hw : wm ᵥ* Mm = wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm - vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' Mm).toContinuousLinearMap 1 (dotCLM wm) Pj q vm k =O[𝓝 0]
      fun t => t ^ q)
    {c : ℝ} (hc : c ≠ 0) (hcase : Even q ∨ 0 < c)
    (hσ : (fun t => jetScalar 1 (dotCLM wm) Pj q vm k t - (t + c * t ^ q)) =O[𝓝 0]
      fun t => t ^ (q + 1)) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨wE, ρ, C', hρ, hP', hPp', hv', hw', hwv', hL, hTay', -, hk⟩ := jet_coords (μ := 1) hPD hPp
    (by rw [hv, one_smul]) (by rw [hw, one_smul]) hwv hρ₀ hTay
  rw [one_smul] at hv' hL
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hL] at hLm
  obtain ⟨hwkE, hjk⟩ := hk k
  have hDE : jetDefect (Linear.op Mm) 1 wE
      (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
      ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
      (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) =O[𝓝 0] fun t => t ^ q :=
    ((((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).isBigO_comp _ _).trans
      hD).congr_left fun t => ((hjk t).2).symm
  have hσE : (fun t => jetScalar 1 wE (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
      ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
      (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) t - (t + c * t ^ q)) =O[𝓝 0]
      fun t => t ^ (q + 1) := hσ.congr_left fun t => by rw [(hjk t).1]
  obtain ⟨hev, hodd, -⟩ := firstCoeff_of_jet hP' hPp' hv' (fun e => by rw [hw', one_mul]) hwv' hm
    hLm hρ hTay' hq (hwkE hwk) hDE hc hσE
  have hmap : Map.Unstable (euclidMap (poincareMap hfK τ))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) := by
    rcases Nat.even_or_odd q with he | ho
    · exact hev he
    · rcases hcase with he | hpos
      · exact absurd he (Nat.not_even_iff_odd.mpr ho)
      · exact hodd ho hpos
  exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt hmap

/-- **A simple nontrivial multiplier `−1` at any odd order, stable side.** Let `x_*`, `τ` and
`Π` be as in `orbit_stable_of_degenerateFlip` (`DΠ(p) = Mm`, `Mm vm = −vm`, `wmᵀ Mm = −wmᵀ`,
`wm ⬝ vm = 1`, `Mm + vm wmᵀ` Schur stable), with the expansion of order `q` (a **hypothesis**),
`kⱼ` (`wm ⬝ kⱼ = 0`) solving the homological equations to order `q − 1`
(`jetDefect Mm (−1) wm Π q vm k = O(t^q)`), and the scalar polynomial
`σ = jetScalar (−1) wm Π q vm k` with `σ(σ(t)) = t − κ t^{2j+1} + O(t^{2j+2})`, `j ≥ 1`,
`2j + 1 ≤ q`. If `κ > 0`, the orbit is orbitally stable and attracting. The flip and the
degenerate flip are `2j + 1 = 3, 5`. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_flipJet (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = -vm) (hw : wm ᵥ* Mm = -wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm + vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1))
    {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' Mm).toContinuousLinearMap (-1) (dotCLM wm) Pj q vm k
      =O[𝓝 0] fun t => t ^ q)
    {κ : ℝ} {j : ℕ} (hj : 0 < j) (hjq : 2 * j + 1 ≤ q) (hκ : 0 < κ)
    (hσ : (fun t => jetScalar (-1) (dotCLM wm) Pj q vm k (jetScalar (-1) (dotCLM wm) Pj q vm k t) -
      (t - κ * t ^ (2 * j + 1))) =O[𝓝 0] fun t => t ^ (2 * j + 2)) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨wE, ρ, C', hρ, hP', hPp', hv', hw', hwv', hL, hTay', -, hk⟩ := jet_coords (μ := -1) hPD
    hPp (by rw [hv, neg_one_smul]) (by rw [hw, neg_one_smul]) hwv hρ₀ hTay
  rw [neg_one_smul] at hv'
  rw [neg_one_smul, sub_neg_eq_add, deflateAt_neg_one] at hL
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hL] at hLm
  obtain ⟨hwkE, hjk⟩ := hk k
  have hDE : jetDefect (Linear.op Mm) (-1) wE
      (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
      ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
      (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) =O[𝓝 0] fun t => t ^ q :=
    ((((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).isBigO_comp _ _).trans
      hD).congr_left fun t => ((hjk t).2).symm
  have hσE := hσ.congr_left fun t => by rw [← (hjk t).1, ← (hjk _).1]
  have hmap := ((flip_of_jet hP' hPp' hv' (fun e => by rw [hw', neg_one_mul]) hwv' hm hLm hρ
    hTay' (hwkE hwk) hDE hj hjq hσE).1 hκ).1
  exact ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT hsec hmap.1,
    orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT hsec hmap⟩

/-- **A simple nontrivial multiplier `−1` at any odd order, unstable side.** Under the
hypotheses of `orbit_stable_of_flipJet` (with `Π` on the section and `f(p) ≠ 0`), if `κ < 0`, the
orbit is orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_flipJet (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = -vm) (hw : wm ᵥ* Mm = -wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm + vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1))
    {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' Mm).toContinuousLinearMap (-1) (dotCLM wm) Pj q vm k
      =O[𝓝 0] fun t => t ^ q)
    {κ : ℝ} {j : ℕ} (hj : 0 < j) (hjq : 2 * j + 1 ≤ q) (hκ : κ < 0)
    (hσ : (fun t => jetScalar (-1) (dotCLM wm) Pj q vm k (jetScalar (-1) (dotCLM wm) Pj q vm k t) -
      (t - κ * t ^ (2 * j + 1))) =O[𝓝 0] fun t => t ^ (2 * j + 2)) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨wE, ρ, C', hρ, hP', hPp', hv', hw', hwv', hL, hTay', -, hk⟩ := jet_coords (μ := -1) hPD
    hPp (by rw [hv, neg_one_smul]) (by rw [hw, neg_one_smul]) hwv hρ₀ hTay
  rw [neg_one_smul] at hv'
  rw [neg_one_smul, sub_neg_eq_add, deflateAt_neg_one] at hL
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hL] at hLm
  obtain ⟨hwkE, hjk⟩ := hk k
  have hDE : jetDefect (Linear.op Mm) (-1) wE
      (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) q
      ((EuclideanSpace.equiv (Fin n) ℝ).symm vm)
      (fun j => (EuclideanSpace.equiv (Fin n) ℝ).symm (k j)) =O[𝓝 0] fun t => t ^ q :=
    ((((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ).isBigO_comp _ _).trans
      hD).congr_left fun t => ((hjk t).2).symm
  have hσE := hσ.congr_left fun t => by rw [← (hjk t).1, ← (hjk _).1]
  exact orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
    ((flip_of_jet hP' hPp' hv' (fun e => by rw [hw', neg_one_mul]) hwv' hm hLm hρ hTay'
      (hwkE hwk) hDE hj hjq hσE).2 hκ)

/-! ## A complex pair of critical multipliers -/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The map data read on `ℝⁿ`.** For a map `F` of `Fin n → ℝ` with fixed point `p`, strict
derivative `Mm` and an expansion of order `q`, the map `euclidMap F` on `ℝⁿ` has the fixed point,
the strict derivative `Linear.op Mm` and the expansion with the terms `conjSeries` read through
`(EuclideanSpace.equiv (Fin n) ℝ).symm`. -/
@[tmio T, powerlib_foundation] private theorem map_coords {F : (Fin n → ℝ) → Fin n → ℝ}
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

/-- **A complex pair of critical multipliers of a map of `Fin n → ℝ`, decided.** The hypotheses of
`NeimarkSackerReduction.neimarkSacker_of_jet` in the coordinates `Fin n → ℝ`: a map `F` with fixed
point `p`, strict derivative `Mm`, the splitting `V : ℝ² → (Fin n → ℝ)`, `W` with
`Mm V = V A`, `W Mm = A W`, `W V = I` (`A = Map.rotCLM μ`, `|μ| = 1`, `μᵏ ≠ 1` for `k ≤ 4`),
the deflated matrix `Lm e = Mm e − V A W e` Schur stable, the expansion of order three, a
quadratic candidate `H` (`W H(x, x) = 0`) with `H(A x, A x) − Lm H(x, x) = Q P₂(V x, V x)`,
`Q e = e − V W e`, and the third-order complex Taylor polynomial `nsJet μ g` of the planar
polynomial `A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, `γ = V x + H(x, x)`. Then `Re(μ̄ c₁) < 0` gives
local asymptotic stability of `euclidMap F` at `p`, `> 0` instability. -/
@[tmio T, powerlib_foundation] private theorem ns_coords {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) (hFp : F p = p)
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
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
    ((conj μ * Map.nsCoeff μ g).re < 0 → Map.LocalAsymptoticStable (euclidMap F)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p)) ∧
      (0 < (conj μ * Map.nsCoeff μ g).re → Map.Unstable (euclidMap F)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p)) := by
  obtain ⟨ρ, C', hρ, hP', hPp', hTay'⟩ := map_coords hF hFp hρ₀ hTay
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
  exact NeimarkSackerReduction.neimarkSacker_of_jet hμ hres hP' hPp' hMV' hWM' hWV' hm hLm hρ
    hTay' hWH' hH' hσ'

/-- **A complex pair of critical multipliers, stable side.** Let `x_*`, `τ` and the Poincaré map
`Π` be as in `orbit_stable_of_degenerateFlip`, with `DΠ(p) = Mm` having a complex pair
`μ, μ̄` (`|μ| = 1`, no strong resonance `μᵏ = 1`, `k = 1, …, 4`) split off by
`V : ℝ² → (Fin n → ℝ)`, `W` with `Mm V = V A`, `W Mm = A W`, `W V = I` (`A = Map.rotCLM μ`, the
rotation `z ↦ μ z`), the rest of the spectrum inside the unit circle (`Lm = Mm − V A W` Schur
stable; the eigenvalue `0` on `f(p)` belongs to it), and the expansion
`‖Π(p + e) − p − Mm e − Π₂(e, e) − Π₃(e, e, e)‖ ≤ C ‖e‖⁴` (a **hypothesis**). Let the quadratic
candidate `H` (`W H(x, x) = 0`) solve `H(A x, A x) − Lm H(x, x) = Q Π₂(V x, V x)`,
`Q e = e − V W e`, and let `g` be the complex Taylor coefficients to third order of the planar
polynomial `A x + W(Π₂(γ, γ) + Π₃(γ, γ, γ))`, `γ = V x + H(x, x)`. If the first Lyapunov
coefficient `Re(μ̄ c₁)`, `c₁ = Map.nsCoeff μ g`, is negative, the orbit is orbitally stable and
attracting. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_neimarkSacker (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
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
    (hl : (conj μ * Map.nsCoeff μ g).re < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  have hmap := (ns_coords hPD hPp hμ hres hMV hWM hWV hL hS hρ₀ hTay hWH hH hσ).1 hl
  exact ⟨orbit_stable_of_poincareMap hfK hxs hT hper hr hsT hsec hmap.1,
    orbit_attracts_of_poincareMap hfK hxs hT hper hr hsT hsec hmap⟩

/-- **A complex pair of critical multipliers, unstable side.** Under the hypotheses of
`orbit_stable_of_neimarkSacker` (with `Π` on the section and `f(p) ≠ 0`), a positive first
Lyapunov coefficient `Re(μ̄ c₁)` makes the orbit orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_neimarkSacker (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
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
    (hl : 0 < (conj μ * Map.nsCoeff μ g).re) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) :=
  orbit_unstable_of_poincareMap hfK hxs hT hper hne hr hsT hsec hPp hPD.hasFDerivAt
    ((ns_coords hPD hPp hμ hres hMV hWM hWV hL hS hρ₀ hTay hWH hH hσ).2 hl)

/-! ## The verdicts with the candidates constructed -/

/-- **The polynomial candidate in the coordinates `Fin n → ℝ`.** For the data of `jet_coords`
and `Mm − μ vm wmᵀ` Schur stable (`|μ| = 1`), there are `kⱼ` with `wm ⬝ kⱼ = 0` and
`jetDefect Mm μ wm Pj q vm k = O(t^q)` (`FoldReduction.exists_jetCandidate` on `ℝⁿ`, read back
through `FoldReduction.jet_conj`). -/
@[tmio T, powerlib_foundation] private theorem exists_jet_coord {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) (hFp : F p = p)
    {μ : ℝ} (hμ : |μ| = 1) {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = μ • vm)
    (hw : wm ᵥ* Mm = μ • wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm - μ • vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} (hq : 2 ≤ q) {C ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1)) :
    ∃ k : ℕ → Fin n → ℝ, (∀ j, wm ⬝ᵥ k j = 0) ∧
      jetDefect (Matrix.toLin' Mm).toContinuousLinearMap μ (dotCLM wm) Pj q vm k =O[𝓝 0]
        fun t => t ^ q := by
  obtain ⟨wE, ρ, C', hρ, hP', hPp', hv', hw', hwv', hL, hTay', hwE, hk⟩ :=
    jet_coords hF hFp hv hw hwv hρ₀ hTay
  obtain ⟨m, hm, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  rw [hL] at hLm
  obtain ⟨kE, hwkE, hDE⟩ := exists_jetCandidate hμ hw' hwv' hLm
    (conjSeries (EuclideanSpace.equiv (Fin n) ℝ).symm Pj) hq
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  refine ⟨fun j => ε (kE j), fun j => by rw [← hwE]; exact hwkE j, ?_⟩
  have hkE : (fun j => ε.symm (ε (kE j))) = kE := funext fun j => ε.symm_apply_apply _
  refine ((((ε : ℝⁿ →L[ℝ] (Fin n → ℝ))).isBigO_comp _ _).trans hDE).congr_left fun t => ?_
  have h := ((hk fun j => ε (kE j)).2 t).2
  rw [hkE] at h
  simp only [ContinuousLinearEquiv.coe_coe, h, ContinuousLinearEquiv.apply_symm_apply]

/-- **A simple nontrivial multiplier `+1` at any order, with the candidate constructed.** Under
the hypotheses of `orbit_unstable_of_firstCoeff` without the `kⱼ`: there are `kⱼ`
(`wm ⬝ kⱼ = 0`) solving the homological equations to order `q − 1`, and for them, if the scalar
polynomial is `t + c t^q + O(t^{q+1})` with `c ≠ 0`: `q` odd and `c < 0` ⇒ the orbit is
orbitally stable and attracting; `q` even or `c > 0` ⇒ orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_firstCoeff (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = vm) (hw : wm ᵥ* Mm = wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm - vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) :
    ∃ k : ℕ → Fin n → ℝ, (∀ j, wm ⬝ᵥ k j = 0) ∧
      jetDefect (Matrix.toLin' Mm).toContinuousLinearMap 1 (dotCLM wm) Pj q vm k =O[𝓝 0]
        (fun t => t ^ q) ∧
      ∀ c : ℝ, c ≠ 0 →
        (fun t => jetScalar 1 (dotCLM wm) Pj q vm k t - (t + c * t ^ q)) =O[𝓝 0]
          (fun t => t ^ (q + 1)) →
        (Odd q → c < 0 →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
        (Even q ∨ 0 < c →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨k, hwk, hD⟩ := exists_jet_coord (μ := 1) hPD hPp (by norm_num) (by rw [hv, one_smul])
    (by rw [hw, one_smul]) hwv (by rw [one_smul]; exact hS) hq hρ₀ hTay
  refine ⟨k, hwk, hD, fun c hc hσ => ⟨fun hodd hneg => ?_, fun hcase => ?_⟩⟩
  · exact orbit_stable_of_firstCoeff_neg hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp
      hPD hv hw hwv hS hρ₀ hTay hq hwk hD hodd hneg hσ
  · exact orbit_unstable_of_firstCoeff hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ₀
      hTay hq hwk hD hc hcase hσ

/-- **A simple nontrivial multiplier `−1` at any odd order, with the candidate constructed.**
Under the hypotheses of `orbit_unstable_of_flipJet` without the `kⱼ`: there are `kⱼ`
(`wm ⬝ kⱼ = 0`) solving the homological equations to order `q − 1`, and for them, if the second
iterate of the scalar polynomial is `t − κ t^{2j+1} + O(t^{2j+2})` (`j ≥ 1`, `2j + 1 ≤ q`):
`κ > 0` ⇒ orbitally stable and attracting, `κ < 0` ⇒ orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_flipJet (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {vm wm : Fin n → ℝ} (hv : Mm *ᵥ vm = -vm) (hw : wm ᵥ* Mm = -wm) (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (Mm + vecMulVec vm wm))
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {q : ℕ} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 q, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (q + 1))
    (hq : 2 ≤ q) :
    ∃ k : ℕ → Fin n → ℝ, (∀ j, wm ⬝ᵥ k j = 0) ∧
      jetDefect (Matrix.toLin' Mm).toContinuousLinearMap (-1) (dotCLM wm) Pj q vm k =O[𝓝 0]
        (fun t => t ^ q) ∧
      ∀ (κ : ℝ) (j : ℕ), 0 < j → 2 * j + 1 ≤ q →
        (fun t => jetScalar (-1) (dotCLM wm) Pj q vm k (jetScalar (-1) (dotCLM wm) Pj q vm k t) -
          (t - κ * t ^ (2 * j + 1))) =O[𝓝 0] (fun t => t ^ (2 * j + 2)) →
        (0 < κ →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
        (κ < 0 →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨k, hwk, hD⟩ := exists_jet_coord (μ := -1) hPD hPp (by norm_num)
    (by rw [hv, neg_one_smul]) (by rw [hw, neg_one_smul]) hwv
    (by rw [neg_one_smul, sub_neg_eq_add]; exact hS) hq hρ₀ hTay
  refine ⟨k, hwk, hD, fun κ j hj hjq hσ => ⟨fun hκ => ?_, fun hκ => ?_⟩⟩
  · exact orbit_stable_of_flipJet hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp hPD hv
      hw hwv hS hρ₀ hTay hwk hD hj hjq hκ hσ
  · exact orbit_unstable_of_flipJet hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ₀
      hTay hwk hD hj hjq hκ hσ

/-- The powers of a Schur stable matrix acting on `Fin n → ℝ` (sup norm) become arbitrarily
small (the Euclidean bound `Map.exists_pow_norm_toEuclideanCLM_lt_one`, read through
`EuclideanSpace.equiv`). -/
@[tmio T, powerlib_foundation] private theorem pow_toLin_small {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hS : LTI.SchurStable Lm) :
    ∀ δ > 0, ∃ k : ℕ, ‖(Matrix.toLin' Lm).toContinuousLinearMap ^ k‖ < δ := by
  set ε := EuclideanSpace.equiv (Fin n) ℝ with hε
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (ε : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := (ε.symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  set X := (Matrix.toLin' Lm).toContinuousLinearMap with hX
  have hpow : ∀ (k : ℕ) (y : Fin n → ℝ), (X ^ k) y = ε ((Linear.op Lm ^ k) (ε.symm y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, pow_succ,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      congr 2
  obtain ⟨m, -, hLm⟩ := Map.exists_pow_norm_toEuclideanCLM_lt_one hS
  intro δ hδ
  set D := (‖εL‖ + 1) * (‖εS‖ + 1) with hD
  obtain ⟨k, hk⟩ := NeimarkSackerReduction.pow_norm_small hLm (δ / (2 * D)) (by positivity)
  refine ⟨k, lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤
    ‖εL‖ * ‖Linear.op Lm ^ k‖ * ‖εS‖) fun y => ?_) ?_⟩
  · rw [hpow]
    calc ‖ε ((Linear.op Lm ^ k) (ε.symm y))‖ ≤ ‖εL‖ * ‖(Linear.op Lm ^ k) (ε.symm y)‖ :=
          εL.le_opNorm _
      _ ≤ ‖εL‖ * (‖Linear.op Lm ^ k‖ * ‖ε.symm y‖) := by
          gcongr; exact (Linear.op Lm ^ k).le_opNorm _
      _ ≤ ‖εL‖ * (‖Linear.op Lm ^ k‖ * (‖εS‖ * ‖y‖)) := by gcongr; exact εS.le_opNorm y
      _ = ‖εL‖ * ‖Linear.op Lm ^ k‖ * ‖εS‖ * ‖y‖ := by ring
  · have h1 : ‖εL‖ * ‖Linear.op Lm ^ k‖ * ‖εS‖ ≤ D * ‖Linear.op Lm ^ k‖ := by
      rw [hD]; nlinarith [norm_nonneg εL, norm_nonneg εS, norm_nonneg (Linear.op Lm ^ k)]
    have hD0 : 0 < D := by positivity
    have h2 : D * ‖Linear.op Lm ^ k‖ < D * (δ / (2 * D)) := mul_lt_mul_of_pos_left hk hD0
    have h3 : D * (δ / (2 * D)) = δ / 2 := by field_simp
    linarith

/-- **A complex pair of critical multipliers, with the quadratic candidate constructed.** Under
the hypotheses of `orbit_unstable_of_neimarkSacker` without `H`, `g`: there is a bilinear `H`
(`W H(x, x) = 0`) solving `H(A x, A x) − Lm H(x, x) = Q Π₂(V x, V x)`
(`NeimarkSackerReduction.exists_bilin_homological`), and for it, with `g` the third-order complex
Taylor coefficients of the planar polynomial `A x + W(Π₂(γ, γ) + Π₃(γ, γ, γ))`,
`γ = V x + H(x, x)`: `Re(μ̄ c₁) < 0` ⇒ orbitally stable and attracting, `> 0` ⇒ orbitally
unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ} {r s : ℝ} (hr : 0 < r)
    (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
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
        ((conj μ * Map.nsCoeff μ g).re < 0 →
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
        (0 < (conj μ * Map.nsCoeff μ g).re →
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨hAn, hAs⟩ := NeimarkSackerReduction.rotCLM_spec hμ
  set A := Map.rotCLM μ with hA
  set Qf : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.id ℝ (Fin n → ℝ) - V.comp W
    with hQf
  set R : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ) :=
    ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) (Fin n → ℝ) Qf).comp
      (bilin (Pj 2))).bilinearComp V V with hR
  have hRa : ∀ x y, R x y = bilin (Pj 2) (V x) (V y) - V (W (bilin (Pj 2) (V x) (V y))) :=
    fun x y => by simp [hR, hQf]
  obtain ⟨H, hH⟩ := NeimarkSackerReduction.exists_bilin_homological
    (L := (Matrix.toLin' Lm).toContinuousLinearMap) (pow_toLin_small hS) hAn hAs R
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
    rw [this, hRa, bilin_diag]
  refine ⟨H, fun x => hW x x, hHd, fun g hσ => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · exact orbit_stable_of_neimarkSacker hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp
      hPD hμ hres hMV hWM hWV hL hS hρ₀ hTay (fun x => hW x x) hHd hσ hl
  · exact orbit_unstable_of_neimarkSacker hfK hxs hT hper hne hr hsT hsec hPp hPD hμ hres hMV hWM
      hWV hL hS hρ₀ hTay (fun x => hW x x) hHd hσ hl

end powerlib.Periodic.AndronovWittDegenerate
