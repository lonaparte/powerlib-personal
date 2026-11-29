import theorem.Periodic.PoincareMapJetClosedForm
import theorem.Periodic.AndronovWittCritical
import theorem.Periodic.DegenerateFlipOrbit

/-! # The critical periodic orbit decided from the field: flip and fold without a Taylor hypothesis

`theorem/Periodic/AndronovWittCritical.lean` decides a nonconstant periodic orbit of `ẋ = f(x)`
with a simple critical nontrivial multiplier `−1` (flip) or `+1` (fold), the others inside the unit
circle, through the centre-manifold reductions of its Poincaré map `Π`, with the cubic Taylor
expansion of `Π` at `p = x_*(0)` as a hypothesis. Here the hypothesis is discharged: for `f` of
class `C⁴` the Poincaré map of `PoincareSection.exists_poincareMap` satisfies
`‖Π(p + e) − p − Mm e − Π₂(e, e) − Π₃(e, e, e)‖ ≤ C ‖e‖⁴` near `0`, `Mm = sectionMatrix M f(p)`,
with the coefficients `Π₂`, `Π₃` of `theorem/Periodic/PoincareMapJet.lean` computed from the field
(`exists_cubic_poincareMap`). The verdicts, with `k − Mm k = Π₂(vm, vm) − a vm`,
`a = wm ⬝ Π₂(vm, vm)` and `b = wm ⬝ Π₃(vm, vm, vm) + wm ⬝ (Π₂(vm, k) + Π₂(k, vm))`:

* flip (`Mm vm = −vm`): `a² + b > 0` ⇒ orbitally stable and attracting (`orbit_stable_of_flip`),
  `a² + b < 0` ⇒ orbitally unstable (`orbit_unstable_of_flip`);
* fold (`Mm vm = vm`, the trivial multiplier `1` double): `a ≠ 0` ⇒ orbitally unstable
  (`orbit_unstable_of_fold`); for `a = 0`, `b < 0` ⇒ orbitally stable and attracting
  (`orbit_stable_of_cubic`) and `b > 0` ⇒ orbitally unstable (`orbit_unstable_of_cubic`).

The left eigenvector `wm` annihilates `f(p)` (`dotProduct_poincareJet`), so `a` and `b` are read
on the unprojected parts `W₂`, `W₃` of `theorem/Periodic/PoincareMapJetClosedForm.lean`:
`a = wm ⬝ W₂(vm, vm)`, `W₂(a, b) = P₂(T)(a, b) + τ₁(a) Df(p) M b + (τ₁(a) τ₁(b)/2) Df(p) f(p)`,
`τ₁(e) = −(f(p) ⬝ M e)/(f(p) ⬝ f(p))`, and `b` through `W₃`: the field, its first two derivatives
at `p`, the monodromy and the second and third variations `P₂(T)`, `P₃(T)` along the orbit.

Scope.
* As in `theorem/Periodic/AndronovWittCritical.lean`: `ẋ = f(x)` on `ℝ^{Fin n}`, `f` globally
  `K`-Lipschitz, here of class `C⁴` (the cubic expansion of the period map, `N = 3` in
  `PoincareMapJet.exists_poincareMap_jet`), `x_*` a global `T`-periodic solution with
  `f(x_*(0)) ≠ 0`; orbital stability, attraction and instability are written out in the
  statements; no rate and no asymptotic phase.
* The spectral hypotheses are on `Mm = sectionMatrix M f(p)` in projector form (the eigenvalue `0`
  of `Mm` on `f(p)` belongs to the stable rest).
* The degenerate cases `a² + b = 0`, `a = b = 0` and a pair of complex critical multipliers are
  decided from the field in `theorem/Periodic/AndronovWittDegenerateField.lean`, with the Taylor
  hypothesis of `PoincareMapJet.exists_poincareMap_jet`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the cycle is stable
or unstable with the fixed point of its Poincaré map) and §5.4 (flip and fold, the Taylor
coefficients of the Poincaré map); the open item of `theorem/Periodic/AndronovWittCritical.lean`
(Scope: the cubic Taylor expansion of `Π` is a hypothesis there).

Results.
* `exists_cubic_poincareMap` — the cubic expansion of the Poincaré map from the field.
* **Flip**: `orbit_stable_of_flip`, `orbit_unstable_of_flip`.
* **Fold**: `orbit_unstable_of_fold`, `orbit_stable_of_cubic`, `orbit_unstable_of_cubic`.
* `dotProduct_poincareJet` — the coefficients read by the critical left eigenvector.

Corrections.
None: an extension (removes the Taylor hypothesis of the critical cases of
`theorem/Periodic/AndronovWittCritical.lean`).

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a periodic orbit).
-/

noncomputable section
namespace powerlib.Periodic.AndronovWittCriticalField

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection PoincareMapJet PoincareMapJetClosedForm

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-- **The cubic expansion of the Poincaré map, from the field.** For `f` of class `C⁴`, globally
`K`-Lipschitz, and a nonconstant `T`-periodic orbit `x_*` (`p = x_*(0)`, `f(p) ≠ 0`), the return
time of `PoincareSection.exists_poincareMap` gives a Poincaré map with the section property, the
fixed point `p`, the strict derivative `Mm = sectionMatrix M f(p)` and
`‖Π(p + e) − p − Mm e − Π₂(e, e) − Π₃(e, e, e)‖ ≤ C ‖e‖⁴` for `‖e‖ ≤ ρ`, with the coefficients
`Π₂ = bilin (poincareJet f x_* T 2)`, `Π₃ = poincareJet f x_* T 3` of
`PoincareMapJet.exists_poincareMap_jet` (`Π₁ = Mm`, `PoincareMapJet.poincareJet_one`). -/
@[tmio T, powerlib_foundation] theorem exists_cubic_poincareMap (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) :
    ∃ τ : (Fin n → ℝ) → ℝ, ∃ r s : ℝ, 0 < r ∧ s ≤ T / 2 ∧
      (∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
      poincareMap hfK τ (xs 0) = xs 0 ∧
      HasStrictFDerivAt (poincareMap hfK τ)
        (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
      ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
        ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
          sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
          DegenerateFlipOrbit.bilin (poincareJet f xs T 2) e e -
          poincareJet f xs T 3 (fun _ => e)‖ ≤ C * ‖e‖ ^ 4 := by
  have hf' : ContDiff ℝ ((3 : ℕ) + 1) f := hf.of_le (by norm_num)
  obtain ⟨τ, -, ⟨r, s, hr, -, hsT, hsec⟩, hPp, hPD, C, ρ, hC, hρ, hb⟩ :=
    exists_poincareMap_jet hf' hfK hxs hT hper hne (by norm_num)
  refine ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hC, hρ, fun e he => ?_⟩
  have h := (hb e he).2
  rw [Finset.sum_Icc_succ_top (b := 2) (by norm_num), Finset.sum_Icc_succ_top (b := 1)
    (by norm_num), Finset.Icc_self, Finset.sum_singleton, poincareJet_one] at h
  rw [DegenerateFlipOrbit.bilin_diag]
  convert h using 2
  abel

/-- **A nontrivial multiplier `−1`, decided from the field: stable side.** Let `x_*` be a
nonconstant `T`-periodic orbit of `ẋ = f(x)`, `f` of class `C⁴` and globally Lipschitz,
`p = x_*(0)`, `M` the monodromy, and let the Jacobian `Mm = sectionMatrix M f(p)` of the Poincaré
map have a simple eigenvalue `−1` with the rest of its spectrum inside the unit circle, in
projector form (`Mm vm = −vm`, `wmᵀ Mm = −wmᵀ`, `wm ⬝ vm = 1`, `Mm + vm wmᵀ` Schur stable). With
the quadratic and cubic coefficients `Π₂ = poincareJet f x_* T 2`, `Π₃ = poincareJet f x_* T 3`
of the Poincaré map, computed from the field (`PoincareMapJet`), and `k − Mm k = Π₂(vm, vm) −
a vm`, a positive flip coefficient `a² + b`, `a = wm ⬝ Π₂(vm, vm)`,
`b = wm ⬝ Π₃(vm, vm, vm) + wm ⬝ (Π₂(vm, k) + Π₂(k, vm))`, makes the orbit orbitally stable and
attracting (`AndronovWittCritical.orbit_stable_of_flipCoeff_pos` with the Taylor hypothesis
discharged by `exists_cubic_poincareMap`). -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_flip (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    {k : Fin n → ℝ}
    (hk : k - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k =
      poincareJet f xs T 2 ![vm, vm] - (wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm]) • vm)
    (hab : 0 < (wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm]) ^ 2 +
      (wm ⬝ᵥ poincareJet f xs T 3 (fun _ => vm) +
        wm ⬝ᵥ (poincareJet f xs T 2 ![vm, k] + poincareJet f xs T 2 ![k, vm]))) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hC, hρ, hTay⟩ :=
    exists_cubic_poincareMap hf hfK hxs hT hper hne
  simp only [← DegenerateFlipOrbit.bilin_apply] at hk hab
  exact AndronovWittCritical.orbit_stable_of_flipCoeff_pos hfK hxs hT hper hr hsT
    (fun ξ hξ => (hsec ξ hξ).1) hPp hPD hv hw hwv hS hC hρ hTay hk hab

/-- **A nontrivial multiplier `−1`, decided from the field: unstable side.** Under the hypotheses
of `orbit_stable_of_flip`, a negative flip coefficient `a² + b` of the field-level coefficients
`Π₂`, `Π₃` makes the orbit orbitally unstable
(`AndronovWittCritical.orbit_unstable_of_flipCoeff_neg`). -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_flip (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    {k : Fin n → ℝ}
    (hk : k - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k =
      poincareJet f xs T 2 ![vm, vm] - (wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm]) • vm)
    (hab : (wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm]) ^ 2 +
      (wm ⬝ᵥ poincareJet f xs T 3 (fun _ => vm) +
        wm ⬝ᵥ (poincareJet f xs T 2 ![vm, k] + poincareJet f xs T 2 ![k, vm])) < 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hC, hρ, hTay⟩ :=
    exists_cubic_poincareMap hf hfK hxs hT hper hne
  simp only [← DegenerateFlipOrbit.bilin_apply] at hk hab
  exact AndronovWittCritical.orbit_unstable_of_flipCoeff_neg hfK hxs hT hper hne hr hsT hsec hPp
    hPD hv hw hwv hS hC hρ hTay hk hab

/-- **A nontrivial multiplier `+1`, decided from the field: fold type.** Let `x_*` be as in
`orbit_stable_of_flip`, and let `Mm = sectionMatrix M f(p)` have a simple eigenvalue `+1` (the
trivial multiplier `1` of the monodromy is then double) with the rest of its spectrum inside the
unit circle (`Mm vm = vm`, `wmᵀ Mm = wmᵀ`, `wm ⬝ vm = 1`, `Mm − vm wmᵀ` Schur stable). A nonzero
fold coefficient `a = wm ⬝ Π₂(vm, vm)` of the field-level quadratic coefficient `Π₂` makes the
orbit orbitally unstable (`AndronovWittCritical.orbit_unstable_of_foldCoeff_ne_zero`). -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_fold (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) -
      vecMulVec vm wm))
    (ha : wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm] ≠ 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hC, hρ, hTay⟩ :=
    exists_cubic_poincareMap hf hfK hxs hT hper hne
  simp only [← DegenerateFlipOrbit.bilin_apply] at ha
  exact AndronovWittCritical.orbit_unstable_of_foldCoeff_ne_zero hfK hxs hT hper hne hr hsT hsec
    hPp hPD hv hw hwv hS hC hρ hTay ha

/-- **A nontrivial multiplier `+1` with `a = 0`, decided from the field: stable side.** Under the
hypotheses of `orbit_unstable_of_fold` with the fold coefficient `a = wm ⬝ Π₂(vm, vm) = 0`,
`k − Mm k = Π₂(vm, vm) − a vm` and a negative cubic coefficient
`b = wm ⬝ Π₃(vm, vm, vm) + wm ⬝ (Π₂(vm, k) + Π₂(k, vm))` of the field-level coefficients, the
orbit is orbitally stable and attracting (`AndronovWittCritical.orbit_stable_of_cubicCoeff_neg`).
-/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_cubic (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) -
      vecMulVec vm wm))
    {k : Fin n → ℝ}
    (hk : k - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k =
      poincareJet f xs T 2 ![vm, vm] - (wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm]) • vm)
    (ha : wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm] = 0)
    (hb : wm ⬝ᵥ poincareJet f xs T 3 (fun _ => vm) +
      wm ⬝ᵥ (poincareJet f xs T 2 ![vm, k] + poincareJet f xs T 2 ![k, vm]) < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hC, hρ, hTay⟩ :=
    exists_cubic_poincareMap hf hfK hxs hT hper hne
  simp only [← DegenerateFlipOrbit.bilin_apply] at hk ha hb
  exact AndronovWittCritical.orbit_stable_of_cubicCoeff_neg hfK hxs hT hper hr hsT
    (fun ξ hξ => (hsec ξ hξ).1) hPp hPD hv hw hwv hS hC hρ hTay hk ha hb

/-- **A nontrivial multiplier `+1` with `a = 0`, decided from the field: unstable side.** Under
the hypotheses of `orbit_stable_of_cubic` with a positive cubic coefficient `b`, the orbit is
orbitally unstable (`AndronovWittCritical.orbit_unstable_of_cubicCoeff_pos`). -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_cubic (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) -
      vecMulVec vm wm))
    {k : Fin n → ℝ}
    (hk : k - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k =
      poincareJet f xs T 2 ![vm, vm] - (wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm]) • vm)
    (ha : wm ⬝ᵥ poincareJet f xs T 2 ![vm, vm] = 0)
    (hb : 0 < wm ⬝ᵥ poincareJet f xs T 3 (fun _ => vm) +
      wm ⬝ᵥ (poincareJet f xs T 2 ![vm, k] + poincareJet f xs T 2 ![k, vm])) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hC, hρ, hTay⟩ :=
    exists_cubic_poincareMap hf hfK hxs hT hper hne
  simp only [← DegenerateFlipOrbit.bilin_apply] at hk ha hb
  exact AndronovWittCritical.orbit_unstable_of_cubicCoeff_pos hfK hxs hT hper hne hr hsT hsec hPp
    hPD hv hw hwv hS hC hρ hTay hk ha hb

/-! ## The coefficients read by the critical eigenvector -/

/-- **The left critical eigenvector does not see the projection.** If `wmᵀ Mm = μ wmᵀ` with
`μ ≠ 0` for `Mm = sectionMatrix M f(p)` (the eigenvalue `−1` of the flip, `+1` of the fold),
then `wm ⬝ f(p) = 0` (`Mm f(p) = 0`, `PoincareSection.sectionMatrix_maps`), so the coefficients
of the reductions are read on the unprojected parts of
`theorem/Periodic/PoincareMapJetClosedForm.lean`: `wm ⬝ Π₂(a, b) = wm ⬝ W₂(a, b)` and
`wm ⬝ Π₃(e, e, e) = wm ⬝ W₃(e)`. The flip coefficient is thus
`(wm ⬝ W₂(vm, vm))² + wm ⬝ W₃(vm) + wm ⬝ (W₂(vm, k) + W₂(k, vm))`, in terms of `f(p)`, `Df(p)`,
`D²f(p)`, the monodromy and the second and third variations `P₂(T)`, `P₃(T)`. -/
@[tmio T, powerlib_foundation] theorem dotProduct_poincareJet (hf : ContDiff ℝ 2 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {wm : Fin n → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = μ • wm) :
    wm ⬝ᵥ f (xs 0) = 0 ∧
      (∀ a b, wm ⬝ᵥ poincareJet f xs T 2 ![a, b] = wm ⬝ᵥ quadPart f xs T a b) ∧
      ∀ e, wm ⬝ᵥ poincareJet f xs T 3 (fun _ => e) = wm ⬝ᵥ cubicPart f xs T e := by
  have hMv := monodromy_mulVec_velocity (hf.of_le (by norm_num)) hxs hT hper
  have hkill := (sectionMatrix_maps (M := monodromy (variationalMatrix f xs) T 0) hne).2 hMv
  have h0 : wm ⬝ᵥ f (xs 0) = 0 := by
    have h1 : wm ⬝ᵥ (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ
        f (xs 0)) = μ * (wm ⬝ᵥ f (xs 0)) := by
      rw [Matrix.dotProduct_mulVec, hw, smul_dotProduct, smul_eq_mul]
    rw [hkill, dotProduct_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hμ
  refine ⟨h0, fun a b => ?_, fun e => ?_⟩
  · rw [poincareJet_two, dotProduct_sub, dotProduct_smul, h0, smul_zero, sub_zero]
  · rw [poincareJet_three hf, dotProduct_sub, dotProduct_smul, h0, smul_zero, sub_zero]

end powerlib.Periodic.AndronovWittCriticalField
