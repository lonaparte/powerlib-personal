import theorem.Periodic.PoincareMapJet
import theorem.Periodic.AndronovWittCritical
import theorem.Periodic.DegenerateFlipOrbit

/-! # The critical periodic orbit decided from the field: flip and fold without a Taylor hypothesis

HEADER

-/

noncomputable section
namespace powerlib.Periodic.AndronovWittCriticalField

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection PoincareMapJet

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

end powerlib.Periodic.AndronovWittCriticalField
