import theorem.Periodic.AndronovWittDegenerate
import theorem.Periodic.AndronovWittCriticalField

/-! # Degenerate critical periodic orbits decided from the field

`theorem/Periodic/AndronovWittDegenerate.lean` decides a nonconstant periodic orbit `x_*` of
`ẋ = f(x)` at a degenerate critical multiplier (degenerate flip, a simple multiplier `+1` at any
order, `−1` at any odd order of the second iterate, a complex pair `e^{±iθ}`) from the Taylor
expansion of a Poincaré map `Π` of order `q`, taken as a hypothesis in the shape
`‖Π(p + e) − p − Mm e − ∑_{2 ≤ j ≤ q} Πⱼ(e, …, e)‖ ≤ C ‖e‖^{q+1}`. For `f` of class `C^{q+1}` that
expansion holds for the Poincaré map of `PoincareSection.exists_poincareMap`, with
`Mm = sectionMatrix M f(p)` and `Πⱼ = PoincareMapJet.poincareJet f x_* T j` computed from the
field (`PoincareMapJet.exists_poincareMap_jet`, `Π₁ = Mm` by `PoincareMapJet.poincareJet_one`;
`exists_jet_poincareMap` below). This module states the verdicts of `AndronovWittDegenerate`
with that hypothesis discharged, as `theorem/Periodic/AndronovWittCriticalField.lean` does for
the nondegenerate flip and fold; the degenerate flip with `Π₂, …, Π₅` in closed form is
`theorem/Periodic/DegenerateFlipClosedForm.lean`.

Scope.
* `ẋ = f(x)` on `ℝ^{Fin n}` with the sup norm, `f` globally `K`-Lipschitz and of class `C^{q+1}`
  (`C⁶` for the degenerate flip, `C⁴` for the complex pair, `C^{q+1}` for the order-`q`
  theorems), `x_*` a nonconstant global `T`-periodic solution, `p = x_*(0)`, `M` the monodromy of
  the variational equation; the coefficients are those of `PoincareMapJet` (not symmetrized).
* The spectral, homological and coefficient hypotheses are those of `AndronovWittDegenerate` with
  `Mm = sectionMatrix M f(p)` and `Πⱼ = poincareJet f x_* T j`; only the stable/unstable verdicts
  are transferred (no rate, no asymptotic phase).
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5, §4.7, §5.4, Ch. 9;
the hypothesis "the Taylor expansion of `Π` … (not derived from that of the flow)" of
`theorem/Periodic/AndronovWittDegenerate.lean`, discharged by `PoincareMapJet`.

Results.
* `exists_jet_poincareMap` — the Poincaré map to order `N` with the linear term split off.
* **Degenerate flip**: `orbit_stable_of_degenerateFlip_field`,
  `orbit_unstable_of_degenerateFlip_field`.
* **A multiplier `+1` at any order**: `orbit_stable_of_firstCoeff_neg_field`,
  `orbit_unstable_of_firstCoeff_field`.
* **A multiplier `−1` at any odd order**: `orbit_stable_of_flipJet_field`,
  `orbit_unstable_of_flipJet_field`.
* **A complex pair**: `orbit_stable_of_neimarkSacker_field`,
  `orbit_unstable_of_neimarkSacker_field`.
* **With the candidates constructed** (no `kⱼ` or `H` assumed): `orbit_of_firstCoeff_field`,
  `orbit_of_flipJet_field`, `orbit_of_neimarkSacker_field`.

Corrections.
None: an extension (the degenerate critical cases decided from the field).

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a periodic orbit).
-/

noncomputable section
namespace powerlib.Periodic.AndronovWittDegenerateField

open Set Matrix Function Filter Topology ComplexConjugate
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection PoincareMapJet AndronovWittDegenerate
  DegenerateFlipOrbit FlipReduction FoldReduction
open PeriodMapJet (bilin bilin_apply bilin_diag)

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The Poincaré map to order `N`, from the field, with the linear term split off.** For `f`
of class `C^{N+1}` (`N ≥ 1`), globally `K`-Lipschitz, and a nonconstant `T`-periodic orbit `x_*`,
the return time of `PoincareSection.exists_poincareMap` gives a Poincaré map with the section
property, the fixed point `p = x_*(0)`, the strict derivative `Mm = sectionMatrix M f(p)` and
`‖Π(p + e) − p − Mm e − ∑_{2 ≤ j ≤ N} Πⱼ(e, …, e)‖ ≤ C ‖e‖^{N+1}` near `0`, `Πⱼ = poincareJet`
(`PoincareMapJet.exists_poincareMap_jet`, `PoincareMapJet.poincareJet_one`). -/
@[tmio T, powerlib_foundation] theorem exists_jet_poincareMap {N : ℕ}
    (hf : ContDiff ℝ (N + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) (hN : 1 ≤ N) :
    ∃ τ : (Fin n → ℝ) → ℝ, ∃ r s : ℝ, 0 < r ∧ s ≤ T / 2 ∧
      (∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
      poincareMap hfK τ (xs 0) = xs 0 ∧
      HasStrictFDerivAt (poincareMap hfK τ)
        (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
      ∃ C ρ : ℝ, 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
        ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
          sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
          ∑ j ∈ Finset.Icc 2 N, poincareJet f xs T j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1) := by
  obtain ⟨τ, -, ⟨r, s, hr, -, hsT, hsec⟩, hPp, hPD, C, ρ, -, hρ, hb⟩ :=
    exists_poincareMap_jet hf hfK hxs hT hper hne hN
  refine ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, fun e he => ?_⟩
  have h := (hb e he).2
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), poincareJet_one] at h
  convert h using 2
  abel

/-- **Degenerate flip, from the field, stable side.** `AndronovWittDegenerate.
orbit_stable_of_degenerateFlip` for `f` of class `C⁶`, with `Mm = sectionMatrix M f(p)` and
`Πⱼ = poincareJet f x_* T j` (`P₂ = bilin Π₂`): if `Mm vm = −vm`, `wmᵀ Mm = −wmᵀ`,
`wm ⬝ vm = 1`, `Mm + vm wmᵀ` is Schur stable, `k₂, k₃, k₄` solve the homological equations,
`c₂² + c₃ = 0` and `c₅ + 3c₂c₄ − 2c₂⁴ > 0`, the orbit is orbitally stable and attracting. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_degenerateFlip_field
    (hf : ContDiff ℝ 6 f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    {P₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {P₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) (Fin n → ℝ)}
    {P₄ : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin n → ℝ) (Fin n → ℝ)}
    {P₅ : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => Fin n → ℝ) (Fin n → ℝ)}
    (hP₂ : P₂ = bilin (poincareJet f xs T 2)) (hP₃ : P₃ = poincareJet f xs T 3)
    (hP₄ : P₄ = poincareJet f xs T 4) (hP₅ : P₅ = poincareJet f xs T 5)
    {k₂ k₃ k₄ : Fin n → ℝ}
    (hk₂ : k₂ - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k₂ =
      P₂ vm vm - (wm ⬝ᵥ P₂ vm vm) • vm)
    (hk₃ : -k₃ - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k₃ =
      curveCoeff₃ P₂ P₃ vm k₂ - (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂) • vm +
        (2 * (wm ⬝ᵥ P₂ vm vm)) • k₂)
    (hwk₃ : wm ⬝ᵥ k₃ = 0)
    (hk₄ : k₄ - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k₄ =
      curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃ - (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) • vm -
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
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := 5) hf hfK hxs hT hper hne (by norm_num)
  exact orbit_stable_of_degenerateFlip hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp
    hPD hv hw hwv hS hρ hTay hP₂ hP₃ hP₄ hP₅ hk₂ hk₃ hwk₃ hk₄ hdeg hκ

/-- **Degenerate flip, from the field, unstable side.** Under the hypotheses of
`orbit_stable_of_degenerateFlip_field`, `c₂² + c₃ = 0` and `c₅ + 3c₂c₄ − 2c₂⁴ < 0` make the orbit
orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_degenerateFlip_field
    (hf : ContDiff ℝ 6 f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    {P₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {P₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) (Fin n → ℝ)}
    {P₄ : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin n → ℝ) (Fin n → ℝ)}
    {P₅ : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => Fin n → ℝ) (Fin n → ℝ)}
    (hP₂ : P₂ = bilin (poincareJet f xs T 2)) (hP₃ : P₃ = poincareJet f xs T 3)
    (hP₄ : P₄ = poincareJet f xs T 4) (hP₅ : P₅ = poincareJet f xs T 5)
    {k₂ k₃ k₄ : Fin n → ℝ}
    (hk₂ : k₂ - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k₂ =
      P₂ vm vm - (wm ⬝ᵥ P₂ vm vm) • vm)
    (hk₃ : -k₃ - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k₃ =
      curveCoeff₃ P₂ P₃ vm k₂ - (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂) • vm +
        (2 * (wm ⬝ᵥ P₂ vm vm)) • k₂)
    (hwk₃ : wm ⬝ᵥ k₃ = 0)
    (hk₄ : k₄ - sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ k₄ =
      curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃ - (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) • vm -
      ((wm ⬝ᵥ P₂ vm vm) ^ 2 - 2 * (wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂)) • k₂ -
      (3 * (wm ⬝ᵥ P₂ vm vm)) • k₃)
    (hdeg : (wm ⬝ᵥ P₂ vm vm) ^ 2 + wm ⬝ᵥ curveCoeff₃ P₂ P₃ vm k₂ = 0)
    (hκ : wm ⬝ᵥ curveCoeff₅ P₂ P₃ P₄ P₅ vm k₂ k₃ k₄ +
      3 * (wm ⬝ᵥ P₂ vm vm) * (wm ⬝ᵥ curveCoeff₄ P₂ P₃ P₄ vm k₂ k₃) - 2 * (wm ⬝ᵥ P₂ vm vm) ^ 4 < 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := 5) hf hfK hxs hT hper hne (by norm_num)
  exact orbit_unstable_of_degenerateFlip hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ
    hTay hP₂ hP₃ hP₄ hP₅ hk₂ hk₃ hwk₃ hk₄ hdeg hκ

/-- **A multiplier `+1` at any order, from the field, stable side.**
`AndronovWittDegenerate.orbit_stable_of_firstCoeff_neg` for `f` of class `C^{q+1}`, with
`Mm = sectionMatrix M f(p)` (`Mm vm = vm`, `wmᵀ Mm = wmᵀ`, `wm ⬝ vm = 1`, `Mm − vm wmᵀ` Schur
stable) and `Πⱼ = poincareJet f x_* T j`: if `kⱼ` (`wm ⬝ kⱼ = 0`) make the polynomial defect
`O(t^q)` and the scalar polynomial is `t + c t^q + O(t^{q+1})` with `q` odd and `c < 0`, the
orbit is orbitally stable and attracting. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_firstCoeff_neg_field {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) -
      vecMulVec vm wm))
    (hq : 2 ≤ q) {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
      (f (xs 0)))).toContinuousLinearMap 1 (dotCLM wm) (poincareJet f xs T) q vm k =O[𝓝 0]
        fun t => t ^ q)
    (hodd : Odd q) {c : ℝ} (hc : c < 0)
    (hσ : (fun t => jetScalar 1 (dotCLM wm) (poincareJet f xs T) q vm k t - (t + c * t ^ q))
      =O[𝓝 0] fun t => t ^ (q + 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := q) hf hfK hxs hT hper hne (by omega)
  exact orbit_stable_of_firstCoeff_neg hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp
    hPD hv hw hwv hS hρ hTay hq hwk hD hodd hc hσ

/-- **A multiplier `+1` at any order, from the field, unstable side.** Under the hypotheses of
`orbit_stable_of_firstCoeff_neg_field`, a first nonvanishing coefficient `c ≠ 0` of even order
`q`, or positive, makes the orbit orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_firstCoeff_field {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) -
      vecMulVec vm wm))
    (hq : 2 ≤ q) {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
      (f (xs 0)))).toContinuousLinearMap 1 (dotCLM wm) (poincareJet f xs T) q vm k =O[𝓝 0]
        fun t => t ^ q)
    {c : ℝ} (hc : c ≠ 0) (hcase : Even q ∨ 0 < c)
    (hσ : (fun t => jetScalar 1 (dotCLM wm) (poincareJet f xs T) q vm k t - (t + c * t ^ q))
      =O[𝓝 0] fun t => t ^ (q + 1)) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := q) hf hfK hxs hT hper hne (by omega)
  exact orbit_unstable_of_firstCoeff hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ hTay
    hq hwk hD hc hcase hσ

/-- **A multiplier `−1` at any odd order, from the field, stable side.**
`AndronovWittDegenerate.orbit_stable_of_flipJet` for `f` of class `C^{q+1}`, with
`Mm = sectionMatrix M f(p)` and `Πⱼ = poincareJet f x_* T j`: if the second iterate of the scalar
polynomial is `t − κ t^{2j+1} + O(t^{2j+2})` (`j ≥ 1`, `2j + 1 ≤ q`) with `κ > 0`, the orbit is
orbitally stable and attracting. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_flipJet_field {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
      (f (xs 0)))).toContinuousLinearMap (-1) (dotCLM wm) (poincareJet f xs T) q vm k =O[𝓝 0]
        fun t => t ^ q)
    {κ : ℝ} {j : ℕ} (hj : 0 < j) (hjq : 2 * j + 1 ≤ q) (hκ : 0 < κ)
    (hσ : (fun t => jetScalar (-1) (dotCLM wm) (poincareJet f xs T) q vm k
      (jetScalar (-1) (dotCLM wm) (poincareJet f xs T) q vm k t) - (t - κ * t ^ (2 * j + 1)))
      =O[𝓝 0] fun t => t ^ (2 * j + 2)) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := q) hf hfK hxs hT hper hne (by omega)
  exact orbit_stable_of_flipJet hfK hxs hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp hPD hv
    hw hwv hS hρ hTay hwk hD hj hjq hκ hσ

/-- **A multiplier `−1` at any odd order, from the field, unstable side.** Under the hypotheses
of `orbit_stable_of_flipJet_field`, `κ < 0` makes the orbit orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_flipJet_field {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    {k : ℕ → Fin n → ℝ} (hwk : ∀ j, wm ⬝ᵥ k j = 0)
    (hD : jetDefect (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
      (f (xs 0)))).toContinuousLinearMap (-1) (dotCLM wm) (poincareJet f xs T) q vm k =O[𝓝 0]
        fun t => t ^ q)
    {κ : ℝ} {j : ℕ} (hj : 0 < j) (hjq : 2 * j + 1 ≤ q) (hκ : κ < 0)
    (hσ : (fun t => jetScalar (-1) (dotCLM wm) (poincareJet f xs T) q vm k
      (jetScalar (-1) (dotCLM wm) (poincareJet f xs T) q vm k t) - (t - κ * t ^ (2 * j + 1)))
      =O[𝓝 0] fun t => t ^ (2 * j + 2)) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := q) hf hfK hxs hT hper hne (by omega)
  exact orbit_unstable_of_flipJet hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ hTay hwk
    hD hj hjq hκ hσ

/-- **A complex pair of critical multipliers, from the field, stable side.**
`AndronovWittDegenerate.orbit_stable_of_neimarkSacker` for `f` of class `C⁴`, with
`Mm = sectionMatrix M f(p)` split by `V`, `W` (`Mm V = V A`, `W Mm = A W`, `W V = I`,
`A = Map.rotCLM μ`, `|μ| = 1`, `μᵏ ≠ 1` for `k ≤ 4`, `Lm = Mm − V A W` Schur stable) and
`Πⱼ = poincareJet f x_* T j`: with the quadratic candidate `H` and the complex coefficients `g`
of the planar polynomial `A x + W(Π₂(γ, γ) + Π₃(γ, γ, γ))`, `γ = V x + H(x, x)`, a negative first
Lyapunov coefficient `Re(μ̄ c₁)` makes `Π` locally asymptotically stable at `p` and the orbit
orbitally stable and attracting. The return time `τ`, the section property, `Π p = p`,
`DΠ(p) = Mm` and the third-order expansion of `Π = poincareMap τ`
(`exists_jet_poincareMap`) are exposed, so that the verdict on `Π` (read on `ℝⁿ` by
`euclidMap`) can be stated. -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_neimarkSacker_field (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0)
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ V x =
      V (Map.rotCLM μ x))
    (hWM : ∀ e, W (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e) =
      Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
      V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ)} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
      poincareJet f xs T 2 (fun _ => V x) - V (W (poincareJet f xs T 2 (fun _ => V x))))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (poincareJet f xs T 2
      (fun _ => V x + H x x) + poincareJet f xs T 3 (fun _ => V x + H x x))) -
        Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4)
    (hl : (conj μ * Map.nsCoeff μ g).re < 0) :
    ∃ τ : (Fin n → ℝ) → ℝ, ∃ r s : ℝ, 0 < r ∧ s ≤ T / 2 ∧
    (∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
    poincareMap hfK τ (xs 0) = xs 0 ∧
    HasStrictFDerivAt (poincareMap hfK τ)
      (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
        (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
    (∃ Cp ρ : ℝ, 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
      ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
        sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
        ∑ j ∈ Finset.Icc 2 3, poincareJet f xs T j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ (3 + 1)) ∧
    Map.LocalAsymptoticStable (euclidMap (poincareMap hfK τ))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) < ε) ∧
    ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      Metric.infDist (x 0) (range xs) < c →
        Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := 3) hf hfK hxs hT hper hne (by norm_num)
  exact ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨C, ρ, hρ, hTay⟩, orbit_stable_of_neimarkSacker hfK hxs
    hT hper hr hsT (fun ξ hξ => (hsec ξ hξ).1) hPp hPD hμ hres hMV hWM hWV hL hS hρ hTay hWH hH hσ
    hl⟩

/-- **A complex pair of critical multipliers, from the field, unstable side.** Under the
hypotheses of `orbit_stable_of_neimarkSacker_field`, a positive first Lyapunov coefficient makes
`Π` unstable at `p` and the orbit orbitally unstable (`τ`, `Π` exposed as there). -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_neimarkSacker_field
    (hf : ContDiff ℝ 4 f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ V x =
      V (Map.rotCLM μ x))
    (hWM : ∀ e, W (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e) =
      Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
      V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ)} (hWH : ∀ x, W (H x x) = 0)
    (hH : ∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
      poincareJet f xs T 2 (fun _ => V x) - V (W (poincareJet f xs T 2 (fun _ => V x))))
    {g : ℕ → ℕ → ℂ}
    (hσ : (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (poincareJet f xs T 2
      (fun _ => V x + H x x) + poincareJet f xs T 3 (fun _ => V x + H x x))) -
        Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4)
    (hl : 0 < (conj μ * Map.nsCoeff μ g).re) :
    ∃ τ : (Fin n → ℝ) → ℝ, ∃ r s : ℝ, 0 < r ∧ s ≤ T / 2 ∧
    (∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
    poincareMap hfK τ (xs 0) = xs 0 ∧
    HasStrictFDerivAt (poincareMap hfK τ)
      (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
        (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
    (∃ Cp ρ : ℝ, 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
      ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
        sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
        ∑ j ∈ Finset.Icc 2 3, poincareJet f xs T j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ (3 + 1)) ∧
    Map.Unstable (euclidMap (poincareMap hfK τ))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
      ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := 3) hf hfK hxs hT hper hne (by norm_num)
  exact ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨C, ρ, hρ, hTay⟩, orbit_unstable_of_neimarkSacker hfK
    hxs hT hper hne hr hsT hsec hPp hPD hμ hres hMV hWM hWV hL hS hρ hTay hWH hH hσ hl⟩

/-! ## The verdicts with the candidates constructed, from the field -/

/-- **A multiplier `+1` at any order, from the field, with the candidate constructed.**
`AndronovWittDegenerate.orbit_of_firstCoeff` for `f` of class `C^{q+1}`, `Mm = sectionMatrix
M f(p)` and `Πⱼ = poincareJet f x_* T j`: there are `kⱼ` (`wm ⬝ kⱼ = 0`) solving the homological
equations to order `q − 1`, and for them a first nonvanishing coefficient `c ≠ 0` of the scalar
polynomial decides: `q` odd and `c < 0` ⇒ orbitally stable and attracting; `q` even or `c > 0` ⇒
orbitally unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_firstCoeff_field {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) -
      vecMulVec vm wm))
    (hq : 2 ≤ q) :
    ∃ k : ℕ → Fin n → ℝ, (∀ j, wm ⬝ᵥ k j = 0) ∧
      jetDefect (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
        (f (xs 0)))).toContinuousLinearMap 1 (dotCLM wm) (poincareJet f xs T) q vm k =O[𝓝 0]
          (fun t => t ^ q) ∧
      ∀ c : ℝ, c ≠ 0 →
        (fun t => jetScalar 1 (dotCLM wm) (poincareJet f xs T) q vm k t - (t + c * t ^ q))
          =O[𝓝 0] (fun t => t ^ (q + 1)) →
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
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := q) hf hfK hxs hT hper hne (by omega)
  exact orbit_of_firstCoeff hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ hTay hq

/-- **A multiplier `−1` at any odd order, from the field, with the candidate constructed.**
`AndronovWittDegenerate.orbit_of_flipJet` for `f` of class `C^{q+1}`, `Mm = sectionMatrix
M f(p)` and `Πⱼ = poincareJet f x_* T j`: there are `kⱼ` (`wm ⬝ kⱼ = 0`) solving the homological
equations to order `q − 1`, and for them the first nonvanishing coefficient of the second
iterate of the scalar polynomial, `t − κ t^{2j+1}`, decides: `κ > 0` stable and attracting,
`κ < 0` unstable. -/
@[tmio T, powerlib_foundation] theorem orbit_of_flipJet_field {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {vm wm : Fin n → ℝ}
    (hv : sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ vm = -vm)
    (hw : wm ᵥ* sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) = -wm)
    (hwv : wm ⬝ᵥ vm = 1)
    (hS : LTI.SchurStable (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) +
      vecMulVec vm wm))
    (hq : 2 ≤ q) :
    ∃ k : ℕ → Fin n → ℝ, (∀ j, wm ⬝ᵥ k j = 0) ∧
      jetDefect (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
        (f (xs 0)))).toContinuousLinearMap (-1) (dotCLM wm) (poincareJet f xs T) q vm k
          =O[𝓝 0] (fun t => t ^ q) ∧
      ∀ (κ : ℝ) (j : ℕ), 0 < j → 2 * j + 1 ≤ q →
        (fun t => jetScalar (-1) (dotCLM wm) (poincareJet f xs T) q vm k
          (jetScalar (-1) (dotCLM wm) (poincareJet f xs T) q vm k t) -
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
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := q) hf hfK hxs hT hper hne (by omega)
  exact orbit_of_flipJet hfK hxs hT hper hne hr hsT hsec hPp hPD hv hw hwv hS hρ hTay hq

/-- **A complex pair, from the field, with the quadratic candidate constructed.**
`AndronovWittDegenerate.orbit_of_neimarkSacker` for `f` of class `C⁴`, `Mm = sectionMatrix
M f(p)` split by `V`, `W` (`A = Map.rotCLM μ`, `|μ| = 1`, `μᵏ ≠ 1` for `k ≤ 4`, `Mm − V A W` Schur
stable) and `Πⱼ = poincareJet f x_* T j`: there is a bilinear `H` solving the homological
equation, and for it the first Lyapunov coefficient `Re(μ̄ c₁)` of the complex Taylor
coefficients `g` of the planar polynomial decides: negative — `Π` locally asymptotically stable
at `p` and the orbit orbitally stable and attracting, positive — `Π` unstable at `p` and the
orbit orbitally unstable (`τ`, `Π` exposed as in `orbit_stable_of_neimarkSacker_field`). -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_field (hf : ContDiff ℝ 4 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0)
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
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
        ∑ j ∈ Finset.Icc 2 3, poincareJet f xs T j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ (3 + 1)) ∧
    ∃ H : ℝ² →L[ℝ] ℝ² →L[ℝ] (Fin n → ℝ), (∀ x, W (H x x) = 0) ∧
      (∀ x, H (Map.rotCLM μ x) (Map.rotCLM μ x) - Lm *ᵥ H x x =
        poincareJet f xs T 2 (fun _ => V x) - V (W (poincareJet f xs T 2 (fun _ => V x)))) ∧
      ∀ g : ℕ → ℕ → ℂ, (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + W (poincareJet f xs T 2
          (fun _ => V x + H x x) + poincareJet f xs T 3 (fun _ => V x + H x x))) -
            Map.nsJet μ g (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ 4) →
        ((conj μ * Map.nsCoeff μ g).re < 0 →
          Map.LocalAsymptoticStable (euclidMap (poincareMap hfK τ))
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
              Metric.infDist (x t) (range xs) < ε) ∧
          ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
            Metric.infDist (x 0) (range xs) < c →
              Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
        (0 < (conj μ * Map.nsCoeff μ g).re →
          Map.Unstable (euclidMap (poincareMap hfK τ))
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
          ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
            ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    exists_jet_poincareMap (N := 3) hf hfK hxs hT hper hne (by norm_num)
  exact ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨C, ρ, hρ, hTay⟩, orbit_of_neimarkSacker hfK hxs hT hper
    hne hr hsT hsec hPp hPD hμ hres hMV hWM hWV hL hS hρ hTay⟩

end powerlib.Periodic.AndronovWittDegenerateField
