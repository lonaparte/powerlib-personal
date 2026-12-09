import theorem.Periodic.PoincareMapJetFifth
import theorem.Periodic.AndronovWittDegenerateField

/-! # The degenerate flip of a periodic orbit with the Poincaré-map coefficients in closed form

`theorem/Periodic/AndronovWittDegenerateField.lean` decides a periodic orbit at a degenerate flip
(`c₂² + c₃ = 0`, the sign of `c₅ + 3c₂c₄ − 2c₂⁴`) from the coefficients `Π₂, …, Π₅` of the
Poincaré map, taken as `PoincareMapJet.poincareJet` (`P₂ = bilin Π₂`, `Pⱼ = Πⱼ`). The quantities
it reads, `n₃ = P₃(v³) + P₂(v, k₂) + P₂(k₂, v)`, `n₄`, `n₅` of
`theorem/Map/DegenerateFlipCoefficients.lean`, involve `P₃`, `P₄`, `P₅` only through their
diagonals and the derivatives of their diagonals `Pⱼ'(a) b = d/ds Pⱼ((a + s b)ʲ)|_{s=0}`
(`linearDeriv_diag_congr`, `curveCoeff₃_congr_diag`, `curveCoeff₄_congr_diag`,
`curveCoeff₅_congr_diag`), and the diagonals are in closed form: `Π₂` on every pair and `Π₃` on the
diagonal (`PoincareMapJetClosedForm.poincareJet_two`, `poincareJet_three`), `Π₄`, `Π₅` on the
diagonal (`PoincareMapJetFourth.poincareJet_four`, `PoincareMapJetFifth.poincareJet_five`), all
instances of the recursion `PoincareMapJetRecursion.poincareJet_diag`. Hence the verdict holds
with `P₂` the closed form of `Π₂` and `P₃`, `P₄`, `P₅` any continuous multilinear maps whose
diagonals are the closed forms (for instance their polarizations):
`orbit_stable_of_degenerateFlip_closedForm`, `orbit_unstable_of_degenerateFlip_closedForm`.

Scope.
* The setting of `AndronovWittDegenerateField.orbit_stable_of_degenerateFlip_field`: `ẋ = f(x)` on
  `ℝ^{Fin n}`, `f` of class `C⁶` and globally `K`-Lipschitz, `x_*` a nonconstant `T`-periodic
  orbit, the spectral and homological hypotheses at `Mm = sectionMatrix M f(p)`; only the
  coefficient hypotheses change.
* The congruences of `n₃`, `n₄`, `n₅` hold on any real normed space.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 and §9.5; the
hypotheses `Pⱼ = poincareJet f x_* T j` of `theorem/Periodic/AndronovWittDegenerateField.lean`,
discharged by the closed forms; `ContinuousMultilinearMap.hasFDerivAt` (Mathlib, the derivative
of a multilinear map is `linearDeriv`).

Results.
* `linearDeriv_diag_congr`, `curveCoeff₃_congr_diag`, `curveCoeff₄_congr_diag`,
  `curveCoeff₅_congr_diag` — the coefficients read the diagonals only.
* **`orbit_stable_of_degenerateFlip_closedForm`**,
  **`orbit_unstable_of_degenerateFlip_closedForm`**.

Corrections.
None: an extension (the degenerate flip with the coefficients in closed form).

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a periodic orbit).
-/

noncomputable section
namespace powerlib.Periodic.DegenerateFlipClosedForm

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection PoincareMapJet PoincareMapJetClosedForm
  PoincareMapJetFourth PoincareMapJetFifth DegenerateFlipOrbit FlipReduction
  AndronovWittDegenerateField
open PeriodMapJet (bilin bilin_apply bilin_diag)

/-! ## Polarization: the coefficients read the diagonals only -/

section Diagonal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The derivative of a diagonal reads the diagonal.** If two continuous multilinear maps on
`Fin j` agree on the diagonal, so do their derivatives along the diagonal:
`P'(a) b = d/ds P((a + s b)^j)|_{s=0}` (Mathlib `ContinuousMultilinearMap.hasFDerivAt`). -/
@[tmio T, powerlib_foundation] theorem linearDeriv_diag_congr {j : ℕ}
    {P P' : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F}
    (h : ∀ e, P (fun _ => e) = P' (fun _ => e)) (a b : E) :
    P.linearDeriv (fun _ => a) (fun _ => b) = P'.linearDeriv (fun _ => a) (fun _ => b) := by
  have hc : HasDerivAt (fun s : ℝ => fun _ : Fin j => a + s • b) (fun _ => b) 0 :=
    hasDerivAt_pi.2 fun _ => by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h1 := (P.hasFDerivAt (fun _ => a + (0 : ℝ) • b)).comp_hasDerivAt (0 : ℝ) hc
  have h2 := (P'.hasFDerivAt (fun _ => a + (0 : ℝ) • b)).comp_hasDerivAt (0 : ℝ) hc
  have heq : (P ∘ fun s : ℝ => fun _ : Fin j => a + s • b) =
      P' ∘ fun s : ℝ => fun _ : Fin j => a + s • b := funext fun s => h _
  rw [heq] at h1
  simpa using h1.unique h2

/-- `n₃` reads `P₃` on the diagonal only. -/
@[tmio T, powerlib_foundation] theorem curveCoeff₃_congr_diag (P₂ : E →L[ℝ] E →L[ℝ] E)
    {P₃ P₃' : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E}
    (h₃ : ∀ e, P₃ (fun _ => e) = P₃' (fun _ => e)) (v k₂ : E) :
    curveCoeff₃ P₂ P₃ v k₂ = curveCoeff₃ P₂ P₃' v k₂ := by
  rw [curveCoeff₃, curveCoeff₃, h₃]

/-- `n₄` reads `P₃`, `P₄` on the diagonal only. -/
@[tmio T, powerlib_foundation] theorem curveCoeff₄_congr_diag (P₂ : E →L[ℝ] E →L[ℝ] E)
    {P₃ P₃' : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E}
    {P₄ P₄' : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) E}
    (h₃ : ∀ e, P₃ (fun _ => e) = P₃' (fun _ => e))
    (h₄ : ∀ e, P₄ (fun _ => e) = P₄' (fun _ => e)) (v k₂ k₃ : E) :
    curveCoeff₄ P₂ P₃ P₄ v k₂ k₃ = curveCoeff₄ P₂ P₃' P₄' v k₂ k₃ := by
  rw [curveCoeff₄, curveCoeff₄, h₄, linearDeriv_diag_congr h₃]

/-- `n₅` reads `P₃`, `P₄`, `P₅` on the diagonal only. -/
@[tmio T, powerlib_foundation] theorem curveCoeff₅_congr_diag (P₂ : E →L[ℝ] E →L[ℝ] E)
    {P₃ P₃' : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E}
    {P₄ P₄' : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) E}
    {P₅ P₅' : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => E) E}
    (h₃ : ∀ e, P₃ (fun _ => e) = P₃' (fun _ => e))
    (h₄ : ∀ e, P₄ (fun _ => e) = P₄' (fun _ => e))
    (h₅ : ∀ e, P₅ (fun _ => e) = P₅' (fun _ => e)) (v k₂ k₃ k₄ : E) :
    curveCoeff₅ P₂ P₃ P₄ P₅ v k₂ k₃ k₄ = curveCoeff₅ P₂ P₃' P₄' P₅' v k₂ k₃ k₄ := by
  rw [curveCoeff₅, curveCoeff₅, h₅, linearDeriv_diag_congr h₄, linearDeriv_diag_congr h₃,
    linearDeriv_diag_congr h₃]

end Diagonal

/-! ## The degenerate flip with the coefficients in closed form -/

section Orbit

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-- The hypotheses `P₂ = bilin Π₂` and `Pⱼ = Πⱼ` on the diagonal, from the closed forms. -/
@[tmio T, powerlib_foundation] private theorem closedForm_eq (hf : ContDiff ℝ 6 f)
    (xs : ℝ → Fin n → ℝ) (T : ℝ)
    {P₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {P₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) (Fin n → ℝ)}
    {P₄ : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin n → ℝ) (Fin n → ℝ)}
    {P₅ : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => Fin n → ℝ) (Fin n → ℝ)}
    (hP₂ : ∀ a b, P₂ a b = quadPart f xs T a b -
      ((f (xs 0) ⬝ᵥ quadPart f xs T a b) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₃ : ∀ e, P₃ (fun _ => e) = cubicPart f xs T e -
      ((f (xs 0) ⬝ᵥ cubicPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₄ : ∀ e, P₄ (fun _ => e) = quarticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quarticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₅ : ∀ e, P₅ (fun _ => e) = quinticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quinticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0)) :
    P₂ = bilin (poincareJet f xs T 2) ∧
      (∀ e, P₃ (fun _ => e) = poincareJet f xs T 3 (fun _ => e)) ∧
      (∀ e, P₄ (fun _ => e) = poincareJet f xs T 4 (fun _ => e)) ∧
      ∀ e, P₅ (fun _ => e) = poincareJet f xs T 5 (fun _ => e) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  refine ⟨ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_, fun e => ?_,
    fun e => ?_, fun e => ?_⟩
  · rw [bilin_apply, poincareJet_two, hP₂]
  · rw [poincareJet_three hf2, hP₃]
  · rw [poincareJet_four, hP₄]
  · rw [poincareJet_five, hP₅]

/-- **Degenerate flip with the coefficients in closed form, stable side.**
`AndronovWittDegenerateField.orbit_stable_of_degenerateFlip_field` with `P₂` the closed form of
`Π₂` on every pair (`PoincareMapJetClosedForm.poincareJet_two`) and `P₃`, `P₄`, `P₅` any continuous
multilinear maps whose diagonals are the closed forms of `Π₃`, `Π₄`, `Π₅`
(`PoincareMapJetClosedForm.poincareJet_three`, `PoincareMapJetFourth.poincareJet_four`,
`PoincareMapJetFifth.poincareJet_five`): `n₃`, `n₄`, `n₅` read the diagonals only
(`curveCoeff₅_congr_diag`). -/
@[tmio T, powerlib_foundation] theorem orbit_stable_of_degenerateFlip_closedForm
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
    (hP₂ : ∀ a b, P₂ a b = quadPart f xs T a b -
      ((f (xs 0) ⬝ᵥ quadPart f xs T a b) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₃ : ∀ e, P₃ (fun _ => e) = cubicPart f xs T e -
      ((f (xs 0) ⬝ᵥ cubicPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₄ : ∀ e, P₄ (fun _ => e) = quarticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quarticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₅ : ∀ e, P₅ (fun _ => e) = quinticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quinticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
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
  obtain ⟨e₂, e₃, e₄, e₅⟩ := closedForm_eq hf xs T hP₂ hP₃ hP₄ hP₅
  rw [curveCoeff₃_congr_diag P₂ e₃] at hk₃ hk₄ hdeg
  rw [curveCoeff₄_congr_diag P₂ e₃ e₄] at hk₄ hκ
  rw [curveCoeff₅_congr_diag P₂ e₃ e₄ e₅] at hκ
  exact orbit_stable_of_degenerateFlip_field hf hfK hxs hT hper hne hv hw hwv hS e₂ rfl rfl rfl
    hk₂ hk₃ hwk₃ hk₄ hdeg hκ

/-- **Degenerate flip with the coefficients in closed form, unstable side.** Under the
hypotheses of `orbit_stable_of_degenerateFlip_closedForm`, `c₂² + c₃ = 0` and
`c₅ + 3c₂c₄ − 2c₂⁴ < 0` make the orbit orbitally unstable
(`AndronovWittDegenerateField.orbit_unstable_of_degenerateFlip_field`). -/
@[tmio T, powerlib_foundation] theorem orbit_unstable_of_degenerateFlip_closedForm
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
    (hP₂ : ∀ a b, P₂ a b = quadPart f xs T a b -
      ((f (xs 0) ⬝ᵥ quadPart f xs T a b) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₃ : ∀ e, P₃ (fun _ => e) = cubicPart f xs T e -
      ((f (xs 0) ⬝ᵥ cubicPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₄ : ∀ e, P₄ (fun _ => e) = quarticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quarticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
    (hP₅ : ∀ e, P₅ (fun _ => e) = quinticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quinticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0))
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
  obtain ⟨e₂, e₃, e₄, e₅⟩ := closedForm_eq hf xs T hP₂ hP₃ hP₄ hP₅
  rw [curveCoeff₃_congr_diag P₂ e₃] at hk₃ hk₄ hdeg
  rw [curveCoeff₄_congr_diag P₂ e₃ e₄] at hk₄ hκ
  rw [curveCoeff₅_congr_diag P₂ e₃ e₄ e₅] at hκ
  exact orbit_unstable_of_degenerateFlip_field hf hfK hxs hT hper hne hv hw hwv hS e₂ rfl rfl
    rfl hk₂ hk₃ hwk₃ hk₄ hdeg hκ

end Orbit

end powerlib.Periodic.DegenerateFlipClosedForm
