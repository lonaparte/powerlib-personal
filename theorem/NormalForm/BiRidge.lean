import theorem.NormalForm.LyapunovCoefficient

/-! # Locality of the Lyapunov-coefficient forms and a smooth reciprocal

The forms `B = D²f(x₀)`, `C = D³f(x₀)`, the complexified Jacobian, Kuznetsov's first Lyapunov
coefficient and the critical pairs of a field at a point depend only on the field near the
point. With a smooth reciprocal this lets the product laws `bilinC_biRidge`, `trilinC_biRidge`
for `x ↦ φ(ℓ x) ψ(m x) v` (`theorem/NormalForm/LyapunovCoefficient.lean`) give the forms of
fields with a nonlinearity such as `sin(δ − α)/V` that has the product form only near the point.

Scope.
* Generic foundation, independent of any model: arbitrary fields `f, g : ℝⁿ → ℝⁿ` equal near a
  point; a `C^∞` function of one real variable. No engineering import, no family.
* A field equal to `φ(ℓ x) ψ(m x) v` near `x₀` (for instance with `ψ(t) = 1/t` near
  `t = m x₀ ≠ 0`) has the forms of any `C³` extension (`bilinC_congr`, `trilinC_congr`).

Source: the locality of derivatives (Mathlib's `Filter.EventuallyEq.iteratedFDeriv`); the
complexified forms of Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5.

Results.
* `hess_congr`, `third_congr`, `bilinC_congr`, `trilinC_congr`, `jacobianC_congr`,
  `firstLyapunov_congr`, `isCriticalPair_congr`: the forms, the complexified Jacobian, Kuznetsov's
  coefficient and critical pairs at a point depend only on the field near it.
* `recipSmooth`: a `C^∞` function equal to `(1 + t)⁻¹` for `t > −1/4` (`recipSmooth_eq`,
  `contDiff_recipSmooth`), with its value and derivatives `1, −1, 2, −6` at `0`
  (`recipSmooth_derivs`, `hasDerivAt_recipSmooth_chain`): the reciprocal `1/V` near `V = 1` as an
  input of `bilinC_biRidge`, `trilinC_biRidge`.
-/

noncomputable section
namespace powerlib.NormalForm.LyapunovCoefficient
open Complex Matrix Set Filter
open scoped ContDiff
open powerlib.Dynamics (State)

variable {n : ℕ}

/-! ## Locality of the forms -/

section Congr

variable {f g : State n → State n} {x₀ : State n}

@[tmio T, powerlib_foundation] theorem jacobianC_congr (h : f =ᶠ[nhds x₀] g) :
    jacobianC f x₀ = jacobianC g x₀ := by
  rw [jacobianC, jacobianC, h.fderiv_eq]

@[tmio T, powerlib_foundation] theorem hess_congr (h : f =ᶠ[nhds x₀] g) (k i j : Fin n) :
    hess f x₀ k i j = hess g x₀ k i j := by
  rw [hess, hess, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

@[tmio T, powerlib_foundation] theorem third_congr (h : f =ᶠ[nhds x₀] g) (k i j l : Fin n) :
    third f x₀ k i j l = third g x₀ k i j l := by
  rw [third, third, (h.iteratedFDeriv ℝ 3).eq_of_nhds]

@[tmio T, powerlib_foundation] theorem bilinC_congr (h : f =ᶠ[nhds x₀] g) :
    bilinC f x₀ = bilinC g x₀ := by
  simp only [bilinC, hess_congr h]

@[tmio T, powerlib_foundation] theorem trilinC_congr (h : f =ᶠ[nhds x₀] g) :
    trilinC f x₀ = trilinC g x₀ := by
  simp only [trilinC, third_congr h]

@[tmio T, powerlib_foundation] theorem firstLyapunov_congr (h : f =ᶠ[nhds x₀] g) (ω₀ : ℝ)
    (q p : Fin n → ℂ) : firstLyapunov f x₀ ω₀ q p = firstLyapunov g x₀ ω₀ q p := by
  simp only [firstLyapunov, bilinC_congr h, trilinC_congr h, jacobianC_congr h]

@[tmio T, powerlib_foundation] theorem isCriticalPair_congr (h : f =ᶠ[nhds x₀] g) {ω₀ : ℝ}
    {q p : Fin n → ℂ} : IsCriticalPair f x₀ ω₀ q p ↔ IsCriticalPair g x₀ ω₀ q p := by
  constructor <;> rintro ⟨h0, hω, hr, hl, hn⟩
  · exact ⟨by rw [← h.eq_of_nhds]; exact h0, hω, by rw [← jacobianC_congr h]; exact hr,
      by rw [← jacobianC_congr h]; exact hl, hn⟩
  · exact ⟨by rw [h.eq_of_nhds]; exact h0, hω, by rw [jacobianC_congr h]; exact hr,
      by rw [jacobianC_congr h]; exact hl, hn⟩

end Congr

/-! ## A smooth reciprocal -/

/-- A `C^∞` function equal to `(1 + t)⁻¹` for `t > −1/4` (the denominator is glued to `1/2` by
`Real.smoothTransition`): the factor `1/V` near `V = 1` as a globally smooth function. -/
def recipSmooth (t : ℝ) : ℝ :=
  (1 / 2 + (t + 1 / 2) * Real.smoothTransition (4 * (t + 1 / 2)))⁻¹

@[tmio T, powerlib_foundation] private theorem recipSmooth_den_pos (t : ℝ) :
    0 < 1 / 2 + (t + 1 / 2) * Real.smoothTransition (4 * (t + 1 / 2)) := by
  rcases le_or_gt 0 (t + 1 / 2) with h | h
  · have := mul_nonneg h (Real.smoothTransition.nonneg (4 * (t + 1 / 2)))
    linarith
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num

@[tmio T, powerlib_foundation] theorem contDiff_recipSmooth : ContDiff ℝ ∞ recipSmooth := by
  unfold recipSmooth
  exact (contDiff_const.add ((contDiff_id.add contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_id.add contDiff_const))))).inv fun t => (recipSmooth_den_pos t).ne'

@[tmio T, powerlib_foundation] theorem recipSmooth_eq {t : ℝ} (ht : -1 / 4 < t) :
    recipSmooth t = (1 + t)⁻¹ := by
  rw [recipSmooth, Real.smoothTransition.one_of_one_le (by linarith)]
  ring_nf

@[tmio T, powerlib_foundation] private theorem hasDerivAt_mul_zpow_one_add (c : ℝ) (m : ℤ)
    {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun t => c * (1 + t) ^ m) (c * m * (1 + t) ^ (m - 1)) t := by
  have h := ((hasDerivAt_zpow m (1 + t) (Or.inl ht)).comp t
    ((hasDerivAt_id t).const_add 1)).const_mul c
  convert h using 1
  · rfl
  · ring

@[tmio T, powerlib_foundation] private theorem deriv_eventuallyEq_zpow {F : ℝ → ℝ} {c : ℝ} {m : ℤ}
    (h : F =ᶠ[nhds 0] fun t => c * (1 + t) ^ m) :
    deriv F =ᶠ[nhds 0] fun t => c * m * (1 + t) ^ (m - 1) := by
  refine h.deriv.trans ?_
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  exact (hasDerivAt_mul_zpow_one_add c m (by simp at ht; linarith)).deriv

/-- The value and the first three derivatives of `recipSmooth` at `0`: `1, −1, 2, −6`. -/
@[tmio T, powerlib_foundation] theorem recipSmooth_derivs :
    recipSmooth 0 = 1 ∧ deriv recipSmooth 0 = -1 ∧ deriv (deriv recipSmooth) 0 = 2 ∧
      deriv (deriv (deriv recipSmooth)) 0 = -6 := by
  have h0 : recipSmooth =ᶠ[nhds 0] fun t => (1 : ℝ) * (1 + t) ^ (-1 : ℤ) := by
    filter_upwards [Ioi_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)] with t ht
    rw [recipSmooth_eq ht, _root_.zpow_neg_one, one_mul]
  have h1 := deriv_eventuallyEq_zpow h0
  have h2 := deriv_eventuallyEq_zpow h1
  have h3 := deriv_eventuallyEq_zpow h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0.eq_of_nhds]; norm_num
  · rw [h1.eq_of_nhds]; norm_num
  · rw [h2.eq_of_nhds]; norm_num
  · rw [h3.eq_of_nhds]; norm_num

/-- The derivative chain of `recipSmooth`, everywhere. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_recipSmooth_chain :
    (∀ t, HasDerivAt recipSmooth (deriv recipSmooth t) t) ∧
      (∀ t, HasDerivAt (deriv recipSmooth) (deriv (deriv recipSmooth) t) t) ∧
      ∀ t, HasDerivAt (deriv (deriv recipSmooth)) (deriv (deriv (deriv recipSmooth)) t) t := by
  have h := contDiff_recipSmooth
  have d1 : ContDiff ℝ ∞ (deriv recipSmooth) := h.iterate_deriv 1
  have d2 : ContDiff ℝ ∞ (deriv (deriv recipSmooth)) := h.iterate_deriv 2
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (h.differentiable (by simp)).differentiableAt.hasDerivAt
  · exact (d1.differentiable (by simp)).differentiableAt.hasDerivAt
  · exact (d2.differentiable (by simp)).differentiableAt.hasDerivAt

end powerlib.NormalForm.LyapunovCoefficient
