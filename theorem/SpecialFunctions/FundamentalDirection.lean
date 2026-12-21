import theorem.Attributes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The fundamental of a bounded periodic signal: the direction of a planar vector

The trigonometric step of the `4/π` law of `theorem/SpecialFunctions/Fundamental.lean`: the length
`√(a² + b²)` of a planar vector is its projection `a cos θ + b sin θ` on some direction `θ`.

Source: proof split of `theorem/SpecialFunctions/Fundamental.lean` (see its header for the `4/π`
law and its source); the proof uses Mathlib's `Real.surjOn_cos`.

Results
* `exists_sqrt_eq_mul_cos_add_mul_sin` — for all real `a, b` there is `θ` with
  `√(a² + b²) = a cos θ + b sin θ`.

Scope.
* Generic real analysis; no model family.
-/

noncomputable section

namespace powerlib.SpecialFunctions

open Real Set

@[tmio T, powerlib_foundation] theorem exists_sqrt_eq_mul_cos_add_mul_sin (a b : ℝ) :
    ∃ θ : ℝ, sqrt (a ^ 2 + b ^ 2) = a * cos θ + b * sin θ := by
  let r := sqrt (a ^ 2 + b ^ 2)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  by_cases hr : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, by simp [ha, hb]⟩
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have har : |a| ≤ r := by
      nlinarith [sq_nonneg b, sq_abs a]
    have hq : a / r ∈ Icc (-1 : ℝ) 1 := by
      have ha_bounds := abs_le.mp har
      exact ⟨(le_div_iff₀ hrp).2 (by nlinarith [ha_bounds.1]),
        (div_le_one hrp).2 ha_bounds.2⟩
    rcases Real.surjOn_cos hq with ⟨θ, hθ, hcos⟩
    have hrcos : r * cos θ = a := by
      rw [hcos]
      field_simp
    have hrcos_sq : (r * cos θ) ^ 2 = a ^ 2 := congrArg (fun x : ℝ => x ^ 2) hrcos
    have hrsin_sq : (r * sin θ) ^ 2 = b ^ 2 := by
      calc
        (r * sin θ) ^ 2 = r ^ 2 * sin θ ^ 2 := by ring
        _ = r ^ 2 * (1 - cos θ ^ 2) := by rw [sin_sq]
        _ = r ^ 2 - (r * cos θ) ^ 2 := by ring
        _ = b ^ 2 := by rw [hrcos_sq, hr2]; ring
    have hrsin_nonneg : 0 ≤ r * sin θ :=
      mul_nonneg hr0 (sin_nonneg_of_mem_Icc hθ)
    by_cases hb : 0 ≤ b
    · have hrsin : r * sin θ = b := by nlinarith
      refine ⟨θ, ?_⟩
      change r = _
      rw [← hrcos, ← hrsin]
      nlinarith [cos_sq_add_sin_sq θ]
    · have hrsin : r * sin θ = -b := by nlinarith
      refine ⟨-θ, ?_⟩
      change r = _
      rw [cos_neg, sin_neg, ← hrcos]
      have hneg : r * -sin θ = b := by nlinarith
      rw [← hneg]
      nlinarith [cos_sq_add_sin_sq θ]

end powerlib.SpecialFunctions

