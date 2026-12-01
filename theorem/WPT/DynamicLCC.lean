import theorem.WPT.DynamicTrack
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

namespace powerlib.WPT.Dynamic

open Complex

@[tmio M, powerlib_domain] theorem lccTrack_outputPower (c : LCC) (M : ℝ → ℝ) {X₁ X₂ : ℝ}
    (ht : c.Tuned X₁ X₂) (hω : c.freq ≠ 0) (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0)
    (hR₂ : c.coils.secondary.R = 0) (x : ℝ) {V Iin I₁ I₂ Io VA VB : ℂ}
    (h : (trackLCC c M x).Solves V Iin I₁ I₂ Io VA VB) :
    c.load * normSq Io = c.load * (c.freq * M x) ^ 2 * normSq V / (X₁ * X₂) ^ 2 := by
  have hIo : Io = -(I * (c.freq * M x : ℝ) * V) / (X₁ * X₂ : ℝ) :=
    (trackLCC c M x).outputCurrent_eq ht hω hX₁ hX₂ hR₂ h
  rw [hIo, normSq_div, normSq_neg, normSq_mul, normSq_mul, normSq_I, normSq_ofReal,
    normSq_ofReal]
  ring

def lccPower (c : LCC) (M : ℝ → ℝ) (X₁ X₂ : ℝ) (V : ℂ) (x : ℝ) : ℝ :=
  c.load * (c.freq * M x) ^ 2 * normSq V / (X₁ * X₂) ^ 2

@[tmio M, powerlib_domain] theorem lccPower_eq (c : LCC) (M : ℝ → ℝ) (X₁ X₂ : ℝ) (V : ℂ)
    (x : ℝ) :
    lccPower c M X₁ X₂ V x = c.load * (c.freq * ‖V‖ / (X₁ * X₂)) ^ 2 * M x ^ 2 := by
  rw [lccPower, ← Complex.sq_norm]
  ring

@[tmio M, powerlib_domain] theorem lccPower_passEnergy (c : LCC) (M : ℝ → ℝ) (X₁ X₂ : ℝ)
    (V : ℂ) (a b : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ t in (0 : ℝ)..(b - a) / v, lccPower c M X₁ X₂ V (a + v * t) =
      c.load * (c.freq * ‖V‖ / (X₁ * X₂)) ^ 2 * (1 / v) * ∫ x in a..b, M x ^ 2 := by
  rw [intervalIntegral.integral_comp_add_mul _ hv.ne', mul_zero, add_zero,
    mul_div_cancel₀ _ hv.ne', add_sub_cancel]
  simp only [lccPower_eq]
  rw [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

end powerlib.WPT.Dynamic
