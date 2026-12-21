import theorem.WPT.DynamicTrack
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Quasi-static dynamic inductive power transfer: the double-sided LCC track

The output power profile of a tuned double-sided LCC track with a lossless secondary winding and
its energy over a pass at constant speed.

Source: proof split of `theorem/WPT/Dynamic.lean` (see its header for the model boundary and the
literature); `LCC.outputCurrent_eq`.

Results
* `lccTrack_outputPower` — the output power at position `x` is `R_L (ωM(x))² |V|²/(X₁X₂)²`.
* `lccPower` — this power profile.
* `lccPower_eq` — `lccPower = R_L (ω|V|/(X₁X₂))² M(x)²`.
* `lccPower_passEnergy` — the time integral of `lccPower` over a pass along `[a, b]` at speed
  `v > 0` is `R_L (ω|V|/(X₁X₂))² (1/v) ∫_a^b M(x)² dx`.

Scope.
* One part of `theorem/WPT/Dynamic.lean`; the model boundary is stated there.
-/

noncomputable section

namespace powerlib.WPT.Dynamic

open Complex

/-- The power profile of the LCC track: the output power `R_L (ωM(x))² |V|²/(X₁X₂)²` at
position `x` (`lccTrack_outputPower`). -/
def lccPower (c : LCC) (M : ℝ → ℝ) (X₁ X₂ : ℝ) (V : ℂ) (x : ℝ) : ℝ :=
  c.load * (c.freq * M x) ^ 2 * normSq V / (X₁ * X₂) ^ 2

/-- On a tuned double-sided LCC track with a lossless secondary winding, the output power at
position `x` is the power profile `lccPower` at `x`: `R_L |I_o|² = R_L (ωM(x))² |V|²/(X₁X₂)²`. -/
@[tmio M, powerlib_domain] theorem lccTrack_outputPower (c : LCC) (M : ℝ → ℝ) {X₁ X₂ : ℝ}
    (ht : c.Tuned X₁ X₂) (hω : c.freq ≠ 0) (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0)
    (hR₂ : c.coils.secondary.R = 0) (x : ℝ) {V Iin I₁ I₂ Io VA VB : ℂ}
    (h : (trackLCC c M x).Solves V Iin I₁ I₂ Io VA VB) :
    c.load * normSq Io = lccPower c M X₁ X₂ V x := by
  have hIo : Io = -(I * (c.freq * M x : ℝ) * V) / (X₁ * X₂ : ℝ) :=
    (trackLCC c M x).outputCurrent_eq ht hω hX₁ hX₂ hR₂ h
  rw [lccPower, hIo, normSq_div, normSq_neg, normSq_mul, normSq_mul, normSq_I, normSq_ofReal,
    normSq_ofReal]
  ring

/-- The LCC power profile is `R_L (ω|V|/(X₁X₂))² M(x)²`: proportional to `M(x)²`, with a factor
that does not depend on the position. -/
@[tmio M, powerlib_domain] theorem lccPower_eq (c : LCC) (M : ℝ → ℝ) (X₁ X₂ : ℝ) (V : ℂ)
    (x : ℝ) :
    lccPower c M X₁ X₂ V x = c.load * (c.freq * ‖V‖ / (X₁ * X₂)) ^ 2 * M x ^ 2 := by
  rw [lccPower, ← Complex.sq_norm]
  ring

/-- The energy of a pass over `[a, b]` at constant speed `v > 0`: the time integral of the LCC
power profile along the position `a + v t` is `R_L (ω|V|/(X₁X₂))² (1/v) ∫_a^b M(x)² dx`. -/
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
