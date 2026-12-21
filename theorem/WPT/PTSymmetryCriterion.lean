import theorem.WPT.PTSymmetryModel

/-! # Parity–time symmetric power transfer: the determinant and its quadratic

The determinant of the loaded coil pair under balanced gain and loss, and the positive roots of
the quadratic that decides the unbroken phase.

Source: proof split of `theorem/WPT/PTSymmetry.lean` (see its header for the model boundary and
the literature).

Results
* `det_loadedMatrix` — balanced gain and loss, equal reactances: `det = (ωM)² − (R₂ + R_L)² − X²`.
* `exists_pos_root_iff` — the quadratic `(1 − c) w² − (2 − x) w + 1`, `0 < c < 1`, has a positive
  root iff `x < 2` and `x − x²/4 ≤ c`.

Scope.
* One part of `theorem/WPT/PTSymmetry.lean`; the model boundary is stated there.
-/

noncomputable section

namespace powerlib.WPT.PT

open Complex Matrix

/-- Balanced gain and loss with equal reactances: `det(Z(jω) + diag(0, R_L)) =
(ωM)² − (R₂ + R_L)² − X²`. -/
@[tmio M, powerlib_domain] theorem det_loadedMatrix {w : Passive.Coupled} {RL ω : ℝ}
    (hPT : w.primary.R = -(w.secondary.R + RL))
    (hX : w.primary.reactance ω = w.secondary.reactance ω) :
    (loadedMatrix w RL ω).det = (((ω * w.M) ^ 2 - (w.secondary.R + RL) ^ 2 -
      w.secondary.reactance ω ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [loadedMatrix, Passive.Coupled.impedanceMatrix, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Passive.SeriesRLC.impedance_jω, hPT, hX]
  push_cast
  linear_combination ((w.secondary.reactance ω : ℂ) ^ 2 - (w.M : ℂ) ^ 2 * (ω : ℂ) ^ 2) * I_sq

/-- The quadratic `(1 − c) w² − (2 − x) w + 1` with `0 < c < 1` has a positive root **iff**
`x < 2` and `x − x²/4 ≤ c` (by `exists_root_iff` for the converse). -/
@[tmio T, powerlib_foundation] theorem exists_pos_root_iff {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∃ v : ℝ, 0 < v ∧ (1 - c) * v ^ 2 - (2 - x) * v + 1 = 0) ↔ x < 2 ∧ x - x ^ 2 / 4 ≤ c := by
  constructor
  · rintro ⟨v, hv, hf⟩
    have ha : 0 < 1 - c := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg v, mul_pos ha (pow_pos hv 2)]
    · nlinarith [sq_nonneg (2 * (1 - c) * v - (2 - x))]
  · intro h
    obtain ⟨v, hv, -, hf⟩ := (exists_root_iff hc0 hc1).mpr h
    exact ⟨v, hv, hf⟩

end powerlib.WPT.PT
