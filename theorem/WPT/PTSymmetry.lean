import theorem.WPT.PTSymmetryBalance
import theorem.WPT.PTSymmetryCriterion

noncomputable section

namespace powerlib.WPT.PT

open Complex Matrix

@[tmio M, powerlib_domain] theorem exists_oscillation_iff (w : Passive.Coupled) {RL ω₀ : ℝ}
    (hω₀ : 0 < ω₀) (hL : 0 < w.primary.L) (hLL : w.secondary.L = w.primary.L)
    (hPT : w.primary.R = -(w.secondary.R + RL)) (hM : w.M ≠ 0)
    (hk : w.M ^ 2 < w.primary.L ^ 2) :
    (∃ ω, 0 < ω ∧ ∃ I₁ I₂ : ℂ, (I₁ ≠ 0 ∨ I₂ ≠ 0) ∧ Oscillates (tunedCoils w ω₀) RL ω I₁ I₂) ↔
      ((w.secondary.R + RL) / (ω₀ * w.primary.L)) ^ 2 < 2 ∧
        ((w.secondary.R + RL) / (ω₀ * w.primary.L)) ^ 2 -
            (((w.secondary.R + RL) / (ω₀ * w.primary.L)) ^ 2) ^ 2 / 4 ≤
          w.M ^ 2 / w.primary.L ^ 2 := by
  have hL2 : 0 < w.primary.L ^ 2 := by positivity
  have hc0 : 0 < w.M ^ 2 / w.primary.L ^ 2 := div_pos (by positivity) hL2
  have hc1 : w.M ^ 2 / w.primary.L ^ 2 < 1 := (div_lt_one hL2).mpr hk
  rw [← exists_pos_root_iff hc0 hc1]
  have hosc : ∀ ω, 0 < ω → ((∃ I₁ I₂ : ℂ, (I₁ ≠ 0 ∨ I₂ ≠ 0) ∧
      Oscillates (tunedCoils w ω₀) RL ω I₁ I₂) ↔
      (1 - w.M ^ 2 / w.primary.L ^ 2) * ((ω / ω₀) ^ 2) ^ 2 -
        (2 - ((w.secondary.R + RL) / (ω₀ * w.primary.L)) ^ 2) * (ω / ω₀) ^ 2 + 1 = 0) := by
    intro ω hω
    have hX : (tunedCoils w ω₀).primary.reactance ω = (tunedCoils w ω₀).secondary.reactance ω := by
      simp [tunedCoils, tunedElastance, Passive.SeriesRLC.reactance, hLL]
    have hX2 : (tunedCoils w ω₀).secondary.reactance ω =
        w.primary.L * (ω ^ 2 - ω₀ ^ 2) / ω := by
      simp only [tunedCoils, tunedElastance, Passive.SeriesRLC.reactance, hLL]
      field_simp
    rw [exists_oscillation_iff_det, det_loadedMatrix (w := tunedCoils w ω₀) hPT hX, hX2,
      Complex.ofReal_eq_zero]
    have hfac : (ω * w.M) ^ 2 - ((tunedCoils w ω₀).secondary.R + RL) ^ 2 -
        (w.primary.L * (ω ^ 2 - ω₀ ^ 2) / ω) ^ 2 =
        -(w.primary.L ^ 2 * ω₀ ^ 4 / ω ^ 2) *
          ((1 - w.M ^ 2 / w.primary.L ^ 2) * ((ω / ω₀) ^ 2) ^ 2 -
            (2 - ((w.secondary.R + RL) / (ω₀ * w.primary.L)) ^ 2) * (ω / ω₀) ^ 2 + 1) := by
      simp only [tunedCoils, tunedElastance]
      field_simp
      ring
    have hK : -(w.primary.L ^ 2 * ω₀ ^ 4 / ω ^ 2) ≠ 0 := by
      have : 0 < w.primary.L ^ 2 * ω₀ ^ 4 / ω ^ 2 := by positivity
      linarith
    have hM' : (tunedCoils w ω₀).M = w.M := rfl
    rw [hM', hfac, mul_eq_zero, or_iff_right hK]
  constructor
  · rintro ⟨ω, hω, hex⟩
    exact ⟨(ω / ω₀) ^ 2, by positivity, (hosc ω hω).mp hex⟩
  · rintro ⟨v, hv, hf⟩
    have hω : 0 < Real.sqrt v * ω₀ := by positivity
    refine ⟨Real.sqrt v * ω₀, hω, (hosc _ hω).mpr ?_⟩
    rw [mul_div_assoc, div_self hω₀.ne', mul_one, Real.sq_sqrt hv.le]
    exact hf

end powerlib.WPT.PT
