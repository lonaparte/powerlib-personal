import theorem.WPT.PTSymmetryBalance
import theorem.WPT.PTSymmetryCriterion

/-! # Parity–time symmetric power transfer: balanced gain and loss

The coil pair of an inductive link with a gain element (a negative resistance) in the primary that
exactly balances the loss of the secondary (its winding and the load): the parity–time (PT)
symmetric configuration of robust wireless power transfer. A free oscillation of the link is a
nonzero current pair solving its phasor equations without a source. In every such oscillation of
two coils with equal reactances the two currents have equal amplitude, so the gain element
delivers exactly the power the secondary dissipates and the load receives the fraction
`R_L/(R₂ + R_L)` of it — independent of the coupling and of the frequency. For two identical coils
tuned at `ω₀`, a free oscillation at a real frequency exists (the unbroken PT phase) **iff**
`γ² < 2` and `k² ≥ γ² − γ⁴/4`, with `γ = (R₂ + R_L)/(ω₀ L)` and `k = M/L`; the boundary is the
exceptional point. In normalized frequency its frequencies are the positive roots `u²` of the
quadratic of the zero-phase-angle frequencies of the series–series link
(`theorem/WPT/Bifurcation.lean`) with `x = γ²`.

The development is split into proof layers: the free oscillation
(`theorem/WPT/PTSymmetryModel.lean`), equal amplitudes and the transfer ratio
(`theorem/WPT/PTSymmetryBalance.lean`), the determinant and the positive-root criterion
(`theorem/WPT/PTSymmetryCriterion.lean`); this module imports them all and proves the unbroken
phase.

Model boundary.
* The coil pair `w : Passive.Coupled` (boundary of `theorem/Passive/Coupled.lean`), the secondary
  terminated by the load `R_L`, one real angular frequency `ω`, RMS phasors in sinusoidal steady
  state. Balanced gain and loss: the primary resistance is `R₁ = −(R₂ + R_L)`, a linear negative
  resistance (`PT` hypotheses `hPT`).
* The nonlinear saturable gain (amplifier or nonlinear resistor) that selects the oscillation and
  balances gain and loss in a physical system is not modelled here; the statements are about the
  balanced linear circuit and its free oscillations (its realization by a bridge switching in
  phase with its current is in `theorem/WPT/PTGain.lean`). No transients, stability of the
  oscillation, harmonics or source.
* Equal reactances `X₁(ω) = X₂(ω)` for the amplitude and efficiency statements; identical coils
  `L₁ = L₂ = L` tuned at `ω₀ > 0` (`tunedCoils`) for the existence statement.

Source: parity–time symmetric robust wireless power transfer with a saturable gain element
(Assawaworrarit, Yu and Fan, *Nature* 546 (2017) 387–390); the eigenvalue condition of a pair of
coupled resonators with balanced gain and loss; Mathlib `Matrix.exists_mulVec_eq_zero_iff` (a
nonzero solution exists iff the determinant vanishes).

Results.
* `theorem/WPT/PTSymmetryModel.lean`: `Oscillates` (the link `⟨w, R_L, ω⟩` of
  `theorem/WPT/Link.lean` solving its equations with zero source voltage), `loadedMatrix`
  (`Z(jω) + diag(0, R_L)`), `oscillates_iff_mulVec`, `exists_oscillation_iff_det` (a free
  oscillation exists iff `det = 0`).
* `theorem/WPT/PTSymmetryBalance.lean`: `normSq_eq` (balanced gain and loss, equal reactances,
  `ωM ≠ 0`: `|I₁|² = |I₂|²`), `gainPower_eq` (the gain power `(R₂ + R_L)|I₁|²` is the power
  dissipated in the secondary), `transferRatio_eq` (the load receives `R_L/(R₂ + R_L)` of the gain
  power, for every coupling and frequency).
* `theorem/WPT/PTSymmetryCriterion.lean`: `det_loadedMatrix` (balanced gain and loss, equal
  reactances: `det = (ωM)² − (R₂ + R_L)² − X²`), `exists_pos_root_iff` (the quadratic
  `(1 − c) w² − (2 − x) w + 1`, `0 < c < 1`, has a positive root iff `x < 2` and `x − x²/4 ≤ c`).
* This module: `exists_oscillation_iff` (the unbroken phase of identical tuned coils).
-/

noncomputable section

namespace powerlib.WPT.PT

open Complex Matrix

/-- The unbroken PT phase: two identical coils tuned at `ω₀ > 0` with balanced gain and loss have a
free oscillation at a real frequency **iff** `γ² < 2` and `γ² − γ⁴/4 ≤ k²`, with
`γ = (R₂ + R_L)/(ω₀ L)` and `k² = M²/L²`. -/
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
  -- the oscillation condition at a positive frequency, in the normalized frequency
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
