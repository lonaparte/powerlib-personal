import theorem.WPT.PTSymmetryModel

/-! # Parity–time symmetric power transfer: equal amplitudes and the transfer ratio

The balance layer of `theorem/WPT/PTSymmetry.lean` (see its header for the model boundary and the
source). With balanced gain and loss `R₁ = −(R₂ + R_L)` and equal reactances `X₁(ω) = X₂(ω)`,
every free oscillation (`Oscillates`, `theorem/WPT/PTSymmetryModel.lean`) with `ωM ≠ 0` has two
currents of equal amplitude, so the gain element delivers exactly the power the secondary
dissipates and the load receives the fraction `R_L/(R₂ + R_L)` of it — independent of the
coupling and of the frequency.

Model boundary. That of `theorem/WPT/PTSymmetry.lean`: the balanced linear circuit (`hPT`), equal
reactances (`hX`), `ωM ≠ 0`; the saturable gain element is not modelled.

Source: parity–time symmetric robust wireless power transfer (Assawaworrarit, Yu and Fan,
*Nature* 546 (2017) 387–390).

Results.
* `normSq_eq` (balanced gain and loss, equal reactances, `ωM ≠ 0`: `|I₁|² = |I₂|²`),
  `gainPower_eq` (the gain power `(R₂ + R_L)|I₁|²` is the power dissipated in the secondary),
  `transferRatio_eq` (the load receives `R_L/(R₂ + R_L)` of the gain power, for every coupling and
  frequency).
-/

noncomputable section

namespace powerlib.WPT.PT

open Complex

/-- Balanced gain and loss with equal reactances: in every free oscillation the two currents have
equal amplitude, `|I₁|² = |I₂|²` (`ωM ≠ 0`). -/
@[tmio M, powerlib_domain] theorem normSq_eq {w : Passive.Coupled} {RL ω : ℝ} {I₁ I₂ : ℂ}
    (hPT : w.primary.R = -(w.secondary.R + RL))
    (hX : w.primary.reactance ω = w.secondary.reactance ω) (hm : ω * w.M ≠ 0)
    (h : Oscillates w RL ω I₁ I₂) : normSq I₁ = normSq I₂ := by
  rw [Oscillates, Link.solves_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Link.Z₁, Link.Z₂, Link.mutualReactance, Passive.SeriesRLC.impedance_jω, hPT, hX]
    at h1 h2
  have e1 : (((-(w.secondary.R + RL) : ℝ) : ℂ) + (w.secondary.reactance ω : ℂ) * I) * I₁ =
      -(((ω * w.M : ℝ) : ℂ) * I₂ * I) := by
    linear_combination -h1
  have e2 : (((w.secondary.R + RL : ℝ) : ℂ) + (w.secondary.reactance ω : ℂ) * I) * I₂ =
      -(((ω * w.M : ℝ) : ℂ) * I₁ * I) := by
    push_cast at h2 ⊢
    linear_combination -h2
  have n1 := congrArg normSq e1
  have n2 := congrArg normSq e2
  simp only [normSq_mul, normSq_add_mul_I, normSq_neg, normSq_ofReal, normSq_I, mul_one] at n1 n2
  have hm2 : 0 < (ω * w.M) * (ω * w.M) := mul_self_pos.mpr hm
  have key : ((w.secondary.R + RL) ^ 2 + w.secondary.reactance ω ^ 2 + (ω * w.M) * (ω * w.M)) *
      (normSq I₁ - normSq I₂) = 0 := by
    linear_combination n1 - n2
  have hpos : 0 < (w.secondary.R + RL) ^ 2 + w.secondary.reactance ω ^ 2 +
      (ω * w.M) * (ω * w.M) := by positivity
  linarith [(mul_eq_zero.mp key).resolve_left hpos.ne']

/-- The gain element supplies exactly the power the secondary dissipates:
`−R₁ |I₁|² = (R₂ + R_L) |I₂|²`. -/
@[tmio M, powerlib_domain] theorem gainPower_eq {w : Passive.Coupled} {RL ω : ℝ} {I₁ I₂ : ℂ}
    (hPT : w.primary.R = -(w.secondary.R + RL))
    (hX : w.primary.reactance ω = w.secondary.reactance ω) (hm : ω * w.M ≠ 0)
    (h : Oscillates w RL ω I₁ I₂) :
    -w.primary.R * normSq I₁ = (w.secondary.R + RL) * normSq I₂ := by
  rw [hPT, neg_neg, normSq_eq hPT hX hm h]

/-- The load receives the fraction `R_L/(R₂ + R_L)` of the gain power, for every coupling and every
frequency of oscillation (`I₂ ≠ 0`). -/
@[tmio M, powerlib_domain] theorem transferRatio_eq {w : Passive.Coupled} {RL ω : ℝ} {I₁ I₂ : ℂ}
    (hPT : w.primary.R = -(w.secondary.R + RL))
    (hX : w.primary.reactance ω = w.secondary.reactance ω) (hm : ω * w.M ≠ 0)
    (h : Oscillates w RL ω I₁ I₂) (hI₂ : I₂ ≠ 0) :
    RL * normSq I₂ / (-w.primary.R * normSq I₁) = RL / (w.secondary.R + RL) := by
  rw [hPT, neg_neg, normSq_eq hPT hX hm h,
    mul_div_mul_right _ _ (normSq_pos.mpr hI₂).ne']

end powerlib.WPT.PT
