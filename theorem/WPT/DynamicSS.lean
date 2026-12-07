import theorem.WPT.DynamicTrack

/-! # Quasi-static dynamic inductive power transfer: the series–series track

The SS layer of `theorem/WPT/Dynamic.lean` (see its header for the model boundary and the source).
On a series–series track with lossy windings whose coupling never exceeds `M̄` in magnitude, every
operating point with a nonzero primary current, at every position, runs at most at the maximum
efficiency `η_max` of the peak coupling `M̄`.

Model boundary. The tuned SS link `ssLink (trackCoils w M x) R_L ω` of
`theorem/WPT/Compensation.lean` at each position (quasi-static); positive winding resistances,
`ω ≠ 0`, `R_L ≥ 0`, operating points with nonzero primary current.

Source: in-motion inductive power transfer (Covic and Boys, *IEEE J. Emerg. Sel. Topics Power
Electron.* 1 (2013) 28–41); `ssLink_efficiency_le` and `Link.maxEfficiency_strictMono`.

Results.
* `ssTrack_efficiency_le` (with `|M x| ≤ M̄` for every `x`, every operating point with nonzero
  primary current at every position has efficiency at most `η_max` at `(ωM̄)²`).
-/

noncomputable section

namespace powerlib.WPT.Dynamic

open Complex

/-- The maximum efficiency is monotone in the squared mutual reactance `a = (ωM)²`. -/
@[tmio M, powerlib_domain] private theorem maxEfficiency_mono {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Link.maxEfficiency r₁ r₂ a ≤ Link.maxEfficiency r₁ r₂ b := by
  rcases hab.lt_or_eq with h | h
  · exact (Link.maxEfficiency_strictMono h₁ h₂ ha h).le
  · rw [h]

/-- On an SS track with lossy windings whose coupling never exceeds `M̄` in magnitude, every
operating point with a nonzero primary current, at every position `x`, runs at most at the maximum
efficiency `η_max` of the peak coupling `M̄`. -/
@[tmio M, powerlib_domain] theorem ssTrack_efficiency_le (w : Passive.Coupled) (M : ℝ → ℝ)
    {Mbar RL ω : ℝ} (hω : ω ≠ 0) (hR₁ : 0 < w.primary.R) (hR₂ : 0 < w.secondary.R)
    (hRL : 0 ≤ RL) (hM : ∀ x, |M x| ≤ Mbar) (x : ℝ) {V I₁ I₂ : ℂ}
    (h : (ssLink (trackCoils w M x) RL ω).Solves V I₁ I₂) (hI₁ : I₁ ≠ 0) :
    (ssLink (trackCoils w M x) RL ω).efficiency V I₁ I₂ ≤
      Link.maxEfficiency w.primary.R w.secondary.R ((ω * Mbar) ^ 2) := by
  have hsq : (ω * M x) ^ 2 ≤ (ω * Mbar) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (abs_le.mp (hM x)).1 (abs_le.mp (hM x)).2) (sq_nonneg ω)
  by_cases hMx : ω * M x = 0
  · -- no coupling at `x`: the secondary current and the efficiency vanish
    have hX := tuned_reactance w.secondary.R w.secondary.L hω
    rw [Link.solves_iff] at h
    have h2 := h.2
    simp only [ssLink, tunedCoils, trackCoils, Link.mutualReactance, Link.Z₂,
      Passive.SeriesRLC.impedance_jω, hX, hMx, ofReal_zero, zero_mul, zero_add, add_zero] at h2
    have hR : ((w.secondary.R + RL : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by linarith : w.secondary.R + RL ≠ 0)
    have hI₂ : I₂ = 0 := by
      refine (mul_eq_zero.mp (?_ : ((w.secondary.R + RL : ℝ) : ℂ) * I₂ = 0)).resolve_left hR
      push_cast
      linear_combination -h2
    rw [Link.efficiency, Link.outputPower, hI₂, map_zero, mul_zero, zero_div]
    unfold Link.maxEfficiency Link.optimalLoad
    positivity
  · exact (ssLink_efficiency_le (trackCoils w M x) hω hR₁ hR₂ hMx hRL h hI₁).trans
      (maxEfficiency_mono hR₁ hR₂ (sq_nonneg _) hsq)

end powerlib.WPT.Dynamic
