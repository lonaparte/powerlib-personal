import theorem.ParametricResonance.DutyCycleLevels
import theorem.ParametricResonance.CentreThreshold

/-! # The normalized duty-cycle tongue-centre criterion

For the damped oscillator `ẍ + 2cẋ + k(t)x = 0` whose stiffness is `ω₀²(1 + ε)` on the first
fraction `δ ∈ (0, 1)` of every pump period and `ω₀²(1 − ε')` on the rest
(`theorem/ParametricResonance/DutyCycle.lean`), in the zero-mean normalization
`δε = (1 − δ)ε'` and with the pump period re-centred at every depth on the exact centre of the
principal tongue, `ν₁δT + ν₂(1 − δ)T = π` (centre-following family,
`T = π/(ω₀(δν₁ + (1 − δ)ν₂))`), the exact criterion `DutyCycle.centre_threshold_iff` divided by
`ω₀²` is a function of `(ξ, ε)` alone, `c = ξω₀`:
`dutyGap δ ξ ε = (ε + ε') sin θ₁ − 2√(ν₁ν₂)(ν₁ + ν₂) sinh(cT/2)/ω₀²`,
`θ₁ = πδν₁/(δν₁ + (1 − δ)ν₂)`, `ν₁ = ω₀√(1 + ε − ξ²)`, `ν₂ = ω₀√(1 − ε' − ξ²)`
(`duty_centre_iff_gap`: Floquet instability iff `dutyGap > 0`, Schur stability iff `< 0`). At
`δ = 1/2` it is twice the symmetric-wave criterion `CentreThreshold.centreGap` (`dutyGap_half`).
The monotonicity of the criterion in the depth, and the threshold `ε_c(ξ; δ)` of
`DutyCycleLevels.dutyCentreThreshold` as the onset of instability, with closed-form constants, are
`theorem/ParametricResonance/DutyCycleThresholdExplicit.lean`.

Scope.
* The scalar oscillator in the state `(x, ẋ)` with the duty-`δ` square-wave stiffness
  (`DutyCycle.dutyMonodromy`, levels `ω₀²(1 + ε)` on `[nT, nT + δT)` and `ω₀²(1 − ε')` on the
  rest), constant damping `c = ξω₀`, `ω₀ > 0`, continuous time; zero mean `δε = (1 − δ)ε'`,
  `ε ≥ 0`, both levels oscillatory (`ν_i > 0`), the pump period at the exact centre
  `ν₁δT + ν₂(1 − δ)T = π`. Floquet instability: a multiplier of modulus `> 1`; stability:
  `LTI.SchurStable`.
* `dutyFreq₁`, `dutyFreq₂`, `dutyMean`, `dutyGap` are real-valued functions of `(δ, ξ, ε)`
  (normalized, independent of `ω₀`). `duty_centre_iff_gap` holds for every `ξ, ε ≥ 0` and
  `δ ∈ (0, 1)`.
* Generic mathematics; no model family.

Source: the exact duty-`δ` centre criterion `DutyCycle.centre_threshold_iff`
(`theorem/ParametricResonance/Meissner.lean`); the symmetric-wave criterion
`CentreThreshold.centreGap` (`theorem/ParametricResonance/CentreThreshold.lean`).

Results.
* `dutyFreq₁`, `dutyFreq₂`, `dutyMean`, `dutyGap` — the normalized centre quantities and the
  normalized criterion along the centre-following family.
* `duty_centre_iff_gap` — the duty-`δ` centre is Floquet unstable iff `0 < dutyGap δ ξ ε`, and
  (for `ξ > 0`) Schur stable iff `dutyGap δ ξ ε < 0`, for every `ω₀ > 0`.
* `dutyGap_half` — at `δ = 1/2`, `dutyGap (1/2) ξ ε = 2 · CentreThreshold.centreGap ξ ε`.
* `unit_iff_gap` — the instability set of `DutyCycleLevels.dutyCentreThreshold` (unit `ω₀`,
  centre-following period) is the positivity set of `dutyGap δ ξ`.

Corrections.
* The existential monotonicity and threshold statements formerly here
  (`hasDerivAt_dutyGap_pos`, `dutyGap_strictMonoOn`, `duty_unstable_iff_threshold`, by continuity
  of the derivative at `(0, 0)`) are removed: their explicit-constant forms
  `DutyCycleThresholdExplicit.hasDerivAt_dutyGap_ge`,
  `DutyCycleThresholdExplicit.dutyGap_strictMonoOn_explicit` and
  `DutyCycleThresholdExplicit.duty_unstable_iff_threshold_explicit` state more.
-/

noncomputable section
namespace powerlib.ParametricResonance.DutyCycleThreshold

open Set Filter Topology
open powerlib.ParametricResonance.DutyCycle (dutyMonodromy)
open powerlib.ParametricResonance.DutyCycleLevels (dutyCentreThreshold)

/-! ## The normalized centre criterion along the centre-following family -/

/-- `ν₁/ω₀` at the zero-mean duty-`δ` centre: `√(1 + ε − ξ²)` (level `ω₀²(1 + ε)`, damping
`c = ξω₀`). -/
def dutyFreq₁ (ξ ε : ℝ) : ℝ := √(1 + ε - ξ ^ 2)

/-- `ν₂/ω₀` at the zero-mean duty-`δ` centre: `√(1 − rε − ξ²)`, `r = δ/(1 − δ)` (level
`ω₀²(1 − ε')`, `ε' = rε`). -/
def dutyFreq₂ (δ ξ ε : ℝ) : ℝ := √(1 - δ / (1 - δ) * ε - ξ ^ 2)

/-- The duty-weighted mean frequency `(δν₁ + (1 − δ)ν₂)/ω₀`: the centre-following pump period is
`T = π/(ω₀ · dutyMean δ ξ ε)`. -/
def dutyMean (δ ξ ε : ℝ) : ℝ := δ * dutyFreq₁ ξ ε + (1 - δ) * dutyFreq₂ δ ξ ε

/-- The normalized duty-`δ` centre criterion: the two sides of `DutyCycle.centre_threshold_iff`
divided by `ω₀²`, in the zero-mean normalization `ε' = δε/(1 − δ)`, at the centre-following
period: `(ε + ε') sin θ₁ − 2√(ν₁ν₂)(ν₁ + ν₂) sinh(cT/2)/ω₀²` with `θ₁ = πδν₁/(δν₁ + (1 − δ)ν₂)`
and `cT/2 = πξ/(2 dutyMean)`. -/
def dutyGap (δ ξ ε : ℝ) : ℝ :=
  (ε + δ / (1 - δ) * ε) * Real.sin (Real.pi * δ * dutyFreq₁ ξ ε / dutyMean δ ξ ε) -
    2 * √(dutyFreq₁ ξ ε * dutyFreq₂ δ ξ ε) * (dutyFreq₁ ξ ε + dutyFreq₂ δ ξ ε) *
      Real.sinh (Real.pi * ξ / (2 * dutyMean δ ξ ε))

section Criterion

variable {δ : ℝ}

/-- **The criterion decides the duty-`δ` centre.** For `δ ∈ (0, 1)`, `ω₀ > 0`, damping `c = ξω₀`
with `ξ ≥ 0`, depth `ε ≥ 0` in the zero-mean normalization `δε = (1 − δ)ε'`, both levels
oscillatory (`ν₁² = ω₀²(1 + ε) − c²`, `ν₂² = ω₀²(1 − ε') − c²`, `ν_i > 0`) and the pump period at
the exact centre `ν₁δT + ν₂(1 − δ)T = π`: the duty-`δ` monodromy is Floquet unstable iff
`0 < dutyGap δ ξ ε`, and (for `ξ > 0`) Schur stable iff `dutyGap δ ξ ε < 0`, for every `ω₀`
(`DutyCycle.centre_threshold_iff` divided by `ω₀²`). -/
@[tmio T, powerlib_foundation] theorem duty_centre_iff_gap (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω₀ ξ ε ε' ν₁ ν₂ T : ℝ} (hω : 0 < ω₀) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε)
    (hmean : δ * ε = (1 - δ) * ε')
    (hν₁ : ν₁ ^ 2 = ω₀ ^ 2 * (1 + ε) - (ξ * ω₀) ^ 2)
    (hν₂ : ν₂ ^ 2 = ω₀ ^ 2 * (1 - ε') - (ξ * ω₀) ^ 2) (h₁ : 0 < ν₁) (h₂ : 0 < ν₂)
    (hθ : ν₁ * (δ * T) + ν₂ * ((1 - δ) * T) = Real.pi) :
    ((∃ μ ∈ spectrum ℂ ((dutyMonodromy (ξ * ω₀) (ω₀ ^ 2 * (1 + ε)) (ω₀ ^ 2 * (1 - ε')) δ
        T).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ↔ 0 < dutyGap δ ξ ε) ∧
      (0 < ξ → (LTI.SchurStable (dutyMonodromy (ξ * ω₀) (ω₀ ^ 2 * (1 + ε))
        (ω₀ ^ 2 * (1 - ε')) δ T) ↔ dutyGap δ ξ ε < 0)) := by
  have hπ := Real.pi_pos
  have h1δ : 0 < 1 - δ := by linarith
  have hε' : ε' = δ / (1 - δ) * ε := by field_simp; linarith
  set a := dutyFreq₁ ξ ε with hadef
  set b := dutyFreq₂ δ ξ ε with hbdef
  set m := dutyMean δ ξ ε with hmdef
  have ha : ν₁ = ω₀ * a := by
    rw [hadef, dutyFreq₁, ← Real.sqrt_sq h₁.le, hν₁, show ω₀ ^ 2 * (1 + ε) - (ξ * ω₀) ^ 2 =
      ω₀ ^ 2 * (1 + ε - ξ ^ 2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hω.le]
  have hb : ν₂ = ω₀ * b := by
    rw [hbdef, dutyFreq₂, ← Real.sqrt_sq h₂.le, hν₂, hε', show ω₀ ^ 2 * (1 - δ / (1 - δ) * ε) -
      (ξ * ω₀) ^ 2 = ω₀ ^ 2 * (1 - δ / (1 - δ) * ε - ξ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hω.le]
  have ha0 : 0 < a := by have := h₁; rw [ha] at this; exact pos_of_mul_pos_right this hω.le
  have hb0 : 0 < b := by have := h₂; rw [hb] at this; exact pos_of_mul_pos_right this hω.le
  have hm : m = δ * a + (1 - δ) * b := by rw [hmdef, dutyMean]
  have hm0 : 0 < m := by rw [hm]; positivity
  have hTm : T = Real.pi / (ω₀ * m) := by
    rw [eq_div_iff (by positivity), hm]
    rw [ha, hb] at hθ; linarith
  have hT : 0 < T := by rw [hTm]; positivity
  have hθ₁ : ν₁ * (δ * T) = Real.pi * δ * a / m := by rw [hTm, ha]; field_simp
  have hsin : 0 < Real.sin (Real.pi * δ * a / m) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hm0, hm]
    have : 0 < (1 - δ) * b := by positivity
    nlinarith
  have hcT : ξ * ω₀ * T / 2 = Real.pi * ξ / (2 * m) := by rw [hTm]; field_simp
  have hroot : √(ν₁ * ν₂) = ω₀ * √(a * b) := by
    rw [ha, hb, show ω₀ * a * (ω₀ * b) = ω₀ ^ 2 * (a * b) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hω.le]
  have hLe : 2 * √(ν₁ * ν₂) * (ν₁ + ν₂) * Real.sinh (ξ * ω₀ * T / 2) =
      ω₀ ^ 2 * (2 * √(a * b) * (a + b) * Real.sinh (Real.pi * ξ / (2 * m))) := by
    rw [hroot, hcT, ha, hb]; ring
  have hRe : (ε + ε') * ω₀ ^ 2 * |Real.sin (ν₁ * (δ * T))| =
      ω₀ ^ 2 * ((ε + δ / (1 - δ) * ε) * Real.sin (Real.pi * δ * a / m)) := by
    rw [hθ₁, abs_of_pos hsin, hε']; ring
  have hgap : dutyGap δ ξ ε = (ε + δ / (1 - δ) * ε) * Real.sin (Real.pi * δ * a / m) -
      2 * √(a * b) * (a + b) * Real.sinh (Real.pi * ξ / (2 * m)) := rfl
  have hεε : 0 ≤ ε + ε' := by rw [hε']; positivity
  have hω2 : 0 < ω₀ ^ 2 := by positivity
  obtain ⟨hU, hS⟩ := DutyCycle.centre_threshold_iff (c := ξ * ω₀) hν₁ hν₂ h₁ h₂ (by positivity)
    hT hεε hθ
  refine ⟨hU.trans ?_, fun hξ' => (hS (by positivity)).trans ?_⟩
  · rw [hLe, hRe, mul_lt_mul_iff_right₀ hω2, hgap, sub_pos]
  · rw [hLe, hRe, mul_lt_mul_iff_right₀ hω2, hgap, sub_neg]

/-- **At duty `1/2` the criterion is twice the symmetric one.** For `δ = 1/2` (then `ε' = ε`) and
both levels oscillatory, `dutyGap (1/2) ξ ε = 2 · CentreThreshold.centreGap ξ ε`: with
`ν₁, ν₂ = √(1 ± ε − ξ²)`, `sin(πν₁/(ν₁ + ν₂)) = cos(πε/(ν₁ + ν₂)²)` (because
`ν₁² − ν₂² = 2ε`), `CentreThreshold.centreProd ξ ε = ν₁ν₂` and
`CentreThreshold.centreSum ξ ε = ν₁ + ν₂`. -/
@[tmio T, powerlib_foundation] theorem dutyGap_half {ξ ε : ℝ} (hε : 0 ≤ ε) (h : ε + ξ ^ 2 < 1) :
    dutyGap (1 / 2) ξ ε = 2 * CentreThreshold.centreGap ξ ε := by
  have hπ := Real.pi_pos
  have hr : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hb : dutyFreq₂ (1 / 2) ξ ε = √(1 - ε - ξ ^ 2) := by rw [dutyFreq₂, hr, one_mul]
  set a := dutyFreq₁ ξ ε with hadef
  set b := √(1 - ε - ξ ^ 2) with hbdef
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 + ε - ξ ^ 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 - ε - ξ ^ 2 := Real.sq_sqrt (by linarith)
  have hq : CentreThreshold.centreProd ξ ε = a * b := by
    rw [CentreThreshold.centreProd, show (1 - ξ ^ 2) ^ 2 - ε ^ 2 = (a * b) ^ 2 by
      rw [mul_pow, ha2, hb2]; ring, Real.sqrt_sq (by positivity)]
  have hy : CentreThreshold.centreSum ξ ε = a + b := by
    rw [CentreThreshold.centreSum, hq, show 2 * (1 - ξ ^ 2 + a * b) = (a + b) ^ 2 by
      nlinarith [ha2, hb2], Real.sqrt_sq (by positivity)]
  have hm : dutyMean (1 / 2) ξ ε = (a + b) / 2 := by rw [dutyMean, hb]; ring
  have hsin : Real.sin (Real.pi * (1 / 2) * a / ((a + b) / 2)) =
      Real.cos (Real.pi * ε / (a + b) ^ 2) := by
    rw [← Real.cos_pi_div_two_sub, show Real.pi / 2 - Real.pi * (1 / 2) * a / ((a + b) / 2) =
      -(Real.pi * ε / (a + b) ^ 2) by
        field_simp
        linear_combination (-1 : ℝ) * ha2 + hb2, Real.cos_neg]
  rw [dutyGap, hm, hb, hr, CentreThreshold.centreGap, hq, hy, hsin,
    show Real.pi * ξ / (2 * ((a + b) / 2)) = Real.pi * ξ / (a + b) by field_simp]
  ring


/-- At unit `ω₀`, zero mean and the centre-following period, the instability set of
`DutyCycleLevels.dutyCentreThreshold` is the positivity set of the criterion. -/
@[tmio T, powerlib_foundation] theorem unit_iff_gap (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ ε : ℝ} (hξ : 0 ≤ ξ) (hε : 0 ≤ ε) (h1 : 0 < 1 + ε - ξ ^ 2)
    (h2 : 0 < 1 - δ / (1 - δ) * ε - ξ ^ 2) :
    (∃ μ ∈ spectrum ℂ ((dutyMonodromy ξ (1 + ε) (1 - δ / (1 - δ) * ε) δ
      (Real.pi / (δ * √(1 + ε - ξ ^ 2) + (1 - δ) * √(1 - δ / (1 - δ) * ε - ξ ^ 2)))).map
        (algebraMap ℝ ℂ)), 1 < ‖μ‖) ↔ 0 < dutyGap δ ξ ε := by
  have h1δ : 0 < 1 - δ := by linarith
  have hs1 := Real.sqrt_pos.mpr h1
  have hs2 := Real.sqrt_pos.mpr h2
  have hM : 0 < δ * √(1 + ε - ξ ^ 2) + (1 - δ) * √(1 - δ / (1 - δ) * ε - ξ ^ 2) := by
    positivity
  have h := (duty_centre_iff_gap hδ0 hδ1 (ω₀ := 1) (ε' := δ / (1 - δ) * ε)
    (ν₁ := √(1 + ε - ξ ^ 2)) (ν₂ := √(1 - δ / (1 - δ) * ε - ξ ^ 2))
    (T := Real.pi / (δ * √(1 + ε - ξ ^ 2) + (1 - δ) * √(1 - δ / (1 - δ) * ε - ξ ^ 2)))
    one_pos hξ hε (by field_simp) (by rw [Real.sq_sqrt h1.le]; ring)
    (by rw [Real.sq_sqrt h2.le]; ring) hs1 hs2 (by field_simp)).1
  simp only [mul_one, one_pow, one_mul] at h
  exact h

end Criterion

end powerlib.ParametricResonance.DutyCycleThreshold
