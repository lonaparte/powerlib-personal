import theorem.ParametricResonance.UniversalThresholdPiecewise

/-! # Square waves of general duty ratio: solutions, levels and the averaging transfer

The damped oscillator `ẍ + 2cẋ + k(t)x = 0` whose stiffness is `ω₀²(1 + ε)` on the first fraction
`δ ∈ (0, 1)` of every pump period `T` and `ω₀²(1 − ε')` on the rest generalizes the Meissner
equation (`δ = 1/2`, `ε' = ε`). Its parts are stated where the symmetric wave needs them:
* the exact two-level monodromy, `M = e^{−cT} S R(ν₂, θ₂) R(ν₁, θ₁) S⁻¹`, its boundary
  `|τ| = 2 cosh(cT)` and the tongue-centre criterion (`dutyMonodromy`, `dutyTrace`, `floquet_iff`,
  `pm_one_mem_spectrum_iff`, `dutyTrace_centre`, `centre_floquet_iff`, `centre_threshold_iff`),
  in `theorem/ParametricResonance/Meissner.lean` (namespace `DutyCycle`);
* the wave `SquareWave.dutyWave`, its averaged (L2) model and threshold
  (`SquareWave.averagedMatrix_dutyWave`, `SquareWave.duty_averaged_threshold`,
  `SquareWave.duty_averaged_centre_threshold`: only the mean `δε − (1 − δ)ε'` and the fundamental
  `m₁ = (2/π)|sin(πδ)||ε + ε'|` enter, threshold `|ε + ε'||sin(πδ)| = 2πξ` at the zero-mean 2:1
  resonance), the exact cone `SquareWave.duty_centre_threshold_ratio`
  (`(ε + ε') sin(πδ) = 2πξ(1 + o(1))`) and the time change `SquareWave.twoPieceDuty`, in
  `theorem/ParametricResonance/SquareWaveAveraging.lean`;
* the universal stability region `PiecewiseThreshold.duty_schurStable_of_universal`, in
  `theorem/ParametricResonance/UniversalThresholdPiecewise.lean`.
Both thresholds on the jump scale with `1/sin(πδ)`: a wave with a short pulse (`δ → 0`) or a short
gap (`δ → 1`) needs a correspondingly larger jump. This module proves that the monodromy maps the
state over one period, that all levels agree in the universal region, and that the L2 verdict
transfers to the exact duty-`δ` monodromy for small modulations.

Scope.
* The scalar oscillator in the state `(x, ẋ)`: `ẏ = oscMatrix c (k(t)) y`, constant damping `c`,
  continuous time; `SquareWave.dutyWave ε ε' δ T` (`ε` on `[nT, nT + δT)`, `−ε'` on
  `[nT + δT, (n + 1)T)`), stiffness `ω₀²(1 + dutyWave ε ε' δ T t)`; solutions continuous on
  `[0, T]` with right derivatives on `[0, T)` (`solution_period`). The monodromy is
  `dutyMonodromy c k₁ k₂ δ T = Averaging.periodMap δ T (oscMatrix c k₁) (oscMatrix c k₂)`.
* L1: multipliers of `dutyMonodromy` (`LTI.SchurStable`, a multiplier of modulus `> 1`). L2: the
  averaged matrix `SquareWave.averagedMatrix` of the rotating frame at half the pump frequency
  `ω = 2π/T`, its characteristic roots and `LinearSystems.IsHurwitz`. L3: the frozen matrices.
* The L2 verdict is transferred to L1 for all small modulations in the distinguished scaling
  (damping `μs`, levels `ω²/4 + μa_i`) through the time change `SquareWave.twoPieceDuty` with a
  switching instant at `δT`. The agreement of L1 and L2 at the same pump frequency outside a cone,
  and the threshold function `ε_c(ξ; δ)`, are `theorem/ParametricResonance/DutyCycleLevels.lean`;
  instability exactly above `ε_c(ξ; δ)` is
  `theorem/ParametricResonance/DutyCycleThresholdExplicit.lean`.
* Generic mathematics; no model family.

Source: the mechanism of the Meissner equation (Meissner 1918; Richards, *Analysis of
Periodically Time-Varying Systems*, 1983) with the two stiffness intervals of unequal length;
the switched solutions `PiecewiseThreshold.exists_switched_solution`,
`Meissner.eq_exp_mulVec_of_rightDeriv`; the averaged model `SquareWave.duty_averaged_threshold`,
`SquareWave.averagedMatrix_eq` and the averaging across a switching instant
`SquareWave.twoPieceDuty_averaging`; the universal threshold
`PiecewiseThreshold.duty_schurStable_of_universal`.

Results.
* `solution_period` — every right-differentiable solution has `y(T) = M y(0)`, and from every
  initial state there is one.
* `levels_agree_of_universal` — in the universal region the frozen matrices are Hurwitz, the
  monodromy is Schur stable for every period, and the L2 matrix is Hurwitz for
  `4ω₀√(1 − η) ≤ πω`.
* `integral_pieces`, `dutyMonodromy_mul_scale` — the average of two frozen levels split at `δT`
  is a 2:1 slow flow; `M D = −D Φ₂(T, δT) Φ₁(δT, 0)` in the rotating frame.
* `averaging_transfer` — in the distinguished scaling the L2 verdict (Hurwitz, or an exponent with
  positive real part) holds for the exact duty-`δ` monodromy for all small `μ > 0`.

Corrections.
* The exact two-level section (`dutyMonodromy`, `dutyTrace`, `dutyMonodromy_eq_exp`,
  `dutyMonodromy_eq`, `trace_rot_mul_rot`, `det_dutyMonodromy`, `trace_dutyMonodromy`,
  `floquet_iff`, `pm_one_mem_spectrum_iff`, `dutyTrace_centre`, `centre_floquet_iff`,
  `centre_threshold_iff`) moved, with unchanged names, to
  `theorem/ParametricResonance/Meissner.lean`; the bridge `dutyMonodromy_half` is removed (the
  Meissner monodromy is now defined as the duty-`1/2` monodromy).
* Moved to `theorem/ParametricResonance/SquareWaveAveraging.lean`, so that the square-wave
  statements are their duty-`1/2` cases: the wave and its averaged model (`dutyWave`,
  `dutyWave_half`, `intervalIntegrable_dutyWave`, `integral_dutyWave`, `fourier_dutyWave`,
  `amp_dutyWave`, `averagedMatrix_dutyWave` as `SquareWave.*`; `averaged_threshold`,
  `averaged_centre_threshold` as `SquareWave.duty_averaged_threshold`,
  `SquareWave.duty_averaged_centre_threshold`); the cone `centre_threshold_ratio` as
  `SquareWave.duty_centre_threshold_ratio`; the time change across a switching instant at `δT`
  (`warp`, `reparamOn`, `reparamOnDeriv`, `twoPieceDuty`, their lemmas, `twoPieceDuty_averaging`)
  as `SquareWave.*`, replacing the half-period copy `SquareWave.twoPiece`.
* `schurStable_of_universal` moved to `theorem/ParametricResonance/UniversalThresholdPiecewise.lean`
  as `PiecewiseThreshold.duty_schurStable_of_universal`.
-/

noncomputable section
namespace powerlib.ParametricResonance.DutyCycle

open Set Matrix Function Filter Topology MeasureTheory
open powerlib.Periodic (oscMatrix)
open powerlib.ParametricResonance.SquareWave (dutyWave dutyWave_of_mem)
open scoped Matrix.Norms.Operator

/-! ## Solutions of the duty-cycle oscillator -/

section Solutions

variable {c ω₀ ε ε' δ T : ℝ}

/-- **The monodromy maps the initial state to the state after one period.** Every solution of
`ẍ + 2cẋ + ω₀²(1 + p(t))x = 0`, `p = dutyWave ε ε' δ T` (`δ ∈ [0, 1]`, `T > 0`), continuous on
`[0, T]` with right derivatives on `[0, T)`, has `y(T) = M y(0)` (uniqueness on the two pieces,
`Meissner.eq_exp_mulVec_of_rightDeriv`); and from every initial state there is such a solution
(`PiecewiseThreshold.exists_switched_solution`). -/
@[tmio T, powerlib_foundation] theorem solution_period (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : 0 < T) :
    (∀ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt y
        (oscMatrix c (ω₀ ^ 2 * (1 + dutyWave ε ε' δ T t)) *ᵥ y t) (Ici t) t) →
      y T = dutyMonodromy c (ω₀ ^ 2 * (1 + ε)) (ω₀ ^ 2 * (1 - ε')) δ T *ᵥ y 0) ∧
    ∀ w : Fin 2 → ℝ, ∃ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt y
        (oscMatrix c (ω₀ ^ 2 * (1 + dutyWave ε ε' δ T t)) *ᵥ y t) (Ici t) t) ∧
      y 0 = w ∧ y T = dutyMonodromy c (ω₀ ^ 2 * (1 + ε)) (ω₀ ^ 2 * (1 - ε')) δ T *ᵥ w := by
  have hdT : δ * T ≤ T := by nlinarith
  have hdT0 : 0 ≤ δ * T := by positivity
  have hk : ∀ t ∈ Ico 0 T, oscMatrix c (ω₀ ^ 2 * (1 + dutyWave ε ε' δ T t)) =
      if t < δ * T then oscMatrix c (ω₀ ^ 2 * (1 + ε)) else oscMatrix c (ω₀ ^ 2 * (1 - ε')) := by
    intro t ht
    rw [dutyWave_of_mem hT ht]
    split_ifs
    · rfl
    · rw [show ω₀ ^ 2 * (1 + -ε') = ω₀ ^ 2 * (1 - ε') by ring]
  refine ⟨fun y hc hy => ?_, fun w => ?_⟩
  · have e1 := Meissner.eq_exp_mulVec_of_rightDeriv (oscMatrix c (ω₀ ^ 2 * (1 + ε)))
      (hc.mono (Icc_subset_Icc le_rfl hdT)) (fun t ht => by
        have h := hy t ⟨ht.1, ht.2.trans_le hdT⟩
        rw [hk t ⟨ht.1, ht.2.trans_le hdT⟩] at h
        simpa [ht.2] using h) (δ * T) ⟨hdT0, le_rfl⟩
    have e2 := Meissner.eq_exp_mulVec_of_rightDeriv (oscMatrix c (ω₀ ^ 2 * (1 - ε')))
      (hc.mono (Icc_subset_Icc hdT0 le_rfl)) (fun t ht => by
        have h := hy t ⟨hdT0.trans ht.1, ht.2⟩
        rw [hk t ⟨hdT0.trans ht.1, ht.2⟩] at h
        simpa [not_lt.mpr ht.1] using h) T ⟨hdT, le_rfl⟩
    rw [e2, e1, Matrix.mulVec_mulVec, sub_zero, show T - δ * T = (1 - δ) * T by ring]
    rfl
  · obtain ⟨y, hyc, hyd, hy0, hyT⟩ := PiecewiseThreshold.exists_switched_solution hδ0 hδ1 hT
      (oscMatrix c (ω₀ ^ 2 * (1 + ε))) (oscMatrix c (ω₀ ^ 2 * (1 - ε'))) w
    exact ⟨y, hyc, fun t ht => by rw [hk t ht]; exact hyd t ht, hy0, hyT⟩

end Solutions


/-! ## All levels agree below the universal curve -/

section Levels

variable {c ω₀ ε ε' η δ : ℝ}

open SquareWave (averagedMatrix) in
/-- **The universal region at every level, for every duty ratio.** Let `ω₀ > 0`, both depths
`|ε|, |ε'| ≤ η < 1` and `η / √(1 − η) < 2c/ω₀` (`= 2ξ`), `δ ∈ [0, 1]`. Then:
* L3: both frozen matrices `oscMatrix c (ω₀²(1 + ε))`, `oscMatrix c (ω₀²(1 − ε'))` are Hurwitz;
* L1: the exact monodromy is Schur stable for every period `T > 0`;
* L2: the averaged matrix is Hurwitz at every pump frequency `ω` with `4ω₀√(1 − η) ≤ πω`, since
  `ω₀² |ε + ε'| |sin(πδ)| ≤ 2ηω₀² < 4cω₀√(1 − η) ≤ πωc ≤ πω√(c² + Δ²)`. -/
@[tmio T, powerlib_foundation] theorem levels_agree_of_universal (hω : 0 < ω₀) (hη1 : η < 1)
    (hε : |ε| ≤ η) (hε' : |ε'| ≤ η) (hξ : η / √(1 - η) < 2 * c / ω₀) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    LinearSystems.IsHurwitz (oscMatrix c (ω₀ ^ 2 * (1 + ε))) ∧
      LinearSystems.IsHurwitz (oscMatrix c (ω₀ ^ 2 * (1 - ε'))) ∧
      (∀ T : ℝ, 0 < T →
        LTI.SchurStable (dutyMonodromy c (ω₀ ^ 2 * (1 + ε)) (ω₀ ^ 2 * (1 - ε')) δ T)) ∧
      ∀ ω T : ℝ, 0 < ω → T = 2 * Real.pi / ω → 4 * ω₀ * √(1 - η) ≤ Real.pi * ω →
        LinearSystems.IsHurwitz (averagedMatrix c ω₀ ω T (dutyWave ε ε' δ T)) := by
  have hη : 0 ≤ η := (abs_nonneg ε).trans hε
  have hr : 0 < √(1 - η) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < c := by
    have h0 : 0 ≤ η / √(1 - η) := by positivity
    have := h0.trans_lt hξ
    have h2 : 0 < 2 * c := (div_pos_iff_of_pos_right hω).mp this
    linarith
  have hfrozen : ∀ σ : ℝ, |σ| ≤ η → LinearSystems.IsHurwitz (oscMatrix c (ω₀ ^ 2 * (1 + σ))) := by
    intro σ hσ
    rw [Criteria.isHurwitz_fin_two_iff, Periodic.trace_oscMatrix, Periodic.det_oscMatrix]
    have := (abs_le.mp hσ).1
    exact ⟨by linarith, by have : 0 < 1 + σ := by linarith
                           positivity⟩
  refine ⟨hfrozen ε hε, ?_, fun T hT =>
    PiecewiseThreshold.duty_schurStable_of_universal hω hη1 hε hε' hξ hδ0 hδ1 hT,
    fun ω T hω' hT hΩ => ?_⟩
  · rw [show ω₀ ^ 2 * (1 - ε') = ω₀ ^ 2 * (1 + -ε') by ring]
    exact hfrozen (-ε') (by rwa [abs_neg])
  · rw [(SquareWave.duty_averaged_threshold hω' hT hδ0 hδ1).2 hc]
    set Δ := (ω ^ 2 / 4 - ω₀ ^ 2 * (1 + (δ * ε - (1 - δ) * ε'))) / ω
    have h1 : η * ω₀ < 2 * c * √(1 - η) := by
      rw [div_lt_div_iff₀ hr hω] at hξ; linarith
    have hsum : |ε + ε'| * |Real.sin (Real.pi * δ)| ≤ 2 * η := by
      have h3 : |ε + ε'| ≤ 2 * η := (abs_add_le ε ε').trans (by linarith)
      have h4 : |Real.sin (Real.pi * δ)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [abs_nonneg (ε + ε'), abs_nonneg (Real.sin (Real.pi * δ))]
    have h2 : c ≤ √(c ^ 2 + Δ ^ 2) :=
      calc c = √(c ^ 2) := (Real.sqrt_sq hc.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Δ])
    calc ω₀ ^ 2 * |ε + ε'| * |Real.sin (Real.pi * δ)|
        = ω₀ ^ 2 * (|ε + ε'| * |Real.sin (Real.pi * δ)|) := by ring
      _ ≤ ω₀ ^ 2 * (2 * η) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * ω₀ * (η * ω₀) := by ring
      _ < 2 * ω₀ * (2 * c * √(1 - η)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (4 * ω₀ * √(1 - η)) * c := by ring
      _ ≤ (Real.pi * ω) * c := mul_le_mul_of_nonneg_right hΩ hc.le
      _ ≤ Real.pi * ω * √(c ^ 2 + Δ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)

end Levels

/-! ## The duty-`δ` oscillator: the L2 verdict predicts L1 for small modulation -/

section Transfer

open SquareWave (frameField frame scale scaleInv)

open powerlib.ParametricResonance.TwoToOne (refl1 refl2)

@[tmio T, powerlib_foundation] private theorem integral_trig_duty {ω T δ : ℝ} (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) :
    (∫ t in (0 : ℝ)..δ * T, Real.cos (ω * t)) = Real.sin (2 * Real.pi * δ) / ω ∧
    (∫ t in (0 : ℝ)..δ * T, Real.sin (ω * t)) = (1 - Real.cos (2 * Real.pi * δ)) / ω ∧
    (∫ t in δ * T..T, Real.cos (ω * t)) = -(Real.sin (2 * Real.pi * δ) / ω) ∧
    (∫ t in δ * T..T, Real.sin (ω * t)) = -((1 - Real.cos (2 * Real.pi * δ)) / ω) := by
  have e1 : ω * (δ * T) = 2 * Real.pi * δ := by rw [hT]; field_simp
  have e2 : ω * T = 2 * Real.pi := by rw [hT]; field_simp
  have hc := fun a b => intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (fun x => Real.cos x) hω.ne'
  have hs := fun a b => intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (fun x => Real.sin x) hω.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, integral_cos, mul_zero, e1]; simp [div_eq_inv_mul]
  · rw [hs, integral_sin, mul_zero, e1]; simp [div_eq_inv_mul]
  · rw [hc, integral_cos, e1, e2]; simp [div_eq_inv_mul]
  · rw [hs, integral_sin, e1, e2]; simp [div_eq_inv_mul]; ring

/-- **The average of two frozen levels split at `δT`.** For `T = 2π/ω`:
`∫₀^{δT} G_{k₁} + ∫_{δT}^T G_{k₂} = T · slowFlowMatrix c Δ g`, `Δ = (ω²/4 − (δk₁ + (1 − δ)k₂))/ω`,
`g = (k₁ − k₂)((1 − cos 2πδ) + j sin 2πδ)/(2πω)`; at `δ = 1/2` this is
`SquareWave.integral_halves`. -/
@[tmio T, powerlib_foundation] theorem integral_pieces (c k₁ k₂ : ℝ) {ω T δ : ℝ} (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) :
    (∫ t in (0 : ℝ)..δ * T, frameField c ω (fun _ => k₁) t) +
        ∫ t in δ * T..T, frameField c ω (fun _ => k₂) t =
      T • slowFlowMatrix c ((ω ^ 2 / 4 - (δ * k₁ + (1 - δ) * k₂)) / ω)
        ⟨(k₁ - k₂) * (1 - Real.cos (2 * Real.pi * δ)) / (2 * Real.pi * ω),
          (k₁ - k₂) * Real.sin (2 * Real.pi * δ) / (2 * Real.pi * ω)⟩ := by
  obtain ⟨c1, s1, c2, s2⟩ := integral_trig_duty (δ := δ) hω hT
  rw [SquareWave.integral_frameField_const, SquareWave.integral_frameField_const, c1, s1, c2, s2]
  have hπ := Real.pi_pos
  subst hT
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [slowFlowMatrix, Transform.J, refl1, refl2] <;> field_simp <;> ring

/-- **The duty-`δ` monodromy in the rotating frame.** For `ω > 0`, `T = 2π/ω`, `δ ∈ [0, 1]`:
`M D = −D Φ₂(T, δT) Φ₁(δT, 0)`, `D = scale ω`, `Φ_i` the transition matrices of the rotating-frame
fields of the two levels (`SquareWave.exp_mul_frame`). -/
@[tmio T, powerlib_foundation] theorem dutyMonodromy_mul_scale (c k₁ k₂ : ℝ) {ω T δ : ℝ}
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    dutyMonodromy c k₁ k₂ δ T * scale ω =
      -(scale ω * (Periodic.transition (frameField c ω (fun _ => k₂)) T (δ * T) *
        Periodic.transition (frameField c ω (fun _ => k₁)) (δ * T) 0)) := by
  have hT0 : 0 < T := by rw [hT]; positivity
  have hf0 : frame ω 0 = scale ω := by simp [frame]
  have hfT : frame ω T = -scale ω := by
    have : ω * T / 2 = Real.pi := by rw [hT]; field_simp
    simp [frame, this]
  have e1 := SquareWave.exp_mul_frame (c := c) hω.ne' k₁ (a := 0) (t := δ * T) (by positivity)
  have e2 := SquareWave.exp_mul_frame (c := c) hω.ne' k₂ (a := δ * T) (t := T) (by nlinarith)
  rw [sub_zero] at e1
  rw [show T - δ * T = (1 - δ) * T by ring] at e2
  rw [dutyMonodromy_eq_exp]
  conv_lhs => rw [← hf0, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, hfT]
  rw [Matrix.mul_assoc, Matrix.neg_mul]

@[tmio T, powerlib_foundation] private theorem frameField_scaled (μ s a ω : ℝ) (hω : 0 < ω) :
    frameField (μ * s) ω (fun _ => ω ^ 2 / 4 + μ * a) =
      fun t => μ • frameField s ω (fun _ => ω ^ 2 / 4 + a) t := by
  have hres : SquareWave.residual (μ * s) (ω ^ 2 / 4 + μ * a) ω =
      μ • SquareWave.residual s (ω ^ 2 / 4 + a) ω := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SquareWave.residual]
    all_goals (try field_simp)
    all_goals ring
  funext t
  rw [frameField, frameField, hres, Matrix.mul_smul, Matrix.smul_mul]

/-- **The L2 verdict predicts L1 for the duty-`δ` square wave.** Pump frequency `ω > 0`,
period `T = 2π/ω`, duty `δ ∈ (0, 1)`, and the distinguished scaling: damping `c = μs` and both
stiffness levels within `O(μ)` of the 2:1 resonance, `k_i = ω²/4 + μ a_i`. The averaged model is
`μ · slowFlowMatrix s Δ g`, `Δ = −(δa₁ + (1 − δ)a₂)/ω`,
`|g| = |a₁ − a₂| |sin(πδ)|/(πω)` (`integral_pieces`). If it is Hurwitz
(`s > 0`, `(a₁ − a₂)² sin²(πδ) < π²(s²ω² + (δa₁ + (1 − δ)a₂)²)`), the exact monodromy is Schur
stable for all small `μ > 0`; if it has an exponent with positive real part (`s < 0`, or the
reverse strict inequality), the exact system has a multiplier outside the unit circle for all
small `μ > 0`, although the stiffness jumps at `δT` (time change `SquareWave.twoPieceDuty`). -/
@[tmio T, powerlib_foundation] theorem averaging_transfer {ω s a₁ a₂ δ : ℝ} (hω : 0 < ω)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (0 < s → (a₁ - a₂) ^ 2 * Real.sin (Real.pi * δ) ^ 2 <
        Real.pi ^ 2 * (s ^ 2 * ω ^ 2 + (δ * a₁ + (1 - δ) * a₂) ^ 2) →
      ∀ᶠ μ in 𝓝[>] (0 : ℝ), LTI.SchurStable (dutyMonodromy (μ * s) (ω ^ 2 / 4 + μ * a₁)
        (ω ^ 2 / 4 + μ * a₂) δ (2 * Real.pi / ω))) ∧
    (s < 0 ∨ Real.pi ^ 2 * (s ^ 2 * ω ^ 2 + (δ * a₁ + (1 - δ) * a₂) ^ 2) <
        (a₁ - a₂) ^ 2 * Real.sin (Real.pi * δ) ^ 2 →
      ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ ρ ∈ spectrum ℂ ((dutyMonodromy (μ * s) (ω ^ 2 / 4 + μ * a₁)
        (ω ^ 2 / 4 + μ * a₂) δ (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)), 1 < ‖ρ‖) := by
  have hπ := Real.pi_pos
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨M, hM₁, hM₂⟩ := SquareWave.scaled_bound ω s (ω ^ 2 / 4 + a₁) (ω ^ 2 / 4 + a₂)
  have havg := integral_pieces s (ω ^ 2 / 4 + a₁) (ω ^ 2 / 4 + a₂) (δ := δ) hω hTdef
  set g : ℂ := ⟨(ω ^ 2 / 4 + a₁ - (ω ^ 2 / 4 + a₂)) * (1 - Real.cos (2 * Real.pi * δ)) /
      (2 * Real.pi * ω), (ω ^ 2 / 4 + a₁ - (ω ^ 2 / 4 + a₂)) * Real.sin (2 * Real.pi * δ) /
      (2 * Real.pi * ω)⟩ with hg
  set Δ := (ω ^ 2 / 4 - (δ * (ω ^ 2 / 4 + a₁) + (1 - δ) * (ω ^ 2 / 4 + a₂))) / ω with hΔ
  obtain ⟨hS, hU⟩ := SquareWave.twoPieceDuty_averaging hδ0 hδ1 hT
    (SquareWave.continuous_frameField_const _ _ _)
    (SquareWave.continuous_frameField_const _ _ _) hM₁ hM₂ havg
  have hg2 : ‖g‖ ^ 2 = (a₁ - a₂) ^ 2 * Real.sin (Real.pi * δ) ^ 2 / (Real.pi ^ 2 * ω ^ 2) := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * δ)
    have hc : Real.cos (2 * Real.pi * δ) = 1 - 2 * Real.sin (Real.pi * δ) ^ 2 := by
      rw [show 2 * Real.pi * δ = 2 * (Real.pi * δ) by ring, Real.cos_two_mul, Real.cos_sq']
      ring
    have h1 : (1 - Real.cos (2 * Real.pi * δ)) ^ 2 + Real.sin (2 * Real.pi * δ) ^ 2 =
        4 * Real.sin (Real.pi * δ) ^ 2 := by linear_combination hsc - 2 * hc
    rw [hg, Complex.sq_norm, Complex.normSq_mk]
    have e : (ω ^ 2 / 4 + a₁ - (ω ^ 2 / 4 + a₂)) * (1 - Real.cos (2 * Real.pi * δ)) /
          (2 * Real.pi * ω) * ((ω ^ 2 / 4 + a₁ - (ω ^ 2 / 4 + a₂)) *
          (1 - Real.cos (2 * Real.pi * δ)) / (2 * Real.pi * ω)) +
        (ω ^ 2 / 4 + a₁ - (ω ^ 2 / 4 + a₂)) * Real.sin (2 * Real.pi * δ) / (2 * Real.pi * ω) *
          ((ω ^ 2 / 4 + a₁ - (ω ^ 2 / 4 + a₂)) * Real.sin (2 * Real.pi * δ) /
          (2 * Real.pi * ω)) = ((a₁ - a₂) / (2 * Real.pi * ω)) ^ 2 *
        ((1 - Real.cos (2 * Real.pi * δ)) ^ 2 + Real.sin (2 * Real.pi * δ) ^ 2) := by ring
    rw [e, h1]
    field_simp
    ring
  have hΔ2 : Δ ^ 2 = (δ * a₁ + (1 - δ) * a₂) ^ 2 / ω ^ 2 := by
    rw [hΔ]; field_simp; ring
  have hdet : (slowFlowMatrix s Δ g).det = (Real.pi ^ 2 * (s ^ 2 * ω ^ 2 +
      (δ * a₁ + (1 - δ) * a₂) ^ 2) - (a₁ - a₂) ^ 2 * Real.sin (Real.pi * δ) ^ 2) /
      (Real.pi ^ 2 * ω ^ 2) := by
    rw [det_slowFlowMatrix, hg2, hΔ2]; field_simp
  -- transfer through the rotating frame
  have transfer : ∀ μ : ℝ,
      dutyMonodromy (μ * s) (ω ^ 2 / 4 + μ * a₁) (ω ^ 2 / 4 + μ * a₂) δ T * scale ω =
        -(scale ω * (Periodic.transition (fun t => μ • frameField s ω (fun _ => ω ^ 2 / 4 + a₂) t)
          T (δ * T) * Periodic.transition (fun t => μ • frameField s ω
            (fun _ => ω ^ 2 / 4 + a₁) t) (δ * T) 0)) := fun μ => by
    rw [dutyMonodromy_mul_scale _ _ _ hω hTdef hδ0.le hδ1.le, frameField_scaled μ s a₁ ω hω,
      frameField_scaled μ s a₂ ω hω]
  refine ⟨fun hs h => ?_, fun h => ?_⟩
  · have hb := hS (by rw [trace_slowFlowMatrix]; linarith)
      (by rw [hdet]; exact div_pos (by linarith) (by positivity))
    filter_upwards [hb] with μ hμ
    exact ((SquareWave.schurStable_iff_of_mul_eq_neg (SquareWave.scaleInv_mul_scale hω.ne')
      (SquareWave.scale_mul_scaleInv hω.ne') (transfer μ)).1).mpr hμ
  · have hb := hU (by
      rw [trace_slowFlowMatrix, hdet]
      rcases h with h | h
      · left; linarith
      · right; exact div_neg_of_neg_of_pos (by linarith) (by positivity))
    filter_upwards [hb] with μ hμ
    exact (SquareWave.schurStable_iff_of_mul_eq_neg (SquareWave.scaleInv_mul_scale hω.ne')
      (SquareWave.scale_mul_scaleInv hω.ne') (transfer μ)).2 hμ

end Transfer

end powerlib.ParametricResonance.DutyCycle
