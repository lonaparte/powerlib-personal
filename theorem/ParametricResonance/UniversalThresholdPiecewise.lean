import theorem.ParametricResonance.SquareWaveAveraging
import theorem.ParametricResonance.Kapitza

/-! # The universal threshold for two-level and square-wave stiffness

The frequency- and waveform-free bound of `theorem/ParametricResonance/UniversalThreshold.lean`
holds for every interval-integrable stiffness and every period map of the switched system
(`UniversalThreshold.schurStable_of_threshold_piecewise`: a matrix `M` with `y(T) = M y(0)` along a
right-differentiable solution from every initial state). Here it is applied to the two-level
switched oscillator of any duty ratio, whose period map is `Averaging.periodMap d T B₁ B₂`
(the stiffness jumps at `dT` and at `T`), and to the square-wave (Meissner) oscillator.

This turns the algebraic comparisons of waves 3 and 4 into theorems: the square-wave (Meissner)
and two-level general-duty oscillators are Floquet stable at every pump frequency in the region
`|ε| / √(1 − |ε|) < 2ξ`, instability at any pump frequency forces `2ξ √(1 − |ε|) ≤ |ε|`
(`UniversalThreshold.meissner_centre_above_universal` compared this with the centre of the
principal tongue only), and in that region the frozen (L3), exact (L1) and averaged (L2) verdicts
of the square wave all agree (`SquareWave.averaged_hurwitz_of_universal` compared L2 with the
universal curve only).

Scope.
* The two-level switched oscillator `ẍ + 2cẋ + k(t)x = 0`, `k = k₁` on the first fraction
  `d ∈ [0, 1]` of the period `T > 0` and `k = k₂` on the rest, state matrices
  `B_i = oscMatrix c k_i` (`theorem/Periodic/TwoStateBoundary.lean`), period map
  `Averaging.periodMap d T B₁ B₂ = e^{(1−d)TB₂} e^{dTB₁}`
  (`theorem/Averaging/StateSpaceAveraging.lean`);
  solutions continuous on `[0, T]` with right derivatives on `[0, T)` (written out). The Meissner
  monodromy `Meissner.meissnerMonodromy` (`d = 1/2`, `k = ω₀²(1 ± ε)`); unit mass, damping
  `D = 2c`, centre `K̄ = ω₀²` or arbitrary. Multipliers: the complex spectrum; `LTI.SchurStable`.
* Generic mathematics; no model family.

Source: the switched universal bound `UniversalThreshold.schurStable_of_threshold_piecewise`; the
switched-system period map of `theorem/Averaging/StateSpaceAveraging.lean`
(`Averaging.exists_switched_trajectory`, `Averaging.switched_sample`) and the decay
`Kapitza.switched_decay_of_schurStable`; the square-wave models `Meissner.meissnerMonodromy`,
`SquareWave.averaged_hurwitz_of_universal`.

Results.
* `exists_switched_solution` — the two-level switched system with duty `d` has, from every initial
  state, a solution on `[0, T]` ending at `periodMap d T B₁ B₂ w`.
* `periodMap_schurStable_of_threshold` — two levels `k₁`, `k₂` within `εK̄` of `K̄`,
  `ε / √(1 − ε) < 2c / √K̄`: Schur stable for every period and every duty ratio.
* `duty_schurStable_of_universal` — the duty-`δ` two-level oscillator with levels `ω₀²(1 + ε)`,
  `ω₀²(1 − ε')`, `|ε|, |ε'| ≤ η`, `η/√(1 − η) < 2c/ω₀`: Schur stable for every period and duty
  ratio.
* `meissner_schurStable_of_universal`, `meissner_universal_of_unstable` — the square wave (its case
  `δ = 1/2`): Schur stable for every period when `|ε| / √(1 − |ε|) < 2c/ω₀`; a multiplier outside
  the unit circle at any period forces `2c √(1 − |ε|) ≤ |ε| ω₀`.
* `square_wave_levels_agree_of_universal` — in the universal region: both frozen matrices Hurwitz,
  the exact monodromy Schur stable for every period, every switched trajectory decaying
  exponentially, and the averaged (L2) matrix Hurwitz for `4ω₀√(1 − |ε|) ≤ πω`.

Corrections.
* The energy identities, the switched bound and the switched Floquet statement
  (`boundary_identities`, `damping_le_of_boundary`, `damping_le_of_boundary_rel`,
  `det_periodMap_eq`, `schurStable_of_threshold_piecewise`) moved to
  `theorem/ParametricResonance/UniversalThreshold.lean` (namespace `UniversalThreshold`), where
  the continuous-stiffness statements are now their instances.
* `DutyCycle.schurStable_of_universal` moved here as `duty_schurStable_of_universal`;
  `meissner_schurStable_of_universal` is its duty-`1/2` instance.
-/

noncomputable section
namespace powerlib.ParametricResonance.PiecewiseThreshold

open Set Function Matrix Filter Topology MeasureTheory
open powerlib.Periodic (oscMatrix)

/-! ## Two-level stiffness: every duty ratio, the square wave -/

section TwoLevel

open scoped Matrix.Norms.Operator
open powerlib.SpecialFunctions.PeriodicWaves (squareWave)

/-- **The two-level switched system has a period map.** For a duty ratio `d ∈ [0, 1]`, a period
`T > 0` and any square matrices `A₁`, `A₂`, every initial state `w` has a solution on `[0, T]`,
continuous, with right derivative `A₁ y` before `dT` and `A₂ y` from `dT` on, ending at
`y(T) = e^{(1−d)TA₂} e^{dTA₁} w = periodMap d T A₁ A₂ w`
(`Averaging.exists_switched_trajectory`, `Averaging.switched_sample`). -/
@[tmio T, powerlib_foundation] theorem exists_switched_solution {X : Type*} [Fintype X]
    [DecidableEq X] {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T) (A₁ A₂ : Matrix X X ℝ)
    (w : X → ℝ) :
    ∃ y : ℝ → X → ℝ, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt y ((if t < d * T then A₁ else A₂) *ᵥ y t) (Ici t) t) ∧
      y 0 = w ∧ y T = Averaging.periodMap d T A₁ A₂ *ᵥ w := by
  obtain ⟨x, hx0, hx⟩ := Averaging.exists_switched_trajectory hd0 hd1 A₁ A₂ hT w
  obtain ⟨h1, h2⟩ := hx 0
  simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at h1 h2
  have hdT : d * T ≤ T := by nlinarith
  have hdT0 : 0 ≤ d * T := by positivity
  refine ⟨x, ?_, ?_, hx0, ?_⟩
  · have c1 : ContinuousOn x (Icc 0 (d * T)) := fun t ht => (h1 t ht).continuousWithinAt
    have c2 : ContinuousOn x (Icc (d * T) T) := fun t ht => (h2 t ht).continuousWithinAt
    have := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hdT0 hdT] at this
  · intro t ht
    split_ifs with h
    · exact (h1 t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, h⟩)
    · push Not at h
      exact (h2 t ⟨h, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h, ht.2⟩)
  · have := Averaging.switched_sample hd0 hd1 hT.le hx 1
    simpa [hx0] using this

@[tmio T, powerlib_foundation] private theorem intervalIntegrable_two_level (a k₁ k₂ u v : ℝ) :
    IntervalIntegrable (fun t => if t < a then k₁ else k₂) volume u v := by
  rcases le_total k₁ k₂ with h | h
  · refine Monotone.intervalIntegrable fun s t hst => ?_
    by_cases ht : t < a
    · simp [ht, hst.trans_lt ht]
    · by_cases hs : s < a <;> simp [ht, hs, h]
  · refine Antitone.intervalIntegrable fun s t hst => ?_
    by_cases ht : t < a
    · simp [ht, hst.trans_lt ht]
    · by_cases hs : s < a <;> simp [ht, hs, h]

variable {c Kbar ε k₁ k₂ d T : ℝ}

/-- **Two-level stiffness, every duty ratio.** For `ẍ + 2cẋ + k(t)x = 0` with `k = k₁` on the
first fraction `d ∈ [0, 1]` of every period `T > 0` and `k = k₂` on the rest, both levels within
`εK̄` of `K̄ > 0` (`0 ≤ ε < 1`), and the universal threshold `ε / √(1 − ε) < 2c / √K̄` (`2ξ`):
the period map `Averaging.periodMap d T (oscMatrix c k₁) (oscMatrix c k₂)` is Schur stable. -/
@[tmio T, powerlib_foundation] theorem periodMap_schurStable_of_threshold (hKbar : 0 < Kbar)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hξ : ε / √(1 - ε) < 2 * c / √Kbar)
    (hk₁ : |k₁ - Kbar| ≤ ε * Kbar) (hk₂ : |k₂ - Kbar| ≤ ε * Kbar) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hT : 0 < T) :
    LTI.SchurStable (Averaging.periodMap d T (oscMatrix c k₁) (oscMatrix c k₂)) := by
  refine UniversalThreshold.schurStable_of_threshold_piecewise (m := 1) (D := 2 * c)
    (K := fun t => if t < d * T then k₁ else k₂) one_pos hKbar hε hε1 (by rwa [one_mul]) hT
    (intervalIntegrable_two_level _ _ _ _ _) (fun t _ => by split_ifs <;> assumption)
    (fun w => ?_)
  obtain ⟨y, hyc, hyd, hy0, hyT⟩ := exists_switched_solution hd0 hd1 hT (oscMatrix c k₁)
    (oscMatrix c k₂) w
  refine ⟨y, hyc, fun t ht => ?_, hy0, hyT⟩
  have e : oscMatrix (2 * c / (2 * 1)) ((if t < d * T then k₁ else k₂) / 1) =
      if t < d * T then oscMatrix c k₁ else oscMatrix c k₂ := by
    rw [show 2 * c / (2 * 1) = c by ring, div_one]
    split_ifs <;> rfl
  rw [e]
  exact hyd t ht

variable {ω₀ ε' η δ : ℝ}

/-- **Below the universal curve the duty-`δ` oscillator is stable at every pump frequency.** With
`ω₀ > 0`, both depths `|ε|, |ε'| ≤ η < 1` and `η / √(1 − η) < 2c/ω₀` (`= 2ξ`), the two-level
monodromy `DutyCycle.dutyMonodromy` with levels `ω₀²(1 + ε)`, `ω₀²(1 − ε')` is Schur stable for
every period `T > 0` and every duty ratio `δ ∈ [0, 1]` (`periodMap_schurStable_of_threshold`; the
stiffness jumps). -/
@[tmio T, powerlib_foundation] theorem duty_schurStable_of_universal (hω : 0 < ω₀) (hη1 : η < 1)
    (hε : |ε| ≤ η) (hε' : |ε'| ≤ η) (hξ : η / √(1 - η) < 2 * c / ω₀) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hT : 0 < T) :
    LTI.SchurStable (DutyCycle.dutyMonodromy c (ω₀ ^ 2 * (1 + ε)) (ω₀ ^ 2 * (1 - ε')) δ T) := by
  have hη : 0 ≤ η := (abs_nonneg ε).trans hε
  have hdev : ∀ σ : ℝ, |σ| ≤ η → |ω₀ ^ 2 * (1 + σ) - ω₀ ^ 2| ≤ η * ω₀ ^ 2 := fun σ hσ => by
    rw [show ω₀ ^ 2 * (1 + σ) - ω₀ ^ 2 = ω₀ ^ 2 * σ by ring, abs_mul, abs_of_pos (by positivity),
      mul_comm]
    exact mul_le_mul_of_nonneg_right hσ (by positivity)
  exact periodMap_schurStable_of_threshold (by positivity) hη hη1
    (by rwa [Real.sqrt_sq hω.le]) (hdev ε hε)
    (by rw [show ω₀ ^ 2 * (1 - ε') = ω₀ ^ 2 * (1 + -ε') by ring]
        exact hdev (-ε') (by rwa [abs_neg]))
    hδ0 hδ1 hT

/-- **The square wave below the universal curve.** The Meissner oscillator
`ẍ + 2cẋ + ω₀²(1 ± ε)x = 0` (`ω₀ > 0`, `|ε| < 1`) with `|ε| / √(1 − |ε|) < 2c/ω₀` (`= 2ξ`) has a
Schur-stable monodromy for every period `T > 0`, i.e. at every pump frequency, in every tongue:
the case `δ = 1/2`, `ε' = ε`, `η = |ε|` of `duty_schurStable_of_universal`. -/
@[tmio T, powerlib_foundation] theorem meissner_schurStable_of_universal (hω : 0 < ω₀)
    (hε1 : |ε| < 1) (hξ : |ε| / √(1 - |ε|) < 2 * c / ω₀) (hT : 0 < T) :
    LTI.SchurStable (Meissner.meissnerMonodromy c ω₀ ε T) :=
  duty_schurStable_of_universal hω hε1 le_rfl le_rfl hξ (by norm_num) (by norm_num) hT

/-- **Instability at any pump frequency needs the universal depth.** If the Meissner monodromy has
a multiplier outside the unit circle at some period `T > 0` (any tongue, any detuning), then
`2c √(1 − |ε|) ≤ |ε| ω₀`, i.e. `2ξ ≤ |ε| / √(1 − |ε|)`: the exact square-wave boundary lies above
the universal curve everywhere, not only at the centre of the principal tongue
(`UniversalThreshold.meissner_centre_above_universal`). -/
@[tmio T, powerlib_foundation] theorem meissner_universal_of_unstable (hω : 0 < ω₀)
    (hε1 : |ε| < 1) (hT : 0 < T)
    (hu : ∃ μ ∈ spectrum ℂ ((Meissner.meissnerMonodromy c ω₀ ε T).map (algebraMap ℝ ℂ)),
      1 < ‖μ‖) :
    2 * c * √(1 - |ε|) ≤ |ε| * ω₀ := by
  by_contra hlt
  push Not at hlt
  have hr : 0 < √(1 - |ε|) := Real.sqrt_pos.mpr (by linarith)
  have hξ : |ε| / √(1 - |ε|) < 2 * c / ω₀ := by
    rw [div_lt_div_iff₀ hr hω]; linarith
  obtain ⟨μ, hμ, hμ1⟩ := hu
  obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
  have := meissner_schurStable_of_universal hω hε1 hξ hT μ v hv hMv
  linarith

open SquareWave in
/-- **All levels agree for the square wave in the universal region.** For the Meissner oscillator
with `ω₀ > 0`, `|ε| < 1` and `|ε| / √(1 − |ε|) < 2c/ω₀`:
* L3: both frozen matrices `oscMatrix c (ω₀²(1 ± ε))` are Hurwitz;
* L1: for every period `T > 0` the exact monodromy is Schur stable and every switched trajectory
  decays, `‖x(t)‖ ≤ C e^{−αt} ‖x(0)‖` (`Kapitza.switched_decay_of_schurStable`);
* L2: at every pump frequency `ω` with `4ω₀√(1 − |ε|) ≤ πω` (in particular near `2ω₀`) the
  averaged matrix is Hurwitz (`SquareWave.averaged_hurwitz_of_universal`).
The universal stability margin is now a theorem at every level for the discontinuous square wave;
`SquareWave.averaged_hurwitz_of_universal` alone compared L2 with the curve. -/
@[tmio T, powerlib_foundation] theorem square_wave_levels_agree_of_universal (hω : 0 < ω₀)
    (hε1 : |ε| < 1) (hξ : |ε| / √(1 - |ε|) < 2 * c / ω₀) :
    LinearSystems.IsHurwitz (oscMatrix c (ω₀ ^ 2 * (1 + ε))) ∧
      LinearSystems.IsHurwitz (oscMatrix c (ω₀ ^ 2 * (1 - ε))) ∧
      (∀ T : ℝ, 0 < T → LTI.SchurStable (Meissner.meissnerMonodromy c ω₀ ε T) ∧
        ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 2 → ℝ,
          (∀ k : ℕ, IsIntegralCurveOn x (fun _ y => oscMatrix c (ω₀ ^ 2 * (1 + ε)) *ᵥ y)
              (Icc (k * T) (k * T + 1 / 2 * T)) ∧
            IsIntegralCurveOn x (fun _ y => oscMatrix c (ω₀ ^ 2 * (1 - ε)) *ᵥ y)
              (Icc (k * T + 1 / 2 * T) ((k + 1) * T))) →
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-(α * t)) * ‖x 0‖) ∧
      ∀ ω T : ℝ, 0 < ω → T = 2 * Real.pi / ω → 4 * ω₀ * √(1 - |ε|) ≤ Real.pi * ω →
        LinearSystems.IsHurwitz (averagedMatrix c ω₀ ω T (squareWave ε T)) := by
  have hc : 0 < c := by
    have h0 : 0 ≤ |ε| / √(1 - |ε|) := by positivity
    have := h0.trans_lt hξ
    have h2 : 0 < 2 * c := (div_pos_iff_of_pos_right hω).mp this
    linarith
  have hfrozen : ∀ σ : ℝ, |σ| < 1 → LinearSystems.IsHurwitz (oscMatrix c (ω₀ ^ 2 * (1 + σ))) := by
    intro σ hσ
    rw [Criteria.isHurwitz_fin_two_iff, Periodic.trace_oscMatrix, Periodic.det_oscMatrix]
    have := (abs_lt.mp hσ).1
    exact ⟨by linarith, by have : 0 < 1 + σ := by linarith
                           positivity⟩
  refine ⟨hfrozen ε hε1, ?_, fun T hT => ?_, fun ω T hω' hT hΩ => ?_⟩
  · rw [show ω₀ ^ 2 * (1 - ε) = ω₀ ^ 2 * (1 + -ε) by ring]
    exact hfrozen (-ε) (by rwa [abs_neg])
  · have hS := meissner_schurStable_of_universal hω hε1 hξ hT
    have hS' : LTI.SchurStable (Averaging.periodMap (1 / 2) T (oscMatrix c (ω₀ ^ 2 * (1 + ε)))
        (oscMatrix c (ω₀ ^ 2 * (1 - ε)))) := hS
    exact ⟨hS, Kapitza.switched_decay_of_schurStable (d := 1 / 2) (by norm_num) (by norm_num) hT
      _ _ hS'⟩
  · exact averaged_hurwitz_of_universal hω' hT hω hc hε1 hξ hΩ

end TwoLevel

end powerlib.ParametricResonance.PiecewiseThreshold
