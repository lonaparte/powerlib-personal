import theorem.ParametricResonance.Meissner
import theorem.ParametricResonance.FrequencyLocking

/-! # The principal Meissner tongue is an interval of pump frequencies, and it is locked

## Title
Frequency locking of the square-wave (Meissner) oscillator for every pump frequency in an open
interval around the tongue centre.

## Scope
The Meissner equation `ẍ + 2c ẋ + ω₀²(1 + squareWave ε T t) x = 0` of
`theorem/ParametricResonance/Meissner.lean` (state `(x, ẋ)`, right-differentiable continuous
solutions on `[0, ∞)`, constant damping `c ≥ 0`, both half periods oscillatory:
`ν₁² = ω₀²(1 + ε) − c²`, `ν₂² = ω₀²(1 − ε) − c²`, `ν_i ≠ 0`). The frequencies `ν_i` do not
depend on the pump period `T = 2π/Ω`, so the reduced trace `τ(T) = reducedTrace ν₁ ν₂ T` is a
continuous function of the pump frequency `Ω > 0`; the principal tongue is the open set
`τ(2π/Ω) < −2 cosh(2πc/Ω)`. Fourier coefficients over windows `[s, s + 2T]` are
`SpecialFunctions.PeriodicWaves.coeff` with the window `2T` (even index at `kΩ`, odd index at
`(k + ½)Ω`), as in `theorem/ParametricResonance/FrequencyLocking.lean`, whose locking theorem
assumes a continuous coefficient and does not apply to the square wave. Exact signals, generic
mathematics, no model family. The swing-model reading is `Classification.squareWave_boundary`
(`K_s(t) = K_s(1 + squareWave ε T t)`, `c = ξ ω_n`, `ω₀ = ω_n`).

## Source
The Meissner equation (Meissner 1918; Richards, *Analysis of Periodically Time-Varying Systems*,
1983); Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*,
Ch. II (tongues and their real multipliers); IEEE PES TR-110 "Forced Oscillations in Power
Systems" (2023) §3.4–§3.5 and the ENTSO-E/WindEurope Technical Group on Forced Oscillations
Report (2026) (oscillations that follow the operating-point periodicity).

## Results
* `tongue_locked` — for every pump period with `τ(T) < −2 cosh(cT)` there is a multiplier
  `r < −1` with a real eigenvector `w`; a solution through `w` exists, and every solution through
  `w`, with the envelope `|r|^{t/T}` removed, has over every window `[s, s + 2T]` no content at
  `kΩ` and some nonzero content at a half-integer frequency `(k + ½)Ω`.
* `tongue_interval` — the tongue condition at `Ω₀` holds on an open interval `|Ω − Ω₀| < δ`.
* `tongue_interval_locked` — locking for every pump frequency of that interval.
* `centre_interval_locked` — above the exact centre threshold
  `√(ν₁ν₂)(ν₁ + ν₂) sinh(πc/(ν₁ + ν₂)) < ε ω₀² |sin θ₁|` (`Meissner.centre_threshold_iff`) the
  oscillator is locked for every pump frequency in an open interval around `Ω₀ = ν₁ + ν₂`.

## Corrections
* `FrequencyLocking.principal_tongue_locked` is stated pump period by pump period and needs a
  continuous coefficient; for the square-wave family the tongue is shown here to contain an open
  interval of pump frequencies around every point of it (in particular around the centre
  `ν₁ + ν₂` above threshold), and locking holds at every frequency of the interval. The interval
  endpoints are not computed in closed form (they are roots of the transcendental equation
  `τ(2π/Ω) = −2 cosh(2πc/Ω)`).
-/

noncomputable section
namespace powerlib.ParametricResonance.MeissnerTongue

open Set Matrix Function Filter Topology
open powerlib.Periodic (oscMatrix)
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.ParametricResonance.Meissner

variable {c ω₀ ε T ν₁ ν₂ : ℝ}

/-- **Locking in the Meissner tongue.** If `τ(T) < −2 cosh(cT)` (`T > 0`), the Meissner
monodromy has a real multiplier `r < −1` with a real eigenvector `w ≠ 0`; a solution through `w`
exists, and every solution `y` through `w` satisfies, for every window start `s ≥ 0`: with the
envelope removed, `p_i(t) = e^{−(ln |r|/T)(s + t)} y_i(s + t)` has no coefficient at the integer
multiples `kΩ` over `[0, 2T]` and some component has a nonzero coefficient at a half-integer
frequency `(k + ½)Ω`. -/
@[tmio T, powerlib_foundation] theorem tongue_locked
    (hν₁ : ν₁ ^ 2 = ω₀ ^ 2 * (1 + ε) - c ^ 2) (hν₂ : ν₂ ^ 2 = ω₀ ^ 2 * (1 - ε) - c ^ 2)
    (h₁ : ν₁ ≠ 0) (h₂ : ν₂ ≠ 0) (hT : 0 < T)
    (hτ : reducedTrace ν₁ ν₂ T < -(2 * Real.cosh (c * T))) :
    ∃ r : ℝ, r < -1 ∧
      (r : ℂ) ∈ spectrum ℂ ((meissnerMonodromy c ω₀ ε T).map (algebraMap ℝ ℂ)) ∧
      ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ meissnerMonodromy c ω₀ ε T *ᵥ w = r • w ∧
      (∃ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Ici 0) ∧
        (∀ t, 0 ≤ t →
          HasDerivWithinAt y (oscMatrix c (stiffness ω₀ ε T t) *ᵥ y t) (Ici t) t) ∧
        y 0 = w) ∧
      ∀ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Ici 0) →
        (∀ t, 0 ≤ t →
          HasDerivWithinAt y (oscMatrix c (stiffness ω₀ ε T t) *ᵥ y t) (Ici t) t) →
        y 0 = w → ∀ s, 0 ≤ s →
          (∀ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT)
            (fun t => Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) (2 * k) = 0) ∧
          ∃ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT)
            (fun t => Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) (2 * k + 1) ≠ 0 := by
  set M := meissnerMonodromy c ω₀ ε T with hM
  have hdet : M.det = Real.exp (-(2 * c) * T) := det_meissnerMonodromy c ω₀ ε T
  have h0 : 0 < M.det := by rw [hdet]; exact Real.exp_pos _
  have htr : M.trace < -(1 + M.det) := by
    rw [hM, trace_meissnerMonodromy hν₁ hν₂ h₁ h₂, ← hM, hdet, Periodic.one_add_exp_eq]
    have he := Real.exp_pos (-(c * T))
    nlinarith
  have hlt : 1 + M.det < |M.trace| := by
    rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨r, hr, hr1⟩ := Periodic.exists_real_eig_of_lt hlt
  have hsign := FrequencyLocking.mul_trace_pos h0 hr
  have hrneg : r < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hr' : r < -1 := by rw [abs_of_neg hrneg] at hr1; linarith
  obtain ⟨w, hw0, hw⟩ := Periodic.exists_real_eigvec hr
  obtain ⟨hfc, hfd, hf0⟩ := flow_solution (c := c) (ω₀ := ω₀) (ε := ε) hT w
  refine ⟨r, hr', hr, w, hw0, hw, ⟨_, hfc, hfd, hf0⟩, fun y hcont hy hy0 s hs => ?_⟩
  -- the Floquet law `y(t + T) = r y(t)`
  have hstep : ∀ t, 0 ≤ t → y (t + T) = r • y t := fun t ht => by
    rw [solution_add_period hT hcont hy ht, hy0, ← hM, hw, Matrix.mulVec_smul,
      solution_eq_flow hT hcont hy ht, hy0]
  have hpow : ∀ n : ℕ, M ^ n *ᵥ w = r ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul, pow_succ,
        mul_comm]
  have habs : 0 < |r| := abs_pos.mpr hrneg.ne
  -- the normalized component signals
  have hg : ∀ i : Fin 2, ContinuousOn
      (fun t => Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) (Ici 0) := by
    intro i
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine (continuous_apply i).comp_continuousOn (hcont.comp
      (continuous_const.add continuous_id).continuousOn fun t ht => ?_)
    exact show (0 : ℝ) ≤ s + t from add_nonneg hs ht
  have hanti : ∀ i : Fin 2, ∀ t, 0 ≤ t →
      Real.exp (-(Real.log |r| / T * (s + (t + T)))) * y (s + (t + T)) i =
        -(Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) := by
    intro i t ht
    rw [show s + (t + T) = (s + t) + T by ring, hstep _ (by linarith), Pi.smul_apply,
      smul_eq_mul, show -(Real.log |r| / T * (s + t + T)) =
        -(Real.log |r| / T * (s + t)) + -Real.log |r| by field_simp; ring, Real.exp_add,
      Real.exp_neg (Real.log |r|), Real.exp_log habs, abs_of_neg hrneg]
    field_simp
    rw [mul_div_cancel_left₀ _ hrneg.ne]
  refine ⟨fun i k => Signature.coeff_eq_zero_of_antiperiodic hT (hg i) (hanti i)
    ⟨k, by ring⟩, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  refine ⟨i, (Subharmonic.antiperiodic_ne_zero_iff hT ((hg i).mono Icc_subset_Ici_self)
    fun t ht => hanti i t ht.1).mp ?_⟩
  have hn1 : s ≤ (⌈s / T⌉₊ : ℝ) * T := by
    have := Nat.le_ceil (s / T)
    rwa [div_le_iff₀ hT] at this
  have hn2 : (⌈s / T⌉₊ : ℝ) * T < s + T := by
    have := Nat.ceil_lt_add_one (div_nonneg hs hT.le)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hT] at this
    linarith
  refine ⟨⌈s / T⌉₊ * T - s, ⟨by linarith, by linarith⟩, ?_⟩
  rw [show s + (⌈s / T⌉₊ * T - s) = ⌈s / T⌉₊ * T by ring, solution_nat_mul hT hcont hy, hy0,
    ← hM, hpow, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (pow_ne_zero _ (by linarith)) hi)

/-- **The tongue contains an interval of pump frequencies.** If the tongue condition
`τ(2π/Ω₀) < −2 cosh(2πc/Ω₀)` holds at a pump frequency `Ω₀ > 0`, it holds for every pump
frequency `Ω` with `|Ω − Ω₀| < δ`, for some `δ > 0` (and these `Ω` are positive). -/
@[tmio T, powerlib_foundation] theorem tongue_interval {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀)
    (hτ : reducedTrace ν₁ ν₂ (2 * Real.pi / Ω₀) <
      -(2 * Real.cosh (c * (2 * Real.pi / Ω₀)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ω : ℝ, |Ω - Ω₀| < δ → 0 < Ω ∧
      reducedTrace ν₁ ν₂ (2 * Real.pi / Ω) < -(2 * Real.cosh (c * (2 * Real.pi / Ω))) := by
  have hf : Continuous fun T : ℝ => reducedTrace ν₁ ν₂ T + 2 * Real.cosh (c * T) := by
    unfold reducedTrace; fun_prop
  have hper : ContinuousAt (fun Ω : ℝ => 2 * Real.pi / Ω) Ω₀ :=
    continuousAt_const.div continuousAt_id hΩ₀.ne'
  have hF : ContinuousAt
      (fun Ω : ℝ => reducedTrace ν₁ ν₂ (2 * Real.pi / Ω) +
        2 * Real.cosh (c * (2 * Real.pi / Ω))) Ω₀ :=
    hf.continuousAt.comp (f := fun Ω : ℝ => 2 * Real.pi / Ω) hper
  have hneg : ∀ᶠ Ω in 𝓝 Ω₀, reducedTrace ν₁ ν₂ (2 * Real.pi / Ω) +
      2 * Real.cosh (c * (2 * Real.pi / Ω)) < 0 :=
    hF.eventually_lt continuousAt_const (by linarith)
  have hpos : ∀ᶠ Ω in 𝓝 Ω₀, 0 < Ω := eventually_gt_nhds hΩ₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hneg.and hpos)
  refine ⟨δ, hδ, fun Ω hΩ => ?_⟩
  have h := hball (show dist Ω Ω₀ < δ by rwa [Real.dist_eq])
  exact ⟨h.2, by linarith [h.1]⟩

/-- **Locking on an interval of pump frequencies.** If the Meissner oscillator is in the
principal tongue at the pump frequency `Ω₀ > 0`, there is `δ > 0` such that for every pump
frequency `Ω` with `|Ω − Ω₀| < δ` (pump period `T = 2π/Ω`) the conclusion of `tongue_locked`
holds: a multiplier `r < −1` whose mode, envelope removed, has exactly half-integer content
`(k + ½)Ω` in every window — the response frequency follows the pump across the interval. -/
@[tmio T, powerlib_foundation] theorem tongue_interval_locked
    (hν₁ : ν₁ ^ 2 = ω₀ ^ 2 * (1 + ε) - c ^ 2) (hν₂ : ν₂ ^ 2 = ω₀ ^ 2 * (1 - ε) - c ^ 2)
    (h₁ : ν₁ ≠ 0) (h₂ : ν₂ ≠ 0) {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀)
    (hτ : reducedTrace ν₁ ν₂ (2 * Real.pi / Ω₀) <
      -(2 * Real.cosh (c * (2 * Real.pi / Ω₀)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ω : ℝ, |Ω - Ω₀| < δ → ∃ hT : 0 < 2 * Real.pi / Ω,
      ∃ r : ℝ, r < -1 ∧ ∃ w : Fin 2 → ℝ, w ≠ 0 ∧
      meissnerMonodromy c ω₀ ε (2 * Real.pi / Ω) *ᵥ w = r • w ∧
      ∀ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Ici 0) →
        (∀ t, 0 ≤ t → HasDerivWithinAt y
          (oscMatrix c (stiffness ω₀ ε (2 * Real.pi / Ω) t) *ᵥ y t) (Ici t) t) →
        y 0 = w → ∀ s, 0 ≤ s →
          (∀ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT)
            (fun t => Real.exp (-(Real.log |r| / (2 * Real.pi / Ω) * (s + t))) * y (s + t) i)
              (2 * k) = 0) ∧
          ∃ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT)
            (fun t => Real.exp (-(Real.log |r| / (2 * Real.pi / Ω) * (s + t))) * y (s + t) i)
              (2 * k + 1) ≠ 0 := by
  obtain ⟨δ, hδ, hI⟩ := tongue_interval hΩ₀ hτ
  refine ⟨δ, hδ, fun Ω hΩ => ?_⟩
  obtain ⟨hΩ, hτΩ⟩ := hI Ω hΩ
  have hT : 0 < 2 * Real.pi / Ω := by positivity
  obtain ⟨r, hr, -, w, hw0, hw, -, hlock⟩ := tongue_locked (ω₀ := ω₀) (ε := ε) hν₁ hν₂ h₁ h₂ hT hτΩ
  exact ⟨hT, r, hr, w, hw0, hw, hlock⟩

/-- **Locking around the tongue centre above threshold.** Let `ν₁, ν₂ > 0`, `c ≥ 0`, `ε ≥ 0` and
let the exact centre threshold hold, `√(ν₁ν₂)(ν₁ + ν₂) sinh(πc/(ν₁ + ν₂)) < ε ω₀² |sin θ₁|`,
`θ₁ = πν₁/(ν₁ + ν₂)` (`Meissner.centre_threshold_iff`). Then there is `δ > 0` such that the
oscillator is in the principal tongue, with the locked half-integer mode of `tongue_locked`, for
every pump frequency `Ω` with `|Ω − (ν₁ + ν₂)| < δ`. -/
@[tmio T, powerlib_foundation] theorem centre_interval_locked
    (hν₁ : ν₁ ^ 2 = ω₀ ^ 2 * (1 + ε) - c ^ 2) (hν₂ : ν₂ ^ 2 = ω₀ ^ 2 * (1 - ε) - c ^ 2)
    (h₁ : 0 < ν₁) (h₂ : 0 < ν₂) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hth : √(ν₁ * ν₂) * (ν₁ + ν₂) * Real.sinh (Real.pi * c / (ν₁ + ν₂)) <
      ε * ω₀ ^ 2 * |Real.sin (ν₁ * (2 * Real.pi / (ν₁ + ν₂)) / 2)|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ω : ℝ, |Ω - (ν₁ + ν₂)| < δ → ∃ hT : 0 < 2 * Real.pi / Ω,
      ∃ r : ℝ, r < -1 ∧ ∃ w : Fin 2 → ℝ, w ≠ 0 ∧
      meissnerMonodromy c ω₀ ε (2 * Real.pi / Ω) *ᵥ w = r • w ∧
      ∀ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Ici 0) →
        (∀ t, 0 ≤ t → HasDerivWithinAt y
          (oscMatrix c (stiffness ω₀ ε (2 * Real.pi / Ω) t) *ᵥ y t) (Ici t) t) →
        y 0 = w → ∀ s, 0 ≤ s →
          (∀ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT)
            (fun t => Real.exp (-(Real.log |r| / (2 * Real.pi / Ω) * (s + t))) * y (s + t) i)
              (2 * k) = 0) ∧
          ∃ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT)
            (fun t => Real.exp (-(Real.log |r| / (2 * Real.pi / Ω) * (s + t))) * y (s + t) i)
              (2 * k + 1) ≠ 0 := by
  have hs : 0 < ν₁ + ν₂ := by linarith
  set T₀ := 2 * Real.pi / (ν₁ + ν₂) with hT₀
  have hu := (centre_threshold_iff hν₁ hν₂ h₁ h₂ hc hε hT₀).mpr hth
  have hT0 : 0 < T₀ := by positivity
  rw [floquetUnstable_iff hν₁ hν₂ h₁.ne' h₂.ne' hc hT0, reducedTrace_centre h₁ h₂ hT₀] at hu
  have hnn : 0 ≤ (ν₁ - ν₂) ^ 2 / (ν₁ * ν₂) * Real.sin (ν₁ * T₀ / 2) ^ 2 := by positivity
  have hτ : reducedTrace ν₁ ν₂ (2 * Real.pi / (ν₁ + ν₂)) <
      -(2 * Real.cosh (c * (2 * Real.pi / (ν₁ + ν₂)))) := by
    rw [← hT₀, reducedTrace_centre h₁ h₂ hT₀]
    rw [abs_of_neg (by linarith)] at hu
    linarith
  exact tongue_interval_locked hν₁ hν₂ h₁.ne' h₂.ne' hs hτ

end powerlib.ParametricResonance.MeissnerTongue
