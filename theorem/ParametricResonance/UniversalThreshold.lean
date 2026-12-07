import theorem.Periodic.MeanTrace
import theorem.ParametricResonance.Wirtinger
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A frequency- and waveform-free threshold for parametric instability

For `m δ̈ + D δ̇ + K(t) δ = 0` with a stiffness that stays within `ε K̄` of a centre `K̄ > 0`
(`0 ≤ ε < 1`), a sustained oscillation — a nonzero periodic solution of any period, in particular
the harmonic (multiplier `+1`) and half-frequency (multiplier `−1`, antiperiodic) responses on the
boundaries of every instability tongue — requires `2ξ ≤ ε / √(1 − ε)` with
`ξ = D / (2 √(m K̄))`, whatever the pump frequency and the waveform of `K`. Multiplying the
equation by `δ̇` and by `δ` and integrating over a period gives `D ∫ δ̇² = −∫ (K − K̄) δ δ̇` and
`∫ K δ² = m ∫ δ̇²`; with `|K − K̄| ≤ εK̄`, `K ≥ (1 − ε)K̄` and `2|δ δ̇| ≤ λδ² + δ̇²/λ` the bound
follows. No derivative, no continuity and no periodicity of `K` is used, unlike the pump-work
bound of `theorem/ParametricResonance/Wirtinger.lean`: `K` only needs to be integrable, so the
stiffness may jump (square waves, two-level stiffness of any duty ratio). Solutions are then
continuous with continuous velocity and right derivatives; the right derivatives of
`m δ̇²/2 + K̄ δ²/2` and `m δ̇ δ + D δ²/2` are `−(D δ̇² + (K − K̄) δ δ̇)` and `−(K δ² − m δ̇²)`
wherever the equation holds, and the fundamental theorem of calculus for right derivatives (Mathlib
`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`) integrates them across the jumps. Only
the values at the two ends of the interval enter, so the bound holds for every solution on
`[0, L]` with `δ(L) = ±δ(0)`, `δ̇(L) = ±δ̇(0)`: periodic and antiperiodic boundary values.

The bound decides Floquet stability without any continuation in the modulation depth. A matrix `M`
is a period map of the switched system when every initial state `w` has a solution on `[0, T]`
with `y(T) = M w`; Liouville's formula holds for such solutions (the Wronskian has right
derivative `−(D/m) W`), so `det M = e^{−DT/m} < 1`, a multiplier with `|μ| ≥ 1` is real, `μ = r`,
its real mode has `y(T) = r y(0)`, and `e^{−λt} y`, `λ = ln |r| / T ≥ 0`, has periodic or
antiperiodic boundary values for `m ÿ + (D + 2mλ) ẏ + (K + Dλ + mλ²) y = 0`, an oscillator with
more damping, a larger centre stiffness and the same deviation `εK̄`, for which the threshold is
violated a fortiori. Hence below the threshold every period map is Schur stable, for every pump
period and every waveform; for a continuous periodic `K` the monodromy is such a period map. In
the region `ξ > 0`, `ε / √(1 − ε) < 2ξ` the frozen small-signal analysis and the Floquet analysis
agree. This region is not the largest waveform-free one: a common quadratic Lyapunov function
gives Schur stability for every period and waveform under the strictly weaker condition
`2ε / (√(1 + ε) + √(1 − ε)) < 2ξ`, which is exact among quadratic certificates
(`RobustVsUniversal.quadratic_schurStable`, `quadratic_threshold_converse`,
`universal_lt_quadratic` in `theorem/ParametricResonance/RobustVsUniversal.lean`).

Scope.
* The scalar real equation `m δ̈ + D δ̇ + K(t) δ = 0`, continuous time, constants `m > 0` and `D`,
  an interval-integrable stiffness on `[0, L]` with `|K(t) − K̄| ≤ η < K̄` (absolute form) or
  `|K(t) − K̄| ≤ ε K̄`, `0 ≤ ε < 1` (relative form) on `[0, L]`. Switched solutions: `δ` and `δ̇`
  continuous on `[0, L]`, right derivatives `δ̇` of `δ` and `δ̈` of `δ̇` on `(0, L)` (written out),
  the equation on `(0, L)`; at the jumps of `K` the acceleration `δ̈` jumps. The smooth forms
  (`damping_le_of_periodic`, `damping_le_of_antiperiodic`) take a continuous `K` and solutions
  twice differentiable on `ℝ`; they need only the periodicity of `δ`, not that of `K`.
* The Floquet statements use the state `(δ, δ̇)` and `ẏ = oscMatrix (D/(2m)) (K(t)/m) y`
  (`theorem/Periodic/TwoStateBoundary.lean`): a period map is a real `2 × 2` matrix `M` with
  `y(T) = M y(0)` along a right-differentiable solution on `[0, T]` from every initial state
  (written out); for a continuous `T`-periodic `K`, `T > 0`, the monodromy matrix `monodromy _ T 0`.
  Multipliers: the complex spectrum; `LTI.SchurStable` (every multiplier inside the unit circle).
  The frozen small-signal matrices are `oscMatrix (D/(2m)) (K(t)/m)` at fixed `t`.
* Comparisons: the sinusoidal modulation `K = K̄ (1 + ε cos Ωt)` of
  `Wirtinger.pump_amplitude_cos`, and the square-wave Meissner oscillator of
  `theorem/ParametricResonance/Meissner.lean` at the centre of its principal tongue
  (`meissner_centre_above_universal`, an algebraic comparison). The two-level and square-wave
  instances of the switched bound are
  `theorem/ParametricResonance/UniversalThresholdPiecewise.lean`.
* Generic mathematics; no model family.

Source: the energy mechanism of parametric oscillations (Landau–Lifshitz, *Mechanics* §27: the
pump work of the varying parameter must balance the dissipation) and the period identities of the
damped Hill equation obtained with the multipliers `δ̇` and `δ`; the two-state Floquet boundary
`Periodic.schurStable_iff_abs_trace_lt`, `Periodic.exists_real_eig_of_le` and the real
eigenvectors `Periodic.exists_real_eigvec` of `theorem/Periodic/TwoStateBoundary.lean` and
`theorem/Periodic/MeanTrace.lean`; the necessary bounds `Wirtinger.pump_amplitude_cos` and
`Meissner.centre_threshold_lower` compared here.

Sharpenings.
* The Wirtinger bound `|ε| ≥ DΩ/(2K̄)` needs a sinusoidal (differentiable) modulation and a
  half-frequency solution; the universal bound needs neither, holds for the periodic (`+1`)
  responses too and, unlike either necessary bound, gives a sufficient stability condition for
  every pump frequency. Where both apply, the Wirtinger bound is the sharper one exactly when
  `Ω ≥ 2ω₀ √(1 − ε)`, `ω₀ = √(K̄/m)` (`wirtinger_le_universal_iff`), so near the principal
  resonance `Ω = 2ω₀`; for slower pumps the universal bound is sharper. At small `ε` the
  universal threshold reads `ε ≳ 2ξ`, half of the first-order Mathieu threshold `ε ≈ 4ξ` of the
  principal tongue: it is a guaranteed stability margin, not the tongue boundary.

Results.
* `boundary_identities` — `∫₀ᴸ (D δ̇² + (K − K̄) δ δ̇) = 0` and `∫₀ᴸ (K δ² − m δ̇²) = 0` for a
  right-differentiable solution with `δ(L) = sδ(0)`, `δ̇(L) = sδ̇(0)`, `s² = 1`, integrable `K`.
* `damping_le_of_boundary` — `|K − K̄| ≤ η < K̄` on `[0, L]`: a nonzero such solution forces
  `D √(K̄ − η) ≤ η √m`; `damping_le_of_boundary_rel` — relative form `D ≤ ε √(m K̄) / √(1 − ε)`.
* `damping_le_of_periodic`, `damping_le_of_antiperiodic` — continuous `K`, `|K − K̄| ≤ εK̄`: a
  nonzero periodic or antiperiodic solution forces `D ≤ ε √(m K̄) / √(1 − ε)`, i.e.
  `2ξ ≤ ε / √(1 − ε)` (the case `s = ±1` of `damping_le_of_boundary_rel`).
* `det_periodMap_eq` — Liouville for switched solutions: a period map has `det M = e^{−2cT}`.
* `schurStable_of_threshold_piecewise` — `ε / √(1 − ε) < D / √(m K̄)`: every period map of every
  integrable stiffness with `|K − K̄| ≤ εK̄` on `[0, T]` is Schur stable.
* `schurStable_of_threshold` — the same for the monodromy of every continuous `T`-periodic `K`,
  every period `T > 0`; `schurStable_of_threshold_waveform` — the same for `K = K̄ (1 + s p(t))`,
  every waveform `|p| ≤ 1`, every period and every depth `|s| ≤ ε`.
* `levels_agree_of_threshold` — in that region the frozen matrices are Hurwitz at every instant,
  the multipliers lie inside the unit circle, and `‖Φ(t, s)‖ ≤ C e^{−β(t − s)}`.
* `sinusoidal_necessary` — for `K = K̄ (1 + ε cos Ωt)` a nonzero half-frequency solution satisfies
  both `DΩ/(2K̄) ≤ |ε|` and `D ≤ |ε| √(m K̄) / √(1 − |ε|)`.
* `wirtinger_le_universal_iff` — `2K̄ε/Ω ≤ ε √(m K̄)/√(1 − ε)` iff `2 √(K̄/m) √(1 − ε) ≤ Ω`.
* `meissner_centre_above_universal` — at the centre of the principal Meissner tongue
  (`Ω = ν₁ + ν₂`) instability requires `π c √(ν₁ν₂) < ε ω₀²`, and for `2c² ≤ ω₀²(1 − ε)` this
  exact threshold dominates the universal one: `2 c ω₀ √(1 − ε) ≤ π c √(ν₁ν₂)`.

Corrections.
* The smooth copies of the energy layer (`period_identities`, the absolute bound
  `damping_le_of_abs_le`, and a separate proof of `schurStable_of_threshold` through
  `Periodic.damped_boundary` and `Periodic.real_mode_add_period`) are removed: the switched forms
  (formerly `PiecewiseThreshold.boundary_identities`, `PiecewiseThreshold.damping_le_of_boundary`,
  `PiecewiseThreshold.damping_le_of_boundary_rel`, `PiecewiseThreshold.det_periodMap_eq`,
  `PiecewiseThreshold.schurStable_of_threshold_piecewise`) moved here and cover them.
-/

noncomputable section
namespace powerlib.ParametricResonance.UniversalThreshold

open Set Function Matrix
open powerlib.Periodic
open scoped Matrix.Norms.Operator

/-! ## The energy identities and the bound for sustained oscillations -/

section Bound

open MeasureTheory

variable {m D Kbar η L s : ℝ} {K δ δ' δ'' : ℝ → ℝ}

/-- **The boundary identities.** For a solution of `m δ̈ + D δ̇ + K(t) δ = 0` on `[0, L]` with an
integrable stiffness, continuous `δ`, `δ̇`, right derivatives on `(0, L)` and boundary values
`δ(L) = sδ(0)`, `δ̇(L) = sδ̇(0)`, `s² = 1` (periodic or antiperiodic):
`∫₀ᴸ (D δ̇² + (K − K̄) δ δ̇) = 0` and `∫₀ᴸ (K δ² − m δ̇²) = 0`. -/
@[tmio T, powerlib_foundation] theorem boundary_identities (hL : 0 ≤ L)
    (hδc : ContinuousOn δ (Icc 0 L)) (hδ'c : ContinuousOn δ' (Icc 0 L))
    (hδ : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ (δ' t) (Ici t) t)
    (hδ' : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ' (δ'' t) (Ici t) t)
    (hK : IntervalIntegrable K volume 0 L)
    (heq : ∀ t ∈ Ioo 0 L, m * δ'' t + D * δ' t + K t * δ t = 0)
    (hs : s ^ 2 = 1) (hb : δ L = s * δ 0) (hb' : δ' L = s * δ' 0) (Kbar : ℝ) :
    ∫ t in (0 : ℝ)..L, (D * δ' t ^ 2 + (K t - Kbar) * δ t * δ' t) = 0 ∧
      ∫ t in (0 : ℝ)..L, (K t * δ t ^ 2 - m * δ' t ^ 2) = 0 := by
  have hu : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL
  have hδδ' : ContinuousOn (fun t => δ t * δ' t) (uIcc 0 L) := hu ▸ hδc.mul hδ'c
  have hδ2 : ContinuousOn (fun t => δ t ^ 2) (uIcc 0 L) := hu ▸ hδc.pow 2
  constructor
  · -- `D δ̇² + (K − K̄) δ δ̇ = −(d/dt)(m δ̇²/2 + K̄ δ²/2)` from the right
    have hG : ∀ t ∈ Ioo 0 L, HasDerivWithinAt (fun t => -(m / 2 * δ' t ^ 2 + Kbar / 2 * δ t ^ 2))
        (D * δ' t ^ 2 + (K t - Kbar) * δ t * δ' t) (Ioi t) t := by
      intro t ht
      have h := ((((hδ' t ht).fun_pow 2).const_mul (m / 2)).add
        (((hδ t ht).fun_pow 2).const_mul (Kbar / 2))).neg
      have h' := h.mono (Ioi_subset_Ici_self)
      convert h' using 1
      have := heq t ht
      simp only [Nat.cast_ofNat]
      linear_combination (δ' t) * this
    have hint : IntervalIntegrable (fun t => D * δ' t ^ 2 + (K t - Kbar) * δ t * δ' t)
        volume 0 L := by
      refine IntervalIntegrable.add ?_ ?_
      · exact ContinuousOn.intervalIntegrable (hu ▸ (hδ'c.pow 2).const_smul D)
      · have h := (hK.sub (intervalIntegrable_const :
          IntervalIntegrable (fun _ => Kbar) volume 0 L)).mul_continuousOn hδδ'
        exact h.congr fun t _ => by ring
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL (by fun_prop) hG hint]
    simp only [hb, hb', mul_pow, hs, one_mul, sub_self]
  · -- `K δ² − m δ̇² = −(d/dt)(m δ̇ δ + D δ²/2)` from the right
    have hH : ∀ t ∈ Ioo 0 L, HasDerivWithinAt (fun t => -(m * (δ' t * δ t) + D / 2 * δ t ^ 2))
        (K t * δ t ^ 2 - m * δ' t ^ 2) (Ioi t) t := by
      intro t ht
      have h := (((((hδ' t ht).mul (hδ t ht)).const_mul m).add
        (((hδ t ht).fun_pow 2).const_mul (D / 2)))).neg
      have h' := h.mono (Ioi_subset_Ici_self)
      convert h' using 1
      have := heq t ht
      simp only [Nat.cast_ofNat]
      linear_combination (δ t) * this
    have hint : IntervalIntegrable (fun t => K t * δ t ^ 2 - m * δ' t ^ 2) volume 0 L := by
      refine IntervalIntegrable.sub (hK.mul_continuousOn hδ2) ?_
      exact ContinuousOn.intervalIntegrable (hu ▸ (hδ'c.pow 2).const_smul m)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL (by fun_prop) hH hint]
    rw [hb, hb']
    linear_combination (-(m * (δ' 0 * δ 0)) - D / 2 * δ 0 ^ 2) * hs

/-- The squared core bound for switched solutions with periodic or antiperiodic boundary values:
`D > 0`, `|K − K̄| ≤ η < K̄` on `[0, L]` and a nonzero solution give `D² (K̄ − η) ≤ η² m`. -/
@[tmio T, powerlib_foundation] private theorem sq_damping_le (hm : 0 < m) (hη : 0 ≤ η)
    (hηK : η < Kbar) (hL : 0 < L)
    (hδc : ContinuousOn δ (Icc 0 L)) (hδ'c : ContinuousOn δ' (Icc 0 L))
    (hδ : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ (δ' t) (Ici t) t)
    (hδ' : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ' (δ'' t) (Ici t) t)
    (hK : IntervalIntegrable K volume 0 L)
    (heq : ∀ t ∈ Ioo 0 L, m * δ'' t + D * δ' t + K t * δ t = 0)
    (hs : s ^ 2 = 1) (hb : δ L = s * δ 0) (hb' : δ' L = s * δ' 0)
    (hne : ∃ t ∈ Icc 0 L, δ t ≠ 0) (hdev : ∀ t ∈ Icc 0 L, |K t - Kbar| ≤ η) (hD : 0 < D) :
    D ^ 2 * (Kbar - η) ≤ η ^ 2 * m := by
  have hu : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL.le
  obtain ⟨h1, h2⟩ := boundary_identities hL.le hδc hδ'c hδ hδ' hK heq hs hb hb' Kbar
  set I0 := ∫ t in (0 : ℝ)..L, δ t ^ 2 with hI0
  set I1 := ∫ t in (0 : ℝ)..L, δ' t ^ 2 with hI1
  have hI0pos : 0 < I0 := by
    obtain ⟨t, ht, hδt⟩ := hne
    exact intervalIntegral.integral_pos hL (hδc.pow 2) (fun x _ => sq_nonneg _)
      ⟨t, ht, by positivity⟩
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun f hf => ContinuousOn.intervalIntegrable (hu ▸ hf)
  have hKd : IntervalIntegrable (fun t => (K t - Kbar) * δ t * δ' t) volume 0 L := by
    have h := (hK.sub (intervalIntegrable_const : IntervalIntegrable (fun _ => Kbar) volume 0 L))
      |>.mul_continuousOn (hu ▸ hδc.mul hδ'c : ContinuousOn (fun t => δ t * δ' t) (uIcc 0 L))
    exact h.congr fun t _ => by ring
  have hKδ : IntervalIntegrable (fun t => K t * δ t ^ 2) volume 0 L :=
    hK.mul_continuousOn (hu ▸ hδc.pow 2 : ContinuousOn (fun t => δ t ^ 2) (uIcc 0 L))
  -- `D I₁ = −∫ (K − K̄) δ δ̇` and `∫ K δ² = m I₁`
  have hDI : D * I1 = -∫ t in (0 : ℝ)..L, (K t - Kbar) * δ t * δ' t := by
    rw [intervalIntegral.integral_add (hc _ (by fun_prop)) hKd,
      intervalIntegral.integral_const_mul] at h1
    linarith
  have hKI : ∫ t in (0 : ℝ)..L, K t * δ t ^ 2 = m * I1 := by
    rw [intervalIntegral.integral_sub hKδ (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul] at h2
    linarith
  -- `(K̄ − η) I₀ ≤ m I₁`
  have hlow : (Kbar - η) * I0 ≤ m * I1 := by
    rw [← hKI, hI0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le (hc _ (by fun_prop)) hKδ fun t ht => ?_
    have := (abs_le.mp (hdev t ht)).1
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hI1pos : 0 < I1 := by
    have : 0 < (Kbar - η) * I0 := mul_pos (by linarith) hI0pos
    nlinarith
  rcases hη.eq_or_lt with hη0 | hηpos
  · -- no modulation: `D I₁ = 0`
    subst hη0
    have hz : ∫ t in (0 : ℝ)..L, (K t - Kbar) * δ t * δ' t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hL.le] at ht
        have := hdev t ht
        rw [abs_nonpos_iff, sub_eq_zero] at this
        simp only [this, sub_self, zero_mul]
    rw [hz, neg_zero] at hDI
    nlinarith
  · -- AM–GM with the weight `λ = D (K̄ − η) / (η m)`
    set lam := D * (Kbar - η) / (η * m) with hlam
    have hlampos : 0 < lam := by
      have : 0 < Kbar - η := by linarith
      positivity
    have hpt : ∀ t ∈ Icc 0 L, -((K t - Kbar) * δ t * δ' t) ≤
        η / 2 * (lam * δ t ^ 2 + δ' t ^ 2 / lam) := by
      intro t ht
      have hab : -((K t - Kbar) * δ t * δ' t) ≤ η * |δ t * δ' t| := by
        calc -((K t - Kbar) * δ t * δ' t) ≤ |(K t - Kbar) * δ t * δ' t| := neg_le_abs _
          _ = |K t - Kbar| * |δ t * δ' t| := by rw [mul_assoc, abs_mul]
          _ ≤ η * |δ t * δ' t| := mul_le_mul_of_nonneg_right (hdev t ht) (abs_nonneg _)
      have hamgm : 2 * |δ t * δ' t| ≤ lam * δ t ^ 2 + δ' t ^ 2 / lam := by
        rw [abs_mul, ← sq_abs (δ t), ← sq_abs (δ' t)]
        have key : 2 * (|δ t| * |δ' t|) * lam ≤
            (lam * |δ t| ^ 2 + |δ' t| ^ 2 / lam) * lam := by
          rw [add_mul, div_mul_cancel₀ _ hlampos.ne']
          nlinarith [sq_nonneg (lam * |δ t| - |δ' t|)]
        exact le_of_mul_le_mul_right key hlampos
      nlinarith
    have hint_le : -∫ t in (0 : ℝ)..L, (K t - Kbar) * δ t * δ' t ≤
        η / 2 * (lam * I0 + I1 / lam) := by
      rw [← intervalIntegral.integral_neg]
      have := intervalIntegral.integral_mono_on hL.le hKd.neg
        (hc (fun t => η / 2 * (lam * δ t ^ 2 + δ' t ^ 2 / lam)) (by fun_prop)) hpt
      refine this.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hc _ (by fun_prop)) (hc _ (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div]
    have hmain : D * I1 ≤ η / 2 * (lam * I0 + I1 / lam) := hDI ▸ hint_le
    have hKη : 0 < Kbar - η := by linarith
    have hI0le : I0 ≤ m * I1 / (Kbar - η) := by rw [le_div_iff₀ hKη]; linarith
    have hstep : D * I1 ≤ η / 2 * (lam * (m * I1 / (Kbar - η)) + I1 / lam) := by
      refine hmain.trans ?_
      gcongr
    have hval : η / 2 * (lam * (m * I1 / (Kbar - η)) + I1 / lam) =
        (D / 2 + η ^ 2 * m / (2 * D * (Kbar - η))) * I1 := by
      rw [hlam]
      field_simp
    rw [hval] at hstep
    have hD' : D ≤ D / 2 + η ^ 2 * m / (2 * D * (Kbar - η)) := le_of_mul_le_mul_right hstep hI1pos
    have : D / 2 ≤ η ^ 2 * m / (2 * D * (Kbar - η)) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith

/-- **The universal bound for switched solutions (absolute deviation).** A nonzero solution of
`m δ̈ + D δ̇ + K(t) δ = 0` on `[0, L]` (`m > 0`, `L > 0`, `K` integrable with
`|K − K̄| ≤ η < K̄` on `[0, L]`, `δ` and `δ̇` continuous with right derivatives on `(0, L)`, the
stiffness and the acceleration may jump) with periodic or antiperiodic boundary values
`δ(L) = sδ(0)`, `δ̇(L) = sδ̇(0)`, `s² = 1`, forces `D √(K̄ − η) ≤ η √m`. -/
@[tmio T, powerlib_foundation] theorem damping_le_of_boundary (hm : 0 < m) (hη : 0 ≤ η)
    (hηK : η < Kbar) (hL : 0 < L)
    (hδc : ContinuousOn δ (Icc 0 L)) (hδ'c : ContinuousOn δ' (Icc 0 L))
    (hδ : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ (δ' t) (Ici t) t)
    (hδ' : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ' (δ'' t) (Ici t) t)
    (hK : IntervalIntegrable K volume 0 L)
    (heq : ∀ t ∈ Ioo 0 L, m * δ'' t + D * δ' t + K t * δ t = 0)
    (hs : s ^ 2 = 1) (hb : δ L = s * δ 0) (hb' : δ' L = s * δ' 0)
    (hne : ∃ t ∈ Icc 0 L, δ t ≠ 0) (hdev : ∀ t ∈ Icc 0 L, |K t - Kbar| ≤ η) :
    D * √(Kbar - η) ≤ η * √m := by
  rcases le_or_gt D 0 with hD | hD
  · have h1 : 0 ≤ η * √m := by positivity
    have h2 : D * √(Kbar - η) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD (Real.sqrt_nonneg _)
    linarith
  · have h := sq_damping_le hm hη hηK hL hδc hδ'c hδ hδ' hK heq hs hb hb' hne hdev hD
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hm.le]
    exact h

variable {ε : ℝ}

/-- **The universal threshold for piecewise-continuous stiffness.** For `m > 0`, `K̄ > 0`,
`0 ≤ ε < 1` and an integrable stiffness with `|K(t) − K̄| ≤ εK̄` on `[0, L]` (any number of
jumps), a nonzero switched solution with periodic or antiperiodic boundary values on `[0, L]`
forces `D ≤ ε √(m K̄) / √(1 − ε)`, i.e. `2ξ ≤ ε / √(1 − ε)`, `ξ = D / (2√(m K̄))`. -/
@[tmio T, powerlib_foundation] theorem damping_le_of_boundary_rel (hm : 0 < m) (hKbar : 0 < Kbar)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hL : 0 < L)
    (hδc : ContinuousOn δ (Icc 0 L)) (hδ'c : ContinuousOn δ' (Icc 0 L))
    (hδ : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ (δ' t) (Ici t) t)
    (hδ' : ∀ t ∈ Ioo 0 L, HasDerivWithinAt δ' (δ'' t) (Ici t) t)
    (hK : IntervalIntegrable K volume 0 L)
    (heq : ∀ t ∈ Ioo 0 L, m * δ'' t + D * δ' t + K t * δ t = 0)
    (hs : s ^ 2 = 1) (hb : δ L = s * δ 0) (hb' : δ' L = s * δ' 0)
    (hne : ∃ t ∈ Icc 0 L, δ t ≠ 0) (hdev : ∀ t ∈ Icc 0 L, |K t - Kbar| ≤ ε * Kbar) :
    D ≤ ε * √(m * Kbar) / √(1 - ε) := by
  have h := damping_le_of_boundary hm (mul_nonneg hε hKbar.le) (by nlinarith) hL hδc hδ'c hδ hδ'
    hK heq hs hb hb' hne hdev
  rw [show Kbar - ε * Kbar = Kbar * (1 - ε) by ring, Real.sqrt_mul hKbar.le] at h
  have hs' : 0 < √Kbar := Real.sqrt_pos.mpr hKbar
  have hsq : √Kbar * √Kbar = Kbar := Real.mul_self_sqrt hKbar.le
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), Real.sqrt_mul hm.le]
  refine le_of_mul_le_mul_left ?_ hs'
  calc √Kbar * (D * √(1 - ε)) = D * (√Kbar * √(1 - ε)) := by ring
    _ ≤ ε * Kbar * √m := h
    _ = √Kbar * (ε * (√m * √Kbar)) := by
      rw [show ε * Kbar * √m = ε * (√Kbar * √Kbar) * √m by rw [hsq]]; ring

/-- **The universal threshold.** For `m > 0`, `K̄ > 0`, `0 ≤ ε < 1` and a continuous stiffness
with `|K(t) − K̄| ≤ ε K̄`, a nonzero `L`-periodic solution of `m δ̈ + D δ̇ + K(t) δ = 0` (any
period `L > 0`, any waveform of `K`, no periodicity of `K`) forces
`D ≤ ε √(m K̄) / √(1 − ε)`, i.e. `2ξ ≤ ε / √(1 − ε)` with `ξ = D / (2 √(m K̄))`: the case `s = 1`
of `damping_le_of_boundary_rel` on `[0, L]`. -/
@[tmio T, powerlib_foundation] theorem damping_le_of_periodic (hm : 0 < m) (hKbar : 0 < Kbar)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hL : 0 < L) (hδ : ∀ t, HasDerivAt δ (δ' t) t)
    (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t) (hK : Continuous K)
    (heq : ∀ t, m * δ'' t + D * δ' t + K t * δ t = 0) (hper : Periodic δ L)
    (hne : ∃ t, δ t ≠ 0) (hdev : ∀ t, |K t - Kbar| ≤ ε * Kbar) :
    D ≤ ε * √(m * Kbar) / √(1 - ε) := by
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (hδ t).continuousAt
  have hδ'c : Continuous δ' := continuous_iff_continuousAt.2 fun t => (hδ' t).continuousAt
  have hper' : Periodic δ' L := EnergyBalance.periodic_of_hasDerivAt hδ hper
  obtain ⟨t, ht⟩ := hne
  obtain ⟨u, hu, hut⟩ := hper.exists_mem_Ico₀ hL t
  exact damping_le_of_boundary_rel (s := 1) hm hKbar hε hε1 hL hδc.continuousOn hδ'c.continuousOn
    (fun t _ => (hδ t).hasDerivWithinAt) (fun t _ => (hδ' t).hasDerivWithinAt)
    (hK.intervalIntegrable _ _) (fun t _ => heq t) (one_pow 2) (by simpa using hper 0)
    (by simpa using hper' 0) ⟨u, Ico_subset_Icc_self hu, hut ▸ ht⟩ (fun t _ => hdev t)

/-- Antiperiodic solutions (multiplier `−1`, sustained oscillation at half the pump frequency)
are `2L`-periodic and obey the same bound `D ≤ ε √(m K̄) / √(1 − ε)`. -/
@[tmio T, powerlib_foundation] theorem damping_le_of_antiperiodic (hm : 0 < m)
    (hKbar : 0 < Kbar) (hε : 0 ≤ ε) (hε1 : ε < 1) (hL : 0 < L) (hδ : ∀ t, HasDerivAt δ (δ' t) t)
    (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t) (hK : Continuous K)
    (heq : ∀ t, m * δ'' t + D * δ' t + K t * δ t = 0) (hanti : Antiperiodic δ L)
    (hne : ∃ t, δ t ≠ 0) (hdev : ∀ t, |K t - Kbar| ≤ ε * Kbar) :
    D ≤ ε * √(m * Kbar) / √(1 - ε) :=
  damping_le_of_periodic hm hKbar hε hε1 (by positivity) hδ hδ' hK heq hanti.periodic_two_mul
    hne hdev

end Bound

/-! ## Period maps of switched oscillators -/

section Floquet

open MeasureTheory Filter Topology

variable {c T : ℝ} {k : ℝ → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}

@[tmio T, powerlib_foundation] private theorem components {κ : ℝ} {y : ℝ → Fin 2 → ℝ} {t : ℝ}
    {S : Set ℝ} (h : HasDerivWithinAt y (oscMatrix c κ *ᵥ y t) S t) :
    HasDerivWithinAt (fun t => y t 0) (y t 1) S t ∧
      HasDerivWithinAt (fun t => y t 1) (-κ * y t 0 - 2 * c * y t 1) S t := by
  have h0 := hasDerivWithinAt_pi.1 h 0
  have h1 := hasDerivWithinAt_pi.1 h 1
  refine ⟨h0.congr_deriv ?_, h1.congr_deriv ?_⟩
  · simp [oscMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [oscMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **Liouville's formula for switched solutions.** If every initial state `w` has a solution of
`ẏ = oscMatrix c (k t) y` on `[0, T]` (continuous, right derivatives on `[0, T)`, `k` arbitrary)
with `y(T) = M w`, then `det M = e^{−2cT}`: the Wronskian of two solutions has right derivative
`−2c W` (Mathlib `constant_of_has_deriv_right_zero` for `e^{2ct} W`). -/
@[tmio T, powerlib_foundation] theorem det_periodMap_eq (hT : 0 ≤ T)
    (hsol : ∀ w : Fin 2 → ℝ, ∃ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt y (oscMatrix c (k t) *ᵥ y t) (Ici t) t) ∧
      y 0 = w ∧ y T = M *ᵥ w) :
    M.det = Real.exp (-(2 * c) * T) := by
  obtain ⟨y, hyc, hyd, hy0, hyT⟩ := hsol ![1, 0]
  obtain ⟨z, hzc, hzd, hz0, hzT⟩ := hsol ![0, 1]
  set F : ℝ → ℝ := fun t =>
    Real.exp (2 * c * t) * (y t 0 * z t 1 - y t 1 * z t 0) with hF
  have hFc : ContinuousOn F (Icc 0 T) := by
    have h0 : ContinuousOn (fun t => y t 0) (Icc 0 T) := (continuous_apply 0).comp_continuousOn hyc
    have h1 : ContinuousOn (fun t => y t 1) (Icc 0 T) := (continuous_apply 1).comp_continuousOn hyc
    have g0 : ContinuousOn (fun t => z t 0) (Icc 0 T) := (continuous_apply 0).comp_continuousOn hzc
    have g1 : ContinuousOn (fun t => z t 1) (Icc 0 T) := (continuous_apply 1).comp_continuousOn hzc
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((h0.mul g1).sub (h1.mul g0))
  have hFd : ∀ t ∈ Ico 0 T, HasDerivWithinAt F 0 (Ici t) t := by
    intro t ht
    obtain ⟨a0, a1⟩ := components (hyd t ht)
    obtain ⟨b0, b1⟩ := components (hzd t ht)
    have he : HasDerivWithinAt (fun t => Real.exp (2 * c * t))
        (Real.exp (2 * c * t) * (2 * c)) (Ici t) t := by
      have := ((hasDerivAt_id t).const_mul (2 * c)).exp
      simpa using this.hasDerivWithinAt
    have h := he.fun_mul ((a0.fun_mul b1).fun_sub (a1.fun_mul b0))
    convert h using 1
    ring
  have hconst := constant_of_has_deriv_right_zero hFc hFd T ⟨hT, le_rfl⟩
  have hF0 : F 0 = 1 := by simp [hF, hy0, hz0]
  have hFT : F T = Real.exp (2 * c * T) * M.det := by
    simp only [hF, hyT, hzT, Matrix.det_fin_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hF0, hFT] at hconst
  have he : Real.exp (-(2 * c) * T) * Real.exp (2 * c * T) = 1 := by
    rw [← Real.exp_add]; simp
  calc M.det = Real.exp (-(2 * c) * T) * (Real.exp (2 * c * T) * M.det) := by
        rw [← mul_assoc, he, one_mul]
    _ = Real.exp (-(2 * c) * T) := by rw [hconst, mul_one]

variable {m D Kbar ε : ℝ} {K : ℝ → ℝ}

/-- **Stable at every pump frequency, for every switched waveform.** Let `m > 0`, `K̄ > 0`,
`0 ≤ ε < 1` and `ε / √(1 − ε) < 2ξ`, `2ξ = D / √(m K̄)`. For every period `T > 0`, every
interval-integrable stiffness with `|K(t) − K̄| ≤ εK̄` on `[0, T]` (any number of jumps) and every
period map `M` of `m δ̈ + D δ̇ + K(t) δ = 0` (state `(δ, δ̇)`, `oscMatrix (D/(2m)) (K/m)`; every
initial state `w` has a right-differentiable solution on `[0, T]` with `y(T) = M w`), every
multiplier lies strictly inside the unit circle.

Proof: `det M = e^{−DT/m} < 1` (`det_periodMap_eq`), so a multiplier with `|μ| ≥ 1` is real,
`μ = r`, with a real eigenvector `w`; along its solution `y(T) = r y(0)`, and
`e^{−λt} y`, `λ = ln |r| / T ≥ 0`, has periodic or antiperiodic boundary values on `[0, T]` for
`m ÿ + (D + 2mλ) ẏ + (K + Dλ + mλ²) y = 0`, whose stiffness deviates from its centre
`K̄ + Dλ + mλ²` by at most `εK̄`; the switched bound contradicts the threshold. -/
@[tmio T, powerlib_foundation] theorem schurStable_of_threshold_piecewise (hm : 0 < m)
    (hKbar : 0 < Kbar) (hε : 0 ≤ ε) (hε1 : ε < 1) (hξ : ε / √(1 - ε) < D / √(m * Kbar))
    (hT : 0 < T) (hK : IntervalIntegrable K volume 0 T)
    (hdev : ∀ t ∈ Icc 0 T, |K t - Kbar| ≤ ε * Kbar)
    (hsol : ∀ w : Fin 2 → ℝ, ∃ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt y (oscMatrix (D / (2 * m)) (K t / m) *ᵥ y t) (Ici t) t) ∧
      y 0 = w ∧ y T = M *ᵥ w) :
    LTI.SchurStable M := by
  have hs1 : 0 < √(1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < √(m * Kbar) := Real.sqrt_pos.mpr (by positivity)
  have hcross : ε * √(m * Kbar) < D * √(1 - ε) := by
    rw [div_lt_div_iff₀ hs1 hs2] at hξ; linarith
  have hD : 0 < D := by
    have : 0 ≤ ε * √(m * Kbar) := by positivity
    by_contra hD; push Not at hD
    nlinarith
  have hdet : M.det < 1 := by
    rw [det_periodMap_eq hT.le hsol, Real.exp_lt_one_iff]
    have : 0 < 2 * (D / (2 * m)) * T := by positivity
    linarith
  rw [Periodic.schurStable_iff_abs_trace_lt hdet]
  by_contra hle
  push Not at hle
  obtain ⟨r, hr, hr1⟩ := Periodic.exists_real_eig_of_le hle
  obtain ⟨w, hw0, hw⟩ := Periodic.exists_real_eigvec hr
  obtain ⟨y, hyc, hyd, hy0, hyT⟩ := hsol w
  rw [hw] at hyT
  have hr0 : r ≠ 0 := by rintro h; rw [h, abs_zero] at hr1; linarith
  have habs : 0 < |r| := abs_pos.mpr hr0
  set lam := Real.log |r| / T with hlam
  have hlam0 : 0 ≤ lam := div_nonneg (Real.log_nonneg hr1) hT.le
  have hexpT : Real.exp (-(lam * T)) = |r|⁻¹ := by
    rw [hlam, div_mul_cancel₀ _ hT.ne', Real.exp_neg, Real.exp_log habs]
  -- the components of the real mode
  set δ : ℝ → ℝ := fun t => y t 0
  set δ' : ℝ → ℝ := fun t => y t 1
  set δ'' : ℝ → ℝ := fun t => -(K t / m) * y t 0 - 2 * (D / (2 * m)) * y t 1
  have hδc : ContinuousOn δ (Icc 0 T) := (continuous_apply 0).comp_continuousOn hyc
  have hδ'c : ContinuousOn δ' (Icc 0 T) := (continuous_apply 1).comp_continuousOn hyc
  have hδ : ∀ t ∈ Ico 0 T, HasDerivWithinAt δ (δ' t) (Ici t) t := fun t ht =>
    (components (hyd t ht)).1
  have hδ' : ∀ t ∈ Ico 0 T, HasDerivWithinAt δ' (δ'' t) (Ici t) t := fun t ht =>
    (components (hyd t ht)).2
  have heq : ∀ t, m * δ'' t + D * δ' t + K t * δ t = 0 := by
    intro t
    simp only [δ, δ', δ'']
    field_simp
    ring
  have hne : ∃ t ∈ Icc 0 T, δ t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hev : δ =ᶠ[𝓝[Ici 0] 0] fun _ => 0 := by
      filter_upwards [Icc_mem_nhdsGE hT] with u hu using hcon u hu
    have h0 : HasDerivWithinAt δ 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev
        (hcon 0 ⟨le_rfl, hT.le⟩)
    have hd0 : δ' 0 = 0 :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hδ 0 ⟨le_rfl, hT⟩) h0
    apply hw0
    funext i
    fin_cases i
    · have := hcon 0 ⟨le_rfl, hT.le⟩
      simp only [δ, hy0] at this
      simpa using this
    · simp only [δ', hy0] at hd0
      simpa using hd0
  -- remove the envelope `e^{λt}`
  set z : ℝ → ℝ := fun t => Real.exp (-(lam * t)) * δ t
  set z' : ℝ → ℝ := fun t => Real.exp (-(lam * t)) * (δ' t - lam * δ t)
  set z'' : ℝ → ℝ := fun t => Real.exp (-(lam * t)) * (δ'' t - 2 * lam * δ' t + lam ^ 2 * δ t)
  have he : ∀ t, HasDerivAt (fun t => Real.exp (-(lam * t))) (-lam * Real.exp (-(lam * t))) t :=
    fun t => by
      have h0 : HasDerivAt (fun t => -(lam * t)) (-lam) t := by
        convert (hasDerivAt_id t).const_mul (-lam) using 1
        · funext s; simp
        · simp
      convert h0.exp using 1
      ring
  have hec : Continuous fun t => Real.exp (-(lam * t)) := by fun_prop
  have hz : ∀ t ∈ Ioo 0 T, HasDerivWithinAt z (z' t) (Ici t) t := fun t ht => by
    have h := (he t).hasDerivWithinAt.fun_mul (hδ t (Ioo_subset_Ico_self ht))
    convert h using 1
    simp only [z']; ring
  have hz' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt z' (z'' t) (Ici t) t := fun t ht => by
    have h := (he t).hasDerivWithinAt.fun_mul ((hδ' t (Ioo_subset_Ico_self ht)).fun_sub
      ((hδ t (Ioo_subset_Ico_self ht)).const_mul lam))
    convert h using 1
    simp only [z'']; ring
  have hzeq : ∀ t ∈ Ioo 0 T, m * z'' t + (D + 2 * m * lam) * z' t +
      (K t + D * lam + m * lam ^ 2) * z t = 0 := by
    intro t _
    have := heq t
    simp only [z, z', z'']
    linear_combination Real.exp (-(lam * t)) * this
  set sg := r / |r| with hsg
  have hsg2 : sg ^ 2 = 1 := by
    rw [hsg, div_pow, sq_abs, div_self (pow_ne_zero 2 hr0)]
  have hδT : δ T = r * δ 0 := by simp only [δ, hyT, hy0, Pi.smul_apply, smul_eq_mul]
  have hδ'T : δ' T = r * δ' 0 := by simp only [δ', hyT, hy0, Pi.smul_apply, smul_eq_mul]
  have hzb : z T = sg * z 0 := by
    simp only [z, hδT, hexpT, hsg, mul_zero, neg_zero, Real.exp_zero]
    field_simp
  have hz'b : z' T = sg * z' 0 := by
    simp only [z', hδT, hδ'T, hexpT, hsg, mul_zero, neg_zero, Real.exp_zero]
    field_simp
  have hzne : ∃ t ∈ Icc 0 T, z t ≠ 0 := by
    obtain ⟨t, ht, hδt⟩ := hne
    exact ⟨t, ht, mul_ne_zero (Real.exp_pos _).ne' hδt⟩
  -- apply the bound to the shifted oscillator
  have hbound := sq_damping_le (m := m) (D := D + 2 * m * lam)
    (Kbar := Kbar + D * lam + m * lam ^ 2) (η := ε * Kbar) (L := T)
    (K := fun t => K t + D * lam + m * lam ^ 2) hm (mul_nonneg hε hKbar.le)
    (by nlinarith [mul_nonneg hD.le hlam0, mul_nonneg hm.le (sq_nonneg lam)]) hT
    (hec.continuousOn.mul hδc)
    (hec.continuousOn.mul (hδ'c.sub (continuousOn_const.mul hδc))) hz hz'
    ((hK.add (intervalIntegrable_const : IntervalIntegrable (fun _ => D * lam + m * lam ^ 2)
      volume 0 T)).congr fun t _ => by ring) hzeq hsg2 hzb hz'b hzne
    (fun t ht => by
      rw [show K t + D * lam + m * lam ^ 2 - (Kbar + D * lam + m * lam ^ 2) = K t - Kbar by ring]
      exact hdev t ht)
    (by positivity)
  have hsq : ε ^ 2 * (m * Kbar) < D ^ 2 * (1 - ε) := by
    have h := pow_lt_pow_left₀ hcross (by positivity) two_ne_zero
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)] at h
  have h1 : D ^ 2 * (Kbar - ε * Kbar) ≤
      (D + 2 * m * lam) ^ 2 * (Kbar + D * lam + m * lam ^ 2 - ε * Kbar) := by
    have hDD : D ^ 2 ≤ (D + 2 * m * lam) ^ 2 := by
      have : D ≤ D + 2 * m * lam := by nlinarith [mul_nonneg hm.le hlam0]
      exact pow_le_pow_left₀ hD.le this 2
    have hKK : Kbar - ε * Kbar ≤ Kbar + D * lam + m * lam ^ 2 - ε * Kbar := by
      nlinarith [mul_nonneg hD.le hlam0, mul_nonneg hm.le (sq_nonneg lam)]
    exact mul_le_mul hDD hKK (by nlinarith) (sq_nonneg _)
  have h3 : (ε * Kbar) ^ 2 * m < D ^ 2 * (Kbar - ε * Kbar) := by
    have := mul_lt_mul_of_pos_right hsq hKbar
    calc (ε * Kbar) ^ 2 * m = ε ^ 2 * (m * Kbar) * Kbar := by ring
      _ < D ^ 2 * (1 - ε) * Kbar := this
      _ = D ^ 2 * (Kbar - ε * Kbar) := by ring
  linarith

end Floquet

/-! ## The stability region for every pump frequency and waveform -/

section Region

variable {m D Kbar ε T : ℝ} {K : ℝ → ℝ}

/-- **Stable at every pump frequency and for every waveform.** Let `m > 0`, `K̄ > 0`,
`0 ≤ ε < 1` and `ε / √(1 − ε) < 2ξ`, `2ξ = D / √(m K̄)`. For every period `T > 0` and every
continuous `T`-periodic stiffness with `|K(t) − K̄| ≤ ε K̄`, every Floquet multiplier of
`m δ̈ + D δ̇ + K(t) δ = 0` (state `(δ, δ̇)`, `oscMatrix (D/(2m)) (K/m)`) lies strictly inside the
unit circle: the monodromy is a period map (`t ↦ Φ(t, 0) w` solves the equation from `w`), so
`schurStable_of_threshold_piecewise` applies. No continuation in the modulation depth is
needed. -/
@[tmio T, powerlib_foundation] theorem schurStable_of_threshold (hm : 0 < m) (hKbar : 0 < Kbar)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hξ : ε / √(1 - ε) < D / √(m * Kbar)) (hT : 0 < T)
    (hK : Continuous K) (_hKP : Periodic K T) (hdev : ∀ t, |K t - Kbar| ≤ ε * Kbar) :
    LTI.SchurStable (monodromy (fun t => oscMatrix (D / (2 * m)) (K t / m)) T 0) := by
  have hA : Continuous fun t => oscMatrix (D / (2 * m)) (K t / m) := by
    unfold oscMatrix
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  refine schurStable_of_threshold_piecewise hm hKbar hε hε1 hξ hT (hK.intervalIntegrable _ _)
    (fun t _ => hdev t) fun w => ⟨fun t => transition _ t 0 *ᵥ w, ?_,
      fun t _ => (hasDerivAt_transition_mulVec hA w t).hasDerivWithinAt, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_transition_mulVec hA w t).continuousAt).continuousOn
  · simp [LinearSystems.stateTransitionMatrix_self]
  · simp [monodromy]

/-- **The stability region in the modulation depth.** Under `m > 0`, `K̄ > 0`, `0 ≤ ε < 1` and
`ε / √(1 − ε) < D / √(m K̄)` (`= 2ξ`): for every period `T > 0`, every continuous `T`-periodic
waveform `p` with `|p| ≤ 1` and every depth `s ∈ [−ε, ε]`, the system
`m δ̈ + D δ̇ + K̄ (1 + s p(t)) δ = 0` is Floquet stable (all multipliers inside the unit circle). -/
@[tmio T, powerlib_foundation] theorem schurStable_of_threshold_waveform (hm : 0 < m)
    (hKbar : 0 < Kbar) (hε : 0 ≤ ε) (hε1 : ε < 1) (hξ : ε / √(1 - ε) < D / √(m * Kbar)) :
    ∀ T : ℝ, 0 < T → ∀ p : ℝ → ℝ, Continuous p → Periodic p T → (∀ t, |p t| ≤ 1) →
      ∀ s ∈ Icc (-ε) ε,
        LTI.SchurStable (monodromy (fun t => oscMatrix (D / (2 * m)) (Kbar * (1 + s * p t) / m))
          T 0) := by
  intro T hT p hp hpP hp1 s hs
  refine schurStable_of_threshold hm hKbar hε hε1 hξ hT (by fun_prop)
    (fun t => by simp only [hpP t]) (fun t => ?_)
  rw [show Kbar * (1 + s * p t) - Kbar = Kbar * (s * p t) by ring, abs_mul, abs_of_pos hKbar,
    abs_mul, mul_comm ε Kbar]
  refine mul_le_mul_of_nonneg_left ?_ hKbar.le
  calc |s| * |p t| ≤ ε * 1 := mul_le_mul (abs_le.mpr hs) (hp1 t) (abs_nonneg _) hε
    _ = ε := mul_one ε

/-- **Agreement of the levels in the universal region.** Under the threshold of
`schurStable_of_threshold`: the frozen small-signal matrices `oscMatrix (D/(2m)) (K(t)/m)` are
Hurwitz at every instant (`D > 0`, `K(t) ≥ (1 − ε) K̄ > 0`), the Floquet multipliers lie inside the
unit circle, and the periodic system is uniformly exponentially stable,
`‖Φ(t, s)‖ ≤ C e^{−β (t − s)}`
(`Periodic.uniformlyExponentiallyStable_of_spectralRadius_lt_one`). -/
@[tmio T, powerlib_foundation] theorem levels_agree_of_threshold (hm : 0 < m) (hKbar : 0 < Kbar)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hξ : ε / √(1 - ε) < D / √(m * Kbar)) (hT : 0 < T)
    (hK : Continuous K) (hKP : Periodic K T) (hdev : ∀ t, |K t - Kbar| ≤ ε * Kbar) :
    (∀ t, LinearSystems.IsHurwitz (oscMatrix (D / (2 * m)) (K t / m))) ∧
      LTI.SchurStable (monodromy (fun t => oscMatrix (D / (2 * m)) (K t / m)) T 0) ∧
      ∃ C β : ℝ, 0 < β ∧ ∀ s t, s ≤ t →
        ‖transition (fun t => oscMatrix (D / (2 * m)) (K t / m)) t s‖ ≤
          C * Real.exp (-(β * (t - s))) := by
  have hS := schurStable_of_threshold hm hKbar hε hε1 hξ hT hK hKP hdev
  have hD : 0 < D := by
    have hs1 : 0 < √(1 - ε) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < √(m * Kbar) := Real.sqrt_pos.mpr (by positivity)
    have h0 : 0 ≤ ε / √(1 - ε) := by positivity
    have := h0.trans_lt hξ
    exact (div_pos_iff_of_pos_right hs2).mp this
  have hA : Continuous fun t => oscMatrix (D / (2 * m)) (K t / m) := by
    unfold oscMatrix
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  refine ⟨fun t => ?_, hS, uniformlyExponentiallyStable_of_spectralRadius_lt_one hA
    (fun t => by simp only [hKP t]) hT ((LTI.schurStable_iff_spectralRadius_lt_one _).mp hS)⟩
  rw [Criteria.isHurwitz_fin_two_iff, trace_oscMatrix, det_oscMatrix]
  have hKt : 0 < K t := by
    have := (abs_le.mp (hdev t)).1
    nlinarith
  exact ⟨by have : 0 < D / (2 * m) := by positivity
            linarith, div_pos hKt hm⟩

end Region

/-! ## Comparison with the frequency-specific bounds -/

section Compare

/-- **Sinusoidal modulation: both necessary conditions.** For `K = K̄ (1 + ε cos Ωt)` (`m, K̄,
Ω > 0`, `|ε| < 1`) a nonzero `(2π/Ω)`-antiperiodic solution (a sustained oscillation at `Ω/2`)
satisfies the Wirtinger bound `D Ω / (2K̄) ≤ |ε|` (`Wirtinger.pump_amplitude_cos`) and the
universal bound `D ≤ |ε| √(m K̄) / √(1 − |ε|)`. -/
@[tmio T, powerlib_foundation] theorem sinusoidal_necessary {m D Kbar ε Ω : ℝ}
    {δ δ' δ'' : ℝ → ℝ} (hm : 0 < m) (hKbar : 0 < Kbar) (hΩ : 0 < Ω) (hε1 : |ε| < 1)
    (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, m * δ'' t + D * δ' t + Kbar * (1 + ε * Real.cos (Ω * t)) * δ t = 0)
    (hanti : Antiperiodic δ (2 * Real.pi / Ω)) (hne : ∃ t, δ t ≠ 0) :
    D * Ω / (2 * Kbar) ≤ |ε| ∧ D ≤ |ε| * √(m * Kbar) / √(1 - |ε|) := by
  refine ⟨Wirtinger.pump_amplitude_cos hΩ hKbar hδ hδ' heq hanti hne, ?_⟩
  refine damping_le_of_antiperiodic (K := fun t => Kbar * (1 + ε * Real.cos (Ω * t))) hm hKbar
    (abs_nonneg ε) hε1 (by positivity) hδ hδ' (by fun_prop) heq hanti hne fun t => ?_
  rw [show Kbar * (1 + ε * Real.cos (Ω * t)) - Kbar = Kbar * (ε * Real.cos (Ω * t)) by ring,
    abs_mul, abs_of_pos hKbar, abs_mul, mul_comm |ε| Kbar]
  refine mul_le_mul_of_nonneg_left ?_ hKbar.le
  calc |ε| * |Real.cos (Ω * t)| ≤ |ε| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg ε)
    _ = |ε| := mul_one _

/-- **Which bound is sharper.** For `0 < ε < 1`, `m, K̄, Ω > 0`, the Wirtinger bound on the
damping of a half-frequency oscillation, `D ≤ 2K̄ε/Ω`, is at most the universal bound
`D ≤ ε √(m K̄)/√(1 − ε)` exactly when `Ω ≥ 2 ω₀ √(1 − ε)`, `ω₀ = √(K̄/m)`: near and above the
principal resonance `Ω = 2ω₀` the frequency-specific bound is sharper, for slow pumps
`Ω < 2ω₀√(1 − ε)` the universal one; only the universal bound covers every waveform and the
periodic (multiplier `+1`) solutions. -/
@[tmio T, powerlib_foundation] theorem wirtinger_le_universal_iff {m Kbar ε Ω : ℝ} (hm : 0 < m)
    (hKbar : 0 < Kbar) (hΩ : 0 < Ω) (hε : 0 < ε) (hε1 : ε < 1) :
    2 * Kbar * ε / Ω ≤ ε * √(m * Kbar) / √(1 - ε) ↔ 2 * √(Kbar / m) * √(1 - ε) ≤ Ω := by
  have hs1 : 0 < √(1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hsK : 0 < √Kbar := Real.sqrt_pos.mpr hKbar
  have hK : √Kbar * √Kbar = Kbar := Real.mul_self_sqrt hKbar.le
  rw [div_le_div_iff₀ hΩ hs1, Real.sqrt_mul hm.le, Real.sqrt_div hKbar.le,
    show 2 * (√Kbar / √m) * √(1 - ε) = 2 * √Kbar * √(1 - ε) / √m by ring, div_le_iff₀ hsm]
  constructor
  · intro h
    have h' : (ε * √Kbar) * (2 * √Kbar * √(1 - ε)) ≤ (ε * √Kbar) * (Ω * √m) := by
      have : 2 * Kbar * ε * √(1 - ε) = (ε * √Kbar) * (2 * √Kbar * √(1 - ε)) := by
        rw [show 2 * Kbar * ε * √(1 - ε) = 2 * (√Kbar * √Kbar) * ε * √(1 - ε) by rw [hK]]; ring
      rw [← this]; linarith
    exact le_of_mul_le_mul_left h' (by positivity)
  · intro h
    have : 2 * Kbar * ε * √(1 - ε) = (ε * √Kbar) * (2 * √Kbar * √(1 - ε)) := by
      rw [show 2 * Kbar * ε * √(1 - ε) = 2 * (√Kbar * √Kbar) * ε * √(1 - ε) by rw [hK]]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ε * √Kbar)]

/-- **The exact square-wave centre threshold lies above the universal curve.** For the Meissner
oscillator `ẍ + 2c ẋ + ω₀²(1 ± ε) x = 0` (unit mass: `D = 2c`, `K̄ = ω₀²`, `ξ = c/ω₀`) at the
centre of the principal tongue, `Ω = ν₁ + ν₂`, instability requires `π c √(ν₁ν₂) < ε ω₀²`
(`Meissner.centre_threshold_lower`), and when `2c² ≤ ω₀²(1 − ε)` this exact threshold dominates
the universal one: `2 c ω₀ √(1 − ε) ≤ π c √(ν₁ν₂)`, hence `2ξ √(1 − ε) < ε`. -/
@[tmio T, powerlib_foundation] theorem meissner_centre_above_universal {c ω₀ ε T ν₁ ν₂ : ℝ}
    (hν₁ : ν₁ ^ 2 = ω₀ ^ 2 * (1 + ε) - c ^ 2) (hν₂ : ν₂ ^ 2 = ω₀ ^ 2 * (1 - ε) - c ^ 2)
    (h₁ : 0 < ν₁) (h₂ : 0 < ν₂) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hε1 : ε < 1) (hω : 0 < ω₀)
    (hcs : 2 * c ^ 2 ≤ ω₀ ^ 2 * (1 - ε)) (hT : T = 2 * Real.pi / (ν₁ + ν₂))
    (hu : ∃ μ ∈ spectrum ℂ ((Meissner.meissnerMonodromy c ω₀ ε T).map (algebraMap ℝ ℂ)),
      1 < ‖μ‖) :
    2 * c * ω₀ * √(1 - ε) ≤ Real.pi * c * √(ν₁ * ν₂) ∧
      Real.pi * c * √(ν₁ * ν₂) < ε * ω₀ ^ 2 := by
  refine ⟨?_, Meissner.centre_threshold_lower hν₁ hν₂ h₁ h₂ hc hε hT hu⟩
  have h21 : ν₂ ≤ ν₁ := by nlinarith
  have hprod : ω₀ ^ 2 * (1 - ε) / 2 ≤ ν₁ * ν₂ := by nlinarith
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hkey : (2 * ω₀ * √(1 - ε)) ^ 2 ≤ (Real.pi * √(ν₁ * ν₂)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ω₀]
  have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hkey
  calc 2 * c * ω₀ * √(1 - ε) = c * (2 * ω₀ * √(1 - ε)) := by ring
    _ ≤ c * (Real.pi * √(ν₁ * ν₂)) := mul_le_mul_of_nonneg_left h hc
    _ = Real.pi * c * √(ν₁ * ν₂) := by ring

end Compare

end powerlib.ParametricResonance.UniversalThreshold
