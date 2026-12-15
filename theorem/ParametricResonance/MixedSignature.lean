import theorem.ParametricResonance.SubharmonicContent
import theorem.Periodic.OrbitalInstability
import theorem.Periodic.MeanTrace

/-! # The nonlinear mixed case: half-integer content near a forced orbit

A nonlinear system driven with period `T` (pump `Ω = 2π/T`) answers with a forced orbit `xs` of
period `T`; a parametric instability shows as a departure from `xs` along a growing Floquet mode
and, after saturation, as a period-doubled (`2T`-periodic) orbit. Over a window `[s, s + 2T]` the
half-integer energy `halfEnergy T f s = (1/(4T)) ∫_s^{s+T} (f(t) − f(t + T))²` is the energy of the
coefficients at `(k + ½)Ω` (`hasSum_halfEnergy`, the fold identity of `SubharmonicContent` moved
to every window). This module states what that content says about the forced orbit:
* the forced orbit has none; a record converging to any `T`-periodic signal loses it; a stable
  forced orbit (all multipliers inside the unit circle) makes it decay exponentially from every
  nearby start, so sustained content keeps the record out of a whole tube around the orbit;
* a real multiplier `μ ≠ 1` makes it grow (or decay no faster) like `b^{2k}` for every
  `b < |μ|` from starts `xs(s) + θ v` arbitrarily close to the orbit, while the solution stays in
  a tube (Chetaev argument on `x(t) − x(t + T)`, where the orbit cancels); for `|μ| > 1` every such
  solution leaves the tube;
* a `2T`-periodic, not `T`-periodic, record carries constant positive content, quantitatively
  `‖a‖²/4 − c² ≤ halfEnergy ≤ ‖a‖² + 2c²` near a half-frequency wave of amplitude `a`.

Scope.
* Generic mathematics on `ℝ → ℝ` and `ℝ → (X → ℝ)` (`X` finite, sup norm). The system is
  `ẋ = G(t, x)` with `G` `T`-periodic in `t` (for the unstable side), the orbit `xs` `T`-periodic,
  the linearization `J(t)` continuous and `T`-periodic, with a quadratic (stable side) or
  two-point Lipschitz-Jacobian (unstable side) remainder on a tube. Smooth fields
  `F(x, w₀ + ε V̂ cos Ωt)` (`SmoothOrbitStability`, `SmoothForcedOrbit`) are instances; the
  monodromy, multipliers and Stein certificate are those of `Periodic.Transition` and
  `Periodic.OrbitalInstability`. Records are arbitrary signals; no record is fixed.
* The unstable-side bounds are conditional on the solution staying in the tube; the constants
  `c, C, η` are existential (explicit in the proof), the rate `b < |μ|` is the user's choice.
* The engineering instances (swing-model subharmonic orbits) live in
  `theorem/PowerSystem/Synchronous/SubharmonicSignature.lean`; nothing here imports them.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2 (power systems are
nonlinear; forced responses carry harmonics), §3.1 (harmonics and non-sinusoidal shape as
indicators of forced oscillations), §3.4 (harmonic content); ENTSO-E/WindEurope Technical Group
on Forced Oscillations Report (2 July 2026) §1.1 (forced oscillation as the response to a periodic
perturbation), §1.2 (resonance with harmonics); Floquet theory and Chetaev instability (Hale,
"Ordinary Differential Equations", 1980, Ch. III; Chicone, "Ordinary Differential Equations with
Applications", 2006, §2.4); period doubling of a forced orbit (Guckenheimer–Holmes, "Nonlinear
Oscillations, Dynamical Systems, and Bifurcations of Vector Fields", 1983, §3.5; Nayfeh–Mook,
"Nonlinear Oscillations", 1979, Ch. 5).

Results.
* `halfEnergy`, `intEnergy`, `halfEnergyVec`; `hasSum_halfEnergy`, `hasSum_intEnergy` — the
  window energies are the spectral energies at `(k + ½)Ω` and at `kΩ`.
* `halfEnergy_periodic` — a `T`-periodic record (the forced orbit) has zero half-integer energy
  and no `(k + ½)Ω` coefficient in any window.
* `halfEnergy_le_of_dev`, `halfEnergyVec_le_of_dev`, `tendsto_halfEnergy_of_tendsto`,
  `tendsto_halfEnergyVec_of_tendsto`, `not_tendsto_of_sustained` — content near / converging to a
  `T`-periodic signal; sustained content excludes convergence to every `T`-periodic orbit.
* `halfEnergyVec_le_of_decay`, `halfEnergy_decay_of_floquet` — stable side: decay at twice the
  exponential rate of the orbit's stability.
* `sustained_avoids_stable_orbit` — sustained content keeps a solution out of a tube around a
  Floquet-stable forced orbit; `one_le_spectralRadius_of_sustained` — the converse detection
  statement: sustained content from starts arbitrarily close to the orbit forces `ρ(M) ≥ 1`.
* `halfEnergy_two_periodic` — period-doubled records: constant, positive content, a nonzero
  half-integer coefficient in every window; `halfEnergy_near_halfWave` — two-sided bound near a
  half-frequency wave plus a `T`-periodic part; `halfEnergy_signature`, `norm_sqrt_mul` — the
  combined signature of such a record (constant, bounded, positive with a nonzero half-integer
  coefficient and asymptotic to no `T`-periodic signal once `4c² < ‖a‖²`).
* `halfEnergy_growth_of_real_multiplier`, `escape_of_real_multiplier` — unstable side along a
  real multiplier (real eigenvector from `Periodic.exists_real_eigvec`, Stein certificate from
  `Map.exists_stein_in_interval`).
* `exp_halfEnergy_growth`, `mode_energy_split` (the shift law on the window suffices),
  `intEnergy_lt_halfEnergy_iff`, `hasSum_sq_coeff_floquet` (the split with growth over `[0, 2T]`),
  `differenced_mode` — the multiplier sign: growth alone does not identify `μ < 0`; the ratio of
  half-integer to integer energy of the differenced record does.

Corrections.
* "Growing half-integer content near a forced orbit ⇔ parametric (flip) instability" is false in
  the direction ⇒: the record `eᵗ` of `ẋ = x` (multiplier `e^T > 1`, no flip) has half-integer
  energy growing by `μ² = e^{2T}` per period (`exp_halfEnergy_growth`). True instead: sustained
  content near the orbit ⇒ `ρ(M) ≥ 1` (`one_le_spectralRadius_of_sustained`); a real multiplier
  `|μ| > 1` ⇒ growth from arbitrarily close starts (`halfEnergy_growth_of_real_multiplier`); the
  sign is read from the differenced record, `intEnergy < halfEnergy ⇔ μ < 0`
  (`intEnergy_lt_halfEnergy_iff`, `differenced_mode`).
* TR-110 §3.1/§3.4 read harmonic content as an indicator of forced oscillation; for a nonlinear
  `T`-periodic system the forced response only has integer harmonics `kΩ`: content at
  `(k + ½)Ω` that does not decay is not forced-regime content near a stable orbit
  (`sustained_avoids_stable_orbit`), in line with the ENTSO-E §1.1 distinction between forced
  responses and oscillations from interactions.
-/

noncomputable section
namespace powerlib.ParametricResonance.MixedSignature

open Complex Set Function Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.Operator
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.Periodic (transition monodromy)

/-! ## The half-integer and the integer energy of a window -/

/-- The half-integer energy of a scalar record `f` over the window `[s, s + 2T]`:
`(1/(4T)) ∫_s^{s+T} (f(t) − f(t + T))²`, the energy of the antiperiodic part, equal to
`Σ_k |c_{2k+1}|²` over the window (`hasSum_halfEnergy`). -/
def halfEnergy (T : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (4 * T)⁻¹ * ∫ t in s..s + T, (f t - f (t + T)) ^ 2

/-- The integer-frequency energy of `f` over `[s, s + 2T]`:
`(1/(4T)) ∫_s^{s+T} (f(t) + f(t + T))²` (`= Σ_k |c_{2k}|²`, `hasSum_intEnergy`). -/
def intEnergy (T : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (4 * T)⁻¹ * ∫ t in s..s + T, (f t + f (t + T)) ^ 2

/-- The half-integer energy of a vector record: the sum over its components. -/
def halfEnergyVec {X : Type*} [Fintype X] (T : ℝ) (x : ℝ → X → ℝ) (s : ℝ) : ℝ :=
  ∑ i, halfEnergy T (fun t => x t i) s

variable {T : ℝ}

@[tmio T, powerlib_foundation] private theorem continuousOn_shift {f : ℝ → ℝ} {s : ℝ}
    (hf : ContinuousOn f (Icc s (s + 2 * T))) :
    ContinuousOn (fun t => f (s + t)) (Icc 0 (2 * T)) :=
  hf.comp (continuous_const.add continuous_id).continuousOn
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **The half-integer energy of a window is its half-integer spectral energy.** For `f`
continuous on `[s, s + 2T]`, the coefficients of `t ↦ f(s + t)` over `[0, 2T]` at the
half-integer frequencies `(k + ½)Ω` satisfy `Σ_k |c_{2k+1}|² = halfEnergy T f s`. -/
@[tmio T, powerlib_foundation] theorem hasSum_halfEnergy (hT : 0 < T) {f : ℝ → ℝ} {s : ℝ}
    (hf : ContinuousOn f (Icc s (s + 2 * T))) :
    HasSum (fun k : ℤ => ‖coeff (mul_pos two_pos hT) (fun t => f (s + t)) (2 * k + 1)‖ ^ 2)
      (halfEnergy T f s) := by
  have h := Subharmonic.hasSum_sq_coeff_odd hT (continuousOn_shift hf)
  convert h using 1
  unfold halfEnergy
  congr 1
  have e := intervalIntegral.integral_comp_add_left (fun t => (f t - f (t + T)) ^ 2) s
    (a := 0) (b := T)
  rw [add_zero] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [add_assoc]

/-- The integer-frequency energy of a window is its spectral energy at `kΩ`:
`Σ_k |c_{2k}|² = intEnergy T f s`. -/
@[tmio T, powerlib_foundation] theorem hasSum_intEnergy (hT : 0 < T) {f : ℝ → ℝ} {s : ℝ}
    (hf : ContinuousOn f (Icc s (s + 2 * T))) :
    HasSum (fun k : ℤ => ‖coeff (mul_pos two_pos hT) (fun t => f (s + t)) (2 * k)‖ ^ 2)
      (intEnergy T f s) := by
  have h := Subharmonic.hasSum_sq_coeff_even hT (continuousOn_shift hf)
  convert h using 1
  unfold intEnergy
  congr 1
  have e := intervalIntegral.integral_comp_add_left (fun t => (f t + f (t + T)) ^ 2) s
    (a := 0) (b := T)
  rw [add_zero] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [add_assoc]

@[tmio T, powerlib_foundation] theorem halfEnergy_nonneg (hT : 0 ≤ T) (f : ℝ → ℝ) (s : ℝ) :
    0 ≤ halfEnergy T f s :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _)

@[tmio T, powerlib_foundation] theorem halfEnergyVec_nonneg {X : Type*} [Fintype X] (hT : 0 ≤ T)
    (x : ℝ → X → ℝ) (s : ℝ) : 0 ≤ halfEnergyVec T x s :=
  Finset.sum_nonneg fun _ _ => halfEnergy_nonneg hT _ s

/-! ## The forced orbit: no half-integer content -/

/-- **A `T`-periodic record has no half-integer content.** Every component of a continuous
`T`-periodic `y` (the forced orbit of a `T`-periodic system) has zero half-integer energy and no
coefficient at `(k + ½)Ω` over every window `[s, s + 2T]`, `s ∈ ℝ`. -/
@[tmio T, powerlib_foundation] theorem halfEnergy_periodic {X : Type*} [Fintype X] (hT : 0 < T)
    {y : ℝ → X → ℝ} (hy : Continuous y) (hyp : ∀ t, y (t + T) = y t) (s : ℝ) :
    halfEnergyVec T y s = 0 ∧
      ∀ (i : X) (k : ℤ), coeff (mul_pos two_pos hT) (fun t => y (s + t) i) (2 * k + 1) = 0 := by
  refine ⟨Finset.sum_eq_zero fun _ _ => ?_, fun i k => ?_⟩
  · simp [halfEnergy, hyp]
  · have hc : ContinuousOn (fun t => y (s + t) i) (Icc 0 (2 * T)) :=
      ((continuous_apply i).comp (hy.comp (continuous_const.add continuous_id))).continuousOn
    refine (Subharmonic.coeff_odd_eq_zero_iff hT hc).2 (fun t _ => ?_) k
    show y (s + (t + T)) i = y (s + t) i
    rw [← add_assoc, hyp]

/-! ## Deviation bounds, decay and sustained content -/

/-- **Half-integer energy of a record near a `T`-periodic signal.** If `|f − g| ≤ η` on
`[s, s + 2T]` and `g` is `T`-periodic, then `halfEnergy T f s ≤ η²`. -/
@[tmio T, powerlib_foundation] theorem halfEnergy_le_of_dev (hT : 0 < T) {f g : ℝ → ℝ}
    (hg : ∀ t, g (t + T) = g t) {s η : ℝ} (hd : ∀ t ∈ Icc s (s + 2 * T), |f t - g t| ≤ η) :
    halfEnergy T f s ≤ η ^ 2 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hd s ⟨le_rfl, by linarith⟩)
  have hb : ∀ t ∈ uIoc s (s + T), ‖(f t - f (t + T)) ^ 2‖ ≤ 4 * η ^ 2 := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    have h1 := hd t ⟨ht.1.le, by linarith [ht.2]⟩
    have h2 := hd (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hg] at h2
    have h3 : |f t - f (t + T)| ≤ 2 * η := by
      calc |f t - f (t + T)| = |(f t - g t) - (f (t + T) - g t)| := by ring_nf
        _ ≤ |f t - g t| + |f (t + T) - g t| := abs_sub _ _
        _ ≤ 2 * η := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (f t - f (t + T))]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show s + T - s = T by ring, abs_of_pos hT, Real.norm_eq_abs] at hi
  have hle := (le_abs_self _).trans hi
  unfold halfEnergy
  calc (4 * T)⁻¹ * ∫ t in s..s + T, (f t - f (t + T)) ^ 2 ≤ (4 * T)⁻¹ * (4 * η ^ 2 * T) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = η ^ 2 := by field_simp

/-- The vector form: `‖x − y‖ ≤ η` on `[s, s + 2T]`, `y` `T`-periodic, gives
`halfEnergyVec T x s ≤ |X| η²`. -/
@[tmio T, powerlib_foundation] theorem halfEnergyVec_le_of_dev {X : Type*} [Fintype X]
    (hT : 0 < T) {x y : ℝ → X → ℝ} (hy : ∀ t, y (t + T) = y t) {s η : ℝ}
    (hd : ∀ t ∈ Icc s (s + 2 * T), ‖x t - y t‖ ≤ η) :
    halfEnergyVec T x s ≤ Fintype.card X * η ^ 2 := by
  unfold halfEnergyVec
  calc ∑ i, halfEnergy T (fun t => x t i) s ≤ ∑ _i : X, η ^ 2 :=
        Finset.sum_le_sum fun i _ => halfEnergy_le_of_dev hT (g := fun t => y t i)
          (fun t => by simp only [hy]) fun t ht => by
            have h := (norm_le_pi_norm (x t - y t) i).trans (hd t ht)
            rwa [Real.norm_eq_abs, Pi.sub_apply] at h
    _ = Fintype.card X * η ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **A record converging to a `T`-periodic signal loses its half-integer content.** If
`f(t) − g(t) → 0` with `g` `T`-periodic, the half-integer energy of the windows tends to `0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_halfEnergy_of_tendsto (hT : 0 < T) {f g : ℝ → ℝ}
    (hg : ∀ t, g (t + T) = g t) (h : Tendsto (fun t => f t - g t) atTop (𝓝 0)) :
    Tendsto (fun s => halfEnergy T f s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (Real.sqrt (ε / 2)) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  have hb := halfEnergy_le_of_dev hT hg (s := s) (η := Real.sqrt (ε / 2)) fun t ht => by
    have := hN t (hs.trans ht.1)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  rw [Real.sq_sqrt (by positivity)] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (halfEnergy_nonneg hT.le _ _)]
  linarith

/-- The vector form of `tendsto_halfEnergy_of_tendsto`. -/
@[tmio T, powerlib_foundation] theorem tendsto_halfEnergyVec_of_tendsto {X : Type*} [Fintype X]
    (hT : 0 < T) {x y : ℝ → X → ℝ} (hy : ∀ t, y (t + T) = y t)
    (h : Tendsto (fun t => x t - y t) atTop (𝓝 0)) :
    Tendsto (fun s => halfEnergyVec T x s) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∑ _i : X, (0 : ℝ) := by simp
  unfold halfEnergyVec
  rw [h0]
  refine tendsto_finsetSum _ fun i _ => tendsto_halfEnergy_of_tendsto hT (g := fun t => y t i)
    (fun t => by simp only [hy]) ?_
  have := ((continuous_apply i).tendsto 0).comp h
  exact this

/-- **Sustained half-integer content excludes convergence to every `T`-periodic orbit.** If the
half-integer energy of a record is at least `η > 0` on arbitrarily late windows, the record does
not converge to any `T`-periodic signal — in particular not to the forced orbit of a `T`-periodic
system, whatever its stability. -/
@[tmio T, powerlib_foundation] theorem not_tendsto_of_sustained {X : Type*} [Fintype X]
    (hT : 0 < T) {x : ℝ → X → ℝ} {η : ℝ} (hη : 0 < η)
    (hs : ∃ᶠ r in atTop, η ≤ halfEnergyVec T x r) {y : ℝ → X → ℝ} (hy : ∀ t, y (t + T) = y t) :
    ¬ Tendsto (fun t => x t - y t) atTop (𝓝 0) := fun h => by
  obtain ⟨r, h1, h2⟩ :=
    (hs.and_eventually ((tendsto_halfEnergyVec_of_tendsto hT hy h).eventually
      (gt_mem_nhds hη))).exists
  linarith

/-! ## Period-doubled records: sustained half-integer content -/

/-- **A period-doubled record carries constant, positive half-integer content.** For `f`
continuous and `2T`-periodic, the half-integer energy is the same over every window
`[s, s + 2T]`; if `f` is not `T`-periodic it is positive and every window has a nonzero
coefficient at some `(k + ½)Ω`. A `T`-periodic record (the forced orbit) has none
(`halfEnergy_periodic`). -/
@[tmio T, powerlib_foundation] theorem halfEnergy_two_periodic (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ t, f (t + 2 * T) = f t) :
    (∀ s, halfEnergy T f s = halfEnergy T f 0) ∧
      ((∃ t, f (t + T) ≠ f t) → ∀ s, 0 < halfEnergy T f s ∧
        ∃ k : ℤ, coeff (mul_pos two_pos hT) (fun t => f (s + t)) (2 * k + 1) ≠ 0) := by
  set g : ℝ → ℝ := fun t => (f t - f (t + T)) ^ 2 with hgdef
  have hg : Function.Periodic g T := fun t => by
    simp only [hgdef]
    rw [show t + T + T = t + 2 * T by ring, hp]
    ring
  have hconst : ∀ s, halfEnergy T f s = halfEnergy T f 0 := fun s => by
    unfold halfEnergy
    rw [hg.intervalIntegral_add_eq s 0]
  refine ⟨hconst, fun ⟨t₀, ht₀⟩ s => ?_⟩
  have hpos0 : 0 < halfEnergy T f t₀ := by
    unfold halfEnergy
    refine mul_pos (by positivity) (intervalIntegral.integral_pos (by linarith)
      ((hf.sub (hf.comp (continuous_id.add continuous_const))).pow 2).continuousOn
      (fun t _ => sq_nonneg _) ⟨t₀, ⟨le_rfl, by linarith⟩, ?_⟩)
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm ht₀))))
  have hpos : 0 < halfEnergy T f s := by rw [hconst s, ← hconst t₀]; exact hpos0
  refine ⟨hpos, ?_⟩
  by_contra hne
  push Not at hne
  have hs := hasSum_halfEnergy hT (f := f) (s := s) hf.continuousOn
  have h0 : HasSum (fun k : ℤ =>
      ‖coeff (mul_pos two_pos hT) (fun t => f (s + t)) (2 * k + 1)‖ ^ 2) 0 := by
    convert hasSum_zero using 1
    funext k
    simp [hne k]
  linarith [hs.unique h0]

/-! ## The stable side: exponential decay of the half-integer energy -/

/-- **Exponential approach to the forced orbit makes the half-integer energy decay at twice the
rate.** If `y` is `T`-periodic and `‖x t − y t‖ ≤ K e^{−β(t−s)} ‖x s − y s‖` for `t ≥ s`
(`0 ≤ β`, `0 ≤ K`), then for every window start `r ≥ s`,
`halfEnergyVec T x r ≤ |X| K² e^{−2β(r−s)} ‖x s − y s‖²`. -/
@[tmio T, powerlib_foundation] theorem halfEnergyVec_le_of_decay {X : Type*} [Fintype X]
    (hT : 0 < T) {x y : ℝ → X → ℝ} (hy : ∀ t, y (t + T) = y t) {s K β : ℝ} (hK : 0 ≤ K)
    (hβ : 0 ≤ β)
    (hd : ∀ t, s ≤ t → ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) {r : ℝ}
    (hr : s ≤ r) :
    halfEnergyVec T x r ≤
      Fintype.card X * K ^ 2 * Real.exp (-(2 * β * (r - s))) * ‖x s - y s‖ ^ 2 := by
  have h := halfEnergyVec_le_of_dev hT hy (s := r)
    (η := K * Real.exp (-(β * (r - s))) * ‖x s - y s‖) fun t ht => by
      refine (hd t (hr.trans ht.1)).trans ?_
      gcongr
      nlinarith [ht.1]
  refine h.trans (le_of_eq ?_)
  have he : Real.exp (-(β * (r - s))) ^ 2 = Real.exp (-(2 * β * (r - s))) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [mul_pow, mul_pow, he]
  ring

/-- **Stable side of the forced orbit (Floquet).** Let `xs` be a `T`-periodic solution of
`ẋ = G(t, x)` whose linearization `J` (continuous, `T`-periodic, quadratic remainder `L‖e‖²` on
the `ρ`-tube) has all Floquet multipliers inside the unit circle. Then there are `δ, K, β > 0`
such that every solution starting within `δ` of `xs` at any `s` has half-integer energy
`halfEnergyVec T x r ≤ |X| K² e^{−2β(r−s)} ‖x s − xs s‖²` for all `r ≥ s`. -/
@[tmio T, powerlib_foundation] theorem halfEnergy_decay_of_floquet {X : Type*} [Fintype X]
    [DecidableEq X] {G : ℝ → (X → ℝ) → X → ℝ} {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ}
    (hT : 0 < T) (hJc : Continuous J) (hJp : Periodic J T)
    (hsr : spectralRadius ℂ ((monodromy J T 0).map (algebraMap ℝ ℂ)) < 1)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hGc : ContinuousOn (fun p : ℝ × (X → ℝ) => G p.1 p.2) {p | ‖p.2 - xs p.1‖ ≤ ρ})
    (hR : ∀ t e, ‖e‖ ≤ ρ → ‖G t (xs t + e) - G t (xs t) - J t *ᵥ e‖ ≤ L * ‖e‖ ^ 2) :
    ∃ δ K β : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ),
      IsIntegralCurveOn x G (Ici s) → ‖x s - xs s‖ ≤ δ → ∀ r, s ≤ r →
        halfEnergyVec T x r ≤
          Fintype.card X * K ^ 2 * Real.exp (-(2 * β * (r - s))) * ‖x s - xs s‖ ^ 2 := by
  obtain ⟨δ, K, β, hδ, hβ, hst⟩ :=
    powerlib.Periodic.exp_stable_of_floquet hT hJc hJp hsr hxs hρ hL hGc hR
  refine ⟨δ, max K 0, β, hδ, le_max_right _ _, hβ, fun s x hx hxs0 r hr =>
    halfEnergyVec_le_of_decay hT hxsp (le_max_right _ _) hβ.le (fun t ht => ?_) hr⟩
  refine (hst s x hx hxs0 t ht).trans ?_
  gcongr
  exact le_max_left _ _

/-- **Classification rule, stable side.** Under the hypotheses of `halfEnergy_decay_of_floquet`
there is `δ > 0` such that a solution whose half-integer energy stays `≥ η > 0` on arbitrarily
late windows never enters the `δ`-tube of the forced orbit: `δ < ‖x t − xs t‖` for all `t ≥ s`.
Sustained half-integer content excludes the stable forced regime as the observed attractor. -/
@[tmio T, powerlib_foundation] theorem sustained_avoids_stable_orbit {X : Type*} [Fintype X]
    [DecidableEq X] {G : ℝ → (X → ℝ) → X → ℝ} {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ}
    (hT : 0 < T) (hJc : Continuous J) (hJp : Periodic J T)
    (hsr : spectralRadius ℂ ((monodromy J T 0).map (algebraMap ℝ ℂ)) < 1)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hGc : ContinuousOn (fun p : ℝ × (X → ℝ) => G p.1 p.2) {p | ‖p.2 - xs p.1‖ ≤ ρ})
    (hR : ∀ t e, ‖e‖ ≤ ρ → ‖G t (xs t + e) - G t (xs t) - J t *ᵥ e‖ ≤ L * ‖e‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ), IsIntegralCurveOn x G (Ici s) →
      ∀ η : ℝ, 0 < η → (∃ᶠ r in atTop, η ≤ halfEnergyVec T x r) →
        ∀ t, s ≤ t → δ < ‖x t - xs t‖ := by
  obtain ⟨δ, K, β, hδ, -, hβ, hdec⟩ :=
    halfEnergy_decay_of_floquet hT hJc hJp hsr hxs hxsp hρ hL hGc hR
  refine ⟨δ, hδ, fun s x hx η hη hsus t ht => ?_⟩
  by_contra hle
  push Not at hle
  have hb := hdec t x (hx.mono (Ici_subset_Ici.2 ht)) hle
  have hlim : Tendsto (fun r => Fintype.card X * K ^ 2 * Real.exp (-(2 * β * (r - t))) *
      ‖x t - xs t‖ ^ 2) atTop (𝓝 0) := by
    have he : Tendsto (fun r => Real.exp (-(2 * β * (r - t)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      refine Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_right _ _ tendsto_id)
    have := (he.const_mul (Fintype.card X * K ^ 2)).mul_const (‖x t - xs t‖ ^ 2)
    simpa using this
  obtain ⟨r, h1, h2, h3⟩ := (hsus.and_eventually ((hlim.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop t))).exists
  linarith [hb r h3]

/-! ## Quantitative half-wave content and the multiplier sign -/

@[tmio T, powerlib_foundation] private theorem integral_re_sq {ν : ℝ} (hν : 0 < ν) (a : ℂ)
    (s : ℝ) :
    ∫ t in s..s + Real.pi / ν, (a * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re ^ 2 =
      Real.pi / ν * ‖a‖ ^ 2 / 2 := by
  set h : ℝ → ℝ := fun t => (a * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re with hh
  have hc : Continuous h := by
    simp only [hh]; fun_prop
  have hq : ∀ t, h t ^ 2 + h (t + Real.pi / (2 * ν)) ^ 2 = ‖a‖ ^ 2 := fun t => by
    have e : Complex.exp (((ν * (t + Real.pi / (2 * ν)) : ℝ) : ℂ) * I) =
        Complex.exp (((ν * t : ℝ) : ℂ) * I) * I := by
      rw [show ν * (t + Real.pi / (2 * ν)) = ν * t + Real.pi / 2 by field_simp]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    simp only [hh, e]
    rw [← mul_assoc, Complex.mul_I_re, neg_sq, ← Complex.sq_norm_sub_sq_re, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    ring
  have hT2 : s + Real.pi / (2 * ν) + Real.pi / (2 * ν) = s + Real.pi / ν := by
    field_simp; ring
  have hi : ∀ u w, IntervalIntegrable (fun t => h t ^ 2) volume u w := fun u w =>
    (hc.pow 2).intervalIntegrable u w
  have hi2 : ∀ u w, IntervalIntegrable (fun t => h (t + Real.pi / (2 * ν)) ^ 2) volume u w :=
    fun u w => ((hc.comp (continuous_id.add continuous_const)).pow 2).intervalIntegrable u w
  have hshift := intervalIntegral.integral_comp_add_right (fun t => h t ^ 2) (Real.pi / (2 * ν))
    (a := s) (b := s + Real.pi / (2 * ν))
  simp only [hT2] at hshift
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s (s + Real.pi / (2 * ν)))
    (hi _ (s + Real.pi / ν)), ← hshift, ← intervalIntegral.integral_add (hi _ _) (hi2 _ _)]
  simp only [hq, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- **Quantitative half-wave content.** Let `T = π/ν` and suppose the record `f` is, up to a
uniform error `c`, a `T`-periodic part `g` plus a half-frequency wave of complex amplitude `a`:
`|f(t) − g(t) − Re(a e^{iνt})| ≤ c`. Then on every window
`‖a‖²/4 − c² ≤ halfEnergy T f s ≤ ‖a‖² + 2c²`. The `T`-periodic part (the forced response) drops
out; the half-integer energy measures the period-doubled amplitude alone. -/
@[tmio T, powerlib_foundation] theorem halfEnergy_near_halfWave {ν : ℝ} (hν : 0 < ν)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : ∀ t, g (t + Real.pi / ν) = g t) {a : ℂ} {c : ℝ}
    (hd : ∀ t, |f t - g t - (a * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ c) (s : ℝ) :
    ‖a‖ ^ 2 / 4 - c ^ 2 ≤ halfEnergy (Real.pi / ν) f s ∧
      halfEnergy (Real.pi / ν) f s ≤ ‖a‖ ^ 2 + 2 * c ^ 2 := by
  have hI := integral_re_sq hν a s
  have hT : 0 < Real.pi / ν := div_pos Real.pi_pos hν
  set T := Real.pi / ν with hTdef
  set h : ℝ → ℝ := fun t => (a * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re with hh
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hd 0)
  have hhc : Continuous h := by simp only [hh]; fun_prop
  have hanti : ∀ t, h (t + T) = -h t := fun t => by
    have e : Complex.exp (((ν * (t + T) : ℝ) : ℂ) * I) =
        -Complex.exp (((ν * t : ℝ) : ℂ) * I) := by
      rw [show ν * (t + T) = ν * t + Real.pi by rw [hTdef]; field_simp]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [hh, e, mul_neg, Complex.neg_re]
  have hq : ∀ t, |f t - f (t + T) - 2 * h t| ≤ 2 * c := fun t => by
    have h1 : |f t - g t - h t| ≤ c := hd t
    have h2 : |f (t + T) - g (t + T) - h (t + T)| ≤ c := hd (t + T)
    rw [hg, hanti] at h2
    calc |f t - f (t + T) - 2 * h t| = |(f t - g t - h t) - (f (t + T) - g t - -h t)| := by
          congr 1; ring
      _ ≤ |f t - g t - h t| + |f (t + T) - g t - -h t| := abs_sub _ _
      _ ≤ 2 * c := by linarith
  have hq2 : ∀ t, (f t - f (t + T) - 2 * h t) ^ 2 ≤ (2 * c) ^ 2 := fun t => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq t) 2
  have hlo : ∀ t, 2 * h t ^ 2 - 4 * c ^ 2 ≤ (f t - f (t + T)) ^ 2 := fun t => by
    nlinarith [sq_nonneg (f t - f (t + T) - h t), hq2 t]
  have hup : ∀ t, (f t - f (t + T)) ^ 2 ≤ 8 * h t ^ 2 + 8 * c ^ 2 := fun t => by
    nlinarith [sq_nonneg (4 * h t - (f t - f (t + T))), hq2 t]
  have hfi : IntervalIntegrable (fun t => (f t - f (t + T)) ^ 2) volume s (s + T) :=
    ((hf.sub (hf.comp (continuous_id.add continuous_const))).pow 2).intervalIntegrable _ _
  have hhi : IntervalIntegrable (fun t => h t ^ 2) volume s (s + T) :=
    (hhc.pow 2).intervalIntegrable _ _
  have hsT : s ≤ s + T := by linarith
  have hlow := intervalIntegral.integral_mono_on hsT ((hhi.const_mul 2).sub
    intervalIntegrable_const) hfi (fun t _ => hlo t)
  have hupp := intervalIntegral.integral_mono_on hsT hfi ((hhi.const_mul 8).add
    intervalIntegrable_const) (fun t _ => hup t)
  rw [intervalIntegral.integral_sub (hhi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hI, smul_eq_mul]
    at hlow
  rw [intervalIntegral.integral_add (hhi.const_mul 8) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hI, smul_eq_mul]
    at hupp
  unfold halfEnergy
  constructor
  · calc ‖a‖ ^ 2 / 4 - c ^ 2 =
          (4 * T)⁻¹ * (2 * (T * ‖a‖ ^ 2 / 2) - (s + T - s) * (4 * c ^ 2)) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  · calc _ ≤ (4 * T)⁻¹ * (8 * (T * ‖a‖ ^ 2 / 2) + (s + T - s) * (8 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left hupp (by positivity)
      _ = ‖a‖ ^ 2 + 2 * c ^ 2 := by field_simp; ring

/-- **The half-integer signature of a record near a half-frequency wave.** A `2T`-periodic
continuous record `f` (`T = π/ν`) with `|f − g − Re(a e^{iνt})| ≤ c` for a `T`-periodic `g` has
the same half-integer energy over every window, in `[‖a‖²/4 − c², ‖a‖² + 2c²]`; if
`4c² < ‖a‖²` it is positive, every window has a nonzero half-integer coefficient and `f − y ↛ 0`
for every `T`-periodic `y` (`halfEnergy_two_periodic`, `halfEnergy_near_halfWave`,
`tendsto_halfEnergy_of_tendsto`). -/
@[tmio T, powerlib_foundation] theorem halfEnergy_signature {ν : ℝ} (hν : 0 < ν) {f g : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ t, f (t + 2 * Real.pi / ν) = f t)
    (hg : ∀ t, g (t + Real.pi / ν) = g t) {a : ℂ} {c : ℝ}
    (hd : ∀ t, |f t - g t - (a * Complex.exp (((ν * t : ℝ) : ℂ) * I)).re| ≤ c) :
    (∀ s, halfEnergy (Real.pi / ν) f s = halfEnergy (Real.pi / ν) f 0) ∧
      (∀ s, ‖a‖ ^ 2 / 4 - c ^ 2 ≤ halfEnergy (Real.pi / ν) f s ∧
        halfEnergy (Real.pi / ν) f s ≤ ‖a‖ ^ 2 + 2 * c ^ 2) ∧
      (4 * c ^ 2 < ‖a‖ ^ 2 → ∀ s, 0 < halfEnergy (Real.pi / ν) f s ∧
        (∃ k : ℤ, coeff (mul_pos two_pos (div_pos Real.pi_pos hν)) (fun t => f (s + t))
          (2 * k + 1) ≠ 0) ∧
        ∀ y : ℝ → ℝ, (∀ t, y (t + Real.pi / ν) = y t) →
          ¬ Tendsto (fun t => f t - y t) atTop (𝓝 0)) := by
  have hT : 0 < Real.pi / ν := div_pos Real.pi_pos hν
  have hp2 : ∀ t, f (t + 2 * (Real.pi / ν)) = f t := fun t => by
    rw [show 2 * (Real.pi / ν) = 2 * Real.pi / ν by ring]; exact hp t
  obtain ⟨hconst, hpos⟩ := halfEnergy_two_periodic hT hf hp2
  have hb := fun s => halfEnergy_near_halfWave hν hf hg hd s
  refine ⟨hconst, hb, fun hc s => ?_⟩
  have h0 : 0 < halfEnergy (Real.pi / ν) f 0 := by linarith [(hb 0).1]
  have hne : ∃ t, f (t + Real.pi / ν) ≠ f t := by
    by_contra h
    push Not at h
    have : halfEnergy (Real.pi / ν) f 0 = 0 := by simp [halfEnergy, h]
    linarith
  obtain ⟨h1, h2⟩ := hpos hne s
  refine ⟨h1, h2, fun y hy hlim => ?_⟩
  have ht := tendsto_halfEnergy_of_tendsto hT hy hlim
  have ht' : Tendsto (fun _ : ℝ => halfEnergy (Real.pi / ν) f 0) atTop (𝓝 0) :=
    ht.congr fun r => hconst r
  have := tendsto_nhds_unique tendsto_const_nhds ht'
  linarith

/-- `‖√ε w‖² = ε‖w‖²` for `ε > 0`: the energy of a wave of amplitude `√ε w`. -/
@[tmio T, powerlib_foundation] theorem norm_sqrt_mul {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖((√ε : ℝ) : ℂ) * w‖ ^ 2 = ε * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hε.le]

/-- **Growth of half-integer content does not single out a negative multiplier
(counterexample).** The solution `x = eᵗ` of `ẋ = x` (a `T`-periodic system for every `T`) is a
Floquet mode with the positive multiplier `μ = e^T > 1`, yet its half-integer energy is positive
and grows by `e^{2T} = μ²` per period, exactly as for a flip mode. -/
@[tmio T, powerlib_foundation] theorem exp_halfEnergy_growth (hT : 0 < T) (s : ℝ) :
    (∀ t, HasDerivAt Real.exp (Real.exp t) t) ∧ (∀ t, Real.exp (t + T) = Real.exp T * Real.exp t) ∧
      0 < halfEnergy T Real.exp s ∧
      halfEnergy T Real.exp (s + T) = Real.exp T ^ 2 * halfEnergy T Real.exp s := by
  refine ⟨fun t => Real.hasDerivAt_exp t, fun t => by rw [Real.exp_add, mul_comm], ?_, ?_⟩
  · unfold halfEnergy
    refine mul_pos (by positivity) (intervalIntegral.integral_pos (by linarith)
      ((Real.continuous_exp.sub (Real.continuous_exp.comp
        (continuous_id.add continuous_const))).pow 2).continuousOn
      (fun t _ => sq_nonneg _) ⟨s, ⟨le_rfl, by linarith⟩, ?_⟩)
    have : Real.exp s < Real.exp (s + T) := Real.exp_lt_exp.2 (by linarith)
    nlinarith
  · unfold halfEnergy
    have e1 := intervalIntegral.integral_comp_add_right
      (fun t => (Real.exp t - Real.exp (t + T)) ^ 2) T (a := s) (b := s + T)
    rw [show s + T + T = s + T + T from rfl, ← e1]
    have e2 : ∀ t, (Real.exp (t + T) - Real.exp (t + T + T)) ^ 2 =
        Real.exp T ^ 2 * (Real.exp t - Real.exp (t + T)) ^ 2 := fun t => by
      simp only [Real.exp_add]; ring
    simp only [e2, intervalIntegral.integral_const_mul]
    ring

/-- **The multiplier sign in the energy split of a real Floquet mode.** If `f(t + T) = μ f(t)` on
the window `[s, s + T]`, then with `P = (1/(4T)) ∫_s^{s+T} f²` the half-integer energy is
`(1 − μ)² P` and the integer-frequency energy is `(1 + μ)² P`. -/
@[tmio T, powerlib_foundation] theorem mode_energy_split {f : ℝ → ℝ} {μ s : ℝ}
    (hf : ∀ t ∈ uIcc s (s + T), f (t + T) = μ * f t) :
    halfEnergy T f s = (1 - μ) ^ 2 * ((4 * T)⁻¹ * ∫ t in s..s + T, f t ^ 2) ∧
      intEnergy T f s = (1 + μ) ^ 2 * ((4 * T)⁻¹ * ∫ t in s..s + T, f t ^ 2) := by
  have e1 : ∫ t in s..s + T, (f t - f (t + T)) ^ 2 = ∫ t in s..s + T, (1 - μ) ^ 2 * f t ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by simp only [hf t ht]; ring
  have e2 : ∫ t in s..s + T, (f t + f (t + T)) ^ 2 = ∫ t in s..s + T, (1 + μ) ^ 2 * f t ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by simp only [hf t ht]; ring
  unfold halfEnergy intEnergy
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  constructor <;> ring

/-- **Discriminator of the multiplier sign.** For a real Floquet mode `f(t + T) = μ f(t)` with
`∫_s^{s+T} f² > 0`, the half-integer energy exceeds the integer-frequency energy iff `μ < 0`. -/
@[tmio T, powerlib_foundation] theorem intEnergy_lt_halfEnergy_iff (hT : 0 < T) {f : ℝ → ℝ}
    {μ : ℝ} (hf : ∀ t, f (t + T) = μ * f t) {s : ℝ} (hP : 0 < ∫ t in s..s + T, f t ^ 2) :
    intEnergy T f s < halfEnergy T f s ↔ μ < 0 := by
  obtain ⟨h1, h2⟩ := mode_energy_split (s := s) fun t _ => hf t
  have hP' : 0 < (4 * T)⁻¹ * ∫ t in s..s + T, f t ^ 2 := mul_pos (by positivity) hP
  rw [h1, h2, mul_lt_mul_iff_left₀ hP']
  constructor <;> intro h <;> nlinarith

/-- **Fold identity with growth, continuous signals.** For `f` continuous on `[0, 2T]` with
`f(t + T) = μ f(t)` on `[0, T]` (`μ` real): the half-integer energy over `[0, 2T]` is
`(1 − μ)² (1/(4T)) ∫₀ᵀ f²` and the integer energy `(1 + μ)² (1/(4T)) ∫₀ᵀ f²`
(`hasSum_halfEnergy`, `hasSum_intEnergy` at `s = 0` and `mode_energy_split`). -/
@[tmio T, powerlib_foundation] theorem hasSum_sq_coeff_floquet (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (2 * T))) {μ : ℝ} (hμ : ∀ t ∈ Icc 0 T, f (t + T) = μ * f t) :
    HasSum (fun k : ℤ => ‖coeff (mul_pos two_pos hT) f (2 * k + 1)‖ ^ 2)
        ((1 - μ) ^ 2 * ((4 * T)⁻¹ * ∫ t in (0 : ℝ)..T, f t ^ 2)) ∧
      HasSum (fun k : ℤ => ‖coeff (mul_pos two_pos hT) f (2 * k)‖ ^ 2)
        ((1 + μ) ^ 2 * ((4 * T)⁻¹ * ∫ t in (0 : ℝ)..T, f t ^ 2)) := by
  have hf' : ContinuousOn f (Icc 0 (0 + 2 * T)) := by rwa [zero_add]
  obtain ⟨e1, e2⟩ := mode_energy_split (T := T) (s := 0) fun t ht =>
    hμ t (by rwa [zero_add, uIcc_of_le hT.le] at ht)
  have h1 := hasSum_halfEnergy hT hf'
  have h2 := hasSum_intEnergy hT hf'
  rw [e1] at h1
  rw [e2] at h2
  simp only [zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- **The differenced record isolates the mode.** If `x = y + p` with `y` `T`-periodic (the forced
orbit) and `p(t + T) = μ p(t)` (a real Floquet mode), the differenced record
`d(t) = x(t) − x(t + T)` equals `(1 − μ) p(t)` and is again a mode of multiplier `μ`; the forced
orbit cancels, so `intEnergy_lt_halfEnergy_iff` applies to `d`. -/
@[tmio T, powerlib_foundation] theorem differenced_mode {x y p : ℝ → ℝ} {μ : ℝ}
    (hx : ∀ t, x t = y t + p t) (hy : ∀ t, y (t + T) = y t) (hp : ∀ t, p (t + T) = μ * p t)
    (t : ℝ) :
    x t - x (t + T) = (1 - μ) * p t ∧
      x (t + T) - x (t + T + T) = μ * (x t - x (t + T)) := by
  simp only [hx, hy, hp]
  constructor <;> ring

/-! ## The unstable side: a real Floquet multiplier `|μ| > 1` -/

section Instability

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One interval of a solution of `ḋ = J(t) d + r`, `‖r‖ ≤ κ ‖d‖`: Grönwall growth
`‖d(t)‖ ≤ ‖d(τ)‖ e^{(M+κ)(t−τ)}` and the distance `κ e^{(M+κ)h} g(h) ‖d(τ)‖` from the linear
prediction `Φ(τ + h, τ) d(τ)` (`g` the Grönwall factor of `‖J‖ ≤ M`). -/
@[tmio T, powerlib_foundation] private theorem perturbed_step {J : ℝ → Matrix X X ℝ}
    (hJc : Continuous J) {M κ : ℝ} (hM : ∀ t, ‖J t‖ ≤ M) (hκ : 0 ≤ κ) {d d' : ℝ → X → ℝ}
    {τ h : ℝ} (hh : 0 ≤ h) (hdc : ContinuousOn d (Icc τ (τ + h)))
    (hdd : ∀ t ∈ Ico τ (τ + h), HasDerivWithinAt d (d' t) (Ici t) t)
    (hr : ∀ t ∈ Ico τ (τ + h), ‖d' t - J t *ᵥ d t‖ ≤ κ * ‖d t‖) :
    (∀ t ∈ Icc τ (τ + h), ‖d t‖ ≤ ‖d τ‖ * Real.exp ((M + κ) * (t - τ))) ∧
      ‖d (τ + h) - transition J (τ + h) τ *ᵥ d τ‖ ≤
        κ * Real.exp ((M + κ) * h) * gronwallBound 0 M 1 h * ‖d τ‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hJd : ∀ t (z : X → ℝ), ‖J t *ᵥ z‖ ≤ M * ‖z‖ := fun t z =>
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K := M + κ) (ε := 0) hdc hdd le_rfl
    (fun t ht => by
      have h1 := hr t ht
      have h2 := hJd t (d t)
      calc ‖d' t‖ = ‖(d' t - J t *ᵥ d t) + J t *ᵥ d t‖ := by rw [sub_add_cancel]
        _ ≤ ‖d' t - J t *ᵥ d t‖ + ‖J t *ᵥ d t‖ := norm_add_le _ _
        _ ≤ (M + κ) * ‖d t‖ + 0 := by linarith)
  have hb : ∀ t ∈ Icc τ (τ + h), ‖d t‖ ≤ ‖d τ‖ * Real.exp ((M + κ) * (t - τ)) := fun t ht => by
    have := hg t ht
    rwa [gronwallBound_ε0] at this
  refine ⟨hb, ?_⟩
  set e0 := d τ with he0
  set w : ℝ → X → ℝ := fun t => d t - transition J t τ *ᵥ e0 with hw
  have hΦd : ∀ t, HasDerivAt (fun z => transition J z τ *ᵥ e0)
      (J t *ᵥ (transition J t τ *ᵥ e0)) t := by
    intro t
    set Lm : Matrix X X ℝ →L[ℝ] (X → ℝ) :=
      LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip e0) with hLm
    have hLa : ∀ A : Matrix X X ℝ, Lm A = A *ᵥ e0 := fun A => rfl
    have h := (Lm.hasFDerivAt (x := transition J t τ)).comp_hasDerivAt t
      (Dynamics.stm_hasDerivAt hJc t τ)
    have h2 : HasDerivAt (fun z => transition J z τ *ᵥ e0) (Lm (J t * transition J t τ)) t := h
    rwa [hLa, ← Matrix.mulVec_mulVec] at h2
  have hwc : ContinuousOn w (Icc τ (τ + h)) :=
    hdc.sub (continuous_iff_continuousAt.2 fun t => (hΦd t).continuousAt).continuousOn
  have hwd : ∀ t ∈ Ico τ (τ + h), HasDerivWithinAt w
      (d' t - J t *ᵥ (transition J t τ *ᵥ e0)) (Ici t) t := fun t ht =>
    (hdd t ht).sub (hΦd t).hasDerivWithinAt
  have hw0 : ‖w τ‖ ≤ 0 := by
    simp [hw, he0, LinearSystems.stateTransitionMatrix_self]
  set B := κ * (‖e0‖ * Real.exp ((M + κ) * h)) with hB
  have hwb : ∀ t ∈ Ico τ (τ + h),
      ‖d' t - J t *ᵥ (transition J t τ *ᵥ e0)‖ ≤ M * ‖w t‖ + B := by
    intro t ht
    have hsplit : d' t - J t *ᵥ (transition J t τ *ᵥ e0) =
        (d' t - J t *ᵥ d t) + J t *ᵥ w t := by
      simp only [hw, Matrix.mulVec_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := hr t ht
    have h2 := hJd t (w t)
    have h3 : κ * ‖d t‖ ≤ B := by
      rw [hB]
      refine mul_le_mul_of_nonneg_left ((hb t (Ico_subset_Icc_self ht)).trans ?_) hκ
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
    linarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hwc hwd hw0 hwb (τ + h)
    ⟨by linarith, le_rfl⟩
  rw [show τ + h - τ = h by ring, Dynamics.gronwallBound_zero_eq_mul] at hgr
  calc ‖d (τ + h) - transition J (τ + h) τ *ᵥ d τ‖ = ‖w (τ + h)‖ := rfl
    _ ≤ B * gronwallBound 0 M 1 h := hgr
    _ = κ * Real.exp ((M + κ) * h) * gronwallBound 0 M 1 h * ‖d τ‖ := by rw [hB]; ring

omit [DecidableEq X] in
/-- The antiperiodic part `d(t) = x(t) − x(t + T)` of a solution in the `η`-tube of a periodic
orbit of a `T`-periodic field: continuity, derivative, and the linearized equation
`ḋ = J d + r`, `‖r‖ ≤ L η ‖d‖` (the orbit cancels). -/
@[tmio T, powerlib_foundation] private theorem antiperiodic_part {G : ℝ → (X → ℝ) → X → ℝ}
    {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ} (hT : 0 < T) (hGp : ∀ t z, G (t + T) z = G t z)
    (hxsp : ∀ t, xs (t + T) = xs t) {ρ L η : ℝ} (hL : 0 ≤ L) (hηρ : η ≤ ρ)
    (hR : ∀ t e e', ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
      ‖G t (xs t + e) - G t (xs t + e') - J t *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖)
    {x : ℝ → X → ℝ} {s E : ℝ} (hx : IsIntegralCurveOn x G (Icc s E))
    (htube : ∀ t ∈ Icc s E, ‖x t - xs t‖ ≤ η) :
    (∀ u w, s ≤ u → w + T ≤ E → ContinuousOn (fun t => x t - x (t + T)) (Icc u w)) ∧
      (∀ t, s ≤ t → t + T < E → HasDerivWithinAt (fun t => x t - x (t + T))
        (G t (x t) - G t (x (t + T))) (Ici t) t) ∧
      (∀ t, s ≤ t → t + T ≤ E →
        ‖(G t (x t) - G t (x (t + T))) - J t *ᵥ (x t - x (t + T))‖ ≤
          L * η * ‖x t - x (t + T)‖) := by
  have hxc : ContinuousOn x (Icc s E) := hx.continuousOn
  have hxd : ∀ t, s ≤ t → t < E → HasDerivWithinAt x (G t (x t)) (Ici t) t :=
    fun t h1 h2 => (hx t ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h1, h2⟩)
  refine ⟨fun u w hu hw => ?_, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · exact (hxc.mono fun t ht => ⟨hu.trans ht.1, by linarith [ht.2]⟩).sub
      (hxc.comp (continuous_id.add continuous_const).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · have hA := hxd t h1 (by linarith)
    have hB' := hxd (t + T) (by linarith) h2
    have hsh : HasDerivWithinAt (fun t => x (t + T)) (G (t + T) (x (t + T))) (Ici t) t := by
      have := hB'.scomp t ((hasDerivAt_id' t).add_const T).hasDerivWithinAt (s := Ici t)
        (fun u hu => by simp only [mem_Ici] at hu ⊢; linarith)
      rwa [one_smul] at this
    rw [← hGp t (x (t + T))]
    exact hA.sub hsh
  · have e1 := htube t ⟨h1, by linarith⟩
    have e2 := htube (t + T) ⟨by linarith, h2⟩
    rw [hxsp] at e2
    have h := hR t (x t - xs t) (x (t + T) - xs t) (e1.trans hηρ) (e2.trans hηρ)
    rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le e1 e2) hL)
      (norm_nonneg _))

/-- The first period of a solution in the `η`-tube: its deviation from `xs` differs from the
linear prediction by at most `L η e^{(M+Lη)T} g(T)` times the initial deviation. -/
@[tmio T, powerlib_foundation] private theorem first_period {G : ℝ → (X → ℝ) → X → ℝ}
    {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ} (hT : 0 < T) (hJc : Continuous J) {M : ℝ}
    (hM : ∀ t, ‖J t‖ ≤ M) (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) {ρ L η : ℝ} (hL : 0 ≤ L)
    (hηρ : η ≤ ρ)
    (hR : ∀ t e e', ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
      ‖G t (xs t + e) - G t (xs t + e') - J t *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖)
    {x : ℝ → X → ℝ} {s E : ℝ} (hE : s + T ≤ E) (hx : IsIntegralCurveOn x G (Icc s E))
    (htube : ∀ t ∈ Icc s E, ‖x t - xs t‖ ≤ η) :
    ‖x (s + T) - xs (s + T) - monodromy J T s *ᵥ (x s - xs s)‖ ≤
      L * η * Real.exp ((M + L * η) * T) * gronwallBound 0 M 1 T * ‖x s - xs s‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (htube s ⟨le_rfl, by linarith⟩)
  have hxsc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  have hxc : ContinuousOn x (Icc s E) := hx.continuousOn
  have hxd : ∀ t, s ≤ t → t < E → HasDerivWithinAt x (G t (x t)) (Ici t) t :=
    fun t h1 h2 => (hx t ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h1, h2⟩)
  obtain ⟨-, h⟩ := perturbed_step hJc hM (mul_nonneg hL hη0) (d := fun t => x t - xs t)
    (d' := fun t => G t (x t) - G t (xs t)) (τ := s) (h := T) hT.le
    ((hxc.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩).sub hxsc.continuousOn)
    (fun t ht => (hxd t ht.1 (by linarith [ht.2])).sub (hxs t).hasDerivWithinAt)
    (fun t ht => by
      have e1 := htube t ⟨ht.1, by linarith [ht.2]⟩
      have h := hR t (x t - xs t) 0 (e1.trans hηρ) (by rw [norm_zero]; linarith)
      rw [add_sub_cancel, add_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hL)
        (norm_nonneg _)))
  exact h

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem halfEnergyVec_eq_dot (hT : 0 < T)
    {x : ℝ → X → ℝ} {r : ℝ} (hc : ContinuousOn (fun t => x t - x (t + T)) (Icc r (r + T))) :
    halfEnergyVec T x r =
      (4 * T)⁻¹ * ∫ t in r..r + T, (x t - x (t + T)) ⬝ᵥ (x t - x (t + T)) := by
  have hint : ∀ i ∈ (Finset.univ : Finset X),
      IntervalIntegrable (fun t => (x t i - x (t + T) i) ^ 2) volume r (r + T) := fun i _ =>
    (((continuous_apply i).comp_continuousOn hc).pow 2).intervalIntegrable_of_Icc (by linarith)
  unfold halfEnergyVec halfEnergy
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum hint]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [dotProduct, sq]

/-- The quadratic Chetaev form of a real multiplier: from the Stein certificate
`Dᵀ H D − a² H = I` (`b < a < |μ|`), `V(z) = zᵀ H z` satisfies `V ≤ Q ‖z‖²`,
`V(D z + r) ≥ a² V(z)` for `‖r‖ ≤ σ ‖z‖`, and is `≥ θ² P / 2` on `θ(1 − μ) v + q`,
`‖q‖ ≤ σ |θ| ‖v‖`, for every `σ ≤ σ₀`. -/
@[tmio T, powerlib_foundation] private theorem chetaev_form (D : Matrix X X ℝ) {v : X → ℝ}
    (hv : v ≠ 0) {μ : ℝ} (hDv : D *ᵥ v = μ • v) (hμ1 : μ ≠ 1) {b : ℝ} (hb : 0 ≤ b)
    (hbμ : b < |μ|) :
    ∃ (a : ℝ) (H : Matrix X X ℝ) (Q P σ₀ : ℝ), b < a ∧ 0 < Q ∧ 0 < P ∧ 0 < σ₀ ∧ σ₀ ≤ 1 ∧
      (∀ z : X → ℝ, z ⬝ᵥ (H *ᵥ z) ≤ Q * ‖z‖ ^ 2) ∧
      (∀ σ, 0 ≤ σ → σ ≤ σ₀ → ∀ z r : X → ℝ, ‖r‖ ≤ σ * ‖z‖ →
        a ^ 2 * (z ⬝ᵥ (H *ᵥ z)) ≤ (D *ᵥ z + r) ⬝ᵥ (H *ᵥ (D *ᵥ z + r))) ∧
      (∀ σ, 0 ≤ σ → σ ≤ σ₀ → ∀ (θ : ℝ) (q : X → ℝ), ‖q‖ ≤ σ * |θ| * ‖v‖ →
        θ ^ 2 * P / 2 ≤ ((θ * (1 - μ)) • v + q) ⬝ᵥ (H *ᵥ ((θ * (1 - μ)) • v + q))) := by
  obtain ⟨a, H, hba, haμ, -, hst⟩ := powerlib.Map.exists_stein_in_interval D hb hbμ
  have ha0 : 0 < a := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Fintype.card X : ℝ) * ‖H‖ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hB : ∀ u w : X → ℝ, |u ⬝ᵥ (H *ᵥ w)| ≤ Q * ‖u‖ * ‖w‖ := fun u w => by
    refine (powerlib.Periodic.abs_dotProduct_le_card u (H *ᵥ w)).trans ?_
    calc (Fintype.card X : ℝ) * ‖u‖ * ‖H *ᵥ w‖ ≤ Fintype.card X * ‖u‖ * (‖H‖ * ‖w‖) := by
          gcongr; exact Matrix.linfty_opNorm_mulVec _ _
      _ = Q * ‖u‖ * ‖w‖ := by rw [hQ]; ring
  have hVle : ∀ z : X → ℝ, z ⬝ᵥ (H *ᵥ z) ≤ Q * ‖z‖ ^ 2 := fun z => by
    have := hB z z
    calc z ⬝ᵥ (H *ᵥ z) ≤ |z ⬝ᵥ (H *ᵥ z)| := le_abs_self _
      _ ≤ Q * ‖z‖ * ‖z‖ := this
      _ = Q * ‖z‖ ^ 2 := by ring
  have hVD : ∀ z : X → ℝ,
      (D *ᵥ z) ⬝ᵥ (H *ᵥ (D *ᵥ z)) = a ^ 2 * (z ⬝ᵥ (H *ᵥ z)) + z ⬝ᵥ z := fun z => by
    rw [powerlib.Map.dotProduct_mulVec_conj, show Dᵀ * H * D = a ^ 2 • H + 1 by
      rw [← hst]; abel, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_lt_of_le (by positivity) (SingularPerturbation.norm_sq_le_dotProduct_self v)
  have hμa : a ^ 2 < μ ^ 2 := by
    rw [← sq_abs μ]; exact pow_lt_pow_left₀ haμ ha0.le two_ne_zero
  have hVv : 0 < v ⬝ᵥ (H *ᵥ v) := by
    have h1 := hVD v
    rw [hDv] at h1
    have h2 : (μ • v) ⬝ᵥ (H *ᵥ (μ • v)) = μ ^ 2 * (v ⬝ᵥ (H *ᵥ v)) := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [h2] at h1
    exact (pos_iff_pos_of_mul_pos
      (show 0 < (μ ^ 2 - a ^ 2) * (v ⬝ᵥ (H *ᵥ v)) by linarith)).1 (by linarith)
  have hQp : 0 < Q := by
    have := hVle v
    rcases hQ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at this; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (1 - μ) ^ 2 * (v ⬝ᵥ (H *ᵥ v)) := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hμ1))))) hVv
  obtain ⟨Bc, hBc⟩ : ∃ Bc, Bc = 1 + Q * (2 * ‖D‖ + 1) +
      2 * Q * ‖v‖ ^ 2 * (2 * |1 - μ| + 1) / P := ⟨_, rfl⟩
  have hBc1 : 0 ≤ Q * (2 * ‖D‖ + 1) := by positivity
  have hBc2 : 0 ≤ 2 * Q * ‖v‖ ^ 2 * (2 * |1 - μ| + 1) / P := by positivity
  have hBc0 : 1 ≤ Bc := by rw [hBc]; linarith
  have hBcp : 0 < Bc := by linarith
  refine ⟨a, H, Q, P, 1 / Bc, hba, hQp, hP0, by positivity, (div_le_one hBcp).2 hBc0, hVle,
    ?_, ?_⟩
  · intro σ hσ0 hσB z r hr
    have hσB' : σ * Bc ≤ 1 := by rwa [le_div_iff₀ hBcp] at hσB
    have hσ1 : σ ≤ 1 := (le_mul_of_one_le_right hσ0 hBc0).trans hσB'
    have hσD : Q * σ * (2 * ‖D‖ + 1) ≤ 1 :=
      calc Q * σ * (2 * ‖D‖ + 1) = σ * (Q * (2 * ‖D‖ + 1)) := by ring
        _ ≤ σ * Bc := mul_le_mul_of_nonneg_left (by rw [hBc]; linarith) hσ0
        _ ≤ 1 := hσB'
    have hexp : (D *ᵥ z + r) ⬝ᵥ (H *ᵥ (D *ᵥ z + r)) = (D *ᵥ z) ⬝ᵥ (H *ᵥ (D *ᵥ z)) +
        ((D *ᵥ z) ⬝ᵥ (H *ᵥ r) + r ⬝ᵥ (H *ᵥ (D *ᵥ z)) + r ⬝ᵥ (H *ᵥ r)) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
    have hDz : ‖D *ᵥ z‖ ≤ ‖D‖ * ‖z‖ := Matrix.linfty_opNorm_mulVec _ _
    have hzz := SingularPerturbation.norm_sq_le_dotProduct_self z
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
    have hcross : |(D *ᵥ z) ⬝ᵥ (H *ᵥ r)| + |r ⬝ᵥ (H *ᵥ (D *ᵥ z))| + |r ⬝ᵥ (H *ᵥ r)| ≤
        ‖z‖ ^ 2 := by
      have h1 := hB (D *ᵥ z) r
      have h2 := hB r (D *ᵥ z)
      have h3 := hB r r
      calc _ ≤ Q * ‖D *ᵥ z‖ * ‖r‖ + Q * ‖r‖ * ‖D *ᵥ z‖ + Q * ‖r‖ * ‖r‖ := by linarith
        _ ≤ Q * (‖D‖ * ‖z‖) * (σ * ‖z‖) + Q * (σ * ‖z‖) * (‖D‖ * ‖z‖) +
            Q * (σ * ‖z‖) * (σ * ‖z‖) := by gcongr
        _ = Q * σ * (2 * ‖D‖ + σ) * ‖z‖ ^ 2 := by ring
        _ ≤ Q * σ * (2 * ‖D‖ + 1) * ‖z‖ ^ 2 := by gcongr
        _ ≤ 1 * ‖z‖ ^ 2 := by gcongr
        _ = ‖z‖ ^ 2 := one_mul _
    have n1 := neg_abs_le ((D *ᵥ z) ⬝ᵥ (H *ᵥ r))
    have n2 := neg_abs_le (r ⬝ᵥ (H *ᵥ (D *ᵥ z)))
    have n3 := neg_abs_le (r ⬝ᵥ (H *ᵥ r))
    rw [hexp, hVD]
    linarith
  · intro σ hσ0 hσB θ q hqn
    have hσB' : σ * Bc ≤ 1 := by rwa [le_div_iff₀ hBcp] at hσB
    have hσ1 : σ ≤ 1 := (le_mul_of_one_le_right hσ0 hBc0).trans hσB'
    have hσP : Q * σ * ‖v‖ ^ 2 * (2 * |1 - μ| + 1) ≤ P / 2 := by
      have h1 : σ * (2 * Q * ‖v‖ ^ 2 * (2 * |1 - μ| + 1) / P) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by rw [hBc]; linarith) hσ0).trans hσB'
      rw [mul_div_assoc', div_le_one hP0] at h1
      linarith
    have hexp : ((θ * (1 - μ)) • v + q) ⬝ᵥ (H *ᵥ ((θ * (1 - μ)) • v + q)) =
        (θ * (1 - μ)) ^ 2 * (v ⬝ᵥ (H *ᵥ v)) +
        (θ * (1 - μ)) * (v ⬝ᵥ (H *ᵥ q) + q ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ (H *ᵥ q) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [hexp]
    have hA : |v ⬝ᵥ (H *ᵥ q) + q ⬝ᵥ (H *ᵥ v)| ≤ 2 * Q * σ * |θ| * ‖v‖ ^ 2 := by
      calc _ ≤ |v ⬝ᵥ (H *ᵥ q)| + |q ⬝ᵥ (H *ᵥ v)| := abs_add_le _ _
        _ ≤ Q * ‖v‖ * ‖q‖ + Q * ‖q‖ * ‖v‖ := add_le_add (hB v q) (hB q v)
        _ ≤ Q * ‖v‖ * (σ * |θ| * ‖v‖) + Q * (σ * |θ| * ‖v‖) * ‖v‖ := by gcongr
        _ = 2 * Q * σ * |θ| * ‖v‖ ^ 2 := by ring
    have hαA : -(2 * Q * σ * |1 - μ| * θ ^ 2 * ‖v‖ ^ 2) ≤
        θ * (1 - μ) * (v ⬝ᵥ (H *ᵥ q) + q ⬝ᵥ (H *ᵥ v)) := by
      have h1 := neg_abs_le (θ * (1 - μ) * (v ⬝ᵥ (H *ᵥ q) + q ⬝ᵥ (H *ᵥ v)))
      rw [abs_mul, abs_mul] at h1
      have h2 : |θ| * |1 - μ| * |v ⬝ᵥ (H *ᵥ q) + q ⬝ᵥ (H *ᵥ v)| ≤
          |θ| * |1 - μ| * (2 * Q * σ * |θ| * ‖v‖ ^ 2) := by gcongr
      have h3 : |θ| * |1 - μ| * (2 * Q * σ * |θ| * ‖v‖ ^ 2) =
          2 * Q * σ * |1 - μ| * θ ^ 2 * ‖v‖ ^ 2 := by
        rw [← sq_abs θ]; ring
      linarith
    have hVq : -(Q * σ * θ ^ 2 * ‖v‖ ^ 2) ≤ q ⬝ᵥ (H *ᵥ q) := by
      have h1 := neg_abs_le (q ⬝ᵥ (H *ᵥ q))
      have h2 : |q ⬝ᵥ (H *ᵥ q)| ≤ Q * ‖q‖ * ‖q‖ := hB q q
      have h3 : Q * ‖q‖ * ‖q‖ ≤ Q * (σ * |θ| * ‖v‖) * (σ * |θ| * ‖v‖) := by gcongr
      have h4 : Q * (σ * |θ| * ‖v‖) * (σ * |θ| * ‖v‖) ≤ Q * σ * θ ^ 2 * ‖v‖ ^ 2 := by
        have e : Q * (σ * |θ| * ‖v‖) * (σ * |θ| * ‖v‖) = (Q * θ ^ 2 * ‖v‖ ^ 2) * σ * σ := by
          rw [← sq_abs θ]; ring
        rw [e]
        have hQt : 0 ≤ Q * θ ^ 2 * ‖v‖ ^ 2 := by positivity
        calc Q * θ ^ 2 * ‖v‖ ^ 2 * σ * σ ≤ Q * θ ^ 2 * ‖v‖ ^ 2 * σ * 1 := by gcongr
          _ = Q * σ * θ ^ 2 * ‖v‖ ^ 2 := by ring
      linarith
    have hmain : (θ * (1 - μ)) ^ 2 * (v ⬝ᵥ (H *ᵥ v)) = θ ^ 2 * P := by rw [hP]; ring
    have hθP : 2 * Q * σ * |1 - μ| * θ ^ 2 * ‖v‖ ^ 2 + Q * σ * θ ^ 2 * ‖v‖ ^ 2 ≤
        θ ^ 2 * (P / 2) := by
      have e : 2 * Q * σ * |1 - μ| * θ ^ 2 * ‖v‖ ^ 2 + Q * σ * θ ^ 2 * ‖v‖ ^ 2 =
          θ ^ 2 * (Q * σ * ‖v‖ ^ 2 * (2 * |1 - μ| + 1)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hσP (sq_nonneg θ)
    linarith

/-- **Unstable side: growth of the half-integer energy along a real Floquet multiplier.**
`xs` is a `T`-periodic solution of the `T`-periodic system `ẋ = G(t, x)`; `J(t)` (continuous,
`T`-periodic) linearizes `G` along `xs` with the two-point remainder
`‖G(t, xs + e) − G(t, xs + e') − J(t)(e − e')‖ ≤ L max(‖e‖, ‖e'‖) ‖e − e'‖` on the `ρ`-tube.
Let `μ ≠ 1` be a real Floquet multiplier and `0 ≤ b < |μ|`. Then, for the real eigenvector `v`
of the monodromy at `s`, there are `c > 0`, `C ≥ 0` and a tube radius `η ∈ (0, ρ]` such that every
solution `x` with `x(s) = xs(s) + θ v` that stays in the `η`-tube on `[s, s + (n + 2)T]` has
`halfEnergyVec T x s ≤ C θ²` and `c θ² b^{2k} ≤ halfEnergyVec T x (s + kT)` for `k ≤ n`.
The proof is a Chetaev argument on the antiperiodic part `d(t) = x(t) − x(t + T)` (where `xs`
cancels) with a Stein certificate `Dᵀ H D − a² H = I`, `b < a < |μ|`. -/
@[tmio T, powerlib_foundation] theorem halfEnergy_growth_of_real_multiplier
    {G : ℝ → (X → ℝ) → X → ℝ} {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ} (hT : 0 < T)
    (hJc : Continuous J) (hJp : Periodic J T) (hGp : ∀ t z, G (t + T) z = G t z)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hR : ∀ t e e', ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
      ‖G t (xs t + e) - G t (xs t + e') - J t *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖)
    {μ : ℝ} (hμ : (μ : ℂ) ∈ spectrum ℂ ((monodromy J T 0).map (algebraMap ℝ ℂ)))
    (hμ1 : μ ≠ 1) {b : ℝ} (hb : 0 ≤ b) (hbμ : b < |μ|) (s : ℝ) :
    ∃ v : X → ℝ, v ≠ 0 ∧ monodromy J T s *ᵥ v = μ • v ∧
      ∃ c C η : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < η ∧ η ≤ ρ ∧ ∀ (θ : ℝ) (n : ℕ) (x : ℝ → X → ℝ),
        x s = xs s + θ • v → IsIntegralCurveOn x G (Icc s (s + (n + 2) * T)) →
        (∀ t ∈ Icc s (s + (n + 2) * T), ‖x t - xs t‖ ≤ η) →
        halfEnergyVec T x s ≤ C * θ ^ 2 ∧
          ∀ k ≤ n, c * θ ^ 2 * b ^ (2 * k) ≤ halfEnergyVec T x (s + k * T) := by
  obtain ⟨M, hM⟩ := powerlib.Periodic.exists_bound_of_periodic hJc hJp hT
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hμD : (μ : ℂ) ∈ spectrum ℂ ((monodromy J T s).map (algebraMap ℝ ℂ)) := by
    rw [powerlib.Periodic.spectrum_monodromy hJc hM hT.le hJp s]; exact hμ
  set D := monodromy J T s with hD
  obtain ⟨v, hv, hDv⟩ := Periodic.exists_real_eigvec hμD
  obtain ⟨a, H, Q, P, σ₀, hba, hQp, hP0, hσ₀, hσ₀1, hVle', hVstep', hVinit'⟩ :=
    chetaev_form D hv hDv hμ1 hb hbμ
  have ha0 : 0 < a := by linarith
  -- the tube radius
  obtain ⟨g, hg⟩ : ∃ g, g = gronwallBound 0 M 1 T := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ powerlib.Periodic.gronwallBound_zero_one_nonneg hM0 hT.le
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = Real.exp ((M + L * ρ) * T) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := hK1 ▸ (Real.exp_pos _).le
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = L * K1 * g := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min ρ (σ₀ / (C1 + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hρ (by positivity)
  have hηρ : η ≤ ρ := hη ▸ min_le_left _ _
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = L * η := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨ε1, hε1⟩ : ∃ ε1, ε1 = Real.exp ((M + κ) * T) := ⟨_, rfl⟩
  have hε10 : 0 < ε1 := hε1 ▸ Real.exp_pos _
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = κ * ε1 * g := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσσ₀ : σ ≤ σ₀ := by
    have h1 : ε1 ≤ K1 := by
      rw [hε1, hK1, hκ]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hηρ hL]) hT.le)
    have h2 : σ ≤ C1 * η := by
      calc σ = L * η * ε1 * g := by rw [hσ, hκ]
        _ ≤ L * η * K1 * g := by gcongr
        _ = C1 * η := by rw [hC1]; ring
    have h3 : η ≤ σ₀ / (C1 + 1) := hη ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    calc σ ≤ C1 * η := h2
      _ ≤ η * (C1 + 1) := by nlinarith
      _ ≤ σ₀ := h3
  have hσ1 : σ ≤ 1 := hσσ₀.trans hσ₀1
  obtain ⟨V, hV⟩ : ∃ V : (X → ℝ) → ℝ, ∀ z, V z = z ⬝ᵥ (H *ᵥ z) := ⟨_, fun _ => rfl⟩
  have hVle : ∀ z, V z ≤ Q * ‖z‖ ^ 2 := fun z => by rw [hV]; exact hVle' z
  have hVstep : ∀ z r : X → ℝ, ‖r‖ ≤ σ * ‖z‖ → a ^ 2 * V z ≤ V (D *ᵥ z + r) :=
    fun z r h => by rw [hV, hV]; exact hVstep' σ hσ0 hσσ₀ z r h
  have hVinit : ∀ (θ : ℝ) (q : X → ℝ), ‖q‖ ≤ σ * |θ| * ‖v‖ →
      θ ^ 2 * P / 2 ≤ V ((θ * (1 - μ)) • v + q) :=
    fun θ q h => by rw [hV]; exact hVinit' σ hσ0 hσσ₀ θ q h
  clear hVle' hVstep' hVinit'
  obtain ⟨c, hc⟩ : ∃ c, c = a ^ 2 * P / (8 * Q * ε1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = (Fintype.card X : ℝ) * ε1 ^ 2 * ‖v‖ ^ 2 * (|1 - μ| + 1) ^ 2 / 4 :=
    ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  refine ⟨v, hv, hDv, c, C, η, hc0, hC0, hη0, hηρ, fun θ n x hx0 hx htube => ?_⟩
  have hnT : (0 : ℝ) ≤ n * T := by positivity
  have hσeq : κ * Real.exp ((M + κ) * T) * gronwallBound 0 M 1 T = σ := by rw [hσ, hε1, hg]
  obtain ⟨hdc, hdd, hdr⟩ := antiperiodic_part hT hGp hxsp hL hηρ hR hx htube
  rw [← hκ] at hdr
  have hdotc : ∀ u w, s ≤ u → w + T ≤ s + (n + 2) * T →
      ContinuousOn (fun t => (x t - x (t + T)) ⬝ᵥ (x t - x (t + T))) (Icc u w) :=
    fun u w hu hw => (continuous_id.dotProduct continuous_id).comp_continuousOn (hdc u w hu hw)
  have hes : x s - xs s = θ • v := by rw [hx0, add_sub_cancel_left]
  have he1 := first_period hT hJc hM hxs hL hηρ hR (by linarith) hx htube
  rw [← hκ, hσeq, ← hD] at he1
  have hDθ : D *ᵥ (x s - xs s) = (θ * μ) • v := by
    rw [hes, Matrix.mulVec_smul, hDv, smul_smul]
  obtain ⟨q, hq⟩ : ∃ q, q = (x s - x (s + T)) - (θ * (1 - μ)) • v := ⟨_, rfl⟩
  have hqe : q = -((x (s + T) - xs (s + T)) - D *ᵥ (x s - xs s)) := by
    rw [hq, hDθ, hxsp, hx0, mul_sub, mul_one, sub_smul]; abel
  have hqn : ‖q‖ ≤ σ * |θ| * ‖v‖ := by
    rw [hqe, norm_neg]
    refine he1.trans (le_of_eq ?_)
    rw [hes, norm_smul, Real.norm_eq_abs]; ring
  have hds : x s - x (s + T) = (θ * (1 - μ)) • v + q := by rw [hq]; abel
  -- the form is positive on the initial antiperiodic part
  have hVd0 : θ ^ 2 * P / 2 ≤ V (x s - x (s + T)) := by
    rw [hds]; exact hVinit θ q hqn
  -- one period of the antiperiodic part: the Chetaev step
  have hstep : ∀ j : ℕ, j ≤ n → a ^ 2 * V (x (s + j * T) - x (s + j * T + T)) ≤
      V (x (s + j * T + T) - x (s + j * T + T + T)) := by
    intro j hj
    have hjn : (j : ℝ) * T ≤ n * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hT.le
    have hj0 : (0 : ℝ) ≤ j * T := by positivity
    obtain ⟨-, hr1⟩ := perturbed_step hJc hM hκ0 (d := fun t => x t - x (t + T))
      (d' := fun t => G t (x t) - G t (x (t + T))) (τ := s + j * T) (h := T) hT.le
      (hdc _ _ (by linarith) (by linarith))
      (fun t ht => hdd t (by linarith [ht.1]) (by linarith [ht.2]))
      (fun t ht => hdr t (by linarith [ht.1]) (by linarith [ht.2]))
    have hΦ : transition J (s + j * T + T) (s + j * T) = D := by
      rw [hD, monodromy, show s + j * T + T = s + T + j * T by ring]
      exact powerlib.Periodic.transition_add_period hJc hM (hJp.nat_mul j) (by linarith)
    rw [hΦ, hσeq] at hr1
    have := hVstep (x (s + j * T) - x (s + j * T + T))
      (x (s + j * T + T) - x (s + j * T + T + T) - D *ᵥ (x (s + j * T) - x (s + j * T + T)))
      hr1
    rwa [add_sub_cancel] at this
  have hgrow : ∀ k : ℕ, k ≤ n + 1 → (a ^ 2) ^ k * V (x s - x (s + T)) ≤
      V (x (s + k * T) - x (s + k * T + T)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have hidx : s + ((k + 1 : ℕ) : ℝ) * T = s + k * T + T := by push_cast; ring
      rw [hidx]
      calc (a ^ 2) ^ (k + 1) * V (x s - x (s + T)) =
            a ^ 2 * ((a ^ 2) ^ k * V (x s - x (s + T))) := by ring
        _ ≤ a ^ 2 * V (x (s + k * T) - x (s + k * T + T)) := by gcongr
        _ ≤ _ := h2
  -- the windows
  have hEint : ∀ r : ℝ, s ≤ r → r + 2 * T ≤ s + (n + 2) * T →
      halfEnergyVec T x r =
        (4 * T)⁻¹ * ∫ t in r..r + T, (x t - x (t + T)) ⬝ᵥ (x t - x (t + T)) :=
    fun r h1 h2 => halfEnergyVec_eq_dot hT (hdc r (r + T) h1 (by linarith))
  have hback : ∀ k : ℕ, k ≤ n → ∀ t ∈ Icc (s + k * T) (s + k * T + T),
      ‖x (s + k * T + T) - x (s + k * T + T + T)‖ ≤ ‖x t - x (t + T)‖ * ε1 := by
    intro k hk t ht
    have hkn : (k : ℝ) * T ≤ n * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT.le
    have hk0 : (0 : ℝ) ≤ k * T := by positivity
    obtain ⟨hb1, -⟩ := perturbed_step hJc hM hκ0 (d := fun t => x t - x (t + T))
      (d' := fun t => G t (x t) - G t (x (t + T))) (τ := t) (h := s + k * T + T - t)
      (by linarith [ht.2]) (hdc _ _ (by linarith [ht.1]) (by linarith))
      (fun u hu => hdd u (by linarith [ht.1, hu.1]) (by linarith [hu.2]))
      (fun u hu => hdr u (by linarith [ht.1, hu.1]) (by linarith [hu.2]))
    have := hb1 (s + k * T + T) ⟨by linarith [ht.2], by linarith⟩
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [hε1]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by linarith))
  have hlow : ∀ k ≤ n, c * θ ^ 2 * b ^ (2 * k) ≤ halfEnergyVec T x (s + k * T) := by
    intro k hk
    have hkn : (k : ℝ) * T ≤ n * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT.le
    have hk0 : (0 : ℝ) ≤ k * T := by positivity
    obtain ⟨W, hW⟩ : ∃ W, W = ‖x (s + k * T + T) - x (s + k * T + T + T)‖ := ⟨_, rfl⟩
    have hV1 : (a ^ 2) ^ (k + 1) * (θ ^ 2 * P / 2) ≤ Q * W ^ 2 := by
      have h1 := hgrow (k + 1) (by omega)
      have hidx : s + ((k + 1 : ℕ) : ℝ) * T = s + k * T + T := by push_cast; ring
      rw [hidx] at h1
      calc (a ^ 2) ^ (k + 1) * (θ ^ 2 * P / 2) ≤ (a ^ 2) ^ (k + 1) * V (x s - x (s + T)) :=
            mul_le_mul_of_nonneg_left hVd0 (by positivity)
        _ ≤ _ := h1
        _ ≤ Q * W ^ 2 := by rw [hW]; exact hVle _
    have hpt : ∀ t ∈ Icc (s + k * T) (s + k * T + T), W ^ 2 / ε1 ^ 2 ≤
        (x t - x (t + T)) ⬝ᵥ (x t - x (t + T)) := by
      intro t ht
      have h1 := hback k hk t ht
      rw [← hW] at h1
      have h2 : W ^ 2 ≤ (‖x t - x (t + T)‖ * ε1) ^ 2 :=
        pow_le_pow_left₀ (by rw [hW]; exact norm_nonneg _) h1 2
      rw [div_le_iff₀ (by positivity)]
      calc W ^ 2 ≤ ‖x t - x (t + T)‖ ^ 2 * ε1 ^ 2 := by rw [← mul_pow]; exact h2
        _ ≤ _ := by gcongr; exact SingularPerturbation.norm_sq_le_dotProduct_self _
    have hint := hEint (s + k * T) (by linarith) (by linarith)
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : s + k * T ≤ s + k * T + T)
      intervalIntegrable_const
      ((hdotc _ _ (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith))
      (fun t ht => hpt t ht)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show s + k * T + T - (s + k * T) = T by ring] at hmono
    rw [hint]
    have hba2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb hba.le 2
    calc c * θ ^ 2 * b ^ (2 * k) ≤ c * θ ^ 2 * (a ^ 2) ^ k := by
          rw [pow_mul]; gcongr
      _ = (4 * T)⁻¹ * (T * (((a ^ 2) ^ (k + 1) * (θ ^ 2 * P / 2)) / Q / ε1 ^ 2)) := by
          rw [hc]; field_simp; ring
      _ ≤ (4 * T)⁻¹ * (T * (W ^ 2 / ε1 ^ 2)) := by
          gcongr
          rw [div_le_iff₀ hQp]; linarith [hV1]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  have hup : halfEnergyVec T x s ≤ C * θ ^ 2 := by
    have hint := hEint s le_rfl (by linarith)
    obtain ⟨hb1, -⟩ := perturbed_step hJc hM hκ0 (d := fun t => x t - x (t + T))
      (d' := fun t => G t (x t) - G t (x (t + T))) (τ := s) (h := T) hT.le
      (hdc _ _ le_rfl (by linarith)) (fun t ht => hdd t ht.1 (by linarith [ht.2]))
      (fun t ht => hdr t ht.1 (by linarith [ht.2]))
    have hds_n : ‖x s - x (s + T)‖ ≤ |θ| * ‖v‖ * (|1 - μ| + 1) := by
      rw [hds]
      have h1 := mul_le_mul_of_nonneg_left hσ1 (mul_nonneg (abs_nonneg θ) (norm_nonneg v))
      calc ‖(θ * (1 - μ)) • v + q‖ ≤ ‖(θ * (1 - μ)) • v‖ + ‖q‖ := norm_add_le _ _
        _ ≤ |θ| * |1 - μ| * ‖v‖ + σ * |θ| * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul]; linarith
        _ ≤ |θ| * ‖v‖ * (|1 - μ| + 1) := by linarith
    have hpt : ∀ t ∈ Icc s (s + T), (x t - x (t + T)) ⬝ᵥ (x t - x (t + T)) ≤
        Fintype.card X * (|θ| * ‖v‖ * (|1 - μ| + 1) * ε1) ^ 2 := by
      intro t ht
      have h1 := hb1 t ht
      have hex : Real.exp ((M + κ) * (t - s)) ≤ ε1 := by
        rw [hε1]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith))
      have h2 : ‖x t - x (t + T)‖ ≤ |θ| * ‖v‖ * (|1 - μ| + 1) * ε1 :=
        h1.trans (mul_le_mul hds_n hex (Real.exp_pos _).le (by positivity))
      have h3 := powerlib.Periodic.abs_dotProduct_le_card (x t - x (t + T)) (x t - x (t + T))
      calc _ ≤ |(x t - x (t + T)) ⬝ᵥ (x t - x (t + T))| := le_abs_self _
        _ ≤ Fintype.card X * ‖x t - x (t + T)‖ * ‖x t - x (t + T)‖ := h3
        _ ≤ Fintype.card X * (|θ| * ‖v‖ * (|1 - μ| + 1) * ε1) *
            (|θ| * ‖v‖ * (|1 - μ| + 1) * ε1) := by gcongr
        _ = _ := by ring
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : s ≤ s + T)
      ((hdotc _ _ le_rfl (by linarith)).intervalIntegrable_of_Icc (by linarith))
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show s + T - s = T by ring] at hmono
    rw [hint]
    calc (4 * T)⁻¹ * ∫ t in s..s + T, (x t - x (t + T)) ⬝ᵥ (x t - x (t + T)) ≤
          (4 * T)⁻¹ * (T * (Fintype.card X * (|θ| * ‖v‖ * (|1 - μ| + 1) * ε1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (4 * T)⁻¹ * (T * (Fintype.card X *
            (|θ| ^ 2 * ‖v‖ ^ 2 * (|1 - μ| + 1) ^ 2 * ε1 ^ 2))) := by ring
      _ = C * θ ^ 2 := by rw [sq_abs, hCdef]; field_simp
  exact ⟨hup, hlow⟩

/-- **Instability with escape from every neighbourhood.** Under the hypotheses of
`halfEnergy_growth_of_real_multiplier` with a real multiplier `|μ| > 1` there is a tube radius
`η > 0` such that every solution started at `xs(s) + θ v`, `θ ≠ 0` (arbitrarily close to the
orbit), leaves the `η`-tube: while inside, its half-integer energy would grow like `b^{2k}`
(`1 < b < |μ|`) but stays `≤ |X| η²` (`halfEnergyVec_le_of_dev`). -/
@[tmio T, powerlib_foundation] theorem escape_of_real_multiplier
    {G : ℝ → (X → ℝ) → X → ℝ} {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ} (hT : 0 < T)
    (hJc : Continuous J) (hJp : Periodic J T) (hGp : ∀ t z, G (t + T) z = G t z)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hR : ∀ t e e', ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
      ‖G t (xs t + e) - G t (xs t + e') - J t *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖)
    {μ : ℝ} (hμ : (μ : ℂ) ∈ spectrum ℂ ((monodromy J T 0).map (algebraMap ℝ ℂ)))
    (h1 : 1 < |μ|) (s : ℝ) :
    ∃ v : X → ℝ, v ≠ 0 ∧ monodromy J T s *ᵥ v = μ • v ∧ ∃ η : ℝ, 0 < η ∧ η ≤ ρ ∧
      ∀ θ : ℝ, θ ≠ 0 → ∀ x : ℝ → X → ℝ, x s = xs s + θ • v → IsIntegralCurveOn x G (Ici s) →
        ∃ t, s ≤ t ∧ η < ‖x t - xs t‖ := by
  have hμ1 : μ ≠ 1 := by rintro rfl; simp at h1
  obtain ⟨v, hv, hDv, c, C, η, hc, -, hη, hηρ, hgr⟩ :=
    halfEnergy_growth_of_real_multiplier hT hJc hJp hGp hxs hxsp hρ hL hR hμ hμ1
      (b := (1 + |μ|) / 2) (by positivity) (by linarith) s
  refine ⟨v, hv, hDv, η, hη, hηρ, fun θ hθ x hx0 hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hb1 : 1 < ((1 + |μ|) / 2) ^ 2 := by nlinarith
  have hbd : ∀ n : ℕ, c * θ ^ 2 * (((1 + |μ|) / 2) ^ 2) ^ n ≤ Fintype.card X * η ^ 2 :=
    fun n => by
      have h := (hgr θ n x hx0 (hx.mono Icc_subset_Ici_self) (fun t ht => hcon t ht.1)).2 n
        le_rfl
      rw [pow_mul] at h
      refine h.trans (halfEnergyVec_le_of_dev hT hxsp fun t ht => hcon t ?_)
      have : (0 : ℝ) ≤ n * T := by positivity
      linarith [ht.1]
  have hθ2 : 0 < c * θ ^ 2 :=
    mul_pos hc (lt_of_le_of_ne (sq_nonneg θ) (Ne.symm (pow_ne_zero 2 hθ)))
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb1).eventually_gt_atTop
    (Fintype.card X * η ^ 2 / (c * θ ^ 2))).exists
  rw [div_lt_iff₀ hθ2] at hn
  linarith [hbd n]

/-- **Detection converse: sustained half-integer content arbitrarily close to the forced orbit
forces a multiplier on or outside the unit circle.** Under the hypotheses of
`sustained_avoids_stable_orbit` without the spectral assumption: if for every `δ > 0` some
solution starting within `δ` of `xs` keeps half-integer energy `≥ η > 0` on arbitrarily late
windows, then `ρ(M) ≥ 1`. It does not identify a negative multiplier
(`exp_halfEnergy_growth`). -/
@[tmio T, powerlib_foundation] theorem one_le_spectralRadius_of_sustained
    {G : ℝ → (X → ℝ) → X → ℝ} {xs : ℝ → X → ℝ} {J : ℝ → Matrix X X ℝ}
    (hT : 0 < T) (hJc : Continuous J) (hJp : Periodic J T)
    (hxs : ∀ t, HasDerivAt xs (G t (xs t)) t) (hxsp : ∀ t, xs (t + T) = xs t) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hGc : ContinuousOn (fun p : ℝ × (X → ℝ) => G p.1 p.2) {p | ‖p.2 - xs p.1‖ ≤ ρ})
    (hR : ∀ t e, ‖e‖ ≤ ρ → ‖G t (xs t + e) - G t (xs t) - J t *ᵥ e‖ ≤ L * ‖e‖ ^ 2)
    (hall : ∀ δ : ℝ, 0 < δ → ∃ (s : ℝ) (x : ℝ → X → ℝ), IsIntegralCurveOn x G (Ici s) ∧
      ‖x s - xs s‖ ≤ δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ᶠ r in atTop, η ≤ halfEnergyVec T x r) :
    1 ≤ spectralRadius ℂ ((monodromy J T 0).map (algebraMap ℝ ℂ)) := by
  by_contra hsr
  push Not at hsr
  obtain ⟨δ, hδ, hav⟩ := sustained_avoids_stable_orbit hT hJc hJp hsr hxs hxsp hρ hL hGc hR
  obtain ⟨s, x, hx, hxs0, η, hη, hsus⟩ := hall δ hδ
  have := hav s x hx η hη hsus s le_rfl
  linarith

end Instability

end powerlib.ParametricResonance.MixedSignature
