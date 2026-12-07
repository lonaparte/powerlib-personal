import theorem.PowerSystem.ForcedOscillation.HalfFrequencyRule
import theorem.ParametricResonance.HalfFrequencyTolerance
import theorem.Periodic.CombinationFrequencies
import theorem.LTI.Decay

/-! # The pump frequency in the 2:1 rules for TR-110's swing model: identifiability and locking

Rule P½ (`Classification.classify_halfFrequency`) decides "parametric" from a nonzero
`T`-antiperiodic angle while `ΔP_m` is `T`-periodic, under `D ≠ 0`; it reads the pump period `T`
as known. This module settles what the rule identifies when `D ≠ 0` is dropped and when the pump
frequency moves or is only estimated.

* Identifiability. A constant-`K_s` model (natural, or forced by any continuous `T`-periodic
  `ΔP_m`) has a nonzero `T`-antiperiodic solution exactly when it is undamped and its natural
  frequency is a half-integer multiple of the pump frequency: `K_d + K_D = 0` and
  `ω_n = (k + ½)Ω`. So the hypothesis `D ≠ 0` of rule P½ is sharp, and the exceptional set is
  explicit. A witness that mimics a parametric record: the undamped natural mode at `(k + ½)Ω`
  plus the forced response to `ΔP_m = P cos Ωt` has, over the window `[0, 2T]`, a line at
  `(k + ½)Ω` absent from `ΔP_m` and a line at `Ω` present in `ΔP_m` — the line set of a parametric
  oscillation under a forced component — with a forced mechanism and constant `K_s`.
* Damped natural modes do not sustain lines: with `K_d + K_D > 0` every Fourier coefficient of a
  natural response over every window `[s, s + L]` tends to `0`.
* The locking test. Two experiments on one machine with constant `K_s` (any damping): a sustained
  line absent from `ΔP_m` sits at the natural frequency `ω_n` in both, whatever the pump. If the
  line passes the measured 2:1 test (`HalfFrequencyTolerance`) at two pump frequencies whose
  separation exceeds `2(τ₁ + τ₂)/(k + ½)`, then `K_s` varies in time in one of the experiments:
  the line followed the pump, which no constant-`K_s` explanation does.

Model boundary.
* TR-110's linearized swing equation (3-8)–(3-10), as in `Classification`:
  `M Δδ̈ + D Δδ̇ + K_s(t) Δδ = ΔP_m(t)`, `M = 2H/ω₀`, `D = (K_d + K_D)/ω₀`, `Params.Pos`;
  mechanisms `Classification.Mechanism`; global `C²` angle solutions; continuous `ΔP_m`.
* Observables: Fourier coefficients `SpecialFunctions.PeriodicWaves.coeff` of the angle and of
  `ΔP_m` over a window (`[0, 2T]` for the half-integer lines, index `m` at `mΩ/2`; a window of a
  sustained period `L` for the locking test, line `2πm/L`); pump-frequency estimates `Ω̂ᵢ` and
  measured lines `ν̂ᵢ` with error bounds, through the test `HalfFrequencyTolerance.Passes`.
  Measured records are not formalized (Rules §2a): the statements hold for every signal and
  every estimate within the stated bounds.
* Excluded as in `Classification`: AVR, PSS, network dynamics, nonlinearity, Prony estimation.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1 (natural versus forced
oscillations), §3.3 (swing model (3-6)–(3-13)), §3.4–§3.5 (harmonics of the steady state); the
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2 July 2026) (oscillations
following an operating-point periodicity); the parametric class and the rules of
`theorem/PowerSystem/ForcedOscillation/Classification.lean` (`harmonic_balance`,
`classify_natural`, `classify_halfFrequency`) and `HalfFrequencyRule.lean`; the frequency locking
of `theorem/ParametricResonance/FrequencyLocking.lean` and the measured test of
`theorem/ParametricResonance/HalfFrequencyTolerance.lean`.

Corrections and sharpenings.
* "An undamped natural mode at `Ω/2` plus a forced response at `Ω` has the same lines as a
  parametric oscillation, so the spectral rule needs `D ≠ 0`": proved, and sharp —
  `halfFrequency_const_iff` gives the exact exceptional set `K_d + K_D = 0 ∧ ω_n ∈ (ℕ + ½)Ω` of
  rule P½ without `D ≠ 0`, and `forced_mimics` the explicit mixed witness.
* The locking test needs no damping hypothesis (`locking_test`): its premise is a line that
  moves with the pump, which harmonic balance excludes for every constant `K_s`, damped or not;
  `D ≠ 0` is needed only by the single-experiment rule.
* With `D ≠ 0` the pump frequency is not needed at all for rule P
  (`Classification.classify_parametric`: a sustained line absent from `ΔP_m`); its estimate enters
  through the check that the line is absent from a `T`-periodic `ΔP_m`, which a passing 2:1 test
  with `τ < Ω/4` guarantees (`HalfFrequencyTolerance.passes_off_lattice`,
  `FrequencyLocking.periodic_line`).
* From the response alone the pump frequency is identified only up to a factor `2`: the
  half-integer lines `(k + ½)Ω` of a pump `Ω` are the integer lines of `Ω/2`. Lines of the input
  record (`FrequencyLocking.periodic_line`) or a combination pair
  (`FrequencyLocking.pair_sum`, `HalfFrequencyTolerance.sum_estimate`) remove the ambiguity.

Results.
* `halfFrequency_const_iff` — a constant-`K_s` model with continuous `T`-periodic `ΔP_m` has a
  nonzero `T`-antiperiodic solution iff `K_d + K_D = 0` and `ω_n = (2k + 1)π/T` for some `k`.
* `mixedAngle`, `cosinePower`, `forced_mimics` — the undamped natural mode at `(k + ½)Ω` plus the
  forced response to `P cos Ωt`: a solution of the forced model with constant `K_s`, `2T`-periodic,
  with window coefficients exactly at `±(2k + 1)` (amplitude `a/2`) and `±2`; `ΔP_m` has
  coefficients at `±2` only.
* `damped_natural_tendsto_coeff` — `K_d + K_D > 0`: every window coefficient of a natural
  response tends to `0`.
* `locking_test` — two experiments with constant `K_s`, sustained lines absent from `ΔP_m`, both
  passing the measured 2:1 test at index `k`: `(k + ½)|Ω₁ − Ω₂| ≤ 2(τ₁ + τ₂)`; beyond it `K_s`
  varies in time in one experiment.
-/

noncomputable section
namespace powerlib.ForcedOscillation.PumpFrequency

open Complex Set Function Filter Topology Matrix
open powerlib.Synchronous.OscillationPhasor powerlib.Synchronous.ParametricSwing
open powerlib.ForcedOscillation.Classification
open powerlib.ParametricResonance.HalfFrequencyTolerance (tol Passes fixed_line_separation)
open powerlib.SpecialFunctions.PeriodicWaves (coeff kernelExp coeff_eq_integral coeff_const_mul)

variable {p : Params}

@[tmio M, powerlib_domain] private theorem M_pos (hp : p.Pos) : 0 < p.M := by
  have := hp.H; have := hp.ω₀; rw [Params.M]; positivity

/-! ## The exceptional set of rule P½ -/

/-- **Identifiability of rule P½.** For the swing model with constant synchronizing coefficient,
natural or forced by a continuous `T`-periodic mechanical power (content at `Ωℤ`), a nonzero
solution that is `T`-antiperiodic on `[0, ∞)` (content at `(k + ½)Ω` only) exists if and only if
the model is undamped, `K_d + K_D = 0`, and its natural frequency is a half-integer multiple of the
pump frequency, `ω_n = (2k + 1)π/T = (k + ½)Ω`. Without `D ≠ 0` rule P½ fails exactly on this
set. -/
@[tmio M, powerlib_domain] theorem halfFrequency_const_iff (hp : p.Pos) {T : ℝ} (hT : 0 < T) :
    (∃ Pm δ δ' δ'' : ℝ → ℝ, Continuous Pm ∧ Periodic Pm T ∧ (∀ t, HasDerivAt δ (δ' t) t) ∧
      (∀ t, HasDerivAt δ' (δ'' t) t) ∧
      (∀ t, p.M * δ'' t + p.D * δ' t + p.Ks * δ t = Pm t) ∧
      (∀ t, 0 ≤ t → δ (t + T) = -δ t) ∧ ∃ t, 0 ≤ t ∧ δ t ≠ 0) ↔
    p.Kd + p.KD = 0 ∧ ∃ k : ℕ, natFreq p = (2 * k + 1) * Real.pi / T := by
  have hMpos := M_pos hp
  constructor
  · rintro ⟨Pm, δ, δ', δ'', hPm, hPmT, hδ, hδ', heq, hanti, t₀, ht₀, hne⟩
    set s := t₀ + T with hs
    have hs0 : 0 < s := by linarith
    have hL : (0 : ℝ) < 2 * T := mul_pos two_pos hT
    have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (hδ t).continuousAt
    set g : ℝ → ℝ := fun u => δ (s + u) with hg
    have hgc : Continuous g := hδc.comp (continuous_const.add continuous_id)
    have hgd : ∀ u, HasDerivAt g (δ' (s + u)) u := fun u => (hδ (s + u)).comp_const_add s u
    have hgd' : ∀ u, HasDerivAt (fun u => δ' (s + u)) (δ'' (s + u)) u := fun u =>
      (hδ' (s + u)).comp_const_add s u
    have hgeq : ∀ u, p.M * δ'' (s + u) + p.D * δ' (s + u) + p.Ks * g u = Pm (s + u) :=
      fun u => heq (s + u)
    have hper2 : ∀ t, 0 ≤ t → δ (t + 2 * T) = δ t := fun t ht => by
      rw [show t + 2 * T = (t + T) + T by ring, hanti _ (by linarith), hanti _ ht, neg_neg]
    have hg0 : g (2 * T) = g 0 := by
      show δ (s + 2 * T) = δ (s + 0)
      rw [add_zero, hper2 s hs0.le]
    -- the derivative closes over two periods away from `0`
    have hd2 : ∀ t, 0 < t → δ' (t + 2 * T) = δ' t := by
      intro t ht
      have h1 := (hδ (t + 2 * T)).comp_add_const t (2 * T)
      have hev : (fun x => δ (x + 2 * T)) =ᶠ[𝓝 t] δ := by
        filter_upwards [Ioi_mem_nhds ht] with x hx
        exact hper2 x (le_of_lt hx)
      exact h1.unique ((hδ t).congr_of_eventuallyEq hev)
    have hg1 : δ' (s + 2 * T) = δ' (s + 0) := by
      rw [add_zero, hd2 s hs0]
    have hPc : Continuous fun u => Pm (s + u) := hPm.comp (continuous_const.add continuous_id)
    have hganti : ∀ u ∈ Icc 0 T, g (u + T) = -g u := fun u hu => by
      simp only [hg]
      rw [show s + (u + T) = (s + u) + T by ring, hanti _ (by linarith [hu.1])]
    have hgT : g T ≠ 0 := by
      simp only [hg]
      rw [hs, show t₀ + T + T = t₀ + 2 * T by ring, hper2 t₀ ht₀]
      exact hne
    obtain ⟨j, hj⟩ := (ParametricResonance.Subharmonic.antiperiodic_ne_zero_iff hT
      hgc.continuousOn hganti).mp ⟨T, ⟨hT.le, by linarith⟩, hgT⟩
    have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
    have hP0 := ParametricResonance.Signature.coeff_eq_zero_of_periodic
      (f := fun u => Pm (s + u)) hT hPc.continuousOn (fun u _ => by
        rw [show s + (u + T) = (s + u) + T by ring, hPmT]) hodd
    have hbal := harmonic_balance (p := p) hMpos.ne' hL hPc hgd hgd' hgeq hg0 hg1 (2 * j + 1)
    rw [hP0] at hbal
    have hm0 : ((2 * j + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (2 * j + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hΩ : 2 * Real.pi * ((2 * j + 1 : ℤ) : ℝ) / (2 * T) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hm0) hL.ne'
    obtain ⟨hK, hω⟩ := (p.mechPhasor_eq_zero_iff hp.ω₀.ne' hΩ hj).mp hbal.symm
    refine ⟨hK, ?_⟩
    -- `ω_n = |2j + 1| π / T`
    have hsq : natFreq p ^ 2 = (((2 * j + 1 : ℤ) : ℝ) * Real.pi / T) ^ 2 := by
      have e : 2 * Real.pi * ((2 * j + 1 : ℤ) : ℝ) / (2 * T) =
          ((2 * j + 1 : ℤ) : ℝ) * Real.pi / T := by field_simp
      rw [e] at hω
      have := hp.H; have := hp.ω₀
      rw [natFreq_sq hp, Params.M, div_div_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination -hω
    have hnat : natFreq p = |((2 * j + 1 : ℤ) : ℝ)| * Real.pi / T := by
      have h0 : 0 ≤ natFreq p := Real.sqrt_nonneg _
      have h1 : 0 ≤ |((2 * j + 1 : ℤ) : ℝ)| * Real.pi / T := by positivity
      refine (sq_eq_sq₀ h0 h1).mp ?_
      rw [hsq, div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    rcases le_or_gt 0 j with hj0 | hj0
    · refine ⟨j.toNat, ?_⟩
      have e : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
      have hjr : (0 : ℝ) ≤ j := by exact_mod_cast hj0
      rw [hnat, e, abs_of_nonneg (by push_cast; linarith)]
      push_cast
      ring
    · refine ⟨(-j - 1).toNat, ?_⟩
      have e : (((-j - 1).toNat : ℕ) : ℝ) = -(j : ℝ) - 1 := by
        have := Int.toNat_of_nonneg (show 0 ≤ -j - 1 by omega)
        exact_mod_cast this
      have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      rw [hnat, e, abs_of_neg (by push_cast; linarith)]
      push_cast
      ring
  · rintro ⟨hK, k, hk⟩
    set ω := (2 * k + 1) * Real.pi / T with hωdef
    have hD : p.D = 0 := by rw [Params.D, hK, zero_div]
    have hMω : p.M * ω ^ 2 = p.Ks := by
      rw [← hk, natFreq_sq hp]
      field_simp
    refine ⟨fun _ => 0, fun t => Real.cos (ω * t), fun t => -(ω * Real.sin (ω * t)),
      fun t => -(ω * (ω * Real.cos (ω * t))), continuous_const, fun _ => rfl, fun t => ?_,
      fun t => ?_, fun t => ?_, fun t _ => ?_, ⟨0, le_rfl, by simp⟩⟩
    · have := ((hasDerivAt_id t).const_mul ω).cos
      simp only [id, mul_one] at this
      exact this.congr_deriv (by beta_reduce; ring)
    · have := (((hasDerivAt_id t).const_mul ω).sin).const_mul ω
      simp only [id, mul_one] at this
      exact this.neg.congr_deriv (by beta_reduce; ring)
    · show p.M * -(ω * (ω * Real.cos (ω * t))) + p.D * -(ω * Real.sin (ω * t)) +
        p.Ks * Real.cos (ω * t) = 0
      rw [hD]
      linear_combination (-(Real.cos (ω * t))) * hMω
    · show Real.cos (ω * (t + T)) = -Real.cos (ω * t)
      have e : ω * (t + T) = ω * t + Real.pi + (k : ℕ) * (2 * Real.pi) := by
        rw [hωdef]
        field_simp
        ring
      rw [e, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]

/-! ## The mixed witness: an undamped natural mode at `(k + ½)Ω` and a forced line at `Ω` -/

/-- The mechanical power `P cos Ωt`, `Ω = 2π/T`. -/
def cosinePower (T P t : ℝ) : ℝ := P * Real.cos (2 * Real.pi / T * t)

/-- The mixed angle `a cos((k + ½)Ω t) + b cos Ωt`, `b = P/(K_s − MΩ²)`: the undamped natural
mode at `(k + ½)Ω` plus the forced response to `P cos Ωt`. -/
def mixedAngle (p : Params) (T : ℝ) (k : ℕ) (a P t : ℝ) : ℝ :=
  a * Real.cos ((2 * k + 1) * Real.pi / T * t) +
    P / (p.Ks - p.M * (2 * Real.pi / T) ^ 2) * Real.cos (2 * Real.pi / T * t)

@[tmio T, powerlib_foundation] private theorem coeff_one {L : ℝ} (hL : 0 < L) (j : ℤ) :
    coeff hL (fun _ => (1 : ℝ)) j = if j = 0 then 1 else 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [coeff_eq_integral]
  split_ifs with hj
  · subst hj
    simp [kernelExp]
    field_simp
  · have hk : kernelExp L j ≠ 0 := by
      simp only [kernelExp]
      refine neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (by exact_mod_cast hj)) hL')
    simp only [Complex.ofReal_one, mul_one]
    rw [integral_exp_mul_complex hk]
    have h1 : cexp (kernelExp L j * L) = 1 := by
      rw [show kernelExp L j * L = ((-j : ℤ) : ℂ) * (2 * Real.pi * I) by
        simp only [kernelExp]; push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]

@[tmio T, powerlib_foundation] private theorem coeff_cos_int {L : ℝ} (hL : 0 < L) (s m : ℤ) :
    coeff hL (fun t => Real.cos (2 * Real.pi * s * t / L)) m =
      ((if m = s then 1 else 0) + (if m = -s then 1 else 0)) / 2 := by
  have h := Periodic.Combination.coeff_mul_cos hL (g := fun _ => (1 : ℝ)) continuousOn_const s m
  simp only [one_mul] at h
  rw [h, coeff_one, coeff_one]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **A forced oscillation that mimics a parametric one (`D = 0`).** Let the swing model be
undamped, `K_d + K_D = 0`, with natural frequency `ω_n = (k + ½)Ω`, `Ω = 2π/T`. For every
amplitude `a` and every `P`, the mixed angle `a cos((k + ½)Ω t) + b cos Ωt`,
`b = P/(K_s − MΩ²)` (`K_s ≠ MΩ²`), solves the FORCED model with constant `K_s` and
`ΔP_m = P cos Ωt`; `ΔP_m` is `T`-periodic and the angle `2T`-periodic; over the window `[0, 2T]`
the angle has the coefficients `a/2` at `±(2k + 1)` (the half-integer line `(k + ½)Ω`) and `b/2` at
`±2` (the line `Ω`) and no other, while `ΔP_m` has `P/2` at `±2` only. With `a ≠ 0` this is the
line set of a parametric oscillation at `(k + ½)Ω` under a forced component at `Ω`, and the
premise of rule P (a sustained line absent from `ΔP_m`) holds; with `D ≠ 0` the same observables
force a parametric mechanism (`Classification.classify_parametric`). -/
@[tmio M, powerlib_domain] theorem forced_mimics (hp : p.Pos) (hKd : p.Kd + p.KD = 0) {T : ℝ}
    (hT : 0 < T) {k : ℕ} (hk : natFreq p = (2 * k + 1) * Real.pi / T) (a P : ℝ) :
    p.Ks - p.M * (2 * Real.pi / T) ^ 2 ≠ 0 ∧
    (∃ δ' δ'' : ℝ → ℝ, (∀ t, HasDerivAt (mixedAngle p T k a P) (δ' t) t) ∧
      (∀ t, HasDerivAt δ' (δ'' t) t) ∧
      ∀ t, p.M * δ'' t + p.D * δ' t +
        (Mechanism.forced (cosinePower T P)).Ks p t * mixedAngle p T k a P t =
          (Mechanism.forced (cosinePower T P)).Pm t) ∧
    Periodic (cosinePower T P) T ∧ Periodic (mixedAngle p T k a P) (2 * T) ∧
    (∀ m : ℤ, coeff (mul_pos two_pos hT) (mixedAngle p T k a P) m =
      a / 2 * ((if m = 2 * k + 1 then 1 else 0) + (if m = -(2 * k + 1) then 1 else 0)) +
      P / (p.Ks - p.M * (2 * Real.pi / T) ^ 2) / 2 *
        ((if m = 2 then 1 else 0) + (if m = -2 then 1 else 0))) ∧
    ∀ m : ℤ, coeff (mul_pos two_pos hT) (cosinePower T P) m =
      P / 2 * ((if m = 2 then 1 else 0) + (if m = -2 then 1 else 0)) := by
  have hMpos := M_pos hp
  set ω := (2 * k + 1) * Real.pi / T with hωdef
  set Ω := 2 * Real.pi / T with hΩdef
  have hD : p.D = 0 := by rw [Params.D, hKd, zero_div]
  have hMω : p.M * ω ^ 2 = p.Ks := by
    rw [← hk, natFreq_sq hp]
    field_simp
  have hden : p.Ks - p.M * Ω ^ 2 ≠ 0 := by
    intro h
    have h1 : ω ^ 2 = Ω ^ 2 := by
      have := mul_left_cancel₀ hMpos.ne' (hMω.trans (sub_eq_zero.mp h))
      exact this
    have h2 : ((2 * k + 1 : ℕ) : ℝ) ^ 2 = 4 := by
      rw [hωdef, hΩdef] at h1
      have hT' : T ≠ 0 := hT.ne'
      have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp at h1
      push_cast
      nlinarith [Real.pi_pos]
    have h3 : (2 * k + 1) ^ 2 = 4 := by exact_mod_cast h2
    have : 2 * k + 1 ≤ 2 := by nlinarith
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num at h3
  set b := P / (p.Ks - p.M * Ω ^ 2) with hb
  have hbP : b * (p.Ks - p.M * Ω ^ 2) = P := by rw [hb]; field_simp
  have hfun : mixedAngle p T k a P = fun t => a * Real.cos (ω * t) + b * Real.cos (Ω * t) := by
    funext t; simp only [mixedAngle]; rw [← hωdef, ← hΩdef, ← hb]
  refine ⟨hden, ⟨fun t => -(a * (ω * Real.sin (ω * t))) - b * (Ω * Real.sin (Ω * t)),
    fun t => -(a * (ω * (ω * Real.cos (ω * t)))) - b * (Ω * (Ω * Real.cos (Ω * t))),
    fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_, fun t => ?_, fun m => ?_, fun m => ?_⟩
  · have h1 := (((hasDerivAt_id t).const_mul ω).cos).const_mul a
    have h2 := (((hasDerivAt_id t).const_mul Ω).cos).const_mul b
    simp only [id, mul_one] at h1 h2
    rw [hfun]
    exact (h1.add h2).congr_deriv (by beta_reduce; ring)
  · have h1 := (((hasDerivAt_id t).const_mul ω).sin.const_mul ω).const_mul a
    have h2 := (((hasDerivAt_id t).const_mul Ω).sin.const_mul Ω).const_mul b
    simp only [id, mul_one] at h1 h2
    exact (h1.neg.sub h2).congr_deriv (by beta_reduce; ring)
  · simp only [Mechanism.Ks, Mechanism.Pm, cosinePower, mixedAngle, hD]
    rw [← hωdef, ← hΩdef, ← hb]
    linear_combination (-(a * Real.cos (ω * t))) * hMω + Real.cos (Ω * t) * hbP
  · simp only [cosinePower]
    rw [← hΩdef, show Ω * (t + T) = Ω * t + ((1 : ℕ) : ℝ) * (2 * Real.pi) by
      rw [hΩdef]; field_simp; push_cast; ring, Real.cos_add_nat_mul_two_pi]
  · simp only [mixedAngle]
    rw [← hωdef, ← hΩdef, show ω * (t + 2 * T) = ω * t + ((2 * k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      rw [hωdef]; field_simp; push_cast; ring, Real.cos_add_nat_mul_two_pi,
      show Ω * (t + 2 * T) = Ω * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
      rw [hΩdef]; field_simp; push_cast; ring, Real.cos_add_nat_mul_two_pi]
  · have hL : (0 : ℝ) < 2 * T := mul_pos two_pos hT
    have e1 : (fun t => Real.cos (ω * t)) =
        fun t => Real.cos (2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) * t / (2 * T)) := by
      funext t; congr 1; rw [hωdef]; push_cast; field_simp
    have e2 : (fun t => Real.cos (Ω * t)) =
        fun t => Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * t / (2 * T)) := by
      funext t; congr 1; rw [hΩdef]; push_cast; field_simp
    have hsplit := LTI.HarmonicTransfer.coeff_add hL (f := fun t => a * Real.cos (ω * t))
      (g := fun t => b * Real.cos (Ω * t)) (by fun_prop) (by fun_prop) m
    rw [hfun, hsplit, coeff_const_mul, coeff_const_mul, e1, e2, coeff_cos_int, coeff_cos_int, hb,
      hΩdef]
    push_cast
    ring
  · have hL : (0 : ℝ) < 2 * T := mul_pos two_pos hT
    have e2 : cosinePower T P =
        fun t => P * Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * t / (2 * T)) := by
      funext t; simp only [cosinePower]; congr 2; push_cast; field_simp
    rw [e2, coeff_const_mul, coeff_cos_int]
    ring

/-! ## Damped natural modes do not sustain lines -/

/-- **A damped natural mode cannot sustain a line.** With positive damping `K_d + K_D > 0`, every
solution of the natural model (`ΔP_m = 0`, constant `K_s`) decays, and its Fourier coefficients
over the windows `[s, s + L]` tend to `0` as `s → ∞`, for every window length `L` and every
frequency `2πm/L`: a natural mode near `(k + ½)Ω` leaves no sustained line, locked or not. -/
@[tmio M, powerlib_domain] theorem damped_natural_tendsto_coeff (hp : p.Pos)
    (hξ : 0 < p.Kd + p.KD) {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t)
    (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t) (heq : ∀ t, p.M * δ'' t + p.D * δ' t + p.Ks * δ t = 0)
    {L : ℝ} (hL : 0 < L) (m : ℤ) :
    Tendsto (fun s => coeff hL (fun t => δ (s + t)) m) atTop (𝓝 0) := by
  have hMpos := M_pos hp
  have hM := hMpos.ne'
  have hDpos : 0 < p.D := div_pos hξ hp.ω₀
  have hA : LinearSystems.IsHurwitz p.stateMatrix := by
    rw [Criteria.isHurwitz_fin_two_iff, Params.stateMatrix_eq, Matrix.trace_fin_two_of,
      Matrix.det_fin_two_of]
    constructor
    · have : 0 < p.D / p.M := div_pos hDpos hMpos
      rw [neg_div]; linarith
    · have : 0 < p.Ks / p.M := div_pos hp.Ks hMpos
      rw [neg_div, neg_div]; linarith
  have hx : ∀ t, HasDerivAt (fun t => ![δ t, δ' t]) (p.stateMatrix *ᵥ ![δ t, δ' t]) t := by
    intro t
    have hs := (p.swing_iff_stateSpace hM (δ t) (δ' t) (δ'' t) 0).mp
      ((p.swing_iff (δ t) (δ' t) (δ'' t) 0).mpr (heq t))
    have hz : ![(0 : ℝ), 0 / p.M] = 0 := by
      funext i; fin_cases i <;> simp
    rw [hz, add_zero] at hs
    rw [← hs, hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hδ t
    · simpa using hδ' t
  obtain ⟨K, hK, rate, hr, hb⟩ := LTI.linear_decay_of_isHurwitz hA
  set C := ‖WithLp.toLp 2 ![δ 0, δ' 0]‖ with hC
  have hδb : ∀ t, 0 ≤ t → |δ t| ≤ K * Real.exp (-(rate * t)) * C := by
    intro t ht
    have h1 := hb _ hx t ht
    have h2 := PiLp.norm_apply_le (WithLp.toLp 2 ![δ t, δ' t]) 0
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at h2
    exact h2.trans h1
  have hbound : ∀ᶠ s in atTop, ‖coeff hL (fun t => δ (s + t)) m‖ ≤
      K * Real.exp (-(rate * s)) * C := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    refine ParametricResonance.Signature.norm_coeff_le hL (fun t ht => ?_) m
    refine (hδb (s + t) (by linarith [ht.1])).trans ?_
    have hC0 : 0 ≤ C := norm_nonneg _
    gcongr
    linarith [ht.1]
  have hlim : Tendsto (fun s => K * Real.exp (-(rate * s)) * C) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
    simpa using (h.const_mul K).mul_const C
  exact squeeze_zero_norm' hbound hlim

/-! ## The locking test -/

/-- **The locking test (two pump frequencies, any damping).** Two experiments on one machine
whose synchronizing coefficient is the constant `K_s` in both (natural or forced, by any
continuous `ΔP_m`), each with a sustained (`Lᵢ`-periodic) angle and a line `νᵢ = 2πmᵢ/Lᵢ > 0`
present in the angle and absent from `ΔP_m`: by harmonic balance both lines are the natural
frequency `ω_n`, whatever the pump. If both pass the measured 2:1 test at index `k`
(`HalfFrequencyTolerance.Passes`, lines read within `δ_ν`, pump frequencies estimated within
`δ_Ωᵢ`) at pump frequencies with `(k + ½)|Ω₁ − Ω₂| > 2(τ₁ + τ₂)`, a contradiction follows; so under
this separation `K_s` is not the constant `K_s` in one of the experiments: the line followed the
pump, a parametric signature that no constant-`K_s` model produces, damped or not. -/
@[tmio M, powerlib_domain] theorem locking_test (hp : p.Pos) (e₁ e₂ : Mechanism)
    (hPm₁ : Continuous e₁.Pm) (hPm₂ : Continuous e₂.Pm) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {δ₁ δ₁' δ₁'' δ₂ δ₂' δ₂'' : ℝ → ℝ}
    (hδ₁ : ∀ t, HasDerivAt δ₁ (δ₁' t) t) (hδ₁' : ∀ t, HasDerivAt δ₁' (δ₁'' t) t)
    (hδ₂ : ∀ t, HasDerivAt δ₂ (δ₂' t) t) (hδ₂' : ∀ t, HasDerivAt δ₂' (δ₂'' t) t)
    (heq₁ : ∀ t, p.M * δ₁'' t + p.D * δ₁' t + e₁.Ks p t * δ₁ t = e₁.Pm t)
    (heq₂ : ∀ t, p.M * δ₂'' t + p.D * δ₂' t + e₂.Ks p t * δ₂ t = e₂.Pm t)
    (hper₁ : Periodic δ₁ L₁) (hper₂ : Periodic δ₂ L₂) {m₁ m₂ : ℤ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hδm₁ : coeff hL₁ δ₁ m₁ ≠ 0) (hδm₂ : coeff hL₂ δ₂ m₂ ≠ 0)
    (hPm₁0 : coeff hL₁ e₁.Pm m₁ = 0) (hPm₂0 : coeff hL₂ e₂.Pm m₂ = 0) {k : ℕ}
    {Ω₁ Ω₂ Ωh₁ Ωh₂ νh₁ νh₂ δν δΩ₁ δΩ₂ : ℝ} (hΩ₁ : |Ωh₁ - Ω₁| ≤ δΩ₁) (hΩ₂ : |Ωh₂ - Ω₂| ≤ δΩ₂)
    (hν₁ : |νh₁ - 2 * Real.pi * m₁ / L₁| ≤ δν) (hν₂ : |νh₂ - 2 * Real.pi * m₂ / L₂| ≤ δν)
    (h₁ : Passes k Ωh₁ νh₁ (tol k δν δΩ₁)) (h₂ : Passes k Ωh₂ νh₂ (tol k δν δΩ₂))
    (hsep : 2 * (tol k δν δΩ₁ + tol k δν δΩ₂) < (k + 1 / 2) * |Ω₁ - Ω₂|) :
    (∃ t, e₁.Ks p t ≠ p.Ks) ∨ ∃ t, e₂.Ks p t ≠ p.Ks := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc₁, hc₂⟩ := hcon
  have hn₁ := (classify_natural hp e₁ hPm₁ hL₁ hδ₁ hδ₁' heq₁ hper₁
    (fun t => by rw [hc₁ t, hc₁ 0]) hm₁.ne' hδm₁ hPm₁0).2
  have hn₂ := (classify_natural hp e₂ hPm₂ hL₂ hδ₂ hδ₂' heq₂ hper₂
    (fun t => by rw [hc₂ t, hc₂ 0]) hm₂.ne' hδm₂ hPm₂0).2
  rw [hc₁ 0] at hn₁
  rw [hc₂ 0] at hn₂
  have hpos₁ : 0 < 2 * Real.pi * m₁ / L₁ := by
    have : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    positivity
  have hpos₂ : 0 < 2 * Real.pi * m₂ / L₂ := by
    have : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
    positivity
  have hH := hp.H
  have hsq : (2 * Real.pi * m₁ / L₁) ^ 2 = (2 * Real.pi * m₂ / L₂) ^ 2 := by
    have := hn₁.trans hn₂.symm
    exact mul_left_cancel₀ (by positivity : (2 * p.H) ≠ 0) this
  have heqν : 2 * Real.pi * m₂ / L₂ = 2 * Real.pi * m₁ / L₁ :=
    ((sq_eq_sq₀ hpos₁.le hpos₂.le).mp hsq).symm
  rw [heqν] at hν₂
  have := fixed_line_separation hΩ₁ hΩ₂ hν₁ hν₂ h₁ h₂
  linarith

end powerlib.ForcedOscillation.PumpFrequency
