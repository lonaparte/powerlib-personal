import theorem.PowerSystem.ForcedOscillation.HalfFrequencyRule
import theorem.ParametricResonance.RobustHalfFrequency

/-! # Rule P½ on sampled, finite and misaligned records of TR-110's swing model

Rule P½ of `theorem/PowerSystem/ForcedOscillation/Classification.lean`
(`Classification.classify_halfFrequency`, `Classification.classify_parametric`) and its spectral
form `HalfFrequencyRule.halfFrequency_rule` read continuous signals over exact windows of two pump
periods. A record is sampled and finite and its window is in general misaligned with the pump.
This module carries the rule over to records of the angle `Δδ` of TR-110's swing model.
* Aligned records (`N` samples per pump period, `2N` samples from any `s ≥ 0`): a
  `T`-antiperiodic solution has no integer bin content; its record has a nonzero sample iff some
  half-integer bin is nonzero, and then the mechanism is parametric.
* Misaligned, tapered records (any start, any length `M`, any window `w`): for a `2T`-periodic
  solution, a half-integer probe above the leakage threshold `N V(w) ρ` (rectangular window:
  `(T/L) ρ`, `L = Mh`) makes the mechanism parametric; below the threshold nothing is concluded,
  and genuine half-integer content with `|W(0)| |c_{2j+1}| > 4 N V(w) ρ` always exceeds it
  (`RobustHalfFrequency.robust_half_rule`).

Model boundary.
* TR-110's linearized swing equation (3-8)–(3-10) at an operating point, as in `Classification`:
  `M Δδ̈ + D Δδ̇ + K_s(t) Δδ = ΔP_m(t)`, `M = 2H/ω₀`, `D = (K_d + K_D)/ω₀`, `Params.Pos`,
  `D ≠ 0`, `ΔP_m` continuous and `T`-periodic, global `C²` solutions; the mechanisms
  `Classification.Mechanism`. The aligned rule assumes a `T`-antiperiodic solution on `[0, ∞)`,
  the robust rule a `2T`-periodic one (a sustained regime: forced `T`-periodic responses are
  covered and are never flagged).
* Observables: the samples `Δδ(s + nh)`, `h = T/N` (`SampledSignature.samples`), their record
  bins `SampledSignature.recordBin` and windowed probes `Signal.CrossSpectrum.wdft`. The pump
  period `T` is known; no noise, no PMU filter, no quantization. Measured records are not formalized
  (Rules §2a); the statements hold for every solution of the model class. Growing modes:
  `SampledSignature.floquet_record_half_ge` (generic) and the rule P½ for growing records
  `GrowingHalfFrequencyRule` (`growing_record_rule`).
* Excluded as in `Classification`: AVR, PSS, network dynamics, nonlinearity, Prony estimation.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1, §3.3–§3.5 (natural
versus forced oscillations, swing model, the scaled DFT (3-20) of a record and its windows), as
extended by the parametric class and rule P½ (`Classification.classify_halfFrequency`); the
sampled signature `theorem/ParametricResonance/SampledSignature.lean` and the robust rule
`theorem/ParametricResonance/RobustHalfFrequency.lean`.

Results.
* `sampled_halfFrequency_rule` — aligned records of a `T`-antiperiodic solution: no integer
  bins; a nonzero sample iff a nonzero half-integer bin; such a bin makes the mechanism
  parametric with a nonconstant pump.
* `robust_halfFrequency_rule` — misaligned, tapered records of a `2T`-periodic solution: a
  half-integer probe above `N V(w) ρ` makes the mechanism parametric with a nonconstant pump.

Corrections.
* Rule P½ on a misaligned record needs the leakage threshold: the forced `T`-periodic response
  leaks into the half-integer probe up to `(T/L) ρ` (rectangular window), so "some nonzero
  half-integer bin" alone does not classify; above the threshold it does
  (`robust_halfFrequency_rule`).
* On aligned records the rule needs a nonzero sample, not only a nonzero response: a
  half-integer line exactly at the Nyquist frequency can vanish at every sampling instant
  (`SampledSignature.antiperiodic_record_ne_zero_iff`).
-/

noncomputable section
namespace powerlib.ForcedOscillation.Classification

open Complex Set Function
open powerlib.Synchronous.OscillationPhasor powerlib.Synchronous.ParametricSwing
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.Signal.CrossSpectrum (wdft)
open powerlib.Signal.Leakage (winVar)
open powerlib.ParametricResonance.SampledSignature (recordBin samples samples_add_period
  recordBin_even_eq_zero_iff recordBin_odd_eq_zero_iff antiperiodic_record_ne_zero_iff)
open powerlib.ParametricResonance.RobustHalfFrequency (recordRms robust_half_rule)

variable {p : Params}

/-- **Rule P½ on an aligned sampled record.** For a solution of the swing model that is
`T`-antiperiodic on `[0, ∞)`, sampled with `N` samples per pump period (`h = T/N`) from any
start `s ≥ 0`, the record of `2N` samples has: every integer bin (`kΩ`) zero; a nonzero sample
iff some half-integer bin (`(k + ½)Ω`) is nonzero; and such a bin (with `D ≠ 0` and `ΔP_m`
`T`-periodic) makes the mechanism parametric with a time-varying synchronizing coefficient. -/
@[tmio M, powerlib_domain] theorem sampled_halfFrequency_rule (hp : p.Pos) (hD : p.D ≠ 0)
    (e : Mechanism) (hPm : Continuous e.Pm) {T : ℝ} (hT : 0 < T) (hPmT : Periodic e.Pm T)
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + e.Ks p t * δ t = e.Pm t)
    (hanti : ∀ t, 0 ≤ t → δ (t + T) = -δ t) {N : ℕ} (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (∀ k : ℤ, recordBin N (samples (fun t => (δ t : ℂ)) s (T / N)) (2 * k) = 0) ∧
      ((∃ n : ℕ, n < 2 * N ∧ δ (s + n * (T / N)) ≠ 0) ↔
        ∃ k : ℤ, recordBin N (samples (fun t => (δ t : ℂ)) s (T / N)) (2 * k + 1) ≠ 0) ∧
      ((∃ k : ℤ, recordBin N (samples (fun t => (δ t : ℂ)) s (T / N)) (2 * k + 1) ≠ 0) →
        ∃ pump : ℝ → ℝ, e = .parametric pump ∧ ∃ t, pump t ≠ pump 0) := by
  have hnn : ∀ n : ℕ, 0 ≤ s + n * (T / N) := fun n =>
    add_nonneg hs (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hT.le (Nat.cast_nonneg N)))
  have ha : ∀ n : ℕ, n < N → samples (fun t => (δ t : ℂ)) s (T / N) ((n : ℤ) + N) =
      -samples (fun t => (δ t : ℂ)) s (T / N) n := fun n _ => by
    obtain ⟨h1, h2⟩ := samples_add_period (T := T) hN (fun t => (δ t : ℂ)) s n
    simp only [h1, h2]
    rw [hanti _ (hnn n)]
    push_cast
    ring
  have hconv : ∀ n : ℕ, samples (fun t => (δ t : ℂ)) s (T / N) n ≠ 0 ↔
      δ (s + n * (T / N)) ≠ 0 := fun n => by
    simp [samples]
  have hiff := antiperiodic_record_ne_zero_iff hN ha
  refine ⟨(recordBin_even_eq_zero_iff hN _).mpr ha, ?_, fun hk => ?_⟩
  · refine Iff.trans ?_ hiff
    exact exists_congr fun n => and_congr_right fun _ => (hconv n).symm
  · obtain ⟨n, -, hn⟩ := hiff.mpr hk
    exact classify_halfFrequency hp hD e hPm hT hPmT hδ hδ' heq hanti
      ⟨s + n * (T / N), hnn n, (hconv n).mp hn⟩

/-- **Robust rule P½ on a misaligned, tapered record of the swing model.** Let `Δδ` be a
`2T`-periodic solution of the swing model (`D ≠ 0`, `ΔP_m` continuous and `T`-periodic),
sampled with `N` samples per pump period (`h = T/N`) from any start `s`, and let
`Y = Σ_{n<M} w_n Δδ(s + nh) e^{−i(2j+1)πn/N}` be the probe at the half-integer frequency
`(j + ½)Ω` with any window `w` of any length `M`. If `|Y|` exceeds `N V(w) ρ` (`V(w)` the
total variation of the window, `ρ` the root-mean-square of the samples over two pump periods;
rectangular window `w ≡ 1/M`: `(T/L) ρ`, `L = Mh`), the mechanism is parametric with a
time-varying synchronizing coefficient. -/
@[tmio M, powerlib_domain] theorem robust_halfFrequency_rule (hp : p.Pos) (hD : p.D ≠ 0)
    (e : Mechanism) (hPm : Continuous e.Pm) {T : ℝ} (hT : 0 < T) (hPmT : Periodic e.Pm T)
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + e.Ks p t * δ t = e.Pm t)
    (hper : Periodic δ (2 * T)) {N : ℕ} (hN : N ≠ 0) (s : ℝ) (w : ℕ → ℂ) (M : ℕ) (j : ℤ)
    (hdet : N * winVar w M * recordRms (2 * N) (samples (fun t => (δ t : ℂ)) s (T / N)) <
      ‖wdft w M ((2 * j + 1) * Real.pi / N) (samples (fun t => (δ t : ℂ)) s (T / N)) 0‖) :
    ∃ pump : ℝ → ℝ, e = .parametric pump ∧ ∃ t, pump t ≠ pump 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hy : ∀ n : ℕ, samples (fun t => (δ t : ℂ)) s (T / N) ((n : ℤ) + 2 * N) =
      samples (fun t => (δ t : ℂ)) s (T / N) n := fun n => by
    simp only [samples]
    rw [show s + (((n : ℤ) + 2 * N : ℤ) : ℝ) * (T / N) = s + ((n : ℤ) : ℝ) * (T / N) + 2 * T by
      push_cast; field_simp; ring, hper]
  obtain ⟨k, hk⟩ := (robust_half_rule hN hy w M j).1 hdet
  have hnp : ¬ ∀ n : ℕ, n < N → samples (fun t => (δ t : ℂ)) s (T / N) ((n : ℤ) + N) =
      samples (fun t => (δ t : ℂ)) s (T / N) n := fun h =>
    hk ((recordBin_odd_eq_zero_iff hN _).mpr h k)
  push Not at hnp
  obtain ⟨n, -, hn⟩ := hnp
  obtain ⟨h1, h2⟩ := samples_add_period (T := T) hN (fun t => (δ t : ℂ)) s n
  have hne : δ (s + n * (T / N) + T) ≠ δ (s + n * (T / N)) := by
    intro hc
    apply hn
    rw [h1, h2]
    simp only [hc]
  -- move the defect into the first pump period `[0, T]`
  have hg : ∃ t ∈ Icc 0 T, δ (t + T) ≠ δ t := by
    set g : ℝ → ℝ := fun x => δ (x + T) - δ x with hgdef
    have hgper : Periodic g (2 * T) := fun x => by
      simp only [hgdef]
      rw [show x + 2 * T + T = (x + T) + 2 * T by ring, hper, hper]
    obtain ⟨u, hu, hgu⟩ := hgper.exists_mem_Ico₀ (by linarith) (s + n * (T / N))
    have hg0 : g (s + n * (T / N)) ≠ 0 := by
      simp only [hgdef]; exact sub_ne_zero.mpr hne
    rw [hgu] at hg0
    by_cases huT : u ≤ T
    · exact ⟨u, ⟨hu.1, huT⟩, fun hc => hg0 (by simp only [hgdef]; rw [hc, sub_self])⟩
    · refine ⟨u - T, ⟨by linarith, by linarith [hu.2]⟩, fun hc => hg0 ?_⟩
      simp only [hgdef]
      have h3 := hper (u - T)
      rw [show u - T + 2 * T = u + T by ring] at h3
      rw [sub_add_cancel] at hc
      rw [h3, hc, sub_self]
  obtain ⟨t, ht, hne'⟩ := hg
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (hδ t).continuousAt
  have hodd : ∃ k : ℤ, coeff (mul_pos two_pos hT) δ (2 * k + 1) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne' ((ParametricResonance.Subharmonic.coeff_odd_eq_zero_iff hT
      hδc.continuousOn).mp h0 t ht)
  obtain ⟨k, hk⟩ := hodd
  have hPm0 : coeff (mul_pos two_pos hT) e.Pm (2 * k + 1) = 0 :=
    ParametricResonance.Signature.coeff_eq_zero_of_periodic hT hPm.continuousOn
      (fun t _ => hPmT t) ⟨k, rfl⟩
  exact classify_parametric hp hD e hPm (mul_pos two_pos hT) hδ hδ' heq hper (by omega) hk hPm0

end powerlib.ForcedOscillation.Classification
