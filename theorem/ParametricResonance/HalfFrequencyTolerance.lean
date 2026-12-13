import dependencies.Mathlib
import theorem.Attributes

/-! # The 2:1 test with an estimated pump frequency: tolerance, soundness and margin

The half-frequency rules (`theorem/ParametricResonance/Signature.lean`,
`theorem/PowerSystem/ForcedOscillation/HalfFrequencyRule.lean`) read a line at `(k + ½)Ω` with
the pump frequency `Ω` known exactly. In a record `Ω` is an estimate `Ω̂`, `|Ω̂ − Ω| ≤ δ_Ω`, and a
line is read as `ν̂`, `|ν̂ − ν| ≤ δ_ν` (a window of length `L` resolves `2π/L`; the nearest bin is
within `π/L`, `Signal.Window.exists_bin_near`). The 2:1 test at index `k` accepts when
`|ν̂ − (k + ½)Ω̂| ≤ τ`, `τ = δ_ν + (k + ½)δ_Ω`. This module proves that the test is sound (a true
half-integer line is never rejected), that `τ` is the least sound tolerance, that a line farther
than `2τ` from `(k + ½)Ω` is always rejected and that `2τ` is the exact margin; it bounds the
pump-frequency estimates from a harmonic of the input record and from a combination pair
`ν₁ + ν₂ = nΩ`, gives the binned form with a record length `L` and states the two-pump locking
bound for a line that does not move.

Scope.
* Real numbers: true pump frequencies `Ω`, true line frequencies `ν`, their estimates and error
  bounds; the half-integer index `k : ℕ`. The test itself (`Passes`) is a predicate on the
  estimates only.
* Which lines a signal has, and why a parametric line sits at `(k + ½)Ω` exactly, are the subject
  of `theorem/ParametricResonance/FrequencyLocking.lean`; this module is the arithmetic of the
  measured test.
* Generic mathematics; no model family, no measured record.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.4–§3.5 (harmonic content
of the steady state; frequency estimation from spectra) and the ENTSO-E/WindEurope Technical
Group on Forced Oscillations Report (2 July 2026) (the frequency relation between an oscillation
and an operating-point periodicity); the DFT bin resolution `π/N` of
`theorem/Signal/Window.lean` (`exists_bin_near`).

Results.
* `tol`, `Passes` — the tolerance `δ_ν + (k + ½)δ_Ω` and the 2:1 test at index `k`.
* `offset_close` — the measured offset `ν̂ − (k + ½)Ω̂` is within `τ` of the true offset.
* `test_sound` — a true line `ν = (k + ½)Ω` (read within `δ_ν`) passes; `test_sound_sharp` —
  every smaller tolerance rejects some true half-integer line.
* `test_rejects` — a line farther than `2τ` from `(k + ½)Ω` fails; `test_margin_sharp` — at
  distance exactly `2τ` a line can pass.
* `passes_off_lattice` — with `τ < Ω/4` a passing line is not on `Ωℤ`, so it is not a line of a
  `T`-periodic input.
* `fixed_line_separation` — a line that passes the test at two pump estimates without moving
  forces `(k + ½)|Ω₁ − Ω₂| ≤ 2(τ₁ + τ₂)`: a line that keeps passing while the pump moves farther
  follows the pump.
* `harmonic_estimate` — `Ω̂ = ν̂/K` from the `K`-th harmonic of the input is within `δ/|K|`;
  `sum_estimate` — `Ω̂ = (ν̂₁ + ν̂₂)/n` from a combination pair is within `(δ₁ + δ₂)/|n|`.
* `binned_test` — DFT bins of a record of length `L`, the pump read at its `K`-th harmonic:
  `τ = (π/L)(1 + (k + ½)/K)`; sound, and a line at distance `d` from `(k + ½)Ω` is rejected once
  `L d > 2π(1 + (k + ½)/K)`.
-/

noncomputable section
namespace powerlib.ParametricResonance.HalfFrequencyTolerance

/-- The tolerance of the 2:1 test at the half-integer index `k`: `τ = δ_ν + (k + ½)δ_Ω`, for a
line read within `δ_ν` and a pump frequency estimated within `δ_Ω`. -/
def tol (k : ℕ) (δν δΩ : ℝ) : ℝ := δν + (k + 1 / 2) * δΩ

/-- The 2:1 test at index `k`: the measured line `ν̂` lies within `τ` of `(k + ½)Ω̂`. -/
def Passes (k : ℕ) (Ωh νh τ : ℝ) : Prop := |νh - (k + 1 / 2) * Ωh| ≤ τ

variable {k : ℕ}

/-- **The measured offset is within `τ` of the true one.** With `|Ω̂ − Ω| ≤ δ_Ω` and
`|ν̂ − ν| ≤ δ_ν`, `|(ν̂ − (k + ½)Ω̂) − (ν − (k + ½)Ω)| ≤ δ_ν + (k + ½)δ_Ω`. -/
@[tmio T, powerlib_foundation] theorem offset_close {Ω Ωh ν νh δν δΩ : ℝ}
    (hΩ : |Ωh - Ω| ≤ δΩ) (hν : |νh - ν| ≤ δν) :
    |(νh - (k + 1 / 2) * Ωh) - (ν - (k + 1 / 2) * Ω)| ≤ tol k δν δΩ := by
  have hk : (0 : ℝ) ≤ k + 1 / 2 := by positivity
  rw [show (νh - (k + 1 / 2) * Ωh) - (ν - (k + 1 / 2) * Ω) =
    (νh - ν) - (k + 1 / 2) * (Ωh - Ω) by ring, tol]
  refine (abs_sub _ _).trans (add_le_add hν ?_)
  rw [abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left hΩ hk

/-- **Soundness.** A true half-integer line `ν = (k + ½)Ω`, read within `δ_ν`, passes the test
at an estimate `Ω̂` within `δ_Ω` with the tolerance `τ = δ_ν + (k + ½)δ_Ω`. -/
@[tmio T, powerlib_foundation] theorem test_sound {Ω Ωh νh δν δΩ : ℝ} (hΩ : |Ωh - Ω| ≤ δΩ)
    (hν : |νh - (k + 1 / 2) * Ω| ≤ δν) : Passes k Ωh νh (tol k δν δΩ) := by
  have h := offset_close (k := k) hΩ hν
  rw [sub_self, sub_zero] at h
  exact h

/-- **The tolerance is the least sound one.** For every pump frequency `Ω` and error bounds
`δ_ν, δ_Ω ≥ 0`, any tolerance `τ < δ_ν + (k + ½)δ_Ω` rejects some true half-integer line: there
are admissible estimates `Ω̂ = Ω − δ_Ω`, `ν̂ = (k + ½)Ω + δ_ν` that fail the test. -/
@[tmio T, powerlib_foundation] theorem test_sound_sharp (Ω : ℝ) {δν δΩ τ : ℝ} (hν : 0 ≤ δν)
    (hΩ : 0 ≤ δΩ) (hτ : τ < tol k δν δΩ) :
    ∃ Ωh νh : ℝ, |Ωh - Ω| ≤ δΩ ∧ |νh - (k + 1 / 2) * Ω| ≤ δν ∧ ¬ Passes k Ωh νh τ := by
  refine ⟨Ω - δΩ, (k + 1 / 2) * Ω + δν, by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hΩ],
    by rw [add_sub_cancel_left, abs_of_nonneg hν], fun h => ?_⟩
  have hk : (0 : ℝ) ≤ k + 1 / 2 := by positivity
  rw [Passes, show (k + 1 / 2) * Ω + δν - (k + 1 / 2) * (Ω - δΩ) = tol k δν δΩ by
    rw [tol]; ring, abs_of_nonneg (by rw [tol]; positivity)] at h
  linarith

/-- **Rejection beyond `2τ`.** A line `ν` farther than `2τ` from `(k + ½)Ω` (e.g. a natural mode
detuned from the half-integer frequency), read within `δ_ν`, fails the test at every estimate
`Ω̂` within `δ_Ω`. -/
@[tmio T, powerlib_foundation] theorem test_rejects {Ω Ωh ν νh δν δΩ : ℝ}
    (hΩ : |Ωh - Ω| ≤ δΩ) (hν : |νh - ν| ≤ δν) (hd : 2 * tol k δν δΩ < |ν - (k + 1 / 2) * Ω|) :
    ¬ Passes k Ωh νh (tol k δν δΩ) := by
  intro h
  have h1 := offset_close (k := k) hΩ hν
  have h2 := abs_sub_abs_le_abs_sub (ν - (k + 1 / 2) * Ω) (νh - (k + 1 / 2) * Ωh)
  rw [abs_sub_comm] at h1
  rw [Passes] at h
  linarith

/-- **A passing line is off the integer lattice.** If the test passes with a tolerance
`τ < Ω/4` (`Ω > 0`), the true line `ν` is at distance at most `2τ` from `(k + ½)Ω`, hence not an
integer multiple `nΩ`: it is not a line of any `T`-periodic input (whose lines lie on `Ωℤ`,
`FrequencyLocking.periodic_line`). -/
@[tmio T, powerlib_foundation] theorem passes_off_lattice {Ω Ωh ν νh δν δΩ : ℝ} (hΩ0 : 0 < Ω)
    (hΩ : |Ωh - Ω| ≤ δΩ) (hν : |νh - ν| ≤ δν) (h : Passes k Ωh νh (tol k δν δΩ))
    (hsmall : 4 * tol k δν δΩ < Ω) (n : ℤ) : ν ≠ n * Ω := by
  intro hn
  have h1 := offset_close (k := k) hΩ hν
  have h2 := abs_sub_abs_le_abs_sub (ν - (k + 1 / 2) * Ω) (νh - (k + 1 / 2) * Ωh)
  rw [abs_sub_comm] at h1
  rw [Passes] at h
  have h3 : |ν - (k + 1 / 2) * Ω| ≤ 2 * tol k δν δΩ := by linarith
  rw [hn] at h3
  rcases le_or_gt n (k : ℤ) with hle | hlt
  · have hnk : (n : ℝ) ≤ k := by exact_mod_cast hle
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  · have hnk : (k : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    rw [abs_of_nonneg (by nlinarith)] at h3
    nlinarith

/-- **The margin `2τ` is exact.** For every `Ω` and `δ_ν, δ_Ω ≥ 0` there is a line at distance
exactly `2τ` from `(k + ½)Ω` and admissible estimates with which it passes the test. -/
@[tmio T, powerlib_foundation] theorem test_margin_sharp (Ω : ℝ) {δν δΩ : ℝ} (hν : 0 ≤ δν)
    (hΩ : 0 ≤ δΩ) :
    ∃ ν Ωh νh : ℝ, |ν - (k + 1 / 2) * Ω| = 2 * tol k δν δΩ ∧ |Ωh - Ω| ≤ δΩ ∧
      |νh - ν| ≤ δν ∧ Passes k Ωh νh (tol k δν δΩ) := by
  have hτ : 0 ≤ tol k δν δΩ := by rw [tol]; positivity
  refine ⟨(k + 1 / 2) * Ω + 2 * tol k δν δΩ, Ω + δΩ, (k + 1 / 2) * Ω + 2 * tol k δν δΩ - δν,
    by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)],
    by rw [add_sub_cancel_left, abs_of_nonneg hΩ],
    by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hν], ?_⟩
  rw [Passes, show (k + 1 / 2) * Ω + 2 * tol k δν δΩ - δν - (k + 1 / 2) * (Ω + δΩ) =
    tol k δν δΩ by rw [tol]; ring, abs_of_nonneg hτ]

/-- **A line that does not move.** If one true line `ν` (a natural mode, whose frequency does not
depend on the pump), read within `δ_ν` in two experiments, passes the 2:1 test at index `k` at
two pump estimates `Ω̂ᵢ` within `δ_Ωᵢ` of `Ωᵢ`, then `(k + ½)|Ω₁ − Ω₂| ≤ 2(τ₁ + τ₂)`. Hence a line
that passes at two pump frequencies farther apart moved with the pump. -/
@[tmio T, powerlib_foundation] theorem fixed_line_separation
    {Ω₁ Ω₂ Ωh₁ Ωh₂ ν νh₁ νh₂ δν δΩ₁ δΩ₂ : ℝ}
    (hΩ₁ : |Ωh₁ - Ω₁| ≤ δΩ₁) (hΩ₂ : |Ωh₂ - Ω₂| ≤ δΩ₂) (hν₁ : |νh₁ - ν| ≤ δν)
    (hν₂ : |νh₂ - ν| ≤ δν) (h₁ : Passes k Ωh₁ νh₁ (tol k δν δΩ₁))
    (h₂ : Passes k Ωh₂ νh₂ (tol k δν δΩ₂)) :
    (k + 1 / 2) * |Ω₁ - Ω₂| ≤ 2 * (tol k δν δΩ₁ + tol k δν δΩ₂) := by
  have hk : (0 : ℝ) ≤ k + 1 / 2 := by positivity
  simp only [Passes, tol] at h₁ h₂
  rw [← abs_of_nonneg hk, ← abs_mul, tol, tol]
  have e : (k + 1 / 2) * (Ω₁ - Ω₂) = (νh₂ - (k + 1 / 2) * Ωh₂) - (νh₁ - (k + 1 / 2) * Ωh₁) +
      (νh₁ - ν) - (νh₂ - ν) + (k + 1 / 2) * (Ωh₁ - Ω₁) * (-1) + (k + 1 / 2) * (Ωh₂ - Ω₂) := by
    ring
  rw [e]
  have a1 := abs_add_le ((νh₂ - (k + 1 / 2) * Ωh₂) - (νh₁ - (k + 1 / 2) * Ωh₁) + (νh₁ - ν) -
    (νh₂ - ν) + (k + 1 / 2) * (Ωh₁ - Ω₁) * (-1)) ((k + 1 / 2) * (Ωh₂ - Ω₂))
  have a2 := abs_add_le ((νh₂ - (k + 1 / 2) * Ωh₂) - (νh₁ - (k + 1 / 2) * Ωh₁) + (νh₁ - ν) -
    (νh₂ - ν)) ((k + 1 / 2) * (Ωh₁ - Ω₁) * (-1))
  have a3 := abs_sub ((νh₂ - (k + 1 / 2) * Ωh₂) - (νh₁ - (k + 1 / 2) * Ωh₁) + (νh₁ - ν))
    (νh₂ - ν)
  have a4 := abs_add_le ((νh₂ - (k + 1 / 2) * Ωh₂) - (νh₁ - (k + 1 / 2) * Ωh₁)) (νh₁ - ν)
  have a5 := abs_sub (νh₂ - (k + 1 / 2) * Ωh₂) (νh₁ - (k + 1 / 2) * Ωh₁)
  have b1 : |(k + 1 / 2) * (Ωh₁ - Ω₁) * (-1)| ≤ (k + 1 / 2) * δΩ₁ := by
    rw [abs_mul, abs_neg, abs_one, mul_one, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hΩ₁ hk
  have b2 : |(k + 1 / 2) * (Ωh₂ - Ω₂)| ≤ (k + 1 / 2) * δΩ₂ := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hΩ₂ hk
  linarith

/-- **The pump frequency from a harmonic of the input.** A line `ν̂` read within `δ` of the
`K`-th harmonic `KΩ` (`K ≠ 0`) of a `T`-periodic input record gives `Ω̂ = ν̂/K` within
`δ/|K|`: reading a high harmonic divides the resolution error by its order. -/
@[tmio T, powerlib_foundation] theorem harmonic_estimate {K : ℤ} (hK : K ≠ 0) {Ω νh δ : ℝ}
    (h : |νh - K * Ω| ≤ δ) : |νh / K - Ω| ≤ δ / |(K : ℝ)| := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hpos : 0 < |(K : ℝ)| := abs_pos.mpr hK'
  rw [show νh / K - Ω = (νh - K * Ω) / K by field_simp, abs_div]
  exact div_le_div_of_nonneg_right h hpos.le

/-- **The pump frequency from a combination pair.** If two true lines satisfy
`ν₁ + ν₂ = nΩ`, `n ≠ 0` (the pair relation of a combination resonance,
`FrequencyLocking.pair_sum`), and are read within `δ₁`, `δ₂`, then `Ω̂ = (ν̂₁ + ν̂₂)/n` is within
`(δ₁ + δ₂)/|n|` of `Ω`. -/
@[tmio T, powerlib_foundation] theorem sum_estimate {n : ℤ} (hn : n ≠ 0) {Ω ν₁ ν₂ νh₁ νh₂ δ₁ δ₂ : ℝ}
    (hsum : ν₁ + ν₂ = n * Ω) (h₁ : |νh₁ - ν₁| ≤ δ₁) (h₂ : |νh₂ - ν₂| ≤ δ₂) :
    |(νh₁ + νh₂) / n - Ω| ≤ (δ₁ + δ₂) / |(n : ℝ)| := by
  refine harmonic_estimate hn ?_
  rw [← hsum, show νh₁ + νh₂ - (ν₁ + ν₂) = (νh₁ - ν₁) + (νh₂ - ν₂) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- **The binned 2:1 test and the record length it needs.** Over a record of length `L > 0`
read in the bins `2πℓ/L`: if the `K`-th pump harmonic (`K ≥ 1`) is read in a bin `ℓ_p` within
`π/L` of `KΩ` and the line `ν` in a bin `ℓ` within `π/L` of `ν`, the test with
`Ω̂ = 2πℓ_p/(KL)`, `ν̂ = 2πℓ/L` and `τ = π/L + (k + ½)π/(KL) = (π/L)(1 + (k + ½)/K)` passes every
true half-integer line `ν = (k + ½)Ω`, and rejects every line at distance `d` from `(k + ½)Ω`
once `L d > 2π(1 + (k + ½)/K)`. -/
@[tmio T, powerlib_foundation] theorem binned_test {L : ℝ} (hL : 0 < L) {K : ℕ} (hK : K ≠ 0)
    {Ω ν : ℝ} {ℓp ℓ : ℤ} (hp : |K * Ω - 2 * Real.pi * ℓp / L| ≤ Real.pi / L)
    (hl : |ν - 2 * Real.pi * ℓ / L| ≤ Real.pi / L) :
    (ν = (k + 1 / 2) * Ω → Passes k (2 * Real.pi * ℓp / (K * L)) (2 * Real.pi * ℓ / L)
      (tol k (Real.pi / L) (Real.pi / (K * L)))) ∧
    (2 * Real.pi * (1 + (k + 1 / 2) / K) < L * |ν - (k + 1 / 2) * Ω| →
      ¬ Passes k (2 * Real.pi * ℓp / (K * L)) (2 * Real.pi * ℓ / L)
        (tol k (Real.pi / L) (Real.pi / (K * L)))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hΩ : |2 * Real.pi * ℓp / (K * L) - Ω| ≤ Real.pi / (K * L) := by
    rw [show 2 * Real.pi * ℓp / (K * L) - Ω = -(K * Ω - 2 * Real.pi * ℓp / L) / K by
      field_simp; ring, abs_div, abs_neg, abs_of_pos hK0,
      show Real.pi / (K * L) = Real.pi / L / K by field_simp]
    exact div_le_div_of_nonneg_right hp hK0.le
  have hν : |2 * Real.pi * ℓ / L - ν| ≤ Real.pi / L := by rwa [abs_sub_comm]
  refine ⟨fun h => test_sound hΩ (by rwa [← h]), fun hd => test_rejects hΩ hν ?_⟩
  rw [tol]
  have e : 2 * (Real.pi / L + (k + 1 / 2) * (Real.pi / (K * L))) =
      2 * Real.pi * (1 + (k + 1 / 2) / K) / L := by
    field_simp
  rw [e, div_lt_iff₀ hL]
  linarith

end powerlib.ParametricResonance.HalfFrequencyTolerance
