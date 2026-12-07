import theorem.SpecialFunctions.FundamentalDirection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Harmonic coefficients of a bounded periodic signal: the `4/π` law (foundation)

For a period `T > 0`, `ω = 2π/T` and `n : ℕ`, the `n`-th harmonic Fourier coefficients of a real
signal `v` on `[0, T]` are `aₙ = (2/T) ∫₀ᵀ v(t) cos(nωt) dt` (`harmonicCos`) and
`bₙ = (2/T) ∫₀ᵀ v(t) sin(nωt) dt` (`harmonicSin`); the fundamental coefficients `a = a₁`
(`cosCoeff`) and `b = b₁` (`sinCoeff`) are the case `n = 1` (`harmonicCos_one`,
`harmonicSin_one`). The amplitude of the `n`-th harmonic is `√(aₙ² + bₙ²)`. If `|v| ≤ V` on
`[0, T]`, this amplitude is at most `4V/π` for every `n ≥ 1`, and the square wave
`V · sgn(cos(ωt))` attains the bound at the fundamental. A signal symmetric about the middle of
the period has no sine harmonics.

Scope.
* Generic real analysis; no model family and no engineering object. The signal `v : ℝ → ℝ` is an
  arbitrary function, interval integrable on `[0, T]` and bounded there by `V`; nothing else
  (continuity, periodicity, symmetry) is assumed. The harmonic index is a natural number; the
  bound needs `n ≠ 0` (the coefficient `a₀` is twice the mean value). The harmonics of the
  square and quasi-square waves are in `theorem/SpecialFunctions/Harmonics.lean`; the complex form
  of the coefficients and Parseval's identity in `theorem/SpecialFunctions/Parseval.lean`.

Source: the classical fact that, among signals bounded by `V`, the square wave has the largest
fundamental, of amplitude `4V/π`: the `4/π` law of power-electronic modulation (the square-wave or
six-step limit of a voltage-source inverter leg). The proof is the `L∞`–`L¹` duality: the
amplitude is the largest projection `aₙ cos θ + bₙ sin θ = (2/T) ∫₀ᵀ v(t) cos(nωt − θ) dt`
(`exists_sqrt_eq_mul_cos_add_mul_sin` of `theorem/SpecialFunctions/FundamentalDirection.lean`),
and `∫₀ᵀ |cos(nωt − θ)| dt = 2T/π` (the integrand runs through `n` periods of `|cos|`).

Results.
* `cosCoeff v T`, `sinCoeff v T`, `harmonicCos v T n`, `harmonicSin v T n`: the coefficients
  defined above; `squareWave V T t = V · (if 0 ≤ cos(ωt) then 1 else −1)`; `harmonicCos_one`,
  `harmonicSin_one`: for `n = 1` the harmonic coefficients are `cosCoeff v T`, `sinCoeff v T`.
* `integral_abs_cos_period`: `∫₀ᵀ |cos(ωt − θ)| dt = 2T/π` for `T > 0` and every phase `θ`;
  `integral_abs_cos_harmonic`: `∫₀ᵀ |cos(nωt − θ)| dt = 2T/π` for `T > 0`, `n ≠ 0`.
* `harmonicCos_mul_cos_add_harmonicSin_mul_sin`: for `v` interval integrable on `[0, T]`,
  `aₙ cos θ + bₙ sin θ = (2/T) ∫₀ᵀ v(t) cos(nωt − θ) dt`.
* `harmonic_projection_le`: if moreover `T > 0`, `n ≠ 0` and `|v t| ≤ V` on `[0, T]`, then
  `aₙ cos θ + bₙ sin θ ≤ 4V/π` for every `θ`.
* `harmonic_le` (the `4/π` law for every harmonic): under the same hypotheses,
  `√(aₙ² + bₙ²) ≤ 4V/π`; `fundamental_le` (the `4/π` law): its case `n = 1`,
  `√(a² + b²) ≤ 4V/π`.
* `harmonicSin_eq_zero_of_symm`: a signal with `v(T − t) = v(t)` for all `t` has `bₙ = 0` for every
  `n`; `cos_two_pi_div_mul_sub`: `cos(ω(T − t)) = cos(ωt)` for `ω = 2π/T`, the symmetry of the
  even waveforms.
* `abs_squareWave`: `|squareWave V T t| = |V|`; `intervalIntegrable_squareWave`: the square wave
  is interval integrable on every interval.
* `squareWave_cosCoeff`: `cosCoeff (squareWave V T) T = 4V/π`; `squareWave_sinCoeff`:
  `sinCoeff (squareWave V T) T = 0`; `squareWave_fundamental`: its fundamental amplitude is
  `4|V|/π`, so the bound of `fundamental_le` is attained.
* `isGreatest_fundamental`: for `T > 0`, `V ≥ 0`, `4V/π` is the greatest fundamental amplitude
  of an interval-integrable signal bounded by `V` on `[0, T]`.
-/

noncomputable section
namespace powerlib.SpecialFunctions
open Real Set MeasureTheory

/-- Fundamental cosine coefficient over `[0, T]`: `(2/T) ∫₀ᵀ v(t) cos(2πt/T) dt`. -/
def cosCoeff (v : ℝ → ℝ) (T : ℝ) : ℝ := 2 / T * ∫ t in (0 : ℝ)..T, v t * cos (2 * π / T * t)

/-- Fundamental sine coefficient over `[0, T]`: `(2/T) ∫₀ᵀ v(t) sin(2πt/T) dt`. -/
def sinCoeff (v : ℝ → ℝ) (T : ℝ) : ℝ := 2 / T * ∫ t in (0 : ℝ)..T, v t * sin (2 * π / T * t)

/-- `n`-th harmonic cosine coefficient over `[0, T]`: `(2/T) ∫₀ᵀ v(t) cos(n · 2πt/T) dt`. -/
def harmonicCos (v : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  2 / T * ∫ t in (0 : ℝ)..T, v t * cos (n * (2 * π / T) * t)

/-- `n`-th harmonic sine coefficient over `[0, T]`: `(2/T) ∫₀ᵀ v(t) sin(n · 2πt/T) dt`. -/
def harmonicSin (v : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  2 / T * ∫ t in (0 : ℝ)..T, v t * sin (n * (2 * π / T) * t)

/-- The square wave of level `V` in phase with `cos(2πt/T)`. -/
def squareWave (V T : ℝ) (t : ℝ) : ℝ := V * if 0 ≤ cos (2 * π / T * t) then 1 else -1

/-- The first harmonic is the fundamental: `a₁ = cosCoeff`. -/
@[tmio T, powerlib_foundation] theorem harmonicCos_one (v : ℝ → ℝ) (T : ℝ) :
    harmonicCos v T 1 = cosCoeff v T := by
  simp [harmonicCos, cosCoeff]

/-- The first harmonic is the fundamental: `b₁ = sinCoeff`. -/
@[tmio T, powerlib_foundation] theorem harmonicSin_one (v : ℝ → ℝ) (T : ℝ) :
    harmonicSin v T 1 = sinCoeff v T := by
  simp [harmonicSin, sinCoeff]

/-- `∫ |cos|` over the window `[−π/2, 3π/2]` is `4`. -/
@[tmio T, powerlib_foundation] private lemma integral_abs_cos_window :
    ∫ x in -(π / 2)..-(π / 2) + 2 * π, |cos x| = 4 := by
  have hpi := pi_pos
  have e1 : EqOn (fun x => |cos x|) cos (uIcc (-(π / 2)) (π / 2)) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  have e2 : EqOn (fun x => |cos x|) (fun x => -cos x) (uIcc (π / 2) (-(π / 2) + 2 * π)) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))
  have h3 : -(π / 2) + 2 * π = π / 2 + π := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_congr e1,
    intervalIntegral.integral_congr e2, intervalIntegral.integral_neg, integral_cos, integral_cos,
    h3, sin_add_pi, sin_neg, sin_pi_div_two]
  norm_num

/-- The mean of `|cos|` over a period: `∫₀ᵀ |cos(2πt/T − θ)| dt = 2T/π`. -/
@[tmio T, powerlib_foundation] theorem integral_abs_cos_period {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    ∫ t in (0 : ℝ)..T, |cos (2 * π / T * t - θ)| = 2 * T / π := by
  have hω : 2 * π / T ≠ 0 := by positivity
  have hper : Function.Periodic (fun x => |cos x|) (2 * π) := fun x => by
    simp only [cos_add_two_pi]
  rw [intervalIntegral.integral_comp_mul_sub (fun x => |cos x|) hω θ, mul_zero, zero_sub,
    show 2 * π / T * T - θ = -θ + 2 * π by field_simp; ring,
    hper.intervalIntegral_add_eq (-θ) (-(π / 2)), integral_abs_cos_window, smul_eq_mul]
  field_simp
  norm_num

/-- The mean of `|cos|` over `n` periods: `∫₀ᵀ |cos(n · 2πt/T − θ)| dt = 2T/π` for `n ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem integral_abs_cos_harmonic {T : ℝ} (hT : 0 < T) {n : ℕ}
    (hn : n ≠ 0) (θ : ℝ) :
    ∫ t in (0 : ℝ)..T, |cos (n * (2 * π / T) * t - θ)| = 2 * T / π := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hT' : 0 < T / n := div_pos hT hn'
  have hω : (n : ℝ) * (2 * π / T) = 2 * π / (T / n) := by field_simp
  have hper : Function.Periodic (fun t => |cos (2 * π / (T / n) * t - θ)|) (T / n) := fun t => by
    simp only
    rw [show 2 * π / (T / n) * (t + T / n) - θ = 2 * π / (T / n) * t - θ + 2 * π by
      field_simp; ring, cos_add_two_pi]
  have h := hper.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [zero_add, zero_add, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast,
    show (n : ℝ) * (T / n) = T by field_simp, integral_abs_cos_period hT'] at h
  simp_rw [hω]
  rw [h]
  field_simp

/-- The projection of `(aₙ, bₙ)` on the direction `θ` is the coefficient against `cos(nωt − θ)`. -/
@[tmio T, powerlib_foundation] theorem harmonicCos_mul_cos_add_harmonicSin_mul_sin {v : ℝ → ℝ}
    {T : ℝ} (hv : IntervalIntegrable v volume 0 T) (n : ℕ) (θ : ℝ) :
    harmonicCos v T n * cos θ + harmonicSin v T n * sin θ =
      2 / T * ∫ t in (0 : ℝ)..T, v t * cos (n * (2 * π / T) * t - θ) := by
  have hc : IntervalIntegrable (fun t => v t * cos (n * (2 * π / T) * t)) volume 0 T :=
    hv.mul_continuousOn (by fun_prop)
  have hs : IntervalIntegrable (fun t => v t * sin (n * (2 * π / T) * t)) volume 0 T :=
    hv.mul_continuousOn (by fun_prop)
  have h : ∫ t in (0 : ℝ)..T, v t * cos (n * (2 * π / T) * t - θ) =
      (∫ t in (0 : ℝ)..T, v t * cos (n * (2 * π / T) * t)) * cos θ +
        (∫ t in (0 : ℝ)..T, v t * sin (n * (2 * π / T) * t)) * sin θ := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (hc.mul_const _) (hs.mul_const _)]
    congr 1
    ext t
    rw [cos_sub]
    ring
  rw [h, harmonicCos, harmonicSin]
  ring

/-- Every projection of the `n`-th harmonic of a signal bounded by `V` is at most `4V/π`. -/
@[tmio T, powerlib_foundation] theorem harmonic_projection_le {v : ℝ → ℝ} {T V : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : n ≠ 0) (hv : IntervalIntegrable v volume 0 T)
    (hV : ∀ t ∈ Icc 0 T, |v t| ≤ V) (θ : ℝ) :
    harmonicCos v T n * cos θ + harmonicSin v T n * sin θ ≤ 4 * V / π := by
  rw [harmonicCos_mul_cos_add_harmonicSin_mul_sin hv n θ]
  have hle : ∫ t in (0 : ℝ)..T, v t * cos (n * (2 * π / T) * t - θ) ≤
      ∫ t in (0 : ℝ)..T, V * |cos (n * (2 * π / T) * t - θ)| := by
    refine intervalIntegral.integral_mono_on hT.le (hv.mul_continuousOn (by fun_prop))
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    calc v t * cos (n * (2 * π / T) * t - θ) ≤ |v t * cos (n * (2 * π / T) * t - θ)| :=
          le_abs_self _
      _ = |v t| * |cos (n * (2 * π / T) * t - θ)| := abs_mul _ _
      _ ≤ V * |cos (n * (2 * π / T) * t - θ)| :=
          mul_le_mul_of_nonneg_right (hV t ht) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_harmonic hT hn] at hle
  calc 2 / T * ∫ t in (0 : ℝ)..T, v t * cos (n * (2 * π / T) * t - θ)
      ≤ 2 / T * (V * (2 * T / π)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 4 * V / π := by field_simp; ring

/-- The `4/π` law for every harmonic: a signal bounded by `V` on a period has `n`-th harmonic
amplitude at most `4V/π` (`n ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem harmonic_le {v : ℝ → ℝ} {T V : ℝ} (hT : 0 < T) {n : ℕ}
    (hn : n ≠ 0) (hv : IntervalIntegrable v volume 0 T) (hV : ∀ t ∈ Icc 0 T, |v t| ≤ V) :
    √(harmonicCos v T n ^ 2 + harmonicSin v T n ^ 2) ≤ 4 * V / π := by
  obtain ⟨θ, hθ⟩ := exists_sqrt_eq_mul_cos_add_mul_sin (harmonicCos v T n) (harmonicSin v T n)
  rw [hθ]
  exact harmonic_projection_le hT hn hv hV θ

/-- The `4/π` law: a signal bounded by `V` on a period has fundamental amplitude at most `4V/π`
(`harmonic_le` at `n = 1`). -/
@[tmio T, powerlib_foundation] theorem fundamental_le {v : ℝ → ℝ} {T V : ℝ} (hT : 0 < T)
    (hv : IntervalIntegrable v volume 0 T) (hV : ∀ t ∈ Icc 0 T, |v t| ≤ V) :
    √(cosCoeff v T ^ 2 + sinCoeff v T ^ 2) ≤ 4 * V / π := by
  simpa only [harmonicCos_one, harmonicSin_one] using harmonic_le hT one_ne_zero hv hV

/-- A signal symmetric about the middle of the period, `v(T − t) = v(t)`, has no sine
harmonics: `t ↦ T − t` reverses the sign of the integrand. -/
@[tmio T, powerlib_foundation] theorem harmonicSin_eq_zero_of_symm {v : ℝ → ℝ} {T : ℝ}
    (hv : ∀ t, v (T - t) = v t) (n : ℕ) : harmonicSin v T n = 0 := by
  rcases eq_or_ne T 0 with hT | hT
  · simp [harmonicSin, hT]
  set g : ℝ → ℝ := fun t => v t * sin (n * (2 * π / T) * t) with hg
  have hodd : ∀ t, g (T - t) = -g t := by
    intro t
    have e : (n : ℝ) * (2 * π / T) * (T - t) = n * (2 * π) - n * (2 * π / T) * t := by
      field_simp
    simp only [hg, hv, e, sin_nat_mul_two_pi_sub]
    ring
  have hI : ∫ t in (0 : ℝ)..T, g t = -∫ t in (0 : ℝ)..T, g t := by
    calc ∫ t in (0 : ℝ)..T, g t = ∫ t in (T - T)..(T - 0), g t := by rw [sub_self, sub_zero]
      _ = ∫ t in (0 : ℝ)..T, g (T - t) := (intervalIntegral.integral_comp_sub_left g T).symm
      _ = ∫ t in (0 : ℝ)..T, -g t := by simp_rw [hodd]
      _ = -∫ t in (0 : ℝ)..T, g t := intervalIntegral.integral_neg
  have h0 : ∫ t in (0 : ℝ)..T, g t = 0 := by linarith
  rw [harmonicSin, ← hg, h0, mul_zero]

/-- `cos(ω(T − t)) = cos(ωt)` for `ω = 2π/T` (for `T = 0` both sides are `cos 0`). -/
@[tmio T, powerlib_foundation] theorem cos_two_pi_div_mul_sub (T t : ℝ) :
    cos (2 * π / T * (T - t)) = cos (2 * π / T * t) := by
  rcases eq_or_ne T 0 with hT | hT
  · simp [hT]
  · rw [show 2 * π / T * (T - t) = 2 * π - 2 * π / T * t by field_simp, cos_two_pi_sub]

/-- The square wave has the constant magnitude `|V|`. -/
@[tmio T, powerlib_foundation] theorem abs_squareWave (V T t : ℝ) : |squareWave V T t| = |V| := by
  unfold squareWave
  split_ifs <;> simp

/-- The square wave is interval integrable on every interval. -/
@[tmio T, powerlib_foundation] theorem intervalIntegrable_squareWave (V T a b : ℝ) :
    IntervalIntegrable (squareWave V T) volume a b := by
  refine (intervalIntegrable_const (c := V)).mono_fun ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact ((Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
      measurable_const).const_mul V).aestronglyMeasurable
  · simp only [Real.norm_eq_abs, abs_squareWave, le_refl]

/-- The square wave is in phase with `cos(ωt)`: its cosine coefficient is `4V/π`. -/
@[tmio T, powerlib_foundation] theorem squareWave_cosCoeff {T : ℝ} (hT : 0 < T) (V : ℝ) :
    cosCoeff (squareWave V T) T = 4 * V / π := by
  have h : ∀ t, squareWave V T t * cos (2 * π / T * t) = V * |cos (2 * π / T * t - 0)| := by
    intro t
    rw [sub_zero, squareWave]
    split_ifs with hc
    · rw [abs_of_nonneg hc]; ring
    · rw [abs_of_neg (not_le.mp hc)]; ring
  rw [cosCoeff]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_period hT]
  field_simp
  ring

/-- The square wave has no sine component: it is symmetric about the middle of the period
(`harmonicSin_eq_zero_of_symm` at `n = 1`). -/
@[tmio T, powerlib_foundation] theorem squareWave_sinCoeff (V T : ℝ) :
    sinCoeff (squareWave V T) T = 0 := by
  rw [← harmonicSin_one]
  exact harmonicSin_eq_zero_of_symm (fun t => by simp only [squareWave, cos_two_pi_div_mul_sub]) 1

/-- The square wave attains the `4/π` law: its fundamental amplitude is `4|V|/π`. -/
@[tmio T, powerlib_foundation] theorem squareWave_fundamental {T : ℝ} (hT : 0 < T) (V : ℝ) :
    √(cosCoeff (squareWave V T) T ^ 2 + sinCoeff (squareWave V T) T ^ 2) = 4 * |V| / π := by
  rw [squareWave_cosCoeff hT, squareWave_sinCoeff, zero_pow two_ne_zero, add_zero,
    sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- `4V/π` is the greatest fundamental amplitude of a signal bounded by `V` on a period. -/
@[tmio T, powerlib_foundation] theorem isGreatest_fundamental {T V : ℝ} (hT : 0 < T)
    (hV : 0 ≤ V) :
    IsGreatest {r | ∃ v : ℝ → ℝ, IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Icc 0 T, |v t| ≤ V) ∧ r = √(cosCoeff v T ^ 2 + sinCoeff v T ^ 2)} (4 * V / π) := by
  refine ⟨⟨squareWave V T, intervalIntegrable_squareWave V T 0 T,
    fun t _ => (abs_squareWave V T t).trans_le (abs_of_nonneg hV).le, ?_⟩, ?_⟩
  · rw [squareWave_fundamental hT, abs_of_nonneg hV]
  · rintro r ⟨v, hv, hb, rfl⟩
    exact fundamental_le hT hv hb

end powerlib.SpecialFunctions
