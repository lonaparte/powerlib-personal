import theorem.Periodic.MeanTrace
import theorem.Periodic.CombinationFrequencies
import theorem.ParametricResonance.SubharmonicContent
import theorem.Periodic.LTI
import theorem.LTI.HarmonicTransfer
import theorem.Stochastic.Cyclostationary

/-! # Frequency locking: the pump-frequency signature of a parametric oscillation

The spectral rules of `theorem/ParametricResonance/Signature.lean` and
`theorem/PowerSystem/ForcedOscillation/HalfFrequencyRule.lean` read the pump period `T` as known.
When `Ω = 2π/T` is only estimated, or varies between experiments, the decisive signature is
whether the response frequency FOLLOWS the pump. This module proves the three facts behind that
test.

* Locking. In the principal tongue `tr M < −(1 + det M)` of a two-state system the unstable
  multiplier is real and negative, `r < −1`; the growing mode with its envelope removed is
  `T`-antiperiodic, so its frequencies are exactly `(k + ½)Ω` — for every pump period in the
  tongue, with no detuning. When `det M ≤ 1`, every solution with the envelope removed converges
  to a multiple of this locked mode (zero only on the eigenline of the other multiplier), and its
  window content off the locked frequencies decays.
* Natural modes do not lock. A mode of a constant-coefficient system has one line `Im κ` that is
  the same for every window period `T`. An LTI plant `ẋ = A x + B u` driven by a `T`-periodic
  input produces a half-integer line `(k + ½)Ω` only when `j(k + ½)Ω` is an eigenvalue of `A`, so
  only for finitely many pump periods in any bounded range — whatever its damping.
* Complex multipliers do not lock either, and pair up. A Floquet signal with a non-real
  multiplier `u = e^{iθ}` has no line on the locked lattice `(Ω/2)ℤ`; its lines lie on
  `±θ/T + Ωℤ`, and two lines `ν₁`, `ν₂` of one mode with `ν₁ − ν₂ ∉ Ωℤ` satisfy
  `ν₁ + ν₂ ∈ Ωℤ` exactly (the pair relation of a combination resonance), which estimates `Ω` from
  the response alone.

Scope.
* `ẋ = A(t) x` with `A` continuous and `T`-periodic, `T > 0`; the locking statements for two
  states (`Fin 2`), the line statements on any finite state space `X`; the LTI statement for
  `ẋ = A x + B u` on `ℝⁿ` with continuous `T`-periodic `u` and a solution closing over `[0, 2T]`.
* Fourier coefficients over a window `[s, s + 2T]` are `SpecialFunctions.PeriodicWaves.coeff`
  with the window `2T` (index `m` at the frequency `mΩ/2`: even `m` at `kΩ`, odd `m` at
  `(k + ½)Ω`); long-window mean content is `Periodic.Combination.windowMean`; a signal "has a line
  at `ν`" when its long-window mean content at `ν` does not tend to `0`.
* Generic mathematics; no model family, no measured record. Engineering use:
  `theorem/PowerSystem/ForcedOscillation/PumpFrequencyTolerance.lean`.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.4–§3.5 (harmonic content
of the steady state, the half-frequency signature) and the ENTSO-E/WindEurope Technical Group on
Forced Oscillations Report (2 July 2026) (oscillations that follow an operating-point periodicity);
frequency locking of subharmonic parametric resonance (Nayfeh–Mook, *Nonlinear Oscillations*,
1979, §5.2–§5.4; Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*, Ch. II: the multipliers of the tongues); the real-mode window statements of
`theorem/Periodic/MeanTrace.lean` (`real_mode_coeff`, `real_mode_envelope`), the long-window means
of `theorem/Periodic/CombinationFrequencies.lean` and the harmonic balance of
`theorem/LTI/HarmonicTransfer.lean`.

Corrections and sharpenings.
* "Outside the tongue the frequency `θ/T + Ωℤ` varies with `Ω`" is not a theorem in general
  (`θ(Ω)` may be constant on an interval for special coefficient families). The provable form is
  `unlocked_of_im_ne_zero`: a non-real multiplier puts no line on the locked lattice `(Ω/2)ℤ`.
* The locking test needs no damping hypothesis on the LTI side: `lti_halfLine_periods_finite`
  excludes any constant-coefficient plant (damped or not) whose half-integer line follows the
  pump over infinitely many pump periods; `D ≠ 0` is needed only by the single-experiment rule
  (see `PumpFrequencyTolerance`).
* The pair relation `ν₁ + ν₂ ∈ Ωℤ` needs `ν₁ − ν₂ ∉ Ωℤ`: two lines of one Floquet mode may also
  differ by a multiple of `Ω` (both images of `θ/T`), and then their sum is unconstrained.

Results.
* `mul_trace_pos` — a real eigenvalue `r` of a real `2 × 2` matrix with `det > 0` has
  `r · tr > 0`.
* `exists_neg_real_eig_of_tongue` — `det P > 0`, `tr P < −(1 + det P)`: a real eigenvalue
  `r < −1` with a real eigenvector.
* `locked_of_floquet_step` — a signal with `y(t + T) = r y(t)`, `r < 0`, `y(0) ≠ 0`, normalized
  by `e^{(ln |r|/T) t}`, has over every window `[s, s + 2T]` no content at `kΩ` and nonzero
  content at some `(k + ½)Ω`.
* `principal_tongue_locked` — in the principal tongue there is `r < −1` with a real mode whose
  normalized form has, over every window `[s, s + 2T]`, no content at `kΩ` and nonzero content
  at some `(k + ½)Ω`.
* `solution_locks` — for `det M ≤ 1` and a real multiplier `|r| > 1`, every solution, normalized
  by `e^{(ln |r|/T) t}`, converges to the locked mode `Φ(t, 0) a`, `M a = r a`; its window
  coefficients at the unlocked frequencies tend to `0`.
* `tendsto_windowMean_tone` — the long-window mean of `c e^{iβt}` tends to `c` at `ν = β` and to
  `0` elsewhere, for every `T`.
* `natural_mode_line` — a constant-coefficient mode `e^{κt} v` has the single line `Im κ`,
  independent of the pump period.
* `lti_halfLine_periods_finite` — the pump periods in `(0, b]` at which an LTI plant with a
  periodic input shows a half-integer line form a finite set.
* `line_of_re` — the lines of `Re f`, `f(t + T) = u f(t)`, `|u| = 1`, satisfy `e^{iνT} ∈ {u, ū}`.
* `unlocked_of_im_ne_zero` — `Im u ≠ 0`: no line at `mπ/T`.
* `cyclicMean_nat_mul_eq_windowMean` — over whole periods the cyclic mean
  `Stochastic.Cyclo.cyclicMean` is the window mean `windowMean`.
* `periodic_line` — every line of a continuous `T`-periodic real signal lies on `Ωℤ` (the input
  record's lines are harmonics `KΩ`).
* `pair_sum` — two lines of two signals with the same multiplier, `ν₁ − ν₂ ∉ Ωℤ`, satisfy
  `ν₁ + ν₂ ∈ Ωℤ`.
* `complex_mode_lines` — `pair_sum` and `unlocked_of_im_ne_zero` for the components of a complex
  Floquet mode `Φ(t, 0) v`, `M v = μ v`, normalized by `e^{(ln |μ|/T) t}`.
-/

noncomputable section
namespace powerlib.ParametricResonance.FrequencyLocking

open Set Matrix Function Filter Topology Complex
open scoped Matrix.Norms.Operator
open powerlib.Periodic
open powerlib.Periodic.Combination (windowMean tendsto_windowMean_zero)
open powerlib.SpecialFunctions.PeriodicWaves (coeff)

/-! ## The principal tongue: a real negative multiplier, an exactly half-integer mode -/

section Tongue

variable {X : Type*} [Fintype X] [DecidableEq X] {T : ℝ}

/-- **The real multiplier of a tongue has the sign of the trace.** For a real `2 × 2` matrix
with `det > 0` (every monodromy matrix: `det M = e^{∫ tr A}`), a real multiplier `r` satisfies
`r · tr > 0` (`r² − tr r + det = 0`): in the principal tongue `tr M < −(1 + det M)` the unstable
multiplier is negative, in the harmonic tongue `tr M > 1 + det M` positive. -/
@[tmio T, powerlib_foundation] theorem mul_trace_pos {P : Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : 0 < P.det) {r : ℝ} (hr : (r : ℂ) ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ))) :
    0 < r * P.trace := by
  have h := congrArg Complex.re (mem_spectrum_iff_root.mp hr)
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h
  nlinarith [mul_self_nonneg r]

/-- **The principal tongue has a real multiplier below `−1` with a real eigenvector.** A real
`2 × 2` matrix with `det P > 0` and `tr P < −(1 + det P)` has a real eigenvalue `r < −1`
(`mul_trace_pos`: negative) and a real eigenvector `w ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem exists_neg_real_eig_of_tongue
    {P : Matrix (Fin 2) (Fin 2) ℝ} (h0 : 0 < P.det) (htr : P.trace < -(1 + P.det)) :
    ∃ r : ℝ, r < -1 ∧ (r : ℂ) ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)) ∧
      ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ P *ᵥ w = r • w := by
  have hlt : 1 + P.det < |P.trace| := by
    rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨r, hr, hr1⟩ := exists_real_eig_of_lt hlt
  have hsign := mul_trace_pos h0 hr
  have hrneg : r < 0 := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨w, hw0, hw⟩ := exists_real_eigvec hr
  exact ⟨r, by rw [abs_of_neg hrneg] at hr1; linarith, hr, w, hw0, hw⟩

/-- **A Floquet signal with a negative multiplier is locked.** If `y` is continuous on `[0, ∞)`,
`y(t + T) = r y(t)` for `t ≥ 0` with `r < 0`, and `y(0) ≠ 0`, then over every window
`[s, s + 2T]`, `s ≥ 0`, the normalized signal `p_i(t) = e^{−(ln |r|/T)(s + t)} y_i(s + t)` has no
coefficient at the integer multiples `kΩ` in any component and a nonzero coefficient at some
half-integer frequency `(k + ½)Ω` in some component. -/
@[tmio T, powerlib_foundation] theorem locked_of_floquet_step {Y : Type*} {y : ℝ → Y → ℝ}
    (hT : 0 < T) (hcont : ContinuousOn y (Ici 0)) {r : ℝ} (hrneg : r < 0)
    (hstep : ∀ t, 0 ≤ t → y (t + T) = r • y t) (hy0 : y 0 ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (∀ (i : Y) (k : ℤ), coeff (mul_pos two_pos hT)
        (fun t => Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) (2 * k) = 0) ∧
      ∃ (i : Y) (k : ℤ), coeff (mul_pos two_pos hT)
        (fun t => Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) (2 * k + 1) ≠ 0 := by
  have habs : 0 < |r| := abs_pos.mpr hrneg.ne
  have hpow : ∀ n : ℕ, y (n * T) = r ^ n • y 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * T = n * T + T by push_cast; ring,
        hstep _ (mul_nonneg (Nat.cast_nonneg n) hT.le), ih, smul_smul, pow_succ, mul_comm]
  -- the normalized component signals
  have hg : ∀ i : Y, ContinuousOn
      (fun t => Real.exp (-(Real.log |r| / T * (s + t))) * y (s + t) i) (Ici 0) := by
    intro i
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine (continuous_apply i).comp_continuousOn (hcont.comp
      (continuous_const.add continuous_id).continuousOn fun t ht => ?_)
    exact show (0 : ℝ) ≤ s + t from add_nonneg hs ht
  have hanti : ∀ i : Y, ∀ t, 0 ≤ t →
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
  obtain ⟨i, hi⟩ : ∃ i, y 0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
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
  rw [show s + (⌈s / T⌉₊ * T - s) = ⌈s / T⌉₊ * T by ring, hpow, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (pow_ne_zero _ (by linarith)) hi)

variable {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

/-- **Frequency locking in the principal tongue.** For a two-state system `ẋ = A(t) x`
(continuous `T`-periodic `A`) whose monodromy matrix lies in the principal tongue,
`tr M < −(1 + det M)`, there is a real multiplier `r < −1` with a real eigenvector `w ≠ 0`, and
the growing mode with its envelope removed, `p(t) = e^{−(ln |r|/T) t} Φ(t, 0) w`, has over every
window `[s, s + 2T]`, `s ≥ 0`, no coefficient at the integer multiples `kΩ` in any component and
a nonzero coefficient at some half-integer frequency `(k + ½)Ω` in some component. Its
frequencies are exactly `(k + ½)Ω`, for every pump period `T` in the tongue: no detuning. -/
@[tmio T, powerlib_foundation] theorem principal_tongue_locked (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T)
    (htr : (monodromy A T 0).trace < -(1 + (monodromy A T 0).det)) :
    ∃ r : ℝ, r < -1 ∧ (r : ℂ) ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) ∧
      ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ monodromy A T 0 *ᵥ w = r • w ∧ ∀ s, 0 ≤ s →
        (∀ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT) (fun t =>
          Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ w) i)
            (2 * k) = 0) ∧
        ∃ (i : Fin 2) (k : ℤ), coeff (mul_pos two_pos hT) (fun t =>
          Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ w) i)
            (2 * k + 1) ≠ 0 := by
  have h0 : 0 < (monodromy A T 0).det := by rw [det_monodromy hA hP 0]; exact Real.exp_pos _
  obtain ⟨r, hr', hr, w, hw0, hw⟩ := exists_neg_real_eig_of_tongue h0 htr
  have hΦ : Continuous fun t => transition A t 0 :=
    continuous_iff_continuousAt.2 fun t => (Dynamics.stm_hasDerivAt hA t 0).continuousAt
  refine ⟨r, hr', hr, w, hw0, hw, fun s hs => locked_of_floquet_step
    (y := fun t => transition A t 0 *ᵥ w) hT (hΦ.matrix_mulVec continuous_const).continuousOn
    (by linarith) (fun t _ => real_mode_add_period hA hP hT hw t) ?_ hs⟩
  simpa [LinearSystems.stateTransitionMatrix_self] using hw0

end Tongue

/-! ## Every growing solution locks -/

section Locks

variable {T : ℝ}

/-- **A decaying Floquet signal.** A signal continuous on `[0, T]` with `g(t + T) = q g(t)` for
`t ≥ 0` satisfies `|g(t)| ≤ C |q|^{⌊t/T⌋}` for `t ≥ 0`, `C` a bound of `|g|` on `[0, T]`. -/
@[tmio T, powerlib_foundation] private theorem abs_le_pow_floor_of_floquet {g : ℝ → ℝ} {q : ℝ}
    (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) (hgq : ∀ t, 0 ≤ t → g (t + T) = q * g t) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → |g t| ≤ C * |q| ^ ⌊t / T⌋₊ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hpow : ∀ (n : ℕ) (τ : ℝ), 0 ≤ τ → g (τ + n * T) = q ^ n * g τ := by
    intro n
    induction n with
    | zero => intro τ _; simp
    | succ n ih =>
      intro τ hτ
      rw [show τ + ((n + 1 : ℕ) : ℝ) * T = (τ + n * T) + T by push_cast; ring,
        hgq _ (by positivity), ih τ hτ, pow_succ]
      ring
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have h1 : (⌊t / T⌋₊ : ℝ) * T ≤ t := by
    have := Nat.floor_le (div_nonneg ht hT.le)
    rwa [le_div_iff₀ hT] at this
  have h2 : t < ((⌊t / T⌋₊ : ℝ) + 1) * T := by
    have := Nat.lt_floor_add_one (t / T)
    rwa [div_lt_iff₀ hT] at this
  have hτ : t - ⌊t / T⌋₊ * T ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have he := hpow ⌊t / T⌋₊ (t - ⌊t / T⌋₊ * T) hτ.1
  rw [sub_add_cancel] at he
  have hb0 : |g (t - ⌊t / T⌋₊ * T)| ≤ C := by simpa [Real.norm_eq_abs] using hC _ hτ
  have hb : |g (t - ⌊t / T⌋₊ * T)| ≤ max C 0 := hb0.trans (le_max_left _ _)
  rw [he, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg q) _)

/-- `C |q|^{⌊t/T⌋} → 0` for `|q| < 1`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_pow_floor {q : ℝ} (hT : 0 < T) (hq : |q| < 1)
    (C : ℝ) : Tendsto (fun t : ℝ => C * |q| ^ ⌊t / T⌋₊) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq).comp
    (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))
  simpa using h.const_mul C

variable {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

/-- **Every solution locks to the growing mode.** For a two-state system `ẋ = A(t) x`
(continuous `T`-periodic `A`) with `det M ≤ 1` and a real multiplier `r`, `|r| > 1`, every
solution `x(t) = Φ(t, 0) x₀` splits as `x₀ = a + b` with `M a = r a` (`a = 0` iff `x₀` lies on the
eigenline of the other multiplier `det M / r`). With the envelope `e^{(ln |r|/T) t}` removed, the
solution converges to the locked mode `Φ(t, 0) a`, and its window coefficients over
`[s, s + 2T]` at the half-integer frequencies (`r > 0`, odd `m`) or at the integer multiples
(`r < 0`, even `m`) tend to `0` as `s → ∞`: every growing response carries exactly the locked
frequencies, `kΩ` or `(k + ½)Ω`, up to a remainder decaying like `(det M / r²)^{t/T}`. -/
@[tmio T, powerlib_foundation] theorem solution_locks (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) (hdet : (monodromy A T 0).det ≤ 1) {r : ℝ} (hr1 : 1 < |r|)
    (hr : (r : ℂ) ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ))) (x₀ : Fin 2 → ℝ) :
    ∃ a : Fin 2 → ℝ, monodromy A T 0 *ᵥ a = r • a ∧
      (a = 0 ↔ monodromy A T 0 *ᵥ x₀ = ((monodromy A T 0).det / r) • x₀) ∧
      ∀ i : Fin 2,
        Tendsto (fun t => Real.exp (-(Real.log |r| / T * t)) *
          ((transition A t 0 *ᵥ x₀) i - (transition A t 0 *ᵥ a) i)) atTop (𝓝 0) ∧
        ∀ m : ℤ,
          (0 < r → Odd m → Tendsto (fun s => coeff (mul_pos two_pos hT) (fun t =>
            Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ x₀) i) m)
              atTop (𝓝 0)) ∧
          (r < 0 → Even m → Tendsto (fun s => coeff (mul_pos two_pos hT) (fun t =>
            Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ x₀) i) m)
              atTop (𝓝 0)) := by
  set M := monodromy A T 0 with hMdef
  set d := M.det with hd
  have h0 : 0 < d := by rw [hd, hMdef, det_monodromy hA hP 0]; exact Real.exp_pos _
  have hrabs : 0 < |r| := by linarith
  have hr0 : r ≠ 0 := abs_pos.mp hrabs
  set r₂ := d / r with hr₂
  -- the root equation: `tr M = r + r₂`, `det M = r r₂`
  have hroot : r * r - M.trace * r + d = 0 := by
    have h := congrArg Complex.re (mem_spectrum_iff_root.mp hr)
    simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h
    linarith
  have htr : M.trace = r + r₂ := by
    rw [hr₂]; field_simp; linarith
  have hdr : d = r * r₂ := by rw [hr₂]; field_simp
  -- `|r₂| < |r|`
  set q : ℝ := r₂ / |r| with hqdef
  have hq : |q| < 1 := by
    rw [abs_div, abs_abs, div_lt_one hrabs, hr₂, abs_div, abs_of_pos h0, div_lt_iff₀ hrabs]
    nlinarith
  have hne : r - r₂ ≠ 0 := by
    intro h
    have : r = r₂ := by linarith
    rw [hqdef, ← this, abs_div, abs_abs, div_self hrabs.ne'] at hq
    exact lt_irrefl _ hq
  -- Cayley–Hamilton for `2 × 2`
  have hCH : ∀ v : Fin 2 → ℝ, M *ᵥ (M *ᵥ v) = M.trace • (M *ᵥ v) - d • v := by
    intro v
    ext i
    fin_cases i <;>
      simp [hd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two,
        Matrix.det_fin_two] <;> ring
  set a : Fin 2 → ℝ := (r - r₂)⁻¹ • (M *ᵥ x₀ - r₂ • x₀) with ha
  have hMa : M *ᵥ a = r • a := by
    have h := hCH x₀
    ext i
    have hi := congrFun h i
    simp only [ha, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] at hi ⊢
    rw [hi, htr, hdr]
    ring
  set b : Fin 2 → ℝ := x₀ - a with hb
  have hMb : M *ᵥ b = r₂ • b := by
    ext i
    have hai := congrFun hMa i
    simp only [hb, ha, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] at hai ⊢
    rw [hai]
    field_simp
    ring
  refine ⟨a, hMa, ?_, fun i => ?_⟩
  · rw [ha, smul_eq_zero, sub_eq_zero]
    simp [inv_eq_zero, hne]
  -- the remainder `g(t) = e^{−λt} (Φ(t, 0) b)_i` is a Floquet signal with `|q| < 1`
  have hΦ : Continuous fun t => transition A t 0 :=
    continuous_iff_continuousAt.2 fun t => (Dynamics.stm_hasDerivAt hA t 0).continuousAt
  set g : ℝ → ℝ := fun t => Real.exp (-(Real.log |r| / T * t)) *
    ((transition A t 0 *ᵥ x₀) i - (transition A t 0 *ᵥ a) i) with hg
  have hgb : ∀ t, g t = Real.exp (-(Real.log |r| / T * t)) * (transition A t 0 *ᵥ b) i := by
    intro t
    simp only [hg, hb, Matrix.mulVec_sub, Pi.sub_apply]
  have hgc : Continuous g := by
    have h1 : Continuous fun t => (transition A t 0 *ᵥ x₀) i :=
      (continuous_apply i).comp (hΦ.matrix_mulVec continuous_const)
    have h2 : Continuous fun t => (transition A t 0 *ᵥ a) i :=
      (continuous_apply i).comp (hΦ.matrix_mulVec continuous_const)
    exact (by fun_prop : Continuous fun t => Real.exp (-(Real.log |r| / T * t))).mul (h1.sub h2)
  have hgq : ∀ t, 0 ≤ t → g (t + T) = q * g t := by
    intro t _
    rw [hgb, hgb, real_mode_add_period hA hP hT hMb t, Pi.smul_apply, smul_eq_mul]
    have e : Real.exp (-(Real.log |r| / T * (t + T))) =
        Real.exp (-(Real.log |r| / T * t)) / |r| := by
      rw [show -(Real.log |r| / T * (t + T)) = -(Real.log |r| / T * t) + -Real.log |r| by
        field_simp; ring, Real.exp_add, Real.exp_neg (Real.log |r|), Real.exp_log hrabs]
      ring
    rw [e, hqdef]
    field_simp
  obtain ⟨C, hC0, hC⟩ := abs_le_pow_floor_of_floquet hT hgc.continuousOn hgq
  have hlim := tendsto_pow_floor hT hq C
  refine ⟨squeeze_zero_norm' (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) hlim, fun m => ?_⟩
  · rw [Real.norm_eq_abs]; exact hC t ht
  -- the window coefficients: the locked part contributes nothing, the remainder decays
  have hbound : ∀ s, 0 ≤ s → ∀ t ∈ Icc (0 : ℝ) (2 * T), |g (s + t)| ≤ C * |q| ^ ⌊s / T⌋₊ := by
    intro s hs t ht
    refine (hC (s + t) (by linarith [ht.1])).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hq.le
      (Nat.floor_le_floor ?_)) hC0
    exact div_le_div_of_nonneg_right (by linarith [ht.1]) hT.le
  have key : ∀ s, 0 ≤ s → ∀ m : ℤ, coeff (mul_pos two_pos hT) (fun t =>
      Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ a) i) m = 0 →
      ‖coeff (mul_pos two_pos hT) (fun t =>
        Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ x₀) i) m‖ ≤
        C * |q| ^ ⌊s / T⌋₊ := by
    intro s hs m h0m
    have hsplit : (fun t => Real.exp (-(Real.log |r| / T * (s + t))) *
        (transition A (s + t) 0 *ᵥ x₀) i) = fun t =>
          Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ a) i +
            g (s + t) := by
      funext t
      simp only [hg]
      ring
    have hc1 : Continuous fun t =>
        Real.exp (-(Real.log |r| / T * (s + t))) * (transition A (s + t) 0 *ᵥ a) i :=
      (by fun_prop : Continuous fun t => Real.exp (-(Real.log |r| / T * (s + t)))).mul
        ((continuous_apply i).comp
          ((hΦ.comp (continuous_const.add continuous_id)).matrix_mulVec continuous_const))
    have hc2 : Continuous fun t => g (s + t) := hgc.comp (continuous_const.add continuous_id)
    rw [hsplit, LTI.HarmonicTransfer.coeff_add _ hc1 hc2, h0m, zero_add]
    exact Signature.norm_coeff_le _ (hbound s hs) m
  have hlim' : Tendsto (fun s : ℝ => C * |q| ^ ⌊s / T⌋₊) atTop (𝓝 0) := hlim
  refine ⟨fun hpos hm => ?_, fun hneg hm => ?_⟩
  · exact squeeze_zero_norm' (eventually_atTop.2 ⟨0, fun s hs =>
      key s hs m ((real_mode_coeff hA hP hT hr0 hMa hs i).1 hpos hm)⟩) hlim'
  · exact squeeze_zero_norm' (eventually_atTop.2 ⟨0, fun s hs =>
      key s hs m ((real_mode_coeff hA hP hT hr0 hMa hs i).2 hneg hm)⟩) hlim'

end Locks

/-! ## Natural modes keep their frequency -/

section Natural

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The long-window mean content of a pure tone `c e^{iβt}`: `c` at `ν = β`, `0` elsewhere, for
every period `T` of the windows. -/
@[tmio T, powerlib_foundation] theorem tendsto_windowMean_tone {T : ℝ} (hT : 0 < T) (β : ℝ)
    (c : ℂ) (ν : ℝ) :
    Tendsto (windowMean T (fun t => cexp (β * t * I) * c) ν) atTop
      (𝓝 (if ν = β then c else 0)) := by
  by_cases hν : ν = β
  · subst hν
    rw [show (if ν = ν then c else 0) = c by simp]
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hpt : ∀ x : ℝ, cexp (-(ν * I) * x) * (cexp (ν * x * I) * c) = c := by
      intro x
      rw [← mul_assoc, ← Complex.exp_add, show -(ν * I) * x + ν * x * I = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [windowMean, intervalIntegral.integral_congr (fun x _ => hpt x),
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  · rw [show (if ν = β then c else 0) = 0 by simp [hν]]
    set ω : ℝ := β - ν with hω
    have hω0 : ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hν)
    have hc0 : (ω * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hω0) I_ne_zero
    have hbound : ∀ n : ℕ, ‖windowMean T (fun t => cexp (β * t * I) * c) ν n‖ ≤
        2 * ‖c‖ / (|ω| * T) / n := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [windowMean]
      have hnT : (0 : ℝ) < n * T := mul_pos (Nat.cast_pos.mpr hn) hT
      have hpt : ∀ x : ℝ, cexp (-(ν * I) * x) * (cexp (β * x * I) * c) =
          c * cexp ((ω * I : ℂ) * x) := by
        intro x
        rw [mul_comm c, ← mul_assoc, ← Complex.exp_add, hω]
        congr 2
        push_cast
        ring
      rw [windowMean, intervalIntegral.integral_congr (fun x _ => hpt x),
        intervalIntegral.integral_const_mul, integral_exp_mul_complex hc0]
      have h1 : ‖(1 / (n * T) : ℂ)‖ = 1 / (n * T) := by
        rw [norm_div, norm_one]
        congr 1
        rw [show ((n : ℂ) * T) = ((n * T : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hnT]
      have h2 : ‖cexp ((ω * I : ℂ) * ((n * T : ℝ) : ℂ)) - cexp ((ω * I : ℂ) * ((0 : ℝ) : ℂ))‖ ≤
          2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
        norm_num
      have h3 : ‖(ω * I : ℂ)‖ = |ω| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, h1, norm_mul, norm_div, h3]
      have hω' : 0 < |ω| := abs_pos.mpr hω0
      push_cast at h2 ⊢
      calc 1 / (n * T) * (‖c‖ * (‖cexp (ω * I * (n * T)) - cexp (ω * I * 0)‖ / |ω|))
          ≤ 1 / (n * T) * (‖c‖ * (2 / |ω|)) := by gcongr
        _ = 2 * ‖c‖ / (|ω| * T) / n := by field_simp
    exact squeeze_zero_norm hbound (tendsto_const_div_atTop_nhds_zero_nat _)

/-- **A natural mode keeps its frequency.** For a constant state matrix `A` and a complex
eigenpair `A v = κ v`, the natural mode `z(t) = Φ(t, 0) v = e^{κt} v` is a Floquet mode for
every period `T` (multiplier `e^{κT}`), and with its envelope `e^{(Re κ) t}` removed its
long-window mean content over `n` periods of any `T` tends to `v_i` at `ν = Im κ` and to `0` at
every other frequency: its only line is `Im κ`, independent of the pump period. -/
@[tmio T, powerlib_foundation] theorem natural_mode_line (A : Matrix X X ℝ) {κ : ℂ}
    {v : X → ℂ} (hv : A.map (algebraMap ℝ ℂ) *ᵥ v = κ • v) {T : ℝ} (hT : 0 < T) (i : X)
    (ν : ℝ) :
    Tendsto (windowMean T (fun t => (Real.exp (-(κ.re * t)) : ℂ) *
        ((transition (fun _ => A) t 0).map (algebraMap ℝ ℂ) *ᵥ v) i) ν) atTop
      (𝓝 (if ν = κ.im then v i else 0)) := by
  have heq : ∀ n : ℕ, windowMean T (fun t => (Real.exp (-(κ.re * t)) : ℂ) *
      ((transition (fun _ => A) t 0).map (algebraMap ℝ ℂ) *ᵥ v) i) ν n =
      windowMean T (fun t => cexp (κ.im * t * I) * v i) ν n := by
    intro n
    rw [windowMean, windowMean]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx0 : 0 ≤ x := by
      rw [uIcc_of_le (by positivity)] at hx
      exact hx.1
    have hmono := monodromy_const_mulVec_eigen A hx0 0 hv
    rw [monodromy, zero_add] at hmono
    have e : ((Real.exp (-(κ.re * x)) : ℝ) : ℂ) * cexp (κ * x) = cexp (κ.im * x * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      nth_rewrite 2 [← Complex.re_add_im κ]
      push_cast
      ring
    rw [hmono, Pi.smul_apply, smul_eq_mul, ← mul_assoc (((Real.exp (-(κ.re * x))) : ℝ) : ℂ), e]
  rw [show windowMean T (fun t => (Real.exp (-(κ.re * t)) : ℂ) *
      ((transition (fun _ => A) t 0).map (algebraMap ℝ ℂ) *ᵥ v) i) ν =
      windowMean T (fun t => cexp (κ.im * t * I) * v i) ν from funext heq]
  exact tendsto_windowMean_tone hT κ.im (v i) ν

/-- **The locking test for linear time-invariant plants.** For `ẋ = A x + B u` (constant `A`,
`B`), the pump periods `T ∈ (0, b]` at which some `T`-periodic continuous input yields a solution
closing over `[0, 2T]` with a nonzero coefficient at a half-integer frequency `(k + ½)Ω`,
`Ω = 2π/T`, form a finite set: harmonic balance (`LTI.HarmonicTransfer`) forces
`j(k + ½)Ω` to be an eigenvalue of `A`, so `T = (2k + 1)π / Im λ` for one of the finitely many
eigenvalues `λ` and finitely many `k`. A response line that follows `Ω/2` (or `(k + ½)Ω`) while the
pump period ranges over an infinite set is therefore not produced by any LTI plant, whatever its
damping. -/
@[tmio T, powerlib_foundation] theorem lti_halfLine_periods_finite {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (b : ℝ) :
    {T : ℝ | T ∈ Ioc 0 b ∧ ∃ hT : 0 < T, ∃ (u : ℝ → Fin p → ℝ) (x : ℝ → Fin n → ℝ),
      Continuous u ∧ Periodic u T ∧ (∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
      x (2 * T) = x 0 ∧ ∃ (i : Fin n) (k : ℤ),
        coeff (mul_pos two_pos hT) (fun t => x t i) (2 * k + 1) ≠ 0}.Finite := by
  set R := (Linear.complexify A).charpoly.roots.toFinset
  set N : ℂ → ℕ := fun s => ⌈b * |s.im| / Real.pi⌉₊
  refine Set.Finite.subset (Set.Finite.biUnion (s := (R : Set ℂ)) R.finite_toSet
    fun s _ => (Set.finite_Icc (-(N s : ℤ)) (N s)).image
      fun k : ℤ => (2 * k + 1) * Real.pi / s.im) ?_
  rintro T ⟨⟨hT0, hTb⟩, hT, u, x, hu, huT, hx, hper, i, k, hk⟩
  have hL : (0 : ℝ) < 2 * T := mul_pos two_pos hT
  set m : ℤ := 2 * k + 1 with hm
  have hodd : Odd m := ⟨k, rfl⟩
  have hbal := LTI.HarmonicTransfer.characteristicMatrix_mulVec_coeffVec hL hu hx hper m
  have hu0 : LTI.HarmonicTransfer.coeffVec hL u m = 0 := by
    funext j
    have hj : Continuous fun t => u t j := (continuous_apply j).comp hu
    exact Signature.coeff_eq_zero_of_periodic hT hj.continuousOn
      (fun t _ => by rw [huT t]) hodd
  rw [hu0, Matrix.mulVec_zero] at hbal
  set s : ℂ := (m : ℂ) * ((2 * Real.pi / (2 * T) : ℝ) : ℂ) * I with hs
  have hdet : (Linear.characteristicMatrix A s).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, fun h => hk ?_, hbal⟩
    have := congrFun h i
    simpa [LTI.HarmonicTransfer.coeffVec] using this
  have hroot : s ∈ R := by
    rw [Linear.det_characteristicMatrix_eq_eval] at hdet
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero).mpr hdet)
  have hsim : s.im = m * Real.pi / T := by
    rw [hs, show (m : ℂ) * ((2 * Real.pi / (2 * T) : ℝ) : ℂ) * I =
      ((m * (2 * Real.pi / (2 * T)) : ℝ) : ℂ) * I by push_cast; ring, Complex.mul_I_im,
      Complex.ofReal_re]
    field_simp
  have hm0 : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have himne : s.im ≠ 0 := by
    rw [hsim]
    exact div_ne_zero (mul_ne_zero hm0 Real.pi_pos.ne') hT.ne'
  refine Set.mem_biUnion (x := s) (Finset.mem_coe.mpr hroot) ⟨k, ?_, ?_⟩
  · -- `|2k + 1| ≤ b |Im s| / π ≤ N`
    have habs : |(m : ℝ)| = T * |s.im| / Real.pi := by
      rw [hsim, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT]
      field_simp
    have hle : |(m : ℝ)| ≤ N s := by
      rw [habs]
      refine le_trans ?_ (Nat.le_ceil _)
      gcongr
    have h1 : ((m : ℤ) : ℝ) ≤ N s := (le_abs_self _).trans hle
    have h2 : -((N s : ℕ) : ℝ) ≤ ((m : ℤ) : ℝ) := by
      have := neg_abs_le ((m : ℤ) : ℝ)
      linarith
    have h1' : m ≤ (N s : ℤ) := by exact_mod_cast h1
    have h2' : -(N s : ℤ) ≤ m := by exact_mod_cast h2
    constructor <;> omega
  · show (2 * (k : ℝ) + 1) * Real.pi / s.im = T
    rw [hsim]
    have : ((m : ℤ) : ℝ) = 2 * (k : ℝ) + 1 := by rw [hm]; push_cast; ring
    rw [← this]
    field_simp

end Natural

/-! ## Complex multipliers: unlocked lines and the pair-sum relation -/

section Pair

variable {T : ℝ}

@[tmio T, powerlib_foundation] private theorem windowMean_re {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hT : 0 ≤ T) (ν : ℝ) (n : ℕ) :
    windowMean T (fun t => ((f t).re : ℂ)) ν n =
      (windowMean T f ν n + windowMean T (fun t => (starRingEnd ℂ) (f t)) ν n) / 2 := by
  have hc : ContinuousOn (fun t => (starRingEnd ℂ) (f t)) (Ici 0) :=
    Complex.continuous_conj.comp_continuousOn hf
  have hsub : uIcc (0 : ℝ) (n * T) ⊆ Ici 0 := by
    rw [uIcc_of_le (by positivity)]
    exact fun x hx => hx.1
  have hi1 : IntervalIntegrable (fun x : ℝ => cexp (-(ν * I) * x) * f x)
      MeasureTheory.volume 0 (n * T) :=
    ((Continuous.continuousOn (by fun_prop)).mul (hf.mono hsub)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => cexp (-(ν * I) * x) * (starRingEnd ℂ) (f x))
      MeasureTheory.volume 0 (n * T) :=
    ((Continuous.continuousOn (by fun_prop)).mul (hc.mono hsub)).intervalIntegrable
  simp only [windowMean]
  rw [intervalIntegral.integral_congr (g := fun x => (cexp (-(ν * I) * x) * f x +
      cexp (-(ν * I) * x) * (starRingEnd ℂ) (f x)) / 2) (fun x _ => by
    simp only
    rw [Complex.re_eq_add_conj]
    ring), intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
  ring

/-- **Lines of a real Floquet signal.** If `f(t + T) = u f(t)` (`t ≥ 0`, `|u| = 1`, `f`
continuous) and the real signal `Re f` has a line at `ν` — its long-window mean content does not
tend to `0` — then `e^{iνT} = u` or `e^{iνT} = ū`: the lines lie on `±θ/T + Ωℤ`, `u = e^{iθ}`,
`Ω = 2π/T`. -/
@[tmio T, powerlib_foundation] theorem line_of_re (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) {u : ℂ} (hu : ‖u‖ = 1)
    (hfu : ∀ t, 0 ≤ t → f (t + T) = u * f t) {ν : ℝ}
    (hν : ¬ Tendsto (windowMean T (fun t => ((f t).re : ℂ)) ν) atTop (𝓝 0)) :
    cexp (ν * T * I) = u ∨ cexp (ν * T * I) = (starRingEnd ℂ) u := by
  by_contra h
  push Not at h
  have hinv : ∀ w : ℂ, cexp (ν * T * I) ≠ w → w * cexp (-(ν * I) * T) ≠ 1 := by
    intro w hw h1
    apply hw
    have e : cexp (-(ν * I) * T) * cexp (ν * T * I) = 1 := by
      rw [← Complex.exp_add, show -(ν * I) * T + ν * T * I = 0 by ring, Complex.exp_zero]
    calc cexp (ν * T * I) = (w * cexp (-(ν * I) * T)) * cexp (ν * T * I) := by rw [h1, one_mul]
      _ = w := by rw [mul_assoc, e, mul_one]
  have h1 := tendsto_windowMean_zero hT hf hu.le hfu (hinv u h.1)
  have hc : ContinuousOn (fun t => (starRingEnd ℂ) (f t)) (Ici 0) :=
    Complex.continuous_conj.comp_continuousOn hf
  have h2 := tendsto_windowMean_zero hT hc (u := (starRingEnd ℂ) u)
    (by rw [Complex.norm_conj]; exact hu.le) (fun t ht => by rw [hfu t ht, map_mul])
    (hinv _ h.2)
  apply hν
  have h3 := (h1.add h2).div_const 2
  simp only [add_zero, zero_div] at h3
  exact h3.congr fun n => (windowMean_re hf hT.le ν n).symm

/-- **No locked line for a non-real multiplier.** If `f(t + T) = u f(t)` with `|u| = 1` and
`Im u ≠ 0`, the long-window mean content of `Re f` vanishes at every point `mΩ/2 = mπ/T` of the
locked lattice: a mode of a non-real multiplier has no line at `kΩ` nor at `(k + ½)Ω`. -/
@[tmio T, powerlib_foundation] theorem unlocked_of_im_ne_zero (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) {u : ℂ} (hu : ‖u‖ = 1) (him : u.im ≠ 0)
    (hfu : ∀ t, 0 ≤ t → f (t + T) = u * f t) (m : ℤ) :
    Tendsto (windowMean T (fun t => ((f t).re : ℂ)) (m * Real.pi / T)) atTop (𝓝 0) := by
  by_contra hν
  have hreal : (cexp (((m * Real.pi / T : ℝ) : ℂ) * T * I)).im = 0 := by
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [show ((m * Real.pi / T : ℝ) : ℂ) * T * I = ((m * Real.pi : ℝ) : ℂ) * I by
      push_cast; field_simp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_int_mul_pi m
  rcases line_of_re hT hf hu hfu hν with h | h
  · rw [h] at hreal; exact him hreal
  · rw [h, Complex.conj_im, neg_eq_zero] at hreal; exact him hreal

@[tmio T, powerlib_foundation] private theorem exists_int_of_exp_eq_one (hT : 0 < T) {σ : ℝ}
    (h : cexp (σ * T * I) = 1) : ∃ n : ℤ, σ = n * (2 * Real.pi / T) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  field_simp
  linarith

/-- **The pair-sum relation.** Let `f(t + T) = u f(t)` and `g(t + T) = u g(t)` (`t ≥ 0`, the same
`|u| = 1`, continuous) — e.g. two components of one envelope-removed complex Floquet mode. If
`Re f` has a line at `ν₁`, `Re g` a line at `ν₂`, and `ν₁ − ν₂ ∉ Ωℤ`, then `ν₁ + ν₂ ∈ Ωℤ` exactly
(`Ω = 2π/T`): the two lines are the images `θ/T + kΩ` and `−θ/T + k'Ω` of the multiplier
`u = e^{iθ}` and its conjugate. -/
@[tmio T, powerlib_foundation] theorem pair_sum (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) {u : ℂ} (hu : ‖u‖ = 1)
    (hfu : ∀ t, 0 ≤ t → f (t + T) = u * f t) (hgu : ∀ t, 0 ≤ t → g (t + T) = u * g t)
    {ν₁ ν₂ : ℝ} (h₁ : ¬ Tendsto (windowMean T (fun t => ((f t).re : ℂ)) ν₁) atTop (𝓝 0))
    (h₂ : ¬ Tendsto (windowMean T (fun t => ((g t).re : ℂ)) ν₂) atTop (𝓝 0))
    (hdiff : ∀ n : ℤ, ν₁ - ν₂ ≠ n * (2 * Real.pi / T)) :
    ∃ n : ℤ, ν₁ + ν₂ = n * (2 * Real.pi / T) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have huc : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hsum : ∀ a b : ℝ, cexp ((a + b : ℝ) * T * I) = cexp (a * T * I) * cexp (b * T * I) := by
    intro a b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdif : ∀ a b : ℝ, cexp ((a - b : ℝ) * T * I) * cexp (b * T * I) = cexp (a * T * I) := by
    intro a b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsame : ∀ w : ℂ, w ≠ 0 → cexp (ν₁ * T * I) = w → cexp (ν₂ * T * I) = w → False := by
    intro w hw e1 e2
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq_one hT (σ := ν₁ - ν₂) (by
      have := hdif ν₁ ν₂
      rw [e1, e2] at this
      exact (mul_eq_right₀ hw).mp this)
    exact hdiff n hn
  have hconj0 : (starRingEnd ℂ) u ≠ 0 := by rwa [map_ne_zero]
  rcases line_of_re hT hf hu hfu h₁ with e1 | e1 <;>
    rcases line_of_re hT hg hu hgu h₂ with e2 | e2
  · exact (hsame u hu0 e1 e2).elim
  · exact exists_int_of_exp_eq_one hT (by rw [hsum, e1, e2, huc])
  · exact exists_int_of_exp_eq_one hT (by rw [hsum, e1, e2, mul_comm, huc])
  · exact (hsame _ hconj0 e1 e2).elim

/-- **Bridge to the cyclic means.** Over whole periods, the cyclic mean of a real signal is its
window mean: `Cyclo.cyclicMean f α (nT) = windowMean T f α n`. -/
@[tmio T, powerlib_foundation] theorem cyclicMean_nat_mul_eq_windowMean (f : ℝ → ℝ) (α : ℝ)
    (n : ℕ) :
    Stochastic.Cyclo.cyclicMean f α (n * T) = windowMean T (fun t => (f t : ℂ)) α n := by
  simp only [Stochastic.Cyclo.cyclicMean, windowMean]
  congr 1
  · push_cast; rw [one_div]
  · congr 1; funext t; congr 2; ring

/-- **The lines of a periodic record lie on `Ωℤ`.** Every line `ν` of a continuous `T`-periodic
real signal (the mechanical-power record, or the forced part of a response) — its long-window
mean content at `ν` does not tend to `0` — is an integer multiple of `Ω = 2π/T`: a line read in
the input record is a harmonic `KΩ`, from which `Ω` is estimated (`Cyclo.tendsto_cyclicMean_off`
along the windows `L = nT`). -/
@[tmio T, powerlib_foundation] theorem periodic_line (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Continuous g) (hgT : Periodic g T) {ν : ℝ}
    (hν : ¬ Tendsto (windowMean T (fun t => (g t : ℂ)) ν) atTop (𝓝 0)) :
    ∃ n : ℤ, ν = n * (2 * Real.pi / T) := by
  by_contra h
  push Not at h
  refine hν ?_
  have hoff := Stochastic.Cyclo.tendsto_cyclicMean_off hT hg hgT (α := ν) fun k => by
    have hk := h k
    rwa [show (k : ℝ) * (2 * Real.pi / T) = 2 * Real.pi * k / T by ring] at hk
  have hL : Tendsto (fun n : ℕ => (n : ℝ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  exact (hoff.comp hL).congr fun n => cyclicMean_nat_mul_eq_windowMean g ν n

variable {X : Type*} [Fintype X] [DecidableEq X] {A : ℝ → Matrix X X ℝ}

/-- **The pair-sum relation of a complex Floquet mode.** For `ẋ = A(t) x` (continuous real
`T`-periodic `A`) and a complex eigenvector `M v = μ v`, `μ ≠ 0`, of the monodromy matrix, the
real solution `x(t) = Re Φ(t, 0) v` with its envelope `e^{(ln |μ|/T) t}` removed has, in any two
components `i`, `j`, lines `ν₁`, `ν₂` with `ν₁ − ν₂ ∉ Ωℤ` only if `ν₁ + ν₂ ∈ Ωℤ`; and if `μ` is
not real, no component has a line on the locked lattice `mΩ/2`. The sum of the two lines of a
combination resonance is a multiple of the pump frequency exactly, for every growth rate. -/
@[tmio T, powerlib_foundation] theorem complex_mode_lines (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {μ : ℂ} (hμ : μ ≠ 0) {v : X → ℂ}
    (hv : (monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    (∀ (i j : X) (ν₁ ν₂ : ℝ),
      ¬ Tendsto (windowMean T (fun t => ((Real.exp (-(Real.log ‖μ‖ / T * t)) *
        (((transition A t 0).map (algebraMap ℝ ℂ) *ᵥ v) i).re : ℝ) : ℂ)) ν₁) atTop (𝓝 0) →
      ¬ Tendsto (windowMean T (fun t => ((Real.exp (-(Real.log ‖μ‖ / T * t)) *
        (((transition A t 0).map (algebraMap ℝ ℂ) *ᵥ v) j).re : ℝ) : ℂ)) ν₂) atTop (𝓝 0) →
      (∀ n : ℤ, ν₁ - ν₂ ≠ n * (2 * Real.pi / T)) → ∃ n : ℤ, ν₁ + ν₂ = n * (2 * Real.pi / T)) ∧
    (μ.im ≠ 0 → ∀ (i : X) (m : ℤ),
      Tendsto (windowMean T (fun t => ((Real.exp (-(Real.log ‖μ‖ / T * t)) *
        (((transition A t 0).map (algebraMap ℝ ℂ) *ᵥ v) i).re : ℝ) : ℂ)) (m * Real.pi / T))
        atTop (𝓝 0)) := by
  have hnorm : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  set u : ℂ := μ / ‖μ‖ with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm.le, div_self hnorm.ne']
  have hΦ : Continuous fun t => (transition A t 0).map (algebraMap ℝ ℂ) :=
    (continuous_iff_continuousAt.2 fun t =>
      (Dynamics.stm_hasDerivAt hA t 0).continuousAt).matrix_map (continuous_algebraMap ℝ ℂ)
  set F : X → ℝ → ℂ := fun i t => (Real.exp (-(Real.log ‖μ‖ / T * t)) : ℂ) *
    ((transition A t 0).map (algebraMap ℝ ℂ) *ᵥ v) i with hF
  have hFc : ∀ i, ContinuousOn (F i) (Ici 0) := fun i =>
    (Continuous.mul (Complex.continuous_ofReal.comp (by fun_prop))
      ((continuous_apply i).comp (hΦ.matrix_mulVec continuous_const))).continuousOn
  have hFu : ∀ i t, 0 ≤ t → F i (t + T) = u * F i t := by
    intro i t ht
    simp only [hF]
    rw [(floquet_mode hA hP hT hv).1 t ht, Pi.smul_apply, smul_eq_mul, hudef]
    have e : Real.exp (-(Real.log ‖μ‖ / T * (t + T))) =
        Real.exp (-(Real.log ‖μ‖ / T * t)) / ‖μ‖ := by
      rw [show -(Real.log ‖μ‖ / T * (t + T)) = -(Real.log ‖μ‖ / T * t) + -Real.log ‖μ‖ by
        field_simp; ring, Real.exp_add, Real.exp_neg (Real.log ‖μ‖), Real.exp_log hnorm]
      ring
    rw [e]
    push_cast
    have : (‖μ‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm.ne'
    field_simp
  have hre : ∀ i t, ((Real.exp (-(Real.log ‖μ‖ / T * t)) *
      (((transition A t 0).map (algebraMap ℝ ℂ) *ᵥ v) i).re : ℝ) : ℂ) = ((F i t).re : ℂ) := by
    intro i t
    simp only [hF, Complex.re_ofReal_mul]
  refine ⟨fun i j ν₁ ν₂ h₁ h₂ hdiff => ?_, fun him i m => ?_⟩
  · simp only [hre] at h₁ h₂
    exact pair_sum hT (hFc i) (hFc j) hu (hFu i) (hFu j) h₁ h₂ hdiff
  · have hui : u.im ≠ 0 := by
      rw [hudef, Complex.div_ofReal_im]
      exact div_ne_zero him hnorm.ne'
    simp only [hre]
    exact unlocked_of_im_ne_zero hT (hFc i) hu hui (hFu i) m

end Pair

end powerlib.ParametricResonance.FrequencyLocking
