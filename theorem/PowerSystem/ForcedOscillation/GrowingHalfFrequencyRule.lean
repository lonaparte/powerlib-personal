import theorem.PowerSystem.ForcedOscillation.SampledHalfFrequencyRule

/-! # Rule P½ for growing records of TR-110's swing model

## Title
A growing half-integer record is parametric: the Floquet rule, its exceptional multiplier, and a
misaligned-window record test with envelope normalization.

## Model boundary
* TR-110's linearized swing equation (3-8)–(3-10), as in `Classification`:
  `M Δδ̈ + D Δδ̇ + K_s(t) Δδ = ΔP_m(t)`, `M = 2H/ω₀`, `D = (K_d + K_D)/ω₀`, `Params.Pos`,
  `ΔP_m` continuous and `T`-periodic, global `C²` solutions; the mechanisms
  `Classification.Mechanism`.
* Growing regime: the solution is a real Floquet record on `[0, ∞)`, `Δδ(t + T) = μ Δδ(t)` for
  `t ≥ 0` with an unknown real multiplier `μ` (the dominant-mode regime of a parametric
  instability; the sustained case `μ = ±1` is that of `SampledHalfFrequencyRule`). Transients
  that are not of this form are outside the statements.
* Observables: the samples `Δδ(s + nh)`, `h = T/N` (`SampledSignature.samples`), from any start
  `s ≥ 0`, any window `w` of any length (`Signal.CrossSpectrum.wdft`); the pump period `T` is
  known; no noise. Measured records are not formalized (Rules §2a).

## Source
IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1, §3.3–§3.5 (natural versus
forced oscillations, swing model, scaled DFT of a record), extended by the parametric class and
rule P½ (`Classification.classify_halfFrequency`, `Classification.halfFrequency_eq_zero_of_const`)
and by the misaligned-window leakage bound of `ParametricResonance.RobustHalfFrequency`
(`exists_ne_of_lt_norm_wdft`); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2026) (growing oscillations in records).

## Results
* `floquet_halfFrequency_rule` — a nonzero Floquet record with `μ < 0` and
  `D + 2M ln|μ|/T ≠ 0` is parametric with a time-varying synchronizing coefficient.
* `growing_halfFrequency_rule` — with positive damping `D > 0`, every growing or sustained
  half-integer Floquet record (`μ ≤ −1`) is parametric.
* `natural_mimics_growing` — the exceptional multiplier is attained: for `2Mσ = −D` and
  `M(ω² + σ²) = K_s` the natural mode `e^{σt} cos ωt` with `T = π/ω` is a Floquet record with
  `μ = −e^{σT}` and `D + 2M ln|μ|/T = 0`; for `D < 0` it grows (`μ < −1`). So `D > 0` cannot be
  dropped from `growing_halfFrequency_rule`.
* `growthFactor`, `normRecord` — the per-sample growth factor
  `ρ = (Σ_{n<N} |y_{n+N}|² / Σ_{n<N} |y_n|²)^{1/(2N)}` read off the record, and the
  envelope-normalized record `ρ^{−n} y_n`.
* `growing_record_rule` — misaligned, tapered growing records: `D > 0`, a Floquet record whose
  second period carries at least the energy of the first (growth), and a half-integer probe of
  the normalized record above the leakage threshold `N V(w) ρ_rms` make the mechanism
  parametric with a time-varying synchronizing coefficient.

## Corrections
* D1 left open whether a misaligned-window rule for growing records can conclude "parametric"
  rather than "not periodic": it can, after envelope normalization, but only with an exceptional
  set. A natural mode with negative damping and damped frequency `(k + ½)Ω` is a growing
  half-integer Floquet record (`natural_mimics_growing`); the rule needs
  `D + 2M ln|μ|/T ≠ 0`, which positive damping guarantees for every `|μ| ≥ 1`.
* "Non-periodic in the window" alone does not classify a growing record: a growing record is
  never `T`-periodic, whatever its mechanism. The normalized half-integer probe decides the sign
  of `μ`; a positive real multiplier (`μ > 1`) is produced by a constant-coefficient model with
  `K_s ≤ 0` as well and is not classified.
-/

noncomputable section
namespace powerlib.ForcedOscillation.Classification

open Complex Set Function Filter Topology
open powerlib.Synchronous.OscillationPhasor powerlib.Synchronous.ParametricSwing
open powerlib.Signal.CrossSpectrum (wdft)
open powerlib.Signal.Leakage (winVar)
open powerlib.ParametricResonance.SampledSignature (samples samples_add_period)
open powerlib.ParametricResonance.RobustHalfFrequency (recordRms exists_ne_of_lt_norm_wdft)

variable {p : Params}

/-- A Floquet relation on `t > a` passes to the derivative. -/
@[tmio T, powerlib_foundation] private theorem floquet_deriv {f f' : ℝ → ℝ} {T μ a : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hfl : ∀ t, a < t → f (t + T) = μ * f t) {t : ℝ}
    (ht : a < t) : f' (t + T) = μ * f' t := by
  have h1 : HasDerivAt (fun u => f (u + T)) (f' (t + T)) t := (hf (t + T)).comp_add_const t T
  have h2 : HasDerivAt (fun u => μ * f u) (μ * f' t) t := (hf t).const_mul μ
  have heq : (fun u => f (u + T)) =ᶠ[𝓝 t] fun u => μ * f u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hfl u hu
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- **Rule P½ for Floquet records.** Let `Δδ` be a solution of the swing model (`ΔP_m`
continuous and `T`-periodic) with `Δδ(t + T) = μ Δδ(t)` for `t ≥ 0`, `μ < 0`, nonzero at some
`t ≥ 0`, and let `D + 2M ln|μ|/T ≠ 0`. Then the mechanism is parametric with a time-varying
synchronizing coefficient. (A constant `K_s`, natural or forced, would make `e^{−(ln|μ|/T)t} Δδ`
a `T`-antiperiodic solution of a constant-coefficient swing equation with damping
`D + 2M ln|μ|/T ≠ 0`, hence zero: `Classification.halfFrequency_eq_zero_of_const`.) -/
@[tmio M, powerlib_domain] theorem floquet_halfFrequency_rule (hp : p.Pos) (e : Mechanism)
    (hPm : Continuous e.Pm) {T : ℝ} (hT : 0 < T) (hPmT : Periodic e.Pm T)
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + e.Ks p t * δ t = e.Pm t) {μ : ℝ} (hμ : μ < 0)
    (hfl : ∀ t, 0 ≤ t → δ (t + T) = μ * δ t)
    (hexc : p.D + 2 * p.M * (Real.log |μ| / T) ≠ 0) (hne : ∃ t, 0 ≤ t ∧ δ t ≠ 0) :
    ∃ pump : ℝ → ℝ, e = .parametric pump ∧ ∃ t, pump t ≠ pump 0 := by
  obtain ⟨t₀, ht₀, hne⟩ := hne
  have hM := hp.M_pos
  have hω := hp.ω₀
  set σ := Real.log |μ| / T with hσ
  have hfl' : ∀ t, 0 < t → δ (t + T) = μ * δ t := fun t ht => hfl t ht.le
  have hd1 : ∀ t, 0 < t → δ' (t + T) = μ * δ' t := fun t ht => floquet_deriv hδ hfl' ht
  have hd2 : ∀ t, 0 < t → δ'' (t + T) = μ * δ'' t := fun t ht => floquet_deriv hδ' hd1 ht
  have key : ∀ k, (∀ t, e.Ks p t = k) → False := by
    intro k hk
    -- the forcing vanishes: `(μ − 1) ΔP_m = 0`
    have hP0 : ∀ t, 0 < t → e.Pm t = 0 := by
      intro t ht
      have h1 := heq (t + T)
      have h2 := heq t
      rw [hk, hd2 t ht, hd1 t ht, hfl t ht.le, hPmT t] at h1
      rw [hk] at h2
      have h3 : (μ - 1) * e.Pm t = 0 := by linear_combination h1 - μ * h2
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact h
    have hP : ∀ t, e.Pm t = 0 := fun t => by
      obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
      rw [← (hPmT.nat_mul n) t]
      refine hP0 _ ?_
      rw [div_lt_iff₀ hT] at hn
      linarith
    -- the envelope-normalized record solves a constant-coefficient swing equation
    set z : ℝ → ℝ := fun t => Real.exp (-(σ * t)) * δ t with hz
    set z' : ℝ → ℝ := fun t => Real.exp (-(σ * t)) * (δ' t - σ * δ t) with hz'
    set z'' : ℝ → ℝ := fun t =>
      Real.exp (-(σ * t)) * (δ'' t - 2 * σ * δ' t + σ ^ 2 * δ t) with hz''
    have he : ∀ t, HasDerivAt (fun t => Real.exp (-(σ * t))) (Real.exp (-(σ * t)) * -σ) t :=
      fun t => by
        have := (((hasDerivAt_id t).const_mul σ).neg).exp
        simpa using this
    have hzd : ∀ t, HasDerivAt z (z' t) t := fun t => by
      refine ((he t).mul (hδ t)).congr_deriv ?_
      simp only [hz']; ring
    have hzd' : ∀ t, HasDerivAt z' (z'' t) t := fun t => by
      refine ((he t).mul ((hδ' t).sub ((hδ t).const_mul σ))).congr_deriv ?_
      simp only [hz'', Pi.sub_apply]; ring
    obtain ⟨p', hp'⟩ : ∃ p' : Params,
        p' = ⟨p.H, p.ω₀, p.KD, k + p.D * σ + p.M * σ ^ 2, p.Kd + 2 * p.M * σ * p.ω₀⟩ := ⟨_, rfl⟩
    have hp'M : p'.M = p.M := by rw [hp']; rfl
    have hp'K : p'.Ks = k + p.D * σ + p.M * σ ^ 2 := by rw [hp']
    have hp'D : p'.D = p.D + 2 * p.M * σ := by
      rw [hp']
      simp only [Params.D, Params.M]
      field_simp
      ring
    have heqz : ∀ t, p'.M * z'' t + p'.D * z' t + p'.Ks * z t = (fun _ : ℝ => (0 : ℝ)) t := by
      intro t
      rw [hp'M, hp'D, hp'K]
      have h := heq t
      rw [hk, hP] at h
      show p.M * z'' t + (p.D + 2 * p.M * σ) * z' t + (k + p.D * σ + p.M * σ ^ 2) * z t = 0
      simp only [hz, hz', hz'']
      linear_combination Real.exp (-(σ * t)) * h
    have habs : 0 < |μ| := abs_pos.mpr hμ.ne
    have hanti : ∀ t, 0 ≤ t → z (t + T) = -z t := by
      intro t ht
      simp only [hz]
      rw [hfl t ht, show -(σ * (t + T)) = -(σ * t) + -Real.log |μ| by
        rw [hσ]; field_simp; ring, Real.exp_add, Real.exp_neg (Real.log |μ|),
        Real.exp_log habs, abs_of_neg hμ]
      field_simp
      rw [mul_div_cancel_left₀ _ hμ.ne]
    have hzero := halfFrequency_eq_zero_of_const (p := p') (by rw [hp'M]; exact hM.ne')
      (by rw [hp']; exact hω.ne')
      (by rw [hp'D]; exact hexc) hT continuous_const (fun _ => rfl) hzd hzd' heqz hanti t₀ ht₀
    simp only [hz] at hzero
    exact hne ((mul_eq_zero.1 hzero).resolve_left (Real.exp_pos _).ne')
  cases e with
  | natural => exact (key p.Ks fun _ => rfl).elim
  | forced Pm => exact (key p.Ks fun _ => rfl).elim
  | parametric pump =>
    refine ⟨pump, rfl, ?_⟩
    by_contra h
    push Not at h
    exact key (p.Ks * (1 + pump 0)) fun t => by simp only [Mechanism.Ks, h t]

/-- **Growing half-integer records are parametric under positive damping.** With `D > 0`, a
nonzero solution of the swing model (`ΔP_m` continuous and `T`-periodic) with
`Δδ(t + T) = μ Δδ(t)` for `t ≥ 0` and `μ ≤ −1` (growing, or sustained for `μ = −1`) is
produced by a parametric mechanism with a time-varying synchronizing coefficient. -/
@[tmio M, powerlib_domain] theorem growing_halfFrequency_rule (hp : p.Pos) (hD : 0 < p.D)
    (e : Mechanism) (hPm : Continuous e.Pm) {T : ℝ} (hT : 0 < T) (hPmT : Periodic e.Pm T)
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + e.Ks p t * δ t = e.Pm t) {μ : ℝ} (hμ : μ ≤ -1)
    (hfl : ∀ t, 0 ≤ t → δ (t + T) = μ * δ t) (hne : ∃ t, 0 ≤ t ∧ δ t ≠ 0) :
    ∃ pump : ℝ → ℝ, e = .parametric pump ∧ ∃ t, pump t ≠ pump 0 := by
  have hlog : 0 ≤ Real.log |μ| := Real.log_nonneg (by rw [abs_of_neg (by linarith)]; linarith)
  have hM := hp.M_pos
  refine floquet_halfFrequency_rule hp e hPm hT hPmT hδ hδ' heq (by linarith) hfl ?_ hne
  have : 0 ≤ 2 * p.M * (Real.log |μ| / T) := by positivity
  linarith

/-- **The exceptional multiplier is attained.** If `2Mσ = −D` and `M(ω² + σ²) = K_s` (`ω > 0`),
the natural mode `Δδ(t) = e^{σt} cos ωt` solves the unforced swing equation with constant `K_s`,
is nonzero, and is a Floquet record for `T = π/ω` with `μ = −e^{σT}`, on the exceptional set
`D + 2M ln|μ|/T = 0`; for `D < 0` it grows, `μ < −1`. So a natural oscillation with negative
damping produces a growing half-integer record, and `growing_halfFrequency_rule` needs `D > 0`.
-/
@[tmio M, powerlib_domain] theorem natural_mimics_growing (hM : 0 < p.M) {σ ω : ℝ} (hω : 0 < ω)
    (hσ : 2 * p.M * σ = -p.D) (hK : p.M * (ω ^ 2 + σ ^ 2) = p.Ks) :
    ∃ δ δ' δ'' : ℝ → ℝ, (∀ t, HasDerivAt δ (δ' t) t) ∧ (∀ t, HasDerivAt δ' (δ'' t) t) ∧
      (∀ t, p.M * δ'' t + p.D * δ' t + Mechanism.natural.Ks p t * δ t =
        Mechanism.natural.Pm t) ∧ δ 0 ≠ 0 ∧
      (∀ t, δ (t + Real.pi / ω) = -Real.exp (σ * (Real.pi / ω)) * δ t) ∧
      p.D + 2 * p.M * (Real.log |-Real.exp (σ * (Real.pi / ω))| / (Real.pi / ω)) = 0 ∧
      (p.D < 0 → -Real.exp (σ * (Real.pi / ω)) < -1) := by
  have hT : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  refine ⟨fun t => Real.exp (σ * t) * Real.cos (ω * t),
    fun t => Real.exp (σ * t) * (σ * Real.cos (ω * t) - ω * Real.sin (ω * t)),
    fun t => Real.exp (σ * t) *
      ((σ ^ 2 - ω ^ 2) * Real.cos (ω * t) - 2 * σ * ω * Real.sin (ω * t)),
    fun t => ?_, fun t => ?_, fun t => ?_, by simp, fun t => ?_, ?_, fun hD => ?_⟩
  · have h1 := ((hasDerivAt_id t).const_mul σ).exp
    have h2 := ((hasDerivAt_id t).const_mul ω).cos
    refine (h1.mul h2).congr_deriv ?_
    simp only [id, mul_one]
    ring
  · have h1 := ((hasDerivAt_id t).const_mul σ).exp
    have h2 := ((((hasDerivAt_id t).const_mul ω).cos).const_mul σ).sub
      ((((hasDerivAt_id t).const_mul ω).sin).const_mul ω)
    refine (h1.mul h2).congr_deriv ?_
    simp only [id, mul_one, Pi.sub_apply]
    ring
  · have hD : p.D = -(2 * p.M * σ) := by linarith
    simp only [Mechanism.Ks, Mechanism.Pm]
    rw [← hK, hD]
    ring
  · show Real.exp (σ * (t + Real.pi / ω)) * Real.cos (ω * (t + Real.pi / ω)) =
      -Real.exp (σ * (Real.pi / ω)) * (Real.exp (σ * t) * Real.cos (ω * t))
    rw [show ω * (t + Real.pi / ω) = ω * t + Real.pi by field_simp, Real.cos_add_pi,
      show σ * (t + Real.pi / ω) = σ * t + σ * (Real.pi / ω) by ring, Real.exp_add]
    ring
  · rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel_right₀ _ hT.ne']
    linarith
  · have hσ0 : 0 < σ := by
      by_contra h
      push Not at h
      nlinarith
    have := Real.one_lt_exp_iff.mpr (mul_pos hσ0 hT)
    linarith

/-- The per-sample growth factor of a record over two pump periods of `N` samples:
`ρ = (Σ_{n<N} |y_{n+N}|² / Σ_{n<N} |y_n|²)^{1/(2N)}`. -/
def growthFactor (N : ℕ) (y : ℤ → ℂ) : ℝ :=
  ((∑ n ∈ Finset.range N, ‖y ((n : ℤ) + N)‖ ^ 2) / ∑ n ∈ Finset.range N, ‖y n‖ ^ 2) ^
    (1 / (2 * N : ℝ))

/-- The envelope-normalized record `ρ^{−n} y_n`. -/
def normRecord (ρ : ℝ) (y : ℤ → ℂ) (n : ℤ) : ℂ := ((ρ : ℂ) ^ n)⁻¹ * y n

/-- **Rule P½ for misaligned, tapered growing records.** Let `D > 0`, let `Δδ` be a solution of
the swing model (`ΔP_m` continuous and `T`-periodic) with `Δδ(t + T) = μ Δδ(t)` for `t ≥ 0` (any
real `μ`), sampled with `N` samples per pump period from `s ≥ 0`, `y_n = Δδ(s + nT/N)`. If the
second pump period carries at least the energy of the first and the first is nonzero, and the
half-integer probe `Z = Σ_{n<M} w_n z_n e^{−i(2j+1)πn/N}` of the normalized record
`z_n = ρ^{−n} y_n` (`ρ = growthFactor N y`) exceeds `N V(w) ρ_rms(z)`, the mechanism is parametric
with a time-varying synchronizing coefficient. -/
@[tmio M, powerlib_domain] theorem growing_record_rule (hp : p.Pos) (hD : 0 < p.D)
    (e : Mechanism) (hPm : Continuous e.Pm) {T : ℝ} (hT : 0 < T) (hPmT : Periodic e.Pm T)
    {δ δ' δ'' : ℝ → ℝ} (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, p.M * δ'' t + p.D * δ' t + e.Ks p t * δ t = e.Pm t) {μ : ℝ}
    (hfl : ∀ t, 0 ≤ t → δ (t + T) = μ * δ t) {N : ℕ} (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    {y : ℤ → ℂ} (hy : ∀ n : ℕ, y n = (δ (s + n * (T / N)) : ℂ)) (w : ℕ → ℂ) (M : ℕ) (j : ℤ)
    (hE0 : 0 < ∑ n ∈ Finset.range N, ‖y n‖ ^ 2)
    (hE : ∑ n ∈ Finset.range N, ‖y n‖ ^ 2 ≤ ∑ n ∈ Finset.range N, ‖y ((n : ℤ) + N)‖ ^ 2)
    (hdet : N * winVar w M * recordRms N (normRecord (growthFactor N y) y) <
      ‖wdft w M ((2 * j + 1) * Real.pi / N) (normRecord (growthFactor N y) y) 0‖) :
    ∃ pump : ℝ → ℝ, e = .parametric pump ∧ ∃ t, pump t ≠ pump 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hnn : ∀ n : ℕ, 0 ≤ s + n * (T / N) := fun n => by positivity
  have hyN : ∀ n : ℕ, y ((n : ℤ) + N) = μ * y n := fun n => by
    have h := hy (n + N)
    push_cast at h
    rw [h, hy n, show s + (n + N) * (T / N) = s + n * (T / N) + T by field_simp; ring,
      hfl _ (hnn n)]
    push_cast
    ring
  have hE2 : ∑ n ∈ Finset.range N, ‖y ((n : ℤ) + N)‖ ^ 2 =
      μ ^ 2 * ∑ n ∈ Finset.range N, ‖y n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hyN, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hE2] at hE
  have hμ1 : 1 ≤ μ ^ 2 := le_of_mul_le_mul_right (by rwa [one_mul]) hE0
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    norm_num at hμ1
  have hμ2 : 0 < μ ^ 2 := by positivity
  set ρ := growthFactor N y with hρ
  have hρdef : ρ = (μ ^ 2) ^ (1 / (2 * N : ℝ)) := by
    rw [hρ, growthFactor, hE2, mul_div_cancel_right₀ _ hE0.ne']
  have hρpos : 0 < ρ := by rw [hρdef]; exact Real.rpow_pos_of_pos hμ2 _
  have hρN : ρ ^ N = |μ| := by
    rw [hρdef, ← Real.rpow_mul_natCast hμ2.le, show 1 / (2 * (N : ℝ)) * N = 1 / 2 by
      field_simp, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
  have hμneg : μ < 0 := by
    rcases lt_or_gt_of_ne hμ0 with h | h
    · exact h
    exfalso
    obtain ⟨n, -, hn⟩ := exists_ne_of_lt_norm_wdft hN _ w M j hdet
    apply hn
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
    simp only [normRecord]
    rw [hyN, zpow_add₀ hρC]
    simp only [zpow_natCast]
    rw [show (ρ : ℂ) ^ N = μ by rw [← Complex.ofReal_pow, hρN, abs_of_pos h]]
    field_simp
  obtain ⟨n, hn, hyn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE0.ne'
  refine growing_halfFrequency_rule hp hD e hPm hT hPmT hδ hδ' heq (by nlinarith) hfl
    ⟨s + n * (T / N), hnn n, fun h0 => hyn ?_⟩
  rw [hy n, h0]
  simp

end powerlib.ForcedOscillation.Classification
