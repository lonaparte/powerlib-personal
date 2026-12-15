import theorem.ParametricResonance.Wirtinger
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Cyclic means: the second-order signature of periodic variation

A second-order statistic `f(t)` (for instance the lag-`τ` autocovariance `R(t + τ, t)` of a
noise-driven response) is examined through its cyclic means
`f̂_α(L) = (1/L) ∫₀ᴸ f(t) e^{−iαt} dt` (`cyclicMean`) and, for sampled data, through
`(1/K) Σ_{m<K} a_m e^{−iαm}` (`cyclicMeanSeq`). This module proves the limit theory these
quantities need, for arbitrary functions and sequences: for a continuous `T`-periodic `f` the
cyclic means converge at the harmonics `α = 2πk/T` to the Fourier coefficients `f̂_k`
(`SpecialFunctions.PeriodicWaves.coeff`) and to `0` at every other frequency; perturbations that
tend to `0` do not change any limit; a function with a limit has cyclic means tending to `0` at
every `α ≠ 0` (the wide-sense stationary case); and a continuous periodic `f` is constant iff all
its cyclic means at `α ≠ 0` vanish — so a nonconstant periodic statistic always shows a nonzero
cyclic component at a nonzero harmonic (Parseval, `ParametricResonance.Wirtinger`). The discrete
version: an `N`-periodic sequence has discrete cyclic means converging to its discrete Fourier
sums on the grid `e^{−iαN} = 1` and to `0` off it.

Scope.
* Real functions on `ℝ` (continuous where stated) and real sequences; complex exponential
  weights; windows `[0, L]`, `L → ∞`, and `{0, …, K − 1}`, `K → ∞`.
* Generic mathematics (time averages, Fourier coefficients on `[0, T]`); no probability and no
  model family. The statistics to which it is applied are built in
  `theorem/Stochastic/PeriodicSDE.lean`.

Source: W. A. Gardner, *Cyclostationarity in Communications and Signal Processing*, IEEE Press
(1994), and W. A. Gardner, A. Napolitano, L. Paura, "Cyclostationarity: half a century of
research", Signal Processing 86 (2006) — cyclic autocorrelation as the limit of finite-time
cyclic means; H. L. Hurd, A. Miamee, *Periodically Correlated Random Sequences*, Wiley (2007) —
the sampled version; ambient-data detection of IEEE PES TR-110 "Forced Oscillations in Power
Systems" (2023) §3.6 and of the ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2026), which judge records by their second-order statistics.

Results.
* `tendsto_inv_mul_of_bounded`, `tendsto_average_of_periodic`, `tendsto_average_of_twisted` —
  time averages of bounded, periodic and twisted-periodic (`g(t + T) = q g(t)`, `|q| = 1`,
  `q ≠ 1`) integrands.
* `tendsto_cyclicMean_harmonic`, `tendsto_cyclicMean_off` — for continuous `T`-periodic `f`:
  `f̂_{2πk/T}(L) → coeff f k`, and `f̂_α(L) → 0` for `α ∉ (2π/T)ℤ`.
* `cyclicMean_congr`, `cyclicMean_add`, `tendsto_cyclicMean_of_tendsto_zero`,
  `tendsto_cyclicMean_of_tendsto_sub` — values on `t ≥ 0` only matter; vanishing perturbations
  do not change limits.
* `tendsto_cyclicMean_of_tendsto` — `f → c` gives `f̂_α(L) → c` at `α = 0` and `→ 0` otherwise.
* `eq_of_coeff_eq_zero`, `exists_cyclic_ne_zero`, `const_iff_tendsto_cyclicMean` — a continuous
  periodic `f` is constant iff all its cyclic components at `α ≠ 0` vanish; a nonconstant one has
  a nonzero coefficient at some harmonic `k ≠ 0`, reached by the cyclic means.
* `tendsto_seq_average_of_twisted`, `tendsto_cyclicMeanSeq_periodic`,
  `tendsto_cyclicMeanSeq_of_tendsto_zero`, `tendsto_cyclicMeanSeq_of_tendsto_sub` — the sampled
  counterparts; `periodicCyclicLimit` (the limit for an `N`-periodic sequence: its discrete
  Fourier coefficient on the grid `e^{−iαN} = 1`, else `0`).
* `norm_cyclicMeanSeq_sub_le`, `norm_cyclicMeanSeq_periodic_sub_le` — `‖R̄_N(a) − R̄_N(b)‖ ≤
  (1/N) Σ_{m<N} |a_m − b_m|`; the rate `‖R̄_K − R‖ ≤ M D (2 + 2/‖1 − e^{−iαM}‖)/K` for an
  `M`-periodic sequence with `|a_m| ≤ D`.

Corrections.
* "The cyclic correlation `R^α` exists": for an arbitrary statistic the limit need not exist;
  the theorems give it for continuous periodic statistics and for their vanishing perturbations,
  which is the case of the response of a stable periodic system
  (`Stochastic.PeriodicSDE.cyclostationary_ltvSol`).
-/

noncomputable section
namespace powerlib.Stochastic.Cyclo

open Complex Set Filter MeasureTheory Function
open powerlib.SpecialFunctions.PeriodicWaves
open scoped Topology

variable {T : ℝ}

/-! ## Averages of bounded primitives -/

/-- If `‖F L‖ ≤ D` for all `L`, then `F L / L → 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_inv_mul_of_bounded {F : ℝ → ℂ} {D : ℝ}
    (hF : ∀ L, ‖F L‖ ≤ D) : Tendsto (fun L : ℝ => (L : ℂ)⁻¹ * F L) atTop (𝓝 0) := by
  have hD : Tendsto (fun L : ℝ => D * L⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul D
  refine squeeze_zero_norm' ?_ hD
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, mul_comm]
  exact mul_le_mul_of_nonneg_right (hF L) (inv_nonneg.2 hL.le)

/-- **Mean of a periodic function.** For a continuous `T`-periodic `g`,
`(1/L) ∫₀ᴸ g → (1/T) ∫₀ᵀ g`. -/
@[tmio T, powerlib_foundation] theorem tendsto_average_of_periodic {g : ℝ → ℂ}
    (hg : Continuous g) (hper : Periodic g T) (hT : 0 < T) :
    Tendsto (fun L : ℝ => (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..L, g t) atTop
      (𝓝 ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, g t)) := by
  set I : ℝ → ℂ := fun L => ∫ t in (0 : ℝ)..L, g t with hI
  set c : ℂ := (T : ℂ)⁻¹ * I T with hc
  set h : ℝ → ℂ := fun L => I L - L * c with hh
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun L =>
    (hg.integral_hasStrictDerivAt 0 L).hasDerivAt.continuousAt
  have hadd : ∀ L, I (L + T) = I L + I T := by
    intro L
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 L) (hg.intervalIntegrable L (L + T))
    simp only [hI]
    rw [← h1, hper.intervalIntegral_add_eq L 0, zero_add]
  have hTc : (T : ℂ) * c = I T := by
    rw [hc, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hT.ne'), one_mul]
  have hhper : Periodic h T := by
    intro L
    simp only [hh, hadd]
    push_cast
    rw [add_mul, ← hTc]
    ring
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.1
    (hhper.isBounded_of_continuous hT.ne'
      (hIc.sub (Complex.continuous_ofReal.mul continuous_const)))
  have hD' : ∀ L, ‖h L‖ ≤ D := fun L => hD _ (mem_range_self L)
  have hlim := (tendsto_inv_mul_of_bounded hD').const_add c
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [hh]
  field_simp
  ring

/-- **Mean of a twisted periodic function.** If `g(t + T) = q g(t)` with `|q| = 1`, `q ≠ 1`,
then the primitive of `g` is bounded and `(1/L) ∫₀ᴸ g → 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_average_of_twisted {g : ℝ → ℂ}
    (hg : Continuous g) {q : ℂ} (hq : q ≠ 1) (hq1 : ‖q‖ = 1) (hper : ∀ t, g (t + T) = q * g t)
    (hT : 0 < T) :
    Tendsto (fun L : ℝ => (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..L, g t) atTop (𝓝 0) := by
  set I : ℝ → ℂ := fun L => ∫ t in (0 : ℝ)..L, g t with hI
  have hnper : Periodic (fun t => ‖g t‖) T := fun t => by
    simp only [hper t, norm_mul, hq1, one_mul]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hnper.isBounded_of_continuous hT.ne' hg.norm)
  have hC' : ∀ t, ‖g t‖ ≤ C := fun t => by
    have := hC _ (mem_range_self t)
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
  -- `I(L + T) = I(T) + q I(L)` and `I(L + T) = I(L) + ∫_L^{L+T} g`
  have h1 : ∀ L, I (L + T) = I T + q * I L := by
    intro L
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 T) (hg.intervalIntegrable T (L + T))
    have hsh : ∫ t in T..(L + T), g t = q * I L := by
      have := intervalIntegral.integral_comp_add_right (fun t => g t) (a := 0) (b := L) T
      rw [zero_add] at this
      rw [← this]
      simp only [hper, intervalIntegral.integral_const_mul, hI]
    simp only [hI]
    rw [← hs, hsh]
  have h2 : ∀ L, I (L + T) = I L + ∫ t in L..(L + T), g t := fun L =>
    (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 L)
      (hg.intervalIntegrable L (L + T))).symm
  have hq0 : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have hbd : ∀ L, ‖I L‖ ≤ (‖I T‖ + C * T) / ‖1 - q‖ := by
    intro L
    have e : (1 - q) * I L = I T - ∫ t in L..(L + T), g t := by
      have := (h1 L).symm.trans (h2 L)
      linear_combination -this
    have hw : ‖∫ t in L..(L + T), g t‖ ≤ C * T := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := L + T)
        (f := g) (C := C) (fun t _ => hC' t)
      rwa [show L + T - L = T by ring, abs_of_pos hT] at this
    rw [le_div_iff₀ (norm_pos_iff.2 hq0), mul_comm, ← norm_mul, e]
    exact (norm_sub_le _ _).trans (by linarith)
  exact tendsto_inv_mul_of_bounded hbd

/-! ## Cyclic means of a real signal -/

/-- The **cyclic mean** of a real signal over the window `[0, L]` at the cyclic frequency `α`:
`(1/L) ∫₀ᴸ f(t) e^{−iαt} dt`. Applied to `t ↦ R(t + τ, t)` it is the finite-window cyclic
autocorrelation; its limit `L → ∞` is the cyclic autocorrelation `R^α(τ)`. -/
def cyclicMean (f : ℝ → ℝ) (α L : ℝ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..L, cexp (-(α * t * I)) * f t

@[tmio T, powerlib_foundation] private theorem continuous_cyclicIntegrand {f : ℝ → ℝ}
    (hf : Continuous f) (α : ℝ) : Continuous fun t : ℝ => cexp (-(α * t * I)) * f t := by
  fun_prop

/-- The kernel at the harmonic `α = 2πk/T` is the Fourier kernel of `coeff`. -/
@[tmio T, powerlib_foundation] private theorem kernel_harmonic (k : ℤ) (t : ℝ) :
    cexp (-(((2 * Real.pi * k / T : ℝ) : ℂ) * t * I)) = cexp (kernelExp T k * t) := by
  rw [kernelExp]
  congr 1
  push_cast
  ring

/-- **Cyclic means at the harmonics.** For a continuous `T`-periodic `f` and `α = 2πk/T`,
`(1/L) ∫₀ᴸ f(t) e^{−iαt} dt → c_k`, the `k`-th Fourier coefficient of `f` over one period. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_harmonic (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f T) (k : ℤ) :
    Tendsto (cyclicMean f (2 * Real.pi * k / T)) atTop (𝓝 (coeff hT f k)) := by
  have hg := continuous_cyclicIntegrand hf (2 * Real.pi * k / T)
  have hgper : Periodic (fun t : ℝ => cexp (-(((2 * Real.pi * k / T : ℝ) : ℂ) * t * I)) * f t)
      T := by
    intro t
    simp only [hper t]
    congr 1
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [show -(((2 * Real.pi * k / T : ℝ) : ℂ) * ((t + T : ℝ) : ℂ) * I) =
      -(((2 * Real.pi * k / T : ℝ) : ℂ) * (t : ℂ) * I) + (-k : ℤ) * (2 * Real.pi * I) by
        push_cast; field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := tendsto_average_of_periodic hg hgper hT
  simp only [kernel_harmonic] at h
  rw [coeff_eq_integral, one_div]
  refine h.congr fun L => ?_
  simp only [cyclicMean, kernel_harmonic]

/-- **No cyclic content off the harmonics.** For a continuous `T`-periodic `f` and a cyclic
frequency `α` that is not an integer multiple of `Ω = 2π/T`, `(1/L) ∫₀ᴸ f(t) e^{−iαt} dt → 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_off (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f T) {α : ℝ}
    (hα : ∀ k : ℤ, α ≠ 2 * Real.pi * k / T) :
    Tendsto (cyclicMean f α) atTop (𝓝 0) := by
  set q : ℂ := cexp (-(α * T * I)) with hq
  have hq1 : ‖q‖ = 1 := by
    rw [hq, Complex.norm_exp]
    simp
  have hqne : q ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    apply hα (-m)
    have hIm := congrArg Complex.im hm
    simp at hIm
    field_simp
    push_cast
    nlinarith [Real.pi_pos]
  refine tendsto_average_of_twisted (continuous_cyclicIntegrand hf α) hqne hq1 (fun t => ?_) hT
  simp only [hper t, hq]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The cyclic mean over `[0, L]`, `L ≥ 0`, sees only the signal on `[0, L]`. -/
@[tmio T, powerlib_foundation] theorem cyclicMean_congr {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → f t = g t) (α : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    cyclicMean f α L = cyclicMean g α L := by
  unfold cyclicMean
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hL] at ht
  simp only [h t ht.1]

/-- Linearity: `cyclicMean (f + g) = cyclicMean f + cyclicMean g` for continuous signals. -/
@[tmio T, powerlib_foundation] theorem cyclicMean_add {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (α L : ℝ) :
    cyclicMean (fun t => f t + g t) α L = cyclicMean f α L + cyclicMean g α L := by
  unfold cyclicMean
  rw [← mul_add, ← intervalIntegral.integral_add
    ((continuous_cyclicIntegrand hf α).intervalIntegrable 0 L)
    ((continuous_cyclicIntegrand hg α).intervalIntegrable 0 L)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  ring

/-- **Transients carry no cyclic content.** If `h(t) → 0`, every cyclic mean of `h` tends to
`0` (a Cesàro argument). -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_of_tendsto_zero {h : ℝ → ℝ}
    (hc : Continuous h) (h0 : Tendsto h atTop (𝓝 0)) (α : ℝ) :
    Tendsto (cyclicMean h α) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₁, ht₁⟩ := (Metric.tendsto_atTop.1 h0) (ε / 2) (half_pos hε)
  set t₂ : ℝ := max t₁ 0 with ht₂
  set C₁ : ℝ := ∫ t in (0 : ℝ)..t₂, |h t| with hC₁
  have hC₁0 : 0 ≤ C₁ := intervalIntegral.integral_nonneg (le_max_right _ _)
    (fun t _ => abs_nonneg _)
  refine ⟨max (t₂ + 1) (2 * C₁ / ε + 1), fun L hL => ?_⟩
  have hLt : t₂ + 1 ≤ L := (le_max_left _ _).trans hL
  have hLC : 2 * C₁ / ε + 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith [le_max_right t₁ 0]
  have hha : Continuous fun t => |h t| := hc.abs
  have hbound : ‖∫ t in (0 : ℝ)..L, cexp (-(α * t * I)) * h t‖ ≤ C₁ + ε / 2 * L := by
    refine (intervalIntegral.norm_integral_le_integral_norm hL0.le).trans ?_
    have hn : ∀ t : ℝ, ‖cexp (-(α * t * I)) * h t‖ = |h t| := fun t => by
      rw [norm_mul, Complex.norm_exp]
      simp
    simp only [hn]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t₂)
      (hha.intervalIntegrable 0 t₂) (hha.intervalIntegrable t₂ L)]
    have h2 : ∫ t in t₂..L, |h t| ≤ ∫ t in t₂..L, ε / 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) (hha.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => ?_
      have := ht₁ t ((le_max_left _ _).trans ht.1)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : (L - t₂) * (ε / 2) ≤ ε / 2 * L := by nlinarith [le_max_right t₁ 0]
    linarith
  rw [dist_zero_right, cyclicMean, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL0]
  calc L⁻¹ * ‖∫ t in (0 : ℝ)..L, cexp (-(α * t * I)) * h t‖ ≤ L⁻¹ * (C₁ + ε / 2 * L) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hL0.le)
    _ = C₁ / L + ε / 2 := by field_simp
    _ < ε := by
        have : C₁ / L < ε / 2 := by
          rw [div_lt_iff₀ hL0]
          have := (div_lt_iff₀ hε).1 (show 2 * C₁ / ε < L by linarith)
          linarith
        linarith

/-- **Asymptotically periodic signals.** If `f − p → 0` and the cyclic mean of `p` at `α` tends to
`c`, so does that of `f`: the cyclic limits are those of the periodic part. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_of_tendsto_sub {f p : ℝ → ℝ}
    (hf : Continuous f) (hp : Continuous p) (hfp : Tendsto (fun t => f t - p t) atTop (𝓝 0))
    {α : ℝ} {c : ℂ} (hpc : Tendsto (cyclicMean p α) atTop (𝓝 c)) :
    Tendsto (cyclicMean f α) atTop (𝓝 c) := by
  have h := hpc.add (tendsto_cyclicMean_of_tendsto_zero (hf.sub hp) hfp α)
  rw [add_zero] at h
  refine h.congr fun L => ?_
  rw [← cyclicMean_add hp (hf.sub hp)]
  congr 1
  funext t
  simp only [Pi.sub_apply]
  ring

/-- **Stationary signals.** If `f(t) → c`, the cyclic mean at `α = 0` tends to `c` and every cyclic
mean at `α ≠ 0` tends to `0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMean_of_tendsto {f : ℝ → ℝ}
    (hf : Continuous f) {c : ℝ} (hfc : Tendsto f atTop (𝓝 c)) (α : ℝ) :
    Tendsto (cyclicMean f α) atTop (𝓝 (if α = 0 then (c : ℂ) else 0)) := by
  have hsub : Tendsto (fun t => f t - (fun _ => c) t) atTop (𝓝 0) := by
    simpa using hfc.sub_const c
  refine tendsto_cyclicMean_of_tendsto_sub hf continuous_const hsub ?_
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    have h := tendsto_cyclicMean_harmonic one_pos (continuous_const (y := c))
      (fun _ => rfl) 0
    simp only [Int.cast_zero, mul_zero, zero_div, coeff_const, ↓reduceIte] at h
    exact h
  · rw [ite_eq_right_iff.2 fun h => absurd h hα]
    have hT : 0 < Real.pi / |α| := div_pos Real.pi_pos (abs_pos.2 hα)
    refine tendsto_cyclicMean_off hT (continuous_const (y := c)) (fun _ => rfl) fun k hk => ?_
    have hpos : 0 < |α| := abs_pos.2 hα
    have hk2 : α = 2 * k * |α| := by
      calc α = 2 * Real.pi * k / (Real.pi / |α|) := hk
        _ = 2 * k * |α| := by field_simp
    have h3 : |α| = 2 * |(k : ℝ)| * |α| := by
      conv_lhs => rw [hk2]
      rw [abs_mul, abs_mul, abs_two, abs_abs]
    have h4 : 2 * |(k : ℝ)| = 1 := by
      have := h3.symm.trans (one_mul |α|).symm
      exact mul_right_cancel₀ hpos.ne' this
    have h5 : 2 * |k| = 1 := by exact_mod_cast h4
    omega

/-! ## Fourier uniqueness: a non-constant periodic signal has cyclic content -/

/-- **Uniqueness.** A continuous `T`-periodic signal whose Fourier coefficients vanish at every
index `k ≠ 0` is constant (Parseval, `Wirtinger.hasSum_sq_coeff`). -/
@[tmio T, powerlib_foundation] theorem eq_of_coeff_eq_zero (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f T) (h0 : ∀ k : ℤ, k ≠ 0 → coeff hT f k = 0)
    (t : ℝ) : f t = f 0 := by
  set m : ℝ := T⁻¹ * ∫ x in (0 : ℝ)..T, f x with hm
  have hc0 : coeff hT f 0 = (m : ℂ) := by
    rw [coeff_eq_integral, kernelExp]
    simp only [Int.cast_zero, mul_zero, zero_div, neg_zero, zero_mul, Complex.exp_zero, one_mul,
      intervalIntegral.integral_ofReal, hm]
    push_cast
    ring
  have hP := ParametricResonance.Wirtinger.hasSum_sq_coeff hT hf
  have hS : HasSum (fun n => ‖coeff hT f n‖ ^ 2) (‖coeff hT f 0‖ ^ 2) :=
    hasSum_single 0 fun k hk => by rw [h0 k hk, norm_zero]; ring
  have hEq := hP.unique hS
  rw [hc0, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hEq
  have hint : ∫ x in (0 : ℝ)..T, (f x - m) ^ 2 = 0 := by
    have i1 : IntervalIntegrable (fun x => f x ^ 2) volume 0 T := (hf.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable f volume 0 T := hf.intervalIntegrable _ _
    have e : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 + ((-2 * m) * f x + m ^ 2) := by
      funext x; ring
    rw [e, intervalIntegral.integral_add i1 ((i2.const_mul _).add intervalIntegrable_const),
      intervalIntegral.integral_add (i2.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    have hT0 : T ≠ 0 := hT.ne'
    have hfm : ∫ x in (0 : ℝ)..T, f x = T * m := by rw [hm]; field_simp
    have hf2 : ∫ x in (0 : ℝ)..T, f x ^ 2 = T * m ^ 2 := by
      have := congrArg (fun y => T * y) hEq
      rw [← mul_assoc, mul_inv_cancel₀ hT0, one_mul] at this
      exact this
    rw [hfm, hf2]
    ring
  have hall : ∀ x, f x = m := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    have := ParametricResonance.Wirtinger.integral_sq_pos_of_ne_zero hT
      (δ := fun y => f y - m) (hf.sub continuous_const) (fun y => by simp only [hper y])
      ⟨x, sub_ne_zero.2 hx⟩
    linarith
  rw [hall t, hall 0]

/-- **A non-constant periodic signal has cyclic content.** For a continuous `T`-periodic `f`
that is not constant there is a `k ≠ 0` with a nonzero cyclic limit at `α = 2πk/T`:
`(1/L) ∫₀ᴸ f(t) e^{−iαt} dt → c_k ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem exists_cyclic_ne_zero (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f T) (hne : ∃ t, f t ≠ f 0) :
    ∃ k : ℤ, k ≠ 0 ∧ coeff hT f k ≠ 0 ∧
      Tendsto (cyclicMean f (2 * Real.pi * k / T)) atTop (𝓝 (coeff hT f k)) := by
  by_contra hall
  push Not at hall
  obtain ⟨t, ht⟩ := hne
  exact ht (eq_of_coeff_eq_zero hT hf hper (fun k hk => by
    by_contra hc
    exact (hall k hk hc) (tendsto_cyclicMean_harmonic hT hf hper k)) t)

/-- **The cyclic test.** A continuous `T`-periodic signal is constant exactly when all its cyclic
means at nonzero cyclic frequencies tend to `0`. -/
@[tmio T, powerlib_foundation] theorem const_iff_tendsto_cyclicMean (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f T) :
    (∀ t, f t = f 0) ↔ ∀ α : ℝ, α ≠ 0 → Tendsto (cyclicMean f α) atTop (𝓝 0) := by
  constructor
  · intro hc α hα
    have hlim : Tendsto f atTop (𝓝 (f 0)) := by
      have : f = fun _ => f 0 := funext hc
      rw [this]
      exact tendsto_const_nhds
    simpa [hα] using tendsto_cyclicMean_of_tendsto hf hlim α
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨k, hk, hck, hlim⟩ := exists_cyclic_ne_zero hT hf hper hne
    have hα : 2 * Real.pi * k / T ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    exact hck (tendsto_nhds_unique hlim (h _ hα))

/-! ## Sampled signals: cyclic means of sequences -/

/-- The **cyclic mean of a sequence** over `K` samples at the normalized cyclic frequency `α`
(radians per sample): `(1/K) Σ_{m<K} a_m e^{−iαm}`. -/
def cyclicMeanSeq (a : ℕ → ℝ) (α : ℝ) (K : ℕ) : ℂ :=
  (K : ℂ)⁻¹ * ∑ m ∈ Finset.range K, cexp (-(α * m * I)) * a m

/-- Averages of a sequence whose partial sums satisfy `S(N + K) = S(N) + q S(K)` with a bounded
remainder: the core of both discrete cyclic-mean limits. -/
@[tmio T, powerlib_foundation] private theorem tendsto_seq_inv_mul_of_bounded {F : ℕ → ℂ}
    {D : ℝ} (hF : ∀ K, ‖F K‖ ≤ D) : Tendsto (fun K : ℕ => (K : ℂ)⁻¹ * F K) atTop (𝓝 0) := by
  have hD : Tendsto (fun K : ℕ => D * (K : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul D
  refine squeeze_zero_norm' ?_ hD
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (hF K) (inv_nonneg.2 hK'.le)

/-- A sequence with `b(m + N) = q b(m)`, `|q| = 1`, is bounded by its first `N` terms. -/
@[tmio T, powerlib_foundation] private theorem norm_le_of_twisted {b : ℕ → ℂ} {N : ℕ}
    (hN : 0 < N) {q : ℂ} (hq1 : ‖q‖ = 1) (hper : ∀ m, b (m + N) = q * b m) (m : ℕ) :
    ‖b m‖ ≤ ∑ j ∈ Finset.range N, ‖b j‖ := by
  have key : ∀ j, ‖b (j % N + N * (j / N))‖ = ‖b (j % N)‖ := by
    intro j
    induction j / N with
    | zero => simp
    | succ r ih =>
      rw [show j % N + N * (r + 1) = (j % N + N * r) + N by ring, hper, norm_mul, hq1, one_mul,
        ih]
  have h1 : ‖b m‖ = ‖b (m % N)‖ := by
    have := key m
    rwa [Nat.mod_add_div] at this
  rw [h1]
  exact Finset.single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt m hN))

/-- **Discrete mean of a periodic and of a twisted periodic sequence.** If `b(m + N) = q b(m)`
with `|q| = 1`, then `(1/K) Σ_{m<K} b_m` tends to `(1/N) Σ_{m<N} b_m` when `q = 1` and to `0`
when `q ≠ 1`. -/
@[tmio T, powerlib_foundation] theorem tendsto_seq_average_of_twisted {b : ℕ → ℂ} {N : ℕ}
    (hN : 0 < N) {q : ℂ} (hq1 : ‖q‖ = 1) (hper : ∀ m, b (m + N) = q * b m) :
    Tendsto (fun K : ℕ => (K : ℂ)⁻¹ * ∑ m ∈ Finset.range K, b m) atTop
      (𝓝 (if q = 1 then (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, b m else 0)) := by
  set S : ℕ → ℂ := fun K => ∑ m ∈ Finset.range K, b m with hS
  set C : ℝ := ∑ j ∈ Finset.range N, ‖b j‖ with hC
  have hb : ∀ m, ‖b m‖ ≤ C := norm_le_of_twisted hN hq1 hper
  have hNK : ∀ K, S (N + K) = S N + q * S K := by
    intro K
    simp only [hS]
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_comm, hper]
  have hKN : ∀ K, S (N + K) = S K + ∑ m ∈ Finset.range N, b (K + m) := by
    intro K
    simp only [hS]
    rw [add_comm, Finset.sum_range_add]
  have hwin : ∀ K, ‖∑ m ∈ Finset.range N, b (K + m)‖ ≤ N * C := by
    intro K
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := Finset.range N) fun m _ => hb (K + m)
    simpa using this
  by_cases hq : q = 1
  · rw [ite_eq_left_iff.2 fun h => absurd hq h]
    subst hq
    set c : ℂ := (N : ℂ)⁻¹ * S N with hc
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    -- `h K = S K − K c` is `N`-periodic, hence bounded
    set h : ℕ → ℂ := fun K => S K - K * c with hh
    have hhper : ∀ K, h (K + N) = 1 * h K := by
      intro K
      simp only [hh, one_mul]
      rw [add_comm K N, hNK, one_mul]
      push_cast
      rw [hc, add_mul, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
      ring
    have hhb := norm_le_of_twisted hN (by simp) hhper
    have hlim := (tendsto_seq_inv_mul_of_bounded hhb).const_add c
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    simp only [hh]
    field_simp
    ring
  · rw [ite_eq_right_iff.2 fun h => absurd h hq]
    have hq0 : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    have hbd : ∀ K, ‖S K‖ ≤ (‖S N‖ + N * C) / ‖1 - q‖ := by
      intro K
      have e : (1 - q) * S K = S N - ∑ m ∈ Finset.range N, b (K + m) := by
        have := (hNK K).symm.trans (hKN K)
        linear_combination -this
      rw [le_div_iff₀ (norm_pos_iff.2 hq0), mul_comm, ← norm_mul, e]
      exact (norm_sub_le _ _).trans (by linarith [hwin K])
    exact tendsto_seq_inv_mul_of_bounded hbd

/-- The cyclic limit of an `M`-periodic sequence (`tendsto_cyclicMeanSeq_periodic`): the
discrete Fourier coefficient `(1/M) Σ_{m<M} a_m e^{−iαm}` when `e^{−iαM} = 1`, else `0`. -/
def periodicCyclicLimit (a : ℕ → ℝ) (α : ℝ) (M : ℕ) : ℂ :=
  if Complex.exp (-(α * M * Complex.I)) = 1 then
    (M : ℂ)⁻¹ * ∑ m ∈ Finset.range M, Complex.exp (-(α * m * Complex.I)) * a m else 0

/-- `‖(1/N) Σ_{m<N} e^{−iαm} a_m − (1/N) Σ_{m<N} e^{−iαm} b_m‖ ≤ (1/N) Σ_{m<N} |a_m − b_m|`. -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMeanSeq_sub_le (a b : ℕ → ℝ) (α : ℝ) (N : ℕ) :
    ‖cyclicMeanSeq a α N - cyclicMeanSeq b α N‖ ≤
      (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |a m - b m| := by
  unfold cyclicMeanSeq
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
    (by positivity)
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have : ‖Complex.exp (-(α * m * Complex.I))‖ = 1 := by
    rw [show -(α * m * Complex.I) = ((-(α * m) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, one_mul]

/-- **Rate of the cyclic mean of a periodic sequence.** For an `M`-periodic sequence with
`|a_m| ≤ D` and `K ≥ 1` samples, `‖R̄_K − R‖ ≤ M D (2 + 2/‖1 − e^{−iαM}‖)/K`, `R` its cyclic
limit (`periodicCyclicLimit`; the term `2/‖1 − e^{−iαM}‖` is `0` when `e^{−iαM} = 1`). -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMeanSeq_periodic_sub_le {a : ℕ → ℝ} {M : ℕ}
    (hM : 0 < M) (hper : ∀ m, a (m + M) = a m) {D : ℝ} (hD : ∀ m, |a m| ≤ D) (α : ℝ) {K : ℕ}
    (hK : 0 < K) :
    ‖cyclicMeanSeq a α K - periodicCyclicLimit a α M‖ ≤
      M * D * (2 + 2 / ‖1 - Complex.exp (-(α * M * Complex.I))‖) / K := by
  set q := Complex.exp (-(α * M * Complex.I)) with hqdef
  set b : ℕ → ℂ := fun m => Complex.exp (-(α * m * Complex.I)) * a m with hbdef
  set S : ℕ → ℂ := fun K => ∑ m ∈ Finset.range K, b m with hSdef
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hexp : ∀ m : ℕ, ‖Complex.exp (-(α * m * Complex.I))‖ = 1 := fun m => by
    rw [Complex.norm_exp]; simp
  have hq1 : ‖q‖ = 1 := hexp M
  have hb : ∀ m, ‖b m‖ ≤ D := fun m => by
    rw [hbdef, norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hD m
  have hbper : ∀ m, b (m + M) = q * b m := fun m => by
    simp only [hbdef, hqdef]
    rw [hper, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hSle : ∀ R, ‖S R‖ ≤ R * D := fun R => by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range R) fun m _ => hb m
  have hNK : ∀ K, S (M + K) = S M + q * S K := fun K => by
    simp only [hSdef]
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_comm, hbper]
  have hdec : ∀ Q R, S (M * Q + R) = (∑ j ∈ Finset.range Q, q ^ j) * S M + q ^ Q * S R := by
    intro Q R
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [show M * (Q + 1) + R = M + (M * Q + R) by ring, hNK, ih, Finset.sum_range_succ',
        pow_succ]
      simp only [pow_zero, pow_succ]
      rw [← Finset.sum_mul]
      ring
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨Q, R, hR, hKQR⟩ : ∃ Q R, R < M ∧ K = M * Q + R :=
    ⟨K / M, K % M, Nat.mod_lt K hM, (Nat.div_add_mod K M).symm⟩
  have hRM : (R : ℝ) ≤ M := by exact_mod_cast hR.le
  have hmean : cyclicMeanSeq a α K - periodicCyclicLimit a α M =
      (K : ℂ)⁻¹ * (S K - K * periodicCyclicLimit a α M) := by
    rw [cyclicMeanSeq, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hK.ne'),
      one_mul]
  rw [hmean, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hK'.le
  have h2 : 0 ≤ 2 / ‖1 - q‖ := by positivity
  by_cases hq : q = 1
  · have hL : periodicCyclicLimit a α M = (M : ℂ)⁻¹ * S M := by
      rw [periodicCyclicLimit, ← hqdef]; simp only [hq, ↓reduceIte, hSdef, hbdef]
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have e : S K - K * periodicCyclicLimit a α M = S R - R * ((M : ℂ)⁻¹ * S M) := by
      rw [hL, hKQR, hdec, hq]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
      push_cast
      field_simp
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := hSle R
    have h3 : (M : ℝ)⁻¹ * ‖S M‖ ≤ D := by
      rw [inv_mul_le_iff₀ hMr]; exact hSle M
    calc ‖S R‖ + R * ((M : ℝ)⁻¹ * ‖S M‖) ≤ R * D + R * D := by gcongr
      _ ≤ M * D * 2 := by nlinarith
      _ ≤ M * D * (2 + 2 / ‖1 - q‖) := by gcongr; linarith
  · have hL : periodicCyclicLimit a α M = 0 := by
      rw [periodicCyclicLimit, ← hqdef]; simp only [hq, ↓reduceIte]
    have hq0 : 0 < ‖1 - q‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hq))
    have hG : ‖∑ j ∈ Finset.range Q, q ^ j‖ ≤ 2 / ‖1 - q‖ := by
      rw [le_div_iff₀ hq0, ← norm_mul, show (∑ j ∈ Finset.range Q, q ^ j) * (1 - q) = 1 - q ^ Q by
        rw [← neg_sub, mul_neg, geom_sum_mul, neg_sub]]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow, hq1, one_pow]; norm_num
    rw [hL, mul_zero, sub_zero, hKQR, hdec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hq1, one_pow, one_mul]
    calc ‖∑ j ∈ Finset.range Q, q ^ j‖ * ‖S M‖ + ‖S R‖ ≤ 2 / ‖1 - q‖ * (M * D) + R * D := by
          gcongr
          · exact hSle M
          · exact hSle R
      _ ≤ M * D * (2 + 2 / ‖1 - q‖) := by nlinarith

/-- **Cyclic means of an `N`-periodic sequence**: at `α` with `e^{−iαN} = 1` (`α ∈ (2π/N) ℤ`) the
limit is the discrete Fourier coefficient `(1/N) Σ_{m<N} a_m e^{−iαm}`; at every other `α` it is
`0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMeanSeq_periodic {a : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hper : ∀ m, a (m + N) = a m) (α : ℝ) :
    Tendsto (cyclicMeanSeq a α) atTop (𝓝 (periodicCyclicLimit a α N)) := by
  unfold periodicCyclicLimit
  refine tendsto_seq_average_of_twisted hN (q := cexp (-(α * N * I))) ?_ fun m => ?_
  · rw [Complex.norm_exp]; simp
  · rw [hper, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **Transients of a sampled signal carry no cyclic content**: if `a_m → 0`, every cyclic mean
of the sequence tends to `0` (Mathlib's Cesàro lemma `Filter.Tendsto.cesaro_smul`). -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMeanSeq_of_tendsto_zero {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (α : ℝ) : Tendsto (cyclicMeanSeq a α) atTop (𝓝 0) := by
  have hu : Tendsto (fun m : ℕ => cexp (-(α * m * I)) * a m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m : ℕ => ‖cexp (-(α * m * I)) * a m‖) = fun m => ‖a m‖ := by
      funext m; rw [norm_mul, Complex.norm_exp]; simp
    rw [this]
    exact (tendsto_zero_iff_norm_tendsto_zero.1 ha)
  refine hu.cesaro_smul.congr fun K => ?_
  rw [cyclicMeanSeq, Complex.real_smul]
  push_cast
  rfl

/-- **Asymptotically periodic sequences** have the cyclic limits of their periodic part. -/
@[tmio T, powerlib_foundation] theorem tendsto_cyclicMeanSeq_of_tendsto_sub {a p : ℕ → ℝ}
    (hap : Tendsto (fun m => a m - p m) atTop (𝓝 0)) {α : ℝ} {c : ℂ}
    (hp : Tendsto (cyclicMeanSeq p α) atTop (𝓝 c)) :
    Tendsto (cyclicMeanSeq a α) atTop (𝓝 c) := by
  have h := hp.add (tendsto_cyclicMeanSeq_of_tendsto_zero hap α)
  rw [add_zero] at h
  refine h.congr fun K => ?_
  simp only [cyclicMeanSeq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

end powerlib.Stochastic.Cyclo
