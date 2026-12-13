import theorem.LTI.HarmonicTransfer
import theorem.Periodic.CombinationFrequencies

/-! # Frequency exclusion for linear time-invariant plants: the rules P and P½ for `n` states

The classification rules of `theorem/PowerSystem/ForcedOscillation/Classification.lean` are proved
for one swing equation, where the hypothesis `D ≠ 0` keeps the natural modes off the imaginary
axis. A power system with converters is an `n`-state plant. This module proves the rules for every
LTI plant `ẋ = A x + B u`, `y = C x + D u` (finite state, input and output index types), on long
records and on exact windows. The hypothesis `D ≠ 0` becomes: `A` has no eigenvalue at the
frequency of the line, `det(iνI − A) ≠ 0` (rule P), respectively no eigenvalue on the line
`ρ + i(ℤ + ½)Ω`, `Ω = 2π/T` (rule P½ for a record growing at the rate `ρ ≥ 0`). The key identity
is the harmonic balance over `n` windows of length `T`:
`(iνI − A) X_n = B U_n − (e^{−iνnT} x(nT) − x(0))/(nT)`, `X_n`, `U_n` the mean contents
`(1/(nT)) ∫₀^{nT} e^{−iνt} (·) dt`; for a bounded state the boundary term is at most `2K/(nT)`.

Scope.
* Plants: `ẋ = A x + B u`, `y = C x + D u`, real matrices over finite index types, solutions
  on `[0, ∞)` (`HasDerivAt` at every `t ≥ 0`) with an input continuous there; time-varying
  models `A(t), B(t), C(t), D(t)` only in the verdicts `timeVarying_of_line`,
  `timeVarying_of_halfInteger`. Exact windows: `Fin n` states, global `C¹` solutions,
  `x(2T) = x(0)` (`LTI.HarmonicTransfer`).
* Observables: long-window mean contents `windowMean T f ν n` of
  `theorem/Periodic/CombinationFrequencies.lean` (`meanVec` componentwise); "a line at `ν`" is
  `¬ (meanVec T y ν n → 0)`, "absent from the input" is `meanVec T u ν n → 0`; for rule P½ the
  pump period `T`, the `T`-periodicity of the input and the record relation
  `y(t + T) = −e^{ρT} y(t)`.
* Bounds are hypotheses: `‖x(t)‖ ≤ K` (rule P), `‖e^{−ρt} x(t)‖ ≤ K` (rule P½). Measured records
  are not formalized (Rules §2a); the statements hold for every record that satisfies them.
* Soundness: within the linear class. A nonlinear plant is not excluded by these rules.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1 (natural versus forced
oscillations), §3.4–§3.5 (harmonics of the steady state); ENTSO-E/WindEurope Technical Group on
Forced Oscillations, Report (2026) (converter-dominated systems as multi-state plants); harmonic
balance of LTI plants (Chen, *Linear System Theory and Design*, frequency response); the window
statements `Periodic.Combination.tendsto_windowMean_zero`, `windowMean_eq_of_eq_one`,
`ParametricResonance.Signature.integral_floquet`, `Subharmonic.antiperiodic_ne_zero_iff`,
`Subharmonic.coeff_odd_eq_zero_iff`, `LTI.HarmonicTransfer.coeffVec_eq`.

Results.
* `meanVec`, `meanVec_mulVec_add`, `windowMean_deriv`, `meanVec_balance` — linearity, integration
  by parts and the finite-window harmonic balance; `tendsto_boundary` — the boundary term of a
  bounded state tends to `0`; `tendsto_char_mulVec_meanVec` — `(iνI − A) X_n → 0`.
* `tendsto_meanVec_output` — no mode at `iν`, no content at `ν` in the state or any output.
* `det_eq_zero_of_line` (rules P and N): an LTI explanation of a line absent from the input has
  `det(iνI − A) = 0`; `timeVarying_of_line` — with `det(iνI − A(0)) ≠ 0` the model is
  time-varying.
* `rotation_mode` — counterexample without the eigenvalue condition: the rotation
  `A = [[0, −ν], [ν, 0]]`, zero input, bounded state `(cos νt, sin νt)`, mean content `1/2` at `ν`,
  `T = π/ν`-antiperiodic, `det(iνI − A) = 0`.
* `tendsto_windowMean_zero_of_norm_le` — neutral or decaying Floquet signals (`|r| ≤ 1`) have no
  mean content off `r e^{−iνT} = 1`; `windowMean_antiperiodic` — the mean content of an
  antiperiodic signal at `(k + ½)Ω` is its coefficient `c_{2k+1}` over `[0, 2T]`.
* `det_eq_zero_of_halfInteger` (rule P½): an LTI explanation, with state growth at most `e^{ρt}`,
  of a nonzero record `y(t + T) = −e^{ρT} y(t)` with `T`-periodic input has an eigenvalue on
  `ρ + i(ℤ + ½)Ω`; `timeVarying_of_halfInteger` — otherwise the model is time-varying;
  `halfPeriod_of_window` — exact windows: a `2T`-periodic solution with `T`-periodic input and no
  eigenvalue on `i(ℤ + ½)Ω` is `T`-periodic on the window.

Corrections.
* The exact condition behind `D ≠ 0` is spectral and local in frequency: rule P at `ν` needs only
  `det(iνI − A) ≠ 0`, not damping of every mode, and it fails without it (`rotation_mode`);
  rule P½ needs no eigenvalue on `ρ + i(ℤ + ½)Ω` (`ρ = 0`: the imaginary-axis points
  `i(k + ½)Ω`), and fails without it (`rotation_mode` with `Ω = 2ν`). Stability of the plant is
  not needed when the state is bounded on the record.
-/

noncomputable section
namespace powerlib.LTI.FrequencyExclusion

open Complex Matrix Set Filter Topology Function
open powerlib.Periodic.Combination (windowMean tendsto_windowMean_zero windowMean_eq_of_eq_one)
open powerlib.SpecialFunctions.PeriodicWaves (coeff kernelExp coeff_eq_integral)

variable {T : ℝ}

/-! ## Mean content over long windows -/

/-- The mean content `(1/(nT)) ∫₀^{nT} e^{−iνt} x(t) dt` of every component of a real vector signal
at the frequency `ν` over `n` windows of length `T`. -/
def meanVec (T : ℝ) {ι : Type*} (x : ℝ → ι → ℝ) (ν : ℝ) (n : ℕ) : ι → ℂ :=
  fun i => windowMean T (fun t => (x t i : ℂ)) ν n

@[tmio T, powerlib_foundation] private theorem intervalIntegrable_kernel {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (ν : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (fun x : ℝ => cexp (-(ν * I) * x) * f x) MeasureTheory.volume 0 L := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (hf.mono ?_)
  intro x hx
  rw [uIcc_of_le hL] at hx
  exact hx.1

/-- The mean content is additive on signals continuous on `[0, ∞)`. -/
@[tmio T, powerlib_foundation] theorem windowMean_add (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) (ν : ℝ) (n : ℕ) :
    windowMean T (fun t => f t + g t) ν n = windowMean T f ν n + windowMean T g ν n := by
  have hL : (0 : ℝ) ≤ n * T := mul_nonneg (Nat.cast_nonneg n) hT
  unfold windowMean
  rw [← mul_add, ← intervalIntegral.integral_add (intervalIntegrable_kernel hf ν hL)
    (intervalIntegrable_kernel hg ν hL)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  ring

/-- The mean content is homogeneous. -/
@[tmio T, powerlib_foundation] theorem windowMean_const_mul (f : ℝ → ℂ) (c : ℂ) (ν : ℝ)
    (n : ℕ) : windowMean T (fun t => c * f t) ν n = c * windowMean T f ν n := by
  unfold windowMean
  rw [show (fun x : ℝ => cexp (-(ν * I) * x) * (c * f x)) =
      fun x : ℝ => c * (cexp (-(ν * I) * x) * f x) from funext fun x => by ring,
    intervalIntegral.integral_const_mul]
  ring

@[tmio T, powerlib_foundation] private theorem windowMean_sum (hT : 0 ≤ T) {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ j, ContinuousOn (f j) (Ici 0)) (ν : ℝ) (n : ℕ) :
    windowMean T (fun t => ∑ j ∈ s, f j t) ν n = ∑ j ∈ s, windowMean T (f j) ν n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [windowMean]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [windowMean_add hT (hf a) (continuousOn_finsetSum _ fun j _ => hf j), ih]

/-- The mean content depends only on the signal on `[0, ∞)`. -/
@[tmio T, powerlib_foundation] theorem windowMean_congr (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (h : ∀ t, 0 ≤ t → f t = g t) (ν : ℝ) (n : ℕ) : windowMean T f ν n = windowMean T g ν n := by
  unfold windowMean
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (mul_nonneg (Nat.cast_nonneg n) hT)] at hx
  simp only [h x hx.1]

/-- **Linearity.** For `y = P x + Q u` (`x`, `u` continuous on `[0, ∞)`):
`meanVec y = P meanVec x + Q meanVec u`. -/
@[tmio T, powerlib_foundation] theorem meanVec_mulVec_add (hT : 0 ≤ T) {ι κ o : Type*}
    [Fintype ι] [Fintype κ] (P : Matrix o ι ℝ) (Q : Matrix o κ ℝ) {x : ℝ → ι → ℝ}
    {u : ℝ → κ → ℝ} (hx : ContinuousOn x (Ici 0)) (hu : ContinuousOn u (Ici 0)) (ν : ℝ)
    (n : ℕ) :
    meanVec T (fun t => P *ᵥ x t + Q *ᵥ u t) ν n =
      Linear.complexify P *ᵥ meanVec T x ν n + Linear.complexify Q *ᵥ meanVec T u ν n := by
  funext i
  have hxj : ∀ j, ContinuousOn (fun t => ((x t j : ℝ) : ℂ)) (Ici 0) := fun j =>
    Complex.continuous_ofReal.comp_continuousOn ((continuous_apply j).comp_continuousOn hx)
  have huk : ∀ k, ContinuousOn (fun t => ((u t k : ℝ) : ℂ)) (Ici 0) := fun k =>
    Complex.continuous_ofReal.comp_continuousOn ((continuous_apply k).comp_continuousOn hu)
  have e : (fun t => (((P *ᵥ x t + Q *ᵥ u t) i : ℝ) : ℂ)) = fun t =>
      (∑ j, (P i j : ℂ) * (x t j : ℂ)) + ∑ k, (Q i k : ℂ) * (u t k : ℂ) := by
    funext t
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    push_cast
    rfl
  have hxc : ∀ j, ContinuousOn (fun t => (P i j : ℂ) * (x t j : ℂ)) (Ici 0) := fun j =>
    continuousOn_const.mul (hxj j)
  have huc : ∀ k, ContinuousOn (fun t => (Q i k : ℂ) * (u t k : ℂ)) (Ici 0) := fun k =>
    continuousOn_const.mul (huk k)
  simp only [meanVec]
  rw [e, windowMean_add hT (continuousOn_finsetSum _ fun j _ => hxc j)
      (continuousOn_finsetSum _ fun k _ => huc k), windowMean_sum hT _ hxc,
    windowMean_sum hT _ huc]
  simp only [windowMean_const_mul, Pi.add_apply, Matrix.mulVec, dotProduct, Linear.complexify,
    Matrix.map_apply, Complex.coe_algebraMap, meanVec]

/-- **Integration by parts over `n` windows.** For `g` differentiable on `[0, ∞)` with a derivative
continuous there, `meanContent(ġ) = (e^{−iνnT} g(nT) − g(0))/(nT) + iν meanContent(g)`. -/
@[tmio T, powerlib_foundation] theorem windowMean_deriv (hT : 0 < T) {g g' : ℝ → ℂ}
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Ici 0)) (ν : ℝ) {n : ℕ}
    (hn : 0 < n) :
    windowMean T g' ν n =
      (cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) * g (n * T) - g 0) / (n * T) +
        ν * I * windowMean T g ν n := by
  have hL : (0 : ℝ) < n * T := mul_pos (Nat.cast_pos.mpr hn) hT
  have hgc : ContinuousOn g (Ici 0) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have he : ∀ t : ℝ, HasDerivAt (fun x : ℝ => cexp (-(ν * I) * x))
      (cexp (-(ν * I) * t) * (-(ν * I))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => -(ν * I) * (x : ℂ)) (-(ν * I) * 1) t :=
      (hasDerivAt_id t).ofReal_comp.const_mul _
    rw [mul_one] at h1
    exact h1.cexp
  have hd : ∀ x ∈ uIcc (0 : ℝ) (n * T), HasDerivAt (fun x : ℝ => cexp (-(ν * I) * x) * g x)
      (cexp (-(ν * I) * x) * (-(ν * I)) * g x + cexp (-(ν * I) * x) * g' x) x := by
    intro x hx
    rw [uIcc_of_le hL.le] at hx
    exact (he x).mul (hg x hx.1)
  have hint : IntervalIntegrable (fun x : ℝ =>
      cexp (-(ν * I) * x) * (-(ν * I)) * g x + cexp (-(ν * I) * x) * g' x)
      MeasureTheory.volume 0 (n * T) := by
    have h1 := (intervalIntegrable_kernel hgc ν hL.le).const_mul (-(ν * I))
    have h2 := intervalIntegrable_kernel hg' ν hL.le
    refine (h1.add h2).congr fun x _ => ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_add ((intervalIntegrable_kernel hgc ν hL.le).const_mul (-(ν * I))
      |>.congr fun x _ => by ring) (intervalIntegrable_kernel hg' ν hL.le)]
    at hftc
  have hmul : ∫ x in (0 : ℝ)..n * T, cexp (-(ν * I) * x) * (-(ν * I)) * g x =
      -(ν * I) * ∫ x in (0 : ℝ)..n * T, cexp (-(ν * I) * x) * g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hmul] at hftc
  have hL' : ((n : ℂ) * T) ≠ 0 := by exact_mod_cast hL.ne'
  unfold windowMean
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hftc
  generalize (∫ x in (0 : ℝ)..n * T, cexp (-(ν * I) * x) * g x) = I1 at hftc ⊢
  generalize (∫ x in (0 : ℝ)..n * T, cexp (-(ν * I) * x) * g' x) = I2 at hftc ⊢
  generalize cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) * g (n * T) = E at hftc ⊢
  linear_combination (1 / ((n : ℂ) * T)) * hftc

/-- The complexification `x ↦ (x_i : ℂ)` of a real vector. -/
abbrev cvec {ι : Type*} (v : ι → ℝ) : ι → ℂ := fun i => (v i : ℂ)

variable {ι κ o : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Harmonic balance over a finite window.** For every solution of `ẋ = A x + B u` on
`[0, ∞)` (`u` continuous there) and every `n ≥ 1`, the mean contents `X_n`, `U_n` at `ν` obey
`(iνI − A) X_n = B U_n − (e^{−iνnT} x(nT) − x(0))/(nT)`: the harmonic balance of
`LTI.HarmonicTransfer.characteristicMatrix_mulVec_coeffVec` up to a boundary term. -/
@[tmio T, powerlib_foundation] theorem meanVec_balance (hT : 0 < T) {A : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) (ν : ℝ) {n : ℕ} (hn : 0 < n) :
    Linear.characteristicMatrix A (ν * I) *ᵥ meanVec T x ν n =
      Linear.complexify B *ᵥ meanVec T u ν n -
        (1 / (n * T) : ℂ) • (cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) • cvec (x (n * T)) -
          cvec (x 0)) := by
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hlin := meanVec_mulVec_add hT.le A B hxc hu ν n
  have hL : (0 : ℝ) < n * T := mul_pos (Nat.cast_pos.mpr hn) hT
  have hL' : ((n : ℂ) * T) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have hgi : ∀ t, 0 ≤ t → HasDerivAt (fun t => ((x t i : ℝ) : ℂ))
      (((A *ᵥ x t + B *ᵥ u t) i : ℝ) : ℂ) t :=
    fun t ht => (hasDerivAt_pi.mp (hx t ht) i).ofReal_comp
  have hcont : ContinuousOn (fun t => (((A *ᵥ x t + B *ᵥ u t) i : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuous_apply i).comp_continuousOn
      ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn hxc |>.add
        ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn hu)))
  have hd := windowMean_deriv hT hgi hcont ν hn
  have hli := congrFun hlin i
  simp only [meanVec] at hli
  rw [hd] at hli
  simp only [Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, cvec, meanVec]
    at hli ⊢
  field_simp
  field_simp at hli
  linear_combination hli


/-- **Mean content of a neutral or decaying Floquet signal.** A continuous signal with
`f(t + T) = r f(t)` (`t ≥ 0`, `|r| ≤ 1`) has `windowMean T f ν n → 0` at every frequency with
`r e^{−iνT} ≠ 1`. The case `|r| = 1` is `Periodic.Combination.tendsto_windowMean_zero`; the
same geometric-sum bound `|Σ_{j<n} qʲ| ≤ 2 / |q − 1|` holds for `|q| ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem tendsto_windowMean_zero_of_norm_le (hT : 0 < T)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0)) {r : ℂ} (hr : ‖r‖ ≤ 1)
    (hfr : ∀ t, 0 ≤ t → f (t + T) = r * f t) {ν : ℝ} (hne : r * cexp (-(ν * I) * T) ≠ 1) :
    Tendsto (windowMean T f ν) atTop (𝓝 0) := by
  set q := r * cexp (-(ν * I) * T) with hq
  have hq1 : ‖q‖ ≤ 1 := by
    rw [hq, norm_mul, Complex.norm_exp]
    simpa using hr
  have hqne : q - 1 ≠ 0 := sub_ne_zero.mpr hne
  set I₁ := ∫ x in (0 : ℝ)..T, cexp (-(ν * I) * x) * f x
  set K := 2 / ‖q - 1‖ * ‖I₁‖ / T with hK
  have hbound : ∀ n : ℕ, ‖windowMean T f ν n‖ ≤ K / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [windowMean]
    have hnT : (0 : ℝ) < n * T := mul_pos (Nat.cast_pos.mpr hn) hT
    rw [windowMean, ParametricResonance.Signature.integral_floquet hT.le hf hfr _ n, ← hq,
      geom_sum_eq hne]
    have hgeom : ‖(q ^ n - 1) / (q - 1)‖ ≤ 2 / ‖q - 1‖ := by
      rw [norm_div]
      gcongr
      calc ‖q ^ n - 1‖ ≤ ‖q ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
          rw [norm_pow, norm_one]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hq1
        _ = 2 := by norm_num
    rw [norm_mul, norm_mul]
    have h1 : ‖(1 / (n * T) : ℂ)‖ = 1 / (n * T) := by
      rw [norm_div, norm_one]
      congr 1
      rw [show ((n : ℂ) * T) = ((n * T : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hnT]
    rw [h1, hK]
    calc 1 / (n * T) * (‖(q ^ n - 1) / (q - 1)‖ * ‖I₁‖) ≤ 1 / (n * T) * (2 / ‖q - 1‖ * ‖I₁‖) := by
          gcongr
      _ = 2 / ‖q - 1‖ * ‖I₁‖ / T / n := by field_simp
  exact squeeze_zero_norm hbound (tendsto_const_div_atTop_nhds_zero_nat K)

omit [DecidableEq ι] in
/-- **The boundary term of a bounded state vanishes.** If `‖x(t)‖ ≤ K` for `t ≥ 0`, the boundary
term `(e^{−iνnT} x(nT) − x(0))/(nT)` of `meanVec_balance` is at most `2K/(nT)` and tends to `0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_boundary (hT : 0 < T) {x : ℝ → ι → ℝ} {K : ℝ}
    (hK : ∀ t, 0 ≤ t → ‖x t‖ ≤ K) (ν : ℝ) :
    Tendsto (fun n : ℕ => (1 / (n * T) : ℂ) • (cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) •
      cvec (x (n * T)) - cvec (x 0))) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hb : ∀ n : ℕ, ‖((1 / (n * T) : ℂ) • (cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) •
      cvec (x (n * T)) - cvec (x 0))) i‖ ≤ 2 * K / T / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hnT : (0 : ℝ) < n * T := mul_pos (Nat.cast_pos.mpr hn) hT
    have hxi : ∀ t, 0 ≤ t → |x t i| ≤ K := fun t ht =>
      (norm_le_pi_norm (x t) i).trans (hK t ht)
    have hexp : ‖cexp (-(ν * I) * ((n * T : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cvec, norm_mul]
    have h1 : ‖(1 / (n * T) : ℂ)‖ = 1 / (n * T) := by
      rw [norm_div, norm_one]
      congr 1
      rw [show ((n : ℂ) * T) = ((n * T : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hnT]
    rw [h1]
    have h2 : ‖cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) * (x (n * T) i : ℂ) - (x 0 i : ℂ)‖ ≤ 2 * K := by
      calc _ ≤ ‖cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) * (x (n * T) i : ℂ)‖ + ‖(x 0 i : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ K + K := by
          rw [norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          exact add_le_add (hxi _ hnT.le) (hxi 0 le_rfl)
        _ = 2 * K := by ring
    calc 1 / (n * T) * ‖cexp (-(ν * I) * ((n * T : ℝ) : ℂ)) * (x (n * T) i : ℂ) - (x 0 i : ℂ)‖
        ≤ 1 / (n * T) * (2 * K) := by gcongr
      _ = 2 * K / T / n := by field_simp
  exact squeeze_zero_norm hb (tendsto_const_div_atTop_nhds_zero_nat _)

@[tmio T, powerlib_foundation] private theorem tendsto_mulVec_zero {a b : Type*} [Fintype b]
    (M : Matrix a b ℂ) {v : ℕ → b → ℂ} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => M *ᵥ v n) atTop (𝓝 0) := by
  have hc : Continuous (fun w : b → ℂ => M *ᵥ w) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have h := (hc.tendsto (0 : b → ℂ)).comp hv
  simpa [Function.comp_def, Matrix.mulVec_zero] using h

/-- **Harmonic balance of a bounded response, in the limit.** For a solution of `ẋ = A x + B u`
bounded on `[0, ∞)` whose input has vanishing mean content at `ν`, `(iνI − A) X_n → 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_char_mulVec_meanVec (hT : 0 < T)
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ‖x t‖ ≤ K) {ν : ℝ}
    (hU : Tendsto (meanVec T u ν) atTop (𝓝 0)) :
    Tendsto (fun n => Linear.characteristicMatrix A (ν * I) *ᵥ meanVec T x ν n) atTop (𝓝 0) := by
  have h := (tendsto_mulVec_zero (Linear.complexify B) hU).sub (tendsto_boundary hT hK ν)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (meanVec_balance hT hu hx ν hn).symm

/-- **No natural mode at `iν`, no content at `ν`.** A solution of
`ẋ = A x + B u` bounded on `[0, ∞)`, driven by an input with vanishing mean content at `ν`, has
vanishing mean content at `ν` whenever `det(iνI − A) ≠ 0`, and so has every output
`y = C x + D u`. -/
@[tmio T, powerlib_foundation] theorem tendsto_meanVec_output [Fintype o] (hT : 0 < T)
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} (C : Matrix o ι ℝ) (D : Matrix o κ ℝ)
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ‖x t‖ ≤ K) {ν : ℝ}
    (hdet : (Linear.characteristicMatrix A (ν * I)).det ≠ 0)
    (hU : Tendsto (meanVec T u ν) atTop (𝓝 0)) :
    Tendsto (meanVec T x ν) atTop (𝓝 0) ∧
      Tendsto (meanVec T (fun t => C *ᵥ x t + D *ᵥ u t) ν) atTop (𝓝 0) := by
  set M := Linear.characteristicMatrix A (ν * I)
  have hX : Tendsto (meanVec T x ν) atTop (𝓝 0) := by
    have h := tendsto_mulVec_zero M⁻¹ (tendsto_char_mulVec_meanVec hT hu hx hK hU)
    refine h.congr fun n => ?_
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine ⟨hX, ?_⟩
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have h := (tendsto_mulVec_zero (Linear.complexify C) hX).add
    (tendsto_mulVec_zero (Linear.complexify D) hU)
  rw [add_zero] at h
  exact h.congr fun n => (meanVec_mulVec_add hT.le C D hxc hu ν n).symm

/-- **Rule P for every LTI plant.** Let a record `(u, y)` be explained by an LTI model
`ẋ = A x + B u`, `y = C x + D u` with a state bounded on `[0, ∞)`. If the input has vanishing
mean content at `ν` and the output does not, the model has a natural mode exactly at `iν`:
`det(iνI − A) = 0`. Hence no LTI model without an eigenvalue at `iν` explains a response line at
a frequency absent from the input; `rotation_mode` shows that the condition cannot be dropped. -/
@[tmio T, powerlib_foundation] theorem det_eq_zero_of_line [Fintype o] (hT : 0 < T)
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix o ι ℝ} {D : Matrix o κ ℝ}
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {y : ℝ → o → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ‖x t‖ ≤ K) (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t)
    {ν : ℝ} (hU : Tendsto (meanVec T u ν) atTop (𝓝 0))
    (hY : ¬ Tendsto (meanVec T y ν) atTop (𝓝 0)) :
    (Linear.characteristicMatrix A (ν * I)).det = 0 := by
  by_contra hdet
  refine hY ((tendsto_meanVec_output hT C D hu hx hK hdet hU).2.congr fun n => ?_)
  funext i
  exact windowMean_congr hT.le (fun t ht => by rw [hy t ht]) ν n

/-- **Rule P, time-varying verdict.** Within the linear class: if a record `(u, y)` with input
content vanishing at `ν` and output content not vanishing at `ν` is produced by a model
`ẋ = A(t) x + B(t) u`, `y = C(t) x + D(t) u` with bounded state, and the frozen matrix `A(0)` has no
eigenvalue at `iν`, then the model is time-varying on `[0, ∞)`. -/
@[tmio T, powerlib_foundation] theorem timeVarying_of_line [Fintype o] (hT : 0 < T)
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {C : ℝ → Matrix o ι ℝ} {D : ℝ → Matrix o κ ℝ}
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {y : ℝ → o → ℝ}
    (hu : ContinuousOn u (Ici 0))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ‖x t‖ ≤ K) (hy : ∀ t, 0 ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t)
    {ν : ℝ} (hU : Tendsto (meanVec T u ν) atTop (𝓝 0))
    (hY : ¬ Tendsto (meanVec T y ν) atTop (𝓝 0))
    (hdet : (Linear.characteristicMatrix (A 0) (ν * I)).det ≠ 0) :
    ∃ t, 0 ≤ t ∧ (A t ≠ A 0 ∨ B t ≠ B 0 ∨ C t ≠ C 0 ∨ D t ≠ D 0) := by
  by_contra hc
  push Not at hc
  refine hdet (det_eq_zero_of_line hT hu (A := A 0) (B := B 0) (C := C 0) (D := D 0)
    (fun t ht => ?_) hK (fun t ht => ?_) hU hY)
  · rw [← (hc t ht).1, ← (hc t ht).2.1]; exact hx t ht
  · rw [← (hc t ht).2.2.1, ← (hc t ht).2.2.2]; exact hy t ht


/-! ## The eigenvalue condition cannot be dropped -/

/-- **Counterexample: a natural mode at the line.** The undriven rotation `ẋ = A x`,
`A = [[0, −ν], [ν, 0]]` (`ν > 0`, input `u = 0`), has the bounded solution
`x(t) = (cos νt, sin νt)`, and `det(iνI − A) = 0`. Over windows of length `T = π/ν` its first
component has the mean content `1/2` at `ν` for every `n ≥ 1`, while the input has none; and
`x(t + T) = −x(t)`. So a line at a frequency absent from the input is explained by an LTI model
with an eigenvalue at `iν` (rule P needs `det(iνI − A) ≠ 0`), and a `(k + ½)Ω`-line with a
(zero, hence) `T`-periodic input is explained by an LTI model with an eigenvalue at
`i(k + ½)Ω`, here `Ω = 2ν`, `k = 0` (rule P½ needs no eigenvalue on `i(ℤ + ½)Ω`). -/
@[tmio T, powerlib_foundation] theorem rotation_mode {ν : ℝ} (hν : 0 < ν) :
    (∀ t, HasDerivAt (fun s => ![Real.cos (ν * s), Real.sin (ν * s)])
      (!![0, -ν; ν, 0] *ᵥ ![Real.cos (ν * t), Real.sin (ν * t)]) t) ∧
    (∀ t, ‖![Real.cos (ν * t), Real.sin (ν * t)]‖ ≤ 1) ∧
    (∀ t, ![Real.cos (ν * (t + Real.pi / ν)), Real.sin (ν * (t + Real.pi / ν))] =
      -![Real.cos (ν * t), Real.sin (ν * t)]) ∧
    (Linear.characteristicMatrix !![0, -ν; ν, 0] (ν * I)).det = 0 ∧
    ∀ n : ℕ, 0 < n →
      windowMean (Real.pi / ν) (fun t => (Real.cos (ν * t) : ℂ)) ν n = 1 / 2 := by
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, fun n hn => ?_⟩
  · have hA : !![0, -ν; ν, 0] *ᵥ ![Real.cos (ν * t), Real.sin (ν * t)] =
        ![-Real.sin (ν * t) * ν, Real.cos (ν * t) * ν] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hA, hasDerivAt_pi]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have := ((hasDerivAt_id t).const_mul ν).cos
      simp only [id, mul_one] at this
      simp only [Matrix.cons_val_zero]
      exact this
    · have := ((hasDerivAt_id t).const_mul ν).sin
      simp only [id, mul_one] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact this
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    fin_cases i
    · simpa using Real.abs_cos_le_one (ν * t)
    · simpa using Real.abs_sin_le_one (ν * t)
  · have e : ν * (t + Real.pi / ν) = ν * t + Real.pi := by field_simp
    ext i
    fin_cases i <;> simp [e, Real.cos_add_pi, Real.sin_add_pi]
  · simp only [Linear.characteristicMatrix, Linear.complexify, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply]
    simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hL : (0 : ℝ) < n * (Real.pi / ν) :=
      mul_pos (Nat.cast_pos.mpr hn) (div_pos Real.pi_pos hν)
    have hpt : ∀ x : ℝ, cexp (-(ν * I) * x) * (Real.cos (ν * x) : ℂ) =
        1 / 2 + cexp ((-2 * ν * I) * x) / 2 := fun x => by
      have h1 : cexp (-(ν * I) * x) * cexp (ν * x * I) = 1 := by
        rw [← Complex.exp_add, show -(ν * I) * (x : ℂ) + ν * x * I = 0 by ring, Complex.exp_zero]
      have h2 : cexp (-(ν * I) * x) * cexp (-(ν * x) * I) = cexp ((-2 * ν * I) * x) := by
        rw [← Complex.exp_add]; ring_nf
      push_cast
      rw [Complex.cos]
      linear_combination h1 / 2 + h2 / 2
    have hc : (-2 * ν * I : ℂ) ≠ 0 := by
      simp [hν0, Complex.I_ne_zero]
    have hint : ∫ x in (0 : ℝ)..n * (Real.pi / ν), cexp ((-2 * ν * I) * x) = 0 := by
      rw [integral_exp_mul_complex hc]
      have : cexp ((-2 * ν * I) * ((n * (Real.pi / ν) : ℝ) : ℂ)) = 1 := by
        rw [show (-2 * ν * I) * ((n * (Real.pi / ν) : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I)
          by push_cast; field_simp]
        exact Complex.exp_int_mul_two_pi_mul_I _
      rw [this]
      simp
    unfold windowMean
    rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_add
      intervalIntegrable_const (by
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)),
      intervalIntegral.integral_div, intervalIntegral.integral_div, hint,
      intervalIntegral.integral_const]
    have hL' : ((n : ℂ) * (Real.pi / ν : ℝ)) ≠ 0 := by exact_mod_cast hL.ne'
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [sub_zero, zero_div, add_zero, Complex.real_smul]
    push_cast at hL' ⊢
    field_simp

/-! ## Rule P½ for every LTI plant -/

@[tmio T, powerlib_foundation] private theorem cexp_halfInteger (hT : 0 < T) (k : ℤ) :
    cexp (-((((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I) * T) = -1 := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [show -((((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I) * (T : ℂ) =
      ((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * I) + Real.pi * I by push_cast; field_simp; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

/-- **Long-window means of an antiperiodic signal are its half-integer coefficients.** A
continuous `g` with `g(t + T) = −g(t)` (`t ≥ 0`) has, at `ν = (2k + 1)π/T = (k + ½)Ω` and for every
`n ≥ 1`, the mean content `windowMean T g ν n = c_{2k+1}(g)` over `[0, 2T]`. -/
@[tmio T, powerlib_foundation] theorem windowMean_antiperiodic (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (ha : ∀ t, 0 ≤ t → g (t + T) = -g t) (k : ℤ) {n : ℕ}
    (hn : 0 < n) :
    windowMean T (fun t => (g t : ℂ)) ((2 * k + 1) * Real.pi / T) n =
      coeff (mul_pos two_pos hT) g (2 * k + 1) := by
  have hgc : ContinuousOn (fun t => (g t : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  have hga : ∀ t, 0 ≤ t → ((g (t + T) : ℝ) : ℂ) = -1 * (g t : ℂ) := fun t ht => by
    rw [ha t ht]; push_cast; ring
  have hone : (-1 : ℂ) * cexp (-((((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I) * T) = 1 := by
    rw [cexp_halfInteger hT k]; ring
  rw [windowMean_eq_of_eq_one hT hgc hga hone hn,
    ← windowMean_eq_of_eq_one hT hgc hga hone two_pos, coeff_eq_integral, windowMean]
  congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun x _ => ?_
    congr 2
    simp only [kernelExp]
    push_cast
    field_simp

@[tmio T, powerlib_foundation] private theorem characteristicMatrix_sub_smul (A : Matrix ι ι ℝ)
    (ρ : ℝ) (s : ℂ) :
    Linear.characteristicMatrix (A - ρ • 1) s = Linear.characteristicMatrix A (ρ + s) := by
  ext i j
  simp only [Linear.characteristicMatrix, Linear.complexify, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs <;> simp
  ring


/-- **Rule P½ for every LTI plant (growing or sustained record).** Let a record `(u, y)` with a
`T`-periodic input (`u(t + T) = u(t)`, `t ≥ 0`) and an output that is nonzero on `[0, 2T]` and
satisfies `y(t + T) = −e^{ρT} y(t)` (`ρ ≥ 0`: a half-frequency record growing at the rate `ρ`;
`ρ = 0`: a sustained `T`-antiperiodic one) be explained by an LTI model `ẋ = A x + B u`,
`y = C x + D u` whose state grows at most like `e^{ρt}` (`‖e^{−ρt} x(t)‖ ≤ K`). Then `A` has an
eigenvalue on the line `ρ + i(ℤ + ½)Ω` (`Ω = 2π/T`): `det((ρ + i(2k + 1)π/T) I − A) = 0` for
some `k`. The normalized signals `e^{−ρt}(x, u, y)` obey the model `A − ρI`; the normalized
output is antiperiodic, so it has a nonzero half-integer coefficient
(`Subharmonic.antiperiodic_ne_zero_iff`), i.e. a persistent mean content at some `(k + ½)Ω`
(`windowMean_antiperiodic`), while the normalized input has none there
(`tendsto_windowMean_zero_of_norm_le`); rule P (`det_eq_zero_of_line`) does the rest. -/
@[tmio T, powerlib_foundation] theorem det_eq_zero_of_halfInteger [Fintype o] (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix o ι ℝ}
    {D : Matrix o κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {y : ℝ → o → ℝ}
    (hu : ContinuousOn u (Ici 0)) (huT : ∀ t, 0 ≤ t → u (t + T) = u t)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ‖Real.exp (-(ρ * t)) • x t‖ ≤ K)
    (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t)
    (hyT : ∀ t, 0 ≤ t → y (t + T) = -Real.exp (ρ * T) • y t)
    (hy0 : ∃ t ∈ Icc 0 (2 * T), y t ≠ 0) :
    ∃ k : ℤ, (Linear.characteristicMatrix A
      (ρ + (((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I)).det = 0 := by
  set e : ℝ → ℝ := fun t => Real.exp (-(ρ * t)) with he
  set xs : ℝ → ι → ℝ := fun t => e t • x t with hxs
  set us : ℝ → κ → ℝ := fun t => e t • u t with hus
  set ys : ℝ → o → ℝ := fun t => e t • y t with hys
  have hec : Continuous e := by fun_prop
  have hed : ∀ t, HasDerivAt e (-ρ * e t) t := fun t => by
    have h1 := (hasDerivAt_mul_const (x := t) (-ρ)).exp
    have hf : (fun s : ℝ => Real.exp (s * -ρ)) = e := by
      funext s; simp only [he]; congr 1; ring
    rw [hf] at h1
    convert h1 using 1
    simp only [he]
    rw [show t * -ρ = -(ρ * t) by ring]
    ring
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have husc : ContinuousOn us (Ici 0) := hec.continuousOn.smul hu
  have hxsd : ∀ t, 0 ≤ t → HasDerivAt xs ((A - ρ • 1) *ᵥ xs t + B *ᵥ us t) t := by
    intro t ht
    have := (hed t).smul (hx t ht)
    convert this using 1
    ext i
    simp only [hxs, hus, Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hys_eq : ∀ t, 0 ≤ t → ys t = C *ᵥ xs t + D *ᵥ us t := fun t ht => by
    simp only [hys, hxs, hus, hy t ht, Matrix.mulVec_smul, smul_add]
  have hysc : ContinuousOn ys (Ici 0) := by
    refine ContinuousOn.congr (f := fun t => C *ᵥ xs t + D *ᵥ us t) ?_ hys_eq
    exact ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn
        (hec.continuousOn.smul hxc)).add
      ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn husc)
  have hyse : ∀ t, 0 ≤ t → ys (t + T) = -ys t := fun t ht => by
    simp only [hys, he, hyT t ht, smul_smul]
    rw [mul_neg, ← Real.exp_add, neg_smul]
    congr 3
    ring
  -- a component that is nonzero on `[0, 2T]`, and its half-integer line
  obtain ⟨t₀, ht₀, hne⟩ := hy0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hysj : ys t₀ j ≠ 0 := by
    simp only [hys, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (Real.exp_pos _).ne' hj
  have hjc : ContinuousOn (fun t => ys t j) (Ici 0) := (continuous_apply j).comp_continuousOn hysc
  obtain ⟨k, hk⟩ := (ParametricResonance.Subharmonic.antiperiodic_ne_zero_iff hT
    (hjc.mono fun t ht => ht.1) (fun t ht => by rw [hyse t ht.1]; rfl)).mp
    ⟨t₀, ht₀, hysj⟩
  refine ⟨k, ?_⟩
  set ν : ℝ := (2 * k + 1) * Real.pi / T with hν
  have hY : ¬ Tendsto (meanVec T ys ν) atTop (𝓝 0) := by
    intro h
    have hj0 := (tendsto_pi_nhds.mp h) j
    have hconst : Tendsto (fun n => meanVec T ys ν n j) atTop
        (𝓝 (coeff (mul_pos two_pos hT) (fun t => ys t j) (2 * k + 1))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (windowMean_antiperiodic hT hjc (fun t ht => by rw [hyse t ht]; rfl) k hn).symm
    exact hk (tendsto_nhds_unique hconst hj0)
  have hU : Tendsto (meanVec T us ν) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro l
    have hr : ‖((Real.exp (-(ρ * T)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    refine tendsto_windowMean_zero_of_norm_le hT
      (Complex.continuous_ofReal.comp_continuousOn ((continuous_apply l).comp_continuousOn husc))
      hr (fun t ht => ?_) ?_
    · simp only [Function.comp_apply, hus, he, Pi.smul_apply, smul_eq_mul, huT t ht]
      push_cast
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · rw [cexp_halfInteger hT k]
      intro h
      have h' : ((Real.exp (-(ρ * T)) : ℝ) : ℂ) = -1 := by linear_combination -h
      have h'' : Real.exp (-(ρ * T)) = -1 := by exact_mod_cast h'
      linarith [Real.exp_pos (-(ρ * T))]
  have hK' : ∀ t, 0 ≤ t → ‖xs t‖ ≤ K := hK
  have := det_eq_zero_of_line hT husc hxsd hK' hys_eq hU hY
  rwa [characteristicMatrix_sub_smul] at this

/-- **Rule P½, time-varying verdict.** Within the linear class: a record as in
`det_eq_zero_of_halfInteger` produced by a model `ẋ = A(t) x + B(t) u`, `y = C(t) x + D(t) u`
whose frozen matrix `A(0)` has no eigenvalue on `ρ + i(ℤ + ½)Ω` comes from a time-varying model.
With `ρ = 0` this is the classification of a sustained `(k + ½)Ω`-record as parametric. -/
@[tmio T, powerlib_foundation] theorem timeVarying_of_halfInteger [Fintype o] (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {C : ℝ → Matrix o ι ℝ}
    {D : ℝ → Matrix o κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {y : ℝ → o → ℝ}
    (hu : ContinuousOn u (Ici 0)) (huT : ∀ t, 0 ≤ t → u (t + T) = u t)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ‖Real.exp (-(ρ * t)) • x t‖ ≤ K)
    (hy : ∀ t, 0 ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t)
    (hyT : ∀ t, 0 ≤ t → y (t + T) = -Real.exp (ρ * T) • y t)
    (hy0 : ∃ t ∈ Icc 0 (2 * T), y t ≠ 0)
    (hdet : ∀ k : ℤ, (Linear.characteristicMatrix (A 0)
      (ρ + (((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I)).det ≠ 0) :
    ∃ t, 0 ≤ t ∧ (A t ≠ A 0 ∨ B t ≠ B 0 ∨ C t ≠ C 0 ∨ D t ≠ D 0) := by
  by_contra hc
  push Not at hc
  have hx' : ∀ t, 0 ≤ t → HasDerivAt x (A 0 *ᵥ x t + B 0 *ᵥ u t) t := fun t ht => by
    rw [← (hc t ht).1, ← (hc t ht).2.1]; exact hx t ht
  have hy' : ∀ t, 0 ≤ t → y t = C 0 *ᵥ x t + D 0 *ᵥ u t := fun t ht => by
    rw [← (hc t ht).2.2.1, ← (hc t ht).2.2.2]; exact hy t ht
  obtain ⟨k, hk⟩ := det_eq_zero_of_halfInteger hT hρ hu huT hx' hK hy' hyT hy0
  exact hdet k hk

/-- **Rule P½ over an exact window.** A `2T`-periodic solution (`x(2T) = x(0)`) of
`ẋ = A x + B u` with a continuous `T`-periodic input is `T`-periodic on the window
(`x(t + T) = x(t)`, `t ∈ [0, T]`, hence so is every output `C x + D u`) whenever `A` has no
eigenvalue on `i(ℤ + ½)Ω`: the odd coefficients over `[0, 2T]` obey
`(i(2k + 1)π/T − A) c_{2k+1}(x) = B c_{2k+1}(u) = 0`
(`LTI.HarmonicTransfer.characteristicMatrix_mulVec_coeffVec`,
`Subharmonic.coeff_odd_eq_zero_iff`). -/
@[tmio T, powerlib_foundation] theorem halfPeriod_of_window (hT : 0 < T) {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Fin n → ℝ}
    {u : ℝ → Fin p → ℝ} (hu : Continuous u) (huT : Function.Periodic u T)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) (hper : x (2 * T) = x 0)
    (hdet : ∀ k : ℤ, (Linear.characteristicMatrix A
      ((((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I)).det ≠ 0) :
    ∀ t ∈ Icc 0 T, x (t + T) = x t := by
  have h2T := mul_pos two_pos hT
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hodd : ∀ i (k : ℤ), coeff h2T (fun t => x t i) (2 * k + 1) = 0 := by
    intro i k
    have hfreq : (((2 * k + 1 : ℤ) : ℂ) * (2 * Real.pi / (2 * T) : ℝ) * I) =
        (((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I := by
      have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      push_cast; field_simp
    have hdet' := hdet k
    rw [← hfreq] at hdet'
    have hu0 : HarmonicTransfer.coeffVec h2T u (2 * k + 1) = 0 := by
      funext l
      exact (ParametricResonance.Subharmonic.coeff_odd_eq_zero_iff hT
        ((continuous_apply l).comp hu).continuousOn).mpr (fun t _ => by
          simp only [Function.comp_apply, huT t]) k
    have := HarmonicTransfer.coeffVec_eq h2T hu hx hper hdet'
    rw [hu0, Matrix.mulVec_zero, Matrix.mulVec_zero] at this
    exact congrFun this i
  intro t ht
  funext i
  exact (ParametricResonance.Subharmonic.coeff_odd_eq_zero_iff hT
    ((continuous_apply i).comp hxc).continuousOn).mp (hodd i) t ht

end powerlib.LTI.FrequencyExclusion
