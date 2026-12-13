import theorem.Signal.StroboscopicProny
import theorem.Signal.DominantRatio
import theorem.ParametricResonance.Signature

/-! # Ringdown: the Floquet multipliers from transient records

TR-110 estimates the modes of a system from ringdowns with Prony's method and classifies
start-ups by the slope of the log-increments of the peak-to-peak envelope. For a periodic (pumped)
system the free response is a sum of Floquet modes `e^{λt} p(t)` with `T`-periodic `p`, not of
exponentials. This module proves what a record identifies and how:
* stroboscopic samples are `x(kT) = Mᵏ x(0)` (`M` the monodromy matrix): every scalar output is a
  linear recurrence whose characteristic roots are multipliers, and Prony's method returns exactly
  the excited and observed multipliers (all of them, with multiplicity, when the monodromy pair is
  observable and the initial state cyclic);
* the stroboscopic ratio `y_{k+1}/y_k` converges to a strictly dominant multiplier with an
  explicit geometric error, also under bounded measurement errors; the dominant multiplier of a
  real record is real, and the sign pattern of the samples gives its sign;
* samples with `N h = m T` obey the `N`-step recurrence of `χ_{Mᵐ}`: Prony returns `N`-th roots
  of `μᵐ` (the Floquet exponent and its harmonics `λ + jΩ/m`, sampled), to be grouped by
  `w ↦ wᴺ`; two periods apart the sign of a negative multiplier is lost;
* the corrected start-up method `classifyStrobe`: a third verdict "parametric" when the
  stroboscopic ratio is negative and locally constant, the TR-110 verdict otherwise, and its
  soundness in the linear periodic class.

Model boundary.
* Linear `T`-periodic systems `ẋ = A(t) x` on `Fin n → ℝ` (`A` continuous, `T > 0`), free forward
  solutions (integral curves on `[0, ∞)`), scalar outputs `c x`; the monodromy matrix
  `M = Φ(T, 0)` (`Periodic.monodromy`) and its complexification. Records are exact samples or
  samples with bounded deterministic errors `|e_k| ≤ η`; Gaussian sample errors are treated in
  `theorem/ParametricResonance/RecordClassifierNoise.lean` (`classifyStrobe_add_eq`).
* Prony's method is the exact algebra of `Signal/Prony` and `Signal/StroboscopicProny`; the
  dominant-mode results assume a diagonalizable complexified monodromy matrix `V diag(μ) W`,
  `W V = 1`, and a simple strictly dominant mode of nonzero amplitude; for a defective (Jordan)
  multiplier the ratio error is exactly `μ b/(a + b k)`, order `1/k`
  (`DefectiveRingdown.ratio_jordan_error`, `DefectiveRingdown.defective_floquet_ratio`).
* The classifier reads three samples one pump period apart (known pump period `T`) and the TR-110
  slope `S` as an input; exact Floquet signals, periodic-plus-geometric signals and damped sines
  are treated as arbitrary real functions with the stated shift laws.
* Sampling steps commensurate with the period (`N h = m T`); for incommensurate steps the samples
  of a mode with infinitely many harmonics are not a finite exponential sum
  (`IncommensurateSampling.samples_not_expSum`).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.2 (start-up slope method,
verdicts natural/forced) and §3.3 (Prony analysis of ringdowns); ENTSO-E/WindEurope Technical
Group on Forced Oscillations, Report (2026) (oscillation detection from ringdown and start-up
records); G. Floquet (1883) and V. A. Yakubovich, V. M. Starzhinskii, "Linear Differential
Equations with Periodic Coefficients" (1975) (monodromy matrix, multipliers); J. F. Hauer,
C. J. Demeure, L. L. Scharf (1990) (Prony analysis of power-system responses); G. H. Golub,
C. F. Van Loan, "Matrix Computations" (power method) for the ratio estimator.

Results.
* `strobe_eq_pow`, `strobe_output` — `x(s + jT) = Φ(s, 0) Mʲ x(0)`; the stroboscopic record is
  the output `c Mᵏ x(0)` of the discrete monodromy system.
* `prony_floquet` — observable monodromy pair, cyclic `x(0)`: the order-`n` Prony polynomial of
  the stroboscopic record is `χ_M` and its roots are the multipliers.
* `prony_floquet_modal` — diagonalizable case: Prony returns exactly the excited and observed
  multipliers (the others are invisible: `StroboscopicProny.invisible_modes`).
* `ratio_floquet`, `ratio_floquet_noisy` — `|y_{k+1}/y_k − μ_c| ≤ C (ρ/|μ_c|)ᵏ` with
  `C = 2B(ρ + |μ_c|)/|b_c|`; with errors `|e_k| ≤ η` the bound gains `2(1 + |μ_c|)η/(|b_c||μ_c|ᵏ)`.
* `alternating_floquet` — a strictly dominant multiplier seen in a real record is real, the ratio
  converges to it, and the samples eventually alternate in sign iff it is negative.
* `strobe_ratio_floquet` — for a Floquet signal `x(t + T) = q x(t)` the stroboscopic ratio is `q`
  and the TR-110 slope of `LTI.StartUp.slope_floquet` is `ln |ratio|`.
* `alias_prediction`, `prony_alias_floquet` — `N h = m T`: the samples of every free solution obey
  `Σ_j χ_j s_{k+Nj} = 0` (`χ = χ_{Mᵐ}`); every root Prony returns satisfies `wᴺ = μᵐ` for a
  multiplier `μ`.
* `samples_floquet_alias`, `aliasMode_floquet` — the samples of one Floquet mode are the sum over
  the `N` roots `r ωʲ` of `Xᴺ − μᵐ`, and `r ωʲ = e^{(λ + jΩ/m) h}`, `λ = log μ / T`.
* `two_period_samples` — samples `2T` apart have the ratio `q² ≥ 0`.
* `Verdict`, `Verdict.ofStartUp`, `classifyStrobe`, `classifyStrobe_eq_parametric_iff`,
  `classifyStrobe_of_not` — the corrected method.
* `classifyStrobe_geometric`, `classifyStrobe_floquet`, `corrects_classify_floquet` — on a
  Floquet signal the verdict is "parametric" iff `q < 0`; a growing period-doubling start-up
  classified "natural" by TR-110 is classified "parametric".
* `classifyStrobe_shift`, `classifyStrobe_rotating`, `classifyStrobe_damped_sine` — a periodic
  part plus a geometric deviation with `q ≥ 0` (`τ ≤ 1`), and rotating samples `R rʲ sin(θ + jψ)`
  (`τ < sin²ψ`), are never classified "parametric".
* `classifyStrobe_coincident` — limitation: a mode locked at half the pump frequency is.
* `classifyStrobe_dominant`, `classifyStrobe_noisy`, `eventually_classifyStrobe`,
  `eventually_classifyStrobe_floquet` — with a relative error budget `x ≤ min(1/2, τ/20)` the
  verdict is "parametric" iff the dominant real multiplier is negative; on every free response
  with a strictly dominant multiplier this holds for all late samples.

Corrections.
* TR-110 §3.2 (`LTI.StartUp.classify_floquet`, `classify_floquet_eq_natural`): the slope `ln |q|`
  of a parametric start-up is classified "natural" and cannot be told from a natural start-up of
  the same growth. The stroboscopic ratio is `q` itself and its sign separates the two
  (`corrects_classify_floquet`); the third class is sound on free responses of linear periodic
  systems (`eventually_classifyStrobe_floquet`) and never fires on `T`-periodically forced
  start-ups or natural modes with `sin²(ωT) > τ`. It certifies a real negative multiplier relative
  to the pump, not the mechanism: a mode locked at `Ω/2`, natural or forced, is also
  "parametric" (`classifyStrobe_coincident`).
* TR-110 §3.3 (Prony on a uniformly sampled ringdown returns the modes): for a pumped system this
  holds for stroboscopic samples (`prony_floquet`, `prony_floquet_modal`); with `N h = m T` Prony
  returns `N`-th roots of `μᵐ`, up to `N` per multiplier, read as exponents `λ + jΩ/m`; only
  their `N`-th powers are meaningful (`prony_alias_floquet`). Non-stroboscopic sampling alone is
  not the obstruction to Prony's model: the samples are a finite exponential sum for every
  commensurate step (`samples_floquet_alias`); only incommensurate steps can break it.
-/

noncomputable section
namespace powerlib.ParametricResonance.Ringdown

open Matrix Polynomial Filter Topology Finset Function Complex
open powerlib.Periodic
open powerlib.Signal.Prony (expSum monicOfCoeffs pronyPoly prony_modes)
open powerlib.Signal.StroboscopicProny
open powerlib.Signal.DominantRatio
open powerlib.LTI.StartUp (peakToPeak olsSlope classify)
open scoped Matrix.Norms.Operator

/-! ## Stroboscopic samples of a free solution -/

section Strobe

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- **Stroboscopic samples of a free solution.** A forward solution of `ẋ = A(t) x` (`A`
continuous and `T`-periodic, `T > 0`) satisfies `x(s + jT) = Φ(s, 0) Mʲ x(0)` for `s ≥ 0`,
`M = Φ(T, 0)` the monodromy matrix; at `s = 0`, `x(jT) = Mʲ x(0)`. -/
@[tmio T, powerlib_foundation] theorem strobe_eq_pow (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0))
    {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    x (s + j * T) = transition A s 0 *ᵥ (monodromy A T 0 ^ j *ᵥ x 0) := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic hA hP hT
  have hΦ : ∀ j : ℕ, transition A (s + j * T) 0 = transition A s 0 * monodromy A T 0 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show s + ((j + 1 : ℕ) : ℝ) * T = (s + j * T) + T by push_cast; ring,
        transition_add_period_eq_mul hA hP hT
          (add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hT.le)), ih, pow_succ, Matrix.mul_assoc]
  rw [trajectory_eq hA hB hx _ (add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hT.le)), hΦ,
    ← Matrix.mulVec_mulVec]

/-- The stroboscopic output record `y_k = c x(kT)` of a free solution is the output
`c Mᵏ x(0)` of the discrete system of the (complexified) monodromy matrix. -/
@[tmio T, powerlib_foundation] theorem strobe_output (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0))
    (c : Fin n → ℝ) (k : ℕ) :
    algebraMap ℝ ℂ (c ⬝ᵥ x (k * T)) = powerOutput (algebraMap ℝ ℂ ∘ c)
      ((monodromy A T 0).map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ ∘ x 0) k := by
  have h := strobe_eq_pow hA hP hT hx le_rfl k
  simp only [zero_add, transition, LinearSystems.stateTransitionMatrix_self, one_mulVec] at h
  rw [h, powerOutput, RingHom.map_dotProduct]
  congr 1
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, Matrix.map_pow]

/-- **Prony on stroboscopic samples returns all the multipliers.** If the monodromy pair is
observable from the output row `c` and the initial state `x(0)` is cyclic (controllable pair),
the order-`n` Prony polynomial of the stroboscopic record `c x(kT)` is the characteristic
polynomial of the monodromy matrix, and its roots are exactly the Floquet multipliers (with
algebraic multiplicities, Jordan blocks included). -/
@[tmio T, powerlib_foundation] theorem prony_floquet (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0))
    {c : Fin n → ℝ}
    (hobs : LinearSystems.IsObservable (monodromy A T 0) (replicateRow (Fin 1) c))
    (hctrl : LinearSystems.IsControllable (monodromy A T 0) (replicateCol (Fin 1) (x 0)))
    {a : Fin n → ℂ}
    (ha : ∀ k : Fin n, ∑ j : Fin n, a j * algebraMap ℝ ℂ (c ⬝ᵥ x ((k + j : ℕ) * T)) =
      -algebraMap ℝ ℂ (c ⬝ᵥ x ((k + n : ℕ) * T))) :
    monicOfCoeffs a = (monodromy A T 0).charpoly.map (algebraMap ℝ ℂ) ∧
      ∀ w, w ∈ (monicOfCoeffs a).roots ↔
        w ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) := by
  have hs := strobe_output hA hP hT hx c
  simp only [hs] at ha
  rw [← charpoly_map]
  exact prony_charpoly ((isObservable_map_iff _ _ _).mpr hobs)
    ((isControllable_map_iff _ _ _).mpr hctrl) ha

/-- **Prony on stroboscopic samples: the excited and observed multipliers.** If the complexified
monodromy matrix is diagonalizable, `M = V diag(μ) W` with `W V = 1`, and `e` enumerates the modes
of nonzero amplitude `(c V)_i (W x(0))_i` (excited and observed), with distinct multipliers, the
order-`p` Prony polynomial of the stroboscopic record is `∏_j (X − μ_{e j})`: its roots are
exactly these multipliers, and it divides the characteristic polynomial. -/
@[tmio T, powerlib_foundation] theorem prony_floquet_modal (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W) {p : ℕ}
    {e : Fin p → Fin n} (he : Injective e)
    (hsupp : ∀ i, modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) i ≠ 0 ↔
      i ∈ Set.range e)
    (hμ : Injective (μ ∘ e)) {a : Fin p → ℂ}
    (ha : ∀ k : Fin p, ∑ j : Fin p, a j * algebraMap ℝ ℂ (c ⬝ᵥ x ((k + j : ℕ) * T)) =
      -algebraMap ℝ ℂ (c ⬝ᵥ x ((k + p : ℕ) * T))) :
    monicOfCoeffs a = pronyPoly (μ ∘ e) ∧
      (monicOfCoeffs a).roots = Multiset.map (μ ∘ e) univ.val ∧
        monicOfCoeffs a ∣ (monodromy A T 0).charpoly.map (algebraMap ℝ ℂ) := by
  have hs := strobe_output hA hP hT hx c
  simp only [hs, hM] at ha
  rw [← charpoly_map, hM]
  exact prony_modal hWV he hsupp hμ ha

@[tmio T, powerlib_foundation] private theorem floquet_record (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W) (i₀ : Fin n) {ρ : ℝ}
    (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) (k : ℕ) :
    ‖((c ⬝ᵥ x (k * T) : ℝ) : ℂ) -
        modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) i₀ * μ i₀ ^ k‖ ≤
      (∑ i ∈ univ.erase i₀, ‖modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) i‖) *
        ρ ^ k := by
  rw [show ((c ⬝ᵥ x (k * T) : ℝ) : ℂ) = algebraMap ℝ ℂ (c ⬝ᵥ x (k * T)) from rfl,
    strobe_output hA hP hT hx c k, hM, powerOutput_modal hWV]
  exact expSum_sub_dominant hρ k

/-- **The stroboscopic ratio estimates the dominant multiplier.** In the diagonalizable case
`M = V diag(μ) W`, let the mode `i₀` have nonzero amplitude `b_{i₀}` in the stroboscopic record
`y_k = c x(kT)` and every other multiplier modulus `≤ ρ`. Whenever
`2 B (ρ/|μ_{i₀}|)ᵏ ≤ |b_{i₀}|` (`B = Σ_{i ≠ i₀} |b_i|`), `y_k ≠ 0` and
`|y_{k+1}/y_k − μ_{i₀}| ≤ 2B(ρ + |μ_{i₀}|)/|b_{i₀}| · (ρ/|μ_{i₀}|)ᵏ`. -/
@[tmio T, powerlib_foundation] theorem ratio_floquet (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0))
    {c : Fin n → ℝ} {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) (hμ : μ i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) {k : ℕ}
    (hk : 2 * (∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ / ‖μ i₀‖) ^ k ≤ ‖b i₀‖) :
    c ⬝ᵥ x (k * T) ≠ 0 ∧
      ‖((c ⬝ᵥ x ((k + 1 : ℕ) * T) / c ⬝ᵥ x (k * T) : ℝ) : ℂ) - μ i₀‖ ≤
        2 * (∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ + ‖μ i₀‖) / ‖b i₀‖ * (ρ / ‖μ i₀‖) ^ k := by
  subst hb
  have hy := floquet_record hA hP hT hx (c := c) hWV hM i₀ hρ
  obtain ⟨h0, h1⟩ := ratio_error hy ha hμ hk
  refine ⟨fun h => h0 (by rw [h, Complex.ofReal_zero]), ?_⟩
  rwa [Complex.ofReal_div]

/-- **The same estimate under bounded measurement errors.** With measured samples
`c x(kT) + e_k`, `|e_k| ≤ η`: whenever `2(Bρᵏ + η) ≤ |b_{i₀}||μ_{i₀}|ᵏ` the measured ratio is
defined and `|ratio − μ_{i₀}| ≤ 2(B(ρ + |μ_{i₀}|)ρᵏ + (1 + |μ_{i₀}|)η)/(|b_{i₀}||μ_{i₀}|ᵏ)`; the
bound decays only while `|μ_{i₀}| > 1` (a growing start-up outruns a fixed error level). -/
@[tmio T, powerlib_foundation] theorem ratio_floquet_noisy (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) (hμ : μ i₀ ≠ 0) {ρ : ℝ} (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) {e : ℕ → ℝ} {η : ℝ}
    (he : ∀ k, |e k| ≤ η) {k : ℕ}
    (hk : 2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * ρ ^ k + η) ≤ ‖b i₀‖ * ‖μ i₀‖ ^ k) :
    c ⬝ᵥ x (k * T) + e k ≠ 0 ∧
      ‖(((c ⬝ᵥ x ((k + 1 : ℕ) * T) + e (k + 1)) / (c ⬝ᵥ x (k * T) + e k) : ℝ) : ℂ) - μ i₀‖ ≤
        2 * ((∑ i ∈ univ.erase i₀, ‖b i‖) * (ρ + ‖μ i₀‖) * ρ ^ k + (1 + ‖μ i₀‖) * η) /
          (‖b i₀‖ * ‖μ i₀‖ ^ k) := by
  subst hb
  have hy := floquet_record hA hP hT hx (c := c) hWV hM i₀ hρ
  have he' : ∀ k, ‖((e k : ℝ) : ℂ)‖ ≤ η := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact he k
  obtain ⟨h0, h1⟩ := ratio_error_noisy hy he' ha hμ hk
  refine ⟨fun h => h0 (by rw [← Complex.ofReal_add, h, Complex.ofReal_zero]), ?_⟩
  rwa [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_add]

@[tmio T, powerlib_foundation] private theorem floquet_real (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) (hρμ : ρ < ‖μ i₀‖) :
    (μ i₀).im = 0 ∧ (b i₀).re ≠ 0 ∧ ρ < |(μ i₀).re| ∧
      ∀ k : ℕ, |c ⬝ᵥ x (k * T) - (b i₀).re * (μ i₀).re ^ k| ≤
        (∑ i ∈ univ.erase i₀, ‖b i‖) * ρ ^ k := by
  subst hb
  have hy := floquet_record hA hP hT hx (c := c) hWV hM i₀ hρ
  have hlim := tendsto_ratio hy ha hρ0 hρμ
  have him : (μ i₀).im = 0 := by
    have h2 := (Complex.continuous_im.tendsto _).comp hlim
    have h3 : (Complex.im ∘ fun k : ℕ => ((c ⬝ᵥ x ((k + 1 : ℕ) * T) : ℝ) : ℂ) /
        ((c ⬝ᵥ x (k * T) : ℝ) : ℂ)) = fun _ => 0 := by
      funext k
      simp only [Function.comp_apply, ← Complex.ofReal_div, Complex.ofReal_im]
    rw [h3] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  set m := (μ i₀).re with hm
  have hμm : μ i₀ = (m : ℂ) := Complex.ext (by simp [hm]) (by simp [him])
  have hnorm : ‖μ i₀‖ = |m| := by rw [hμm, Complex.norm_real, Real.norm_eq_abs]
  have hu : ∀ k : ℕ, ‖((c ⬝ᵥ x (k * T) : ℝ) : ℂ) -
      modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) i₀ * (m : ℂ) ^ k‖ ≤
      (∑ i ∈ univ.erase i₀, ‖modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) i‖) *
        ρ ^ k := fun k => by rw [← hμm]; exact hy k
  obtain ⟨hbim, hbound⟩ := real_dominant (u := fun k : ℕ => c ⬝ᵥ x (k * T)) hu hρ0
    (hnorm ▸ hρμ)
  refine ⟨him, fun h => ha (Complex.ext (by simpa using h) (by simpa using hbim)),
    hnorm ▸ hρμ, hbound⟩

/-- **The sign of the dominant multiplier from the sign pattern.** Under the hypotheses of
`ratio_floquet` with `0 ≤ ρ < |μ_{i₀}|`, the dominant multiplier of a real record is real
(`Im μ_{i₀} = 0`), the ratio converges to it, and the stroboscopic samples eventually alternate
in sign exactly when it is negative (period doubling). -/
@[tmio T, powerlib_foundation] theorem alternating_floquet (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) (hρμ : ρ < ‖μ i₀‖) :
    (μ i₀).im = 0 ∧
      Tendsto (fun k : ℕ => c ⬝ᵥ x ((k + 1 : ℕ) * T) / c ⬝ᵥ x (k * T)) atTop
        (𝓝 (μ i₀).re) ∧
      ((∀ᶠ k in atTop, c ⬝ᵥ x ((k + 1 : ℕ) * T) * c ⬝ᵥ x (k * T) < 0) ↔ (μ i₀).re < 0) := by
  obtain ⟨him, hre, hρm, hbound⟩ := floquet_real hA hP hT hx hWV hM hb ha hρ0 hρ hρμ
  refine ⟨him, ?_, eventually_alternating_iff (u := fun k : ℕ => c ⬝ᵥ x (k * T)) hbound hre hρ0
    hρm⟩
  subst hb
  have hy := floquet_record hA hP hT hx (c := c) hWV hM i₀ hρ
  have hlim := (Complex.continuous_re.tendsto _).comp (tendsto_ratio hy ha hρ0 hρμ)
  refine hlim.congr fun k => ?_
  simp only [Function.comp_apply, ← Complex.ofReal_div, Complex.ofReal_re]

end Strobe

/-! ## Sub-period and multi-period sampling: aliasing -/

section Alias

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- **The recurrence of commensurate samples.** If the sampling step `h ≥ 0` satisfies
`N h = m T` (`m, N ∈ ℕ`), the samples `s_k = c x(s + kh)` (`s ≥ 0`) of any free solution obey the
`N`-step recurrence `Σ_j χ_j s_{k+Nj} = 0` of the characteristic polynomial `χ` of `Mᵐ`: the
record is a linear recurrence whose characteristic polynomial `χ(X^N)` has as roots the `N`-th
roots of the `m`-th powers of the multipliers. -/
@[tmio T, powerlib_foundation] theorem alias_prediction (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 < T) {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0))
    (c : Fin n → ℝ) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {m N : ℕ}
    (hmN : (N : ℝ) * h = m * T) (k : ℕ) :
    ∑ j ∈ range (n + 1), (monodromy A T 0 ^ m).charpoly.coeff j *
      c ⬝ᵥ x (s + (k + N * j : ℕ) * h) = 0 := by
  have hsk : 0 ≤ s + k * h := add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hh)
  have hterm : ∀ j : ℕ, c ⬝ᵥ x (s + (k + N * j : ℕ) * h) =
      powerOutput (c ᵥ* transition A (s + k * h) 0) (monodromy A T 0 ^ m) (x 0) j := by
    intro j
    have e : s + ((k + N * j : ℕ) : ℝ) * h = (s + k * h) + ((m * j : ℕ) : ℝ) * T := by
      push_cast
      linear_combination (j : ℝ) * hmN
    rw [e, strobe_eq_pow hA hP hT hx hsk, dotProduct_mulVec, pow_mul, powerOutput]
  simp only [hterm]
  simpa using charpoly_prediction (c ᵥ* transition A (s + k * h) 0) (monodromy A T 0 ^ m)
    (x 0) 0

/-- **What Prony returns on commensurate samples.** Let `N h = m T` (`m > 0`) and suppose the
samples `c x(s + kh)` of a free solution are an exponential sum `Σ_{i<p} b_i z_iᵏ` (distinct
`z_i`, nonzero `b_i`: Prony's model) and `a` solves the order-`p` Hankel system. Then Prony
returns the `z_i`, and every returned root `w` satisfies `wᴺ = μᵐ` for a Floquet multiplier `μ`:
the roots are not multipliers but `N`-th roots of their `m`-th powers, to be grouped by the map
`w ↦ wᴺ`. -/
@[tmio T, powerlib_foundation] theorem prony_alias_floquet (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) (c : Fin n → ℝ) {s h : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) {m N : ℕ} (hm : 0 < m) (hmN : (N : ℝ) * h = m * T) {p : ℕ}
    {b z : Fin p → ℂ} (hz : Injective z) (hb : ∀ i, b i ≠ 0)
    (hmodel : ∀ k : ℕ, ((c ⬝ᵥ x (s + k * h) : ℝ) : ℂ) = expSum b z k) {a : Fin p → ℂ}
    (ha : ∀ k : Fin p, ∑ j : Fin p, a j * ((c ⬝ᵥ x (s + (k + j : ℕ) * h) : ℝ) : ℂ) =
      -((c ⬝ᵥ x (s + (k + p : ℕ) * h) : ℝ) : ℂ)) :
    (monicOfCoeffs a).roots = Multiset.map z univ.val ∧
      ∀ w ∈ (monicOfCoeffs a).roots,
        ∃ μ ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)), w ^ N = μ ^ m := by
  simp only [hmodel] at ha
  obtain ⟨-, hroots⟩ := prony_modes hz hb ha
  refine ⟨hroots, fun w hw => ?_⟩
  rw [hroots, Multiset.mem_map] at hw
  obtain ⟨i, -, rfl⟩ := hw
  set P := (monodromy A T 0 ^ m).charpoly.map (algebraMap ℝ ℂ) with hPdef
  have hd : P.natDegree < n + 1 := by
    rw [hPdef, (charpoly_monic _).natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_self n
  have hP : ∀ k, ∑ j ∈ range (n + 1), P.coeff j * expSum b z (k + N * j) = 0 := by
    intro k
    have e := alias_prediction hA hP hT hx c hs hh hmN k
    calc ∑ j ∈ range (n + 1), P.coeff j * expSum b z (k + N * j)
        = ∑ j ∈ range (n + 1), (((monodromy A T 0 ^ m).charpoly.coeff j *
            c ⬝ᵥ x (s + (k + N * j : ℕ) * h) : ℝ) : ℂ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [hPdef, coeff_map, ← hmodel, Complex.ofReal_mul]
          rfl
      _ = 0 := by rw [← Complex.ofReal_sum, e, Complex.ofReal_zero]
  have hroot := expSum_annihilator hz hb hd hP i
  have hmem : z i ^ N ∈ spectrum ℂ (((monodromy A T 0).map (algebraMap ℝ ℂ)) ^ m) := by
    rw [← Matrix.map_pow, mem_spectrum_iff_isRoot_charpoly, charpoly_map]
    exact hroot
  rw [spectrum.map_pow_of_pos _ hm] at hmem
  obtain ⟨μ, hμ, hμw⟩ := hmem
  exact ⟨μ, hμ, hμw.symm⟩

@[tmio T, powerlib_foundation] private theorem floquet_iterate {z : ℝ → ℂ} {μ : ℂ}
    (hz : ∀ t, 0 ≤ t → z (t + T) = μ * z t) (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    z (t + m * T) = μ ^ m * z t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show t + ((m + 1 : ℕ) : ℝ) * T = (t + m * T) + T by push_cast; ring,
      hz _ (add_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hT)), ih, pow_succ]
    ring

/-- **The samples of one Floquet mode, `N h = m T`.** For a complex Floquet mode
`z(t + T) = μ z(t)` (`μ ≠ 0`, `t ≥ 0`), the samples `z(s + kh)` are exactly the exponential sum
over the `N` modes `r ωʲ`, `r = e^{m log μ / N}`, `ω = e^{2πi/N}` (`expSum_alias`), and
`rᴺ = μᵐ`. -/
@[tmio T, powerlib_foundation] theorem samples_floquet_alias {z : ℝ → ℂ} {μ : ℂ} (hμ : μ ≠ 0)
    (hz : ∀ t, 0 ≤ t → z (t + T) = μ * z t) (hT : 0 < T) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    {m N : ℕ} (hN : 0 < N) (hmN : (N : ℝ) * h = m * T) :
    cexp (m * Complex.log μ / N) ^ N = μ ^ m ∧
      (fun k : ℕ => z (s + k * h)) = expSum (aliasAmp (fun k : ℕ => z (s + k * h))
        (cexp (m * Complex.log μ / N)) N) (aliasMode (cexp (m * Complex.log μ / N)) N) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr : cexp (m * Complex.log μ / N) ^ N = μ ^ m := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hNc, Complex.exp_nat_mul, Complex.exp_log hμ]
  refine ⟨hr, expSum_alias hN (Complex.exp_ne_zero _) fun k => ?_⟩
  rw [hr, show s + ((k + N : ℕ) : ℝ) * h = (s + k * h) + m * T by
    push_cast; linear_combination hmN]
  exact floquet_iterate hz hT.le (add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hh)) m

/-- **The alias roots are the sampled Floquet exponents.** With `h = mT/N` and
`λ = log μ / T`, the `j`-th mode `r ωʲ` of `samples_floquet_alias` is `e^{(λ + jΩ/m) h}`,
`Ω = 2π/T`; for `m = 1` these are the Floquet exponent and its harmonics `λ + jΩ`, `j < N`. -/
@[tmio T, powerlib_foundation] theorem aliasMode_floquet (μ : ℂ) (hT : T ≠ 0) {h : ℝ} {m N : ℕ}
    (hm : m ≠ 0) (hN : N ≠ 0) (hmN : (N : ℝ) * h = m * T) (j : Fin N) :
    aliasMode (cexp (m * Complex.log μ / N)) N j =
      cexp ((Complex.log μ / T + 2 * Real.pi * I * (j : ℕ) / (m * T)) * h) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hh : (h : ℂ) = m * T / N := by
    rw [eq_div_iff hNc, mul_comm]
    exact_mod_cast hmN
  rw [aliasMode, ← Complex.exp_nat_mul, ← Complex.exp_add, hh]
  congr 1
  field_simp

/-- **Multi-period sampling loses the sign.** Samples of a real Floquet signal
`x(t + T) = q x(t)` taken two periods apart have the ratio `q² ≥ 0`: `x(s + 2T) x(s) ≥ 0`, so the
sign of a negative multiplier (period doubling) is invisible at `h = 2T`. -/
@[tmio T, powerlib_foundation] theorem two_period_samples {x : ℝ → ℝ} {q : ℝ}
    (hx : ∀ t, 0 ≤ t → x (t + T) = q * x t) (hT : 0 ≤ T) {s : ℝ} (hs : 0 ≤ s) :
    x (s + 2 * T) = q ^ 2 * x s ∧ 0 ≤ x (s + 2 * T) * x s := by
  have h1 := hx s hs
  have h2 := hx (s + T) (by linarith)
  rw [show s + T + T = s + 2 * T by ring, h1] at h2
  refine ⟨by rw [h2]; ring, ?_⟩
  rw [h2]
  nlinarith [sq_nonneg (q * x s)]

end Alias

/-! ## Exact Floquet signals: the ratio sharpens the TR-110 slope -/

section Exact

variable {x : ℝ → ℝ} {T q : ℝ}

/-- **The stroboscopic ratio of a Floquet signal is the multiplier.** For a real Floquet signal
`x(t + T) = q x(t)` (`t ≥ 0`) and `x(s) ≠ 0`, `s ≥ 0`, `T ≥ 0`, every ratio of samples one period
apart is `q` itself; under the hypotheses of `LTI.StartUp.slope_floquet`, the TR-110 slope
(`ln |q|`) is the logarithm of its modulus: the ratio keeps the sign that the slope discards. -/
@[tmio T, powerlib_foundation] theorem strobe_ratio_floquet (hT : 0 < T) (hq : 1 < |q|)
    (hc : ContinuousOn x (Set.Icc 0 T)) (hx : ∀ t, 0 ≤ t → x (t + T) = q * x t)
    (hne : ∃ t ∈ Set.Icc 0 T, x t ≠ 0) {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s)
    (hxs : x s ≠ 0) (k : ℕ) :
    x (s + (k + 1 : ℕ) * T) / x (s + k * T) = q ∧
      Real.log |x (s + (k + 1 : ℕ) * T) / x (s + k * T)| =
        olsSlope (Finset.Icc 1 N) (fun i : ℕ => (i : ℝ)) (fun i : ℕ =>
          Real.log (peakToPeak x (i * T) ((i + 1) * T) - peakToPeak x ((i - 1) * T) (i * T))) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hq
  have hpow : ∀ k : ℕ, x (s + k * T) = q ^ k * x s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show s + ((k + 1 : ℕ) : ℝ) * T = (s + k * T) + T by push_cast; ring,
        hx _ (add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hT.le)), ih, pow_succ]
      ring
  have hratio : x (s + (k + 1 : ℕ) * T) / x (s + k * T) = q := by
    rw [hpow, hpow, pow_succ, div_eq_iff (mul_ne_zero (pow_ne_zero _ hq0) hxs)]
    ring
  exact ⟨hratio, by rw [hratio, LTI.StartUp.slope_floquet hT hq hc hx hne hN]⟩

end Exact

/-! ## The corrected start-up method -/

section Classifier

/-- Verdicts of the corrected start-up method: the TR-110 classes and the third class
`parametric`. -/
inductive Verdict
  | natural
  | forced
  | parametric
  | undecided
  deriving DecidableEq

/-- The TR-110 verdicts as verdicts of the corrected method. -/
def Verdict.ofStartUp : LTI.StartUp.Verdict → Verdict
  | .natural => .natural
  | .forced => .forced
  | .undecided => .undecided

@[tmio T, powerlib_foundation] theorem Verdict.ofStartUp_ne_parametric
    (v : LTI.StartUp.Verdict) : Verdict.ofStartUp v ≠ .parametric := by
  cases v <;> simp [Verdict.ofStartUp]

/-- **The corrected start-up method.** From three samples `y₀, y₁, y₂` taken one pump period
apart and the TR-110 slope `S`: "parametric" if the stroboscopic ratio is negative (`y₁ y₀ < 0`)
and locally constant (`|y₁² − y₀ y₂| ≤ τ y₁²`, tolerance `τ`); otherwise the TR-110 verdict
`classify ε S` (TR-110 §3.2). -/
def classifyStrobe (ε τ S y₀ y₁ y₂ : ℝ) : Verdict :=
  if y₁ * y₀ < 0 ∧ |y₁ ^ 2 - y₀ * y₂| ≤ τ * y₁ ^ 2 then .parametric
  else Verdict.ofStartUp (classify ε S)

@[tmio T, powerlib_foundation] theorem classifyStrobe_eq_parametric_iff (ε τ S y₀ y₁ y₂ : ℝ) :
    classifyStrobe ε τ S y₀ y₁ y₂ = .parametric ↔
      y₁ * y₀ < 0 ∧ |y₁ ^ 2 - y₀ * y₂| ≤ τ * y₁ ^ 2 := by
  unfold classifyStrobe
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    exact Verdict.ofStartUp_ne_parametric _

@[tmio T, powerlib_foundation] theorem classifyStrobe_of_not {ε τ S y₀ y₁ y₂ : ℝ}
    (h : ¬ (y₁ * y₀ < 0 ∧ |y₁ ^ 2 - y₀ * y₂| ≤ τ * y₁ ^ 2)) :
    classifyStrobe ε τ S y₀ y₁ y₂ = Verdict.ofStartUp (classify ε S) := by
  unfold classifyStrobe
  simp only [h, ↓reduceIte]

/-- **Exactly geometric samples.** If `y₁ = q y₀`, `y₂ = q y₁`, `y₀ ≠ 0` and `τ ≥ 0`, the verdict
is "parametric" exactly when `q < 0`, and for `q ≥ 0` it is the TR-110 verdict. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_geometric {y₀ y₁ y₂ q τ : ℝ}
    (h1 : y₁ = q * y₀) (h2 : y₂ = q * y₁) (h0 : y₀ ≠ 0) (hτ : 0 ≤ τ) (ε S : ℝ) :
    (classifyStrobe ε τ S y₀ y₁ y₂ = .parametric ↔ q < 0) ∧
      (0 ≤ q → classifyStrobe ε τ S y₀ y₁ y₂ = Verdict.ofStartUp (classify ε S)) := by
  have hy0 : 0 < y₀ ^ 2 := by positivity
  have hprod : y₁ * y₀ = q * y₀ ^ 2 := by rw [h1]; ring
  have hD : y₁ ^ 2 - y₀ * y₂ = 0 := by rw [h2, h1]; ring
  refine ⟨?_, fun hq => classifyStrobe_of_not fun h => ?_⟩
  · rw [classifyStrobe_eq_parametric_iff, hprod, hD, abs_zero]
    constructor
    · rintro ⟨h, -⟩
      by_contra hq
      have hq' := not_lt.mp hq
      nlinarith
    · intro hq
      exact ⟨by nlinarith, by positivity⟩
  · rw [hprod] at h
    nlinarith [h.1]

/-- **Soundness on Floquet signals.** For a real Floquet signal `x(t + T) = q x(t)` (`t ≥ 0`),
sampled at `s, s + T, s + 2T` (`s ≥ 0`, `T ≥ 0`, `x(s) ≠ 0`, `τ ≥ 0`), the verdict is
"parametric" exactly when the multiplier is negative, and the TR-110 verdict when `q ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_floquet {x : ℝ → ℝ} {T q : ℝ}
    (hx : ∀ t, 0 ≤ t → x (t + T) = q * x t) (hT : 0 ≤ T) {s : ℝ} (hs : 0 ≤ s)
    (hxs : x s ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) (ε S : ℝ) :
    (classifyStrobe ε τ S (x s) (x (s + T)) (x (s + 2 * T)) = .parametric ↔ q < 0) ∧
      (0 ≤ q → classifyStrobe ε τ S (x s) (x (s + T)) (x (s + 2 * T)) =
        Verdict.ofStartUp (classify ε S)) := by
  have h2 := hx (s + T) (by linarith)
  rw [show s + T + T = s + 2 * T by ring] at h2
  exact classifyStrobe_geometric (hx s hs) h2 hxs hτ ε S

/-- **How the method corrects `LTI.StartUp.classify_floquet` (TR-110 §3.2).** A growing
period-doubling start-up (`q < −1`) receives the TR-110 verdict "natural" whenever
`ε < ln |q|`; the corrected method classifies it "parametric" from any three samples one period
apart. -/
@[tmio T, powerlib_foundation] theorem corrects_classify_floquet {x : ℝ → ℝ} {T q : ℝ}
    (hT : 0 < T) (hq : q < -1) (hc : ContinuousOn x (Set.Icc 0 T))
    (hx : ∀ t, 0 ≤ t → x (t + T) = q * x t) (hne : ∃ t ∈ Set.Icc 0 T, x t ≠ 0) {ε τ : ℝ}
    (hε : 0 ≤ ε) (hεq : ε < Real.log |q|) (hτ : 0 ≤ τ) {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : 0 ≤ s) (hxs : x s ≠ 0) :
    let S := olsSlope (Finset.Icc 1 N) (fun i : ℕ => (i : ℝ)) (fun i : ℕ =>
      Real.log (peakToPeak x (i * T) ((i + 1) * T) - peakToPeak x ((i - 1) * T) (i * T)))
    classify ε S = .natural ∧
      classifyStrobe ε τ S (x s) (x (s + T)) (x (s + 2 * T)) = .parametric := by
  intro S
  have hq1 : 1 < |q| := by rw [abs_of_neg (by linarith)]; linarith
  exact ⟨(LTI.StartUp.classify_floquet hT hq1 hc hx hne hε hN).2.mpr hεq,
    (classifyStrobe_floquet hx hT.le hs hxs hτ ε S).1.mpr (by linarith)⟩

/-- **A periodic part plus a geometric deviation is never parametric.** If `w` is `T`-periodic
and `x(t + T) − w(t + T) = q (x(t) − w(t))` with `q ≥ 0` (a forced start-up with a `T`-periodic
forcing, `LTI.StartUpForced`), then for `τ ≤ 1` the verdict is the TR-110 verdict at every
start `s`. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_shift {x w : ℝ → ℝ} {T q : ℝ}
    (hw : Periodic w T) (hsh : ∀ t, x (t + T) - w (t + T) = q * (x t - w t)) (hq : 0 ≤ q)
    {τ : ℝ} (hτ : τ ≤ 1) (s ε S : ℝ) :
    classifyStrobe ε τ S (x s) (x (s + T)) (x (s + 2 * T)) =
      Verdict.ofStartUp (classify ε S) := by
  refine classifyStrobe_of_not fun ⟨h1, h2⟩ => ?_
  have e1 : x (s + T) = w s + q * (x s - w s) := by
    have := hsh s
    rw [hw s] at this
    linarith
  have e2 : x (s + 2 * T) = w s + q * (q * (x s - w s)) := by
    have := hsh (s + T)
    rw [show s + T + T = s + 2 * T by ring, show s + 2 * T = (s + T) + T by ring, hw (s + T),
      hw s, e1] at this
    rw [show s + 2 * T = (s + T) + T by ring]
    linarith
  have key : x s * x (s + 2 * T) = (1 + q) * (x (s + T) * x s) - q * x s ^ 2 := by
    rw [e1, e2]; ring
  have hneg : x s * x (s + 2 * T) < 0 := by
    rw [key]
    nlinarith [sq_nonneg (x s)]
  have hD : x (s + T) ^ 2 < x (s + T) ^ 2 - x s * x (s + 2 * T) := by linarith
  have hle := (le_abs_self _).trans h2
  nlinarith [sq_nonneg (x (s + T))]

/-- **Rotating samples are never parametric.** Samples `y_j = R rʲ sin(θ + jψ)` (`R, r ≠ 0`; a
damped natural mode `R e^{σt} sin(ωt + φ)` with `r = e^{σT}`, `ψ = ωT`, or the real part of a
complex multiplier `r e^{iψ}`) have `y₁² − y₀y₂ = R²r² sin²ψ`; for `τ < sin²ψ` the verdict is the
TR-110 verdict. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_rotating {y₀ y₁ y₂ R r θ ψ τ : ℝ}
    (hR : R ≠ 0) (hr : r ≠ 0) (h0 : y₀ = R * Real.sin θ) (h1 : y₁ = R * r * Real.sin (θ + ψ))
    (h2 : y₂ = R * r ^ 2 * Real.sin (θ + 2 * ψ)) (hτ : τ < Real.sin ψ ^ 2) (ε S : ℝ) :
    classifyStrobe ε τ S y₀ y₁ y₂ = Verdict.ofStartUp (classify ε S) := by
  refine classifyStrobe_of_not fun ⟨hp, hle⟩ => ?_
  have hs1 : Real.sin θ = Real.sin (θ + ψ) * Real.cos ψ - Real.cos (θ + ψ) * Real.sin ψ := by
    rw [← Real.sin_sub, add_sub_cancel_right]
  have hs2 : Real.sin (θ + 2 * ψ) =
      Real.sin (θ + ψ) * Real.cos ψ + Real.cos (θ + ψ) * Real.sin ψ := by
    rw [← Real.sin_add]; ring_nf
  have hD : y₁ ^ 2 - y₀ * y₂ = R ^ 2 * r ^ 2 * Real.sin ψ ^ 2 := by
    rw [h0, h1, h2, hs1, hs2]
    linear_combination (-(R ^ 2 * r ^ 2 * Real.sin (θ + ψ) ^ 2)) * Real.sin_sq_add_cos_sq ψ +
      (R ^ 2 * r ^ 2 * Real.sin ψ ^ 2) * Real.sin_sq_add_cos_sq (θ + ψ)
  have hRr : 0 < R ^ 2 * r ^ 2 := by positivity
  have hy1 : y₁ ^ 2 ≤ R ^ 2 * r ^ 2 := by
    rw [h1, mul_pow, mul_pow]
    nlinarith [Real.sin_sq_le_one (θ + ψ)]
  have hy1pos : 0 < y₁ ^ 2 := by
    have : y₁ ≠ 0 := fun h => by rw [h, zero_mul] at hp; exact lt_irrefl 0 hp
    positivity
  rw [hD, abs_of_nonneg (by positivity)] at hle
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · have : τ * y₁ ^ 2 ≤ τ * (R ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left hy1 hτ0
    nlinarith
  · nlinarith [sq_nonneg (Real.sin ψ)]

/-- **A damped natural mode is never parametric unless it is locked to half the pump
frequency.** For `x(t) = R e^{σt} sin(ωt + φ)`, `R ≠ 0`, and `τ < sin²(ωT)`, the verdict at
every start `s` is the TR-110 verdict. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_damped_sine {x : ℝ → ℝ} {R σ ω φ T τ : ℝ}
    (hx : ∀ t, x t = R * Real.exp (σ * t) * Real.sin (ω * t + φ)) (hR : R ≠ 0)
    (hτ : τ < Real.sin (ω * T) ^ 2) (s ε S : ℝ) :
    classifyStrobe ε τ S (x s) (x (s + T)) (x (s + 2 * T)) =
      Verdict.ofStartUp (classify ε S) := by
  refine classifyStrobe_rotating (R := R * Real.exp (σ * s)) (r := Real.exp (σ * T))
    (θ := ω * s + φ) (ψ := ω * T) (mul_ne_zero hR (Real.exp_pos _).ne') (Real.exp_pos _).ne'
    (hx s) ?_ ?_ hτ ε S
  · rw [hx, show σ * (s + T) = σ * s + σ * T by ring, Real.exp_add,
      show ω * (s + T) + φ = ω * s + φ + ω * T by ring]
    ring
  · rw [hx, show σ * (s + 2 * T) = σ * s + σ * T + σ * T by ring, Real.exp_add, Real.exp_add,
      show ω * (s + 2 * T) + φ = ω * s + φ + 2 * (ω * T) by ring]
    ring

/-- **Limitation: locking at half the pump frequency.** A damped or growing natural mode with
`ωT = π` (or any `T`-antiperiodic forced response) satisfies `x(t + T) = −e^{σT} x(t)` and is
classified "parametric": the verdict means "real negative multiplier relative to the pump" and
needs a separate attribution test. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_coincident {x : ℝ → ℝ} {R σ ω φ T τ : ℝ}
    (hx : ∀ t, x t = R * Real.exp (σ * t) * Real.sin (ω * t + φ)) (hR : R ≠ 0)
    (hωT : ω * T = Real.pi) (hτ : 0 ≤ τ) {s : ℝ} (hs : Real.sin (ω * s + φ) ≠ 0) (ε S : ℝ) :
    classifyStrobe ε τ S (x s) (x (s + T)) (x (s + 2 * T)) = .parametric := by
  have hshift : ∀ t, x (t + T) = -Real.exp (σ * T) * x t := by
    intro t
    rw [hx, hx, show σ * (t + T) = σ * t + σ * T by ring, Real.exp_add,
      show ω * (t + T) + φ = ω * t + φ + Real.pi by rw [← hωT]; ring, Real.sin_add_pi]
    ring
  have hxs : x s ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero hR (Real.exp_pos _).ne') hs
  have h2 := hshift (s + T)
  rw [show s + T + T = s + 2 * T by ring] at h2
  exact (classifyStrobe_geometric (hshift s) h2 hxs hτ ε S).1.mpr
    (neg_neg_of_pos (Real.exp_pos _))

/-- **Soundness under a relative error budget (one dominant real mode).** If three successive
samples satisfy `|u_j − a mʲ| ≤ x |a| |m|ʲ` (`j = k, k+1, k+2`; `a, m ≠ 0`), with `x ≤ 1/2` and
`20 x ≤ τ`, the verdict is "parametric" exactly when `m < 0`, and the TR-110 verdict when
`m > 0`. The budget covers the other modes and measurement errors. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_dominant {u : ℕ → ℝ} {a m x τ : ℝ}
    {k : ℕ} (ha : a ≠ 0) (hm : m ≠ 0) (hx : x ≤ 1 / 2) (hxτ : 20 * x ≤ τ)
    (h0 : |u k - a * m ^ k| ≤ x * (|a| * |m| ^ k))
    (h1 : |u (k + 1) - a * m ^ (k + 1)| ≤ x * (|a| * |m| ^ (k + 1)))
    (h2 : |u (k + 2) - a * m ^ (k + 2)| ≤ x * (|a| * |m| ^ (k + 2))) (ε S : ℝ) :
    (classifyStrobe ε τ S (u k) (u (k + 1)) (u (k + 2)) = .parametric ↔ m < 0) ∧
      (0 < m → classifyStrobe ε τ S (u k) (u (k + 1)) (u (k + 2)) =
        Verdict.ofStartUp (classify ε S)) := by
  have hL : ∀ j : ℕ, 0 < |a| * |m| ^ j := fun j =>
    mul_pos (abs_pos.mpr ha) (pow_pos (abs_pos.mpr hm) j)
  have hstrict : ∀ j : ℕ, x * (|a| * |m| ^ j) < |a| * |m| ^ j := fun j => by
    nlinarith [hL j]
  have sr := sign_ratio (u := u) (h0.trans_lt (hstrict k)) (h1.trans_lt (hstrict (k + 1)))
  have gd := geomDefect_le ha hm hx h0 h1 h2
  have hD : |u (k + 1) ^ 2 - u k * u (k + 2)| ≤ τ * u (k + 1) ^ 2 :=
    gd.trans (mul_le_mul_of_nonneg_right hxτ (sq_nonneg _))
  refine ⟨?_, fun hm0 => classifyStrobe_of_not fun h => ?_⟩
  · rw [classifyStrobe_eq_parametric_iff]
    exact ⟨fun h => sr.1.mp h.1, fun h => ⟨sr.1.mpr h, hD⟩⟩
  · exact lt_asymm h.1 (sr.2.mpr hm0)

/-- **Soundness under bounded measurement errors.** If `|u_j − a mʲ| ≤ Bρʲ` (other modes) and
the measured samples are `u_j + e_j`, `|e_j| ≤ η`, and `Bρʲ + η ≤ x |a| |m|ʲ` for
`j = k, k+1, k+2` with `x ≤ 1/2`, `20 x ≤ τ`, the verdict on the measured samples is
"parametric" exactly when `m < 0`. -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_noisy {u e : ℕ → ℝ} {a m B ρ η x τ : ℝ}
    {k : ℕ} (hu : ∀ j, |u j - a * m ^ j| ≤ B * ρ ^ j) (he : ∀ j, |e j| ≤ η) (ha : a ≠ 0)
    (hm : m ≠ 0) (hx : x ≤ 1 / 2) (hxτ : 20 * x ≤ τ)
    (hbudget : ∀ j, k ≤ j → j ≤ k + 2 → B * ρ ^ j + η ≤ x * (|a| * |m| ^ j)) (ε S : ℝ) :
    classifyStrobe ε τ S (u k + e k) (u (k + 1) + e (k + 1)) (u (k + 2) + e (k + 2)) =
      .parametric ↔ m < 0 := by
  have hj : ∀ j, k ≤ j → j ≤ k + 2 → |(u j + e j) - a * m ^ j| ≤ x * (|a| * |m| ^ j) := by
    intro j hkj hjk
    calc |(u j + e j) - a * m ^ j| = |(u j - a * m ^ j) + e j| := by ring_nf
      _ ≤ |u j - a * m ^ j| + |e j| := abs_add_le _ _
      _ ≤ B * ρ ^ j + η := add_le_add (hu j) (he j)
      _ ≤ x * (|a| * |m| ^ j) := hbudget j hkj hjk
  exact (classifyStrobe_dominant (u := fun j => u j + e j) ha hm hx hxτ
    (hj k le_rfl (by omega)) (hj (k + 1) (by omega) (by omega)) (hj (k + 2) (by omega) le_rfl)
    ε S).1

/-- **Eventual soundness on a record with one dominant real mode.** If
`|u_k − a mᵏ| ≤ Bρᵏ` with `a ≠ 0`, `0 ≤ ρ < |m|` and `τ > 0`, then for all large `k` the verdict
on `u_k, u_{k+1}, u_{k+2}` is "parametric" exactly when `m < 0`. -/
@[tmio T, powerlib_foundation] theorem eventually_classifyStrobe {u : ℕ → ℝ} {a m B ρ : ℝ}
    (hu : ∀ k, |u k - a * m ^ k| ≤ B * ρ ^ k) (ha : a ≠ 0) (hρ : 0 ≤ ρ) (hρm : ρ < |m|)
    {τ : ℝ} (hτ : 0 < τ) (ε S : ℝ) :
    ∀ᶠ k in atTop,
      (classifyStrobe ε τ S (u k) (u (k + 1)) (u (k + 2)) = .parametric ↔ m < 0) := by
  have hm0 : 0 < |m| := hρ.trans_lt hρm
  have hm : m ≠ 0 := abs_pos.mp hm0
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hB : 0 ≤ B := by
    have := hu 0
    simp only [pow_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  set r := ρ / |m| with hr
  have hr0 : 0 ≤ r := div_nonneg hρ hm0.le
  have hr1 : r ≤ 1 := (div_le_one hm0).mpr hρm.le
  have hlim : Tendsto (fun k : ℕ => B / |a| * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 ((div_lt_one hm0).mpr hρm)).const_mul
      (B / |a|)
  have hpos : 0 < min (1 / 2) (τ / 20) := lt_min (by norm_num) (by linarith)
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with k hk
  have hbound : ∀ j, k ≤ j → |u j - a * m ^ j| ≤ (B / |a| * r ^ k) * (|a| * |m| ^ j) := by
    intro j hkj
    have hρj : ρ ^ j = r ^ j * |m| ^ j := by
      rw [hr, div_pow, div_mul_cancel₀ _ (pow_pos hm0 j).ne']
    have hrj : r ^ j ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1 hkj
    calc |u j - a * m ^ j| ≤ B * ρ ^ j := hu j
      _ = B * r ^ j * |m| ^ j := by rw [hρj]; ring
      _ ≤ B * r ^ k * |m| ^ j := by gcongr
      _ = (B / |a| * r ^ k) * (|a| * |m| ^ j) := by field_simp
  exact (classifyStrobe_dominant ha hm ((le_of_lt hk).trans (min_le_left _ _))
    (by linarith [(le_of_lt hk).trans (min_le_right _ _)]) (hbound k le_rfl)
    (hbound (k + 1) (by omega)) (hbound (k + 2) (by omega)) ε S).1

end Classifier

/-! ## Soundness in the linear periodic class -/

section Soundness

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}

/-- **The corrected method on free responses.** Under the hypotheses of `alternating_floquet`
(diagonalizable monodromy, a mode `i₀` of nonzero amplitude whose multiplier strictly dominates
the others, `0 ≤ ρ < |μ_{i₀}|`) and `τ > 0`, the verdict on the stroboscopic samples
`c x(kT), c x((k+1)T), c x((k+2)T)` is eventually "parametric" exactly when the dominant
multiplier is negative. -/
@[tmio T, powerlib_foundation] theorem eventually_classifyStrobe_floquet (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (vecField A) (Set.Ici 0)) {c : Fin n → ℝ}
    {V W : Matrix (Fin n) (Fin n) ℂ} {μ b : Fin n → ℂ} (hWV : W * V = 1)
    (hM : (monodromy A T 0).map (algebraMap ℝ ℂ) = V * diagonal μ * W)
    (hb : modalAmp (algebraMap ℝ ℂ ∘ c) V W (algebraMap ℝ ℂ ∘ x 0) = b) {i₀ : Fin n}
    (ha : b i₀ ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) (hρμ : ρ < ‖μ i₀‖)
    {τ : ℝ} (hτ : 0 < τ) (ε S : ℝ) :
    ∀ᶠ k : ℕ in atTop, (classifyStrobe ε τ S (c ⬝ᵥ x (k * T)) (c ⬝ᵥ x ((k + 1 : ℕ) * T))
      (c ⬝ᵥ x ((k + 2 : ℕ) * T)) = .parametric ↔ (μ i₀).re < 0) := by
  obtain ⟨-, hre, hρm, hbound⟩ := floquet_real hA hP hT hx hWV hM hb ha hρ0 hρ hρμ
  exact eventually_classifyStrobe (u := fun k : ℕ => c ⬝ᵥ x (k * T)) hbound hre hρ0 hρm hτ ε S

end Soundness

end powerlib.ParametricResonance.Ringdown
