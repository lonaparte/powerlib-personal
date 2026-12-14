import theorem.ParametricResonance.AveragedHalfSpectrum

/-! # The averaged autocovariance of an arbitrary output near a Floquet multiplier

## Title
Towards the half-frequency spectrum of a general output `c · x` (the residual of
`AveragedSpectrum.half_frequency_avg_spectrum`, which treats the Floquet mode coordinate only):
the period-averaged lag autocovariance of the state splits, on every lag cell, into a part that is
geometric with ratio `μ` from period to period and a remainder bounded by `C ρᵏ` with an explicit
constant `C`, `ρ` the bound of the other Floquet multipliers.

## Scope
* Deterministic matrix analysis on `Fin n` (Frobenius norm), the setting of `AveragedSpectrum`:
  an abstract fundamental matrix `Φ` of `ẋ = A(t) x` (`A` continuous) with
  `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, `T`-periodic, constant noise intensity `K_c`; a multiplier `μ`
  with a right eigenvector `v` of `M = Φ(T, 0)`; the complementary decay
  `‖Mᵏ (I − v wᵀ)‖ ≤ K' ρᵏ` is a hypothesis (it holds with `wᵀv = 1`, `wᵀM = μwᵀ` and any `ρ`
  above the moduli of the other multipliers).
* Covariance level only. Not done: the spectral step for a general output (the half-frequency
  density of `c · x` as `2/(1 + μ) ∫₀ᵀ cᵀR̄ₘ(σ)c cos(πσ/T) dσ` plus the spectral weight of the
  remainder), and a remainder bound uniform as `μ → −1`: the constant `K⁵‖K_c‖/(2β)` contains
  the bound `K²‖K_c‖/(2β)` of the periodic covariance, which grows as the decay rate `β` of the
  whole system goes to `0`. The mode profile `R̄ₘ` is not reduced to a closed form: unlike the mode
  coordinate, its weight `c · Φ(t + σ, t)Φ(t, 0)v` varies along the period, so the brief's
  "`|c · v|²` times the mode-coordinate term" holds only when that weight is constant.
* Generic mathematics; no model family, no measured record.

## Source
Wave-14 brief H3b, item 2 (wave-14 report H3, item 2, "Not covered: an arbitrary fixed output");
W. A. Gardner, *Cyclostationarity in Communications and Signal Processing*, IEEE Press (1994);
S. Bittanti, P. Colaneri, *Periodic Systems: Filtering and Control*, Springer (2009); IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §3.6 (ambient records); ENTSO-E/WindEurope
Technical Group on Forced Oscillations Report (2026); `PeriodicCov.norm_pullbackCov_le`,
`LinearAlgebra.fund_cocycle`.

## Results
* `avgStateCov`, `modeStateProfile` — the averaged state autocovariance and the mode profile.
* `avgStateCov_split` — `‖R̄((k + 1)T + σ) − μᵏ R̄ₘ(σ)‖ ≤ K⁵ ‖K_c‖/(2β) · K' ρᵏ`.

## Corrections
None: an extension (the covariance-level decomposition for an arbitrary output).

## Family and connection conclusions
None: static evidence on linear periodic systems (second moments).
-/

noncomputable section
namespace powerlib.ParametricResonance.AveragedOutput

open MeasureTheory Set Filter Matrix Function
open powerlib.LinearAlgebra powerlib.Stochastic.PeriodicCov
open scoped Topology Matrix.Norms.Frobenius Interval

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
  {T μ : ℝ}

/-- `Φ(t + kT, s + kT) = Φ(t, s)` for `s ≤ t`. -/
@[tmio T, powerlib_foundation]
private theorem fund_shift (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s) (k : ℕ) {s t : ℝ}
    (hst : s ≤ t) : Φ (t + k * T) (s + k * T) = Φ t s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hper (s + k * T) (t + k * T) (by linarith)
    rw [show t + ((k + 1 : ℕ) : ℝ) * T = t + k * T + T by push_cast; ring,
      show s + ((k + 1 : ℕ) : ℝ) * T = s + k * T + T by push_cast; ring, h, ih]

/-- **The lag over `k + 1` periods.** For `t, σ ≥ 0`:
`Φ(t + (k + 1)T + σ, t) = Φ(t + σ, t) Φ(t, 0) Mᵏ Φ(T, t)`, `M = Φ(T, 0)`. -/
@[tmio T, powerlib_foundation]
private theorem fund_lag (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (hT : 0 ≤ T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s) (k : ℕ) {t σ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    Φ (t + ((k + 1) * T + σ)) t = Φ (t + σ) t * Φ t 0 * (Φ T 0) ^ k * Φ T t := by
  have hpow : ∀ j : ℕ, Φ (j * T) 0 = (Φ T 0) ^ j := by
    intro j
    induction j with
    | zero => simp [hΦ0]
    | succ j ih =>
      have h1 := fund_shift hper j (s := 0) (t := T) hT
      rw [zero_add, show T + j * T = ((j + 1 : ℕ) : ℝ) * T by push_cast; ring] at h1
      rw [← fund_cocycle hA hΦ hΦ0 _ (j * T) 0, h1, ih, pow_succ']
  have e1 : Φ (t + ((k + 1) * T + σ)) t = Φ (t + σ) t * Φ (t + (k + 1) * T) t := by
    rw [← fund_shift hper (k + 1) (s := t) (t := t + σ) (by linarith)]
    push_cast
    rw [show t + σ + (k + 1) * T = t + ((k + 1) * T + σ) by ring, fund_cocycle hA hΦ hΦ0]
  have e2 : Φ (t + (k + 1) * T) T = Φ t 0 * (Φ T 0) ^ k := by
    have hk : (0 : ℝ) ≤ k * T := by positivity
    have h := hper 0 (t + k * T) (by linarith)
    rw [show t + k * T + T = t + (k + 1) * T by ring, zero_add] at h
    have h2 := fund_shift hper k (s := 0) (t := t) ht
    rw [zero_add] at h2
    rw [h, ← fund_cocycle hA hΦ hΦ0 _ (k * T) 0, h2, hpow]
  rw [e1, ← fund_cocycle hA hΦ hΦ0 (t + (k + 1) * T) T t, e2]
  simp only [Matrix.mul_assoc]

/-- The period average `R̄(τ) = T⁻¹ ∫₀ᵀ Φ(t + τ, t) P̄(t) dt` of the lag-`τ` autocovariance of the
state in the periodic regime (`P̄ = pullbackCov Φ K_c`); an output `y = c · x` has the averaged
autocovariance `cᵀ R̄(τ) c`. -/
def avgStateCov (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin n) (Fin n) ℝ)
    (T τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, Φ (t + τ) t * pullbackCov Φ (fun _ => Kc) t

/-- The profile of the mode part: `R̄ₘ(σ) = T⁻¹ ∫₀ᵀ Φ(t + σ, t) Φ(t, 0) v wᵀ Φ(T, t) P̄(t) dt`. -/
def modeStateProfile (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (v w : Fin n → ℝ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  T⁻¹ • ∫ t in (0 : ℝ)..T,
    Φ (t + σ) t * Φ t 0 * vecMulVec v w * Φ T t * pullbackCov Φ (fun _ => Kc) t

/-- **The averaged autocovariance of every output: a period-geometric mode part plus a
geometrically small remainder.** Let `Φ` be a fundamental matrix of `ẋ = A(t) x` (`A` continuous)
with `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}` (`β > 0`), `T`-periodic, `M = Φ(T, 0)`, `M v = μ v`, and let
`‖Mᵏ (I − v wᵀ)‖ ≤ K' ρᵏ` for all `k` (for `wᵀ M = μ wᵀ`, `wᵀ v = 1`, `v wᵀ` is the spectral
projection of the multiplier `μ` and `ρ` any bound above the other multipliers). Then for every
`k ∈ ℕ` and `σ ≥ 0`:
`‖R̄((k + 1)T + σ) − μᵏ R̄ₘ(σ)‖ ≤ K⁵ ‖K_c‖/(2β) · K' ρᵏ`.
So for every output `c · x` the averaged autocovariance is `μᵏ cᵀR̄ₘ(σ)c` (ratio `μ` from period to
period, as the Floquet mode coordinate in `AveragedSpectrum`) up to a remainder decaying like
`ρᵏ` with an explicit constant. -/
@[tmio T, powerlib_foundation]
theorem avgStateCov_split (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (Kc : Matrix (Fin n) (Fin n) ℝ) {v w : Fin n → ℝ} (hv : Φ T 0 *ᵥ v = μ • v) {K' ρ : ℝ}
    (hρ : ∀ k : ℕ, ‖(Φ T 0) ^ k * (1 - vecMulVec v w)‖ ≤ K' * ρ ^ k) (k : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    ‖avgStateCov Φ Kc T ((k + 1) * T + σ) - μ ^ k • modeStateProfile Φ Kc T v w σ‖ ≤
      K ^ 5 * ‖Kc‖ / (2 * β) * (K' * ρ ^ k) := by
  set P := pullbackCov Φ (fun _ => Kc) with hP
  set M := Φ T 0 with hM
  have hK0 : 0 ≤ K := by
    have := hK 0 0 le_rfl
    rw [hΦ0, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hKle : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K := fun s t hst =>
    (hK s t hst).trans (mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2 (by nlinarith)))
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
      t).continuousAt
  have hPn : ∀ t, ‖P t‖ ≤ K ^ 2 * ‖Kc‖ / (2 * β) := fun t =>
    norm_pullbackCov_le hβ hK (q := ‖Kc‖) (fun _ => le_rfl) t
  have hc1 : Continuous fun z => Φ z 0 :=
    continuous_iff_continuousAt.2 fun z => (hΦ z 0).continuousAt
  have hcσ : Continuous fun t => Φ (t + σ) t := by
    have e : (fun t => Φ (t + σ) t) = fun t => Φ (t + σ) 0 * Φ 0 t := funext fun t =>
      (fund_cocycle hA hΦ hΦ0 _ 0 t).symm
    rw [e]
    exact (hc1.comp (continuous_id.add continuous_const)).mul
      (fund_continuous_snd hA hΦ hΦ0 0)
  have hcT : Continuous fun t => Φ T t := fund_continuous_snd hA hΦ hΦ0 T
  have hpowv : ∀ j : ℕ, M ^ j *ᵥ v = μ ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm]
  set E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    Φ (t + σ) t * Φ t 0 * (M ^ k * (1 - vecMulVec v w)) * Φ T t * P t with hE
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    Φ (t + σ) t * Φ t 0 * vecMulVec v w * Φ T t * P t with hG
  have hGc : Continuous G := by
    simp only [hG]; exact (((hcσ.mul hc1).mul continuous_const).mul hcT).mul hPc
  have hEc : Continuous E := by
    simp only [hE]; exact (((hcσ.mul hc1).mul continuous_const).mul hcT).mul hPc
  have hMv : M ^ k * vecMulVec v w = μ ^ k • vecMulVec v w := by
    rw [Matrix.mul_vecMulVec, hpowv k, Matrix.smul_vecMulVec]
  have hpt : ∀ t ∈ uIcc 0 T, Φ (t + ((k + 1) * T + σ)) t * P t = μ ^ k • G t + E t := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    rw [fund_lag hA hΦ hΦ0 hT.le hper k ht.1 hσ, hG, hE]
    simp only
    have hsum : μ ^ k • vecMulVec v w + M ^ k * (1 - vecMulVec v w) = M ^ k := by
      rw [Matrix.mul_sub, Matrix.mul_one, hMv]; abel
    rw [← hM]
    conv_lhs => rw [← hsum]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdiff : avgStateCov Φ Kc T ((k + 1) * T + σ) - μ ^ k • modeStateProfile Φ Kc T v w σ =
      T⁻¹ • ∫ t in (0 : ℝ)..T, E t := by
    rw [avgStateCov, modeStateProfile, ← hP, intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (f := fun t => μ ^ k • G t)
        ((hGc.const_smul (μ ^ k)).intervalIntegrable _ _)
        (hEc.intervalIntegrable _ _), intervalIntegral.integral_smul, smul_add, smul_comm]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT]
  have hb : ∀ t ∈ Ι (0 : ℝ) T, ‖E t‖ ≤ K ^ 5 * ‖Kc‖ / (2 * β) * (K' * ρ ^ k) := by
    intro t ht
    rw [uIoc_of_le hT.le] at ht
    have h1 := hKle t (t + σ) (by linarith)
    have h2 := hKle 0 t ht.1.le
    have h3 := hKle t T ht.2
    have h4 := hρ k
    have h5 := hPn t
    calc ‖E t‖ ≤ ‖Φ (t + σ) t‖ * ‖Φ t 0‖ * ‖M ^ k * (1 - vecMulVec v w)‖ * ‖Φ T t‖ * ‖P t‖ := by
          simp only [hE]
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ K * K * (K' * ρ ^ k) * K * (K ^ 2 * ‖Kc‖ / (2 * β)) := by
          have h0 : 0 ≤ K' * ρ ^ k := (norm_nonneg _).trans h4
          gcongr
      _ = K ^ 5 * ‖Kc‖ / (2 * β) * (K' * ρ ^ k) := by ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_pos hT] at hI
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, E t‖ ≤ T⁻¹ * (K ^ 5 * ‖Kc‖ / (2 * β) * (K' * ρ ^ k) * T) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = K ^ 5 * ‖Kc‖ / (2 * β) * (K' * ρ ^ k) := by field_simp

end powerlib.ParametricResonance.AveragedOutput

