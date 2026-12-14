import theorem.ParametricResonance.AveragedHalfSpectrum

/-! # The averaged autocovariance of an arbitrary output near a Floquet multiplier

## Title
The half-frequency spectrum of a general output `c · x` (the residual of
`AveragedSpectrum.half_frequency_avg_spectrum`, which treats the Floquet mode coordinate only):
the period-averaged lag autocovariance of the state splits, on every lag cell, into a part that is
geometric with ratio `μ` from period to period and a remainder bounded by `C ρᵏ` with an explicit
constant `C`, `ρ` the bound of the other Floquet multipliers; summed over the lag cells, the
spectral density of `c · x` at the pump half frequency is a first-cell term plus the mode term
`−(2/(1 + μ)) ∫₀ᵀ cᵀR̄ₘ(σ)c cos(πσ/T) dσ`, up to `2T |c|² C K'/(1 − ρ)`; and the mode term is
`κ Q/(1 + μ)²` (`κ → 1` as `μ → −1`, `Q` the output–mode coupling) up to `O(1/(1 + μ))` once the
cross covariance of the mode with the output is bounded, so the mode dominates as `μ → −1`.

## Scope
* Deterministic matrix analysis on `Fin n` (Frobenius norm), the setting of `AveragedSpectrum`:
  an abstract fundamental matrix `Φ` of `ẋ = A(t) x` (`A` continuous) with
  `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, `T`-periodic, constant noise intensity `K_c`; a multiplier `μ`
  with a right eigenvector `v` of `M = Φ(T, 0)`; the complementary decay
  `‖Mᵏ (I − v wᵀ)‖ ≤ K' ρᵏ` is a hypothesis (it holds with `wᵀv = 1`, `wᵀM = μwᵀ` and any `ρ`
  above the moduli of the other multipliers).
* The remainder bounds are not uniform as `μ → −1`: the constant `K⁵‖K_c‖/(2β)` contains
  the bound `K²‖K_c‖/(2β)` of the periodic covariance, which grows as the decay rate `β` of the
  whole system goes to `0` (and `β ≤ −ln|μ|/T`, so `1/β ≥ T/(1 + μ)` roughly); the dominance
  statement therefore assumes `β ≥ b(1 + μ)` in its reading, and counts these terms as
  `O(1/(1 + μ))`. The mode profile `R̄ₘ` is not reduced to a closed form: unlike the mode
  coordinate, its weight `c · Φ(t + σ, t)Φ(t, 0)v` varies along the period, so the brief's
  "`|c · v|²` times the mode-coordinate term" holds only when that weight is constant; the
  `1/(1 + μ)²` coefficient is the coupling `Q`, a double integral of that weight against the
  injected noise `g`.
* The uniform complementary bound is a hypothesis: `|x(t)| ≤ B` for the cross covariance
  `x(t) = uₜᵀP̄(t)(I − Πₜ)ᵀc` of the mode with the output (`modeCrossCov`). It would follow, with
  `B` uniform in `μ`, from the Stein series `P̄(t) = ∑ⱼ Mₜʲ G_t (Mₜʲ)ᵀ` projected on the
  complement (`‖Mₜʲ(I − Πₜ)‖ ≤ K² K' ρʲ⁻¹`), which is not formalized. `Q > 0` is not derived
  either (it is the output's coupling to the mode; it vanishes when the output does not see the
  mode).
* Generic mathematics; no model family, no measured record.

## Source
Wave-14 brief H3b, item 2 (wave-14 report H3, item 2, "Not covered: an arbitrary fixed output");
wave-14 brief H3c, items 1–2 (report H3b, item 2: "the spectral step", "a bound uniform as
`μ → −1`");
W. A. Gardner, *Cyclostationarity in Communications and Signal Processing*, IEEE Press (1994);
S. Bittanti, P. Colaneri, *Periodic Systems: Filtering and Control*, Springer (2009); IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §3.6 (ambient records); ENTSO-E/WindEurope
Technical Group on Forced Oscillations Report (2026); `PeriodicCov.norm_pullbackCov_le`,
`LinearAlgebra.fund_cocycle`, `AveragedSpectrum.integral_Ioi_geometric_approx`,
`AveragedSpectrum.spectralDensity_abs`, `AveragedSpectrum.mode_stein`.

## Results
* `avgStateCov`, `modeStateProfile` — the averaged state autocovariance and the mode profile.
* `avgStateCov_split` — `‖R̄((k + 1)T + σ) − μᵏ R̄ₘ(σ)‖ ≤ K⁵ ‖K_c‖/(2β) · K' ρᵏ`.
* `half_frequency_output_spectrum` — `cᵀR̄(|·|)c` is integrable and
  `S̄(π/T) = 2 ∫₀ᵀ cᵀR̄(σ)c cos(πσ/T) dσ − (2/(1 + μ)) ∫₀ᵀ cᵀR̄ₘ(σ)c cos(πσ/T) dσ + E`,
  `|E| ≤ 2T · cᵀc · K⁵‖K_c‖/(2β) · K'/(1 − ρ)`.
* `outputModeWeight`, `modeInjection`, `modeCrossCov`, `outputModeCoupling` — the mode weight
  `h(s) = c · Φ(s, 0)v` of the output, the noise `g(t)` injected into the mode over one period,
  the cross covariance `x(t)` of the mode with the output, and the coupling
  `Q = ∫₀ᵀ cos(πσ/T) T⁻¹ ∫₀ᵀ h(t + σ) h(t) g(t) dt dσ`.
* `half_frequency_output_dominance` — for `wᵀM = μwᵀ` and `|x| ≤ B` on `[0, T]`:
  `|S̄(π/T) − κ Q/(1 + μ)²| ≤ (2/(1 + μ)) T |c| K |v| B + 2T cᵀc K³‖K_c‖/(2β)(1 + K²K'/(1 − ρ))`,
  `κ = −2/(μ(1 − μ))`: the mode term grows like `1/(1 + μ)²`, the rest like `1/(1 + μ)`.

## Corrections
* Wave-14 brief H3c, item 1, wrote the mode term as `(2/(1 + μ)) ∫₀ᵀ cᵀR̄ₘ(σ)c cos(πσ/T) dσ`.
  On the cell `[(k + 1)T, (k + 2)T)` the weight `cos(πτ/T)` has the sign `(−1)ᵏ⁺¹`, so the cells
  sum to `−1/(1 + μ)` times the profile integral, and the lag cell `[0, T)` (not covered by the
  split) enters as its own term `2 ∫₀ᵀ cᵀR̄(σ)c cos(πσ/T) dσ`.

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

/-! ## The half-frequency spectrum of an output -/

/-- `|cᵀ X v| ≤ |c| ‖X‖ |v|` (Euclidean norms of the vectors, Frobenius norm of `X`). -/
@[tmio T, powerlib_foundation]
private theorem abs_dotProduct_mulVec_le_frob (X : Matrix (Fin n) (Fin n) ℝ) (c v : Fin n → ℝ) :
    |c ⬝ᵥ (X *ᵥ v)| ≤ √(c ⬝ᵥ c) * ‖X‖ * √(v ⬝ᵥ v) := by
  have he : c ⬝ᵥ (X *ᵥ v) = (replicateRow Unit c * X * replicateCol Unit v) () () := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.replicateRow_vecMul]
    simp [Matrix.mul_apply, dotProduct]
  have hn : ∀ M : Matrix Unit Unit ℝ, |M () ()| = ‖M‖ := fun M => by
    rw [frobenius_norm_def]
    simp only [Fintype.sum_unique, Real.norm_eq_abs]
    rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.sqrt_sq_eq_abs, abs_abs]
  have hl : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ = √(u ⬝ᵥ u) := fun u => by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [he, hn, ← hl, ← hl, ← frobenius_norm_replicateRow (ι := Unit),
    ← frobenius_norm_replicateCol (ι := Unit)]
  exact (frobenius_norm_mul _ _).trans (by gcongr; exact frobenius_norm_mul _ _)

/-- `τ ↦ ∫₀ᵀ Φ(t + τ, t) Y(t) dt` is continuous for continuous `Y`. -/
@[tmio T, powerlib_foundation]
private theorem continuous_lagIntegral (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} (hY : Continuous Y) :
    Continuous fun τ => ∫ t in (0 : ℝ)..T, Φ (t + τ) t * Y t := by
  have hc1 : Continuous fun z => Φ z 0 :=
    continuous_iff_continuousAt.2 fun z => (hΦ z 0).continuousAt
  have e : (fun p : ℝ × ℝ => Φ (p.2 + p.1) p.2 * Y p.2) =
      fun p => Φ (p.2 + p.1) 0 * Φ 0 p.2 * Y p.2 := funext fun p => by
    rw [fund_cocycle hA hΦ hΦ0]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun τ t => Φ (t + τ) t * Y t) ?_ 0 T
  show Continuous fun p : ℝ × ℝ => Φ (p.2 + p.1) p.2 * Y p.2
  rw [e]
  exact ((hc1.comp (continuous_snd.add continuous_fst)).mul
    ((fund_continuous_snd hA hΦ hΦ0 0).comp continuous_snd)).mul (hY.comp continuous_snd)

/-- **The half-frequency spectrum of an arbitrary output: the mode term plus an explicit
remainder.** In the setting of `avgStateCov_split` (`M v = μ v`,
`‖Mᵏ (I − v wᵀ)‖ ≤ K' ρᵏ`), with `|μ| < 1` and `0 ≤ ρ < 1`, let `y = c · x` be any output and
`r(τ) = cᵀR̄(τ)c` its period-averaged autocovariance, `r_m(σ) = cᵀR̄ₘ(σ)c`. Then `r(|·|)` is
integrable and its spectral density at the pump half frequency `π/T` is
`S̄(π/T) = 2 ∫₀ᵀ r(σ) cos(πσ/T) dσ − (2/(1 + μ)) ∫₀ᵀ r_m(σ) cos(πσ/T) dσ + E`,
`|E| ≤ 2T · |c|² C K'/(1 − ρ)`, `C = K⁵‖K_c‖/(2β)` the constant of `avgStateCov_split`
(`|c|² = cᵀc`, `K'/(1 − ρ) = K' ∑ₖ ρᵏ`). The first term is the lag cell `[0, T)`, the second
the cells `[(k + 1)T, (k + 2)T)` summed geometrically (`cos` alternates, ratio `−μ`). -/
@[tmio T, powerlib_foundation]
theorem half_frequency_output_spectrum (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (Kc : Matrix (Fin n) (Fin n) ℝ) {v w : Fin n → ℝ} (hv : Φ T 0 *ᵥ v = μ • v) (hμ : |μ| < 1)
    {K' ρ : ℝ} (hρ : ∀ k : ℕ, ‖(Φ T 0) ^ k * (1 - vecMulVec v w)‖ ≤ K' * ρ ^ k)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (c : Fin n → ℝ) :
    Integrable (fun τ => c ⬝ᵥ (avgStateCov Φ Kc T |τ| *ᵥ c)) ∧
      ‖Stochastic.Periodogram.spectralDensity (fun τ => c ⬝ᵥ (avgStateCov Φ Kc T |τ| *ᵥ c))
          (Real.pi / T) -
        (((2 * ∫ σ in (0 : ℝ)..T, c ⬝ᵥ (avgStateCov Φ Kc T σ *ᵥ c) * Real.cos (Real.pi / T * σ))
          - 2 / (1 + μ) * ∫ σ in (0 : ℝ)..T,
            c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) * Real.cos (Real.pi / T * σ) : ℝ) : ℂ)‖ ≤
      2 * T * ((c ⬝ᵥ c) * (K ^ 5 * ‖Kc‖ / (2 * β)) * K' / (1 - ρ)) := by
  set r : ℝ → ℝ := fun τ => c ⬝ᵥ (avgStateCov Φ Kc T τ *ᵥ c) with hrdef
  set rm : ℝ → ℝ := fun σ => c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) with hrmdef
  set C := K ^ 5 * ‖Kc‖ / (2 * β) with hC
  set ω := Real.pi / T with hω
  have hPc : Continuous (pullbackCov Φ fun _ => Kc) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
      t).continuousAt
  have hc1 : Continuous fun z => Φ z 0 :=
    continuous_iff_continuousAt.2 fun z => (hΦ z 0).continuousAt
  have hrc : Continuous r := by
    have h := (continuous_lagIntegral (T := T) hA hΦ hΦ0 hPc).const_smul T⁻¹
    exact continuous_const.dotProduct (h.matrix_mulVec continuous_const)
  have hrmc : Continuous rm := by
    have hY : Continuous fun t => Φ t 0 * vecMulVec v w * Φ T t *
        pullbackCov Φ (fun _ => Kc) t :=
      ((hc1.mul continuous_const).mul (fund_continuous_snd hA hΦ hΦ0 T)).mul hPc
    have h := (continuous_lagIntegral (T := T) hA hΦ hΦ0 hY).const_smul T⁻¹
    have e : (fun σ => modeStateProfile Φ Kc T v w σ) = fun σ => T⁻¹ • ∫ t in (0 : ℝ)..T,
        Φ (t + σ) t * (Φ t 0 * vecMulVec v w * Φ T t * pullbackCov Φ (fun _ => Kc) t) :=
      funext fun σ => by simp only [modeStateProfile, Matrix.mul_assoc]
    have h' : Continuous fun σ => modeStateProfile Φ Kc T v w σ := by rw [e]; exact h
    exact continuous_const.dotProduct (h'.matrix_mulVec continuous_const)
  -- the cell remainder
  have hD : ∀ (k : ℕ) σ, 0 ≤ σ → |r (T + k * T + σ) - μ ^ k * rm σ| ≤
      (c ⬝ᵥ c) * C * (K' * ρ ^ k) := fun k σ hσ => by
    have hs := avgStateCov_split hA hΦ hΦ0 hβ hK hT hper Kc hv hρ k hσ
    have e : r (T + k * T + σ) - μ ^ k * rm σ = c ⬝ᵥ ((avgStateCov Φ Kc T ((k + 1) * T + σ) -
        μ ^ k • modeStateProfile Φ Kc T v w σ) *ᵥ c) := by
      rw [hrdef, hrmdef]; simp only
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, show T + k * T + σ = (k + 1) * T + σ by ring]
    rw [e]
    have hcc : 0 ≤ c ⬝ᵥ c := by simpa using dotProduct_self_star_nonneg c
    refine (abs_dotProduct_mulVec_le_frob _ c c).trans ?_
    rw [mul_right_comm, Real.mul_self_sqrt hcc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hcc
  have hDs : Summable fun k : ℕ => (c ⬝ᵥ c) * C * (K' * ρ ^ k) :=
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left K').mul_left _
  have hDt : ∑' k : ℕ, (c ⬝ᵥ c) * C * (K' * ρ ^ k) = (c ⬝ᵥ c) * C * K' / (1 - ρ) := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring
  have hcell : ∀ {g : ℝ → ℝ}, Continuous g → ∀ k : ℕ,
      IntegrableOn g (Ico (T + k * T) (T + (k + 1) * T)) := fun hg k =>
    hg.integrableOn_Icc.mono_set Ico_subset_Icc_self
  -- integrability of `r`
  obtain ⟨hrT, -⟩ := AveragedSpectrum.integral_Ioi_geometric_approx hT hμ hrmc T
    (hcell hrc) hDs (fun k σ h0 _ => hD k σ h0)
  have hIoc : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn g (Ioc 0 T) := fun hg =>
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr0 : IntegrableOn r (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le]; exact (hIoc hrc).union hrT
  obtain ⟨hRi, hS⟩ := AveragedSpectrum.spectralDensity_abs hr0 ω
  refine ⟨hRi, ?_⟩
  -- the cosine-weighted cells
  have hμ' : |-μ| < 1 := by rwa [abs_neg]
  have hgc : Continuous fun τ => r τ * Real.cos (ω * τ) := by fun_prop
  obtain ⟨hfT, hbound⟩ := AveragedSpectrum.integral_Ioi_geometric_approx
    (f := fun τ => r τ * Real.cos (ω * τ)) (φ := fun σ => -(rm σ * Real.cos (ω * σ))) hT hμ'
    (by fun_prop) T (hcell hgc) hDs (fun k σ h0 _ => by
      have e : r (T + k * T + σ) * Real.cos (ω * (T + k * T + σ)) -
          (-μ) ^ k * -(rm σ * Real.cos (ω * σ)) =
          (-1) ^ (k + 1) * Real.cos (ω * σ) * (r (T + k * T + σ) - μ ^ k * rm σ) := by
        rw [show ω * (T + k * T + σ) = ω * σ + ((k + 1 : ℕ) : ℝ) * Real.pi by
          rw [hω]; push_cast; field_simp; ring, Real.cos_add_nat_mul_pi, neg_pow]
        ring
      rw [e, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (hD k σ h0))
  have hsplit : ∫ x in Ioi 0, r x * Real.cos (ω * x) =
      (∫ σ in (0 : ℝ)..T, r σ * Real.cos (ω * σ)) + ∫ x in Ioi T, r x * Real.cos (ω * x) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hIoc hgc) hfT, intervalIntegral.integral_of_le hT.le]
  rw [hS, hsplit, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← hDt]
  rw [intervalIntegral.integral_neg, sub_neg_eq_add] at hbound
  have e : 2 * ((∫ σ in (0 : ℝ)..T, r σ * Real.cos (ω * σ)) +
      ∫ x in Ioi T, r x * Real.cos (ω * x)) - (2 * (∫ σ in (0 : ℝ)..T,
        r σ * Real.cos (ω * σ)) - 2 / (1 + μ) * ∫ σ in (0 : ℝ)..T, rm σ * Real.cos (ω * σ)) =
      2 * ((∫ x in Ioi T, r x * Real.cos (ω * x)) -
        -(∫ σ in (0 : ℝ)..T, rm σ * Real.cos (ω * σ)) / (1 + μ)) := by ring
  rw [e, abs_mul, abs_two]
  linarith

/-! ## Dominance of the mode term as `μ → −1` -/

/-- `h(s) = c · Φ(s, 0) v`: the weight of the Floquet mode `v` in the output `c · x` at time `s`
(on `[0, T]` the mode is `Φ(s, 0) v`, and `h(s + T) = μ h(s)`). -/
def outputModeWeight (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (v c : Fin n → ℝ) (s : ℝ) : ℝ :=
  c ⬝ᵥ (Φ s 0 *ᵥ v)

/-- `g(t) = uₜᵀ G_t uₜ`, `uₜ = Φ(T, t)ᵀ w`, `G_t = ∫_t^{t+T} Φ(t + T, s) K_c Φ(t + T, s)ᵀ ds`:
the noise injected into the Floquet mode over one period from phase `t`. -/
def modeInjection (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  (w ᵥ* Φ T t) ⬝ᵥ ((∫ s in t..(t + T), Φ (t + T) s * Kc * (Φ (t + T) s)ᵀ) *ᵥ (w ᵥ* Φ T t))

/-- The cross covariance `x(t) = uₜᵀ P̄(t) c − μ⁻¹ h(t) uₜᵀ P̄(t) uₜ` of the mode coordinate with
the output; for `wᵀv = 1` it is `uₜᵀ P̄(t) (I − Πₜ)ᵀ c`, `Πₜ = μ⁻¹ Φ(t, 0) v uₜᵀ` the spectral
projection of the multiplier at phase `t`: the covariance of the mode with the complementary
part of the output. -/
def modeCrossCov (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin n) (Fin n) ℝ)
    (T μ : ℝ) (v w c : Fin n → ℝ) (t : ℝ) : ℝ :=
  (w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ c) - μ⁻¹ * outputModeWeight Φ v c t *
    ((w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ (w ᵥ* Φ T t)))

/-- The output–mode coupling
`Q = ∫₀ᵀ cos(πσ/T) T⁻¹ ∫₀ᵀ h(t + σ) h(t) g(t) dt dσ`: the coefficient of the `1/(1 + μ)²` law
for the output `c · x`. -/
def outputModeCoupling (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (v w c : Fin n → ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..T, Real.cos (Real.pi / T * σ) * (T⁻¹ * ∫ t in (0 : ℝ)..T,
    outputModeWeight Φ v c (t + σ) * outputModeWeight Φ v c t * modeInjection Φ Kc T w t)

/-- `X ↦ cᵀ X d` as a continuous linear map. -/
private def bilinL (c d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => c ⬝ᵥ (X *ᵥ d)
      map_add' := fun X Y => by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun a X => by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }

/-- The output profile of the mode part: `cᵀR̄ₘ(σ)c = T⁻¹ ∫₀ᵀ h(t + σ) uₜᵀ P̄(t) c dt`. -/
@[tmio T, powerlib_foundation]
private theorem output_modeStateProfile (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (Kc : Matrix (Fin n) (Fin n) ℝ) (v w c : Fin n → ℝ) (σ : ℝ) :
    c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) = T⁻¹ * ∫ t in (0 : ℝ)..T,
      outputModeWeight Φ v c (t + σ) * ((w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ c)) := by
  have hPc : Continuous (pullbackCov Φ fun _ => Kc) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
      t).continuousAt
  have hc1 : Continuous fun z => Φ z 0 :=
    continuous_iff_continuousAt.2 fun z => (hΦ z 0).continuousAt
  have hcσ : Continuous fun t => Φ (t + σ) t := by
    have e : (fun t => Φ (t + σ) t) = fun t => Φ (t + σ) 0 * Φ 0 t := funext fun t =>
      (fund_cocycle hA hΦ hΦ0 _ 0 t).symm
    rw [e]
    exact (hc1.comp (continuous_id.add continuous_const)).mul (fund_continuous_snd hA hΦ hΦ0 0)
  have hF : Continuous fun t => Φ (t + σ) t * Φ t 0 * vecMulVec v w * Φ T t *
      pullbackCov Φ (fun _ => Kc) t :=
    (((hcσ.mul hc1).mul continuous_const).mul (fund_continuous_snd hA hΦ hΦ0 T)).mul hPc
  have hcomm := (bilinL c c).intervalIntegral_comp_comm (hF.intervalIntegrable (μ := volume) 0 T)
  rw [modeStateProfile, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have e2 : ∀ M, bilinL c c M = c ⬝ᵥ (M *ᵥ c) := fun M => rfl
  rw [← e2]
  refine hcomm.symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
  show c ⬝ᵥ ((Φ (t + σ) t * Φ t 0 * vecMulVec v w * Φ T t * pullbackCov Φ (fun _ => Kc) t) *ᵥ
    c) = outputModeWeight Φ v c (t + σ) * ((w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ c))
  rw [outputModeWeight, fund_cocycle hA hΦ hΦ0, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMulVec_mul,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    ← Matrix.dotProduct_mulVec, mul_comm]

/-- `|cᵀR̄(σ)c| ≤ cᵀc · K³‖K_c‖/(2β)` for `σ ≥ 0`. -/
@[tmio T, powerlib_foundation]
private theorem abs_output_avgStateCov_le (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (Kc : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    |c ⬝ᵥ (avgStateCov Φ Kc T σ *ᵥ c)| ≤ (c ⬝ᵥ c) * (K ^ 3 * ‖Kc‖ / (2 * β)) := by
  have hcc : 0 ≤ c ⬝ᵥ c := by simpa using dotProduct_self_star_nonneg c
  have hK0 : 0 ≤ K := by
    have := hK 0 0 le_rfl
    rw [hΦ0, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hb : ∀ t ∈ Ι (0 : ℝ) T, ‖Φ (t + σ) t * pullbackCov Φ (fun _ => Kc) t‖ ≤
      K ^ 3 * ‖Kc‖ / (2 * β) := fun t _ => by
    refine (norm_mul_le _ _).trans ?_
    have h1 := (hK t (t + σ) (by linarith)).trans
      (mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2 (by nlinarith)))
    have h2 := norm_pullbackCov_le hβ hK (q := ‖Kc‖) (fun _ => le_rfl) t
    calc _ ≤ K * (K ^ 2 * ‖Kc‖ / (2 * β)) := by gcongr
      _ = K ^ 3 * ‖Kc‖ / (2 * β) := by ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_pos hT] at hI
  have hR : ‖avgStateCov Φ Kc T σ‖ ≤ K ^ 3 * ‖Kc‖ / (2 * β) := by
    rw [avgStateCov, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT]
    calc T⁻¹ * _ ≤ T⁻¹ * (K ^ 3 * ‖Kc‖ / (2 * β) * T) := by gcongr
      _ = K ^ 3 * ‖Kc‖ / (2 * β) := by field_simp
  refine (abs_dotProduct_mulVec_le_frob _ c c).trans ?_
  rw [mul_right_comm, Real.mul_self_sqrt hcc]
  exact mul_le_mul_of_nonneg_left hR hcc

/-- **The mode term: the `1/(1 + μ)²` law plus a cross term.** With `wᵀM = μwᵀ`,
`0 < |μ| < 1` and `|x(t)| ≤ B` on `[0, T]` (`modeCrossCov`):
`|−(2/(1 + μ)) ∫₀ᵀ cᵀR̄ₘ(σ)c cos(πσ/T) dσ − κ Q/(1 + μ)²| ≤ (2/(1 + μ)) T H B`,
`κ = −2/(μ(1 − μ))`, `Q` the coupling, `H = |c| K |v|`. -/
@[tmio T, powerlib_foundation]
private theorem mode_term_le (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (Kc : Matrix (Fin n) (Fin n) ℝ) {v w : Fin n → ℝ} (hw : w ᵥ* Φ T 0 = μ • w) (hμ0 : μ ≠ 0)
    (hμ : |μ| < 1) (c : Fin n → ℝ) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, |modeCrossCov Φ Kc T μ v w c t| ≤ B) :
    |-(2 / (1 + μ)) * (∫ σ in (0 : ℝ)..T,
        c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) * Real.cos (Real.pi / T * σ)) -
      -2 / (μ * (1 - μ)) * outputModeCoupling Φ Kc T v w c / (1 + μ) ^ 2| ≤
      2 / (1 + μ) * (T * (√(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B)) := by
  set ω := Real.pi / T with hω
  set h := outputModeWeight Φ v c with hh
  set P := pullbackCov Φ (fun _ => Kc) with hP
  set q : ℝ → ℝ := fun t => (w ᵥ* Φ T t) ⬝ᵥ (P t *ᵥ (w ᵥ* Φ T t)) with hq
  set x := modeCrossCov Φ Kc T μ v w c with hx
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
      t).continuousAt
  have hc1 : Continuous fun z => Φ z 0 :=
    continuous_iff_continuousAt.2 fun z => (hΦ z 0).continuousAt
  have hhc : Continuous h := continuous_const.dotProduct (hc1.matrix_mulVec continuous_const)
  have hu : Continuous fun t => w ᵥ* Φ T t :=
    continuous_const.matrix_vecMul (fund_continuous_snd hA hΦ hΦ0 T)
  have hqc : Continuous q := hu.dotProduct (hPc.matrix_mulVec hu)
  have hxc : Continuous x :=
    (hu.dotProduct (hPc.matrix_mulVec continuous_const)).sub
      ((continuous_const.mul hhc).mul hqc)
  have h1μ : 1 + μ ≠ 0 := by
    intro h0; rw [show μ = -1 by linarith] at hμ; norm_num at hμ
  have h1μ' : 1 - μ ≠ 0 := by
    intro h0; rw [show μ = 1 by linarith] at hμ; norm_num at hμ
  have hμ2 : 1 - μ ^ 2 ≠ 0 := by
    rw [show 1 - μ ^ 2 = (1 - μ) * (1 + μ) by ring]; exact mul_ne_zero h1μ' h1μ
  have hpos : 0 < 1 + μ := by linarith [neg_abs_le μ]
  -- the two parametric integrals
  set I1 : ℝ → ℝ := fun σ => ∫ t in (0 : ℝ)..T, h (t + σ) * h t * q t with hI1
  set I2 : ℝ → ℝ := fun σ => ∫ t in (0 : ℝ)..T, h (t + σ) * x t with hI2
  have hI1c : Continuous I1 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun σ t => h (t + σ) * h t * q t)
    (((hhc.comp (continuous_snd.add continuous_fst)).mul (hhc.comp continuous_snd)).mul
      (hqc.comp continuous_snd)) 0 T
  have hI2c : Continuous I2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun σ t => h (t + σ) * x t)
    ((hhc.comp (continuous_snd.add continuous_fst)).mul (hxc.comp continuous_snd)) 0 T
  -- the profile
  have hrm : ∀ σ, c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) = T⁻¹ * (μ⁻¹ * I1 σ + I2 σ) :=
    fun σ => by
    rw [output_modeStateProfile hA hΦ hΦ0 hβ hK Kc v w c σ, hI1, hI2]
    simp only
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((by fun_prop : Continuous fun t => h (t + σ) * h t * q t).const_mul μ⁻¹).intervalIntegrable
        _ _) ((by fun_prop : Continuous fun t => h (t + σ) * x t).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hx, modeCrossCov, ← hh, ← hP, hq]
    ring
  -- the coupling
  have hQ : outputModeCoupling Φ Kc T v w c =
      (1 - μ ^ 2) * ∫ σ in (0 : ℝ)..T, Real.cos (ω * σ) * (T⁻¹ * I1 σ) := by
    have hI : ∀ σ, ∫ t in (0 : ℝ)..T, h (t + σ) * h t * modeInjection Φ Kc T w t =
        (1 - μ ^ 2) * I1 σ := fun σ => by
      rw [hI1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht0 : 0 ≤ t := by rw [uIcc_of_le hT.le] at ht; exact ht.1
      have hs := AveragedSpectrum.mode_stein hA hΦ hΦ0 hβ hK hT hper hw Kc ht0
      simp only [modeInjection, hq]
      rw [← hs, ← hP]
      ring
    rw [outputModeCoupling, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [← hh, ← hω, hI]
    ring
  -- the cross part
  set X := ∫ σ in (0 : ℝ)..T, Real.cos (ω * σ) * (T⁻¹ * I2 σ) with hX
  have hsplit : (∫ σ in (0 : ℝ)..T, c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) *
      Real.cos (ω * σ)) = μ⁻¹ * (∫ σ in (0 : ℝ)..T, Real.cos (ω * σ) * (T⁻¹ * I1 σ)) + X := by
    rw [hX, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun σ => μ⁻¹ * (Real.cos (ω * σ) * (T⁻¹ * I1 σ)))
        |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun σ => Real.cos (ω * σ) * (T⁻¹ * I2 σ))
        |>.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hrm]
    ring
  have hHB : ∀ σ ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖h (t + σ) * x t‖ ≤
      √(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B := fun σ hσ t ht => by
    rw [Real.norm_eq_abs, abs_mul]
    have hv0 : 0 ≤ √(v ⬝ᵥ v) := Real.sqrt_nonneg _
    have hK1 : ‖Φ (t + σ) 0‖ ≤ K := (hK 0 (t + σ) (by linarith [hσ.1, ht.1])).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (by simpa [hΦ0] using hK 0 0 le_rfl))
        (Real.exp_le_one_iff.2 (by nlinarith [hσ.1, ht.1])))
    have hhb : |h (t + σ)| ≤ √(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) := by
      have e : h (t + σ) = c ⬝ᵥ (Φ (t + σ) 0 *ᵥ v) := rfl
      rw [e]
      refine (abs_dotProduct_mulVec_le_frob _ c v).trans ?_
      gcongr
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hK1
    exact mul_le_mul hhb (hB t ht) (abs_nonneg _) (by positivity)
  have hXb : |X| ≤ T * (√(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B) := by
    have hb : ∀ σ ∈ Ι (0 : ℝ) T, ‖Real.cos (ω * σ) * (T⁻¹ * I2 σ)‖ ≤
        √(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B := fun σ hσ => by
      rw [uIoc_of_le hT.le] at hσ
      have hσ' : σ ∈ Icc 0 T := ⟨hσ.1.le, hσ.2⟩
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := fun t => h (t + σ) * x t) (fun t ht => by
          rw [uIoc_of_le hT.le] at ht
          exact hHB σ hσ' t ⟨ht.1.le, ht.2⟩)
      rw [sub_zero, abs_of_pos hT] at hI
      rw [norm_mul, norm_mul, Real.norm_eq_abs (T⁻¹), abs_inv, abs_of_pos hT]
      calc ‖Real.cos (ω * σ)‖ * (T⁻¹ * ‖I2 σ‖) ≤ 1 * (T⁻¹ * (√(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B *
            T)) := mul_le_mul (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
              (mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hT.le))
              (mul_nonneg (inv_nonneg.2 hT.le) (norm_nonneg _)) zero_le_one
      _ = √(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B := by field_simp
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h
    rw [hX]; linarith
  rw [hsplit, hQ]
  have e : -(2 / (1 + μ)) * (μ⁻¹ * (∫ σ in (0 : ℝ)..T, Real.cos (ω * σ) * (T⁻¹ * I1 σ)) + X) -
      -2 / (μ * (1 - μ)) * ((1 - μ ^ 2) * ∫ σ in (0 : ℝ)..T, Real.cos (ω * σ) * (T⁻¹ * I1 σ)) /
        (1 + μ) ^ 2 = -(2 / (1 + μ)) * X := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (1 + μ))]
  exact mul_le_mul_of_nonneg_left hXb (by positivity)

/-- **Dominance of the Floquet mode in the half-frequency spectrum of any output.** In the
setting of `half_frequency_output_spectrum`, let also `wᵀM = μwᵀ`, `μ ≠ 0`, and let the
cross covariance of the mode with the output be bounded, `|x(t)| ≤ B` on `[0, T]`
(`modeCrossCov`; for `wᵀv = 1` it is `uₜᵀP̄(t)(I − Πₜ)ᵀc`, the covariance of the mode with the
complementary part). Then
`|S̄(π/T) − κ Q/(1 + μ)²| ≤ (2/(1 + μ)) T |c| K |v| B + 2T cᵀc K³‖K_c‖/(2β) (1 + K² K'/(1 − ρ))`,
`κ = −2/(μ(1 − μ))` (`→ 1` as `μ → −1`), `Q` the output–mode coupling (`outputModeCoupling`,
built from the mode weight `h(s) = c · Φ(s, 0)v` and the injected noise `g`). So along a family
with `μ → −1`, `Q ≥ q > 0`, `K, K', |v|, B` bounded, `ρ ≤ ρ₀ < 1` and the decay rate
`β ≥ b (1 + μ)`, the spectrum is `≥ κ q/(1 + μ)² − c₂/(1 + μ)`: the mode term grows like
`1/(1 + μ)²`, everything else like `1/(1 + μ)` at most, and their ratio tends to `∞`. -/
@[tmio T, powerlib_foundation]
theorem half_frequency_output_dominance (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (Kc : Matrix (Fin n) (Fin n) ℝ) {v w : Fin n → ℝ} (hv : Φ T 0 *ᵥ v = μ • v)
    (hw : w ᵥ* Φ T 0 = μ • w) (hμ0 : μ ≠ 0) (hμ : |μ| < 1)
    {K' ρ : ℝ} (hρ : ∀ k : ℕ, ‖(Φ T 0) ^ k * (1 - vecMulVec v w)‖ ≤ K' * ρ ^ k)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (c : Fin n → ℝ) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, |modeCrossCov Φ Kc T μ v w c t| ≤ B) :
    ‖Stochastic.Periodogram.spectralDensity (fun τ => c ⬝ᵥ (avgStateCov Φ Kc T |τ| *ᵥ c))
        (Real.pi / T) -
      ((-2 / (μ * (1 - μ)) * outputModeCoupling Φ Kc T v w c / (1 + μ) ^ 2 : ℝ) : ℂ)‖ ≤
      2 / (1 + μ) * (T * (√(c ⬝ᵥ c) * K * √(v ⬝ᵥ v) * B)) +
        2 * T * ((c ⬝ᵥ c) * (K ^ 3 * ‖Kc‖ / (2 * β)) * (1 + K ^ 2 * K' / (1 - ρ))) := by
  obtain ⟨-, h1⟩ := half_frequency_output_spectrum hA hΦ hΦ0 hβ hK hT hper Kc hv hμ hρ hρ0
    hρ1 c
  have hm := mode_term_le hA hΦ hΦ0 hβ hK hT hper Kc hw hμ0 hμ c hB
  set S := Stochastic.Periodogram.spectralDensity
    (fun τ => c ⬝ᵥ (avgStateCov Φ Kc T |τ| *ᵥ c)) (Real.pi / T)
  set F := ∫ σ in (0 : ℝ)..T, c ⬝ᵥ (avgStateCov Φ Kc T σ *ᵥ c) * Real.cos (Real.pi / T * σ)
  set Mt := ∫ σ in (0 : ℝ)..T,
    c ⬝ᵥ (modeStateProfile Φ Kc T v w σ *ᵥ c) * Real.cos (Real.pi / T * σ)
  set L := -2 / (μ * (1 - μ)) * outputModeCoupling Φ Kc T v w c / (1 + μ) ^ 2
  have hF : |2 * F| ≤ 2 * T * ((c ⬝ᵥ c) * (K ^ 3 * ‖Kc‖ / (2 * β))) := by
    have hb : ∀ σ ∈ Ι (0 : ℝ) T, ‖c ⬝ᵥ (avgStateCov Φ Kc T σ *ᵥ c) *
        Real.cos (Real.pi / T * σ)‖ ≤ (c ⬝ᵥ c) * (K ^ 3 * ‖Kc‖ / (2 * β)) := fun σ hσ => by
      rw [uIoc_of_le hT.le] at hσ
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (abs_output_avgStateCov_le hΦ0 hβ hK hT Kc c hσ.1.le)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h
    rw [abs_mul, abs_two]; nlinarith
  have e : S - (L : ℂ) = (S - ((2 * F - 2 / (1 + μ) * Mt : ℝ) : ℂ)) +
      ((2 * F + (-(2 / (1 + μ)) * Mt - L) : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 := abs_add_le (2 * F) (-(2 / (1 + μ)) * Mt - L)
  have e2 : 2 * T * ((c ⬝ᵥ c) * (K ^ 3 * ‖Kc‖ / (2 * β)) * (1 + K ^ 2 * K' / (1 - ρ))) =
      2 * T * ((c ⬝ᵥ c) * (K ^ 3 * ‖Kc‖ / (2 * β))) +
        2 * T * ((c ⬝ᵥ c) * (K ^ 5 * ‖Kc‖ / (2 * β)) * K' / (1 - ρ)) := by ring
  rw [e2]
  linarith

end powerlib.ParametricResonance.AveragedOutput

