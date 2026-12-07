import dependencies.Mathlib
import theorem.Attributes
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The scalar AR(1) sequence and the consistency of the Yule–Walker estimator

The scalar first-order autoregression `z_{k+1} = μ z_k + ε_{k+1}` (started at `z_0 = ε_0`): its
second moments and lag moments under white innovations, and the consistency of the Yule–Walker
(least-squares) estimator `μ̂_N = Σ_{k<N} z_k z_{k+1} / Σ_{k<N} z_k²` of the coefficient `μ` from
the record `z_0, …, z_N`, with an explicit Chebyshev bound of order `1/N` on the probability of a
deviation `|μ̂_N − μ| ≥ δ`.

* Second moments. If every innovation `ε_k`, `k ≥ 1`, has `E ε_k² = q` and is uncorrelated with
  all earlier terms (including the initial value `ε_0`), then `E[z_k ε_l] = 0` for `l > k`,
  `E z_{k+1}² = μ² E z_k² + q`, hence `E z_k² = μ^{2k}(E z_0² − q/(1 − μ²)) + q/(1 − μ²)`, which
  tends to the stationary variance `q/(1 − μ²)` for `|μ| < 1` and equals it for every `k` when it
  does at `k = 0`; and `E[z_{k+j} z_k] = μʲ E z_k²` for every `k, j`. So the lag-one regression
  coefficient `E[z_{k+1} z_k]/E z_k²` is exactly `μ` at every `k`, and in the stationary regime the
  lag-`j` autocorrelation is `μʲ`.
* Estimation. Write `U_N = Σ_{k<N} z_k ε_{k+1}`, `S_N = Σ_{k<N} z_k²`. Exactly,
  `Σ z_k z_{k+1} = μ S_N + U_N` and `(1 − μ²) S_N = Σ_{k<N} ε_{k+1}² + 2μ U_N + z_0² − z_N²`, so
  `μ̂_N − μ = U_N / S_N`. For independent `ε_0, ε_1, …` the cross terms of `E U_N²` vanish and
  `E U_N² = q Σ_{k<N} E z_k² ≤ q N v̄` with `v̄ = E ε_0² + q/(1 − μ²)`; Chebyshev for
  `Σ ε_{k+1}²` (variance `≤ N κ`), Markov for `z_N²` and for `U_N²` then give
  `P(|μ̂_N − μ| ≥ δ) ≤ (4κ/q² + 264 v̄/q + 16 (1 − μ²)² v̄/(δ² q)) / N`.

Scope.
* A probability space `(Ω, P)` and real random variables `ε_k`, `k ∈ ℕ`; `ε_0` is the initial
  value (any law with a finite second moment), `ε_k`, `k ≥ 1`, the innovations. The second-moment
  statements assume only orthogonality (`E[ε_j ε_k] = 0` for `j < k`, `k ≥ 1`) and
  `E ε_k² = q`; the estimator statements assume independence of the whole family
  (`iIndepFun ε P`), centred innovations with common variance `q > 0`, and a common bound
  `Var(ε_k²) ≤ κ` (for Gaussian innovations `κ = 2q²`). Identical distribution is not assumed.
* `|μ| < 1` (stable autoregression) for the limits and the estimator; no Gaussianity, no
  stationarity of the initial value.
* The estimator is a function of a record `z : ℕ → ℝ` (`ywEst`); the theorems are quantified over
  all realizations of the AR(1) recursion.
* Generic probability; no model. The reading of a stroboscopic chain projected on a left Floquet
  eigenvector as such an AR(1) is in `theorem/ParametricResonance/ModeMeter.lean`.

Source: the Yule–Walker equations and the least-squares estimate of an AR(1) coefficient
(G. U. Yule (1927), G. Walker (1931); P. J. Brockwell and R. A. Davis, *Time Series: Theory and
Methods*, 2nd ed., §8.1–§8.2, §8.10 (consistency of the Yule–Walker estimator)); the ambient-data
mode meters of IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1 (ambient
response, eqs. (2-12)–(2-14)) and of the ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026), which estimate modal damping from ambient records.

Results.
* `arSeq`, `arSeq_succ`, `measurable_arSeq`, `memLp_arSeq`.
* `integral_arSeq_mul_of_lt` — `E[z_k ε_l] = 0` for `l > k`; `secondMoment_succ` —
  `E z_{k+1}² = μ² E z_k² + q`; `secondMoment_eq` — the closed form; `secondMoment_le` —
  `E z_k² ≤ E ε_0² + q/(1 − μ²)`; `tendsto_secondMoment` — `E z_k² → q/(1 − μ²)`;
  `secondMoment_stationary` — stationary initial variance ⇒ `E z_k² = q/(1 − μ²)` for all `k`.
* `lagMoment` — `E[z_{k+j} z_k] = μʲ E z_k²`; `lagRegression` — the lag-one regression coefficient
  is `μ`; `lagMoment_stationary` — `E[z_{k+j} z_k] = μʲ q/(1 − μ²)` in the stationary regime.
* `ywEst` (the estimator of a record), `sum_mul_succ_eq` (`Σ z_k z_{k+1} = μ S_N + U_N`),
  `one_sub_sq_mul_sum_sq` (the energy identity), `abs_ywEst_sub_lt` (the deterministic
  deviation bound on the good event).
* `integral_sq_sum_innov` — `E U_N² = q Σ_{k<N} E z_k²`.
* `ywEst_deviation_le` — **the explicit Chebyshev bound**; `tendstoInMeasure_ywEst` — **consistency
  in probability**: `μ̂_N → μ`.
-/

noncomputable section
namespace powerlib.Estimation.YuleWalker

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The scalar AR(1) sequence driven by `ε`: `z_0 = ε_0`, `z_{k+1} = μ z_k + ε_{k+1}`. -/
def arSeq (μ : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => ε 0
  | k + 1 => fun ω => μ * arSeq μ ε k ω + ε (k + 1) ω

@[tmio T, powerlib_foundation] theorem arSeq_succ (μ : ℝ) (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    arSeq μ ε (k + 1) ω = μ * arSeq μ ε k ω + ε (k + 1) ω := rfl

/-- `z_k` is measurable for every `σ`-algebra making `ε_0, …, ε_k` measurable. -/
@[tmio T, powerlib_foundation] theorem measurable_arSeq {m : MeasurableSpace Ω} {μ : ℝ}
    {ε : ℕ → Ω → ℝ} {k : ℕ} (hm : ∀ j, j ≤ k → Measurable[m] (ε j)) :
    Measurable[m] (arSeq μ ε k) := by
  induction k with
  | zero => exact hm 0 le_rfl
  | succ k ih =>
    exact ((ih fun j hj => hm j (hj.trans k.le_succ)).const_mul μ).add (hm (k + 1) le_rfl)

@[tmio T, powerlib_foundation] theorem memLp_arSeq {μ : ℝ} {ε : ℕ → Ω → ℝ}
    (hL2 : ∀ k, MemLp (ε k) 2 P) (k : ℕ) : MemLp (arSeq μ ε k) 2 P := by
  induction k with
  | zero => exact hL2 0
  | succ k ih => exact (ih.const_mul μ).add (hL2 (k + 1))

/-! ## Second moments under white innovations -/

section Moments

variable {μ q : ℝ} {ε : ℕ → Ω → ℝ}

/-- Every innovation is uncorrelated with the earlier terms of the sequence:
`E[z_k ε_l] = 0` for `l > k`. -/
@[tmio T, powerlib_foundation] theorem integral_arSeq_mul_of_lt (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0) {k l : ℕ} (hkl : k < l) :
    ∫ ω, arSeq μ ε k ω * ε l ω ∂P = 0 := by
  induction k with
  | zero => exact horth 0 l hkl hkl
  | succ k ih =>
    have h1 := ih (Nat.lt_of_succ_lt hkl)
    have hint1 : Integrable (fun ω => arSeq μ ε k ω * ε l ω) P :=
      (memLp_arSeq hL2 k).integrable_mul (hL2 l)
    have hint2 : Integrable (fun ω => ε (k + 1) ω * ε l ω) P :=
      (hL2 (k + 1)).integrable_mul (hL2 l)
    simp only [arSeq_succ, add_mul, mul_assoc]
    rw [integral_add (hint1.const_mul μ) hint2, integral_const_mul, h1,
      horth (k + 1) l hkl (by omega)]
    ring

/-- **Variance recursion**: `E z_{k+1}² = μ² E z_k² + q`. -/
@[tmio T, powerlib_foundation] theorem secondMoment_succ (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (k : ℕ) :
    ∫ ω, arSeq μ ε (k + 1) ω ^ 2 ∂P = μ ^ 2 * ∫ ω, arSeq μ ε k ω ^ 2 ∂P + q := by
  have hz := memLp_arSeq (μ := μ) hL2 k
  have e : ∀ ω, arSeq μ ε (k + 1) ω ^ 2 = μ ^ 2 * arSeq μ ε k ω ^ 2 +
      2 * μ * (arSeq μ ε k ω * ε (k + 1) ω) + ε (k + 1) ω ^ 2 := fun ω => by
    rw [arSeq_succ]; ring
  have i1 : Integrable (fun ω => μ ^ 2 * arSeq μ ε k ω ^ 2) P := hz.integrable_sq.const_mul _
  have i2 : Integrable (fun ω => 2 * μ * (arSeq μ ε k ω * ε (k + 1) ω)) P :=
    (hz.integrable_mul (hL2 (k + 1))).const_mul _
  have i12 : Integrable (fun ω => μ ^ 2 * arSeq μ ε k ω ^ 2 +
      2 * μ * (arSeq μ ε k ω * ε (k + 1) ω)) P := i1.add i2
  simp_rw [e]
  rw [integral_add i12 (hL2 (k + 1)).integrable_sq, integral_add i1 i2,
    integral_const_mul, integral_const_mul,
    integral_arSeq_mul_of_lt hL2 horth (Nat.lt_succ_self k), hvar (k + 1) k.succ_pos]
  ring

/-- **Closed form of the second moment**: for `μ² ≠ 1`,
`E z_k² = μ^{2k} (E z_0² − q/(1 − μ²)) + q/(1 − μ²)`. -/
@[tmio T, powerlib_foundation] theorem secondMoment_eq (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (hμ : μ ^ 2 ≠ 1) (k : ℕ) :
    ∫ ω, arSeq μ ε k ω ^ 2 ∂P =
      (μ ^ 2) ^ k * (∫ ω, ε 0 ω ^ 2 ∂P - q / (1 - μ ^ 2)) + q / (1 - μ ^ 2) := by
  have h1 : (1 : ℝ) - μ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  induction k with
  | zero => simp [arSeq]
  | succ k ih =>
    rw [secondMoment_succ hL2 horth hvar, ih]
    field_simp
    ring

/-- `E z_k² ≤ E z_0² + q/(1 − μ²)` for `|μ| < 1`. -/
@[tmio T, powerlib_foundation] theorem secondMoment_le (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (hμ : |μ| < 1) (k : ℕ) :
    ∫ ω, arSeq μ ε k ω ^ 2 ∂P ≤ ∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2) := by
  have hμ2 : μ ^ 2 < 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have hq : 0 ≤ q := (hvar 1 one_pos) ▸ integral_nonneg fun ω => sq_nonneg _
  have h0 : 0 ≤ ∫ ω, ε 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hs : μ ^ 2 * (q / (1 - μ ^ 2)) + q = q / (1 - μ ^ 2) := by
    have h1 : (1 : ℝ) - μ ^ 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - μ ^ 2).ne'
    field_simp
    ring
  induction k with
  | zero => simp only [arSeq]; linarith [div_nonneg hq (by linarith : (0 : ℝ) ≤ 1 - μ ^ 2)]
  | succ k ih =>
    rw [secondMoment_succ hL2 horth hvar]
    have hμ0 : 0 ≤ μ ^ 2 := sq_nonneg μ
    nlinarith [mul_le_mul_of_nonneg_left ih hμ0]

/-- For `|μ| < 1` the second moment tends to the stationary variance `q/(1 − μ²)`. -/
@[tmio T, powerlib_foundation] theorem tendsto_secondMoment (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (hμ : |μ| < 1) :
    Tendsto (fun k => ∫ ω, arSeq μ ε k ω ^ 2 ∂P) atTop (𝓝 (q / (1 - μ ^ 2))) := by
  have hμ2 : μ ^ 2 < 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have hfun := funext (secondMoment_eq (μ := μ) hL2 horth hvar hμ2.ne)
  rw [hfun]
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg μ) hμ2).mul_const
    (∫ ω, ε 0 ω ^ 2 ∂P - q / (1 - μ ^ 2))).add_const (q / (1 - μ ^ 2))
  simpa using h

/-- A stationary initial variance is kept: `E z_0² = q/(1 − μ²)` ⇒ `E z_k² = q/(1 − μ²)`. -/
@[tmio T, powerlib_foundation] theorem secondMoment_stationary (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (hμ : μ ^ 2 ≠ 1)
    (h0 : ∫ ω, ε 0 ω ^ 2 ∂P = q / (1 - μ ^ 2)) (k : ℕ) :
    ∫ ω, arSeq μ ε k ω ^ 2 ∂P = q / (1 - μ ^ 2) := by
  rw [secondMoment_eq hL2 horth hvar hμ, h0, sub_self, mul_zero, zero_add]

/-- **Lag moments**: `E[z_{k+j} z_k] = μʲ E z_k²` for every `k, j`. -/
@[tmio T, powerlib_foundation] theorem lagMoment (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0) (k j : ℕ) :
    ∫ ω, arSeq μ ε (k + j) ω * arSeq μ ε k ω ∂P = μ ^ j * ∫ ω, arSeq μ ε k ω ^ 2 ∂P := by
  induction j with
  | zero => simp [sq]
  | succ j ih =>
    have hz := memLp_arSeq (μ := μ) hL2
    have e : ∀ ω, arSeq μ ε (k + (j + 1)) ω * arSeq μ ε k ω =
        μ * (arSeq μ ε (k + j) ω * arSeq μ ε k ω) + arSeq μ ε k ω * ε (k + j + 1) ω :=
      fun ω => by rw [← add_assoc, arSeq_succ]; ring
    have i1 : Integrable (fun ω => μ * (arSeq μ ε (k + j) ω * arSeq μ ε k ω)) P :=
      ((hz (k + j)).integrable_mul (hz k)).const_mul μ
    have i2 : Integrable (fun ω => arSeq μ ε k ω * ε (k + j + 1) ω) P :=
      (hz k).integrable_mul (hL2 _)
    simp_rw [e]
    rw [integral_add i1 i2, integral_const_mul, ih,
      integral_arSeq_mul_of_lt hL2 horth (by omega : k < k + j + 1)]
    ring

/-- The lag-one regression coefficient of the sequence is exactly `μ` at every `k`:
`E[z_{k+1} z_k] / E z_k² = μ` whenever `E z_k² ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem lagRegression (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0) (k : ℕ)
    (hk : ∫ ω, arSeq μ ε k ω ^ 2 ∂P ≠ 0) :
    (∫ ω, arSeq μ ε (k + 1) ω * arSeq μ ε k ω ∂P) / ∫ ω, arSeq μ ε k ω ^ 2 ∂P = μ := by
  rw [lagMoment hL2 horth k 1, pow_one, mul_div_assoc, div_self hk, mul_one]

/-- In the stationary regime the lag-`j` second moment is `μʲ q/(1 − μ²)`: the autocorrelation
function of the sequence is `μʲ`. -/
@[tmio T, powerlib_foundation] theorem lagMoment_stationary (hL2 : ∀ k, MemLp (ε k) 2 P)
    (horth : ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (hμ : μ ^ 2 ≠ 1)
    (h0 : ∫ ω, ε 0 ω ^ 2 ∂P = q / (1 - μ ^ 2)) (k j : ℕ) :
    ∫ ω, arSeq μ ε (k + j) ω * arSeq μ ε k ω ∂P = μ ^ j * (q / (1 - μ ^ 2)) := by
  rw [lagMoment hL2 horth, secondMoment_stationary hL2 horth hvar hμ h0]

end Moments

/-! ## The Yule–Walker estimator: exact identities of a record -/

/-- The **Yule–Walker estimate** of the lag-one coefficient from the record `z_0, …, z_N`:
`μ̂_N = Σ_{k<N} z_k z_{k+1} / Σ_{k<N} z_k²` (`0` when the denominator vanishes). -/
def ywEst (z : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ range N, z k * z (k + 1)) / ∑ k ∈ range N, z k ^ 2

/-- For a record of the recursion `z_{k+1} = μ z_k + e_{k+1}`:
`Σ_{k<N} z_k z_{k+1} = μ Σ_{k<N} z_k² + Σ_{k<N} z_k e_{k+1}`. -/
@[tmio T, powerlib_foundation] theorem sum_mul_succ_eq {z e : ℕ → ℝ} {μ : ℝ}
    (hz : ∀ k, z (k + 1) = μ * z k + e (k + 1)) (N : ℕ) :
    ∑ k ∈ range N, z k * z (k + 1) =
      μ * ∑ k ∈ range N, z k ^ 2 + ∑ k ∈ range N, z k * e (k + 1) := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [hz]; ring

/-- **Energy identity** of a record of the recursion `z_{k+1} = μ z_k + e_{k+1}`:
`(1 − μ²) Σ_{k<N} z_k² = Σ_{k<N} e_{k+1}² + 2μ Σ_{k<N} z_k e_{k+1} + z_0² − z_N²`. -/
@[tmio T, powerlib_foundation] theorem one_sub_sq_mul_sum_sq {z e : ℕ → ℝ} {μ : ℝ}
    (hz : ∀ k, z (k + 1) = μ * z k + e (k + 1)) (N : ℕ) :
    (1 - μ ^ 2) * ∑ k ∈ range N, z k ^ 2 =
      ∑ k ∈ range N, e (k + 1) ^ 2 + 2 * μ * ∑ k ∈ range N, z k * e (k + 1) + z 0 ^ 2 -
        z N ^ 2 := by
  have h1 : ∑ k ∈ range N, z (k + 1) ^ 2 = μ ^ 2 * ∑ k ∈ range N, z k ^ 2 +
      2 * μ * ∑ k ∈ range N, z k * e (k + 1) + ∑ k ∈ range N, e (k + 1) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [hz]; ring
  have h2 := sum_range_succ (fun k => z k ^ 2) N
  have h3 := sum_range_succ' (fun k => z k ^ 2) N
  linarith

/-- **Deterministic deviation bound.** On the event where the innovation energy exceeds `qN/2`,
`z_N² < qN/8`, and `|Σ_{k<N} z_k e_{k+1}|` is below `qN/16` and `δ qN/(4(1 − μ²))`, the estimate is
within `δ` of `μ` (`|μ| < 1`, `q > 0`, `N ≥ 1`). -/
@[tmio T, powerlib_foundation] theorem abs_ywEst_sub_lt {z e : ℕ → ℝ} {μ q δ : ℝ}
    (hz : ∀ k, z (k + 1) = μ * z k + e (k + 1)) (hμ : |μ| < 1) (hq : 0 < q) (hδ : 0 < δ)
    {N : ℕ} (hN : 0 < N) (h1 : q * N / 2 < ∑ k ∈ range N, e (k + 1) ^ 2)
    (h2 : z N ^ 2 < q * N / 8) (h3 : |∑ k ∈ range N, z k * e (k + 1)| < q * N / 16)
    (h4 : |∑ k ∈ range N, z k * e (k + 1)| < δ * (q * N / (4 * (1 - μ ^ 2)))) :
    |ywEst z N - μ| < δ := by
  set S := ∑ k ∈ range N, z k ^ 2 with hS
  set U := ∑ k ∈ range N, z k * e (k + 1) with hU
  have hμ2 : μ ^ 2 < 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have hd : 0 < 1 - μ ^ 2 := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hen := one_sub_sq_mul_sum_sq hz N
  have hmu : |2 * μ * U| ≤ 2 * |U| := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg U]
  have hz0 : 0 ≤ z 0 ^ 2 := sq_nonneg _
  have hlow : q * N / 4 < (1 - μ ^ 2) * S := by
    rw [hen]
    nlinarith [neg_abs_le (2 * μ * U)]
  set c := q * N / (4 * (1 - μ ^ 2)) with hc
  have hcS : c < S := by
    rw [hc, div_lt_iff₀ (by positivity)]
    linarith
  have hc0 : 0 < c := by positivity
  have hSpos : 0 < S := hc0.trans hcS
  have hest : ywEst z N - μ = U / S := by
    rw [ywEst, sum_mul_succ_eq hz N, ← hS, ← hU]
    field_simp
    ring
  rw [hest, abs_div, abs_of_pos hSpos, div_lt_iff₀ hSpos]
  calc |U| < δ * c := h4
    _ ≤ δ * S := by gcongr

/-! ## Consistency for independent innovations -/

section Consistency

variable {μ q κ : ℝ} {ε : ℕ → Ω → ℝ}

/-- The `σ`-algebra generated by `ε_0, …, ε_{l−1}`. -/
@[instance_reducible] private def pastSigma (ε : ℕ → Ω → ℝ) (l : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iio l, MeasurableSpace.comap (ε j) inferInstance

@[tmio T, powerlib_foundation] private theorem measurable_past {j l : ℕ} (hjl : j < l) :
    Measurable[pastSigma ε l] (ε j) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio l) =>
    MeasurableSpace.comap (ε i) inferInstance) j hjl)

@[tmio T, powerlib_foundation] private theorem measurable_arSeq_past {k l : ℕ} (hkl : k < l) :
    Measurable[pastSigma ε l] (arSeq μ ε k) :=
  measurable_arSeq fun _ hj => measurable_past (by omega)

/-- `ε_l` is independent of every function of `ε_0, …, ε_{l−1}`. -/
@[tmio T, powerlib_foundation] private theorem indepFun_past (hm : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) {l : ℕ} {Y : Ω → ℝ} (hY : Measurable[pastSigma ε l] Y) :
    IndepFun Y (ε l) P := by
  rw [IndepFun_iff_Indep]
  have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
    (fun i => (hm i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (S := Set.Iio l) (T := {l}) (by simp)
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h hY.comap_le) ?_
  exact le_iSup₂ (f := fun i (_ : i ∈ ({l} : Set ℕ)) =>
    MeasurableSpace.comap (ε i) inferInstance) l rfl

/-- `z_k ε_{k+1}` is square integrable (a product of independent square-integrable factors). -/
@[tmio T, powerlib_foundation] private theorem memLp_arSeq_mul_innov (hm : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P) (k : ℕ) :
    MemLp (fun ω => arSeq μ ε k ω * ε (k + 1) ω) 2 P := by
  have hzm : Measurable (arSeq μ ε k) := measurable_arSeq fun j _ => hm j
  have h2 : IndepFun (fun ω => arSeq μ ε k ω ^ 2) (fun ω => ε (k + 1) ω ^ 2) P :=
    (indepFun_past hm hind (l := k + 1) ((measurable_arSeq_past (μ := μ)
      (Nat.lt_succ_self k)).pow_const 2)).comp measurable_id (measurable_id.pow_const 2)
  refine (memLp_two_iff_integrable_sq (hzm.mul (hm (k + 1))).aestronglyMeasurable).2 ?_
  have hi := h2.integrable_mul (memLp_arSeq hL2 k).integrable_sq (hL2 (k + 1)).integrable_sq
  refine hi.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]; ring

/-- Independence and centred innovations give the orthogonality of `secondMoment_succ`. -/
@[tmio T, powerlib_foundation] theorem orth_of_iIndepFun (hm : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0) :
    ∀ j k, j < k → 0 < k → ∫ ω, ε j ω * ε k ω ∂P = 0 := by
  intro j k hjk hk
  rw [(hind.indepFun hjk.ne).integral_fun_mul_eq_mul_integral (hm j).aestronglyMeasurable
    (hm k).aestronglyMeasurable, hmean k hk, mul_zero]

/-- **The noise term of the estimator**: for independent `ε_0, ε_1, …` with centred innovations of
variance `q`, `E (Σ_{k<N} z_k ε_{k+1})² = q Σ_{k<N} E z_k²` (the cross terms vanish). -/
@[tmio T, powerlib_foundation] theorem integral_sq_sum_innov (hm : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P) (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0)
    (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q) (N : ℕ) :
    ∫ ω, (∑ k ∈ range N, arSeq μ ε k ω * ε (k + 1) ω) ^ 2 ∂P =
      q * ∑ k ∈ range N, ∫ ω, arSeq μ ε k ω ^ 2 ∂P := by
  set a : ℕ → Ω → ℝ := fun k ω => arSeq μ ε k ω * ε (k + 1) ω with ha
  have hz := memLp_arSeq (μ := μ) hL2
  have hzm : ∀ k, Measurable (arSeq μ ε k) := fun k => measurable_arSeq fun j _ => hm j
  -- `z_k²` and `ε_{k+1}²` are independent
  have hind2 : ∀ k, IndepFun (fun ω => arSeq μ ε k ω ^ 2) (fun ω => ε (k + 1) ω ^ 2) P := by
    intro k
    have h := indepFun_past hm hind (l := k + 1)
      ((measurable_arSeq_past (μ := μ) (Nat.lt_succ_self k)).pow_const 2)
    exact h.comp measurable_id (measurable_id.pow_const 2)
  have hdiag : ∀ k, ∫ ω, a k ω * a k ω ∂P = q * ∫ ω, arSeq μ ε k ω ^ 2 ∂P := by
    intro k
    have e : ∀ ω, a k ω * a k ω = arSeq μ ε k ω ^ 2 * ε (k + 1) ω ^ 2 := fun ω => by
      simp only [ha]; ring
    simp_rw [e]
    rw [(hind2 k).integral_fun_mul_eq_mul_integral
      ((hzm k).pow_const 2).aestronglyMeasurable ((hm (k + 1)).pow_const 2).aestronglyMeasurable,
      hvar (k + 1) k.succ_pos, mul_comm]
  have ha2 : ∀ k, MemLp (a k) 2 P := fun k => memLp_arSeq_mul_innov hm hind hL2 k
  have hoff : ∀ k l, k < l → ∫ ω, a k ω * a l ω ∂P = 0 := by
    intro k l hkl
    have hY : Measurable[pastSigma ε (l + 1)] fun ω => a k ω * arSeq μ ε l ω := by
      refine ((measurable_arSeq_past (by omega)).mul (measurable_past (by omega))).mul
        (measurable_arSeq_past (Nat.lt_succ_self l))
    have h := indepFun_past hm hind hY
    have e : ∀ ω, a k ω * a l ω = (a k ω * arSeq μ ε l ω) * ε (l + 1) ω := fun ω => by
      simp only [ha]; ring
    simp_rw [e]
    rw [h.integral_fun_mul_eq_mul_integral
      (((hzm k).mul (hm (k + 1))).mul (hzm l)).aestronglyMeasurable
      (hm (l + 1)).aestronglyMeasurable, hmean (l + 1) l.succ_pos, mul_zero]
  have hexp : ∀ ω, (∑ k ∈ range N, a k ω) ^ 2 = ∑ k ∈ range N, ∑ l ∈ range N, a k ω * a l ω :=
    fun ω => by rw [sq, sum_mul_sum]
  show ∫ ω, (∑ k ∈ range N, a k ω) ^ 2 ∂P = _
  simp_rw [hexp]
  rw [integral_finsetSum (range N) (f := fun k ω => ∑ l ∈ range N, a k ω * a l ω)
    fun k _ => integrable_finsetSum (range N) (f := fun l ω => a k ω * a l ω) fun l _ =>
      (ha2 k).integrable_mul (ha2 l), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum (range N) (f := fun l ω => a k ω * a l ω)
    fun l _ => (ha2 k).integrable_mul (ha2 l)]
  rw [sum_eq_single k (fun l _ hlk => ?_) (fun h => absurd hk h), hdiag k]
  rcases lt_or_gt_of_ne hlk with h | h
  · have e : ∀ ω, a k ω * a l ω = a l ω * a k ω := fun ω => mul_comm _ _
    simp_rw [e]
    exact hoff l k h
  · exact hoff k l h

/-- Markov's inequality in the form used below: `P(f ≥ c) ≤ E f / c` for `f ≥ 0`, `c > 0`. -/
@[tmio T, powerlib_foundation] private theorem meas_ge_le_integral_div [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂P) / c) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hf c
  rw [← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).2 ?_)
  linarith [mul_comm c (P.real {ω | c ≤ f ω})]

/-- **Explicit Chebyshev bound for the Yule–Walker estimator.** Let `ε_0, ε_1, …` be independent,
`E ε_0² < ∞`, and the innovations `ε_k` (`k ≥ 1`) centred with variance `q > 0` and
`Var(ε_k²) ≤ κ`; let `|μ| < 1`, `v̄ = E ε_0² + q/(1 − μ²)`. For every `N ≥ 1` and `δ > 0` the
estimate `μ̂_N` of the AR(1) record `z_0, …, z_N` satisfies
`P(|μ̂_N − μ| ≥ δ) ≤ (4κ/q² + 264 v̄/q + 16 (1 − μ²)² v̄/(δ² q)) / N`. -/
@[tmio T, powerlib_foundation] theorem ywEst_deviation_le [IsProbabilityMeasure P]
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P)
    (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0) (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q)
    (hL4 : ∀ k, 0 < k → MemLp (fun ω => ε k ω ^ 2) 2 P)
    (hκ : ∀ k, 0 < k → variance (fun ω => ε k ω ^ 2) P ≤ κ) (hμ : |μ| < 1) (hq : 0 < q)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) N - μ|} ≤
      ENNReal.ofReal ((4 * κ / q ^ 2 + 264 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / q +
        16 * (1 - μ ^ 2) ^ 2 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / (δ ^ 2 * q)) / N) := by
  set v := ∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2) with hv
  set Nr : ℝ := (N : ℝ) with hNrdef
  have hNr : 0 < Nr := Nat.cast_pos.mpr hN
  have hμ2 : μ ^ 2 < 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have hd : 0 < 1 - μ ^ 2 := by linarith
  have horth := orth_of_iIndepFun hm hind hmean
  have hz := memLp_arSeq (μ := μ) hL2
  have hzle : ∀ k, ∫ ω, arSeq μ ε k ω ^ 2 ∂P ≤ v := secondMoment_le hL2 horth hvar hμ
  have hv0 : 0 ≤ v := (integral_nonneg fun ω => sq_nonneg (arSeq μ ε 0 ω)).trans (hzle 0)
  have hκ0 : 0 ≤ κ := (variance_nonneg _ _).trans (hκ 1 one_pos)
  -- the noise term `U`
  set U : Ω → ℝ := fun ω => ∑ k ∈ range N, arSeq μ ε k ω * ε (k + 1) ω with hU
  have hUmem : MemLp U 2 P :=
    memLp_finsetSum _ fun k _ => memLp_arSeq_mul_innov hm hind hL2 k
  have hU2 : ∫ ω, U ω ^ 2 ∂P ≤ q * Nr * v := by
    rw [integral_sq_sum_innov hm hind hL2 hmean hvar N]
    calc q * ∑ k ∈ range N, ∫ ω, arSeq μ ε k ω ^ 2 ∂P ≤ q * ∑ _k ∈ range N, v :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hzle k) hq.le
      _ = q * Nr * v := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- the innovation energy `E2`
  set E2 : Ω → ℝ := fun ω => ∑ k ∈ range N, ε (k + 1) ω ^ 2 with hE2
  have hE2mem : MemLp E2 2 P := memLp_finsetSum _ fun k _ => hL4 (k + 1) k.succ_pos
  have hE2mean : ∫ ω, E2 ω ∂P = q * Nr := by
    rw [hE2, integral_finsetSum _ fun k _ => (hL2 (k + 1)).integrable_sq]
    rw [sum_congr rfl fun k _ => hvar (k + 1) k.succ_pos, sum_const, card_range, nsmul_eq_mul]
    ring
  have hE2var : variance E2 P ≤ Nr * κ := by
    have hfun : E2 = ∑ k ∈ range N, fun ω => ε (k + 1) ω ^ 2 := by
      funext ω; simp [hE2, Finset.sum_apply]
    rw [hfun, IndepFun.variance_sum (fun k _ => hL4 (k + 1) k.succ_pos)
      (fun i _ j _ hij => (hind.indepFun (by omega : i + 1 ≠ j + 1)).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2))]
    calc ∑ k ∈ range N, variance (fun ω => ε (k + 1) ω ^ 2) P ≤ ∑ _k ∈ range N, κ :=
          sum_le_sum fun k _ => hκ (k + 1) k.succ_pos
      _ = Nr * κ := by rw [sum_const, card_range, nsmul_eq_mul]
  -- the four bad events
  set c := q * Nr / (4 * (1 - μ ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  have hsub : {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) N - μ|} ⊆
      {ω | q * Nr / 2 ≤ |E2 ω - ∫ ω, E2 ω ∂P|} ∪ {ω | q * Nr / 8 ≤ arSeq μ ε N ω ^ 2} ∪
        {ω | (q * Nr / 16) ^ 2 ≤ U ω ^ 2} ∪ {ω | (δ * c) ^ 2 ≤ U ω ^ 2} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hω
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    rw [hE2mean] at h1
    have h1' : q * Nr / 2 < ∑ k ∈ range N, ε (k + 1) ω ^ 2 := by
      have := (abs_lt.1 h1).1
      simp only [hE2] at this
      linarith
    have := abs_ywEst_sub_lt (z := fun k => arSeq μ ε k ω) (e := fun k => ε k ω)
      (fun k => arSeq_succ μ ε k ω) hμ hq hδ hN h1' h2
      (abs_lt_of_sq_lt_sq h3 (by positivity)) (abs_lt_of_sq_lt_sq h4 (by positivity))
    exact absurd hω (not_le.2 this)
  have hB1 : P {ω | q * Nr / 2 ≤ |E2 ω - ∫ ω, E2 ω ∂P|} ≤
      ENNReal.ofReal (4 * κ / (q ^ 2 * Nr)) := by
    refine (meas_ge_le_variance_div_sq hE2mem (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc variance E2 P / (q * Nr / 2) ^ 2 ≤ Nr * κ / (q * Nr / 2) ^ 2 := by gcongr
      _ = 4 * κ / (q ^ 2 * Nr) := by field_simp; ring
  have hB2 : P {ω | q * Nr / 8 ≤ arSeq μ ε N ω ^ 2} ≤ ENNReal.ofReal (8 * v / (q * Nr)) := by
    refine (meas_ge_le_integral_div (fun ω => sq_nonneg _) (hz N).integrable_sq
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc (∫ ω, arSeq μ ε N ω ^ 2 ∂P) / (q * Nr / 8) ≤ v / (q * Nr / 8) := by
          gcongr; exact hzle N
      _ = 8 * v / (q * Nr) := by field_simp
  have hB3 : P {ω | (q * Nr / 16) ^ 2 ≤ U ω ^ 2} ≤ ENNReal.ofReal (256 * v / (q * Nr)) := by
    refine (meas_ge_le_integral_div (fun ω => sq_nonneg _) hUmem.integrable_sq
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc (∫ ω, U ω ^ 2 ∂P) / (q * Nr / 16) ^ 2 ≤ q * Nr * v / (q * Nr / 16) ^ 2 := by gcongr
      _ = 256 * v / (q * Nr) := by field_simp; ring
  have hB4 : P {ω | (δ * c) ^ 2 ≤ U ω ^ 2} ≤
      ENNReal.ofReal (16 * (1 - μ ^ 2) ^ 2 * v / (δ ^ 2 * q * Nr)) := by
    refine (meas_ge_le_integral_div (fun ω => sq_nonneg _) hUmem.integrable_sq
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc (∫ ω, U ω ^ 2 ∂P) / (δ * c) ^ 2 ≤ q * Nr * v / (δ * c) ^ 2 := by gcongr
      _ = 16 * (1 - μ ^ 2) ^ 2 * v / (δ ^ 2 * q * Nr) := by rw [hc]; field_simp; ring
  calc P {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) N - μ|}
      ≤ P ({ω | q * Nr / 2 ≤ |E2 ω - ∫ ω, E2 ω ∂P|} ∪ {ω | q * Nr / 8 ≤ arSeq μ ε N ω ^ 2} ∪
        {ω | (q * Nr / 16) ^ 2 ≤ U ω ^ 2} ∪ {ω | (δ * c) ^ 2 ≤ U ω ^ 2}) := measure_mono hsub
    _ ≤ P {ω | q * Nr / 2 ≤ |E2 ω - ∫ ω, E2 ω ∂P|} + P {ω | q * Nr / 8 ≤ arSeq μ ε N ω ^ 2} +
        P {ω | (q * Nr / 16) ^ 2 ≤ U ω ^ 2} + P {ω | (δ * c) ^ 2 ≤ U ω ^ 2} :=
      (measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
        (add_le_add_left (measure_union_le _ _) _)) _)
    _ ≤ ENNReal.ofReal (4 * κ / (q ^ 2 * Nr)) + ENNReal.ofReal (8 * v / (q * Nr)) +
        ENNReal.ofReal (256 * v / (q * Nr)) +
        ENNReal.ofReal (16 * (1 - μ ^ 2) ^ 2 * v / (δ ^ 2 * q * Nr)) := by
      gcongr
    _ = ENNReal.ofReal (4 * κ / (q ^ 2 * Nr) + 8 * v / (q * Nr) + 256 * v / (q * Nr) +
        16 * (1 - μ ^ 2) ^ 2 * v / (δ ^ 2 * q * Nr)) := by
      rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;> positivity
    _ = _ := by
      congr 1
      field_simp
      ring

/-- **Consistency of the Yule–Walker estimator** (in probability): under the hypotheses of
`ywEst_deviation_le`, `μ̂_N → μ` as `N → ∞`. -/
@[tmio T, powerlib_foundation] theorem tendstoInMeasure_ywEst [IsProbabilityMeasure P]
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P)
    (hmean : ∀ k, 0 < k → ∫ ω, ε k ω ∂P = 0) (hvar : ∀ k, 0 < k → ∫ ω, ε k ω ^ 2 ∂P = q)
    (hL4 : ∀ k, 0 < k → MemLp (fun ω => ε k ω ^ 2) 2 P)
    (hκ : ∀ k, 0 < k → variance (fun ω => ε k ω ^ 2) P ≤ κ) (hμ : |μ| < 1) (hq : 0 < q) :
    TendstoInMeasure P (fun N ω => ywEst (fun k => arSeq μ ε k ω) N) atTop (fun _ => μ) := by
  refine tendstoInMeasure_of_ne_top fun c hc hctop => ?_
  set δ := c.toReal with hδdef
  have hδ : 0 < δ := ENNReal.toReal_pos hc.ne' hctop
  have hset : ∀ N : ℕ, {ω | c ≤ edist (ywEst (fun k => arSeq μ ε k ω) N) μ} =
      {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) N - μ|} := by
    intro N
    ext ω
    simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_toReal hctop, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  simp_rw [hset]
  set K := 4 * κ / q ^ 2 + 264 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / q +
    16 * (1 - μ ^ 2) ^ 2 * (∫ ω, ε 0 ω ^ 2 ∂P + q / (1 - μ ^ 2)) / (δ ^ 2 * q) with hK
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (K / N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  exact eventually_atTop.2 ⟨1, fun N hN =>
    ywEst_deviation_le hm hind hL2 hmean hvar hL4 hκ hμ hq (by omega) hδ⟩

end Consistency

end powerlib.Estimation.YuleWalker
