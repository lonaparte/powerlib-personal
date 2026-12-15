import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.SchauderSystem
import theorem.Stochastic.WienerGaussian
import theorem.Stochastic.CFARDetection
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Existence of Brownian motion (Lévy–Ciesielski construction)

Mathlib defines (pre-)Brownian motion (`ProbabilityTheory.IsPreBrownianReal`,
`IsBrownianReal`) but proves no existence theorem. This module constructs one.

Construction. On the product space `Ω = ℝ^{ℕ×ℕ}` with the product `coeffLaw` of standard
Gaussians (`Measure.infinitePi`), the coordinates `ξ_{n,k}` are i.i.d. `N(0, 1)`. The Schauder
series `β(u) = Σ_n Σ_{k<2ⁿ} ξ_{n,k} S_{n,k}(u)` (`theorem/Stochastic/SchauderSystem.lean`) is a
Brownian bridge on `[0, 1]`, and `B_t = (1 + t) β(t/(1 + t))` is a Brownian motion on `[0, ∞)`
(the linear term `ξ u` of the usual series cancels in this time change).
* Convergence: by the Gaussian tail and Borel–Cantelli, almost surely `|ξ_{n,k}| ≤ n + 1` for all
  `k < 2ⁿ` from some level on (`goodSet`, `ae_mem_goodSet`); level `n` of the series is then
  bounded by `2^{−n/2}(n + 1)/2` (disjoint supports), so the series converges uniformly and its
  sum is continuous. Off the good set `B = 0`, so every path is continuous.
* Laws: finite partial sums are centred Gaussian with variance `Σ d²`; the Schauder kernel
  identity gives the limit of these variances, and the identified Gaussian limit
  (`Wiener.hasLaw_gaussianReal_of_tendsto`) gives `a B_s + b B_t ~ N(0, a²s + 2ab min(s, t) + b²t)`.
  With the Gaussian process property (`Wiener.isGaussianProcess_of_tendsto_span`) this is
  Mathlib's `IsGaussianProcess.isPreBrownianReal_of_covariance`.
* Independent families: the product of copies of `coeffLaw` over any index type carries
  independent Brownian motions (`brownianFamily`).

Scope.
* Real Brownian motion on `ℝ≥0` in Mathlib's sense, together with the facts the library
  modules take as hypotheses: every path continuous (not only almost surely), every marginal
  measurable, independence of the paths of a family.
* No Kolmogorov extension and no Kolmogorov–Chentsov theorem are used or proved.
* Generic mathematics; no model, no measured record (Rules §2a).

Source: P. Lévy, *Processus stochastiques et mouvement brownien* (1948); Z. Ciesielski,
"Hölder conditions for realizations of Gaussian processes", Trans. AMS 99 (1961); I. Karatzas,
S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed. (1991) §2.3 (Lévy–Ciesielski
construction) and §5.6.B (the Brownian bridge `β(u) = (1 − u) W(u/(1 − u))`, inverted here as
`W(t) = (1 + t) β(t/(1 + t))`); the Wiener-process noise of IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §2.1 and of the ENTSO-E/WindEurope Technical Group on
Forced Oscillations Report (2026).

Results.
* `Coeff`, `coeffLaw`, `level`, `goodSet`, `bridge`, `brownian` — the coefficient space and its
  law, the levels of the Schauder series, the good set, the bridge and the Brownian motion.
* `hasLaw_coord`, `iIndepFun_coord`, `isGaussianProcess_coord` — the coordinates are i.i.d.
  `N(0, 1)` and form a Gaussian process; `hasLaw_sum_levels` — `Σ d_{n,k} ξ_{n,k} ~ N(0, Σ d²)`.
* `measurableSet_goodSet`, `ae_mem_goodSet` (Borel–Cantelli), `continuous_bridge`,
  `tendsto_bridge` — almost sure uniform convergence of the Schauder series.
* `continuous_brownian`, `measurable_brownian` — every path continuous, marginals measurable.
* `hasLaw_brownian_comb`, `hasLaw_brownian`, `covariance_brownian` — the two-dimensional laws.
* `isGaussianProcess_brownian`, `isPreBrownianReal_brownian`, `isBrownianReal_brownian` — the
  construction is a Brownian motion; `exists_isBrownianReal` — existence.
* `brownianFamily`, `isBrownianReal_brownianFamily`, `iIndepFun_brownianFamily`,
  `continuous_brownianFamily`, `measurable_brownianFamily` — independent Brownian motions
  indexed by any type.

Corrections.
* `GaussianNoiseFamily` ("the existence of such channels (a construction of Brownian motion) is
  not part of this module"): independent Brownian channels with continuous paths and measurable
  marginals exist (`brownianFamily`), so the Brownian hypotheses of the library are
  satisfiable; hypothesis-free instances are in `theorem/Stochastic/BrownianInstances.lean`.
-/

noncomputable section
namespace powerlib.Stochastic.Schauder

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology
open powerlib.Stochastic.Wiener (hasLaw_gaussianReal_of_tendsto isGaussianProcess_of_tendsto_span)
open powerlib.Stochastic.LineDetection (hasLaw_sum_mul prob_abs_gt_le)

/-- The coefficient space `ℝ^{ℕ×ℕ}`: the coefficient `ξ_{n,k}` of the Schauder function of level
`n` and position `k` (only `k < 2ⁿ` is used). -/
abbrev Coeff : Type := ℕ × ℕ → ℝ

/-- The law of the coefficients: i.i.d. standard Gaussians (`Measure.infinitePi`). -/
def coeffLaw : Measure Coeff := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure coeffLaw := by unfold coeffLaw; infer_instance

/-- Level `n` of the Schauder series, `Σ_{k<2ⁿ} ξ_{n,k} S_{n,k}(u)`. -/
def level (n : ℕ) (ξ : Coeff) (u : ℝ) : ℝ := ∑ k ∈ range (2 ^ n), ξ (n, k) * schauder n k u

/-- The good set: from some level on, `|ξ_{n,k}| ≤ n + 1` for all `k < 2ⁿ`. -/
def goodSet : Set Coeff := {ξ | ∀ᶠ n in atTop, ∀ k < 2 ^ n, |ξ (n, k)| ≤ n + 1}

/-- The Brownian bridge `β(u) = Σ_n Σ_{k<2ⁿ} ξ_{n,k} S_{n,k}(u)`. -/
def bridge (ξ : Coeff) (u : ℝ) : ℝ := ∑' n, level n ξ u

/-- **The Lévy–Ciesielski Brownian motion** `B_t = (1 + t) β(t/(1 + t))` on the good set, `0`
off it. -/
def brownian (t : ℝ≥0) (ξ : Coeff) : ℝ :=
  goodSet.indicator (fun ξ => (1 + (t : ℝ)) * bridge ξ (t / (1 + t))) ξ

/-- The coordinates are standard Gaussian. -/
@[tmio T, powerlib_foundation] theorem hasLaw_coord (j : ℕ × ℕ) :
    HasLaw (fun ξ : Coeff => ξ j) (gaussianReal 0 1) coeffLaw :=
  ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

/-- The coordinates are independent. -/
@[tmio T, powerlib_foundation] theorem iIndepFun_coord :
    iIndepFun (fun (j : ℕ × ℕ) (ξ : Coeff) => ξ j) coeffLaw :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

/-- Each level is continuous. -/
@[tmio T, powerlib_foundation] private theorem continuous_level (n : ℕ) (ξ : Coeff) :
    Continuous (level n ξ) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_schauder n k)

/-- On the good set the levels have a summable uniform majorant. -/
@[tmio T, powerlib_foundation] private theorem exists_summable_bound {ξ : Coeff}
    (hξ : ξ ∈ goodSet) : ∃ M : ℕ → ℝ, Summable M ∧ ∀ n u, ‖level n ξ u‖ ≤ M n := by
  have hne : ∀ n : ℕ, (range (2 ^ n)).Nonempty := fun n => ⟨0, by simp⟩
  set A : ℕ → ℝ := fun n => (range (2 ^ n)).sup' (hne n) fun k => |ξ (n, k)|
  refine ⟨fun n => (√2)⁻¹ ^ n * A n / 2, ?_, fun n u => ?_⟩
  · have hr : ‖(√2)⁻¹‖ < 1 := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hg : Summable fun n : ℕ => ((n : ℝ) ^ 1 * (√2)⁻¹ ^ n + (√2)⁻¹ ^ n) / 2 :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_norm_lt_one hr)).div_const 2
    refine Summable.of_norm_bounded_eventually hg ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hξ] with n hn
    have hA : A n ≤ n + 1 := Finset.sup'_le _ _ fun k hk => hn k (mem_range.1 hk)
    have hA0 : 0 ≤ A n := (abs_nonneg _).trans (Finset.le_sup' (fun k => |ξ (n, k)|)
      (mem_range.2 (by positivity : 0 < 2 ^ n)))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hc : 0 ≤ (√2)⁻¹ ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hA hc
    linarith
  · rw [Real.norm_eq_abs]
    exact abs_sum_mul_schauder_le n (fun k hk => Finset.le_sup' (fun k => |ξ (n, k)|)
      (mem_range.2 hk)) u

/-- **Continuity of the bridge** on the good set (uniform convergence of the Schauder series). -/
@[tmio T, powerlib_foundation] theorem continuous_bridge {ξ : Coeff} (hξ : ξ ∈ goodSet) :
    Continuous (bridge ξ) := by
  obtain ⟨M, hM, hb⟩ := exists_summable_bound hξ
  exact continuous_tsum (fun n => continuous_level n ξ) hM hb

/-- On the good set the partial sums of the Schauder series converge to the bridge. -/
@[tmio T, powerlib_foundation] theorem tendsto_bridge {ξ : Coeff} (hξ : ξ ∈ goodSet) (u : ℝ) :
    Tendsto (fun N => ∑ n ∈ range N, level n ξ u) atTop (𝓝 (bridge ξ u)) := by
  obtain ⟨M, hM, hb⟩ := exists_summable_bound hξ
  exact (Summable.of_norm_bounded hM fun n => hb n u).hasSum.tendsto_sum_nat

/-- The good set is measurable. -/
@[tmio T, powerlib_foundation] theorem measurableSet_goodSet : MeasurableSet goodSet := by
  have : goodSet = ⋃ N : ℕ, ⋂ n ≥ N, ⋂ k ∈ {k : ℕ | k < 2 ^ n},
      {ξ : Coeff | |ξ (n, k)| ≤ n + 1} := by
    ext ξ
    simp [goodSet, eventually_atTop]
  rw [this]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const

/-- **Borel–Cantelli**: almost every coefficient sequence lies in the good set. -/
@[tmio T, powerlib_foundation] theorem ae_mem_goodSet : ∀ᵐ ξ ∂coeffLaw, ξ ∈ goodSet := by
  set E : ℕ → Set Coeff := fun n => ⋃ k ∈ range (2 ^ n), {ξ | (n : ℝ) + 1 < |ξ (n, k)|}
  set r : ℝ := 2 * Real.exp (-2)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    have : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [show r = 2 * Real.exp (-2) from rfl, this, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hE : ∀ n, coeffLaw (E n) ≤ ENNReal.ofReal (r ^ n) := by
    intro n
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hk : ∀ k ∈ range (2 ^ n), coeffLaw {ξ : Coeff | (n : ℝ) + 1 < |ξ (n, k)|} ≤
        ENNReal.ofReal (Real.exp (-2) ^ n) := by
      intro k _
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((prob_abs_gt_le one_ne_zero (hasLaw_coord (n, k))
        (by positivity)).trans ?_)
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    refine (sum_le_sum hk).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show r = 2 * Real.exp (-2) from rfl, mul_pow]
    push_cast; ring
  have hsum : ∑' n, coeffLaw (E n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one hr0 hr1)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ξ hξ
  filter_upwards [hξ] with n hn
  intro k hk
  by_contra h
  exact hn (Set.mem_iUnion₂.2 ⟨k, mem_range.2 hk, lt_of_not_ge h⟩)

/-- **Every path is continuous.** -/
@[tmio T, powerlib_foundation] theorem continuous_brownian (ξ : Coeff) :
    Continuous fun t : ℝ≥0 => brownian t ξ := by
  by_cases hξ : ξ ∈ goodSet
  · simp only [brownian, Set.indicator_of_mem hξ]
    refine (continuous_const.add NNReal.continuous_coe).mul
      ((continuous_bridge hξ).comp ?_)
    exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
      fun t => by positivity
  · simp only [brownian, Set.indicator_of_notMem hξ]
    exact continuous_const

/-- The partial sums of the Schauder series as functions of the coefficients. -/
@[tmio T, powerlib_foundation] private theorem measurable_partial (N : ℕ) (u : ℝ) :
    Measurable fun ξ : Coeff => ∑ n ∈ range N, level n ξ u :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    (measurable_pi_apply _).mul_const _

/-- **Every marginal is measurable.** -/
@[tmio T, powerlib_foundation] theorem measurable_brownian (t : ℝ≥0) :
    Measurable (brownian t) := by
  refine measurable_of_tendsto_metrizable (f := fun N => goodSet.indicator
    fun ξ => (1 + (t : ℝ)) * ∑ n ∈ range N, level n ξ (t / (1 + t)))
    (fun N => ((measurable_partial N _).const_mul _).indicator measurableSet_goodSet) ?_
  refine tendsto_pi_nhds.2 fun ξ => ?_
  by_cases hξ : ξ ∈ goodSet
  · simp only [brownian, Set.indicator_of_mem hξ]
    exact (tendsto_bridge hξ _).const_mul _
  · simp only [brownian, Set.indicator_of_notMem hξ]
    exact tendsto_const_nhds

/-- The law of a finite combination of the coefficients of the first `N` levels:
`Σ_{n<N} Σ_{k<2ⁿ} d_{n,k} ξ_{n,k} ~ N(0, Σ d²)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_sum_levels (N : ℕ) (d : ℕ → ℕ → ℝ) :
    HasLaw (fun ξ : Coeff => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), d n k * ξ (n, k))
      (gaussianReal 0 (∑ n ∈ range N, ∑ k ∈ range (2 ^ n), d n k ^ 2).toNNReal) coeffLaw := by
  let g : (Σ n : Fin N, Fin (2 ^ (n : ℕ))) → ℕ × ℕ := fun i => ((i.1 : ℕ), (i.2 : ℕ))
  have hg : Function.Injective g := by
    rintro ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ ⟨⟨n', hn'⟩, ⟨k', hk'⟩⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have h := hasLaw_sum_mul (w := fun i (ξ : Coeff) => ξ (g i)) (iIndepFun_coord.precomp hg)
    (fun i => hasLaw_coord (g i)) (fun i => d i.1 i.2)
  have hs : ∀ f : ℕ → ℕ → ℝ, ∑ i : (Σ n : Fin N, Fin (2 ^ (n : ℕ))), f i.1 i.2 =
      ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), f n k := by
    intro f
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun n => ∑ k ∈ range (2 ^ n), f n k)]
    refine Fintype.sum_congr _ _ fun n => ?_
    exact Fin.sum_univ_eq_sum_range (fun k => f n k) _
  simp only [g, one_mul] at h
  rw [hs fun n k => d n k ^ 2] at h
  have e : (fun ξ : Coeff => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), d n k * ξ (n, k)) =
      fun ξ => ∑ i : (Σ n : Fin N, Fin (2 ^ (n : ℕ))), d i.1 i.2 * ξ (i.1, i.2) :=
    funext fun ξ => (hs fun n k => d n k * ξ (n, k)).symm
  rw [e]
  exact h

/-- The time change `u(t) = t/(1 + t)` lies in `[0, 1)`, so `r(u(t)) = u(t)`. -/
@[tmio T, powerlib_foundation] private theorem ramp_div (t : ℝ≥0) :
    ramp ((t : ℝ) / (1 + t)) = t / (1 + t) := by
  have h1 : (0 : ℝ) < 1 + t := by positivity
  have h0 : 0 ≤ (t : ℝ) / (1 + t) := by positivity
  have h2 : (t : ℝ) / (1 + t) ≤ 1 := by rw [div_le_one h1]; linarith
  simp only [ramp, min_eq_left h2, max_eq_right h0]

/-- The limit of the Schauder covariance sums after the time change: `min(s, t)`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_cov_timeChange (s t : ℝ≥0) :
    Tendsto (fun N => (1 + (s : ℝ)) * (1 + t) * ∑ n ∈ range N, ∑ k ∈ range (2 ^ n),
      schauder n k (s / (1 + s)) * schauder n k (t / (1 + t))) atTop
      (𝓝 (min (s : ℝ) t)) := by
  have h := (tendsto_sum_schauder_mul (s / (1 + s)) (t / (1 + t))).const_mul
    ((1 + (s : ℝ)) * (1 + t))
  rwa [ramp_div, ramp_div, mul_min_div_sub s.coe_nonneg t.coe_nonneg] at h

/-- **Two-dimensional laws**: `a B_s + b B_t ~ N(0, a²s + 2ab min(s, t) + b²t)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_brownian_comb (s t : ℝ≥0) (a b : ℝ) :
    HasLaw (fun ξ => a * brownian s ξ + b * brownian t ξ)
      (gaussianReal 0 (a ^ 2 * s + 2 * a * b * min (s : ℝ) t + b ^ 2 * t).toNNReal)
      coeffLaw := by
  set us : ℝ := s / (1 + s)
  set ut : ℝ := t / (1 + t)
  set d : ℕ → ℕ → ℝ := fun n k => a * (1 + s) * schauder n k us + b * (1 + t) * schauder n k ut
  set Sss := fun N => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), schauder n k us * schauder n k us
  set Sst := fun N => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), schauder n k us * schauder n k ut
  set Stt := fun N => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), schauder n k ut * schauder n k ut
  have hvar : ∀ N, ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), d n k ^ 2 =
      a ^ 2 * ((1 + s) * (1 + s) * Sss N) + 2 * a * b * ((1 + s) * (1 + t) * Sst N) +
        b ^ 2 * ((1 + t) * (1 + t) * Stt N) := by
    intro N
    simp only [Sss, Sst, Stt, d, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
  have hlimv : Tendsto (fun N => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), d n k ^ 2) atTop
      (𝓝 (a ^ 2 * s + 2 * a * b * min (s : ℝ) t + b ^ 2 * t)) := by
    simp_rw [hvar]
    have h1 := tendsto_cov_timeChange s s
    have h2 := tendsto_cov_timeChange s t
    have h3 := tendsto_cov_timeChange t t
    rw [min_self] at h1 h3
    exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  have hpart : ∀ N (ξ : Coeff), ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), d n k * ξ (n, k) =
      a * ((1 + s) * ∑ n ∈ range N, level n ξ us) +
        b * ((1 + t) * ∑ n ∈ range N, level n ξ ut) := by
    intro N ξ
    simp only [d, level, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
  refine hasLaw_gaussianReal_of_tendsto (fun N => hasLaw_sum_levels N d)
    (((measurable_brownian s).const_mul a).add ((measurable_brownian t).const_mul b)).aemeasurable
    ?_ tendsto_const_nhds ((continuous_real_toNNReal.tendsto _).comp hlimv)
  filter_upwards [ae_mem_goodSet] with ξ hξ
  simp only [hpart, brownian, Set.indicator_of_mem hξ]
  exact (((tendsto_bridge hξ us).const_mul _).const_mul a).add
    (((tendsto_bridge hξ ut).const_mul _).const_mul b)

/-- **One-dimensional laws**: `B_t ~ N(0, t)`. -/
@[tmio T, powerlib_foundation] theorem hasLaw_brownian (t : ℝ≥0) :
    HasLaw (brownian t) (gaussianReal 0 t) coeffLaw := by
  have h := hasLaw_brownian_comb t t 1 0
  simp only [one_mul, zero_mul, add_zero, one_pow, mul_zero, zero_pow two_ne_zero,
    Real.toNNReal_coe] at h
  exact h

/-- **Covariance**: `Cov(B_s, B_t) = min(s, t)`. -/
@[tmio T, powerlib_foundation] theorem covariance_brownian (s t : ℝ≥0) :
    cov[brownian s, brownian t; coeffLaw] = min (s : ℝ) t := by
  have hs := hasLaw_brownian s
  have ht := hasLaw_brownian t
  have hst := hasLaw_brownian_comb s t 1 1
  simp only [one_mul, one_pow, mul_one] at hst
  have hL2s : MemLp (brownian s) 2 coeffLaw := hs.memLp (memLp_id_gaussianReal 2)
  have hL2t : MemLp (brownian t) 2 coeffLaw := ht.memLp (memLp_id_gaussianReal 2)
  have hv := variance_add hL2s hL2t
  have e : (brownian s + brownian t) = fun ξ => brownian s ξ + brownian t ξ := rfl
  rw [e, hst.variance_eq, hs.variance_eq, ht.variance_eq, variance_id_gaussianReal,
    variance_id_gaussianReal, variance_id_gaussianReal,
    Real.coe_toNNReal _ (by positivity)] at hv
  linarith

/-- The coordinates form a Gaussian process. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_coord :
    IsGaussianProcess (fun (j : ℕ × ℕ) (ξ : Coeff) => ξ j) coeffLaw :=
  ⟨fun _ => (iIndepFun_coord.precomp Subtype.val_injective).hasGaussianLaw
    fun j => (hasLaw_coord j).hasGaussianLaw⟩

/-- **The construction is a Gaussian process.** -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_brownian :
    IsGaussianProcess brownian coeffLaw := by
  refine isGaussianProcess_of_tendsto_span isGaussianProcess_coord
    (fun t => (measurable_brownian t).aemeasurable) fun t => ?_
  refine ⟨fun N ξ => (1 + (t : ℝ)) * ∑ n ∈ range N, level n ξ (t / (1 + t)), fun N => ?_, ?_⟩
  · have e : (fun ξ : Coeff => (1 + (t : ℝ)) * ∑ n ∈ range N, level n ξ (t / (1 + t))) =
        ∑ n ∈ range N, ∑ k ∈ range (2 ^ n),
          ((1 + (t : ℝ)) * schauder n k (t / (1 + t))) • fun ξ : Coeff => ξ (n, k) := by
      funext ξ
      simp only [level, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun n _ => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n, k), rfl⟩)
  · filter_upwards [ae_mem_goodSet] with ξ hξ
    simp only [brownian, Set.indicator_of_mem hξ]
    exact (tendsto_bridge hξ _).const_mul _

/-- **The construction is a pre-Brownian motion** (Mathlib's `IsPreBrownianReal`). -/
@[tmio T, powerlib_foundation] theorem isPreBrownianReal_brownian :
    IsPreBrownianReal brownian coeffLaw :=
  isGaussianProcess_brownian.isPreBrownianReal_of_covariance
    (fun t => by rw [(hasLaw_brownian t).integral_eq, integral_id_gaussianReal])
    (fun s t hst => by rw [covariance_brownian, min_eq_left (by exact_mod_cast hst)])

/-- **The construction is a Brownian motion** (Mathlib's `IsBrownianReal`); its paths are
continuous for every coefficient sequence. -/
@[tmio T, powerlib_foundation] theorem isBrownianReal_brownian :
    IsBrownianReal brownian coeffLaw :=
  ⟨isPreBrownianReal_brownian, ae_of_all _ continuous_brownian⟩

/-- **Existence of Brownian motion**: there is a probability space carrying a Brownian motion
(Mathlib's `IsBrownianReal`) all of whose paths are continuous and whose marginals are
measurable. -/
@[tmio T, powerlib_foundation] theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ (∀ ω, Continuous fun t => B t ω) ∧
        ∀ t, Measurable (B t) :=
  ⟨Coeff, inferInstance, coeffLaw, brownian, inferInstance, isBrownianReal_brownian,
    continuous_brownian, measurable_brownian⟩

/-! ## Independent Brownian motions -/

/-- The `j`-th of a family of independent Brownian motions on `Π j, Coeff` (with the product
measure `Measure.infinitePi fun _ => coeffLaw`). -/
def brownianFamily {ι : Type*} (j : ι) (t : ℝ≥0) (ω : ι → Coeff) : ℝ := brownian t (ω j)

/-- The path map of the construction is measurable. -/
@[tmio T, powerlib_foundation] private theorem measurable_brownian_path :
    Measurable fun (ξ : Coeff) (t : ℝ≥0) => brownian t ξ :=
  measurable_pi_iff.2 measurable_brownian

/-- Each member of the family is a Brownian motion. -/
@[tmio T, powerlib_foundation] theorem isBrownianReal_brownianFamily {ι : Type*} (j : ι) :
    IsBrownianReal (brownianFamily j) (Measure.infinitePi fun _ : ι => coeffLaw) := by
  have hj : HasLaw (fun ω : ι → Coeff => ω j) coeffLaw
      (Measure.infinitePi fun _ : ι => coeffLaw) :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun ω => continuous_brownian (ω j)⟩
  exact (isPreBrownianReal_brownian.hasLaw I).comp hj

/-- The paths of the family are independent. -/
@[tmio T, powerlib_foundation] theorem iIndepFun_brownianFamily {ι : Type*} :
    iIndepFun (fun (j : ι) (ω : ι → Coeff) (t : ℝ≥0) => brownianFamily j t ω)
      (Measure.infinitePi fun _ : ι => coeffLaw) :=
  iIndepFun_infinitePi (X := fun _ (ξ : Coeff) (t : ℝ≥0) => brownian t ξ)
    fun _ => measurable_brownian_path

/-- Every path of the family is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_brownianFamily {ι : Type*} (j : ι)
    (ω : ι → Coeff) : Continuous fun t => brownianFamily j t ω :=
  continuous_brownian (ω j)

/-- The marginals of the family are measurable. -/
@[tmio T, powerlib_foundation] theorem measurable_brownianFamily {ι : Type*} (j : ι)
    (t : ℝ≥0) : Measurable (brownianFamily (ι := ι) j t) :=
  (measurable_brownian t).comp (measurable_pi_apply j)

end powerlib.Stochastic.Schauder
