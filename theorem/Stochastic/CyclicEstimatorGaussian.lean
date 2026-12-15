import theorem.Stochastic.CyclicEstimator
import theorem.Stochastic.Isserlis
import theorem.Stochastic.PeriodicSDE
import theorem.Stochastic.StroboscopicIndependence
import theorem.Stochastic.WienerGaussian

/-! # Short memory of Gaussian lag-product records: the cyclic estimator without hypotheses

`Stochastic.CyclicEstimator` bounds the error of the record estimator
`R̂_K = (1/K) Σ_{m<K} Z_m e^{−iαm}` of a cyclic correlation under a short-memory hypothesis
`Σ_{n<K} |Cov(Z_m, Z_n)| ≤ S` on the record products `Z_m`. For the lag products
`Z_m = X(t_m + τ) Y(t_m)` of a centred Gaussian process this constant follows from the
covariances alone: by Isserlis' formula (`Stochastic.Isserlis.covariance_mul_mul`),
`Cov(Z_m, Z_n) = C(t_m + τ, t_n + τ) C(t_m, t_n) + C(t_m + τ, t_n) C(t_m, t_n + τ)`, so an
exponential covariance bound `|C(s, s')| ≤ c e^{−β|s − s'|}` and sampling times `t_m = m h` give
`|Cov(Z_m, Z_n)| ≤ 2c² q^{|m − n|}`, `q = e^{−2βh}`, and the row sums are at most
`S = 2c²(1 + q)/(1 − q)` (`rowSum_cov_lagProduct_le`). For the state of a linear SDE with
periodic (more generally, continuous) coefficients `dx = A(t) x dt + B dW` whose initial state
`x₀` and noise are jointly Gaussian, `x₀` centred and uncorrelated with the noise (`x₀ = 0`: the
response from rest; `Cov x₀ = P̄(0)`, the periodic covariance: the periodic (stationary)
regime), the state values form a centred Gaussian process (`isGaussianProcess_stateFrom`,
`integral_stateFrom`) whose covariances decay as `c e^{−β|t − s|}` with the explicit
`c = K³(1 + K²)‖B Q Bᵀ‖/(2β) + K²‖P₀‖`, `P₀ = Cov x₀`, from a decay bound
`‖Φ(t, s)‖ ≤ K e^{−β(t − s)}` of the transition matrix (`abs_covariance_stateRest_le`,
`abs_covariance_stateFrom_le`). This discharges the short-memory hypothesis: the deviation,
error and test bounds of the cyclic estimator hold for sampled SDE records with this `S`
(`lagRecord_shortMemory`, `cyclicEst_dev_le_lagRecord`, `cyclicEst_error_le_lagRecord`,
`cyclicEst_test_lagRecord`), and for a Schur-stable monodromy matrix suitable `K, β` exist
(`exists_shortMemory_floquet`).

Scope.
* Generic part: any centred real Gaussian process (`IsGaussianProcess`) with a time stamp
  `θ : S → ℝ` on its index set and an exponential covariance bound; records with step `h > 0`
  and lag `τ`.
* SDE part: state `Fin n → ℝ`, `Φ = Periodic.transition A` for a continuous `A` (periodicity is
  used only through the decay bound, which `PeriodicCov.exists_decay` provides for continuous
  `T`-periodic `A` with Schur-stable monodromy), noise `W : ι → ℝ → Ω → ℝ` as in
  `Stochastic.PeriodicSDE` (continuous paths, measurable square-integrable marginals, centred,
  `E[W_k(u) W_l(v)] = Q_{kl} min(u, v)`).
* Initial state: a random vector `x₀`, square integrable, centred, uncorrelated with the noise
  (`E[x₀_l W_k(u)] = 0`), with `x₀` and the noise values jointly Gaussian
  (`Strobo.noiseFamily x₀ W` a Gaussian process: `Strobo.isGaussianProcess_noiseFamily_preBrownian`
  for a Gaussian `x₀` independent of independent pre-Brownian channels,
  `Strobo.isGaussianProcess_noiseFamily_const` for `x₀ = 0`). The bound holds for every such
  covariance `P₀` (for `P₀ = P̄(0)` the covariance flow stays at the periodic `P̄`,
  `PeriodicCov.pullbackCov_eq_ltvCov`; this is not needed here).
* Uncentred records: a deterministic initial state `x(0) = y` with Gaussian noise
  (`Strobo.noiseFamily 0 W` a Gaussian process). The mean `Φ(t, 0) y` decays as `K e^{−βt}`; the
  products carry the extra mean terms of `Isserlis.covariance_mul_mul_add`, and the row sums gain
  `4(KΣ|y_l|)² c e^{βτ}(1 + e^{−βh})/(1 − e^{−βh})`. The bias is measured against the record from
  rest, `‖R̄_N(y) − R̄_N(0)‖ ≤ K²(Σ|y_l|)² e^{−βτ}/(N(1 − e^{−2βh}))`.
* Bias against the periodic regime: an initial state `x₀` square integrable and uncorrelated with
  the noise, with arbitrary mean and covariance `P₀` (no Gaussianity needed for the means). The
  expected record means are compared with the sampled periodic autocovariance
  `c_m = (Φ(mh + τ, mh) P̄(mh))_{ab}`, and for `T`-periodic `A` with `T = M h` (an integer
  number `M` of records per period) with its cyclic limit `R`:
  `‖R̄_N − R‖ ≤ (K²(Σ|E x₀_l|)² + K³‖P₀ − P̄(0)‖) e^{−βτ}/(N(1 − e^{−2βh})) +
  M D (2 + 2/‖1 − e^{−iαM}‖)/N`, `D = K³‖B Q Bᵀ‖e^{−βτ}/(2β)`. Sampling steps incommensurate
  with the period are not treated.
* Chebyshev-type bounds of order `1/K`, as in `Stochastic.CyclicEstimator`; the constant `c` is
  explicit but not sharp.
* Generic mathematics; no model family, no measured record.

Source: L. Isserlis, Biometrika 12 (1918) (Gaussian fourth moments); W. A. Gardner,
*Cyclostationarity in Communications and Signal Processing*, IEEE Press (1994) (consistency of
cyclic correlation estimators for Gaussian processes with summable covariances); S. Bittanti,
P. Colaneri, *Periodic Systems: Filtering and Control*, Springer (2009) (exponential stability of
periodic systems); ambient-data detection in IEEE PES TR-110 "Forced Oscillations in Power
Systems" (2023) §3.6 and the ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2026).

Results.
* `sum_pow_dist_le` — `Σ_{n<N} q^{|m − n|} ≤ (1 + q)/(1 − q)` for `0 ≤ q < 1`.
* `abs_cov_lagProduct_le` — `|Cov(Z_m, Z_n)| ≤ 2c² (e^{−2βh})^{|m − n|}` for Gaussian lag
  products; `rowSum_cov_lagProduct_le` — `Σ_{n<N} |Cov(Z_m, Z_n)| ≤ 2c²(1 + q)/(1 − q)`.
* `stateRest`, `initCov`, `stateFrom`, `lagRecord`, `sdeShortMemory` — the response from rest,
  the initial covariance `P₀`, the state from `x₀`, its lag-product record `x_a(mh + τ) x_b(mh)`,
  and the constant `2c²(1 + e^{−2βh})/(1 − e^{−2βh})`.
* `abs_covariance_stateRest_le` — from rest: `|Cov(x_i(t), x_j(s))| ≤ K³(1 + K²)‖BQBᵀ‖/(2β)
  e^{−β|t − s|}`.
* `isGaussianProcess_stateFrom`, `integral_stateFrom` — the state is a centred Gaussian process.
* `abs_covariance_stateFrom_le` — `|Cov(x_i(t), x_j(s))| ≤ c e^{−β|t − s|}`.
* `lagRecord_shortMemory` — the record is square integrable with row sums
  `≤ sdeShortMemory K β ‖B Q Bᵀ‖ ‖P₀‖ h`.
* `cyclicEst_dev_le_lagRecord`, `cyclicEst_error_le_lagRecord`, `cyclicEst_test_lagRecord` — the
  estimator bounds of `Stochastic.CyclicEstimator` for these records with this `S`.
* `exists_shortMemory_floquet` — Floquet case: `K, β` exist for a Schur-stable monodromy matrix.
* `abs_cov_lagProduct_add_le`, `rowSum_cov_lagProduct_add_le` — uncentred lag products
  `(μ + X)(μ + X)` with `|μ| ≤ μ₀`: `|Cov(Z_m, Z_n)| ≤ 2c² q^{|m − n|} + 4μ₀² c e^{β|τ|}
  q'^{|m − n|}` (`q' = e^{−βh}`) and the corresponding row sums.
* `norm_cyclicMeanSeq_sub_le` — `‖R̄_N(a) − R̄_N(b)‖ ≤ (1/N) Σ_{m<N} |a_m − b_m|`.
* `integral_stateFrom_const`, `abs_integral_stateFrom_const_le` — from `x(0) = y`:
  `E x(t) = Φ(t, 0) y`, `|E x_i(t)| ≤ K e^{−βt} Σ_l |y_l|`.
* `lagRecord_shortMemory_const`, `cyclicEst_dev_le_lagRecord_const` — short memory and the
  deviation bound for the uncentred record from `x(0) = y`.
* `norm_cyclicMean_lagRecord_const_sub_le` — its bias against the record from rest:
  `≤ K²(Σ_l |y_l|)² e^{−βτ}/(N(1 − e^{−2βh}))`.
* `periodicCyclicLimit`, `norm_cyclicMeanSeq_periodic_sub_le` — the cyclic limit `R` of an
  `M`-periodic sequence with `|a_m| ≤ D` and the rate `‖R̄_K − R‖ ≤ M D (2 + 2/‖1 − e^{−iαM}‖)/K`.
* `covariance_stateFrom_of_le` — from a random `x₀` uncorrelated with the noise, `s ≤ t`:
  `Cov(x_i(t), x_j(s)) = (Φ(t, s) ltvCov(P₀)(s))_{ij}`.
* `norm_cyclicMean_lagRecord_sub_autoCov_le` — bias against the sampled periodic autocovariance:
  `‖R̄_N(E Z) − R̄_N(c)‖ ≤ (K²(Σ_l |E x₀_l|)² + K³‖P₀ − P̄(0)‖) e^{−βτ}/(N(1 − e^{−2βh}))`.
* `norm_cyclicMean_lagRecord_sub_periodicCyclicLimit_le` — the rate `‖R̄_N − R‖` for `T`-periodic
  `A`, `T = M h`, with the explicit constants above.

Corrections.
* The earlier version stated that the rate of `‖R̄_N − R‖` against the periodic regime and a
  random initial state with nonzero mean were not treated; both are now covered
  (`norm_cyclicMean_lagRecord_sub_periodicCyclicLimit_le`), for steps `h` with `T = M h`.
-/

noncomputable section
namespace powerlib.Stochastic.CyclicEstimatorGaussian

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

/-! ## A geometric row sum -/

/-- `Σ_{n<N} q^{|m − n|} ≤ (1 + q)/(1 − q)` for `0 ≤ q < 1` (`|m − n| = (m − n) + (n − m)` in
`ℕ`). -/
@[tmio T, powerlib_foundation] theorem sum_pow_dist_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (m N : ℕ) : ∑ n ∈ range N, q ^ (m - n + (n - m)) ≤ (1 + q) / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hg : ∀ L, ∑ k ∈ range L, q ^ k ≤ 1 / (1 - q) := fun L => by
    rw [geom_sum_eq hq1.ne, show (q ^ L - 1) / (q - 1) = (1 - q ^ L) / (1 - q) by
      rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 L]) h1q.le
  rw [← Finset.sum_filter_add_sum_filter_not (range N) (fun n => n ≤ m)]
  have hA : ∑ n ∈ (range N).filter (fun n => n ≤ m), q ^ (m - n + (n - m)) ≤ 1 / (1 - q) := by
    calc ∑ n ∈ (range N).filter (fun n => n ≤ m), q ^ (m - n + (n - m))
        = ∑ n ∈ (range N).filter (fun n => n ≤ m), q ^ (m - n) :=
          Finset.sum_congr rfl fun n hn => by
            have := (Finset.mem_filter.1 hn).2
            rw [show m - n + (n - m) = m - n by omega]
      _ ≤ ∑ n ∈ range (m + 1), q ^ (m - n) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hn).2))
            fun _ _ _ => pow_nonneg hq0 _
      _ = ∑ j ∈ range (m + 1), q ^ j := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          have := Finset.mem_range.1 hj
          omega
      _ ≤ 1 / (1 - q) := hg _
  have hB : ∑ n ∈ (range N).filter (fun n => ¬ n ≤ m), q ^ (m - n + (n - m)) ≤ q / (1 - q) := by
    calc ∑ n ∈ (range N).filter (fun n => ¬ n ≤ m), q ^ (m - n + (n - m))
        = ∑ n ∈ (range N).filter (fun n => ¬ n ≤ m), q ^ (n - m) :=
          Finset.sum_congr rfl fun n hn => by
            have := (Finset.mem_filter.1 hn).2
            rw [show m - n + (n - m) = n - m by omega]
      _ ≤ ∑ n ∈ Finset.Ico (m + 1) N, q ^ (n - m) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
            exact Finset.mem_Ico.2 ⟨not_le.1 h2, Finset.mem_range.1 h1⟩)
            fun _ _ _ => pow_nonneg hq0 _
      _ = q * ∑ k ∈ range (N - (m + 1)), q ^ k := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show m + 1 + k - m = k + 1 by omega, pow_succ, mul_comm]
      _ ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left (hg _) hq0
      _ = q / (1 - q) := by ring
  calc _ ≤ 1 / (1 - q) + q / (1 - q) := add_le_add hA hB
    _ = (1 + q) / (1 - q) := by ring

/-! ## Lag products of a Gaussian process -/

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : S → Ω → ℝ}

/-- `|m − n|` in `ℕ`, cast to `ℝ`. -/
@[tmio T, powerlib_foundation] private theorem cast_absDiff (m n : ℕ) :
    ((m - n + (n - m) : ℕ) : ℝ) = |(m : ℝ) - n| := by
  rcases le_total m n with H | H
  · rw [Nat.sub_eq_zero_of_le H, zero_add, Nat.cast_sub H,
      abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 H)), neg_sub]
  · rw [Nat.sub_eq_zero_of_le H, add_zero, Nat.cast_sub H,
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 H))]

/-- **Covariance of two Gaussian lag products.** For a centred Gaussian process with
`|Cov(X_s, X_{s'})| ≤ c e^{−β|θ(s) − θ(s')|}` and records `u_m, v_m` sampled at
`θ(u_m) = m h + τ`, `θ(v_m) = m h`:
`|Cov(X_{u_m} X_{v_m}, X_{u_n} X_{v_n})| ≤ 2 c² (e^{−2βh})^{|m − n|}`. -/
@[tmio T, powerlib_foundation] theorem abs_cov_lagProduct_le (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (θ : S → ℝ) {c β : ℝ} (hβ : 0 ≤ β)
    (hc : ∀ s s', |cov[X s, X s'; P]| ≤ c * Real.exp (-(β * |θ s - θ s'|)))
    {h τ : ℝ} (hh : 0 ≤ h) {u v : ℕ → S} (hu : ∀ m, θ (u m) = m * h + τ)
    (hv : ∀ m, θ (v m) = m * h) (m n : ℕ) :
    |cov[fun ω => X (u m) ω * X (v m) ω, fun ω => X (u n) ω * X (v n) ω; P]| ≤
      2 * c ^ 2 * Real.exp (-(2 * β * h)) ^ (m - n + (n - m)) := by
  have hc0 : 0 ≤ c := by
    have := hc (u m) (u m)
    rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  set x : ℝ := ((m : ℝ) - n) * h with hx
  have hxa : |x| = |(m : ℝ) - n| * h := by rw [hx, abs_mul, abs_of_nonneg hh]
  rw [← Real.exp_nat_mul, cast_absDiff, Isserlis.covariance_mul_mul hX h0]
  have e1 : θ (u m) - θ (u n) = x := by rw [hu, hu, hx]; ring
  have e2 : θ (v m) - θ (v n) = x := by rw [hv, hv, hx]; ring
  have e3 : θ (u m) - θ (v n) = x + τ := by rw [hu, hv, hx]; ring
  have e4 : θ (v m) - θ (u n) = x - τ := by rw [hv, hu, hx]; ring
  have b1 := hc (u m) (u n)
  have b2 := hc (v m) (v n)
  have b3 := hc (u m) (v n)
  have b4 := hc (v m) (u n)
  rw [e1] at b1
  rw [e2] at b2
  rw [e3] at b3
  rw [e4] at b4
  have htri : 2 * |x| ≤ |x + τ| + |x - τ| := by
    have := abs_add_le (x + τ) (x - τ)
    rw [show x + τ + (x - τ) = 2 * x by ring, abs_mul, abs_two] at this
    exact this
  have p1 : |cov[X (u m), X (u n); P]| * |cov[X (v m), X (v n); P]| ≤
      c ^ 2 * Real.exp (-(2 * β * |x|)) := by
    calc _ ≤ (c * Real.exp (-(β * |x|))) * (c * Real.exp (-(β * |x|))) :=
          mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
      _ = c ^ 2 * Real.exp (-(2 * β * |x|)) := by
          rw [show -(2 * β * |x|) = -(β * |x|) + -(β * |x|) by ring, Real.exp_add]; ring
  have p2 : |cov[X (u m), X (v n); P]| * |cov[X (v m), X (u n); P]| ≤
      c ^ 2 * Real.exp (-(2 * β * |x|)) := by
    calc _ ≤ (c * Real.exp (-(β * |x + τ|))) * (c * Real.exp (-(β * |x - τ|))) :=
          mul_le_mul b3 b4 (abs_nonneg _) (by positivity)
      _ = c ^ 2 * Real.exp (-(β * (|x + τ| + |x - τ|))) := by
          rw [show -(β * (|x + τ| + |x - τ|)) = -(β * |x + τ|) + -(β * |x - τ|) by ring,
            Real.exp_add]; ring
      _ ≤ c ^ 2 * Real.exp (-(2 * β * |x|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
            nlinarith [mul_le_mul_of_nonneg_left htri hβ])) (by positivity)
  calc _ ≤ |cov[X (u m), X (u n); P] * cov[X (v m), X (v n); P]| +
        |cov[X (u m), X (v n); P] * cov[X (v m), X (u n); P]| := abs_add_le _ _
    _ ≤ c ^ 2 * Real.exp (-(2 * β * |x|)) + c ^ 2 * Real.exp (-(2 * β * |x|)) := by
        rw [abs_mul, abs_mul]; exact add_le_add p1 p2
    _ = 2 * c ^ 2 * Real.exp (|(m : ℝ) - n| * -(2 * β * h)) := by
        rw [hxa, show |(m : ℝ) - n| * -(2 * β * h) = -(2 * β * (|(m : ℝ) - n| * h)) by ring]
        ring

/-- **Short memory of Gaussian lag-product records.** Under the hypotheses of
`abs_cov_lagProduct_le` with `β, h > 0`, the covariance row sums of the record products
`Z_m = X_{u_m} X_{v_m}` are bounded:
`Σ_{n<N} |Cov(Z_m, Z_n)| ≤ 2c² (1 + q)/(1 − q)`, `q = e^{−2βh}`. -/
@[tmio T, powerlib_foundation] theorem rowSum_cov_lagProduct_le (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (θ : S → ℝ) {c β : ℝ} (hβ : 0 < β)
    (hc : ∀ s s', |cov[X s, X s'; P]| ≤ c * Real.exp (-(β * |θ s - θ s'|)))
    {h τ : ℝ} (hh : 0 < h) {u v : ℕ → S} (hu : ∀ m, θ (u m) = m * h + τ)
    (hv : ∀ m, θ (v m) = m * h) (m N : ℕ) :
    ∑ n ∈ range N, |cov[fun ω => X (u m) ω * X (v m) ω, fun ω => X (u n) ω * X (v n) ω; P]| ≤
      2 * c ^ 2 * (1 + Real.exp (-(2 * β * h))) / (1 - Real.exp (-(2 * β * h))) := by
  have hq1 : Real.exp (-(2 * β * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  calc _ ≤ ∑ n ∈ range N, 2 * c ^ 2 * Real.exp (-(2 * β * h)) ^ (m - n + (n - m)) :=
        Finset.sum_le_sum fun n _ => abs_cov_lagProduct_le hX h0 θ hβ.le hc hh.le hu hv m n
    _ = 2 * c ^ 2 * ∑ n ∈ range N, Real.exp (-(2 * β * h)) ^ (m - n + (n - m)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * c ^ 2 * ((1 + Real.exp (-(2 * β * h))) / (1 - Real.exp (-(2 * β * h)))) :=
        mul_le_mul_of_nonneg_left (sum_pow_dist_le (Real.exp_pos _).le hq1 m N) (by positivity)
    _ = _ := by ring

/-! ## Uncentred lag products -/

/-- **Covariance of two uncentred Gaussian lag products.** For `Y_s = μ_s + X_s` with `X` as in
`abs_cov_lagProduct_le` and a bounded mean `|μ_s| ≤ μ₀`:
`|Cov(Y_{u_m} Y_{v_m}, Y_{u_n} Y_{v_n})| ≤ 2c² (e^{−2βh})^{|m − n|} +
4μ₀² c e^{β|τ|} (e^{−βh})^{|m − n|}` (`Isserlis.covariance_mul_mul_add`). -/
@[tmio T, powerlib_foundation] theorem abs_cov_lagProduct_add_le (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (θ : S → ℝ) {c β : ℝ} (hβ : 0 ≤ β)
    (hc : ∀ s s', |cov[X s, X s'; P]| ≤ c * Real.exp (-(β * |θ s - θ s'|)))
    (μ : S → ℝ) {μ₀ : ℝ} (hμ : ∀ s, |μ s| ≤ μ₀)
    {h τ : ℝ} (hh : 0 ≤ h) {u v : ℕ → S} (hu : ∀ m, θ (u m) = m * h + τ)
    (hv : ∀ m, θ (v m) = m * h) (m n : ℕ) :
    |cov[fun ω => (μ (u m) + X (u m) ω) * (μ (v m) + X (v m) ω),
        fun ω => (μ (u n) + X (u n) ω) * (μ (v n) + X (v n) ω); P]| ≤
      2 * c ^ 2 * Real.exp (-(2 * β * h)) ^ (m - n + (n - m)) +
        4 * μ₀ ^ 2 * c * Real.exp (β * |τ|) * Real.exp (-(β * h)) ^ (m - n + (n - m)) := by
  have hc0 : 0 ≤ c := by
    have := hc (u m) (u m)
    rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have p := abs_cov_lagProduct_le hX h0 θ hβ hc hh hu hv m n
  rw [Isserlis.covariance_mul_mul hX h0] at p
  set x : ℝ := ((m : ℝ) - n) * h with hx
  have hxa : |x| = |(m : ℝ) - n| * h := by rw [hx, abs_mul, abs_of_nonneg hh]
  have hq : Real.exp (-(β * h)) ^ (m - n + (n - m)) = Real.exp (-(β * |x|)) := by
    rw [← Real.exp_nat_mul, cast_absDiff, hxa]; ring_nf
  rw [hq]
  have key : ∀ (s s' : S) (r r' : ℝ), |r| ≤ μ₀ → |r'| ≤ μ₀ → |x| ≤ |θ s - θ s'| + |τ| →
      |r * r' * cov[X s, X s'; P]| ≤
        μ₀ ^ 2 * c * Real.exp (β * |τ|) * Real.exp (-(β * |x|)) := by
    intro s s' r r' hr hr' hd
    rw [abs_mul, abs_mul]
    have hμ0 : 0 ≤ μ₀ := (abs_nonneg _).trans hr
    have he : c * Real.exp (-(β * |θ s - θ s'|)) ≤
        c * (Real.exp (β * |τ|) * Real.exp (-(β * |x|))) := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hc0
    calc |r| * |r'| * |cov[X s, X s'; P]| ≤ μ₀ * μ₀ * (c * Real.exp (-(β * |θ s - θ s'|))) :=
          mul_le_mul (mul_le_mul hr hr' (abs_nonneg _) hμ0) (hc s s') (abs_nonneg _)
            (mul_nonneg hμ0 hμ0)
      _ ≤ μ₀ * μ₀ * (c * (Real.exp (β * |τ|) * Real.exp (-(β * |x|)))) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg hμ0 hμ0)
      _ = _ := by ring
  have d1 : |x| ≤ |θ (v m) - θ (v n)| + |τ| := by
    rw [hv, hv, show (m : ℝ) * h - n * h = x by rw [hx]; ring]; linarith [abs_nonneg τ]
  have d2 : |x| ≤ |θ (v m) - θ (u n)| + |τ| := by
    rw [hv, hu, show (m : ℝ) * h - (n * h + τ) = x - τ by rw [hx]; ring]
    linarith [abs_sub_abs_le_abs_sub x τ]
  have d3 : |x| ≤ |θ (u m) - θ (v n)| + |τ| := by
    rw [hu, hv, show (m : ℝ) * h + τ - n * h = x + τ by rw [hx]; ring]
    have := abs_sub_abs_le_abs_sub x (-τ)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have d4 : |x| ≤ |θ (u m) - θ (u n)| + |τ| := by
    rw [hu, hu, show (m : ℝ) * h + τ - (n * h + τ) = x by rw [hx]; ring]
    linarith [abs_nonneg τ]
  have k1 := key _ _ _ _ (hμ (u m)) (hμ (u n)) d1
  have k2 := key _ _ _ _ (hμ (u m)) (hμ (v n)) d2
  have k3 := key _ _ _ _ (hμ (v m)) (hμ (u n)) d3
  have k4 := key _ _ _ _ (hμ (v m)) (hμ (v n)) d4
  rw [Isserlis.covariance_mul_mul_add hX h0]
  set E := Real.exp (-(2 * β * h)) ^ (m - n + (n - m))
  have t := abs_add_le (cov[X (u m), X (u n); P] * cov[X (v m), X (v n); P] +
    cov[X (u m), X (v n); P] * cov[X (v m), X (u n); P] +
    μ (u m) * μ (u n) * cov[X (v m), X (v n); P] +
    μ (u m) * μ (v n) * cov[X (v m), X (u n); P] +
    μ (v m) * μ (u n) * cov[X (u m), X (v n); P])
    (μ (v m) * μ (v n) * cov[X (u m), X (u n); P])
  have t2 := abs_add_le (cov[X (u m), X (u n); P] * cov[X (v m), X (v n); P] +
    cov[X (u m), X (v n); P] * cov[X (v m), X (u n); P] +
    μ (u m) * μ (u n) * cov[X (v m), X (v n); P] +
    μ (u m) * μ (v n) * cov[X (v m), X (u n); P])
    (μ (v m) * μ (u n) * cov[X (u m), X (v n); P])
  have t3 := abs_add_le (cov[X (u m), X (u n); P] * cov[X (v m), X (v n); P] +
    cov[X (u m), X (v n); P] * cov[X (v m), X (u n); P] +
    μ (u m) * μ (u n) * cov[X (v m), X (v n); P])
    (μ (u m) * μ (v n) * cov[X (v m), X (u n); P])
  have t4 := abs_add_le (cov[X (u m), X (u n); P] * cov[X (v m), X (v n); P] +
    cov[X (u m), X (v n); P] * cov[X (v m), X (u n); P])
    (μ (u m) * μ (u n) * cov[X (v m), X (v n); P])
  linarith

/-- **Short memory of uncentred Gaussian lag-product records.** Under the hypotheses of
`abs_cov_lagProduct_add_le` with `β, h > 0`:
`Σ_{n<N} |Cov(Z_m, Z_n)| ≤ 2c²(1 + q)/(1 − q) + 4μ₀² c e^{β|τ|}(1 + q')/(1 − q')`,
`q = e^{−2βh}`, `q' = e^{−βh}`, for `Z_m = Y_{u_m} Y_{v_m}`, `Y_s = μ_s + X_s`. -/
@[tmio T, powerlib_foundation] theorem rowSum_cov_lagProduct_add_le (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (θ : S → ℝ) {c β : ℝ} (hβ : 0 < β)
    (hc : ∀ s s', |cov[X s, X s'; P]| ≤ c * Real.exp (-(β * |θ s - θ s'|)))
    (μ : S → ℝ) {μ₀ : ℝ} (hμ : ∀ s, |μ s| ≤ μ₀)
    {h τ : ℝ} (hh : 0 < h) {u v : ℕ → S} (hu : ∀ m, θ (u m) = m * h + τ)
    (hv : ∀ m, θ (v m) = m * h) (m N : ℕ) :
    ∑ n ∈ range N, |cov[fun ω => (μ (u m) + X (u m) ω) * (μ (v m) + X (v m) ω),
        fun ω => (μ (u n) + X (u n) ω) * (μ (v n) + X (v n) ω); P]| ≤
      2 * c ^ 2 * (1 + Real.exp (-(2 * β * h))) / (1 - Real.exp (-(2 * β * h))) +
        4 * μ₀ ^ 2 * c * Real.exp (β * |τ|) * (1 + Real.exp (-(β * h))) /
          (1 - Real.exp (-(β * h))) := by
  have hc0 : 0 ≤ c := by
    have := hc (u m) (u m)
    rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have hq1 : Real.exp (-(2 * β * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hq1' : Real.exp (-(β * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  calc _ ≤ ∑ n ∈ range N, (2 * c ^ 2 * Real.exp (-(2 * β * h)) ^ (m - n + (n - m)) +
        4 * μ₀ ^ 2 * c * Real.exp (β * |τ|) * Real.exp (-(β * h)) ^ (m - n + (n - m))) :=
        Finset.sum_le_sum fun n _ =>
          abs_cov_lagProduct_add_le hX h0 θ hβ.le hc μ hμ hh.le hu hv m n
    _ = 2 * c ^ 2 * ∑ n ∈ range N, Real.exp (-(2 * β * h)) ^ (m - n + (n - m)) +
        4 * μ₀ ^ 2 * c * Real.exp (β * |τ|) *
          ∑ n ∈ range N, Real.exp (-(β * h)) ^ (m - n + (n - m)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * c ^ 2 * ((1 + Real.exp (-(2 * β * h))) / (1 - Real.exp (-(2 * β * h)))) +
        4 * μ₀ ^ 2 * c * Real.exp (β * |τ|) *
          ((1 + Real.exp (-(β * h))) / (1 - Real.exp (-(β * h)))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_pow_dist_le (Real.exp_pos _).le hq1 m N)
            (by positivity))
          (mul_le_mul_of_nonneg_left (sum_pow_dist_le (Real.exp_pos _).le hq1' m N)
            (by positivity))
    _ = _ := by ring

/-- `‖(1/N) Σ_{m<N} e^{−iαm} a_m − (1/N) Σ_{m<N} e^{−iαm} b_m‖ ≤ (1/N) Σ_{m<N} |a_m − b_m|`. -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMeanSeq_sub_le (a b : ℕ → ℝ) (α : ℝ) (N : ℕ) :
    ‖Cyclo.cyclicMeanSeq a α N - Cyclo.cyclicMeanSeq b α N‖ ≤
      (N : ℝ)⁻¹ * ∑ m ∈ range N, |a m - b m| := by
  unfold Cyclo.cyclicMeanSeq
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
    (by positivity)
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have : ‖Complex.exp (-(α * m * Complex.I))‖ = 1 := by
    rw [show -(α * m * Complex.I) = ((-(α * m) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, one_mul]

/-- Cyclic means of sequences that differ by at most a geometric sequence: if
`|a_m − b_m| ≤ C r^m` with `0 ≤ r < 1`, then `‖R̄_N(a) − R̄_N(b)‖ ≤ C/(N(1 − r))`. -/
@[tmio T, powerlib_foundation] private theorem norm_cyclicMeanSeq_sub_le_geom {a b : ℕ → ℝ}
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hab : ∀ m, |a m - b m| ≤ C * r ^ m) (α : ℝ)
    (N : ℕ) : ‖Cyclo.cyclicMeanSeq a α N - Cyclo.cyclicMeanSeq b α N‖ ≤ C / (N * (1 - r)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hab 0)
  have hgeom : ∑ m ∈ range N, r ^ m ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      rw [← neg_sub, ← neg_sub 1, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (by linarith)
  calc _ ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N, |a m - b m| := norm_cyclicMeanSeq_sub_le _ _ α N
    _ ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N, C * r ^ m := by gcongr with m; exact hab m
    _ = (N : ℝ)⁻¹ * (C * ∑ m ∈ range N, r ^ m) := by rw [← Finset.mul_sum]
    _ ≤ (N : ℝ)⁻¹ * (C * (1 / (1 - r))) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- The cyclic limit of an `M`-periodic sequence (`Cyclo.tendsto_cyclicMeanSeq_periodic`): the
discrete Fourier coefficient `(1/M) Σ_{m<M} a_m e^{−iαm}` when `e^{−iαM} = 1`, else `0`. -/
def periodicCyclicLimit (a : ℕ → ℝ) (α : ℝ) (M : ℕ) : ℂ :=
  if Complex.exp (-(α * M * Complex.I)) = 1 then
    (M : ℂ)⁻¹ * ∑ m ∈ range M, Complex.exp (-(α * m * Complex.I)) * a m else 0

/-- **Rate of the cyclic mean of a periodic sequence.** For an `M`-periodic sequence with
`|a_m| ≤ D` and `K ≥ 1` samples, `‖R̄_K − R‖ ≤ M D (2 + 2/‖1 − e^{−iαM}‖)/K`, `R` its cyclic
limit (`periodicCyclicLimit`; the term `2/‖1 − e^{−iαM}‖` is `0` when `e^{−iαM} = 1`). -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMeanSeq_periodic_sub_le {a : ℕ → ℝ} {M : ℕ}
    (hM : 0 < M) (hper : ∀ m, a (m + M) = a m) {D : ℝ} (hD : ∀ m, |a m| ≤ D) (α : ℝ) {K : ℕ}
    (hK : 0 < K) :
    ‖Cyclo.cyclicMeanSeq a α K - periodicCyclicLimit a α M‖ ≤
      M * D * (2 + 2 / ‖1 - Complex.exp (-(α * M * Complex.I))‖) / K := by
  set q := Complex.exp (-(α * M * Complex.I)) with hqdef
  set b : ℕ → ℂ := fun m => Complex.exp (-(α * m * Complex.I)) * a m with hbdef
  set S : ℕ → ℂ := fun K => ∑ m ∈ range K, b m with hSdef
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
    simpa using Finset.sum_le_sum (s := range R) fun m _ => hb m
  have hNK : ∀ K, S (M + K) = S M + q * S K := fun K => by
    simp only [hSdef]
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_comm, hbper]
  have hdec : ∀ Q R, S (M * Q + R) = (∑ j ∈ range Q, q ^ j) * S M + q ^ Q * S R := by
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
  have hmean : Cyclo.cyclicMeanSeq a α K - periodicCyclicLimit a α M =
      (K : ℂ)⁻¹ * (S K - K * periodicCyclicLimit a α M) := by
    rw [Cyclo.cyclicMeanSeq, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hK.ne'),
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
    have hG : ‖∑ j ∈ range Q, q ^ j‖ ≤ 2 / ‖1 - q‖ := by
      rw [le_div_iff₀ hq0, ← norm_mul, show (∑ j ∈ range Q, q ^ j) * (1 - q) = 1 - q ^ Q by
        rw [← neg_sub, mul_neg, geom_sum_mul, neg_sub]]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow, hq1, one_pow]; norm_num
    rw [hL, mul_zero, sub_zero, hKQR, hdec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hq1, one_pow, one_mul]
    calc ‖∑ j ∈ range Q, q ^ j‖ * ‖S M‖ + ‖S R‖ ≤ 2 / ‖1 - q‖ * (M * D) + R * D := by
          gcongr
          · exact hSle M
          · exact hSle R
      _ ≤ M * D * (2 + 2 / ‖1 - q‖) := by nlinarith

/-! ## The state of a linear SDE -/

section SDE

open Matrix powerlib.LinearAlgebra powerlib.Stochastic.PeriodicCov
open powerlib.Stochastic.PeriodicSDE (ltvSol integral_ltvSol covariance_ltvSol_of_le)
open powerlib.Stochastic.Wiener (wienerIntegral)
open scoped Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

variable {n : ℕ} {ι : Type*} [Fintype ι] {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
  {W : ι → ℝ → Ω → ℝ}

/-- The state of `dx = A(t) x dt + B dW` started at rest, `x(0) = 0`, indexed by the time
`t ≥ 0` and the component: `x_i(t) = Σ_k ∫₀ᵗ (Φ(t, r) B)_{ik} dW_k(r)`,
`Φ = Periodic.transition A` (`PeriodicSDE.ltvSol` with `x₀ = 0`). -/
def stateRest (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (W : ι → ℝ → Ω → ℝ) : ℝ≥0 × Fin n → Ω → ℝ :=
  fun p ω => ltvSol (Periodic.transition A) B 0 (fun k u => W k u ω) p.1 p.2

omit [Fintype ι] in
/-- `‖P(s)‖ ≤ (1 + K²) K² q/(2β)` for the covariance `P(s) = ltvCov Φ (B Q Bᵀ) 0 0 s` from rest
(`s ≥ 0`): the pullback covariance is `≤ K² q/(2β)` and the distance to it is at most
`K² ‖P̄(0)‖`. -/
@[tmio T, powerlib_foundation] private theorem norm_ltvCov_rest_le (hA : Continuous A)
    {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (M : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖ltvCov (Periodic.transition A) (fun _ => M) 0 0 s‖ ≤
      (1 + K ^ 2) * (K ^ 2 * ‖M‖ / (2 * β)) := by
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have h2 := (norm_ltvCov_sub_pullbackCov_le hA continuous_const hΦ hΦ0 hβ hK (q := ‖M‖)
    (fun _ => le_rfl) 0 hs).2
  rw [zero_sub, norm_neg, sub_zero] at h2
  have hP0 := norm_pullbackCov_le (Q := fun _ => M) hβ hK (fun _ => le_rfl) 0
  have hPs := norm_pullbackCov_le (Q := fun _ => M) hβ hK (fun _ => le_rfl) s
  have he : Real.exp (-(2 * β * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hd := norm_sub_norm_le (ltvCov (Periodic.transition A) (fun _ => M) 0 0 s)
    (pullbackCov (Periodic.transition A) (fun _ => M) s)
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have h3 : K ^ 2 * Real.exp (-(2 * β * s)) *
      ‖pullbackCov (Periodic.transition A) (fun _ => M) 0‖ ≤ K ^ 2 * (K ^ 2 * ‖M‖ / (2 * β)) := by
    calc _ ≤ K ^ 2 * 1 * ‖pullbackCov (Periodic.transition A) (fun _ => M) 0‖ := by gcongr
      _ ≤ K ^ 2 * (K ^ 2 * ‖M‖ / (2 * β)) := by rw [mul_one]; gcongr
  nlinarith

/-- **Exponential decay of the state covariance.** For a continuous `A` whose transition matrix
satisfies `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}` (`s ≤ t`, Frobenius norm), the state of
`dx = A(t) x dt + B dW` from rest has, for `t, s ≥ 0`,
`|Cov(x_i(t), x_j(s))| ≤ c e^{−β|t − s|}` with `c = K³(1 + K²)‖B Q Bᵀ‖/(2β)`. -/
@[tmio T, powerlib_foundation] theorem abs_covariance_stateRest_le [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) (p p' : ℝ≥0 × Fin n) :
    |cov[stateRest A B W p, stateRest A B W p'; P]| ≤
      K ^ 3 * (1 + K ^ 2) * ‖B * Q * Bᵀ‖ / (2 * β) *
        Real.exp (-(β * |(p.1 : ℝ) - p'.1|)) := by
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have hK0 : 0 ≤ K := by
    have h := hK 0 0 le_rfl
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have key : ∀ q q' : ℝ≥0 × Fin n, (q'.1 : ℝ) ≤ q.1 →
      |cov[stateRest A B W q, stateRest A B W q'; P]| ≤
        K ^ 3 * (1 + K ^ 2) * ‖B * Q * Bᵀ‖ / (2 * β) *
          Real.exp (-(β * |(q.1 : ℝ) - q'.1|)) := fun q q' hle => by
    have e := covariance_ltvSol_of_le hA hΦ hΦ0 B 0 hc hm hL2 hQ hmean q'.1.2 hle q.2 q'.2
    change cov[stateRest A B W q, stateRest A B W q'; P] = _ at e
    rw [e, abs_of_nonneg (sub_nonneg.2 hle)]
    refine (Lyapunov.abs_entry_le_norm _ _ _).trans ((norm_mul_le _ _).trans ?_)
    have h1 := hK _ _ hle
    have h2 := norm_ltvCov_rest_le hA hβ hK (B * Q * Bᵀ) q'.1.2
    calc _ ≤ (K * Real.exp (-(β * ((q.1 : ℝ) - q'.1)))) *
          ((1 + K ^ 2) * (K ^ 2 * ‖B * Q * Bᵀ‖ / (2 * β))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rcases le_total (p'.1 : ℝ) p.1 with hle | hle
  · exact key p p' hle
  · rw [covariance_comm, abs_sub_comm]
    exact key p' p hle

/-- The covariance matrix `P₀ = (Cov(x₀_l, x₀_{l'}))` of a random initial state. -/
def initCov (x₀ : Ω → Fin n → ℝ) (P : Measure Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l l' => cov[fun ω => x₀ ω l, fun ω => x₀ ω l'; P]

/-- The state of `dx = A(t) x dt + B dW` from a random initial state `x(0) = x₀`, indexed by
the time `t ≥ 0` and the component (`PeriodicSDE.ltvSol` path by path,
`Φ = Periodic.transition A`). -/
def stateFrom (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (x₀ : Ω → Fin n → ℝ) (W : ι → ℝ → Ω → ℝ) : ℝ≥0 × Fin n → Ω → ℝ :=
  fun p ω => ltvSol (Periodic.transition A) B (x₀ ω) (fun k u => W k u ω) p.1 p.2

/-- The lag-product record `Z_m = x_a(m h + τ) x_b(m h)` of the state from `x(0) = x₀`. -/
def lagRecord (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (x₀ : Ω → Fin n → ℝ) (W : ι → ℝ → Ω → ℝ) (h τ : ℝ) (a b : Fin n) : ℕ → Ω → ℝ :=
  fun m ω => ltvSol (Periodic.transition A) B (x₀ ω) (fun k u => W k u ω) (m * h + τ) a *
    ltvSol (Periodic.transition A) B (x₀ ω) (fun k u => W k u ω) (m * h) b

/-- The short-memory constant of a sampled SDE record:
`2 c² (1 + e^{−2βh})/(1 − e^{−2βh})` with `c = K³(1 + K²) q/(2β) + K² p₀`. -/
def sdeShortMemory (K β q p₀ h : ℝ) : ℝ :=
  2 * (K ^ 3 * (1 + K ^ 2) * q / (2 * β) + K ^ 2 * p₀) ^ 2 * (1 + Real.exp (-(2 * β * h))) /
    (1 - Real.exp (-(2 * β * h)))

/-- The state splits into the free response of `x₀` and the response from rest. -/
@[tmio T, powerlib_foundation] private theorem stateFrom_eq (B : Matrix (Fin n) ι ℝ)
    (x₀ : Ω → Fin n → ℝ) (p : ℝ≥0 × Fin n) :
    stateFrom A B x₀ W p = fun ω =>
      ∑ l, Periodic.transition A p.1 0 p.2 l * x₀ ω l + stateRest A B W p ω := by
  funext ω
  simp [stateFrom, stateRest, ltvSol, Matrix.mulVec, dotProduct]

/-- The response from rest as a sum of Wiener integrals. -/
@[tmio T, powerlib_foundation] private theorem stateRest_eq (B : Matrix (Fin n) ι ℝ)
    (p : ℝ≥0 × Fin n) :
    stateRest A B W p = fun ω => ∑ k, wienerIntegral
      (fun r => (Periodic.transition A p.1 r * B) p.2 k) (fun u => W k u ω) p.1 := by
  funext ω
  simp [stateRest, ltvSol]

/-- Every value of the response from rest is an everywhere limit of finite linear combinations of
noise values (Riemann sums of its Wiener integrals). -/
@[tmio T, powerlib_foundation] private theorem exists_tendsto_span_stateRest (hA : Continuous A)
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω) (p : ℝ≥0 × Fin n) :
    ∃ f : ℕ → Ω → ℝ, (∀ N, f N ∈ Submodule.span ℝ (Set.range fun q : ι × ℝ => W q.1 q.2)) ∧
      ∀ ω, Tendsto (fun N => f N ω) atTop (𝓝 (stateRest A B W p ω)) := by
  obtain ⟨⟨t, ht⟩, i⟩ := p
  set G : ι × ℝ → Ω → ℝ := fun q => W q.1 q.2 with hGdef
  have hmem : ∀ (k : ι) (u c : ℝ), c • G (k, u) ∈ Submodule.span ℝ (Set.range G) :=
    fun k u c => Submodule.smul_mem _ c (Submodule.subset_span ⟨(k, u), rfl⟩)
  set g : ι → ℝ → ℝ := fun k r => (Periodic.transition A t r * B) i k with hgdef
  refine ⟨fun N => ∑ k, ((g k t) • G (k, t) - (g k 0) • G (k, 0) - ∑ r ∈ range N,
    (t / N * deriv (g k) (r * (t / N))) • G (k, r * (t / N))), fun N => ?_, fun ω => ?_⟩
  · exact Submodule.sum_mem _ fun k _ => Submodule.sub_mem _ (Submodule.sub_mem _
      (hmem _ _ _) (hmem _ _ _)) (Submodule.sum_mem _ fun r _ => hmem _ _ _)
  · rw [stateRest_eq]
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hGdef]
    refine tendsto_finsetSum _ fun k _ => ?_
    have h := Wiener.tendsto_wienerIntegral_riemann
      (Strobo.contDiff_transition_right_mul_apply hA t B i k) (hc k ω) ht
    refine h.congr fun N => ?_
    simp only [hgdef]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun r _ => by ring

/-- **The state of a linear SDE with jointly Gaussian initial state and noise is a Gaussian
process.** If `x₀` and the noise values form a Gaussian process (`Strobo.noiseFamily x₀ W`; e.g.
a Gaussian `x₀` independent of independent pre-Brownian channels,
`Strobo.isGaussianProcess_noiseFamily_preBrownian`, or a deterministic `x₀`,
`Strobo.isGaussianProcess_noiseFamily_const`), all state components `x_i(t)`, `t ≥ 0`, are
jointly Gaussian: each is an everywhere limit of finite linear combinations of `x₀` and noise
values (`Wiener.isGaussianProcess_of_tendsto_span`). -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_stateFrom (hA : Continuous A)
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) {x₀ : Ω → Fin n → ℝ}
    (hG : IsGaussianProcess (Strobo.noiseFamily x₀ W) P) :
    IsGaussianProcess (stateFrom A B x₀ W) P := by
  have hsub : Submodule.span ℝ (Set.range fun q : ι × ℝ => W q.1 q.2) ≤
      Submodule.span ℝ (Set.range (Strobo.noiseFamily x₀ W)) :=
    Submodule.span_mono fun _ ⟨q, hq⟩ => ⟨Sum.inr q, hq⟩
  refine Wiener.isGaussianProcess_of_tendsto_span hG (fun p => ?_) (fun p => ?_)
  · rw [stateFrom_eq, stateRest_eq]
    refine AEMeasurable.add (Finset.aemeasurable_fun_sum _ fun l _ =>
      (hG.aemeasurable (Sum.inl l)).const_mul _) (Measurable.aemeasurable ?_)
    exact Finset.measurable_sum _ fun k _ => Wiener.measurable_wienerIntegral (hc k) (hm k)
      (Strobo.contDiff_transition_right_mul_apply hA _ B _ k) _
  · obtain ⟨f, hf, hlim⟩ := exists_tendsto_span_stateRest hA B hc p
    refine ⟨fun N => ∑ l, Periodic.transition A p.1 0 p.2 l • Strobo.noiseFamily x₀ W
      (Sum.inl l) + f N, fun N => Submodule.add_mem _ (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl l, rfl⟩)) (hsub (hf N)),
      Eventually.of_forall fun ω => ?_⟩
    rw [stateFrom_eq]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact tendsto_const_nhds.add (hlim ω)

omit [Fintype ι] in
/-- The free response of `x₀` is square integrable. -/
@[tmio T, powerlib_foundation] private theorem memLp_free {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (p : ℝ≥0 × Fin n) :
    MemLp (fun ω => ∑ l, Periodic.transition A p.1 0 p.2 l * x₀ ω l) 2 P :=
  memLp_finsetSum _ fun l _ => (hx₀ l).const_mul _

/-- The response from rest is square integrable. -/
@[tmio T, powerlib_foundation] private theorem memLp_stateRest [IsProbabilityMeasure P]
    (hA : Continuous A) (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (p : ℝ≥0 × Fin n) : MemLp (stateRest A B W p) 2 P := by
  rw [stateRest_eq]
  exact memLp_finsetSum _ fun k _ => Wiener.memLp_wienerIntegral (hc k) (hm k) (hL2 k) p.1.2
    (Wiener.sqMoment_le hQ k _) _ (Strobo.contDiff_transition_right_mul_apply hA _ B _ k)

/-- An initial state uncorrelated with the noise is uncorrelated with the response from rest. -/
@[tmio T, powerlib_foundation] private theorem cov_init_stateRest [IsProbabilityMeasure P]
    (hA : Continuous A) (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0) (l : Fin n) (p : ℝ≥0 × Fin n) :
    cov[fun ω => x₀ ω l, stateRest A B W p; P] = 0 := by
  have hg := fun k => Strobo.contDiff_transition_right_mul_apply hA (p.1 : ℝ) B p.2 k
  have hw := fun k => Wiener.memLp_wienerIntegral (hc k) (hm k) (hL2 k) p.1.2
    (Wiener.sqMoment_le hQ k _) _ (hg k)
  have e := covariance_fun_sum_right (μ := P) hw (hx₀ l)
  beta_reduce at e
  rw [stateRest_eq]
  refine e.trans (Finset.sum_eq_zero fun k _ => ?_)
  rw [covariance_eq_sub (hx₀ l) (hw k), Wiener.integral_wienerIntegral (hc k) (hm k) (hL2 k)
    p.1.2 (Wiener.sqMoment_le hQ k _) (hmean k) (hg k), mul_zero, sub_zero]
  change ∫ ω, x₀ ω l * wienerIntegral _ (fun u => W k u ω) _ ∂P = 0
  rw [Wiener.integral_mul_wienerIntegral (hc k) (hm k) (hL2 k) p.1.2 (Wiener.sqMoment_le hQ k _)
    (hg k) (hx₀ l), Wiener.wienerIntegral_congr _ (w₂ := fun _ => (0 : ℝ)) fun u hu => by
      rw [Set.uIcc_of_le p.1.2] at hu; simp [hx₀W l k u hu.1]]
  simp [wienerIntegral]

/-- **The state is centred** when `E x₀ = 0`. -/
@[tmio T, powerlib_foundation] theorem integral_stateFrom [IsProbabilityMeasure P]
    (hA : Continuous A) (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (hx₀m : ∀ l, ∫ ω, x₀ ω l ∂P = 0)
    (p : ℝ≥0 × Fin n) : P[stateFrom A B x₀ W p] = 0 := by
  have hr := integral_ltvSol hA (Dynamics.stm_hasDerivAt (X := Fin n) hA)
    LinearSystems.stateTransitionMatrix_self B 0 hc hm hL2 hQ hmean p.1.2 p.2
  rw [Matrix.mulVec_zero] at hr
  change ∫ ω, stateRest A B W p ω ∂P = 0 at hr
  rw [stateFrom_eq, integral_add ((memLp_free hx₀ p).integrable one_le_two)
    ((memLp_stateRest hA B hc hm hL2 hQ p).integrable one_le_two), hr, add_zero,
    integral_finsetSum _ fun l _ => ((hx₀ l).integrable one_le_two).const_mul _]
  simp [integral_const_mul, hx₀m]

/-- **Exponential decay of the state covariance from a random initial state.** Under the decay
bound `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, for an initial state `x₀` that is square integrable and
uncorrelated with the noise (`E[x₀_l W_k(u)] = 0`), for `t, s ≥ 0`:
`|Cov(x_i(t), x_j(s))| ≤ c e^{−β|t − s|}`, `c = K³(1 + K²)‖B Q Bᵀ‖/(2β) + K²‖P₀‖`,
`P₀ = initCov x₀ P` (e.g. `P₀ = P̄(0)`, the periodic covariance, for the stationary regime). -/
@[tmio T, powerlib_foundation] theorem abs_covariance_stateFrom_le [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0) (p p' : ℝ≥0 × Fin n) :
    |cov[stateFrom A B x₀ W p, stateFrom A B x₀ W p'; P]| ≤
      (K ^ 3 * (1 + K ^ 2) * ‖B * Q * Bᵀ‖ / (2 * β) + K ^ 2 * ‖initCov x₀ P‖) *
        Real.exp (-(β * |(p.1 : ℝ) - p'.1|)) := by
  set F : ℝ≥0 × Fin n → Ω → ℝ := fun q ω => ∑ l, Periodic.transition A q.1 0 q.2 l * x₀ ω l
    with hF
  have hFm : ∀ q, MemLp (F q) 2 P := memLp_free hx₀
  have hRm : ∀ q, MemLp (stateRest A B W q) 2 P := memLp_stateRest hA B hc hm hL2 hQ
  have hS : ∀ q, stateFrom A B x₀ W q = F q + stateRest A B W q := fun q => stateFrom_eq B x₀ q
  have hx : ∀ q q', cov[F q, stateRest A B W q'; P] = 0 := fun q q' => by
    rw [hF, covariance_fun_sum_left (fun l => (hx₀ l).const_mul _) (hRm q')]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [covariance_const_mul_left, cov_init_stateRest hA B hc hm hL2 hQ hmean hx₀ hx₀W, mul_zero]
  have hK0 : 0 ≤ K := by
    have h := hK 0 0 le_rfl
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hFF : |cov[F p, F p'; P]| ≤
      K ^ 2 * ‖initCov x₀ P‖ * Real.exp (-(β * |(p.1 : ℝ) - p'.1|)) := by
    have e : cov[F p, F p'; P] = (Periodic.transition A p.1 0 * initCov x₀ P *
        (Periodic.transition A p'.1 0)ᵀ) p.2 p'.2 := by
      rw [hF, covariance_fun_sum_fun_sum (fun l => (hx₀ l).const_mul _)
        (fun l => (hx₀ l).const_mul _)]
      simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
        Matrix.transpose_apply, initCov, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
      ring
    rw [e]
    refine (Lyapunov.abs_entry_le_norm _ _ _).trans ?_
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.frobenius_norm_transpose]
    have h1 := hK 0 p.1 p.1.2
    have h2 := hK 0 p'.1 p'.1.2
    rw [sub_zero] at h1 h2
    have hexp : Real.exp (-(β * p.1)) * Real.exp (-(β * p'.1)) ≤
        Real.exp (-(β * |(p.1 : ℝ) - p'.1|)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : |(p.1 : ℝ) - p'.1| ≤ p.1 + p'.1 := by
        rw [abs_le]; constructor <;> linarith [p.1.2, p'.1.2]
      nlinarith
    calc ‖Periodic.transition A p.1 0 * initCov x₀ P‖ * ‖Periodic.transition A p'.1 0‖
        ≤ (‖Periodic.transition A p.1 0‖ * ‖initCov x₀ P‖) * ‖Periodic.transition A p'.1 0‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (K * Real.exp (-(β * p.1)) * ‖initCov x₀ P‖) * (K * Real.exp (-(β * p'.1))) := by
          gcongr
      _ = K ^ 2 * ‖initCov x₀ P‖ * (Real.exp (-(β * p.1)) * Real.exp (-(β * p'.1))) := by ring
      _ ≤ _ := by gcongr
  have hRR := abs_covariance_stateRest_le hA hβ hK B hc hm hL2 hQ hmean p p'
  rw [hS, hS, covariance_add_left (hFm p) (hRm p) ((hFm p').add (hRm p')),
    covariance_add_right (hFm p) (hFm p') (hRm p'), covariance_add_right (hRm p) (hFm p') (hRm p'),
    hx, covariance_comm (stateRest A B W p), hx]
  calc _ ≤ |cov[F p, F p'; P]| + |cov[stateRest A B W p, stateRest A B W p'; P]| := by
        simpa using abs_add_le (cov[F p, F p'; P]) (cov[stateRest A B W p, stateRest A B W p'; P])
    _ ≤ _ := by linarith

/-- **The short-memory hypothesis holds for sampled SDE records.** For the state of
`dx = A(t) x dt + B dW` with `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, an initial state `x₀` that is
centred, square integrable, uncorrelated with the noise and jointly Gaussian with it (`x₀ = 0`:
the response from rest; `Cov x₀ = P̄(0)`: the periodic regime), the lag products
`Z_m = x_a(m h + τ) x_b(m h)` (`h > 0`, `τ ≥ 0`) are square integrable and
`Σ_{n<N} |Cov(Z_m, Z_n)| ≤ S` for every `m, N`, with
`S = sdeShortMemory K β ‖B Q Bᵀ‖ ‖P₀‖ h`. -/
@[tmio T, powerlib_foundation] theorem lagRecord_shortMemory [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (hx₀m : ∀ l, ∫ ω, x₀ ω l ∂P = 0)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0)
    (hG : IsGaussianProcess (Strobo.noiseFamily x₀ W) P) {h τ : ℝ} (hh : 0 < h)
    (hτ : 0 ≤ τ) (a b : Fin n) :
    (∀ m, MemLp (lagRecord A B x₀ W h τ a b m) 2 P) ∧
      ∀ m N, ∑ n ∈ range N,
        |cov[lagRecord A B x₀ W h τ a b m, lagRecord A B x₀ W h τ a b n; P]| ≤
          sdeShortMemory K β ‖B * Q * Bᵀ‖ ‖initCov x₀ P‖ h := by
  have hX := isGaussianProcess_stateFrom hA B hc hm hG
  have h0 := integral_stateFrom hA B hc hm hL2 hQ hmean hx₀ hx₀m
  set u : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h + τ, by positivity⟩, a) with hu
  set v : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h, by positivity⟩, b) with hv
  have hZ : ∀ m, lagRecord A B x₀ W h τ a b m =
      fun ω => stateFrom A B x₀ W (u m) ω * stateFrom A B x₀ W (v m) ω := fun m => rfl
  refine ⟨fun m => ?_, fun m N => ?_⟩
  · rw [hZ]
    exact Isserlis.memLp_mul hX h0 (u m) (v m)
  · simp only [hZ]
    exact rowSum_cov_lagProduct_le hX h0 (fun p => (p.1 : ℝ)) hβ
      (abs_covariance_stateFrom_le hA hβ hK B hc hm hL2 hQ hmean hx₀ hx₀W) hh (u := u) (v := v)
      (fun _ => rfl) (fun _ => rfl) m N

/-- **Record estimator of a cyclic correlation of an SDE response, without a short-memory
hypothesis.** Under the hypotheses of `lagRecord_shortMemory`, for `N ≥ 1` samples,
`P(‖R̂_N − R̄_N‖ ≥ η) ≤ 4S/(Nη²)`, `S = sdeShortMemory K β ‖B Q Bᵀ‖ ‖P₀‖ h`
(`CyclicEstimator.cyclicEst_dev_le`). -/
@[tmio T, powerlib_foundation] theorem cyclicEst_dev_le_lagRecord [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (hx₀m : ∀ l, ∫ ω, x₀ ω l ∂P = 0)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0)
    (hG : IsGaussianProcess (Strobo.noiseFamily x₀ W) P) {h τ : ℝ} (hh : 0 < h)
    (hτ : 0 ≤ τ) (a b : Fin n) {N : ℕ} (hN : 0 < N) (α : ℝ) {η : ℝ} (hη : 0 < η) :
    P {ω | η ≤ ‖Cyclo.cyclicMeanSeq (fun m => lagRecord A B x₀ W h τ a b m ω) α N -
      Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B x₀ W h τ a b m]) α N‖} ≤
      ENNReal.ofReal (4 * sdeShortMemory K β ‖B * Q * Bᵀ‖ ‖initCov x₀ P‖ h / (N * η ^ 2)) := by
  obtain ⟨hZ, hS⟩ := lagRecord_shortMemory hA hβ hK B hc hm hL2 hQ hmean hx₀ hx₀m hx₀W hG hh
    hτ a b
  exact CyclicEstimator.cyclicEst_dev_le hZ hN (fun m _ => hS m N) α hη

/-- **Error bound for the limit**, SDE records: if `‖R̄_N − R‖ ≤ b` then
`P(‖R̂_N − R‖ ≥ b + η) ≤ 4S/(Nη²)`, `S = sdeShortMemory K β ‖B Q Bᵀ‖ ‖P₀‖ h`
(`CyclicEstimator.cyclicEst_error_le`). -/
@[tmio T, powerlib_foundation] theorem cyclicEst_error_le_lagRecord [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (hx₀m : ∀ l, ∫ ω, x₀ ω l ∂P = 0)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0)
    (hG : IsGaussianProcess (Strobo.noiseFamily x₀ W) P) {h τ : ℝ} (hh : 0 < h)
    (hτ : 0 ≤ τ) (a b : Fin n) {N : ℕ} (hN : 0 < N) (α : ℝ) {R : ℂ} {bias η : ℝ} (hη : 0 < η)
    (hb : ‖Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B x₀ W h τ a b m]) α N - R‖ ≤ bias) :
    P {ω | bias + η ≤
      ‖Cyclo.cyclicMeanSeq (fun m => lagRecord A B x₀ W h τ a b m ω) α N - R‖} ≤
      ENNReal.ofReal (4 * sdeShortMemory K β ‖B * Q * Bᵀ‖ ‖initCov x₀ P‖ h / (N * η ^ 2)) := by
  obtain ⟨hZ, hS⟩ := lagRecord_shortMemory hA hβ hK B hc hm hL2 hQ hmean hx₀ hx₀m hx₀W hG hh
    hτ a b
  exact CyclicEstimator.cyclicEst_error_le hZ hN (fun m _ => hS m N) α hη hb

/-- **The cyclic-correlation test stage on SDE records**, with explicit error probabilities and
no short-memory hypothesis: declare a cyclic component at `α` when `‖R̂_N‖ ≥ γ`; false alarm
`≤ 4S/(N(γ − b)²)` when `‖R̄_N‖ ≤ b < γ`, miss `≤ 4S/(Nη²)` when `‖R̄_N‖ ≥ γ + η`,
`S = sdeShortMemory K β ‖B Q Bᵀ‖ ‖P₀‖ h` (`CyclicEstimator.cyclicEst_test`). -/
@[tmio T, powerlib_foundation] theorem cyclicEst_test_lagRecord [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (hx₀m : ∀ l, ∫ ω, x₀ ω l ∂P = 0)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0)
    (hG : IsGaussianProcess (Strobo.noiseFamily x₀ W) P) {h τ : ℝ} (hh : 0 < h)
    (hτ : 0 ≤ τ) (a b : Fin n) {N : ℕ} (hN : 0 < N) (α γ : ℝ) :
    (∀ c, c < γ → ‖Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B x₀ W h τ a b m]) α N‖ ≤ c →
      P {ω | γ ≤ ‖Cyclo.cyclicMeanSeq (fun m => lagRecord A B x₀ W h τ a b m ω) α N‖} ≤
        ENNReal.ofReal (4 * sdeShortMemory K β ‖B * Q * Bᵀ‖ ‖initCov x₀ P‖ h /
          (N * (γ - c) ^ 2))) ∧
    (∀ η, 0 < η →
      γ + η ≤ ‖Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B x₀ W h τ a b m]) α N‖ →
      P {ω | ‖Cyclo.cyclicMeanSeq (fun m => lagRecord A B x₀ W h τ a b m ω) α N‖ < γ} ≤
        ENNReal.ofReal (4 * sdeShortMemory K β ‖B * Q * Bᵀ‖ ‖initCov x₀ P‖ h /
          (N * η ^ 2))) := by
  obtain ⟨hZ, hS⟩ := lagRecord_shortMemory hA hβ hK B hc hm hL2 hQ hmean hx₀ hx₀m hx₀W hG hh
    hτ a b
  exact CyclicEstimator.cyclicEst_test hZ hN (fun m _ => hS m N) α γ

omit [Fintype ι] in
/-- The free response decays: `|(Φ(t, 0) y)_i| ≤ K e^{−βt} Σ_l |y_l|`. -/
@[tmio T, powerlib_foundation] private theorem abs_free_le {K β : ℝ}
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (y : Fin n → ℝ) (p : ℝ≥0 × Fin n) :
    |∑ l, Periodic.transition A p.1 0 p.2 l * y l| ≤ K * Real.exp (-(β * p.1)) * ∑ l, |y l| := by
  have h1 := hK 0 p.1 p.1.2
  rw [sub_zero] at h1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((Lyapunov.abs_entry_le_norm _ _ _).trans h1) (abs_nonneg _)

/-- **Mean of the state from a deterministic initial state** `x(0) = y`: `E x(t) = Φ(t, 0) y`. -/
@[tmio T, powerlib_foundation] theorem integral_stateFrom_const [IsProbabilityMeasure P]
    (hA : Continuous A) (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) (y : Fin n → ℝ) (p : ℝ≥0 × Fin n) :
    P[stateFrom A B (fun _ => y) W p] = ∑ l, Periodic.transition A p.1 0 p.2 l * y l := by
  have h0 := integral_stateFrom hA B hc hm hL2 hQ hmean (x₀ := fun _ => 0)
    (fun _ => memLp_const 0) (fun _ => by simp) p
  change ∫ ω, stateRest A B W p ω ∂P = 0 at h0
  simp only [stateFrom_eq]
  rw [integral_add (integrable_const _)
    ((memLp_stateRest hA B hc hm hL2 hQ p).integrable one_le_two), h0, add_zero, integral_const]
  simp

/-- **Decay of the mean** from a deterministic initial state `y`, under
`‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`: `|E x_i(t)| ≤ K e^{−βt} Σ_l |y_l|`. -/
@[tmio T, powerlib_foundation] theorem abs_integral_stateFrom_const_le [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ}
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) (y : Fin n → ℝ) (p : ℝ≥0 × Fin n) :
    |P[stateFrom A B (fun _ => y) W p]| ≤ K * Real.exp (-(β * p.1)) * ∑ l, |y l| := by
  rw [integral_stateFrom_const hA B hc hm hL2 hQ hmean y p]
  exact abs_free_le hK y p

/-- **The short-memory hypothesis for uncentred SDE records.** For the state of
`dx = A(t) x dt + B dW` from a deterministic initial state `x(0) = y`, with
`‖Φ(t, s)‖ ≤ K e^{−β(t − s)}` and Gaussian noise, the lag products
`Z_m = x_a(m h + τ) x_b(m h)` (`h > 0`, `τ ≥ 0`) are square integrable and
`Σ_{n<N} |Cov(Z_m, Z_n)| ≤ sdeShortMemory K β ‖B Q Bᵀ‖ 0 h +
4 (K Σ_l |y_l|)² c e^{βτ}(1 + e^{−βh})/(1 − e^{−βh})`, `c = K³(1 + K²)‖B Q Bᵀ‖/(2β)`
(`rowSum_cov_lagProduct_add_le` with the mean bound `abs_integral_stateFrom_const_le`). -/
@[tmio T, powerlib_foundation] theorem lagRecord_shortMemory_const [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0)
    (hG : IsGaussianProcess (Strobo.noiseFamily (fun _ => (0 : Fin n → ℝ)) W) P)
    (y : Fin n → ℝ) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 ≤ τ) (a b : Fin n) :
    (∀ m, MemLp (lagRecord A B (fun _ => y) W h τ a b m) 2 P) ∧
      ∀ m N, ∑ n ∈ range N,
        |cov[lagRecord A B (fun _ => y) W h τ a b m, lagRecord A B (fun _ => y) W h τ a b n; P]| ≤
          sdeShortMemory K β ‖B * Q * Bᵀ‖ 0 h +
            4 * (K * ∑ l, |y l|) ^ 2 * (K ^ 3 * (1 + K ^ 2) * ‖B * Q * Bᵀ‖ / (2 * β)) *
              Real.exp (β * τ) * (1 + Real.exp (-(β * h))) / (1 - Real.exp (-(β * h))) := by
  have hX : IsGaussianProcess (stateRest A B W) P := isGaussianProcess_stateFrom hA B hc hm hG
  have h0 : ∀ p, P[stateRest A B W p] = 0 := integral_stateFrom hA B hc hm hL2 hQ hmean
    (x₀ := fun _ => 0) (fun _ => memLp_const 0) (fun _ => by simp)
  have hXL := memLp_stateRest hA B hc hm hL2 hQ
  have hK0 : 0 ≤ K := by
    have h := hK 0 0 le_rfl
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set μ : ℝ≥0 × Fin n → ℝ := fun p => ∑ l, Periodic.transition A p.1 0 p.2 l * y l with hμdef
  have hμ : ∀ p, |μ p| ≤ K * ∑ l, |y l| := fun p => by
    have he : Real.exp (-(β * p.1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ.le p.1.2))
    exact (abs_free_le hK y p).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK0 he)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  set u : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h + τ, by positivity⟩, a) with hu
  set v : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h, by positivity⟩, b) with hv
  have hZ : ∀ m, lagRecord A B (fun _ => y) W h τ a b m =
      fun ω => (μ (u m) + stateRest A B W (u m) ω) * (μ (v m) + stateRest A B W (v m) ω) := by
    intro m
    funext ω
    change stateFrom A B (fun _ => y) W (u m) ω * stateFrom A B (fun _ => y) W (v m) ω = _
    rw [stateFrom_eq, stateFrom_eq]
  refine ⟨fun m => ?_, fun m N => ?_⟩
  · rw [hZ, show (fun ω => (μ (u m) + stateRest A B W (u m) ω) *
        (μ (v m) + stateRest A B W (v m) ω)) = fun ω => μ (u m) * μ (v m) +
          μ (u m) * stateRest A B W (v m) ω + μ (v m) * stateRest A B W (u m) ω +
          stateRest A B W (u m) ω * stateRest A B W (v m) ω from funext fun ω => by ring]
    have h1 : MemLp (fun ω => μ (u m) * μ (v m) + μ (u m) * stateRest A B W (v m) ω) 2 P :=
      (memLp_const (μ (u m) * μ (v m))).add ((hXL (v m)).const_mul (μ (u m)))
    have h2 : MemLp (fun ω => μ (u m) * μ (v m) + μ (u m) * stateRest A B W (v m) ω +
        μ (v m) * stateRest A B W (u m) ω) 2 P := h1.add ((hXL (u m)).const_mul (μ (v m)))
    exact h2.add (Isserlis.memLp_mul hX h0 (u m) (v m))
  · simp only [hZ]
    refine (rowSum_cov_lagProduct_add_le hX h0 (fun p => (p.1 : ℝ)) hβ
      (abs_covariance_stateRest_le hA hβ hK B hc hm hL2 hQ hmean) μ hμ hh (u := u) (v := v)
      (fun _ => rfl) (fun _ => rfl) m N).trans (le_of_eq ?_)
    rw [abs_of_nonneg hτ]
    unfold sdeShortMemory
    ring

/-- **Bias of an uncentred SDE record.** From a deterministic initial state `y`, the expected
lag products exceed those of the response from rest by `E x_a(mh + τ) E x_b(mh)`, which decays
geometrically; so the cyclic means of the expected records differ by
`‖R̄_N(y) − R̄_N(0)‖ ≤ K² (Σ_l |y_l|)² e^{−βτ}/(N(1 − e^{−2βh}))`. -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMean_lagRecord_const_sub_le
    [IsProbabilityMeasure P] (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) (y : Fin n → ℝ) {h τ : ℝ} (hh : 0 < h)
    (hτ : 0 ≤ τ) (a b : Fin n) (α : ℝ) (N : ℕ) :
    ‖Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B (fun _ => y) W h τ a b m]) α N -
      Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B (fun _ => 0) W h τ a b m]) α N‖ ≤
      K ^ 2 * (∑ l, |y l|) ^ 2 * Real.exp (-(β * τ)) /
        (N * (1 - Real.exp (-(2 * β * h)))) := by
  have h0 : ∀ p, P[stateRest A B W p] = 0 := integral_stateFrom hA B hc hm hL2 hQ hmean
    (x₀ := fun _ => 0) (fun _ => memLp_const 0) (fun _ => by simp)
  have hXi : ∀ p, Integrable (stateRest A B W p) P := fun p =>
    (memLp_stateRest hA B hc hm hL2 hQ p).integrable one_le_two
  have hXL := memLp_stateRest hA B hc hm hL2 hQ
  set Sy := ∑ l, |y l| with hSy
  set μ : ℝ≥0 × Fin n → ℝ := fun p => ∑ l, Periodic.transition A p.1 0 p.2 l * y l with hμdef
  set u : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h + τ, by positivity⟩, a) with hu
  set v : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h, by positivity⟩, b) with hv
  have hE : ∀ m, P[lagRecord A B (fun _ => y) W h τ a b m] -
      P[lagRecord A B (fun _ => 0) W h τ a b m] = μ (u m) * μ (v m) := by
    intro m
    have hZ : lagRecord A B (fun _ => y) W h τ a b m = fun ω => (μ (u m) * μ (v m) +
        μ (u m) * stateRest A B W (v m) ω + μ (v m) * stateRest A B W (u m) ω) +
          stateRest A B W (u m) ω * stateRest A B W (v m) ω := by
      funext ω
      change stateFrom A B (fun _ => y) W (u m) ω * stateFrom A B (fun _ => y) W (v m) ω = _
      rw [stateFrom_eq, stateFrom_eq]
      simp only [hμdef]
      ring
    rw [hZ]
    change ∫ ω, _ ∂P - ∫ ω, stateRest A B W (u m) ω * stateRest A B W (v m) ω ∂P = _
    have i1 : Integrable (fun ω => μ (u m) * μ (v m) + μ (u m) * stateRest A B W (v m) ω) P :=
      (integrable_const (μ (u m) * μ (v m))).add ((hXi (v m)).const_mul (μ (u m)))
    have i2 : Integrable (fun ω => μ (u m) * μ (v m) + μ (u m) * stateRest A B W (v m) ω +
        μ (v m) * stateRest A B W (u m) ω) P := i1.add ((hXi (u m)).const_mul (μ (v m)))
    have i3 : Integrable (fun ω => stateRest A B W (u m) ω * stateRest A B W (v m) ω) P :=
      (hXL (u m)).integrable_mul (hXL (v m))
    rw [integral_add i2 i3, add_sub_cancel_right,
      integral_add i1 ((hXi (u m)).const_mul (μ (v m))),
      integral_add (integrable_const (μ (u m) * μ (v m))) ((hXi (v m)).const_mul (μ (u m))),
      integral_const, integral_const_mul, integral_const_mul, h0, h0]
    simp
  have hq1 : Real.exp (-(2 * β * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hgeom : ∑ m ∈ range N, Real.exp (-(2 * β * h)) ^ m ≤
      1 / (1 - Real.exp (-(2 * β * h))) := by
    rw [geom_sum_eq hq1.ne, show (Real.exp (-(2 * β * h)) ^ N - 1) / (Real.exp (-(2 * β * h)) - 1)
      = (1 - Real.exp (-(2 * β * h)) ^ N) / (1 - Real.exp (-(2 * β * h))) by
        rw [← neg_sub, ← neg_sub 1, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-(2 * β * h))).le N])
      (by linarith)
  have hterm : ∀ m : ℕ, |μ (u m) * μ (v m)| ≤
      K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) * Real.exp (-(2 * β * h)) ^ m := by
    intro m
    rw [abs_mul, ← Real.exp_nat_mul]
    have hK0 : 0 ≤ K := by
      have h := hK 0 0 le_rfl
      rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
      exact (norm_nonneg _).trans h
    have hS0 : 0 ≤ Sy := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |μ (u m)| * |μ (v m)| ≤ (K * Real.exp (-(β * (m * h + τ))) * Sy) *
          (K * Real.exp (-(β * (m * h))) * Sy) :=
          mul_le_mul (abs_free_le hK y (u m)) (abs_free_le hK y (v m)) (abs_nonneg _)
            (by positivity)
      _ = K ^ 2 * Sy ^ 2 * Real.exp (-(β * (m * h + τ)) + -(β * (m * h))) := by
          rw [Real.exp_add]; ring
      _ = K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) * Real.exp (m * -(2 * β * h)) := by
          rw [mul_assoc (K ^ 2 * Sy ^ 2), ← Real.exp_add]
          congr 2
          ring
  calc _ ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N, |P[lagRecord A B (fun _ => y) W h τ a b m] -
        P[lagRecord A B (fun _ => 0) W h τ a b m]| := norm_cyclicMeanSeq_sub_le _ _ α N
    _ ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N,
        K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) * Real.exp (-(2 * β * h)) ^ m := by
        gcongr with m
        rw [hE m]
        exact hterm m
    _ = (N : ℝ)⁻¹ * (K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) *
        ∑ m ∈ range N, Real.exp (-(2 * β * h)) ^ m) := by rw [← Finset.mul_sum]
    _ ≤ (N : ℝ)⁻¹ * (K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) *
        (1 / (1 - Real.exp (-(2 * β * h))))) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Record estimator for an uncentred SDE record.** From a deterministic initial state `y`
(otherwise as in `lagRecord_shortMemory_const`), for `N ≥ 1` samples,
`P(‖R̂_N − R̄_N‖ ≥ η) ≤ 4S/(Nη²)` with `S` the row-sum bound of `lagRecord_shortMemory_const`
(`CyclicEstimator.cyclicEst_dev_le`). -/
@[tmio T, powerlib_foundation] theorem cyclicEst_dev_le_lagRecord_const [IsProbabilityMeasure P]
    (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0)
    (hG : IsGaussianProcess (Strobo.noiseFamily (fun _ => (0 : Fin n → ℝ)) W) P)
    (y : Fin n → ℝ) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 ≤ τ) (a b : Fin n) {N : ℕ} (hN : 0 < N) (α : ℝ) {η : ℝ} (hη : 0 < η) :
    P {ω | η ≤ ‖Cyclo.cyclicMeanSeq (fun m => lagRecord A B (fun _ => y) W h τ a b m ω) α N -
      Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B (fun _ => y) W h τ a b m]) α N‖} ≤
      ENNReal.ofReal (4 * (sdeShortMemory K β ‖B * Q * Bᵀ‖ 0 h +
        4 * (K * ∑ l, |y l|) ^ 2 * (K ^ 3 * (1 + K ^ 2) * ‖B * Q * Bᵀ‖ / (2 * β)) *
          Real.exp (β * τ) * (1 + Real.exp (-(β * h))) / (1 - Real.exp (-(β * h)))) /
        (N * η ^ 2)) := by
  obtain ⟨hZ, hS⟩ := lagRecord_shortMemory_const hA hβ hK B hc hm hL2 hQ hmean hG y hh hτ a b
  exact CyclicEstimator.cyclicEst_dev_le hZ hN (fun m _ => hS m N) α hη

/-- **Floquet systems.** For a continuous `T`-periodic `A` whose complexified monodromy matrix has
spectral radius `< 1` there are `K` and `β > 0` such that, for every initial state as in
`lagRecord_shortMemory` and every record (`h > 0`, `τ ≥ 0`), the lag products are square
integrable with covariance row sums `≤ sdeShortMemory K β ‖B Q Bᵀ‖ ‖P₀‖ h`; so the bounds
`cyclicEst_dev_le_lagRecord`, `cyclicEst_error_le_lagRecord`, `cyclicEst_test_lagRecord` hold with
this constant. -/
@[tmio T, powerlib_foundation] theorem exists_shortMemory_floquet [IsProbabilityMeasure P]
    (hA : Continuous A) {T : ℝ} (hP : Function.Periodic A T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) < 1)
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) :
    ∃ K β : ℝ, 0 < β ∧ ∀ x₀ : Ω → Fin n → ℝ, (∀ l, MemLp (fun ω => x₀ ω l) 2 P) →
      (∀ l, ∫ ω, x₀ ω l ∂P = 0) → (∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0) →
      IsGaussianProcess (Strobo.noiseFamily x₀ W) P → ∀ h τ : ℝ, 0 < h → 0 ≤ τ → ∀ a b : Fin n,
      (∀ m, MemLp (lagRecord A B x₀ W h τ a b m) 2 P) ∧
      ∀ m N, ∑ n ∈ range N,
        |cov[lagRecord A B x₀ W h τ a b m, lagRecord A B x₀ W h τ a b n; P]| ≤
          sdeShortMemory K β ‖B * Q * Bᵀ‖ ‖initCov x₀ P‖ h := by
  obtain ⟨K, β, hβ, hK⟩ := exists_decay hA hP hT hρ
  exact ⟨K, β, hβ, fun x₀ hx₀ hx₀m hx₀W hG h τ hh hτ a b =>
    lagRecord_shortMemory hA hβ hK B hc hm hL2 hQ hmean hx₀ hx₀m hx₀W hG hh hτ a b⟩

/-! ## Bias against the periodic regime -/

/-- The mean of the state: `E x_i(t) = Σ_l Φ(t, 0)_{il} E x₀_l`. -/
@[tmio T, powerlib_foundation] private theorem integral_stateFrom_eq [IsProbabilityMeasure P]
    (hA : Continuous A) (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P) (p : ℝ≥0 × Fin n) :
    P[stateFrom A B x₀ W p] = ∑ l, Periodic.transition A p.1 0 p.2 l * ∫ ω, x₀ ω l ∂P := by
  have h0 := integral_stateFrom hA B hc hm hL2 hQ hmean (x₀ := fun _ => 0)
    (fun _ => memLp_const 0) (fun _ => by simp) p
  change ∫ ω, stateRest A B W p ω ∂P = 0 at h0
  rw [stateFrom_eq, integral_add ((memLp_free hx₀ p).integrable one_le_two)
    ((memLp_stateRest hA B hc hm hL2 hQ p).integrable one_le_two), h0, add_zero,
    integral_finsetSum _ fun l _ => ((hx₀ l).integrable one_le_two).const_mul _]
  simp [integral_const_mul]

/-- **Covariance of the state from a random initial state.** For an initial state `x₀` that is
square integrable and uncorrelated with the noise (its mean is arbitrary), for `0 ≤ s ≤ t`:
`Cov(x_i(t), x_j(s)) = (Φ(t, s) P(s))_{ij}`, where
`P(s) = Φ(s, 0) P₀ Φ(s, 0)ᵀ + ∫₀ˢ Φ(s, r) B Q Bᵀ Φ(s, r)ᵀ dr` (`LinearAlgebra.ltvCov`) is the
covariance flow started from `P₀ = initCov x₀ P`. -/
@[tmio T, powerlib_foundation] theorem covariance_stateFrom_of_le [IsProbabilityMeasure P]
    (hA : Continuous A) (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0) {p p' : ℝ≥0 × Fin n}
    (hle : (p'.1 : ℝ) ≤ p.1) :
    cov[stateFrom A B x₀ W p, stateFrom A B x₀ W p'; P] =
      (Periodic.transition A p.1 p'.1 *
        ltvCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) (initCov x₀ P) 0 p'.1) p.2 p'.2 := by
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  set F : ℝ≥0 × Fin n → Ω → ℝ := fun q ω => ∑ l, Periodic.transition A q.1 0 q.2 l * x₀ ω l
    with hF
  have hFm : ∀ q, MemLp (F q) 2 P := memLp_free hx₀
  have hRm : ∀ q, MemLp (stateRest A B W q) 2 P := memLp_stateRest hA B hc hm hL2 hQ
  have hS : ∀ q, stateFrom A B x₀ W q = F q + stateRest A B W q := fun q => stateFrom_eq B x₀ q
  have hx : ∀ q q', cov[F q, stateRest A B W q'; P] = 0 := fun q q' => by
    rw [hF, covariance_fun_sum_left (fun l => (hx₀ l).const_mul _) (hRm q')]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [covariance_const_mul_left, cov_init_stateRest hA B hc hm hL2 hQ hmean hx₀ hx₀W, mul_zero]
  have eF : cov[F p, F p'; P] = (Periodic.transition A p.1 0 * initCov x₀ P *
      (Periodic.transition A p'.1 0)ᵀ) p.2 p'.2 := by
    rw [hF, covariance_fun_sum_fun_sum (fun l => (hx₀ l).const_mul _)
      (fun l => (hx₀ l).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
      Matrix.transpose_apply, initCov, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    ring
  have eR := covariance_ltvSol_of_le hA hΦ hΦ0 B 0 hc hm hL2 hQ hmean p'.1.2 hle p.2 p'.2
  change cov[stateRest A B W p, stateRest A B W p'; P] = _ at eR
  have hL : ltvCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) (initCov x₀ P) 0 p'.1 =
      Periodic.transition A p'.1 0 * initCov x₀ P * (Periodic.transition A p'.1 0)ᵀ +
        ltvCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) 0 0 p'.1 := by
    simp [ltvCov]
  rw [hS, hS, covariance_add_left (hFm p) (hRm p) ((hFm p').add (hRm p')),
    covariance_add_right (hFm p) (hFm p') (hRm p'), covariance_add_right (hRm p) (hFm p') (hRm p'),
    hx, covariance_comm (stateRest A B W p), hx, eF, eR, hL, Matrix.mul_add, Matrix.add_apply,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, fund_cocycle hA hΦ hΦ0]
  simp

/-- **Bias against the periodic regime, from a random initial state.** For an initial state `x₀`
that is square integrable and uncorrelated with the noise, with arbitrary mean `E x₀` and
covariance `P₀ = initCov x₀ P`, the expected lag products `E Z_m = E[x_a(mh + τ) x_b(mh)]`
approach the sampled periodic autocovariance `c_m = (Φ(mh + τ, mh) P̄(mh))_{ab}`
(`PeriodicSDE.autoCov`, `P̄ = pullbackCov Φ (B Q Bᵀ)`) geometrically,
`|E Z_m − c_m| ≤ (K²(Σ_l |E x₀_l|)² + K³‖P₀ − P̄(0)‖) e^{−βτ} e^{−2βmh}`: the mean term
`Φ(t, 0) E x₀` and the covariance gap `Φ(t, 0)(P₀ − P̄(0))Φ(t, 0)ᵀ`
(`PeriodicCov.norm_ltvCov_sub_pullbackCov_le`) both decay. Hence
`‖R̄_N(E Z) − R̄_N(c)‖ ≤ (K²(Σ_l |E x₀_l|)² + K³‖P₀ − P̄(0)‖) e^{−βτ}/(N(1 − e^{−2βh}))`
(`x₀ = 0`: from rest; `x₀ = y`: a deterministic start). -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMean_lagRecord_sub_autoCov_le
    [IsProbabilityMeasure P] (hA : Continuous A) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0) {h τ : ℝ} (hh : 0 < h)
    (hτ : 0 ≤ τ) (a b : Fin n) (α : ℝ) (N : ℕ) :
    ‖Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B x₀ W h τ a b m]) α N -
      Cyclo.cyclicMeanSeq (fun m => PeriodicSDE.autoCov (Periodic.transition A) (B * Q * Bᵀ) τ a b
        (m * h)) α N‖ ≤
      (K ^ 2 * (∑ l, |∫ ω, x₀ ω l ∂P|) ^ 2 + K ^ 3 * ‖initCov x₀ P -
        pullbackCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) 0‖) * Real.exp (-(β * τ)) /
        (N * (1 - Real.exp (-(2 * β * h)))) := by
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin n) hA
  have hΦ0 : ∀ s, Periodic.transition A s s = 1 := LinearSystems.stateTransitionMatrix_self
  have hK0 : 0 ≤ K := by
    have h := hK 0 0 le_rfl
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set y : Fin n → ℝ := fun l => ∫ ω, x₀ ω l ∂P with hy
  set Sy := ∑ l, |y l| with hSy
  have hS0 : 0 ≤ Sy := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set D₀ := ‖initCov x₀ P - pullbackCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) 0‖
    with hD₀
  set u : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h + τ, by positivity⟩, a) with hu
  set v : ℕ → ℝ≥0 × Fin n := fun m => (⟨m * h, by positivity⟩, b) with hv
  have hSm : ∀ q, MemLp (stateFrom A B x₀ W q) 2 P := fun q => by
    rw [stateFrom_eq]; exact (memLp_free hx₀ q).add (memLp_stateRest hA B hc hm hL2 hQ q)
  have hE : ∀ m, P[lagRecord A B x₀ W h τ a b m] =
      cov[stateFrom A B x₀ W (u m), stateFrom A B x₀ W (v m); P] +
        P[stateFrom A B x₀ W (u m)] * P[stateFrom A B x₀ W (v m)] := fun m => by
    rw [covariance_eq_sub (hSm (u m)) (hSm (v m)), sub_add_cancel]
    rfl
  have hq1 : Real.exp (-(2 * β * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hterm : ∀ m : ℕ, |P[lagRecord A B x₀ W h τ a b m] -
      PeriodicSDE.autoCov (Periodic.transition A) (B * Q * Bᵀ) τ a b (m * h)| ≤
      ((K ^ 2 * Sy ^ 2 + K ^ 3 * D₀) * Real.exp (-(β * τ))) * Real.exp (-(2 * β * h)) ^ m := by
    intro m
    have hvu : ((v m).1 : ℝ) ≤ (u m).1 := by
      change (m : ℝ) * h ≤ m * h + τ
      linarith
    have hcov : |(Periodic.transition A (m * h + τ) (m * h) *
        ltvCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) (initCov x₀ P) 0 (m * h)) a b -
        PeriodicSDE.autoCov (Periodic.transition A) (B * Q * Bᵀ) τ a b (m * h)| ≤
        K ^ 3 * D₀ * Real.exp (-(β * τ)) * Real.exp (-(2 * β * h)) ^ m := by
      have h2 := (norm_ltvCov_sub_pullbackCov_le hA continuous_const hΦ hΦ0 hβ hK
        (q := ‖B * Q * Bᵀ‖) (fun _ => le_rfl) (initCov x₀ P) (t₀ := 0) (t := m * h)
        (by positivity)).2
      have h1 := hK (m * h) (m * h + τ) (by linarith)
      rw [add_sub_cancel_left] at h1
      rw [PeriodicSDE.autoCov, ← Matrix.sub_apply, ← Matrix.mul_sub]
      refine (Lyapunov.abs_entry_le_norm _ a b).trans ((norm_mul_le _ _).trans ?_)
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, sub_zero, show (m : ℝ) * -(2 * β * h) = -(2 * β * (m * h)) by ring]
      ring
    have hmu : |(∑ l, Periodic.transition A (u m).1 0 (u m).2 l * y l) *
        ∑ l, Periodic.transition A (v m).1 0 (v m).2 l * y l| ≤
        K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) * Real.exp (-(2 * β * h)) ^ m := by
      rw [abs_mul, ← Real.exp_nat_mul]
      calc _ ≤ (K * Real.exp (-(β * (m * h + τ))) * Sy) * (K * Real.exp (-(β * (m * h))) * Sy) :=
            mul_le_mul (abs_free_le hK y (u m)) (abs_free_le hK y (v m)) (abs_nonneg _)
              (by positivity)
        _ = K ^ 2 * Sy ^ 2 * Real.exp (-(β * (m * h + τ)) + -(β * (m * h))) := by
            rw [Real.exp_add]; ring
        _ = K ^ 2 * Sy ^ 2 * Real.exp (-(β * τ)) * Real.exp (m * -(2 * β * h)) := by
            rw [mul_assoc (K ^ 2 * Sy ^ 2), ← Real.exp_add]
            congr 2
            ring
    rw [hE m, covariance_stateFrom_of_le hA B hc hm hL2 hQ hmean hx₀ hx₀W hvu,
      integral_stateFrom_eq hA B hc hm hL2 hQ hmean hx₀,
      integral_stateFrom_eq hA B hc hm hL2 hQ hmean hx₀]
    change |(Periodic.transition A (m * h + τ) (m * h) *
        ltvCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) (initCov x₀ P) 0 (m * h)) a b +
        (∑ l, Periodic.transition A (u m).1 0 (u m).2 l * y l) *
          (∑ l, Periodic.transition A (v m).1 0 (v m).2 l * y l) -
        PeriodicSDE.autoCov (Periodic.transition A) (B * Q * Bᵀ) τ a b (m * h)| ≤ _
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add hcov hmu).trans (le_of_eq ?_))
    ring
  exact norm_cyclicMeanSeq_sub_le_geom (Real.exp_pos _).le hq1 hterm α N

/-- **Rate of the expected cyclic means against the periodic limit.** Let `A` be continuous and
`T`-periodic with `T = M h` (`M ≥ 1` records per period), with the decay bound
`‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`, and let `x₀` be square integrable and uncorrelated with the noise
(arbitrary mean and covariance `P₀`). The sampled periodic autocovariance
`c_m = (Φ(mh + τ, mh) P̄(mh))_{ab}` is `M`-periodic with `|c_m| ≤ D = K³‖B Q Bᵀ‖e^{−βτ}/(2β)`,
and the expected record means converge to its cyclic limit `R = periodicCyclicLimit c α M` (the
limit of `Cyclo.tendsto_cyclicMeanSeq_periodic`) at the rate, for `N ≥ 1`,
`‖R̄_N − R‖ ≤ (K²(Σ_l |E x₀_l|)² + K³‖P₀ − P̄(0)‖) e^{−βτ}/(N(1 − e^{−2βh})) +
M D (2 + 2/‖1 − e^{−iαM}‖)/N` (`norm_cyclicMean_lagRecord_sub_autoCov_le`,
`norm_cyclicMeanSeq_periodic_sub_le`); both terms are `O(1/N)`, and with `0 < 1 − e^{−2βh} ≤ 1`
the sum is at most `C/(N(1 − e^{−2βh}))`. -/
@[tmio T, powerlib_foundation] theorem norm_cyclicMean_lagRecord_sub_periodicCyclicLimit_le
    [IsProbabilityMeasure P] (hA : Continuous A) {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h)
    (hP : Function.Periodic A (M * h)) {K β : ℝ} (hβ : 0 < β)
    (hK : ∀ s t, s ≤ t → ‖Periodic.transition A t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (B : Matrix (Fin n) ι ℝ) (hc : ∀ k ω, Continuous fun u => W k u ω)
    (hm : ∀ k u, Measurable (W k u)) (hL2 : ∀ k u, MemLp (W k u) 2 P) {Q : Matrix ι ι ℝ}
    (hQ : ∀ k l u v, 0 ≤ u → 0 ≤ v → ∫ ω, W k u ω * W l v ω ∂P = Q k l * min u v)
    (hmean : ∀ k u, 0 ≤ u → ∫ ω, W k u ω ∂P = 0) {x₀ : Ω → Fin n → ℝ}
    (hx₀ : ∀ l, MemLp (fun ω => x₀ ω l) 2 P)
    (hx₀W : ∀ l k u, 0 ≤ u → ∫ ω, x₀ ω l * W k u ω ∂P = 0) {τ : ℝ} (hτ : 0 ≤ τ) (a b : Fin n)
    (α : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖Cyclo.cyclicMeanSeq (fun m => P[lagRecord A B x₀ W h τ a b m]) α N -
      periodicCyclicLimit (fun m => PeriodicSDE.autoCov (Periodic.transition A) (B * Q * Bᵀ) τ a b
        (m * h)) α M‖ ≤
      (K ^ 2 * (∑ l, |∫ ω, x₀ ω l ∂P|) ^ 2 + K ^ 3 * ‖initCov x₀ P -
        pullbackCov (Periodic.transition A) (fun _ => B * Q * Bᵀ) 0‖) * Real.exp (-(β * τ)) /
        (N * (1 - Real.exp (-(2 * β * h)))) +
      M * (K ^ 3 * ‖B * Q * Bᵀ‖ * Real.exp (-(β * τ)) / (2 * β)) *
        (2 + 2 / ‖1 - Complex.exp (-(α * M * Complex.I))‖) / N := by
  have hK0 : 0 ≤ K := by
    have h := hK 0 0 le_rfl
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hper : ∀ s t, s ≤ t → Periodic.transition A (t + M * h) (s + M * h) =
      Periodic.transition A t s :=
    PeriodicCov.transition_shift hA hP (by positivity)
  set c : ℕ → ℝ := fun m => PeriodicSDE.autoCov (Periodic.transition A) (B * Q * Bᵀ) τ a b
    (m * h) with hcdef
  have hcper : ∀ m, c (m + M) = c m := fun m => by
    simp only [hcdef]
    rw [show ((m + M : ℕ) : ℝ) * h = m * h + M * h by push_cast; ring]
    exact PeriodicSDE.autoCov_periodic hper (B * Q * Bᵀ) hτ a b (m * h)
  have hcD : ∀ m, |c m| ≤ K ^ 3 * ‖B * Q * Bᵀ‖ * Real.exp (-(β * τ)) / (2 * β) := fun m => by
    have h1 := hK (m * h) (m * h + τ) (by linarith)
    rw [add_sub_cancel_left] at h1
    have h2 := norm_pullbackCov_le (Q := fun _ => B * Q * Bᵀ) hβ hK (fun _ => le_rfl) (m * h)
    simp only [hcdef, PeriodicSDE.autoCov]
    refine (Lyapunov.abs_entry_le_norm _ a b).trans ((norm_mul_le _ _).trans ?_)
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Cyclo.cyclicMeanSeq c α N) _).trans
    (add_le_add ?_ ?_)
  · exact norm_cyclicMean_lagRecord_sub_autoCov_le hA hβ hK B hc hm hL2 hQ hmean hx₀ hx₀W hh hτ
      a b α N
  · exact norm_cyclicMeanSeq_periodic_sub_le hM hcper hcD α hN

end SDE

end CyclicEstimatorGaussian
end powerlib.Stochastic
