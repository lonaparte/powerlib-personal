import dependencies.Mathlib
import theorem.Attributes
import theorem.Estimation.YuleWalkerSelfNormalized
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Lower tail of the Yule–Walker denominator and the unconditional exponential bound

For a Gaussian AR(1) record `z_{k+1} = μ z_k + ε_{k+1}` (`ε_{k+1} ~ N(0, q)` independent, `z_0`
arbitrary) the denominator `D_N = Σ_{k<N} z_k²` of the Yule–Walker estimate is, in the Laplace
order, at least a `q χ²` variable with one degree of freedom per innovation, whatever `μ`: given
the past, `z_{k+1}` is Gaussian with variance `q` and some mean `b`, and the shifted Gaussian
integral `E e^{−θ(b + ε)²} = (1 + 2θq)^{−1/2} e^{−θb²/(1 + 2θq)} ≤ (1 + 2θq)^{−1/2}` removes the
mean. Hence `P(Σ_{k<n} z_{k+1}² ≤ (1 − η) n q) ≤ e^{n(η + log(1 − η))/2}` (the `χ²` Chernoff rate
of `YuleWalker.measure_sum_sq_le_le`, now for every `μ`). With the self-normalised bound
`YuleWalker.measure_abs_ywEst_sub_ge_le` on the event `D_N ≥ d` this gives an unconditional
exponential deviation bound `P(|μ̂_{N+1} − μ| ≥ δ) ≤ 2 e^{−(1 − η)Nδ²/2} + e^{N(η + log(1 − η))/2}`,
and `≤ 3 e^{−c N δ²}` with `c = (log 2 − 1/2)/2` for `0 < δ ≤ 1`.

Scope.
* Innovations `ε_k` mutually independent and measurable, `ε_{k+1} ~ N(0, q)`, `q ≠ 0`; the
  initial value `ε_0 = z_0` is arbitrary (any law, no moment); the record is `arSeq μ ε` with any
  real `μ` (stable, critical or unstable: no stationarity is used).
* The threshold `(1 − η) n q` does not use the stationary variance `q/(1 − μ²)`: the bound is
  uniform in `μ`, and for `|μ| < 1` the true denominator is larger by the factor `1/(1 − μ²)`.
* Generic mathematics; no model.

Source: the self-normalised exponential martingale of V. H. de la Peña, Ann. Probab. 27 (1999),
and its lower-tail companion for the conditional variance (V. H. de la Peña, T. L. Lai,
Q.-M. Shao, *Self-Normalized Processes*, Springer 2009, ch. 10); the `χ²` Chernoff rate
(Laurent and Massart, Ann. Statist. 28 (2000), Lemma 1); P. J. Brockwell, R. A. Davis,
*Time Series: Theory and Methods* (1991) §8.1; the ambient mode meter of IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §2.1 and of the ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026).

Results.
* `integral_exp_neg_mul_add_sq_gaussianReal` — `E e^{−θ(b + X)²} = (1 + 2θq)^{−1/2}
  e^{−θb²/(1 + 2θq)}`, `X ~ N(0, q)`, `θ ≥ 0` (the shifted Gaussian integral).
* `lintegral_exp_neg_energy_le` — `E e^{−θ Σ_{k<n} z_{k+1}²} ≤ (1 + 2θq)^{−n/2}`.
* `measure_energy_le_le` — `P(Σ_{k<n} z_{k+1}² ≤ (1 − η) n q) ≤ e^{n(η + log(1 − η))/2}`.
* `measure_abs_ywEst_sub_ge_le_exp` — the unconditional bound in `η`.
* `measure_abs_ywEst_sub_ge_le_uniform` — `P(|μ̂_{N+1} − μ| ≥ δ) ≤ 3 e^{−c N δ²}`, `δ ≤ 1`.

Corrections.
* `YuleWalkerSelfNormalized` (lower tail of the denominator for `μ ≠ 0` not formalised) and
  `YuleWalkerExponential` (exponential bounds only for `μ = 0`): the denominator of a correlated
  Gaussian AR(1) record has an exponential lower tail with the `χ²` rate, uniformly in `μ`, and
  the Yule–Walker estimate obeys `P(|μ̂_N − μ| ≥ δ) ≤ C e^{−cNδ²}` for every real `μ`.
-/

noncomputable section
namespace powerlib.Estimation.YuleWalker

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal ENNReal

/-- **The shifted Gaussian integral.** For `X ~ N(0, q)`, `q ≠ 0`, `θ ≥ 0` and every shift `b`:
`E e^{−θ(b + X)²} = (1 + 2θq)^{−1/2} e^{−θb²/(1 + 2θq)}`. -/
@[tmio T, powerlib_foundation] theorem integral_exp_neg_mul_add_sq_gaussianReal {q : ℝ≥0}
    (hq : q ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) :
    ∫ x, exp (-(θ * (b + x) ^ 2)) ∂gaussianReal 0 q =
      (√(1 + 2 * θ * q))⁻¹ * exp (-(θ * b ^ 2 / (1 + 2 * θ * q))) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  set s : ℝ := 1 + 2 * θ * q with hsdef
  have hs : 0 < s := by positivity
  set a : ℝ := s / (2 * q) with hadef
  have ha : 0 < a := by positivity
  rw [integral_gaussianReal_eq_integral_smul hq]
  have e : ∀ x : ℝ, gaussianPDFReal 0 q x • exp (-(θ * (b + x) ^ 2)) =
      ((√(2 * π * q))⁻¹ * exp (-(θ * b ^ 2 / s))) * exp (-a * (x + θ * b / a) ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add, mul_assoc _ (exp _), ← exp_add]
    congr 2
    rw [hadef, hsdef]
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun x => exp (-a * x ^ 2)),
    integral_gaussian]
  have h1 : π / a = 2 * π * q / s := by rw [hadef]; field_simp
  have h2 : 0 < √(2 * π * q) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < √s := Real.sqrt_pos.mpr hs
  rw [h1, Real.sqrt_div (by positivity)]
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : ℝ} {ε : ℕ → Ω → ℝ} {q : ℝ≥0}

/-- **Laplace bound for the energy of a Gaussian AR(1) record, any `μ`.** Independent
innovations `ε_k` (`ε_0 = z_0` arbitrary, `ε_{k+1} ~ N(0, q)`, `q ≠ 0`), `z = arSeq μ ε`; for
`θ ≥ 0` and every `n`: `E e^{−θ Σ_{k<n} z_{k+1}²} ≤ (1 + 2θq)^{−n/2}`. -/
@[tmio T, powerlib_foundation] theorem lintegral_exp_neg_energy_le
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(θ * ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2))) ∂P ≤
      ENNReal.ofReal ((√(1 + 2 * θ * q))⁻¹ ^ n) := by
  set r : ℝ := (√(1 + 2 * θ * q))⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    set S : Ω → ℝ := fun ω => ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2 with hS
    set V : Ω → ℝ × ℝ := fun ω => (S ω, arSeq μ ε n ω) with hV
    -- `V` is a function of `ε_0, …, ε_n`
    have hmj : ∀ j, j ≤ n → Measurable[⨆ j ∈ Set.Iio (n + 1),
        MeasurableSpace.comap (ε j) inferInstance] (ε j) := fun j hj =>
      measurable_iff_comap_le.2 (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio (n + 1)) =>
        MeasurableSpace.comap (ε i) inferInstance) j (by simp; omega))
    have hz : ∀ k, k ≤ n → Measurable[⨆ j ∈ Set.Iio (n + 1),
        MeasurableSpace.comap (ε j) inferInstance] (arSeq μ ε k) := fun k hk =>
      measurable_arSeq fun j hj => hmj j (by omega)
    have hSm : Measurable[⨆ j ∈ Set.Iio (n + 1),
        MeasurableSpace.comap (ε j) inferInstance] S := by
      refine Finset.measurable_sum _ fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      exact (hz (k + 1) (by omega)).pow_const 2
    have hVm : Measurable[⨆ j ∈ Set.Iio (n + 1),
        MeasurableSpace.comap (ε j) inferInstance] V := hSm.prodMk (hz n le_rfl)
    have hle : (⨆ j ∈ Set.Iio (n + 1), MeasurableSpace.comap (ε j) inferInstance) ≤ mΩ :=
      iSup₂_le fun j _ => (hm j).comap_le
    have hVm' : Measurable V := hVm.mono hle le_rfl
    have hI : IndepFun V (ε (n + 1)) P := by
      rw [IndepFun_iff_Indep]
      have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
        (fun i => (hm i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind)
        (S := Set.Iio (n + 1)) (T := {n + 1}) (by simp)
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h hVm.comap_le) ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ ({n + 1} : Set ℕ)) =>
        MeasurableSpace.comap (ε i) inferInstance) (n + 1) rfl
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hVm'.aemeasurable
      (hm (n + 1)).aemeasurable).1 hI
    set F : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal
      (exp (-(θ * p.1.1)) * exp (-(θ * (μ * p.1.2 + p.2) ^ 2))) with hFdef
    have hF : Measurable F := by fun_prop
    have hlhs : (fun ω => ENNReal.ofReal (exp (-(θ * ∑ k ∈ range (n + 1),
        arSeq μ ε (k + 1) ω ^ 2)))) = fun ω => F (V ω, ε (n + 1) ω) := by
      funext ω
      simp only [hFdef, hV, hS, sum_range_succ, arSeq_succ]
      rw [← exp_add]
      congr 2
      ring
    have hinner : ∀ v : ℝ × ℝ, ∫⁻ t, F (v, t) ∂(P.map (ε (n + 1))) ≤
        ENNReal.ofReal (exp (-(θ * v.1))) * ENNReal.ofReal r := by
      intro v
      rw [hlaw n]
      have hval := integral_exp_neg_mul_add_sq_gaussianReal hq hθ (μ * v.2)
      have hint : Integrable (fun t => exp (-(θ * (μ * v.2 + t) ^ 2))) (gaussianReal 0 q) := by
        refine Integrable.of_integral_ne_zero ?_
        rw [hval]
        have : 0 < √(1 + 2 * θ * q) := Real.sqrt_pos.2 (by positivity)
        positivity
      simp only [hFdef]
      simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
      rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t => (exp_pos _).le), hval]
      gcongr
      calc (√(1 + 2 * θ * q))⁻¹ * exp (-(θ * (μ * v.2) ^ 2 / (1 + 2 * θ * q)))
          ≤ (√(1 + 2 * θ * q))⁻¹ * 1 := by
            gcongr
            rw [exp_le_one_iff, neg_nonpos]
            positivity
        _ = r := mul_one _
    rw [hlhs, ← lintegral_map hF (hVm'.prodMk (hm (n + 1))), hprod,
      lintegral_prod _ hF.aemeasurable]
    calc ∫⁻ v, ∫⁻ t, F (v, t) ∂(P.map (ε (n + 1))) ∂(P.map V)
        ≤ ∫⁻ v, ENNReal.ofReal (exp (-(θ * v.1))) * ENNReal.ofReal r ∂(P.map V) :=
          lintegral_mono hinner
      _ = (∫⁻ ω, ENNReal.ofReal (exp (-(θ * S ω))) ∂P) * ENNReal.ofReal r := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_map (by fun_prop) hVm']
      _ ≤ ENNReal.ofReal (r ^ n) * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (r ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- **Lower tail of the energy of a Gaussian AR(1) record, any `μ`.** Under the hypotheses of
`lintegral_exp_neg_energy_le`, for `0 < η < 1` and every `n`:
`P(Σ_{k<n} z_{k+1}² ≤ (1 − η) n q) ≤ e^{n(η + log(1 − η))/2}` (the exponent is negative). -/
@[tmio T, powerlib_foundation] theorem measure_energy_le_le
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (n : ℕ) :
    P.real {ω | ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2 ≤ (1 - η) * n * q} ≤
      exp (n * (η + log (1 - η)) / 2) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  have h1η : 0 < 1 - η := by linarith
  set θ : ℝ := η / (2 * q * (1 - η)) with hθdef
  have hθ : 0 ≤ θ := by positivity
  set d : ℝ := (1 - η) * n * q with hd
  have hzm : ∀ k, Measurable (arSeq μ ε k) := fun k => measurable_arSeq fun j _ => hm j
  have hf : Measurable fun ω => ENNReal.ofReal
      (exp (-(θ * ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2))) := by
    refine ENNReal.measurable_ofReal.comp (measurable_exp.comp ?_)
    exact (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (hzm (k + 1)).pow_const 2)).neg
  have h1 := meas_ge_le_lintegral_div (μ := P) hf.aemeasurable
    (ENNReal.ofReal_pos.2 (exp_pos (-(θ * d)))).ne' ENNReal.ofReal_ne_top
  have hsub : {ω | ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2 ≤ d} ⊆
      {ω | ENNReal.ofReal (exp (-(θ * d))) ≤
        ENNReal.ofReal (exp (-(θ * ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2)))} := by
    intro ω h
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    exact neg_le_neg (mul_le_mul_of_nonneg_left h hθ)
  have h2 := (measure_mono hsub).trans (h1.trans (ENNReal.div_le_div_right
    (lintegral_exp_neg_energy_le hm hind hlaw hq hθ n) _))
  have hs : 1 + 2 * θ * q = 1 / (1 - η) := by rw [hθdef]; field_simp; ring
  have hr : (√(1 + 2 * θ * q))⁻¹ = exp (log (1 - η) / 2) := by
    rw [hs, Real.sqrt_div' _ h1η.le, Real.sqrt_one, one_div, inv_inv,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1η]
    ring_nf
  rw [hr, ← exp_nat_mul] at h2
  rw [measureReal_def]
  calc (P {ω | ∑ k ∈ range n, arSeq μ ε (k + 1) ω ^ 2 ≤ d}).toReal
      ≤ (ENNReal.ofReal (exp (n * (log (1 - η) / 2))) /
          ENNReal.ofReal (exp (-(θ * d)))).toReal :=
        ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top
          (ENNReal.ofReal_pos.2 (exp_pos _)).ne') h2
    _ = exp (n * (η + log (1 - η)) / 2) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (exp_pos _).le,
          ENNReal.toReal_ofReal (exp_pos _).le, ← exp_sub]
        congr 1
        rw [hd, hθdef]
        field_simp
        ring

/-- **Unconditional exponential deviation bound for the Yule–Walker estimate (Gaussian AR(1),
any `μ`).** Independent innovations, `ε_{k+1} ~ N(0, q)` (`q ≠ 0`), `ε_0 = z_0` arbitrary,
`z = arSeq μ ε`. For `δ > 0`, `0 < η < 1` and `N > 0`, with `N + 1` samples:
`P(|μ̂_{N+1} − μ| ≥ δ) ≤ 2 e^{−(1 − η) N δ²/2} + e^{N(η + log(1 − η))/2}`. -/
@[tmio T, powerlib_foundation] theorem measure_abs_ywEst_sub_ge_le_exp
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (hη1 : η < 1) {N : ℕ} (hN : 0 < N) :
    P.real {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) (N + 1) - μ|} ≤
      2 * exp (-((1 - η) * N * δ ^ 2 / 2)) + exp (N * (η + log (1 - η)) / 2) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  set d : ℝ := (1 - η) * N * q with hd
  have hd0 : 0 < d := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    have : 0 < 1 - η := by linarith
    positivity
  have hsub : {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) (N + 1) - μ|} ⊆
      {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) (N + 1) - μ| ∧
        d ≤ ∑ k ∈ range (N + 1), arSeq μ ε k ω ^ 2} ∪
      {ω | ∑ k ∈ range N, arSeq μ ε (k + 1) ω ^ 2 ≤ d} := by
    intro ω h
    by_cases hD : d ≤ ∑ k ∈ range (N + 1), arSeq μ ε k ω ^ 2
    · exact Or.inl ⟨h, hD⟩
    · right
      push Not at hD
      simp only [Set.mem_ofPred_eq]
      rw [sum_range_succ'] at hD
      nlinarith [sq_nonneg (arSeq μ ε 0 ω)]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := measure_abs_ywEst_sub_ge_le hm hind hlaw hq (μ := μ) hδ hd0 (N + 1)
  have h2 := measure_energy_le_le hm hind hlaw hq (μ := μ) hη hη1 N
  have e : δ ^ 2 * d / (2 * q) = (1 - η) * N * δ ^ 2 / 2 := by rw [hd]; field_simp
  rw [e] at h1
  linarith

/-- **Unconditional exponential Yule–Walker bound with explicit constants.** Under the
hypotheses of `measure_abs_ywEst_sub_ge_le_exp`, for `0 < δ ≤ 1` and `N > 0`:
`P(|μ̂_{N+1} − μ| ≥ δ) ≤ 3 e^{−c N δ²}` with `c = (log 2 − 1/2)/2 > 0`, for every real `μ`. -/
@[tmio T, powerlib_foundation] theorem measure_abs_ywEst_sub_ge_le_uniform
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {N : ℕ} (hN : 0 < N) :
    P.real {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) (N + 1) - μ|} ≤
      3 * exp (-((log 2 - 1 / 2) / 2 * N * δ ^ 2)) := by
  have h := measure_abs_ywEst_sub_ge_le_exp hm hind hlaw hq (μ := μ) hδ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hN
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hlog : log (1 - 1 / 2) = -log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  rw [hlog] at h
  have e1 : exp (-((1 - 1 / 2) * N * δ ^ 2 / 2)) ≤ exp (-((log 2 - 1 / 2) / 2 * N * δ ^ 2)) := by
    rw [exp_le_exp, neg_le_neg_iff]
    have : 0 ≤ N * δ ^ 2 := by positivity
    nlinarith
  have e2 : exp (N * (1 / 2 + -log 2) / 2) ≤ exp (-((log 2 - 1 / 2) / 2 * N * δ ^ 2)) := by
    rw [exp_le_exp]
    have : 0 ≤ (log 2 - 1 / 2) / 2 * N := by
      have : 0 ≤ log 2 - 1 / 2 := by linarith
      positivity
    nlinarith
  linarith

end powerlib.Estimation.YuleWalker
