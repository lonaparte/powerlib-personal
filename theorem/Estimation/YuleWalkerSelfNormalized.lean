import dependencies.Mathlib
import theorem.Attributes
import theorem.Estimation.YuleWalker
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Exponential deviation of the Yule–Walker estimate: the self-normalised martingale

For a Gaussian AR(1) record `z_{k+1} = μ z_k + ε_{k+1}` the estimation error of the Yule–Walker
estimate is `μ̂_N − μ = M_N / D_N` with `M_N = Σ_{k<N} z_k ε_{k+1}` and `D_N = Σ_{k<N} z_k²`. The
process `exp(λ M_N − (λ² q / 2) D_N)` has expectation one for every `λ` (each factor is the
Gaussian moment generating function of `ε_{k+1}` given the past), and Chernoff's argument at
`λ = ±δ/q` bounds the deviation on the event `D_N ≥ d` by `2 e^{−δ² d/(2q)}`, for every `μ` (no
stability assumption), without diagonalising the quadratic forms (no Hanson–Wright inequality).

Scope.
* Innovations `ε_k` mutually independent and measurable, `ε_{k+1} ~ N(0, q)`, `q ≠ 0`; the
  initial value `ε_0 = z_0` is arbitrary (any law, no moment); the record is `arSeq μ ε`.
* The bound is for the joint event `|μ̂_N − μ| ≥ δ`, `D_N ≥ d`. The lower tail of the
  denominator `P(D_N < d)` is not bounded here (an exponential bound for it, e.g.
  `P(D_N ≤ (1 − η)(N − 1)q) ≤ e^{−(N−1)(−η − log(1 − η))/2}`, needs the shifted Gaussian integral
  `E e^{−θ(b + ε)²} ≤ (1 + 2θq)^{−1/2}` and is not formalised); for `μ = 0` it is
  `YuleWalker.measure_sum_sq_le_le` (`theorem/Estimation/YuleWalkerExponential.lean`), and in
  general the Chebyshev bound `YuleWalker.ywEst_deviation_le` remains.
* Generic mathematics; no model.

Source: V. H. de la Peña, "A general class of exponential inequalities for martingales and
ratios", Ann. Probab. 27 (1999) (self-normalised exponential martingale); P. J. Brockwell,
R. A. Davis, *Time Series: Theory and Methods* (1991) §8.1 (Yule–Walker estimation of an AR(1));
the ambient mode meter of IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1 and
of the ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026).

Results.
* `lintegral_exp_selfNormalized` — `E exp(λ M_N − (λ² q/2) D_N) = 1` for every `λ`, `N`.
* `measure_abs_ywEst_sub_ge_le` — `P(|μ̂_N − μ| ≥ δ, D_N ≥ d) ≤ 2 e^{−δ² d/(2q)}`.

Corrections.
* `YuleWalkerExponential` (exponential bounds only for `μ = 0`, Hanson–Wright needed for
  `μ ≠ 0`): on the event `D_N ≥ d` the deviation is exponentially small for every `μ`, by the
  self-normalised martingale, with no quadratic-form diagonalisation; with `d = cN` the bound is
  `2 e^{−cNδ²/(2q)}`.
-/

noncomputable section
namespace powerlib.Estimation.YuleWalker

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : ℝ} {ε : ℕ → Ω → ℝ} {q : ℝ≥0}

/-- **The self-normalised exponential martingale of an AR(1) record.** Independent innovations
`ε_k` (`ε_0 = z_0` arbitrary, `ε_{k+1} ~ N(0, q)`), `z = arSeq μ ε`: for every `λ` and `N`,
`E exp(λ Σ_{k<N} z_k ε_{k+1} − (λ² q / 2) Σ_{k<N} z_k²) = 1`. -/
@[tmio T, powerlib_foundation] theorem lintegral_exp_selfNormalized
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (lam : ℝ) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (lam * ∑ k ∈ range N, arSeq μ ε k ω * ε (k + 1) ω -
      lam ^ 2 * q / 2 * ∑ k ∈ range N, arSeq μ ε k ω ^ 2)) ∂P = 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    set S : Ω → ℝ := fun ω => lam * ∑ k ∈ range n, arSeq μ ε k ω * ε (k + 1) ω -
      lam ^ 2 * q / 2 * ∑ k ∈ range n, arSeq μ ε k ω ^ 2 with hS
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
      refine (measurable_const.mul (Finset.measurable_sum _ fun k hk => ?_)).sub
        (measurable_const.mul (Finset.measurable_sum _ fun k hk => ?_))
      · have hk' := Finset.mem_range.1 hk
        exact (hz k (by omega)).mul (hmj (k + 1) (by omega))
      · have hk' := Finset.mem_range.1 hk
        exact (hz k (by omega)).pow_const 2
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
      (exp (p.1.1 + (lam * p.1.2 * p.2 - lam ^ 2 * q / 2 * p.1.2 ^ 2))) with hFdef
    have hF : Measurable F := by fun_prop
    have hlhs : (fun ω => ENNReal.ofReal (exp (lam * ∑ k ∈ range (n + 1),
        arSeq μ ε k ω * ε (k + 1) ω - lam ^ 2 * q / 2 * ∑ k ∈ range (n + 1),
          arSeq μ ε k ω ^ 2))) = fun ω => F (V ω, ε (n + 1) ω) := by
      funext ω
      simp only [hFdef, hV, hS, sum_range_succ]
      congr 2
      ring
    have hinner : ∀ v : ℝ × ℝ, ∫⁻ t, F (v, t) ∂(P.map (ε (n + 1))) = ENNReal.ofReal (exp v.1) := by
      intro v
      rw [hlaw n]
      have hint : Integrable (fun t => exp (v.1 + (lam * v.2 * t - lam ^ 2 * q / 2 * v.2 ^ 2)))
          (gaussianReal 0 q) := by
        have := (integrable_exp_mul_gaussianReal (μ := 0) (v := q) (lam * v.2)).const_mul
          (exp (v.1 - lam ^ 2 * q / 2 * v.2 ^ 2))
        refine this.congr (Eventually.of_forall fun t => ?_)
        simp only
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [hFdef]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => (exp_pos _).le)]
      congr 1
      have e : ∀ t, exp (v.1 + (lam * v.2 * t - lam ^ 2 * q / 2 * v.2 ^ 2)) =
          exp (v.1 - lam ^ 2 * q / 2 * v.2 ^ 2) * exp (lam * v.2 * t) := fun t => by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [e]
      rw [integral_const_mul]
      have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := q)) (lam * v.2)
      simp only [mgf, id] at hmgf
      rw [hmgf, ← Real.exp_add]
      congr 1
      ring
    rw [hlhs, ← lintegral_map hF (hVm'.prodMk (hm (n + 1))), hprod,
      lintegral_prod _ hF.aemeasurable]
    simp_rw [hinner]
    rw [lintegral_map (by fun_prop) hVm']

/-- **Exponential deviation bound for the Yule–Walker estimate (Gaussian AR(1), any `μ`).**
Independent innovations, `ε_{k+1} ~ N(0, q)` (`q ≠ 0`), `ε_0 = z_0` arbitrary, `z = arSeq μ ε`;
`μ̂_N = ywEst z N`, `D_N = Σ_{k<N} z_k²`. For `δ > 0`, `d > 0`:
`P(|μ̂_N − μ| ≥ δ and D_N ≥ d) ≤ 2 e^{−δ² d/(2q)}`. -/
@[tmio T, powerlib_foundation] theorem measure_abs_ywEst_sub_ge_le
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {δ d : ℝ} (hδ : 0 < δ)
    (hd : 0 < d) (N : ℕ) :
    P.real {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) N - μ| ∧
      d ≤ ∑ k ∈ range N, arSeq μ ε k ω ^ 2} ≤ 2 * exp (-(δ ^ 2 * d / (2 * q))) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2 (by exact_mod_cast hq.symm)
  set c := δ ^ 2 * d / (2 * q) with hc
  set M : Ω → ℝ := fun ω => ∑ k ∈ range N, arSeq μ ε k ω * ε (k + 1) ω with hM
  set D : Ω → ℝ := fun ω => ∑ k ∈ range N, arSeq μ ε k ω ^ 2 with hD
  have hzm : ∀ k, Measurable (arSeq μ ε k) := fun k => measurable_arSeq fun j _ => hm j
  -- Chernoff–Markov for the exponential martingale at `λ`
  have hmark : ∀ lam : ℝ,
      P.real {ω | c ≤ lam * M ω - lam ^ 2 * q / 2 * D ω} ≤ exp (-c) := by
    intro lam
    have hSm : Measurable fun ω => ENNReal.ofReal (exp (lam * M ω - lam ^ 2 * q / 2 * D ω)) := by
      refine ENNReal.measurable_ofReal.comp (measurable_exp.comp ?_)
      exact (measurable_const.mul (Finset.measurable_sum _ fun k _ => (hzm k).mul (hm (k + 1)))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun k _ => (hzm k).pow_const 2))
    have h1 := meas_ge_le_lintegral_div (μ := P) hSm.aemeasurable
      (ENNReal.ofReal_pos.2 (exp_pos c)).ne' ENNReal.ofReal_ne_top
    rw [lintegral_exp_selfNormalized hm hind hlaw lam N] at h1
    have hsub : {ω | c ≤ lam * M ω - lam ^ 2 * q / 2 * D ω} ⊆
        {ω | ENNReal.ofReal (exp c) ≤ ENNReal.ofReal (exp (lam * M ω - lam ^ 2 * q / 2 * D ω))} :=
      fun ω h => ENNReal.ofReal_le_ofReal (exp_le_exp.2 h)
    have h2 := (measure_mono hsub).trans h1
    rw [measureReal_def]
    calc (P {ω | c ≤ lam * M ω - lam ^ 2 * q / 2 * D ω}).toReal
        ≤ (1 / ENNReal.ofReal (exp c)).toReal :=
          ENNReal.toReal_mono (by simp [exp_pos c]) h2
      _ = exp (-c) := by
          rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (exp_pos c).le, ENNReal.toReal_one,
            exp_neg, one_div]
  have hsub : {ω | δ ≤ |ywEst (fun k => arSeq μ ε k ω) N - μ| ∧
      d ≤ ∑ k ∈ range N, arSeq μ ε k ω ^ 2} ⊆
      {ω | c ≤ δ / q * M ω - (δ / q) ^ 2 * q / 2 * D ω} ∪
        {ω | c ≤ -δ / q * M ω - (-δ / q) ^ 2 * q / 2 * D ω} := by
    rintro ω ⟨h1, h2⟩
    have hD0 : 0 < D ω := hd.trans_le h2
    have hest : ywEst (fun k => arSeq μ ε k ω) N - μ = M ω / D ω := by
      rw [ywEst, sum_mul_succ_eq (e := fun k => ε k ω) (fun k => arSeq_succ μ ε k ω) N]
      have hD0' : (∑ k ∈ range N, arSeq μ ε k ω ^ 2) ≠ 0 := hD0.ne'
      simp only [hM, hD]
      field_simp
      ring
    rw [hest, abs_div, abs_of_pos hD0, le_div_iff₀ hD0] at h1
    have hq2 : ∀ s : ℝ, (s / q) ^ 2 * q / 2 * D ω = s ^ 2 * D ω / (2 * q) := fun s => by
      field_simp
    have hcD : c ≤ δ ^ 2 * D ω / (2 * q) := by
      rw [hc]; gcongr
    have hdq : δ ^ 2 * D ω / (2 * q) + δ ^ 2 * D ω / (2 * q) = δ / q * (δ * D ω) := by
      field_simp; ring
    rcases le_abs'.1 h1 with h | h
    · right
      simp only [Set.mem_ofPred_eq, hq2, neg_sq]
      have : δ / q * (δ * D ω) ≤ -δ / q * M ω := by
        rw [neg_div, neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · left
      simp only [Set.mem_ofPred_eq, hq2]
      have : δ / q * (δ * D ω) ≤ δ / q * M ω :=
        mul_le_mul_of_nonneg_left h (by positivity)
      linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hmark (δ / q), hmark (-δ / q)]

end powerlib.Estimation.YuleWalker
