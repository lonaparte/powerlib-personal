import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.LineDetection

/-! # Detection power of the CFAR ratio test; the Gaussian two-sided tail

`LineDetection.cfar_falseAlarm` gives the exact false-alarm probability `(1 + c/L)^{−L}` of the
CFAR ratio test (test-bin periodogram against the mean of `L` reference-bin periodograms, noise
variance unknown). This module bounds its detection probability under the alternative (a line at
the test bin) from below by the single-bin detection probability `P_D` at any normalised level
`γ`, minus the Poisson tail of the reference energy, and proves `P_D → 1` as the line amplitude or
the record length grows. It also gives the two-sided Gaussian tail used by the noise bounds of the
record classifier.

Scope.
* Record `y = x + w` on the window `0, …, M − 1`, `w` i.i.d. `N(0, v)`, `v ≠ 0` (unknown to the
  test), test bin `m none` and `L ≥ 1` reference bins `m (some r)`, all distinct in `(0, M/2)`;
  the deterministic part `x` has no content at the reference bins (any content at the test bin).
  Reference bins contaminated by other lines and unknown bin positions are not treated; coloured
  noise: `ColouredDetection.cfar_coloured_falseAlarm_le`, `cfar_coloured_miss_le`.
* Generic mathematics; no model.

Source: S. M. Kay, "Fundamentals of Statistical Signal Processing, Vol. II" (1998) §7.6
(periodogram detection) and §9.4 (CFAR detection); H. M. Finn, R. S. Johnson, RCA Review 29 (1968)
(cell-averaging CFAR); IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.4–§3.5
(spectral detection of oscillations in ambient data); ENTSO-E/WindEurope Technical Group on Forced
Oscillations, Report (2026) (detection of oscillations from records).

Results.
* `prob_abs_gt_le` — `P(|X| > η) ≤ e^{−η²/(2v)}` for `X ~ N(0, v)`, `η ≥ 0`.
* `cfar_detect_ge` — `P(c Σ_r I_r < L I₀) ≥ P_D(v/(2M), γv/M, |Y₀(x)|) −
  e^{−Lγ/c} Σ_{i<L} (Lγ/c)ⁱ/i!` for every `c > 0`, `γ ≥ 0`.
* `tendsto_cfar_detect` — along any filter, `P_D → 1` at every level implies CFAR detection
  `→ 1`.
* `tendsto_cfar_detect_amplitude` — `|Y₀(x_i)| → ∞` (fixed record): CFAR detection `→ 1`.
* `tendsto_cfar_detect_length` — records of length `M_n → ∞` with test-bin content `≥ a > 0`:
  CFAR detection `→ 1`.

Corrections.
* `LineDetection` (the CFAR test has only its false-alarm law): the test is consistent; its power
  is at least that of the known-variance single-bin test at any level `γ`, less the probability
  `e^{−Lγ/c} Σ_{i<L} (Lγ/c)ⁱ/i!` that the reference energy exceeds `Lγv/c`.
-/

noncomputable section
namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Complex Finset Filter Topology
open scoped NNReal ENNReal
open powerlib.Signal.CrossSpectrum (dft)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Two-sided Gaussian tail.** If `X ~ N(0, v)`, `v ≠ 0`, then
`P(|X| > η) ≤ e^{−η²/(2v)}` for `η ≥ 0` (one coordinate of a circular pair: the bound is the
exponential law `detectProb_zero` of `X² + Y²`). -/
@[tmio T, powerlib_foundation] theorem prob_abs_gt_le {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) {η : ℝ} (hη : 0 ≤ η) :
    P.real {ω | η < |X ω|} ≤ Real.exp (-(η ^ 2 / (2 * v))) := by
  set ν := gaussianReal 0 v
  have hA : MeasurableSet {x : ℝ | η < |x|} := measurableSet_lt measurable_const (by fun_prop)
  rw [hX.measureReal_eq (p := fun x => η < |x|) hA]
  have hsub : {x : ℝ | η < |x|} ×ˢ (Set.univ : Set ℝ) ⊆
      {p : ℝ × ℝ | η ^ 2 < (0 + p.1) ^ 2 + p.2 ^ 2} := by
    rintro ⟨a, b⟩ ⟨ha, -⟩
    simp only [Set.mem_ofPred_eq, zero_add] at ha ⊢
    have h1 : η ^ 2 < |a| ^ 2 := by gcongr
    rw [sq_abs] at h1
    nlinarith [sq_nonneg b]
  have hprod : ν.real {x : ℝ | η < |x|} =
      (ν.prod ν).real ({x : ℝ | η < |x|} ×ˢ (Set.univ : Set ℝ)) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  rw [hprod]
  refine (measureReal_mono hsub).trans_eq ?_
  rw [← detectProb, detectProb_zero hv (sq_nonneg η)]

/-! ## The CFAR ratio test under the alternative -/

section CFAR

variable {R : Type*} [Fintype R] [Nonempty R]

/-- **CFAR ratio test under H1: detection lower bound.** Setting of `cfar_falseAlarm` (test bin
`m none`, `L = |R|` reference bins `m (some r)`, all distinct in `(0, M/2)`, white Gaussian noise
`N(0, v)`), but the deterministic part `x` may have content `Y₀ = Y_{m none}(x)` at the test bin
(no content at the reference bins). For every `c > 0` and every normalised level `γ ≥ 0`:
`P(c Σ_r I_r(y) < L I₀(y)) ≥ P_D(v/(2M), γv/M, |Y₀|) − e^{−Lγ/c} Σ_{i<L} (Lγ/c)ⁱ/i!`. -/
@[tmio T, powerlib_foundation] theorem cfar_detect_ge {M : ℕ} {m : Option R → ℕ}
    (hm : Function.Injective m) (hpos : ∀ j, 0 < m j) (hlt : ∀ j, 2 * m j < M)
    {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ℤ → ℝ}
    (hx : ∀ r, dft M (2 * Real.pi * m (some r) / M) (fun k => (x k : ℂ)) 0 = 0) {c : ℝ}
    (hc : 0 < c) {γ : ℝ} (hγ : 0 ≤ γ) :
    detectProb (v / (2 * M)) (γ * v / M)
        ‖dft M (2 * Real.pi * m none / M) (fun k => (x k : ℂ)) 0‖ -
        Real.exp (-(Fintype.card R * γ / c)) *
          ∑ i ∈ range (Fintype.card R), (Fintype.card R * γ / c) ^ i / i.factorial ≤
      P.real {ω | c * ∑ r, periodogram M (m (some r)) (fun k => x k + w k ω) <
        Fintype.card R * periodogram M (m none) (fun k => x k + w k ω)} := by
  have hM0 : 0 < M := by have := hlt none; omega
  have : IsProbabilityMeasure P := (hlaw ⟨0, hM0⟩).isProbabilityMeasure
  have hL : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  set γ' := Fintype.card R * γ / c with hγ'
  have hA := periodogram_detectProb (hpos none) (hlt none) hind hlaw x γ
  have hB := sum_periodogram_falseAlarm (m := fun r => m (some r))
    (hm.comp (Option.some_injective R)) (fun r => hpos _) (fun r => hlt _) hv hind hlaw hx
    (show 0 ≤ γ' by positivity)
  have hsub : {ω | γ * v < periodogram M (m none) (fun k => x k + w k ω)} ⊆
      {ω | c * ∑ r, periodogram M (m (some r)) (fun k => x k + w k ω) <
        Fintype.card R * periodogram M (m none) (fun k => x k + w k ω)} ∪
      {ω | γ' * v < ∑ r, periodogram M (m (some r)) (fun k => x k + w k ω)} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hc'
    push Not at hc'
    obtain ⟨h1, h2⟩ := hc'
    have h3 : c * ∑ r, periodogram M (m (some r)) (fun k => x k + w k ω) ≤
        Fintype.card R * γ * v := by
      have := mul_le_mul_of_nonneg_left h2 hc.le
      rw [hγ'] at this
      calc _ ≤ c * (Fintype.card R * γ / c * v) := this
        _ = Fintype.card R * γ * v := by field_simp
    have h4 := mul_lt_mul_of_pos_left hω hL
    linarith
  have hU := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  rw [hA, hB] at hU
  linarith

/-- The Poisson (gamma) tail `e^{−y} Σ_{i<L} yⁱ/i!` tends to `0` as `y → ∞`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_exp_neg_mul_sum_pow (L : ℕ) :
    Tendsto (fun y : ℝ => Real.exp (-y) * ∑ i ∈ range L, y ^ i / i.factorial) atTop (𝓝 0) := by
  have h : ∀ i ∈ range L, Tendsto (fun y : ℝ => y ^ i * Real.exp (-y) / i.factorial) atTop
      (𝓝 0) := fun i _ => by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const (i.factorial : ℝ)
  have := tendsto_finsetSum (range L) h
  rw [Finset.sum_const_zero] at this
  refine this.congr fun y => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **CFAR detection tends to one with the detection probability of the test bin.** Along any
filter, if for every normalised level `γ ≥ 0` the single-bin detection probability
`P_D(v/(2M), γv/M, |Y₀(x)|)` tends to `1`, the CFAR detection probability tends to `1` (`c > 0`
fixed, reference bins without content). -/
@[tmio T, powerlib_foundation] theorem tendsto_cfar_detect {ι : Type*} {l : Filter ι}
    {M : ι → ℕ} {m : ι → Option R → ℕ} (hm : ∀ i, Function.Injective (m i))
    (hpos : ∀ i j, 0 < m i j) (hlt : ∀ i j, 2 * m i j < M i) {w : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hind : ∀ i, iIndepFun (fun k : Fin (M i) => w k) P)
    (hlaw : ∀ i, ∀ k : Fin (M i), HasLaw (w k) (gaussianReal 0 v) P) {x : ι → ℤ → ℝ}
    (hx : ∀ i r, dft (M i) (2 * Real.pi * m i (some r) / M i) (fun k => (x i k : ℂ)) 0 = 0)
    {c : ℝ} (hc : 0 < c)
    (hD : ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun i => detectProb (v / (2 * M i)) (γ * v / M i)
      ‖dft (M i) (2 * Real.pi * m i none / M i) (fun k => (x i k : ℂ)) 0‖) l (𝓝 1)) :
    Tendsto (fun i => P.real {ω | c * ∑ r, periodogram (M i) (m i (some r))
        (fun k => x i k + w k ω) <
      Fintype.card R * periodogram (M i) (m i none) (fun k => x i k + w k ω)}) l (𝓝 1) := by
  have hL : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun i => ?_⟩
  · obtain ⟨y, hy, hy0⟩ := (((tendsto_exp_neg_mul_sum_pow (Fintype.card R)).eventually
      (gt_mem_nhds (show 0 < (1 - a) / 2 by linarith))).and (eventually_ge_atTop 0)).exists
    set γ := c * y / Fintype.card R with hγ
    have hγ0 : 0 ≤ γ := by positivity
    have hγy : Fintype.card R * γ / c = y := by rw [hγ]; field_simp
    filter_upwards [(hD γ hγ0).eventually (lt_mem_nhds (show 1 - (1 - a) / 2 < 1 by linarith))]
      with i hi
    have h := cfar_detect_ge (hm i) (hpos i) (hlt i) hv (hind i) (hlaw i) (hx i) hc hγ0
    rw [hγy] at h
    linarith
  · have hM0 : 0 < M i := by have := hlt i none; omega
    have : IsProbabilityMeasure P := (hlaw i ⟨0, hM0⟩).isProbabilityMeasure
    exact measureReal_le_one.trans_lt ha

/-- **`P_D → 1` with the line amplitude.** Fixed record length and bins; a family of
deterministic parts `x_i` without content at the reference bins whose test-bin content
`|Y₀(x_i)|` tends to infinity: the CFAR detection probability tends to `1`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cfar_detect_amplitude {ι : Type*} {l : Filter ι}
    {M : ℕ} {m : Option R → ℕ} (hm : Function.Injective m) (hpos : ∀ j, 0 < m j)
    (hlt : ∀ j, 2 * m j < M) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun k : Fin M => w k) P)
    (hlaw : ∀ k : Fin M, HasLaw (w k) (gaussianReal 0 v) P) {x : ι → ℤ → ℝ}
    (hx : ∀ i r, dft M (2 * Real.pi * m (some r) / M) (fun k => (x i k : ℂ)) 0 = 0)
    (hamp : Tendsto (fun i => ‖dft M (2 * Real.pi * m none / M) (fun k => (x i k : ℂ)) 0‖) l
      atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i => P.real {ω | c * ∑ r, periodogram M (m (some r)) (fun k => x i k + w k ω) <
      Fintype.card R * periodogram M (m none) (fun k => x i k + w k ω)}) l (𝓝 1) := by
  have hM0 : 0 < M := by have := hlt none; omega
  have hs : v / (2 * (M : ℝ≥0)) ≠ 0 := by
    have : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
    exact div_ne_zero hv (mul_ne_zero two_ne_zero this)
  refine tendsto_cfar_detect (fun _ => hm) (fun _ => hpos) (fun _ => hlt) hv (fun _ => hind)
    (fun _ => hlaw) hx hc fun γ _ => ?_
  set t := γ * v / M
  set s : ℝ≥0 := v / (2 * M)
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (by exact_mod_cast hs.symm)
  have hsq : Tendsto (fun i => (‖dft M (2 * Real.pi * m none / M) (fun k => (x i k : ℂ)) 0‖ -
      √t) ^ 2 / (2 * s)) l atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ (-√t) hamp)).atTop_div_const (by positivity)
  have hlow : Tendsto (fun i => 1 - Real.exp (-((‖dft M (2 * Real.pi * m none / M)
      (fun k => (x i k : ℂ)) 0‖ - √t) ^ 2 / (2 * s)))) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun i => detectProb_le_one _ _ _)
  filter_upwards [hamp.eventually_ge_atTop (√t)] with i hi
  exact detectProb_ge hs hi

/-- **`P_D → 1` with the record length.** A sequence of records of lengths `M_n → ∞`, bins
`m_n`, deterministic parts `x_n` without content at the reference bins and test-bin content at
least `a > 0` (a line of fixed amplitude), noise i.i.d. `N(0, v)` on every window: the CFAR
detection probability tends to `1`. -/
@[tmio T, powerlib_foundation] theorem tendsto_cfar_detect_length {M : ℕ → ℕ}
    (hMt : Tendsto M atTop atTop) {m : ℕ → Option R → ℕ} (hm : ∀ n, Function.Injective (m n))
    (hpos : ∀ n j, 0 < m n j) (hlt : ∀ n j, 2 * m n j < M n) {w : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hind : ∀ n, iIndepFun (fun k : Fin (M n) => w k) P)
    (hlaw : ∀ n, ∀ k : Fin (M n), HasLaw (w k) (gaussianReal 0 v) P) {x : ℕ → ℤ → ℝ}
    (hx : ∀ n r, dft (M n) (2 * Real.pi * m n (some r) / M n) (fun k => (x n k : ℂ)) 0 = 0)
    {a : ℝ} (ha : 0 < a)
    (hamp : ∀ n, a ≤ ‖dft (M n) (2 * Real.pi * m n none / M n) (fun k => (x n k : ℂ)) 0‖)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => P.real {ω | c * ∑ r, periodogram (M n) (m n (some r))
        (fun k => x n k + w k ω) <
      Fintype.card R * periodogram (M n) (m n none) (fun k => x n k + w k ω)}) atTop (𝓝 1) := by
  refine tendsto_cfar_detect hm hpos hlt hv hind hlaw hx hc fun γ _ => ?_
  have h1 := (tendsto_detectProb_atTop hv γ ha).comp hMt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    (fun n => detectProb_le_one _ _ _)
  have hM0 : 0 < M n := by have := hlt n none; omega
  have hs : v / (2 * (M n : ℝ≥0)) ≠ 0 := by
    have : (M n : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
    exact div_ne_zero hv (mul_ne_zero two_ne_zero this)
  exact detectProb_mono hs _ ha.le (hamp n)

end CFAR

end powerlib.Stochastic.LineDetection
