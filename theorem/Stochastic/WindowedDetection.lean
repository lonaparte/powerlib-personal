import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.CFARDetection
import theorem.Signal.Leakage

/-! # Line detection on arbitrary windows: noise tails with leakage

The exact false-alarm and detection laws of `theorem/Stochastic/LineDetection.lean` hold at the
Fourier bins `2πm/M` of the rectangular window, where the noise bins are independent circular
Gaussians. A window that is not an integer number of pump or line periods (or a taper, or a probe
off the Fourier grid) loses both properties: the content leaks into the probe (bounded
deterministically in `theorem/Signal/Leakage.lean`) and the noise statistic is no longer
circular. This module gives distribution-free-in-the-window Gaussian tails and carries the
leakage through them:
* any real linear form of independent `N(0, v)` samples has the tail
  `P(|Σ aₙ eₙ| > r) ≤ e^{−r²/(2vs)}` (`s ≥ Σ aₙ²`); any complex one
  `P(|Σ cₙ eₙ| > r) ≤ 2 e^{−r²/(4vs)}` (`s ≥ Σ |cₙ|²`), through the real and imaginary parts;
* the windowed DFT of white noise at ANY frequency `θ`, any window `w`, any length `M`:
  `P(|W(e)| > r) ≤ 2 e^{−r²/(4v‖w‖²)}`, `‖w‖² = Σ_{k<M} |w_k|²`;
* false alarm with leakage: content with `|W(x)| ≤ ℓ < Λ` gives
  `P(|W(x + e)| > Λ) ≤ 2 e^{−(Λ − ℓ)²/(4v‖w‖²)}`; detection with leakage: content with
  `|W(x)| ≥ a > Λ` (the line minus the leakage of the rest) gives
  `P(|W(x + e)| ≤ Λ) ≤ 2 e^{−(a − Λ)²/(4v‖w‖²)}`.

Scope.
* Noise: `M` independent `N(0, v)` samples (`iIndepFun` on `Fin M`, `HasLaw … (gaussianReal 0 v)`),
  `v ≠ 0`, on an arbitrary probability space. Windows `w : ℕ → ℂ` and probe frequencies are
  arbitrary; the bounds use only `‖w‖²`, so they are not exact (at an aligned Fourier bin of the
  rectangular window the exact laws of `LineDetection` are sharper: `e^{−M r²/v}` instead of
  `2 e^{−M r²/(4v)}`).
* Generic mathematics; no model family, no measured record (Rules §2a). Record-level use: the
  half-line stage on non-aligned windows, `theorem/ParametricResonance/HalfLineWindow.lean`.

Source: S. M. Kay, *Fundamentals of Statistical Signal Processing, Vol. II: Detection Theory*
(1998) §7.6 (sinusoid detection); F. J. Harris, Proc. IEEE 66(1) (1978) (leakage of windows);
IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (windowed single-bin DFT);
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026) (detection from
measured records); Gaussian tails: `Stochastic.LineDetection.prob_abs_gt_le`,
`LineDetection.hasLaw_sum_mul`.

Results.
* `prob_abs_sum_mul_gt_le`, `prob_norm_sum_mul_gt_le` — tails of real and complex linear forms.
* `prob_norm_wdft_gt_le` — the windowed DFT of white noise, any window and frequency.
* `prob_norm_wdft_add_gt_le` — false alarm with leakage; `prob_norm_wdft_add_le_le` — miss
  probability with leakage; `prob_le_le_of_lt_le` — a tail bound `2 e^{−r²/c}` on the open
  events `{Y > r}`, `r < d`, holds on the closed event `{Y ≥ d}`.

Corrections.
None: an extension of the white-noise bin laws of `LineDetection` to non-aligned windows.
-/

noncomputable section

namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal
open powerlib.Signal.CrossSpectrum (wdft wdft_add)
open powerlib.Signal.Leakage (wdft_eq_sum)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Tail of a real linear form of white Gaussian noise**: independent `eₙ ~ N(0, v)`, `v ≠ 0`,
`Σ aₙ² ≤ s`, `r ≥ 0`: `P(|Σ aₙ eₙ| > r) ≤ e^{−r²/(2vs)}`. -/
@[tmio T, powerlib_foundation] theorem prob_abs_sum_mul_gt_le {ι : Type*} [Fintype ι]
    {e : ι → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun e P)
    (hlaw : ∀ n, HasLaw (e n) (gaussianReal 0 v) P) (a : ι → ℝ) {s r : ℝ}
    (has : ∑ n, a n ^ 2 ≤ s) (hr : 0 ≤ r) :
    P.real {ω | r < |∑ n, a n * e n ω|} ≤ Real.exp (-(r ^ 2 / (2 * v * s))) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  rcases (Finset.sum_nonneg fun n _ => sq_nonneg (a n) : (0 : ℝ) ≤ ∑ n, a n ^ 2).eq_or_lt with
    h0 | hpos
  · have ha : ∀ n, a n = 0 := fun n => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => sq_nonneg (a n))).1 h0.symm n
        (Finset.mem_univ n)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have : {ω | r < |∑ n, a n * e n ω|} = ∅ := by
      ext ω; simp [ha, not_lt.2 hr]
    rw [this, measureReal_empty]
    positivity
  · have hlawS := hasLaw_sum_mul hind hlaw a
    have hne : v * (∑ n, a n ^ 2).toNNReal ≠ 0 :=
      mul_ne_zero hv (by simpa [Real.toNNReal_eq_zero, not_le] using hpos)
    refine (prob_abs_gt_le hne hlawS hr).trans ?_
    rw [Real.exp_le_exp, neg_le_neg_iff]
    push_cast
    rw [Real.coe_toNNReal _ hpos.le]
    refine div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) ?_
    have := mul_le_mul_of_nonneg_left has (v.2 : (0 : ℝ) ≤ v)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num)

/-- **Tail of a complex linear form of white Gaussian noise**: independent `eₙ ~ N(0, v)`,
`v ≠ 0`, `Σ |cₙ|² ≤ s`, `r ≥ 0`: `P(|Σ cₙ eₙ| > r) ≤ 2 e^{−r²/(4vs)}`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_sum_mul_gt_le {ι : Type*} [Fintype ι]
    {e : ι → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun e P)
    (hlaw : ∀ n, HasLaw (e n) (gaussianReal 0 v) P) (c : ι → ℂ) {s r : ℝ}
    (hcs : ∑ n, ‖c n‖ ^ 2 ≤ s) (hr : 0 ≤ r) :
    P.real {ω | r < ‖∑ n, c n * (e n ω : ℂ)‖} ≤ 2 * Real.exp (-(r ^ 2 / (4 * v * s))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hre : ∑ n, (c n).re ^ 2 ≤ s := (Finset.sum_le_sum fun n _ => by
    have := Complex.sq_norm (c n); rw [Complex.normSq_apply] at this; nlinarith
      [sq_nonneg (c n).im]).trans hcs
  have him : ∑ n, (c n).im ^ 2 ≤ s := (Finset.sum_le_sum fun n _ => by
    have := Complex.sq_norm (c n); rw [Complex.normSq_apply] at this; nlinarith
      [sq_nonneg (c n).re]).trans hcs
  have hr2 : 0 ≤ r / √2 := by positivity
  have h1 := prob_abs_sum_mul_gt_le hv hind hlaw (fun n => (c n).re) hre hr2
  have h2 := prob_abs_sum_mul_gt_le hv hind hlaw (fun n => (c n).im) him hr2
  have hsub : {ω | r < ‖∑ n, c n * (e n ω : ℂ)‖} ⊆
      {ω | r / √2 < |∑ n, (c n).re * e n ω|} ∪ {ω | r / √2 < |∑ n, (c n).im * e n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    set z := ∑ n, c n * (e n ω : ℂ)
    have hzre : z.re = ∑ n, (c n).re * e n ω := by simp [z, Complex.re_sum]
    have hzim : z.im = ∑ n, (c n).im * e n ω := by simp [z, Complex.im_sum]
    rw [← hzre] at hc
    rw [← hzim] at hc
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have a1 := sq_le_sq' (abs_le.1 hc.1).1 (abs_le.1 hc.1).2
      have a2 := sq_le_sq' (abs_le.1 hc.2).1 (abs_le.1 hc.2).2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at a1 a2
      nlinarith
    exact absurd hsq (not_le.2 (by nlinarith [norm_nonneg z]))
  have he : Real.exp (-((r / √2) ^ 2 / (2 * v * s))) = Real.exp (-(r ^ 2 / (4 * v * s))) := by
    congr 2
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [he] at h1 h2
  linarith

/-- **Windowed DFT of white Gaussian noise, any window and frequency.** Independent
`e_k ~ N(0, v)`, `k < M`, `v ≠ 0`, window `w`, `‖w‖² = Σ_{k<M} |w_k|²`, `r ≥ 0`:
`P(|Σ_{k<M} w_k e_k e^{−iθk}| > r) ≤ 2 e^{−r²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_gt_le {M : ℕ} {e : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin M => e j) P)
    (hlaw : ∀ j : Fin M, HasLaw (e j) (gaussianReal 0 v) P) (w : ℕ → ℂ) (θ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    P.real {ω | r < ‖wdft w M θ (fun n => (e n ω : ℂ)) 0‖} ≤
      2 * Real.exp (-(r ^ 2 / (4 * v * ∑ k ∈ range M, ‖w k‖ ^ 2))) := by
  set c : Fin M → ℂ := fun k => w k * cexp (-(θ * ((k : ℕ) : ℂ) * I))
  have hc : ∀ k : Fin M, ‖c k‖ = ‖w k‖ := fun k => by
    simp only [c, norm_mul]
    rw [show -(θ * ((k : ℕ) : ℂ) * I) = ((-(θ * (k : ℕ)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum : ∑ k : Fin M, ‖c k‖ ^ 2 = ∑ k ∈ range M, ‖w k‖ ^ 2 := by
    simp only [hc]
    exact Fin.sum_univ_eq_sum_range (fun k => ‖w k‖ ^ 2) M
  have hset : {ω | r < ‖wdft w M θ (fun n => (e n ω : ℂ)) 0‖} =
      {ω | r < ‖∑ k : Fin M, c k * (e k ω : ℂ)‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [wdft_eq_sum, ← Fin.sum_univ_eq_sum_range (fun n => w n * ((e n ω : ℂ) *
      cexp (-(θ * (n : ℂ) * I)))) M]
    congr! 3 with k
    simp only [c]
    ring
  rw [hset]
  exact prob_norm_sum_mul_gt_le hv hind hlaw c hsum.le hr

/-- **False alarm with leakage.** Content `x` whose windowed DFT at `θ` is at most `ℓ` (the
leakage of the content into the probe, e.g. `Leakage.norm_wdft_periodic_half_le`), threshold
`Λ ≥ ℓ`: `P(|W(x + e)| > Λ) ≤ 2 e^{−(Λ − ℓ)²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_add_gt_le {M : ℕ} {e : ℤ → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin M => e j) P)
    (hlaw : ∀ j : Fin M, HasLaw (e j) (gaussianReal 0 v) P) (w : ℕ → ℂ) (θ : ℝ) (x : ℤ → ℂ)
    {ℓ Λ : ℝ} (hx : ‖wdft w M θ x 0‖ ≤ ℓ) (hℓ : ℓ ≤ Λ) :
    P.real {ω | Λ < ‖wdft w M θ (fun n => x n + (e n ω : ℂ)) 0‖} ≤
      2 * Real.exp (-((Λ - ℓ) ^ 2 / (4 * v * ∑ k ∈ range M, ‖w k‖ ^ 2))) := by
  refine (measureReal_mono ?_ ?_).trans
    (prob_norm_wdft_gt_le hv hind hlaw w θ (sub_nonneg.2 hℓ))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show (fun n => x n + (e n ω : ℂ)) = fun n => x n + (fun n => (e n ω : ℂ)) n from rfl,
      wdft_add] at hω
    have := norm_add_le (wdft w M θ x 0) (wdft w M θ (fun n => (e n ω : ℂ)) 0)
    linarith
  · have : IsProbabilityMeasure P := hind.isProbabilityMeasure
    exact measure_ne_top _ _

/-- **Closing a strict tail bound.** If `P(r < Y) ≤ 2 e^{−r²/c}` for every `0 ≤ r < d`
(`d > 0`), the closed event obeys the same bound at `d`: `P(d ≤ Y) ≤ 2 e^{−d²/c}` (`r ↑ d`). -/
@[tmio T, powerlib_foundation] theorem prob_le_le_of_lt_le [IsFiniteMeasure P] {Y : Ω → ℝ}
    {c d : ℝ} (hd : 0 < d)
    (h : ∀ r, 0 ≤ r → r < d → P.real {ω | r < Y ω} ≤ 2 * Real.exp (-(r ^ 2 / c))) :
    P.real {ω | d ≤ Y ω} ≤ 2 * Real.exp (-(d ^ 2 / c)) := by
  have hmono : ∀ ε ∈ Set.Ioo (0 : ℝ) d,
      P.real {ω | d ≤ Y ω} ≤ 2 * Real.exp (-((d - ε) ^ 2 / c)) := by
    intro ε hε
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
      (h (d - ε) (by linarith [hε.2]) (by linarith [hε.1]))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [hε.1]
  have hcont : Filter.Tendsto (fun ε : ℝ => 2 * Real.exp (-((d - ε) ^ 2 / c)))
      (nhdsWithin 0 (Set.Ioo 0 d)) (nhds (2 * Real.exp (-((d - 0) ^ 2 / c)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero] at hcont
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 d)).NeBot := left_nhdsWithin_Ioo_neBot hd
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall hmono)

/-- **Detection with leakage.** Content `x` whose windowed DFT at `θ` is at least `a` (a line at
the probe minus the leakage of the remaining content, `Leakage.norm_wdft_lines_le`), threshold
`Λ ≤ a`: the miss probability is `P(|W(x + e)| ≤ Λ) ≤ 2 e^{−(a − Λ)²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_add_le_le {M : ℕ} {e : ℤ → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin M => e j) P)
    (hlaw : ∀ j : Fin M, HasLaw (e j) (gaussianReal 0 v) P) (w : ℕ → ℂ) (θ : ℝ) (x : ℤ → ℂ)
    {a Λ : ℝ} (hx : a ≤ ‖wdft w M θ x 0‖) (hΛ : Λ < a) :
    P.real {ω | ‖wdft w M θ (fun n => x n + (e n ω : ℂ)) 0‖ ≤ Λ} ≤
      2 * Real.exp (-((a - Λ) ^ 2 / (4 * v * ∑ k ∈ range M, ‖w k‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsub : {ω | ‖wdft w M θ (fun n => x n + (e n ω : ℂ)) 0‖ ≤ Λ} ⊆
      {ω | a - Λ ≤ ‖wdft w M θ (fun n => (e n ω : ℂ)) 0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show (fun n => x n + (e n ω : ℂ)) = fun n => x n + (fun n => (e n ω : ℂ)) n from rfl,
      wdft_add] at hω
    have := norm_sub_norm_le (wdft w M θ x 0) (-wdft w M θ (fun n => (e n ω : ℂ)) 0)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (prob_le_le_of_lt_le
    (Y := fun ω => ‖wdft w M θ (fun n => (e n ω : ℂ)) 0‖) (by linarith)
    fun r hr _ => prob_norm_wdft_gt_le hv hind hlaw w θ hr)

end powerlib.Stochastic.LineDetection
