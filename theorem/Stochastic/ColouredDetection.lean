import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.WindowedDetection

/-! # Line detection in coloured Gaussian noise

The detection statistics of `LineDetection`, `CFARDetection` and `WindowedDetection` assume white
noise. Ambient power-system records carry coloured noise: stationary Gaussian noise with a
spectral density, e.g. white noise through a linear filter. This module bounds the windowed DFT
of such noise:
* any Gaussian noise vector that is a linear image of white noise,
  `e_n = Σ_m g_{nm} ξ_m` with independent `ξ_m ~ N(0, v)` (every centred Gaussian vector has this
  form), gives `P(|W(e)| > r) ≤ 2 e^{−r²/(4 v s)}` with the exact energy
  `s = Σ_m |Σ_{n<M} w_n e^{−iθn} g_{nm}|²` of the bin (the variance proxy:
  `E|W(e)|² = v s`, not formalised), and the false-alarm and detection bounds with leakage of
  `WindowedDetection` with `s` in place of `‖w‖²`;
* stationary FIR filters `e_n = Σ_{k<K} h_k ξ_{n+k}` (spectral density `S(θ) = v|H(θ)|²`,
  `H(θ) = Σ_k h_k e^{iθk}`): the bin energy is `s = Σ_{k,k'} h_k h_{k'} e^{iθ(k−k')} ρ_{kk'}` with
  the window correlations `ρ_{kk'} = Σ_{n+k=n'+k'} w_n \bar w_{n'}`, hence
  `|s − |H(θ)|² ‖w‖²| ≤ Σ_{k,k'} |h_k||h_{k'}||ρ_{kk'} − ‖w‖²|`, and for the rectangular window
  `|M s − |H(θ)|²| ≤ Σ_{k,k'} |h_k||h_{k'}||k − k'| / M`: the white-noise tails hold with the
  spectral density at the bin in place of `v`, up to these explicit errors;
* summable (`ℓ¹`, infinite) filters, by truncation: the series converge a.s. and the tail holds
  with the limit of the truncated bounds (`firEnergy`);
* the CFAR ratio test in coloured noise: the reference bins are correlated and of unequal energies,
  so the exact `(1 + c/L)^{−L}` law of `LineDetection.cfar_falseAlarm` is lost; explicit false
  alarm (test-bin tail plus a Gaussian small-ball bound for one reference bin) and miss bounds
  (test-bin miss plus the reference tails) replace it.

Scope.
* White noise `ξ` on `Fin L` (or `ℕ` for infinite filters), independent `N(0, v)`, `v ≠ 0`;
  arbitrary real filter matrix `g` (stationary or not, causal or not), arbitrary window `w` and
  frequency `θ`; the bounds hold for every `s ≥ Σ_m |c_m|²`. FIR filters need `L ≥ M + K − 1`
  white samples (so that the filter is not truncated on the window).
* Not formalised: an exact (non-asymptotic) law of the coloured CFAR statistic; sharper lower
  tails of the reference energy than the one-bin small-ball bound (a Laplace-transform bound
  `det(I + 2λΣ)^{−1/2}` of the correlated reference energies).
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: S. M. Kay, *Fundamentals of Statistical Signal Processing, Vol. II: Detection Theory*
(1998) §9.4–§9.5 (detection in coloured noise), P. Stoica, R. Moses, *Spectral Analysis of
Signals* (2005) §1.3, §2.4 (spectral density, periodogram bias as window correlation); IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (spectral detection in ambient data);
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026) (ambient records).

Results.
* `linCoeff`, `wdft_linear_noise` — the bin as a linear form of the white samples;
  `linCoeff_id`, `sum_norm_linCoeff_id` — white noise is `g = δ`, with bin energy `‖w‖²`.
* `prob_norm_wdft_linear_gt_le`, `prob_norm_wdft_linear_add_gt_le`,
  `prob_norm_wdft_linear_add_le_le` — tail, false alarm and miss probability with leakage in
  linearly coloured Gaussian noise.
* `firMatrix`, `winCorr`, `sum_firMatrix_mul`, `sum_norm_linCoeff_fir` (the FIR bin energy),
  `abs_sum_norm_linCoeff_fir_sub_le` (**spectral density times window energy, explicit error**),
  `abs_mul_sum_norm_linCoeff_fir_rect_sub_le` (**rectangular window: `M s = |H(θ)|² + O(1/M)`**),
  `prob_norm_wdft_fir_gt_le`, `prob_norm_dft_fir_gt_le` — tails in FIR-coloured noise.
* `ae_summable_fir`, `firEnergy`, `norm_winCorr_le`, `tendsto_firEnergy`,
  `prob_norm_wdft_fir_tsum_gt_le` — summable (infinite) filters by truncation.
* `prob_abs_le_le` (Gaussian small ball), `cfar_coloured_falseAlarm_le`, `cfar_coloured_miss_le`
  — the CFAR ratio test in coloured noise.

Corrections.
* `CFARDetection` (reference bins in coloured noise "not treated"): the CFAR test keeps explicit
  false-alarm and miss bounds in coloured noise; its false alarm is no longer the constant
  `(1 + c/L)^{−L}` but depends on the spectral densities at the test and reference bins.
-/

noncomputable section

namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal ENNReal
open powerlib.Signal.CrossSpectrum (wdft wdft_add)
open powerlib.Signal.Window (winTF)
open powerlib.Signal.Leakage (wdft_eq_sum)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The coefficient of the white sample `ξ_m` in the windowed DFT of `e = g ξ`. -/
def linCoeff {L : ℕ} (w : ℕ → ℂ) (M : ℕ) (θ : ℝ) (g : ℕ → Fin L → ℝ) (m : Fin L) : ℂ :=
  ∑ n ∈ range M, w n * cexp (-(θ * (n : ℂ) * I)) * (g n m : ℂ)

/-- **The windowed DFT of linearly coloured noise** is a linear form of the white samples. -/
@[tmio T, powerlib_foundation] theorem wdft_linear_noise {L M : ℕ} (w : ℕ → ℂ) (θ : ℝ)
    (g : ℕ → Fin L → ℝ) (ξ : Fin L → ℝ) :
    wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m : ℝ) : ℂ)) 0 =
      ∑ m, linCoeff w M θ g m * (ξ m : ℂ) := by
  rw [wdft_eq_sum]
  simp only [linCoeff, Finset.sum_mul, Int.toNat_natCast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **White noise is the colouring `g = δ`**: its bin coefficients are the windowed DFT
kernel, `c_m = w_m e^{−iθm}`. -/
@[tmio T, powerlib_foundation] theorem linCoeff_id {M : ℕ} (w : ℕ → ℂ) (θ : ℝ) (m : Fin M) :
    linCoeff w M θ (fun n k => if n = (k : ℕ) then 1 else 0) m =
      w m * cexp (-(θ * ((m : ℕ) : ℂ) * I)) := by
  rw [linCoeff, Finset.sum_eq_single (m : ℕ) (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_range.2 m.isLt) h)]
  simp

/-- For `g = δ` the bin energy is the window energy: `Σ_m |c_m|² = Σ_{k<M} |w_k|²`, so the
coloured tails at `g = δ` are the white tails of `WindowedDetection` (`prob_norm_wdft_gt_le`,
`prob_norm_wdft_add_gt_le`, `prob_norm_wdft_add_le_le`). -/
@[tmio T, powerlib_foundation] theorem sum_norm_linCoeff_id {M : ℕ} (w : ℕ → ℂ) (θ : ℝ) :
    ∑ m : Fin M, ‖linCoeff w M θ (fun n k => if n = (k : ℕ) then 1 else 0) m‖ ^ 2 =
      ∑ k ∈ range M, ‖w k‖ ^ 2 := by
  have hc : ∀ m : Fin M, ‖linCoeff w M θ (fun n k => if n = (k : ℕ) then 1 else 0) m‖ =
      ‖w m‖ := fun m => by
    rw [linCoeff_id, norm_mul, show -(θ * ((m : ℕ) : ℂ) * I) = ((-(θ * (m : ℕ)) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [hc]
  exact Fin.sum_univ_eq_sum_range (fun k => ‖w k‖ ^ 2) M

/-- **Tail of the bin in linearly coloured Gaussian noise.** `e_n = Σ_m g_{nm} ξ_m`, independent
`ξ_m ~ N(0, v)`, `v ≠ 0`, `s ≥ Σ_m |c_m|²` with the bin coefficients `c = linCoeff`, `r ≥ 0`:
`P(|W(e)| > r) ≤ 2 e^{−r²/(4vs)}`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_linear_gt_le {L M : ℕ} {ξ : Fin L → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P) (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P)
    (w : ℕ → ℂ) (θ : ℝ) (g : ℕ → Fin L → ℝ) {s r : ℝ}
    (hs : ∑ m, ‖linCoeff w M θ g m‖ ^ 2 ≤ s) (hr : 0 ≤ r) :
    P.real {ω | r < ‖wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖} ≤
      2 * Real.exp (-(r ^ 2 / (4 * v * s))) := by
  simp only [wdft_linear_noise]
  exact prob_norm_sum_mul_gt_le hv hind hlaw _ hs hr

/-- **False alarm with leakage in coloured noise**: content `x` with `|W(x)| ≤ ℓ ≤ Λ`:
`P(|W(x + e)| > Λ) ≤ 2 e^{−(Λ − ℓ)²/(4vs)}`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_linear_add_gt_le {L M : ℕ}
    {ξ : Fin L → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) (w : ℕ → ℂ) (θ : ℝ) (g : ℕ → Fin L → ℝ)
    (x : ℤ → ℂ) {s ℓ Λ : ℝ} (hs : ∑ m, ‖linCoeff w M θ g m‖ ^ 2 ≤ s)
    (hx : ‖wdft w M θ x 0‖ ≤ ℓ) (hℓ : ℓ ≤ Λ) :
    P.real {ω | Λ < ‖wdft w M θ (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖} ≤
      2 * Real.exp (-((Λ - ℓ) ^ 2 / (4 * v * s))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    (prob_norm_wdft_linear_gt_le hv hind hlaw w θ g hs (sub_nonneg.2 hℓ))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [wdft_add] at hω
  have := norm_add_le (wdft w M θ x 0)
    (wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0)
  linarith

/-- **Miss probability with leakage in coloured noise**: content `x` with `|W(x)| ≥ a > Λ`:
`P(|W(x + e)| ≤ Λ) ≤ 2 e^{−(a − Λ)²/(4vs)}` (`prob_le_le_of_lt_le`). -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_linear_add_le_le {L M : ℕ}
    {ξ : Fin L → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) (w : ℕ → ℂ) (θ : ℝ) (g : ℕ → Fin L → ℝ)
    (x : ℤ → ℂ) {s a Λ : ℝ} (hs : ∑ m, ‖linCoeff w M θ g m‖ ^ 2 ≤ s)
    (hx : a ≤ ‖wdft w M θ x 0‖) (hΛ : Λ < a) :
    P.real {ω | ‖wdft w M θ (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖ ≤ Λ} ≤
      2 * Real.exp (-((a - Λ) ^ 2 / (4 * v * s))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (prob_le_le_of_lt_le
    (Y := fun ω => ‖wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖)
    (by linarith) fun r hr _ => prob_norm_wdft_linear_gt_le hv hind hlaw w θ g hs hr)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [wdft_add] at hω
  have := norm_sub_le (wdft w M θ x 0 +
    wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0)
    (wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0)
  rw [add_sub_cancel_right] at this
  linarith


/-! ## Stationary FIR filters: the bin energy is the spectral density times the window energy -/

/-- The FIR filter as a matrix on the white samples: `e_n = Σ_{k<K} h_k ξ_{n+k}`
(`sum_firMatrix_mul`). -/
def firMatrix {L : ℕ} (h : ℕ → ℝ) (K n : ℕ) (m : Fin L) : ℝ :=
  ∑ k ∈ range K, if (m : ℕ) = n + k then h k else 0

/-- The window correlation at the lags `k, k'`: `ρ_{kk'} = Σ_{n + k = n' + k'} w_n \bar w_{n'}`
(`ρ_{kk} = ‖w‖²`). -/
def winCorr (w : ℕ → ℂ) (M k k' : ℕ) : ℂ :=
  ∑ n ∈ range M, ∑ n' ∈ range M, if n + k = n' + k' then w n * (starRingEnd ℂ) (w n') else 0

/-- **Bin energy of FIR-filtered white noise.** For `e_n = Σ_{k<K} h_k ξ_{n+k}` on `L ≥ M + K − 1`
white samples: `s = Σ_m |c_m|² = Σ_{k,k'<K} h_k h_{k'} e^{iθ(k−k')} ρ_{kk'}`. -/
@[tmio T, powerlib_foundation] theorem sum_norm_linCoeff_fir {L M K : ℕ} (hL : M + K ≤ L + 1)
    (w : ℕ → ℂ) (θ : ℝ) (h : ℕ → ℝ) :
    ((∑ m, ‖linCoeff w M θ (firMatrix (L := L) h K) m‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ range K, ∑ k' ∈ range K,
        (h k : ℂ) * h k' * cexp (θ * ((k : ℂ) - k') * I) * winCorr w M k k' := by
  set a : ℕ → ℂ := fun n => w n * cexp (-(θ * (n : ℂ) * I)) with ha
  set C : ℕ → ℂ := fun m => ∑ n ∈ range M, ∑ k ∈ range K,
      if m = n + k then a n * (h k : ℂ) else 0 with hC
  have hc : ∀ m : Fin L, linCoeff w M θ (firMatrix h K) m = C m := fun m => by
    simp only [linCoeff, firMatrix, hC, ha]
    refine sum_congr rfl fun n _ => ?_
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mul_assoc]
  have h1 : ((∑ m, ‖linCoeff w M θ (firMatrix (L := L) h K) m‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ range L, C m * (starRingEnd ℂ) (C m) := by
    push_cast
    simp_rw [hc, Complex.mul_conj']
    exact Fin.sum_univ_eq_sum_range (fun m => ((‖C m‖ : ℂ) ^ 2)) L
  rw [h1]
  have h2 : ∀ m, C m * (starRingEnd ℂ) (C m) = ∑ n ∈ range M, ∑ k ∈ range K,
      ∑ n' ∈ range M, ∑ k' ∈ range K, if m = n + k ∧ m = n' + k' then
        a n * (h k : ℂ) * ((starRingEnd ℂ) (a n') * h k') else 0 := fun m => by
    simp only [hC, map_sum, sum_mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun n' _ => sum_congr rfl fun k' _ => ?_
    split_ifs <;> (try (exfalso; omega)) <;> simp_all
  simp_rw [h2]
  have h3 : ∀ n ∈ range M, ∀ k ∈ range K, ∀ n' k' (X : ℂ),
      ∑ m ∈ range L, (if m = n + k ∧ m = n' + k' then X else 0) =
        if n + k = n' + k' then X else 0 := fun n hn k hk n' k' X => by
    rw [sum_eq_single (n + k)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hb; simp only [mem_range] at hn hk hb; omega
  calc _ = ∑ n ∈ range M, ∑ k ∈ range K, ∑ n' ∈ range M, ∑ k' ∈ range K,
        if n + k = n' + k' then a n * (h k : ℂ) * ((starRingEnd ℂ) (a n') * h k') else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun n hn => ?_
        rw [sum_comm]; refine sum_congr rfl fun k hk => ?_
        rw [sum_comm]; refine sum_congr rfl fun n' _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun k' _ => ?_
        exact h3 n hn k hk n' k' _
    _ = ∑ k ∈ range K, ∑ k' ∈ range K, ∑ n ∈ range M, ∑ n' ∈ range M,
        if n + k = n' + k' then a n * (h k : ℂ) * ((starRingEnd ℂ) (a n') * h k') else 0 := by
        simp only [sum_comm (s := range M) (t := range K)]
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        simp only [winCorr, mul_sum]
        refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
        split_ifs with hnk
        · have hc : (n : ℂ) + k = n' + k' := by exact_mod_cast hnk
          simp only [ha, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
            Complex.conj_I, Complex.conj_natCast]
          have he : cexp (-(θ * (n : ℂ) * I)) * cexp (-(θ * (n' : ℂ) * -I)) =
              cexp (θ * ((k : ℂ) - k') * I) := by
            rw [← Complex.exp_add]; congr 1; linear_combination (-(θ : ℂ) * I) * hc
          linear_combination (h k : ℂ) * h k' * w n * (starRingEnd ℂ) (w n') * he
        · simp


/-- **The bin energy is the spectral density times the window energy, up to the window
correlation error**: `|s − |H(θ)|² ‖w‖²| ≤ Σ_{k,k'} |h_k||h_{k'}| |ρ_{kk'} − ‖w‖²|`, with the
filter transfer function `H(θ) = Σ_k h_k e^{iθk}` (`v|H(θ)|²` is the spectral density of `e`). -/
@[tmio T, powerlib_foundation] theorem abs_sum_norm_linCoeff_fir_sub_le {L M K : ℕ}
    (hL : M + K ≤ L + 1) (w : ℕ → ℂ) (θ : ℝ) (h : ℕ → ℝ) :
    |∑ m, ‖linCoeff w M θ (firMatrix (L := L) h K) m‖ ^ 2 -
        ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 * ∑ n ∈ range M, ‖w n‖ ^ 2| ≤
      ∑ k ∈ range K, ∑ k' ∈ range K,
        |h k| * |h k'| * ‖winCorr w M k k' - ((∑ n ∈ range M, ‖w n‖ ^ 2 : ℝ) : ℂ)‖ := by
  set E : ℝ := ∑ n ∈ range M, ‖w n‖ ^ 2
  have hH : ((‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ range K, ∑ k' ∈ range K,
      (h k : ℂ) * h k' * cexp (θ * ((k : ℂ) - k') * I) := by
    push_cast
    rw [← Complex.mul_conj', winTF, map_sum, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    rw [show (h k : ℂ) * cexp (θ * k * I) * ((h k' : ℂ) * cexp (θ * k' * -I)) =
      (h k : ℂ) * h k' * (cexp (θ * k * I) * cexp (θ * k' * -I)) by ring, ← Complex.exp_add]
    ring_nf
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, sum_norm_linCoeff_fir hL,
    Complex.ofReal_mul, hH, sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    show (θ : ℂ) * ((k : ℂ) - k') * I = ((θ * ((k : ℝ) - k') : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The number of pairs `(n, n') ∈ [0, M)²` with `n + k = n' + k'` lies in `[M − |k − k'|, M]`. -/
@[tmio T, powerlib_foundation] private theorem rect_count (M k k' : ℕ) :
    (M : ℝ) - |(k : ℝ) - k'| ≤ ∑ n ∈ range M, ∑ n' ∈ range M,
        (if n + k = n' + k' then (1 : ℝ) else 0) ∧
      ∑ n ∈ range M, ∑ n' ∈ range M, (if n + k = n' + k' then (1 : ℝ) else 0) ≤ M := by
  have hS : ∀ n, ∑ n' ∈ range M, (if n + k = n' + k' then (1 : ℝ) else 0) =
      if k' ≤ n + k ∧ n + k < M + k' then 1 else 0 := fun n => by
    by_cases hc : k' ≤ n + k ∧ n + k < M + k'
    · rw [ite_eq_left hc, sum_eq_single_of_mem (n + k - k') (by simp only [mem_range]; omega)]
      · rw [ite_eq_left (by omega)]
      · intro b _ hne; rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hc]
      refine sum_eq_zero fun b hb => ?_
      simp only [mem_range] at hb
      rw [ite_eq_right (by omega)]
  simp_rw [hS]
  refine ⟨?_, ?_⟩
  · have h1 : ∀ n ∈ range M, (1 : ℝ) - (if k' ≤ n + k ∧ n + k < M + k' then 1 else 0) ≤
        (if n + k < k' then 1 else 0) + (if M + k' ≤ n + k then 1 else 0) := fun n _ => by
      split_ifs <;> (try norm_num); omega
    have h2 := sum_le_sum h1
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_one] at h2
    simp only [sum_boole] at h2 ⊢
    have h3 : ((range M).filter (fun n => n + k < k')).card ≤ k' - k :=
      (card_le_card (fun n hn => by simp only [mem_filter, mem_range] at hn ⊢; omega)).trans
        (card_range _).le
    have h4 : ((range M).filter (fun n => M + k' ≤ n + k)).card ≤ k - k' :=
      (card_le_card (t := Ico (M - (k - k')) M)
        (fun n hn => by simp only [mem_filter, mem_range, mem_Ico] at hn ⊢; omega)).trans
        (by rw [Nat.card_Ico]; omega)
    have h5 : ((k' - k : ℕ) : ℝ) + ((k - k' : ℕ) : ℝ) = |(k : ℝ) - k'| := by
      rcases le_total k k' with hk | hk
      · have : (k : ℝ) ≤ k' := by exact_mod_cast hk
        rw [Nat.sub_eq_zero_of_le hk, Nat.cast_sub hk, abs_of_nonpos (by linarith)]
        push_cast; ring
      · have : (k' : ℝ) ≤ k := by exact_mod_cast hk
        rw [Nat.sub_eq_zero_of_le hk, Nat.cast_sub hk, abs_of_nonneg (by linarith)]
        push_cast; ring
    have h3' : (((range M).filter (fun n => n + k < k')).card : ℝ) ≤ ((k' - k : ℕ) : ℝ) := by
      exact_mod_cast h3
    have h4' : (((range M).filter (fun n => M + k' ≤ n + k)).card : ℝ) ≤ ((k - k' : ℕ) : ℝ) := by
      exact_mod_cast h4
    linarith
  · calc _ ≤ ∑ n ∈ range M, (1 : ℝ) := sum_le_sum fun n _ => by split_ifs <;> norm_num
      _ = M := by simp

/-- **Rectangular window: `M s = |H(θ)|² + O(1/M)`.** With the scaled DFT window `w ≡ 1/M`:
`|M s − |H(θ)|²| ≤ (Σ_{k,k'} |h_k||h_{k'}||k − k'|)/M`. -/
@[tmio T, powerlib_foundation] theorem abs_mul_sum_norm_linCoeff_fir_rect_sub_le {L M K : ℕ}
    (hM : M ≠ 0) (hL : M + K ≤ L + 1) (θ : ℝ) (h : ℕ → ℝ) :
    |M * ∑ m, ‖linCoeff (fun _ => (1 / M : ℂ)) M θ (firMatrix (L := L) h K) m‖ ^ 2 -
        ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2| ≤
      (∑ k ∈ range K, ∑ k' ∈ range K, |h k| * |h k'| * |(k : ℝ) - k'|) / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hE : (∑ n ∈ range M, ‖(fun _ => (1 / M : ℂ)) n‖ ^ 2 : ℝ) = 1 / M := by
    simp only [sum_const, card_range, nsmul_eq_mul, norm_div, norm_one, Complex.norm_natCast]
    field_simp
  have hρ : ∀ k k', ‖winCorr (fun _ => (1 / M : ℂ)) M k k' - ((1 / M : ℝ) : ℂ)‖ ≤
      |(k : ℝ) - k'| / M ^ 2 := fun k k' => by
    obtain ⟨c1, c2⟩ := rect_count M k k'
    set S := ∑ n ∈ range M, ∑ n' ∈ range M, (if n + k = n' + k' then (1 : ℝ) else 0)
    have hw : winCorr (fun _ => (1 / M : ℂ)) M k k' = ((S / M ^ 2 : ℝ) : ℂ) := by
      simp only [winCorr, S, Complex.ofReal_div, Complex.ofReal_sum, sum_div]
      refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
      split_ifs
      · simp only [map_div₀, map_one, Complex.conj_natCast]; push_cast; field_simp
      · simp
    have hMM : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos hM0 2
    rw [hw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show S / M ^ 2 - 1 / M = (S - M) / M ^ 2 by field_simp, abs_div, abs_of_pos hMM,
      abs_of_nonpos (show S - M ≤ 0 by linarith)]
    gcongr
    linarith
  have hb := abs_sum_norm_linCoeff_fir_sub_le hL (fun _ => (1 / M : ℂ)) θ h
  rw [hE] at hb
  rw [show (M : ℝ) * ∑ m, ‖linCoeff (fun _ => (1 / M : ℂ)) M θ (firMatrix (L := L) h K) m‖ ^ 2 -
      ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 = M * (∑ m, ‖linCoeff (fun _ => (1 / M : ℂ)) M θ
        (firMatrix (L := L) h K) m‖ ^ 2 - ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 * (1 / M)) by
      field_simp, abs_mul, abs_of_pos hM0, le_div_iff₀ hM0]
  calc _ ≤ (M : ℝ) * (∑ k ∈ range K, ∑ k' ∈ range K, |h k| * |h k'| * (|(k : ℝ) - k'| / M ^ 2))
        * M := by
        gcongr
        refine hb.trans (sum_le_sum fun k _ => sum_le_sum fun k' _ => ?_)
        gcongr
        exact hρ k k'
    _ = _ := by
        simp only [mul_sum, sum_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        field_simp

/-- The FIR matrix acts as the filter: `Σ_m g_{nm} x_m = Σ_{k<K} h_k x_{n+k}` for `n + K ≤ L`. -/
@[tmio T, powerlib_foundation] theorem sum_firMatrix_mul {L K n : ℕ} (hn : n + K ≤ L)
    (h x : ℕ → ℝ) :
    ∑ m : Fin L, firMatrix h K n m * x m = ∑ k ∈ range K, h k * x (n + k) := by
  simp only [firMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ k ∈ range K, if j = n + k then h k else 0) * x j) L]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_eq_single (n + k)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hb; simp only [mem_range] at hb hk; omega

/-- **Summable filters of Gaussian white noise converge almost surely**: for `h ∈ ℓ¹` and
`ξ_m ~ N(0, v)`, a.s. every series `Σ_k h_k ξ_{n+k}` converges absolutely. -/
@[tmio T, powerlib_foundation] theorem ae_summable_fir {ξ : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) {h : ℕ → ℝ} (hh : Summable h) :
    ∀ᵐ ω ∂P, ∀ n, Summable (fun k => h k * ξ (n + k) ω) := by
  rw [ae_all_iff]
  intro n
  set C : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 v)
  have hC : C < ⊤ := (IsGaussian.integrable_id (μ := gaussianReal 0 v)).hasFiniteIntegral
  have hmeas : ∀ m, AEMeasurable (fun ω => ‖ξ m ω‖ₑ) P := fun m =>
    (hlaw m).aemeasurable.enorm
  have hint : ∀ m, ∫⁻ ω, ‖ξ m ω‖ₑ ∂P = C := fun m => by
    simp only [C]
    rw [← (hlaw m).map_eq, lintegral_map' (by fun_prop) (hlaw m).aemeasurable]
  have hlin : ∫⁻ ω, ∑' k, ‖h k‖ₑ * ‖ξ (n + k) ω‖ₑ ∂P = (∑' k, ‖h k‖ₑ) * C := by
    rw [lintegral_tsum fun k => (hmeas (n + k)).const_mul _, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul'' _ (hmeas (n + k)), hint]
  have hfin : (∑' k, ‖h k‖ₑ) * C ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ hC.ne
    have : Summable (fun k => ‖h k‖₊) := NNReal.summable_coe.1 (by
      simpa [coe_nnnorm, Real.norm_eq_abs] using summable_abs_iff.2 hh)
    simpa [enorm_eq_nnnorm] using ENNReal.tsum_coe_ne_top_iff_summable.2 this
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k => (hmeas (n + k)).const_mul _)
    (hlin ▸ hfin)] with ω hω
  refine Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
  simpa [enorm_eq_nnnorm, nnnorm_mul] using hω.ne

/-- **Tail of the bin in FIR-coloured noise**: `P(|W(e)| > r) ≤ 2 e^{−r²/(4 v s̄)}` with
`s̄ = |H(θ)|² ‖w‖² + Σ_{k,k'} |h_k||h_{k'}| |ρ_{kk'} − ‖w‖²|`; i.e. the white-noise bound with the
spectral density `v|H(θ)|²` in place of `v`, plus the window-correlation error. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_fir_gt_le {L M K : ℕ} (hL : M + K ≤ L + 1)
    {ξ : Fin L → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P)
    (w : ℕ → ℂ) (θ : ℝ) (h : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < ‖wdft w M θ
        (fun n => ((∑ m, firMatrix h K n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖} ≤
      2 * Real.exp (-(r ^ 2 / (4 * v * (‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 *
        ∑ n ∈ range M, ‖w n‖ ^ 2 + ∑ k ∈ range K, ∑ k' ∈ range K,
          |h k| * |h k'| * ‖winCorr w M k k' - ((∑ n ∈ range M, ‖w n‖ ^ 2 : ℝ) : ℂ)‖)))) := by
  refine prob_norm_wdft_linear_gt_le hv hind hlaw w θ (firMatrix h K) ?_ hr
  have := abs_sum_norm_linCoeff_fir_sub_le hL w θ h
  linarith [le_abs_self (∑ m, ‖linCoeff w M θ (firMatrix (L := L) h K) m‖ ^ 2 -
    ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 * ∑ n ∈ range M, ‖w n‖ ^ 2)]


/-- **Tail of the scaled DFT bin in FIR-coloured noise** (rectangular window `1/M`):
`P(|Y(e)| > r) ≤ 2 e^{−r²/(4 v s̄)}` with `s̄ = (|H(θ)|² + D/M)/M`,
`D = Σ_{k,k'} |h_k||h_{k'}||k − k'|`: the white-noise law `s = 1/M` with the spectral density
`v|H(θ)|²` in place of `v`, up to `O(1/M)`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_dft_fir_gt_le {L M K : ℕ} (hM : M ≠ 0)
    (hL : M + K ≤ L + 1) {ξ : Fin L → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) (θ : ℝ) (h : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < ‖wdft (fun _ => (1 / M : ℂ)) M θ
        (fun n => ((∑ m, firMatrix h K n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖} ≤
      2 * Real.exp (-(r ^ 2 / (4 * v * ((‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 +
        (∑ k ∈ range K, ∑ k' ∈ range K, |h k| * |h k'| * |(k : ℝ) - k'|) / M) / M)))) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  refine prob_norm_wdft_linear_gt_le hv hind hlaw _ θ (firMatrix h K) ?_ hr
  have := abs_mul_sum_norm_linCoeff_fir_rect_sub_le hM hL θ h
  rw [le_div_iff₀ hM0]
  linarith [le_abs_self ((M : ℝ) * ∑ m, ‖linCoeff (fun _ => (1 / M : ℂ)) M θ
    (firMatrix (L := L) h K) m‖ ^ 2 - ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2)]

/-- The bin-energy bound of an infinite filter: `|H(θ)|² ‖w‖² + Σ_{k,k'} |h_k||h_{k'}|
|ρ_{kk'} − ‖w‖²|` with `H(θ) = Σ_k h_k e^{iθk}`. -/
def firEnergy (w : ℕ → ℂ) (M : ℕ) (θ : ℝ) (h : ℕ → ℝ) : ℝ :=
  ‖∑' k, (h k : ℂ) * cexp (θ * (k : ℂ) * I)‖ ^ 2 * ∑ n ∈ range M, ‖w n‖ ^ 2 +
    ∑' p : ℕ × ℕ, |h p.1| * |h p.2| *
      ‖winCorr w M p.1 p.2 - ((∑ n ∈ range M, ‖w n‖ ^ 2 : ℝ) : ℂ)‖

/-- `|ρ_{kk'}| ≤ (Σ_n |w_n|)²`. -/
@[tmio T, powerlib_foundation] theorem norm_winCorr_le (w : ℕ → ℂ) (M k k' : ℕ) :
    ‖winCorr w M k k'‖ ≤ (∑ n ∈ range M, ‖w n‖) ^ 2 := by
  rw [sq, sum_mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => (norm_sum_le _ _).trans
    (sum_le_sum fun n' _ => ?_))
  split_ifs
  · rw [norm_mul, Complex.norm_conj]
  · simp only [norm_zero]; positivity

/-- The truncated bin-energy bounds converge to `firEnergy` for a summable filter. -/
@[tmio T, powerlib_foundation] theorem tendsto_firEnergy (w : ℕ → ℂ) (M : ℕ) (θ : ℝ) {h : ℕ → ℝ}
    (hh : Summable h) :
    Filter.Tendsto (fun K => ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 * ∑ n ∈ range M, ‖w n‖ ^ 2 +
      ∑ k ∈ range K, ∑ k' ∈ range K,
        |h k| * |h k'| * ‖winCorr w M k k' - ((∑ n ∈ range M, ‖w n‖ ^ 2 : ℝ) : ℂ)‖)
      Filter.atTop (nhds (firEnergy w M θ h)) := by
  set E : ℝ := ∑ n ∈ range M, ‖w n‖ ^ 2
  set f : ℕ × ℕ → ℝ := fun p => |h p.1| * |h p.2| * ‖winCorr w M p.1 p.2 - (E : ℂ)‖
  have hhabs : Summable (fun k => |h k|) := summable_abs_iff.2 hh
  have hH : Summable (fun k => (h k : ℂ) * cexp (θ * (k : ℂ) * I)) := by
    refine Summable.of_norm (hhabs.congr fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (θ : ℂ) * (k : ℂ) * I = ((θ * k : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      ((hhabs.mul_of_nonneg hhabs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right
        ((∑ n ∈ range M, ‖w n‖) ^ 2 + E))
    simp only [f]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact norm_winCorr_le w M _ _
  have h1 : Filter.Tendsto (fun K => winTF (fun k => (h k : ℂ)) K θ) Filter.atTop
      (nhds (∑' k, (h k : ℂ) * cexp (θ * (k : ℂ) * I))) := hH.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun K => ∑ k ∈ range K, ∑ k' ∈ range K, f (k, k')) Filter.atTop
      (nhds (∑' p, f p)) := by
    have hmono : Monotone (fun K : ℕ => range K ×ˢ range K) := fun a b hab =>
      product_subset_product (range_subset_range.2 hab) (range_subset_range.2 hab)
    have := hf.hasSum.comp (Filter.tendsto_atTop_finset_of_monotone hmono fun p =>
      ⟨max p.1 p.2 + 1, by simp only [mem_product, mem_range]; omega⟩)
    refine this.congr fun K => ?_
    simp only [Function.comp_apply, sum_product]
  exact ((h1.norm.pow 2).mul_const E).add h2

/-- **Tail of the bin for a summable (infinite) filter**, by truncation: `h ∈ ℓ¹`,
`e_n = Σ_{k≥0} h_k ξ_{n+k}` (a.s. convergent), i.i.d. `ξ_m ~ N(0, v)`, `v ≠ 0`, `r ≥ 0`:
`P(|W(e)| > r) ≤ 2 e^{−r²/(4 v s̄)}` with `s̄ = firEnergy`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_fir_tsum_gt_le {M : ℕ} {ξ : ℕ → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) (w : ℕ → ℂ)
    (θ : ℝ) {h : ℕ → ℝ} (hh : Summable h) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < ‖wdft w M θ (fun n => ((∑' k, h k * ξ (n.toNat + k) ω : ℝ) : ℂ)) 0‖} ≤
      2 * Real.exp (-(r ^ 2 / (4 * v * firEnergy w M θ h))) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  set B : ℝ → ℝ := fun s => 2 * Real.exp (-(r ^ 2 / (4 * v * s))) with hB
  set E : ℝ := ∑ n ∈ range M, ‖w n‖ ^ 2
  set sb : ℕ → ℝ := fun K => ‖winTF (fun k => (h k : ℂ)) K θ‖ ^ 2 * E +
      ∑ k ∈ range K, ∑ k' ∈ range K, |h k| * |h k'| * ‖winCorr w M k k' - (E : ℂ)‖
  have hsb := tendsto_firEnergy w M θ hh
  set S := firEnergy w M θ h
  have hS0 : 0 ≤ S := by
    simp only [S, firEnergy]
    exact add_nonneg (by positivity) (tsum_nonneg fun p => by positivity)
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, mul_zero, div_zero, neg_zero, Real.exp_zero]
    linarith [measureReal_le_one (μ := P) (s := {ω | r < ‖wdft w M θ
      (fun n => ((∑' k, h k * ξ (n.toNat + k) ω : ℝ) : ℂ)) 0‖})]
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hBt : Filter.Tendsto (fun K => B (sb K)) Filter.atTop (nhds (B S)) := by
    refine (((tendsto_const_nhds.div ((tendsto_const_nhds (x := 4 * (v : ℝ))).mul hsb)
      (by positivity)).neg.rexp).const_mul 2)
  -- truncations
  set A : ℕ → Set Ω := fun K => {ω | r < ‖wdft w M θ
    (fun n => ((∑ k ∈ range K, h k * ξ (n.toNat + k) ω : ℝ) : ℂ)) 0‖}
  have hA : ∀ K, P.real (A K) ≤ B (sb K) := fun K => by
    have hind' : iIndepFun (fun m : Fin (M + K) => ξ m) P := hind.precomp Fin.val_injective
    have := prob_norm_wdft_fir_gt_le (L := M + K) (M := M) (K := K) (by omega) hv hind'
      (fun m => hlaw m) w θ h hr
    refine le_of_eq_of_le ?_ this
    have hc : ∀ ω, ∀ n ∈ range M, (((∑ k ∈ range K, h k * ξ ((n : ℤ).toNat + k) ω : ℝ)) : ℂ) =
        ((∑ m : Fin (M + K), firMatrix h K (n : ℤ).toNat m * ξ m ω : ℝ) : ℂ) := by
      intro ω n hn
      rw [Int.toNat_natCast,
        sum_firMatrix_mul (by simp only [mem_range] at hn; omega) h (fun m => ξ m ω)]
    simp only [A, wdft_eq_sum]
    congr 1
    ext ω
    show r < _ ↔ r < _
    rw [sum_congr rfl fun n hn => by rw [hc ω n hn]]
  -- the limit event
  have hsub : {ω | r < ‖wdft w M θ (fun n => ((∑' k, h k * ξ (n.toNat + k) ω : ℝ) : ℂ)) 0‖}
      ≤ᵐ[P] ⋃ K₀, ⋂ K ∈ Set.Ici K₀, A K := by
    filter_upwards [ae_summable_fir hlaw hh] with ω hω hmem
    have hT : Filter.Tendsto (fun K => ‖wdft w M θ
        (fun n => ((∑ k ∈ range K, h k * ξ (n.toNat + k) ω : ℝ) : ℂ)) 0‖) Filter.atTop
        (nhds ‖wdft w M θ (fun n => ((∑' k, h k * ξ (n.toNat + k) ω : ℝ) : ℂ)) 0‖) := by
      simp only [wdft_eq_sum]
      refine (tendsto_finsetSum _ fun n _ => ?_).norm
      exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
        (hω (n : ℤ).toNat).hasSum.tendsto_sum_nat |>.mul tendsto_const_nhds)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (hT.eventually (lt_mem_nhds hmem))
    exact Set.mem_iUnion.2 ⟨K₀, Set.mem_iInter₂.2 fun K hK => hK₀ K hK⟩
  have hmono : Monotone (fun K₀ => ⋂ K ∈ Set.Ici K₀, A K) := fun a b hab =>
    Set.biInter_mono (Set.Ici_subset_Ici.2 hab) fun _ _ => le_rfl
  have hBS : 0 ≤ B S := by positivity
  have hle : P (⋃ K₀, ⋂ K ∈ Set.Ici K₀, A K) ≤ ENNReal.ofReal (B S) := by
    rw [hmono.measure_iUnion]
    refine iSup_le fun K₀ => ?_
    refine ge_of_tendsto (ENNReal.tendsto_ofReal hBt)
      (Filter.eventually_atTop.2 ⟨K₀, fun K hK => ?_⟩)
    refine (measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.2 hK))).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hA K)
  have := (measure_mono_ae hsub).trans hle
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hBS this


/-- **Gaussian small-ball bound**: `X ~ N(μ, σ)`, `σ ≠ 0`, `u ≥ 0`:
`P(|X| ≤ u) ≤ 2u/√(2πσ)` (the density is at most `1/√(2πσ)`). -/
@[tmio T, powerlib_foundation] theorem prob_abs_le_le {X : Ω → ℝ} {μ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hX : HasLaw X (gaussianReal μ σ) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | |X ω| ≤ u} ≤ 2 * u / √(2 * Real.pi * σ) := by
  have hS : MeasurableSet {x : ℝ | |x| ≤ u} := measurableSet_le (by fun_prop) measurable_const
  rw [hX.measureReal_eq (p := fun x => |x| ≤ u) hS, measureReal_def]
  have hset : {x : ℝ | |x| ≤ u} = Set.Icc (-u) u := by ext x; simp [abs_le]
  have hpdf : ∀ x, gaussianPDF μ σ x ≤ ENNReal.ofReal (√(2 * Real.pi * σ))⁻¹ := fun x => by
    rw [gaussianPDF, gaussianPDFReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.2 (by
      rw [neg_div]
      have : (0 : ℝ) ≤ (x - μ) ^ 2 / (2 * σ) := by positivity
      linarith)
  have hle : gaussianReal μ σ {x : ℝ | |x| ≤ u} ≤
      ENNReal.ofReal ((√(2 * Real.pi * σ))⁻¹ * (2 * u)) := by
    rw [gaussianReal_apply μ hσ, hset]
    calc ∫⁻ x in Set.Icc (-u) u, gaussianPDF μ σ x
        ≤ ∫⁻ x in Set.Icc (-u) u, ENNReal.ofReal (√(2 * Real.pi * σ))⁻¹ :=
          lintegral_mono fun x => hpdf x
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_eq ?_
  ring

variable {R : Type*} [Fintype R]

/-- **CFAR false alarm in coloured noise.** Linearly coloured Gaussian noise `e = g ξ`, the CFAR
test `c Σ_r |W_r(y)|² < L |W_0(y)|²` (`L = |R|` reference bins at `θ (some r)`, test bin at
`θ none`, any window). For content with test-bin leakage `|W_0(x)| ≤ ℓ ≤ a`, every reference bin
`r₀` with real-part energy `σ = Σ_m (Re c_m)² > 0` and every level `a`:
`P_FA ≤ 2 e^{−(a−ℓ)²/(4 v s₀)} + 2 a √(L/c)/√(2π v σ)`. The reference energies may be correlated
and unequal (no Erlang/F law); the bound tends to `0` as `c → ∞` with `a ~ √(log c)`. -/
@[tmio T, powerlib_foundation] theorem cfar_coloured_falseAlarm_le {L M : ℕ} {ξ : Fin L → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) (w : ℕ → ℂ)
    (θ : Option R → ℝ) (g : ℕ → Fin L → ℝ) (x : ℤ → ℂ) {c : ℝ} (hc : 0 < c) (r₀ : R)
    {s₀ ℓ a : ℝ} (hs : ∑ m, ‖linCoeff w M (θ none) g m‖ ^ 2 ≤ s₀)
    (hσ : 0 < ∑ m, (linCoeff w M (θ (some r₀)) g m).re ^ 2)
    (hx : ‖wdft w M (θ none) x 0‖ ≤ ℓ) (hℓ : ℓ ≤ a) :
    P.real {ω | c * ∑ r, ‖wdft w M (θ (some r))
        (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖ ^ 2 <
      (Fintype.card R : ℝ) *
        ‖wdft w M (θ none) (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖ ^ 2}
      ≤ 2 * Real.exp (-((a - ℓ) ^ 2 / (4 * v * s₀))) +
        2 * (a * √(Fintype.card R / c)) /
          √(2 * Real.pi * (v * ∑ m, (linCoeff w M (θ (some r₀)) g m).re ^ 2)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set y : Ω → ℤ → ℂ := fun ω n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ) with hy
  set σ := ∑ m, (linCoeff w M (θ (some r₀)) g m).re ^ 2
  set Lc : ℝ := (Fintype.card R : ℝ)
  have ha : 0 ≤ a := (norm_nonneg _).trans (hx.trans hℓ)
  set u := a * √(Lc / c)
  have hu : 0 ≤ u := by positivity
  -- the real part of the reference bin
  set X : Ω → ℝ := fun ω => (wdft w M (θ (some r₀)) (y ω) 0).re
  have hXeq : X = fun ω => ∑ m, (linCoeff w M (θ (some r₀)) g m).re * ξ m ω +
      (wdft w M (θ (some r₀)) x 0).re := by
    funext ω
    simp only [X, hy, wdft_add, wdft_linear_noise, Complex.add_re, Complex.re_sum,
      Complex.re_mul_ofReal]
    ring
  have hσ' : v * σ.toNNReal ≠ 0 := mul_ne_zero hv (by simpa [Real.toNNReal_eq_zero] using hσ)
  have hlawX : HasLaw X (gaussianReal (0 + (wdft w M (θ (some r₀)) x 0).re)
      (v * σ.toNNReal)) P := by
    rw [hXeq]
    exact gaussianReal_add_const (hasLaw_sum_mul hind hlaw _) _
  have h2 := prob_abs_le_le hσ' hlawX hu
  have hcoe : ((v * σ.toNNReal : ℝ≥0) : ℝ) = v * σ := by
    push_cast; rw [Real.coe_toNNReal _ hσ.le]
  rw [hcoe] at h2
  have h1 := prob_norm_wdft_linear_add_gt_le hv hind hlaw w (θ none) g x hs hx hℓ
  have hsub : {ω | c * ∑ r, ‖wdft w M (θ (some r)) (y ω) 0‖ ^ 2 <
      Lc * ‖wdft w M (θ none) (y ω) 0‖ ^ 2} ⊆
      {ω | a < ‖wdft w M (θ none) (y ω) 0‖} ∪ {ω | |X ω| ≤ u} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hr⟩ := hcon
    have hu2 : u ^ 2 = a ^ 2 * (Lc / c) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hre : X ω ^ 2 ≤ ‖wdft w M (θ (some r₀)) (y ω) 0‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hX2 : u ^ 2 < X ω ^ 2 := by
      rw [← sq_abs (X ω)]; exact pow_lt_pow_left₀ hr hu (by norm_num)
    have hsum : ‖wdft w M (θ (some r₀)) (y ω) 0‖ ^ 2 ≤
        ∑ r, ‖wdft w M (θ (some r)) (y ω) 0‖ ^ 2 :=
      single_le_sum (f := fun r => ‖wdft w M (θ (some r)) (y ω) 0‖ ^ 2)
        (fun r _ => by positivity) (mem_univ r₀)
    have h0' : ‖wdft w M (θ none) (y ω) 0‖ ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hL0 : 0 ≤ Lc := by positivity
    have : Lc * a ^ 2 < c * ∑ r, ‖wdft w M (θ (some r)) (y ω) 0‖ ^ 2 := by
      have hc' : c * u ^ 2 = Lc * a ^ 2 := by rw [hu2]; field_simp
      nlinarith
    nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- **CFAR miss probability in coloured noise.** Test-bin content `|W_0(x)| ≥ b`, reference
leakage `|W_r(x)| ≤ ℓ_r ≤ β`, levels with `c β² ≤ a²`, `0 ≤ a < b`:
`P(miss) ≤ 2 e^{−(b−a)²/(4 v s_0)} + Σ_r 2 e^{−(β−ℓ_r)²/(4 v s_r)}` with the bin energies
`s_j ≥ Σ_m |c^j_m|²` (for FIR noise `s_j ≈ |H(θ_j)|²‖w‖²`, `abs_sum_norm_linCoeff_fir_sub_le`). -/
@[tmio T, powerlib_foundation] theorem cfar_coloured_miss_le [Nonempty R] {L M : ℕ}
    {ξ : Fin L → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P)
    (w : ℕ → ℂ) (θ : Option R → ℝ) (g : ℕ → Fin L → ℝ) (x : ℤ → ℂ) {c : ℝ} (hc : 0 < c)
    {s : Option R → ℝ} {ℓ : R → ℝ} {a b β : ℝ}
    (hs : ∀ j, ∑ m, ‖linCoeff w M (θ j) g m‖ ^ 2 ≤ s j)
    (hx : b ≤ ‖wdft w M (θ none) x 0‖) (hab : a < b) (ha : 0 ≤ a)
    (hxr : ∀ r, ‖wdft w M (θ (some r)) x 0‖ ≤ ℓ r) (hℓ : ∀ r, ℓ r ≤ β) (hβ : c * β ^ 2 ≤ a ^ 2) :
    P.real {ω | ¬ c * ∑ r, ‖wdft w M (θ (some r))
        (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖ ^ 2 <
      (Fintype.card R : ℝ) *
        ‖wdft w M (θ none) (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖ ^ 2}
      ≤ 2 * Real.exp (-((b - a) ^ 2 / (4 * v * s none))) +
        ∑ r, 2 * Real.exp (-((β - ℓ r) ^ 2 / (4 * v * s (some r)))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set y : Ω → ℤ → ℂ := fun ω n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ) with hy
  set Lc : ℝ := (Fintype.card R : ℝ)
  have hL : 0 < Lc := by simp only [Lc]; exact_mod_cast Fintype.card_pos
  have hβ0 : 0 ≤ β := by
    have r := Classical.arbitrary R
    exact (norm_nonneg _).trans ((hxr r).trans (hℓ r))
  have hsub : {ω | ¬ c * ∑ r, ‖wdft w M (θ (some r)) (y ω) 0‖ ^ 2 <
      Lc * ‖wdft w M (θ none) (y ω) 0‖ ^ 2} ⊆
      {ω | ‖wdft w M (θ none) (y ω) 0‖ ≤ a} ∪
        ⋃ r, {ω | β < ‖wdft w M (θ (some r)) (y ω) 0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hr⟩ := hcon
    apply hω
    have h1 : c * ∑ r, ‖wdft w M (θ (some r)) (y ω) 0‖ ^ 2 ≤ c * (Lc * β ^ 2) := by
      gcongr
      calc _ ≤ ∑ _r : R, β ^ 2 := sum_le_sum fun r _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hr r) 2
        _ = Lc * β ^ 2 := by simp [Lc]
    have h2 : a ^ 2 < ‖wdft w M (θ none) (y ω) 0‖ ^ 2 := pow_lt_pow_left₀ h0 ha (by norm_num)
    nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  · exact prob_norm_wdft_linear_add_le_le hv hind hlaw w (θ none) g x (hs none) hx hab
  · refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun r _ => ?_)
    exact prob_norm_wdft_linear_add_gt_le hv hind hlaw w (θ (some r)) g x (hs (some r))
      (hxr r) (hℓ r)


end powerlib.Stochastic.LineDetection
