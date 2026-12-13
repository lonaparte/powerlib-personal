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
* the bin energy `s` is the exact variance proxy: for a stationary filter it is the spectral
  density at the bin times the window energy up to a window-correlation error (below, not
  formalised), so these bounds are the white-noise bounds with `S(θ)` in place of `v`.

Scope.
* White noise `ξ` on `Fin L`, independent `N(0, v)`, `v ≠ 0`; arbitrary real filter matrix `g`
  (stationary or not, causal or not), arbitrary window `w` and frequency `θ`; the bounds hold for
  every `s ≥ Σ_m |c_m|²`.
* Not formalised here: the evaluation of `s` for a stationary FIR filter `e_n = Σ_{k<K} h_k
  ξ_{n+k}` (spectral density `S(θ) = v|H(θ)|²`, `H(θ) = Σ_k h_k e^{iθk}`):
  `s = Σ_{k,k'} h_k h_{k'} e^{iθ(k − k')} ρ_{kk'}` with the window correlations
  `ρ_{kk'} = Σ_{n + k = n' + k'} w_n \bar w_{n'}`, `ρ_{kk} = ‖w‖²`, hence
  `s ≤ |H(θ)|² ‖w‖² + Σ_{k,k'} |h_k||h_{k'}| |ρ_{kk'} − ‖w‖²|`, and for the rectangular window
  `|ρ_{kk'} − ‖w‖²| ≤ |k − k'|/M²`, i.e. `M s = |H(θ)|² + O(1/M)`; the CFAR test in coloured noise
  (correlated reference bins of unequal energies); infinite (summable) filters.
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: S. M. Kay, *Fundamentals of Statistical Signal Processing, Vol. II: Detection Theory*
(1998) §9.4–§9.5 (detection in coloured noise), P. Stoica, R. Moses, *Spectral Analysis of
Signals* (2005) §1.3, §2.4 (spectral density, periodogram bias as window correlation); IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (spectral detection in ambient data);
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026) (ambient records).

Results.
* `linCoeff`, `wdft_linear_noise` — the bin as a linear form of the white samples.
* `prob_norm_wdft_linear_gt_le`, `prob_norm_wdft_linear_add_gt_le`,
  `prob_norm_wdft_linear_add_le_le` — tail, false alarm and miss probability with leakage in
  linearly coloured Gaussian noise.

Corrections.
None: an extension of the white-noise detection bounds to coloured noise.
-/

noncomputable section

namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal
open powerlib.Signal.Window (wdft wdft_add)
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
`P(|W(x + e)| ≤ Λ) ≤ 2 e^{−(a − Λ − ε)²/(4vs)}` for every `0 < ε < a − Λ`. -/
@[tmio T, powerlib_foundation] theorem prob_norm_wdft_linear_add_le_le {L M : ℕ}
    {ξ : Fin L → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ m, HasLaw (ξ m) (gaussianReal 0 v) P) (w : ℕ → ℂ) (θ : ℝ) (g : ℕ → Fin L → ℝ)
    (x : ℤ → ℂ) {s a Λ ε : ℝ} (hs : ∑ m, ‖linCoeff w M θ g m‖ ^ 2 ≤ s)
    (hx : a ≤ ‖wdft w M θ x 0‖) (hε : 0 < ε) (hεa : ε < a - Λ) :
    P.real {ω | ‖wdft w M θ (fun n => x n + ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0‖ ≤ Λ} ≤
      2 * Real.exp (-((a - Λ - ε) ^ 2 / (4 * v * s))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    (prob_norm_wdft_linear_gt_le hv hind hlaw w θ g hs (r := a - Λ - ε) (by linarith))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [wdft_add] at hω
  have := norm_sub_le (wdft w M θ x 0 +
    wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0)
    (wdft w M θ (fun n => ((∑ m, g n.toNat m * ξ m ω : ℝ) : ℂ)) 0)
  rw [add_sub_cancel_right] at this
  linarith

end powerlib.Stochastic.LineDetection
