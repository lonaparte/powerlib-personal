import theorem.ParametricResonance.SampledSignature
import theorem.Signal.Leakage

/-! # A robust half-frequency rule for finite, misaligned and tapered records

Rule P½ reads a half-integer line `(j + ½)Ω` as parametric. On a record the probe
`Y = Σ_{n<M} w_n y_n e^{−i(2j+1)πn/N}` (`N` samples per pump period, `h = T/N`, any window `w` of
any length `M`, `L = Mh`) also collects leakage of the integer lines, so a nonzero `Y` proves
nothing by itself. This module states the robust rule with explicit thresholds in closed form.
* Any record: if `|Y| > N V(w) ρ_N` (`V(w)` the total variation of the window, `ρ_N` the
  root-mean-square of one pump period of samples) the record is not `T`-periodic inside the
  window. No alignment, no band limit, no periodicity of the record assumed.
* Two-period records (`y_{n+2N} = y_n`, a `2T`-periodic signal): with `Λ = N V(w) ρ`
  (`ρ` the root-mean-square over two pump periods), `|Y| > Λ` implies a nonzero half-integer bin
  `c_{2k+1}` of the aligned record; `|Y − W(0) c_{2j+1}| ≤ 3Λ`; and `|W(0)| |c_{2j+1}| > 4Λ`
  implies `|Y| > Λ`, so the rule fires on genuine half-integer content above the tolerance.
  Rectangular window: `Λ = (T/L) ρ`, `W(0) = 1`.
* Line spectra and any sampling interval `h`: with every other line at least `Ω/2` from the probe
  and unaliased, `|Y − b W(0)| ≤ (T/h) V(w) Σ |a_i|` (rectangular: `(T/L) Σ |a_i|`), and with the
  Fejér taper `|Y − b M²| ≤ (T/h)² Σ |a_i|`, relative `(T/L)²`.

Scope.
* Arbitrary complex records `ℤ → ℂ` and windows `ℕ → ℂ`; two-period records for the two-sided
  rule; finite line spectra with an arbitrary sampling interval for the line rule. Deterministic:
  no noise, no quantization, no estimation of `T` (the pump period is given).
* Generic mathematics; no model family, no measured record (Rules §2a). The swing-model reading
  is `theorem/PowerSystem/ForcedOscillation/SampledHalfFrequencyRule.lean`.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (the windowed
single-bin DFT (3-20) and the choice of its bin), §3.1, §3.4 (the half-frequency signature, rule
P½ of `Classification`); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2 July 2026) (assessment on sampled records over finite windows, as in `GridCode`);
F. J. Harris, "On the use of windows for harmonic analysis with the discrete Fourier transform",
Proc. IEEE 66(1) (1978).

Results.
* `recordRms` — the root-mean-square of the first `K` samples.
* `exists_ne_of_lt_norm_wdft` — soundness on any record: `|Y| > N V(w) ρ_N` implies
  `y_{n+N} ≠ y_n` for some `n + N < M`.
* `norm_wdft_sub_recordBin_le` — two-period records:
  `|Y − W(0) c_{2j+1}| ≤ (3/2) V(w) Σ_{n<2N} |y_n|`.
* `robust_half_rule`, `robust_half_rule_rect` — the two-sided rule with threshold `Λ = N V(w) ρ`
  (rectangular: `(T/L) ρ`), tolerance `3Λ`, detection above `4Λ`.
* `pi_div_le_abs_int_sub_half` — integer lines are at least `Ω/2` from half-integer probes.
* `robust_half_rule_lines`, `robust_half_rule_lines_fejer` — the line rule for any `h`, threshold
  `(T/h) V(w) Σ |a_i|`, and its Fejér form `(T/h)² Σ |a_i|` against the main lobe `M²`.

Corrections.
* On a record, "a nonzero half-integer bin" is not evidence of parametric excitation: the integer
  content of a periodic (natural or forced) response leaks into the half-integer probe up to
  `N V(w) ρ` (`T/L` times the root-mean-square for the rectangular window) whenever the window is
  not a whole number of pump periods. The rule is sound with that threshold
  (`exists_ne_of_lt_norm_wdft`, `robust_half_rule`).
* A taper lowers the leakage of line spectra (Fejér: `(T/L)²` instead of `T/L`,
  `robust_half_rule_lines_fejer`); the energy threshold `N V(w) ρ`, obtained by summation by
  parts, does not see this gain (Fejér: `V(w)/W(0) = (2M − 1)/M²`).
-/

noncomputable section
namespace powerlib.ParametricResonance.RobustHalfFrequency

open Complex Finset
open powerlib.Signal.Window (wdft winTF dft_eq_wdft wdft_add wdft_cexp norm_wdft_cexp)
open powerlib.Signal.CrossSpectrum (dft)
open powerlib.Signal.Leakage (winVar winVar_nonneg wdft_eq_sum norm_wdft_periodic_half_le
  winVar_rect fejer norm_wdft_lines_le winTF_fejer_zero norm_winTF_fejer_offset_le)
open powerlib.ParametricResonance.SampledSignature (recordBin recordBin_odd
  recordBin_odd_eq_zero_iff)

/-- The root-mean-square `√((1/K) Σ_{n<K} |y_n|²)` of the first `K` samples of a record. -/
def recordRms (K : ℕ) (y : ℤ → ℂ) : ℝ := √((∑ n ∈ range K, ‖y n‖ ^ 2) / K)

@[tmio T, powerlib_foundation] private theorem sum_norm_le_rms {K : ℕ} (hK : K ≠ 0)
    (y : ℤ → ℂ) : ∑ n ∈ range K, ‖y n‖ ≤ K * recordRms K y := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hcs := sq_sum_le_card_mul_sum_sq (s := range K) (f := fun n => ‖y n‖)
  simp only [card_range] at hcs
  calc ∑ n ∈ range K, ‖y n‖ ≤ √(K * ∑ n ∈ range K, ‖y n‖ ^ 2) :=
        le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
    _ = K * recordRms K y := by
        rw [recordRms, show (K : ℝ) * ∑ n ∈ range K, ‖y n‖ ^ 2 =
          (K : ℝ) ^ 2 * ((∑ n ∈ range K, ‖y n‖ ^ 2) / K) by field_simp,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0.le]

/-! ## Soundness on an arbitrary finite record -/

/-- **Robust rule P½, soundness on any record.** Let `y₀, …, y_{M−1}` be a record with `N`
samples per pump period (`h = T/N`), `w` any window (taper) of length `M`, and
`Y = Σ_{n<M} w_n y_n e^{−i(2j+1)πn/N}` the probe at the half-integer frequency `(j + ½)Ω`.
If `|Y| > N V(w) ρ_N`, where `V(w)` is the total variation of the window and `ρ_N` the
root-mean-square of the first `N` samples, then the record is not `T`-periodic inside the
window: `y_{n+N} ≠ y_n` for some `n` with `n + N < M`. No alignment, no band limit and no
periodicity of the record are assumed; for the rectangular window `w ≡ 1/M` the threshold is
`(N/M) ρ_N = (T/L) ρ_N`, `L = Mh`. -/
@[tmio T, powerlib_foundation] theorem exists_ne_of_lt_norm_wdft {N : ℕ} (hN : N ≠ 0)
    (y : ℤ → ℂ) (w : ℕ → ℂ) (M : ℕ) (j : ℤ)
    (h : N * winVar w M * recordRms N y < ‖wdft w M ((2 * j + 1) * Real.pi / N) y 0‖) :
    ∃ n : ℕ, n + N < M ∧ y ((n : ℤ) + N) ≠ y n := by
  by_contra hP
  push Not at hP
  set p : ℤ → ℂ := fun n => y (n % N) with hpdef
  have hpN : ∀ n : ℕ, p ((n : ℤ) + N) = p n := fun n => by
    simp only [hpdef, Int.add_emod_right]
  have hsmall : ∀ n : ℕ, n < N → p n = y n := fun n hn => by
    simp only [hpdef]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn)]
  have hyp : ∀ n : ℕ, n < M → y n = p n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    by_cases hnN : n < N
    · exact (hsmall n hnN).symm
    · have hc : ((n - N : ℕ) : ℤ) + N = (n : ℤ) := by push_cast [Nat.le_of_not_lt hnN]; ring
      have h2 := hP (n - N) (by omega)
      rw [hc] at h2
      rw [h2, ih (n - N) (by omega) (by omega), ← hpN, hc]
  have hY : wdft w M ((2 * j + 1) * Real.pi / N) y 0 =
      wdft w M ((2 * j + 1) * Real.pi / N) p 0 := by
    rw [wdft_eq_sum, wdft_eq_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [hyp n (Finset.mem_range.mp hn)]
  have hrms : ∑ n ∈ range N, ‖p n‖ = ∑ n ∈ range N, ‖y n‖ :=
    sum_congr rfl fun n hn => by rw [hsmall n (Finset.mem_range.mp hn)]
  have hb := norm_wdft_periodic_half_le hN hpN w M j
  rw [← hY, hrms] at hb
  have := mul_le_mul_of_nonneg_left (sum_norm_le_rms hN y) (winVar_nonneg w M)
  linarith

/-! ## Two-period records: the half-integer bin through a misaligned window -/

@[tmio T, powerlib_foundation] private theorem norm_sum_mul_le_of_partial {u : ℕ → ℂ} {B : ℝ}
    (hB : ∀ m, ‖∑ n ∈ range m, u n‖ ≤ B) (w : ℕ → ℂ) (M : ℕ) :
    ‖∑ n ∈ range M, w n * u n‖ ≤ winVar w M * B := by
  have h := sum_range_by_parts w u M
  simp only [smul_eq_mul] at h
  rw [h, winVar, add_mul, sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB M) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

@[tmio T, powerlib_foundation] private theorem norm_sum_range_le_of_periodic {N : ℕ}
    (hN : N ≠ 0) {u : ℕ → ℂ} (hu : ∀ n, u (n + N) = u n) (h0 : ∑ n ∈ range N, u n = 0)
    (m : ℕ) : ‖∑ n ∈ range m, u n‖ ≤ ∑ n ∈ range N, ‖u n‖ := by
  have hq : ∀ q r, ∑ n ∈ range (N * q + r), u n = ∑ n ∈ range r, u n := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N * (q + 1) + r = N + (N * q + r) by ring, sum_range_add, h0, zero_add, ← ih]
      refine sum_congr rfl fun n _ => ?_
      rw [add_comm, hu]
  rw [← Nat.div_add_mod m N, hq]
  exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mod_lt _ (Nat.pos_of_ne_zero hN)).le) fun _ _ _ => norm_nonneg _)

/-- **A misaligned, tapered window reads the half-integer bin of a two-period record.** Let the
record be `2N`-periodic (`y_{n+2N} = y_n`: a `2T`-periodic signal sampled with `h = T/N`),
`c = c_{2j+1}` its half-integer bin over two pump periods (`SampledSignature.recordBin`), and
`Y` the windowed probe at `(j + ½)Ω` with any window `w` of any length `M`. Then
`|Y − W(0) c| ≤ (3/2) V(w) Σ_{n<2N} |y_n|`, `W(0) = Σ_{n<M} w_n`: the periodic part leaks at
most `V(w) Σ_{n<N} |p_n|`, the antiperiodic part deviates from `W(0) c` by at most
`2 V(w) Σ_{n<N} |q_n|`, `p, q = (y_n ± y_{n+N})/2`. -/
@[tmio T, powerlib_foundation] theorem norm_wdft_sub_recordBin_le {N : ℕ} (hN : N ≠ 0)
    {y : ℤ → ℂ} (hy : ∀ n : ℕ, y ((n : ℤ) + 2 * N) = y n) (w : ℕ → ℂ) (M : ℕ) (j : ℤ) :
    ‖wdft w M ((2 * j + 1) * Real.pi / N) y 0 -
        (∑ n ∈ range M, w n) * recordBin N y (2 * j + 1)‖ ≤
      3 / 2 * winVar w M * ∑ n ∈ range (2 * N), ‖y n‖ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hV := winVar_nonneg w M
  set θ : ℝ := (2 * j + 1) * Real.pi / N with hθ
  set e : ℕ → ℂ := fun n => cexp (-((θ : ℂ) * (n : ℂ) * I)) with he
  have heN : ∀ n : ℕ, e (n + N) = -e n := fun n => by
    simp only [he]
    rw [show -((θ : ℂ) * ((n + N : ℕ) : ℂ) * I) = -((θ : ℂ) * (n : ℂ) * I) +
        (-(j + 1) : ℤ) * (2 * Real.pi * I) + Real.pi * I by rw [hθ]; push_cast; field_simp; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have hen : ∀ n : ℕ, ‖e n‖ = 1 := fun n => by
    simp only [he]
    rw [show -((θ : ℂ) * (n : ℂ) * I) = ((-(θ * n) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set p : ℤ → ℂ := fun n => (y n + y (n + N)) / 2 with hp
  set q : ℤ → ℂ := fun n => (y n - y (n + N)) / 2 with hq
  have hpN : ∀ n : ℕ, p ((n : ℤ) + N) = p n := fun n => by
    simp only [hp]
    rw [show (n : ℤ) + N + N = n + 2 * N by ring, hy]; ring
  have hqN : ∀ n : ℕ, q ((n : ℤ) + N) = -q n := fun n => by
    simp only [hq]
    rw [show (n : ℤ) + N + N = n + 2 * N by ring, hy]; ring
  set v : ℕ → ℂ := fun n => q n * e n with hv
  have hvN : ∀ n : ℕ, v (n + N) = v n := fun n => by
    simp only [hv]
    rw [heN, show ((n + N : ℕ) : ℤ) = (n : ℤ) + N by push_cast; ring, hqN]; ring
  have hvq : ∀ n : ℕ, ‖v n‖ = ‖q n‖ := fun n => by
    simp only [hv]; rw [norm_mul, hen, mul_one]
  set c := recordBin N y (2 * j + 1) with hc
  have hcv : (N : ℂ) * c = ∑ n ∈ range N, v n := by
    rw [hc, recordBin_odd hN, ← mul_assoc,
      show (N : ℂ) * (1 / (2 * N)) = 1 / 2 by field_simp, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hexp : cexp (-(Real.pi * I * n / N)) * cexp (-(2 * Real.pi * I * j * n / N)) = e n := by
      simp only [he, hθ]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    simp only [hv, hq]
    rw [mul_assoc, hexp]
    ring
  have hY : wdft w M θ y 0 =
      ∑ n ∈ range M, w n * (p n * e n) + ∑ n ∈ range M, w n * v n := by
    rw [wdft_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [hp, hv, hq, he]; ring
  have hYp : ‖∑ n ∈ range M, w n * (p n * e n)‖ ≤ winVar w M * ∑ n ∈ range N, ‖p n‖ := by
    have := norm_wdft_periodic_half_le hN hpN w M j
    rwa [wdft_eq_sum] at this
  have hu : ∀ m, ‖∑ n ∈ range m, (v n - c)‖ ≤ ∑ n ∈ range N, ‖v n - c‖ :=
    norm_sum_range_le_of_periodic hN (u := fun n => v n - c) (fun n => by simp only [hvN])
      (by rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← hcv, sub_self])
  have hVu := norm_sum_mul_le_of_partial hu w M
  have hc_le : (N : ℝ) * ‖c‖ ≤ ∑ n ∈ range N, ‖q n‖ := by
    have : ‖(N : ℂ) * c‖ = N * ‖c‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [← this, hcv]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => hvq n))
  have hu_le : ∑ n ∈ range N, ‖v n - c‖ ≤ 2 * ∑ n ∈ range N, ‖q n‖ := by
    calc ∑ n ∈ range N, ‖v n - c‖ ≤ ∑ n ∈ range N, (‖q n‖ + ‖c‖) :=
          sum_le_sum fun n _ => (norm_sub_le _ _).trans (le_of_eq (by rw [hvq]))
      _ = ∑ n ∈ range N, ‖q n‖ + N * ‖c‖ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ 2 * ∑ n ∈ range N, ‖q n‖ := by linarith
  have hpq : ∀ n : ℕ, ‖p n‖ + 2 * ‖q n‖ ≤ 3 / 2 * (‖y n‖ + ‖y ((n : ℤ) + N)‖) := fun n => by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    simp only [hp, hq, norm_div, h2]
    have h1 := norm_add_le (y n) (y ((n : ℤ) + N))
    have h3 := norm_sub_le (y n) (y ((n : ℤ) + N))
    linarith
  have hsum2 : ∑ n ∈ range (2 * N), ‖y n‖ =
      ∑ n ∈ range N, (‖y n‖ + ‖y ((n : ℤ) + N)‖) := by
    rw [show 2 * N = N + N by ring, sum_range_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [show ((N + n : ℕ) : ℤ) = (n : ℤ) + N by push_cast; ring]
  have hsumv : ∑ n ∈ range M, w n * v n =
      (∑ n ∈ range M, w n) * c + ∑ n ∈ range M, w n * (v n - c) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [hY, hsumv, show ∀ A B C : ℂ, A + (B + C) - B = A + C from fun A B C => by ring]
  calc _ ≤ ‖∑ n ∈ range M, w n * (p n * e n)‖ + ‖∑ n ∈ range M, w n * (v n - c)‖ :=
        norm_add_le _ _
    _ ≤ winVar w M * ∑ n ∈ range N, ‖p n‖ + winVar w M * (2 * ∑ n ∈ range N, ‖q n‖) :=
        add_le_add hYp (hVu.trans (mul_le_mul_of_nonneg_left hu_le hV))
    _ = winVar w M * ∑ n ∈ range N, (‖p n‖ + 2 * ‖q n‖) := by
        rw [sum_add_distrib, ← mul_sum]; ring
    _ ≤ winVar w M * ∑ n ∈ range N, 3 / 2 * (‖y n‖ + ‖y ((n : ℤ) + N)‖) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hpq n) hV
    _ = 3 / 2 * winVar w M * ∑ n ∈ range (2 * N), ‖y n‖ := by
        rw [hsum2, ← mul_sum]; ring

/-- **Robust rule P½ on two-period records, both directions with one tolerance.** For a
`2N`-periodic record (a `2T`-periodic signal, `h = T/N`), any window `w` of any length `M`, the
half-integer probe `Y` at `(j + ½)Ω` and the threshold `Λ = N V(w) ρ`, `ρ` the
root-mean-square over two pump periods (`Λ = (T/h) V(w) ρ`; rectangular window: `(T/L) ρ`):
* soundness: `|Y| > Λ` implies genuine half-integer content, `c_{2k+1} ≠ 0` for some `k`;
* `|Y − W(0) c_{2j+1}| ≤ 3Λ`, `W(0) = Σ_{n<M} w_n`;
* converse: `|W(0)| |c_{2j+1}| > 4Λ` implies `|Y| > Λ`, so the rule fires. -/
@[tmio T, powerlib_foundation] theorem robust_half_rule {N : ℕ} (hN : N ≠ 0) {y : ℤ → ℂ}
    (hy : ∀ n : ℕ, y ((n : ℤ) + 2 * N) = y n) (w : ℕ → ℂ) (M : ℕ) (j : ℤ) :
    (N * winVar w M * recordRms (2 * N) y < ‖wdft w M ((2 * j + 1) * Real.pi / N) y 0‖ →
        ∃ k : ℤ, recordBin N y (2 * k + 1) ≠ 0) ∧
      ‖wdft w M ((2 * j + 1) * Real.pi / N) y 0 -
          (∑ n ∈ range M, w n) * recordBin N y (2 * j + 1)‖ ≤
        3 * (N * winVar w M * recordRms (2 * N) y) ∧
      (4 * (N * winVar w M * recordRms (2 * N) y) <
          ‖∑ n ∈ range M, w n‖ * ‖recordBin N y (2 * j + 1)‖ →
        N * winVar w M * recordRms (2 * N) y < ‖wdft w M ((2 * j + 1) * Real.pi / N) y 0‖) := by
  have h2N : 2 * N ≠ 0 := by omega
  have hS := sum_norm_le_rms h2N y
  push_cast at hS
  have hV := winVar_nonneg w M
  have hconv : ‖wdft w M ((2 * j + 1) * Real.pi / N) y 0 -
      (∑ n ∈ range M, w n) * recordBin N y (2 * j + 1)‖ ≤
        3 * (N * winVar w M * recordRms (2 * N) y) := by
    refine (norm_wdft_sub_recordBin_le hN hy w M j).trans ?_
    have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 3 / 2 * winVar w M)
    linarith
  refine ⟨fun hlt => ?_, hconv, fun hlt => ?_⟩
  · by_contra h0
    push Not at h0
    have hP := (recordBin_odd_eq_zero_iff hN y).mp h0
    have hP' : ∀ n : ℕ, y ((n : ℤ) + N) = y n := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih
      by_cases hn : n < N
      · exact hP n hn
      · have h1 := hy (n - N)
        have h2 := ih (n - N) (by omega)
        rw [show ((n - N : ℕ) : ℤ) + 2 * N = n + N by push_cast [Nat.le_of_not_lt hn]; ring] at h1
        rw [show ((n - N : ℕ) : ℤ) + N = n by push_cast [Nat.le_of_not_lt hn]; ring] at h2
        rw [h1, h2]
    have hb := norm_wdft_periodic_half_le hN hP' w M j
    have hsum : ∑ n ∈ range (2 * N), ‖y n‖ = 2 * ∑ n ∈ range N, ‖y n‖ := by
      rw [show 2 * N = N + N by ring, sum_range_add, two_mul]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [show ((N + n : ℕ) : ℤ) = (n : ℤ) + N by push_cast; ring, hP']
    have := mul_le_mul_of_nonneg_left hS hV
    rw [hsum] at this
    linarith
  · have h1 := norm_sub_norm_le ((∑ n ∈ range M, w n) * recordBin N y (2 * j + 1))
      (wdft w M ((2 * j + 1) * Real.pi / N) y 0)
    rw [norm_sub_rev, norm_mul] at h1
    linarith

/-- **Rectangular window: the decision threshold `(T/L) ρ`.** For the scaled DFT (3-20) of `M`
samples of a `2N`-periodic record (`h = T/N`, window length `L = Mh`, `N/M = T/L`), with `ρ`
the root-mean-square over two pump periods: `|Y| > (T/L) ρ` implies half-integer content;
`|Y − c_{2j+1}| ≤ 3 (T/L) ρ`; and `|c_{2j+1}| > 4 (T/L) ρ` implies `|Y| > (T/L) ρ`. -/
@[tmio T, powerlib_foundation] theorem robust_half_rule_rect {N M : ℕ} (hN : N ≠ 0)
    (hM : M ≠ 0) {y : ℤ → ℂ} (hy : ∀ n : ℕ, y ((n : ℤ) + 2 * N) = y n) (j : ℤ) :
    (N / M * recordRms (2 * N) y < ‖dft M ((2 * j + 1) * Real.pi / N) y 0‖ →
        ∃ k : ℤ, recordBin N y (2 * k + 1) ≠ 0) ∧
      ‖dft M ((2 * j + 1) * Real.pi / N) y 0 - recordBin N y (2 * j + 1)‖ ≤
        3 * (N / M * recordRms (2 * N) y) ∧
      (4 * (N / M * recordRms (2 * N) y) < ‖recordBin N y (2 * j + 1)‖ →
        N / M * recordRms (2 * N) y < ‖dft M ((2 * j + 1) * Real.pi / N) y 0‖) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hW : ∑ n ∈ range M, (fun _ => (1 / M : ℂ)) n = 1 := by
    simp only [sum_const, card_range, nsmul_eq_mul]; field_simp
  have hΛ : (N : ℝ) * winVar (fun _ => (1 / M : ℂ)) M * recordRms (2 * N) y =
      N / M * recordRms (2 * N) y := by
    rw [winVar_rect]; ring
  obtain ⟨h1, h2, h3⟩ := robust_half_rule hN hy (fun _ => (1 / M : ℂ)) M j
  rw [hW, one_mul, hΛ, ← dft_eq_wdft] at h2
  rw [hΛ, ← dft_eq_wdft] at h1 h3
  rw [hW, norm_one, one_mul] at h3
  exact ⟨h1, h2, h3⟩

/-! ## Line spectra: arbitrary sampling interval and window length -/

/-- **An integer line is at least `Ω/2` from every half-integer probe:**
`|2πk/T − (2j + 1)π/T| ≥ π/T`. -/
@[tmio T, powerlib_foundation] theorem pi_div_le_abs_int_sub_half {T : ℝ} (hT : 0 < T)
    (k j : ℤ) : Real.pi / T ≤ |2 * Real.pi * k / T - (2 * j + 1) * Real.pi / T| := by
  have e : 2 * Real.pi * k / T - (2 * j + 1) * Real.pi / T =
      ((2 * (k - j) - 1 : ℤ) : ℝ) * (Real.pi / T) := by
    push_cast; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / T)]
  have : (1 : ℝ) ≤ |((2 * (k - j) - 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by omega)
  exact le_mul_of_one_le_left (by positivity) this

@[tmio T, powerlib_foundation] private theorem decide_of_norm_sub_le {Y X : ℂ} {Λ : ℝ}
    (h : ‖Y - X‖ ≤ Λ) : (X = 0 → ‖Y‖ ≤ Λ) ∧ (2 * Λ < ‖X‖ → Λ < ‖Y‖) := by
  refine ⟨fun hX => by rwa [hX, sub_zero] at h, fun hX => ?_⟩
  have := norm_sub_norm_le X Y
  rw [norm_sub_rev] at this
  linarith

@[tmio T, powerlib_foundation] private theorem wdft_probe_split {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (ν : ι → ℝ) (h ω : ℝ) (b : ℂ) (w : ℕ → ℂ) (M : ℕ) :
    wdft w M (ω * h) (fun k => b * cexp (((ω * h : ℝ) : ℂ) * (k : ℂ) * I) +
        ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 - b * winTF w M 0 =
      ∑ i ∈ S, wdft w M (ω * h) (fun k => a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 := by
  rw [wdft_add, wdft_cexp, sub_self]
  simp only [Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    add_sub_cancel_left]
  simp only [wdft, mul_sum, sum_mul]
  rw [sum_comm]

/-- **Robust rule P½ for line spectra, any sampling interval, any window length.** A record
`y_k = b e^{iωkh} + Σ_{i∈S} a_i e^{iν_i kh}` (a line `b` at the probe frequency `ω` and lines
`a_i` at `ν_i`), sampled with any interval `h` and probed at `ω` with any window `w` of any
length `M`. If every other line is at least `Ω/2 = π/T` from `ω` and its offset is not aliased
(`|ν_i − ω| h ≤ π`; for integer lines `kΩ` and `ω = (j + ½)Ω` the first condition always holds,
`pi_div_le_abs_int_sub_half`), then with `Λ = (T/h) V(w) Σ_{i∈S} |a_i|`
(rectangular window: `(T/L) Σ |a_i|`, `L = Mh`): `|Y − b W(0)| ≤ Λ`; without a line at `ω`,
`|Y| ≤ Λ` (so `|Y| > Λ` proves `b ≠ 0`); and `|b| |W(0)| > 2Λ` implies `|Y| > Λ`. -/
@[tmio T, powerlib_foundation] theorem robust_half_rule_lines {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (ν : ι → ℝ) {T h ω : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hν : ∀ i ∈ S, Real.pi / T ≤ |ν i - ω| ∧ |ν i - ω| * h ≤ Real.pi) (b : ℂ) (w : ℕ → ℂ)
    (M : ℕ) :
    ‖wdft w M (ω * h) (fun k => b * cexp (((ω * h : ℝ) : ℂ) * (k : ℂ) * I) +
        ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 - b * winTF w M 0‖ ≤
        T / h * winVar w M * ∑ i ∈ S, ‖a i‖ ∧
      (b = 0 → ‖wdft w M (ω * h) (fun k => b * cexp (((ω * h : ℝ) : ℂ) * (k : ℂ) * I) +
        ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0‖ ≤
          T / h * winVar w M * ∑ i ∈ S, ‖a i‖) ∧
      (2 * (T / h * winVar w M * ∑ i ∈ S, ‖a i‖) < ‖b‖ * ‖winTF w M 0‖ →
        T / h * winVar w M * ∑ i ∈ S, ‖a i‖ <
          ‖wdft w M (ω * h) (fun k => b * cexp (((ω * h : ℝ) : ℂ) * (k : ℂ) * I) +
            ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0‖) := by
  have hb : ‖wdft w M (ω * h) (fun k => b * cexp (((ω * h : ℝ) : ℂ) * (k : ℂ) * I) +
      ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 - b * winTF w M 0‖ ≤
        T / h * winVar w M * ∑ i ∈ S, ‖a i‖ := by
    rw [wdft_probe_split]
    have hs : ∑ i ∈ S, wdft w M (ω * h)
        (fun k => a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 =
          wdft w M (ω * h) (fun k => ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I))
            0 := by
      simp only [wdft, mul_sum, sum_mul]
      rw [sum_comm]
    rw [hs]
    exact norm_wdft_lines_le S a ν hT hh hν w M
  obtain ⟨h1, h2⟩ := decide_of_norm_sub_le hb
  refine ⟨hb, fun h0 => h1 (by rw [h0, zero_mul]), fun hlt => h2 ?_⟩
  rwa [norm_mul]

/-- **Fejér taper: the threshold squares.** With the Fejér (triangular) window of length
`2M − 1` (main lobe `W(0) = M²`) and the same line record and conditions as
`robust_half_rule_lines`: `|Y − b M²| ≤ (T/h)² Σ_{i∈S} |a_i|`, i.e. relative to the main lobe
the leakage is `(T/(Mh))² Σ |a_i|`, the square of the rectangular ratio `T/L`. -/
@[tmio T, powerlib_foundation] theorem robust_half_rule_lines_fejer {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (ν : ι → ℝ) {T h ω : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hν : ∀ i ∈ S, Real.pi / T ≤ |ν i - ω| ∧ |ν i - ω| * h ≤ Real.pi) (b : ℂ) (M : ℕ) :
    ‖wdft (fejer M) (2 * M - 1) (ω * h) (fun k => b * cexp (((ω * h : ℝ) : ℂ) * (k : ℂ) * I) +
        ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 - b * (M : ℂ) ^ 2‖ ≤
      (T / h) ^ 2 * ∑ i ∈ S, ‖a i‖ := by
  rw [← winTF_fejer_zero, wdft_probe_split, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_wdft_cexp, show ν i * h - ω * h = (ν i - ω) * h by ring, mul_comm ‖a i‖]
  exact mul_le_mul_of_nonneg_right
    ((norm_winTF_fejer_offset_le M).2 hT hh (hν i hi).1 (hν i hi).2) (norm_nonneg _)

end powerlib.ParametricResonance.RobustHalfFrequency
