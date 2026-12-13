import theorem.Signal.CrossSpectrum
import theorem.ParametricResonance.SubharmonicContent

/-! # The half-integer signature on sampled records: discrete fold identity, aliasing and growth

A record is sampled: `y_n = f(s + nh)`. With `N` samples per pump period (`h = T/N`,
`Ω = 2π/T`) the `2N` samples covering two pump periods have the bins
`c_m = (1/(2N)) Σ_{n<2N} y_n e^{−iπmn/N}` (`recordBin`: the scaled DFT (3-20) of
`Signal.CrossSpectrum.dft` at `πm/N` rad/sample, the frequency `mΩ/2`; even `m` the integer
multiples `kΩ`, odd `m` the half-integer frequencies `(k + ½)Ω`). Folding the record onto one
pump period, `c_m = (1/(2N)) Σ_{n<N} (y_n + (−1)^m y_{n+N}) e^{−iπmn/N}`, and the discrete
Parseval identity give the exact split
`Σ_{k<N} |c_{2k+1}|² = (1/(4N)) Σ_{n<N} |y_n − y_{n+N}|²`,
`Σ_{k<N} |c_{2k}|² = (1/(4N)) Σ_{n<N} |y_n + y_{n+N}|²`, the discrete analogue of
`Subharmonic.hasSum_sq_coeff_odd` and `Subharmonic.hasSum_sq_coeff_even`. Because the pump
period is a whole number of sampling intervals, the shift by `T` commutes with sampling: the split
holds for every sampled signal, with no band limit, and aliasing (`m ↦ m mod 2N`, `2N` even)
never moves a line to a bin of the other parity. A band limit (`|m| < N`, every line below the
Nyquist frequency `π/h`) is needed only to put distinct lines on distinct bins with their exact
amplitudes; without it the error is the tail of the Fourier series above the Nyquist frequency,
reduced by the gain of an anti-aliasing filter. With a non-integer number of samples per pump
period the parity is lost. A Floquet record `y_{n+N} = μ y_n` keeps the split with the factors
`|1 ∓ μ|²`: the half-integer energy exceeds the integer energy exactly when `Re μ < 0`, whatever
the growth `|μ|`.

Scope.
* Arbitrary complex records `y : ℤ → ℂ` (only `y_0, …, y_{2N−1}` enter the bins), `N ≥ 1`;
  sampled signals `f : ℝ → ℂ` through `samples f s h`; finite and absolutely summable line
  spectra `Σ_m c_m e^{iπmt/T}`; Floquet modes `Φ(t, 0)w` of a continuous `T`-periodic
  `ẋ = A(t)x` (`Periodic.transition`, `Periodic.monodromy`).
* Records of exactly two pump periods; longer, misaligned and tapered windows are in
  `theorem/Signal/Leakage.lean` and `theorem/ParametricResonance/RobustHalfFrequency.lean`.
  No noise, no quantization.
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (the scaled
single-bin DFT (3-20) of a sampled record and the choice of its bin), §3.1, §3.4 (oscillation at
half the pump frequency; the half-frequency rule as sharpened in `Classification`);
A. V. Oppenheim, R. W. Schafer, "Discrete-Time Signal Processing", 3rd ed. (2010), Ch. 4 and
Ch. 8 (sampling, aliasing, the DFT and its Parseval relation); the continuous fold identity of
`theorem/ParametricResonance/SubharmonicContent.lean`.

Results.
* `sum_exp_root`, `sum_norm_sq_dft` — orthogonality of the `K`-th roots of unity; discrete
  Parseval `Σ_{k<N} |Σ_{n<N} x_n e^{−2πikn/N}|² = N Σ_{n<N} |x_n|²`.
* `recordBin`, `recordBin_eq`, `recordBin_fold`, `recordBin_odd`, `recordBin_even` — the bins
  over two pump periods and their fold onto one.
* `sum_sq_recordBin_odd`, `sum_sq_recordBin_even` — the discrete energy split.
* `recordBin_odd_eq_zero_iff`, `recordBin_even_eq_zero_iff`, `antiperiodic_record_ne_zero_iff` —
  no half-integer bin content iff `y_{n+N} = y_n`; no integer bin content iff `y_{n+N} = −y_n`;
  an antiperiodic record has a nonzero sample iff it has a nonzero half-integer bin.
* `samples`, `samples_add_period`, `sampled_parity` — sampled signals with `h = T/N`: the split
  for every `f`, and a `T`-periodic (`T`-antiperiodic) `f` has no half-integer (integer) bins.
* `recordBin_lines`, `recordBin_tsum_lines` — the aliasing map: bin `j` collects the lines
  `m ≡ j (mod 2N)`, for finite and for absolutely summable spectra.
* `recordBin_lines_of_band` — band-limited signals (`|m| < N`): bin `j`, `|j| < N`, is the line
  `c_j` itself; distinct lines on distinct bins of their own parity.
* `norm_recordBin_tsum_sub_le`, `norm_recordBin_filtered_sub_le` — aliasing error at most the
  tail `Σ'_{|m|>N} |c_m|`, times the stop-band gain `η` behind an anti-aliasing filter.
* `odd_record_alias` — counterexample: with `2r + 1` samples per `2T` the `T`-periodic line
  `e^{i(r+1)Ωt}` has the samples of `e^{iΩt/2}` and fills the bin `Ω/2` with amplitude `1`.
* `floquet_record_energy`, `floquet_record_half_ge`, `hasSum_sq_coeff_floquet` — the split with
  growth, sampled and continuous: factors `|1 − μ|²` and `|1 + μ|²`, difference
  `−(Re μ/N) Σ_{n<N} |y_n|²`; for `Re μ ≤ 0` the half-integer energy is at least
  `(1/(4N)) Σ_{n<N} |y_n|²`.
* `antiperiodic_mode_recordBin`, `floquet_mode_record_energy` — sampled Floquet modes: a `μ = −1`
  mode has, in some component, only half-integer bins and a nonzero one; for a real multiplier
  the half-integer minus integer energy of a nonzero component record is `−(μ/N) Σ |y_n|²`.

Corrections.
* Aliasing cannot fold a half-integer line onto an integer bin, nor an integer line onto a
  half-integer bin, when the pump period is a whole number `N` of sampling intervals
  (`sampled_parity`, `recordBin_tsum_lines`); a band limit is needed only for distinct bins and
  exact amplitudes. With a non-integer number of samples per pump period it can
  (`odd_record_alias`).
* A nonzero `T`-antiperiodic signal can have an all-zero record (`sin(πt/T)` with `h = T`: a
  half-integer line exactly at the Nyquist frequency); the sampled rule therefore needs a nonzero
  sample (`antiperiodic_record_ne_zero_iff`). A Floquet mode never vanishes as a state vector,
  so some component always has a nonzero record (`antiperiodic_mode_recordBin`).
* Growth does not hide the signature: for a real negative multiplier, decaying or growing, the
  half-integer energy of the record strictly exceeds the integer energy
  (`floquet_record_half_ge`, `floquet_mode_record_energy`).
-/

noncomputable section
namespace powerlib.ParametricResonance.SampledSignature

open Complex Finset Set Function Matrix
open powerlib.Signal.CrossSpectrum (dft wdft)
open powerlib.SpecialFunctions.PeriodicWaves (coeff)

/-! ## Roots of unity and the discrete Parseval identity -/

/-- **Orthogonality of the roots of unity.** `Σ_{n<K} e^{2πijn/K} = K` if `K ∣ j` and `0`
otherwise. -/
@[tmio T, powerlib_foundation] theorem sum_exp_root {K : ℕ} (hK : K ≠ 0) (j : ℤ) :
    ∑ n ∈ range K, cexp (2 * Real.pi * I * j * n / K) = if (K : ℤ) ∣ j then (K : ℂ) else 0 := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  set z : ℂ := cexp (2 * Real.pi * I * j / K) with hzdef
  have hz : ∀ n : ℕ, cexp (2 * Real.pi * I * j * n / K) = z ^ n := fun n => by
    rw [hzdef, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hz]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have : z = 1 := by
      rw [hzdef, show (2 * Real.pi * I * (j : ℂ) / K) = (q : ℂ) * (2 * Real.pi * I) by
        rw [hq]; push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [this]
  · have hz1 : z ≠ 1 := by
      intro h
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h
      apply hd
      refine ⟨q, ?_⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (j : ℂ) = K * q := by
        rw [div_eq_iff hK'] at hq
        apply mul_left_cancel₀ h2
        linear_combination hq
      exact_mod_cast this
    have hzK : z ^ K = 1 := by
      rw [hzdef, ← Complex.exp_nat_mul, show (K : ℂ) * (2 * Real.pi * I * j / K) =
        (j : ℂ) * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [geom_sum_eq hz1 K, hzK, sub_self, zero_div]

/-- **Discrete Parseval identity.** For the `N`-point DFT `X_k = Σ_{n<N} x_n e^{−2πikn/N}`:
`Σ_{k<N} |X_k|² = N Σ_{n<N} |x_n|²`. -/
@[tmio T, powerlib_foundation] theorem sum_norm_sq_dft {N : ℕ} (hN : N ≠ 0) (x : ℕ → ℂ) :
    ∑ k ∈ range N, ‖∑ n ∈ range N, x n * cexp (-(2 * Real.pi * I * k * n / N))‖ ^ 2 =
      N * ∑ n ∈ range N, ‖x n‖ ^ 2 := by
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : ∀ k m : ℕ, (starRingEnd ℂ) (cexp (-(2 * Real.pi * I * k * m / N))) =
      cexp (2 * Real.pi * I * k * m / N) := fun k m => by
    rw [← Complex.exp_conj]; congr 1; simp [map_div₀, map_ofNat]; ring
  have hprod : ∀ k n m : ℕ, cexp (-(2 * Real.pi * I * k * n / N)) *
      cexp (2 * Real.pi * I * k * m / N) =
        cexp (2 * Real.pi * I * ((m : ℤ) - n : ℤ) * k / N) := fun k n m => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have horth : ∀ n ∈ range N, ∀ m ∈ range N,
      ∑ k ∈ range N, cexp (2 * Real.pi * I * ((m : ℤ) - n : ℤ) * k / N) =
        if m = n then (N : ℂ) else 0 := by
    intro n hn m hm
    rw [sum_exp_root hN]
    rw [Finset.mem_range] at hn hm
    congr 1
    apply propext
    constructor
    · rintro ⟨q, hq⟩
      have h1 : ((m : ℤ) - n) < N := by omega
      have h2 : -(N : ℤ) < (m : ℤ) - n := by omega
      rcases lt_trichotomy q 0 with hq0 | rfl | hq0
      · nlinarith
      · omega
      · nlinarith
    · rintro rfl; simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hc, map_sum, map_mul, hconj, sum_mul, mul_sum]
  calc ∑ k ∈ range N, ∑ n ∈ range N, ∑ m ∈ range N,
        x n * cexp (-(2 * Real.pi * I * k * n / N)) *
          ((starRingEnd ℂ) (x m) * cexp (2 * Real.pi * I * k * m / N))
      = ∑ n ∈ range N, ∑ m ∈ range N, x n * (starRingEnd ℂ) (x m) *
          ∑ k ∈ range N, cexp (2 * Real.pi * I * ((m : ℤ) - n : ℤ) * k / N) := by
        rw [sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← hprod]; ring
    _ = ∑ n ∈ range N, x n * (starRingEnd ℂ) (x n) * N := by
        refine sum_congr rfl fun n hn => ?_
        rw [sum_congr rfl fun m hm => by rw [horth n hn m hm]]
        simp [hn]
    _ = _ := sum_congr rfl fun n _ => by ring

/-! ## The record bins over two pump periods -/

/-- The bin `m` of a record of `2N` samples covering two pump periods (`N` samples per period
`T`, sampling interval `h = T/N`): the scaled DFT (3-20) of `y₀, …, y_{2N−1}` at `πm/N` rad/sample,
`c_m = (1/(2N)) Σ_{n<2N} y_n e^{−iπmn/N}`, the frequency `mΩ/2`, `Ω = 2π/T` (even `m`: the
integer multiples `kΩ`; odd `m`: the half-integer frequencies `(k + ½)Ω`). -/
def recordBin (N : ℕ) (y : ℤ → ℂ) (m : ℤ) : ℂ := dft (2 * N) (Real.pi * m / N) y 0

@[tmio T, powerlib_foundation] theorem recordBin_eq (N : ℕ) (y : ℤ → ℂ) (m : ℤ) :
    recordBin N y m = (1 / (2 * N) : ℂ) *
      ∑ n ∈ range (2 * N), y n * cexp (-(Real.pi * I * m * n / N)) := by
  simp only [recordBin, dft, wdft, mul_assoc (1 / ((2 * N : ℕ) : ℂ)), ← mul_sum]
  push_cast
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [zero_add]
  congr 2
  ring

/-- **Discrete fold.** `c_m = (1/(2N)) Σ_{n<N} (y_n + (−1)^m y_{n+N}) e^{−iπmn/N}`. -/
@[tmio T, powerlib_foundation] theorem recordBin_fold {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ)
    (m : ℤ) : recordBin N y m = (1 / (2 * N) : ℂ) *
      ∑ n ∈ range N, (y n + (-1) ^ m * y (n + N)) * cexp (-(Real.pi * I * m * n / N)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [recordBin_eq, show range (2 * N) = range (N + N) by rw [two_mul], sum_range_add,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have he : cexp (-(Real.pi * I * m * ((N + n : ℕ) : ℂ) / N)) =
      (-1) ^ m * cexp (-(Real.pi * I * m * n / N)) := by
    rw [show -(Real.pi * I * m * ((N + n : ℕ) : ℂ) / N) =
        (m : ℂ) * (-(Real.pi * I)) + -(Real.pi * I * m * n / N) by push_cast; field_simp; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [he, show ((N + n : ℕ) : ℤ) = (n : ℤ) + N by push_cast; ring]
  ring

/-- The half-integer bins are the `N`-point DFT of `(y_n − y_{n+N}) e^{−iπn/N}`:
`c_{2k+1} = (1/(2N)) Σ_{n<N} (y_n − y_{n+N}) e^{−iπn/N} e^{−2πikn/N}`. -/
@[tmio T, powerlib_foundation] theorem recordBin_odd {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ)
    (k : ℤ) : recordBin N y (2 * k + 1) = (1 / (2 * N) : ℂ) * ∑ n ∈ range N,
      ((y n - y (n + N)) * cexp (-(Real.pi * I * n / N))) *
        cexp (-(2 * Real.pi * I * k * n / N)) := by
  rw [recordBin_fold hN, Odd.neg_one_zpow ⟨k, rfl⟩]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have he : cexp (-(Real.pi * I * n / N)) * cexp (-(2 * Real.pi * I * k * n / N)) =
      cexp (-(Real.pi * I * ((2 * k + 1 : ℤ) : ℂ) * n / N)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc (y n - y (n + N)), he]
  ring

/-- The integer bins are the `N`-point DFT of `y_n + y_{n+N}`:
`c_{2k} = (1/(2N)) Σ_{n<N} (y_n + y_{n+N}) e^{−2πikn/N}`. -/
@[tmio T, powerlib_foundation] theorem recordBin_even {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ)
    (k : ℤ) : recordBin N y (2 * k) = (1 / (2 * N) : ℂ) * ∑ n ∈ range N,
      (y n + y (n + N)) * cexp (-(2 * Real.pi * I * k * n / N)) := by
  rw [recordBin_fold hN, Even.neg_one_zpow ⟨k, by ring⟩]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [one_mul]
  congr 2
  push_cast; ring

@[tmio T, powerlib_foundation] private theorem norm_exp_neg_mul_I (x : ℝ) :
    ‖cexp (-((x : ℂ) * I))‖ = 1 := by
  rw [show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- **Half-integer energy of a record = energy of its antiperiodic part.**
`Σ_{k<N} |c_{2k+1}|² = (1/(4N)) Σ_{n<N} |y_n − y_{n+N}|²`. -/
@[tmio T, powerlib_foundation] theorem sum_sq_recordBin_odd {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ) :
    ∑ k ∈ range N, ‖recordBin N y (2 * k + 1)‖ ^ 2 =
      (4 * N : ℝ)⁻¹ * ∑ n ∈ range N, ‖y n - y (n + N)‖ ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h := sum_norm_sq_dft hN (fun n => (y n - y (n + N)) * cexp (-(Real.pi * I * n / N)))
  have hx : ∀ n : ℕ, ‖(y n - y (n + N)) * cexp (-(Real.pi * I * n / N))‖ = ‖y n - y (n + N)‖ :=
    fun n => by
      rw [norm_mul, show -(Real.pi * I * n / N) = -(((Real.pi * n / N : ℝ) : ℂ) * I) by
        push_cast; ring, norm_exp_neg_mul_I, mul_one]
  simp only [hx] at h
  have hk : ∀ k : ℕ, ‖recordBin N y (2 * (k : ℤ) + 1)‖ ^ 2 = (4 * N ^ 2 : ℝ)⁻¹ *
      ‖∑ n ∈ range N, (y n - y (n + N)) * cexp (-(Real.pi * I * n / N)) *
        cexp (-(2 * Real.pi * I * k * n / N))‖ ^ 2 := fun k => by
    rw [recordBin_odd hN, norm_mul, mul_pow]
    congr 1
    · rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      field_simp
      norm_num
  simp only [hk, ← mul_sum, h]
  field_simp

/-- **Integer energy of a record = energy of its periodic part.**
`Σ_{k<N} |c_{2k}|² = (1/(4N)) Σ_{n<N} |y_n + y_{n+N}|²`. -/
@[tmio T, powerlib_foundation] theorem sum_sq_recordBin_even {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ) :
    ∑ k ∈ range N, ‖recordBin N y (2 * k)‖ ^ 2 =
      (4 * N : ℝ)⁻¹ * ∑ n ∈ range N, ‖y n + y (n + N)‖ ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h := sum_norm_sq_dft hN (fun n => y n + y (n + N))
  have hk : ∀ k : ℕ, ‖recordBin N y (2 * (k : ℤ))‖ ^ 2 = (4 * N ^ 2 : ℝ)⁻¹ *
      ‖∑ n ∈ range N, (y n + y (n + N)) * cexp (-(2 * Real.pi * I * k * n / N))‖ ^ 2 := fun k => by
    rw [recordBin_even hN, norm_mul, mul_pow]
    congr 1
    · rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      field_simp
      norm_num
  simp only [hk, ← mul_sum, h]
  field_simp


@[tmio T, powerlib_foundation] private theorem eq_zero_of_sum_sq {N : ℕ} {u : ℕ → ℂ}
    (h : ∑ n ∈ range N, ‖u n‖ ^ 2 = 0) : ∀ n : ℕ, n < N → u n = 0 := fun n hn => by
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖u i‖)).mp h n (Finset.mem_range.mpr hn)
  simpa using this

/-- **No half-integer bin content iff the record is `N`-periodic.** All bins at the half-integer
frequencies `(k + ½)Ω` of the `2N`-sample record vanish iff `y_{n+N} = y_n` for `n < N`. -/
@[tmio T, powerlib_foundation] theorem recordBin_odd_eq_zero_iff {N : ℕ} (hN : N ≠ 0)
    (y : ℤ → ℂ) :
    (∀ k : ℤ, recordBin N y (2 * k + 1) = 0) ↔ ∀ n : ℕ, n < N → y (n + N) = y n := by
  constructor
  · intro h0 n hn
    have hs := sum_sq_recordBin_odd hN y
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero] at hs
    have hz : ∑ n ∈ range N, ‖y n - y (n + N)‖ ^ 2 = 0 := by
      have : (4 * N : ℝ)⁻¹ ≠ 0 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
        positivity
      exact (mul_eq_zero.mp hs.symm).resolve_left this
    exact (sub_eq_zero.mp (eq_zero_of_sum_sq (u := fun n => y n - y (n + N)) hz n hn)).symm
  · intro hp k
    rw [recordBin_odd hN, sum_eq_zero fun n hn => by
      rw [hp n (Finset.mem_range.mp hn), sub_self, zero_mul, zero_mul], mul_zero]

/-- **No integer bin content iff the record is `N`-antiperiodic.** All bins at the integer
multiples `kΩ` vanish iff `y_{n+N} = −y_n` for `n < N`. -/
@[tmio T, powerlib_foundation] theorem recordBin_even_eq_zero_iff {N : ℕ} (hN : N ≠ 0)
    (y : ℤ → ℂ) :
    (∀ k : ℤ, recordBin N y (2 * k) = 0) ↔ ∀ n : ℕ, n < N → y (n + N) = -y n := by
  constructor
  · intro h0 n hn
    have hs := sum_sq_recordBin_even hN y
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero] at hs
    have hz : ∑ n ∈ range N, ‖y n + y (n + N)‖ ^ 2 = 0 := by
      have : (4 * N : ℝ)⁻¹ ≠ 0 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
        positivity
      exact (mul_eq_zero.mp hs.symm).resolve_left this
    exact eq_neg_of_add_eq_zero_left (by
      rw [add_comm]; exact eq_zero_of_sum_sq (u := fun n => y n + y (n + N)) hz n hn)
  · intro hp k
    rw [recordBin_even hN, sum_eq_zero fun n hn => by
      rw [hp n (Finset.mem_range.mp hn), add_neg_cancel, zero_mul], mul_zero]

/-- **An antiperiodic record shows a half-integer line iff it is nonzero.** For a record with
`y_{n+N} = −y_n` (`n < N`): some sample `y_n`, `n < 2N`, is nonzero iff some half-integer bin
`c_{2k+1}` is nonzero (and all integer bins vanish, `recordBin_even_eq_zero_iff`). -/
@[tmio T, powerlib_foundation] theorem antiperiodic_record_ne_zero_iff {N : ℕ} (hN : N ≠ 0)
    {y : ℤ → ℂ} (ha : ∀ n : ℕ, n < N → y (n + N) = -y n) :
    (∃ n : ℕ, n < 2 * N ∧ y n ≠ 0) ↔ ∃ k : ℤ, recordBin N y (2 * k + 1) ≠ 0 := by
  constructor
  · rintro ⟨n₀, hn₀, hne⟩
    by_contra h
    push Not at h
    have hp := (recordBin_odd_eq_zero_iff hN y).mp h
    have hz : ∀ n : ℕ, n < N → y n = 0 := fun n hn => by
      have h1 := hp n hn; have h2 := ha n hn
      have : y n = -y n := h1.symm.trans h2
      have h3 : (2 : ℂ) * y n = 0 := by linear_combination this
      simpa using h3
    apply hne
    by_cases hlt : n₀ < N
    · exact hz n₀ hlt
    · have hm : n₀ - N < N := by omega
      have := ha (n₀ - N) hm
      rw [show ((n₀ - N : ℕ) : ℤ) + N = (n₀ : ℤ) by push_cast [Nat.le_of_not_lt hlt]; ring,
        hz _ hm, neg_zero] at this
      exact this
  · rintro ⟨k, hk⟩
    by_contra h
    push Not at h
    apply hk
    rw [recordBin_eq, sum_eq_zero fun n hn => by
      rw [h n (Finset.mem_range.mp hn), zero_mul], mul_zero]


/-! ## Sampled signals: the parity of the bins survives every aliasing -/

/-- The record `y_n = f(s + n h)` of a signal `f` sampled with interval `h` from time `s`. -/
def samples (f : ℝ → ℂ) (s h : ℝ) (n : ℤ) : ℂ := f (s + n * h)

/-- With `N` samples per pump period (`h = T/N`), sample `n + N` is the signal one period after
sample `n`. -/
@[tmio T, powerlib_foundation] theorem samples_add_period {T : ℝ} {N : ℕ} (hN : N ≠ 0)
    (f : ℝ → ℂ) (s : ℝ) (n : ℕ) :
    samples f s (T / N) ((n : ℤ) + N) = f (s + n * (T / N) + T) ∧
      samples f s (T / N) n = f (s + n * (T / N)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  refine ⟨?_, by simp [samples]⟩
  simp only [samples]
  congr 1
  push_cast
  field_simp
  ring

/-- **Sampled fold identity, without any band limit.** Sample a signal `f` with `N` samples per
pump period (`h = T/N`) from any start `s`. The half-integer energy of the `2N`-sample record is
the sampled energy of the antiperiodic part, `(1/(4N)) Σ_{n<N} |f(t_n) − f(t_n + T)|²`, and the
integer energy that of the periodic part, whatever the frequency content of `f`: aliasing maps
`(k + ½)Ω` onto odd bins and `kΩ` onto even bins only. Hence a `T`-periodic `f` (on the window)
has no half-integer bin content and a `T`-antiperiodic `f` no integer bin content. -/
@[tmio T, powerlib_foundation] theorem sampled_parity {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : N ≠ 0) (f : ℝ → ℂ) (s : ℝ) :
    ∑ k ∈ range N, ‖recordBin N (samples f s (T / N)) (2 * k + 1)‖ ^ 2 =
        (4 * N : ℝ)⁻¹ * ∑ n ∈ range N, ‖f (s + n * (T / N)) - f (s + n * (T / N) + T)‖ ^ 2 ∧
      ∑ k ∈ range N, ‖recordBin N (samples f s (T / N)) (2 * k)‖ ^ 2 =
        (4 * N : ℝ)⁻¹ * ∑ n ∈ range N, ‖f (s + n * (T / N)) + f (s + n * (T / N) + T)‖ ^ 2 ∧
      ((∀ t ∈ Icc s (s + T), f (t + T) = f t) →
        ∀ k : ℤ, recordBin N (samples f s (T / N)) (2 * k + 1) = 0) ∧
      ((∀ t ∈ Icc s (s + T), f (t + T) = -f t) →
        ∀ k : ℤ, recordBin N (samples f s (T / N)) (2 * k) = 0) := by
  have hmem : ∀ n : ℕ, n < N → s + n * (T / N) ∈ Icc s (s + T) := by
    intro n hn
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have h1 : (n : ℝ) * (T / N) ≤ T := by
      rw [mul_div_assoc', div_le_iff₀ hN']
      have : (n : ℝ) ≤ N := by exact_mod_cast hn.le
      nlinarith
    have h0 : 0 ≤ (n : ℝ) * (T / N) := by positivity
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, fun hp k => ?_, fun ha k => ?_⟩
  · rw [sum_sq_recordBin_odd hN]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [(samples_add_period hN f s n).1, (samples_add_period hN f s n).2]
  · rw [sum_sq_recordBin_even hN]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [(samples_add_period hN f s n).1, (samples_add_period hN f s n).2]
  · refine (recordBin_odd_eq_zero_iff hN _).mpr (fun n hn => ?_) k
    rw [(samples_add_period hN f s n).1, (samples_add_period hN f s n).2, hp _ (hmem n hn)]
  · refine (recordBin_even_eq_zero_iff hN _).mpr (fun n hn => ?_) k
    rw [(samples_add_period hN f s n).1, (samples_add_period hN f s n).2, ha _ (hmem n hn)]

/-! ## Aliasing of the lines of a signal -/

/-- **Aliasing map.** A finite sum of lines `f(t) = Σ_{m∈S} c_m e^{iπmt/T}` (line `m` at the
frequency `mΩ/2`) sampled with `N` samples per pump period from `t = 0`: the record bin `j`
collects exactly the lines `m ≡ j (mod 2N)`, `c_j(record) = Σ_{m ∈ S, 2N ∣ m − j} c_m`. Since
`2N` is even, a line reaches only bins of its own parity. -/
@[tmio T, powerlib_foundation] theorem recordBin_lines {T : ℝ} (hT : T ≠ 0) {N : ℕ}
    (hN : N ≠ 0) (S : Finset ℤ) (c : ℤ → ℂ) (j : ℤ) :
    recordBin N (samples (fun t => ∑ m ∈ S, c m * cexp (Real.pi * I * m * t / T)) 0 (T / N)) j =
      ∑ m ∈ S.filter (fun m => (2 * N : ℤ) ∣ m - j), c m := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have h2N : 2 * N ≠ 0 := by omega
  rw [recordBin_eq, sum_filter]
  simp only [samples, zero_add, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have he : ∀ n : ℕ, c m * cexp (Real.pi * I * m * ((n : ℤ) * (T / N) : ℝ) / T) *
      cexp (-(Real.pi * I * j * n / N)) =
        c m * cexp (2 * Real.pi * I * ((m - j : ℤ) : ℂ) * n / ((2 * N : ℕ) : ℂ)) := fun n => by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  simp only [he, ← mul_sum, sum_exp_root h2N]
  push_cast
  split_ifs
  · field_simp
  · simp

/-- **Band-limited signals: distinct lines, distinct bins.** If every line of `f` lies strictly
below the Nyquist frequency of the sampling (`|m| < N`, i.e. `|m|Ω/2 < NΩ/2 = π/h`), then for
`|j| < N` the record bin `j` is exactly the coefficient `c_j` (and `0` if `j ∉ S`): the
half-integer lines `(k + ½)Ω`, `|2k + 1| < N`, appear on distinct odd bins with their exact
amplitudes, the integer lines on distinct even bins. -/
@[tmio T, powerlib_foundation] theorem recordBin_lines_of_band {T : ℝ} (hT : T ≠ 0) {N : ℕ}
    (hN : N ≠ 0) {S : Finset ℤ} (c : ℤ → ℂ) (hS : ∀ m ∈ S, |m| < N) {j : ℤ} (hj : |j| < N) :
    recordBin N (samples (fun t => ∑ m ∈ S, c m * cexp (Real.pi * I * m * t / T)) 0 (T / N)) j =
      if j ∈ S then c j else 0 := by
  rw [recordBin_lines hT hN, show S.filter (fun m => (2 * N : ℤ) ∣ m - j) = S.filter (· = j) by
    refine Finset.filter_congr fun m hm => ⟨fun ⟨q, hq⟩ => ?_, fun h => ⟨0, by rw [h]; ring⟩⟩
    have h1 := abs_lt.mp (hS m hm)
    have h2 := abs_lt.mp hj
    rcases lt_trichotomy q 0 with hq0 | rfl | hq0
    · nlinarith
    · linarith
    · nlinarith, sum_filter, sum_ite_eq']


/-- **Aliasing of an absolutely summable Fourier series.** For
`f(t) = Σ'_m c_m e^{iπmt/T}` with `Σ |c_m| < ∞`, sampled with `N` samples per pump period, the
record bin `j` is the sum of all lines congruent to `j` modulo `2N`:
`c_j(record) = Σ'_m [2N ∣ m − j] c_m` (a parity-preserving fold of the spectrum). -/
@[tmio T, powerlib_foundation] theorem recordBin_tsum_lines {T : ℝ} (hT : T ≠ 0) {N : ℕ}
    (hN : N ≠ 0) (c : ℤ → ℂ) (hc : Summable fun m => ‖c m‖) (j : ℤ) :
    recordBin N (samples (fun t => ∑' m, c m * cexp (Real.pi * I * m * t / T)) 0 (T / N)) j =
      ∑' m, if (2 * N : ℤ) ∣ m - j then c m else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have h2N : 2 * N ≠ 0 := by omega
  set E : ℤ → ℕ → ℂ := fun m n =>
    cexp (2 * Real.pi * I * ((m - j : ℤ) : ℂ) * n / ((2 * N : ℕ) : ℂ)) with hEdef
  have hE : ∀ m n, ‖E m n‖ = 1 := fun m n => by
    simp only [hEdef]
    rw [show 2 * Real.pi * I * ((m - j : ℤ) : ℂ) * n / ((2 * N : ℕ) : ℂ) =
      ((2 * Real.pi * (m - j : ℤ) * n / (2 * N : ℕ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have step : ∀ n : ℕ, samples (fun t => ∑' m, c m * cexp (Real.pi * I * m * t / T)) 0 (T / N) n *
      cexp (-(Real.pi * I * j * n / N)) = ∑' m, c m * E m n := fun n => by
    simp only [samples, zero_add]
    rw [← tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [mul_assoc, ← Complex.exp_add, hEdef]
    congr 2
    push_cast
    field_simp
    ring
  have hsum : ∀ n ∈ range (2 * N), Summable fun m => c m * E m n := fun n _ =>
    Summable.of_norm_bounded hc (fun m => by rw [norm_mul, hE, mul_one])
  rw [recordBin_eq, sum_congr rfl fun n _ => step n, ← Summable.tsum_finsetSum hsum,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [hEdef, ← mul_sum, sum_exp_root h2N]
  push_cast
  split_ifs
  · field_simp
  · simp

/-- **Aliasing error from the tail of the Fourier series.** Under the hypotheses of
`recordBin_tsum_lines`, for `|j| < N` the record bin differs from the true coefficient by at most
the weight of the lines above the Nyquist frequency:
`|c_j(record) − c_j| ≤ Σ'_{|m| > N} |c_m|`. -/
@[tmio T, powerlib_foundation] theorem norm_recordBin_tsum_sub_le {T : ℝ} (hT : T ≠ 0) {N : ℕ}
    (hN : N ≠ 0) (c : ℤ → ℂ) (hc : Summable fun m => ‖c m‖) {j : ℤ} (hj : |j| < N) :
    ‖recordBin N (samples (fun t => ∑' m, c m * cexp (Real.pi * I * m * t / T)) 0 (T / N)) j -
        c j‖ ≤ ∑' m, if (N : ℤ) < |m| then ‖c m‖ else 0 := by
  rw [recordBin_tsum_lines hT hN c hc j]
  have hs1 : Summable fun m => if (2 * N : ℤ) ∣ m - j then c m else 0 :=
    Summable.of_norm_bounded hc fun m => by split_ifs <;> simp
  have hs2 : Summable fun m => if m = j then c m else 0 :=
    Summable.of_norm_bounded hc fun m => by split_ifs <;> simp
  have hcj : c j = ∑' m, if m = j then c m else 0 := (tsum_ite_eq j c).symm
  rw [hcj, ← hs1.tsum_sub hs2]
  have hjj := abs_lt.mp hj
  have hb : ∀ m, ‖(if (2 * N : ℤ) ∣ m - j then c m else 0) - (if m = j then c m else 0)‖ ≤
      if (N : ℤ) < |m| then ‖c m‖ else 0 := by
    intro m
    by_cases hmj : m = j
    · subst hmj
      rw [ite_eq_left (by simp), ite_eq_left rfl, sub_self, norm_zero]
      split_ifs <;> simp
    · rw [ite_eq_right hmj, sub_zero]
      by_cases hd : (2 * N : ℤ) ∣ m - j
      · obtain ⟨q, hq⟩ := hd
        have hlt : (N : ℤ) < |m| := by
          rw [lt_abs]
          rcases lt_trichotomy q 0 with hq0 | rfl | hq0
          · right; nlinarith
          · exact absurd (by linarith : m = j) hmj
          · left; nlinarith
        rw [ite_eq_left ⟨q, hq⟩, ite_eq_left hlt]
      · rw [ite_eq_right hd, norm_zero]
        split_ifs <;> simp
  have hbs : Summable fun m => if (N : ℤ) < |m| then ‖c m‖ else 0 :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> simp) (fun m => by split_ifs <;> simp) hc
  calc ‖∑' m, ((if (2 * N : ℤ) ∣ m - j then c m else 0) - (if m = j then c m else 0))‖
      ≤ ∑' m, ‖(if (2 * N : ℤ) ∣ m - j then c m else 0) - (if m = j then c m else 0)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hbs)
    _ ≤ _ := Summable.tsum_le_tsum hb
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hbs) hbs

/-- **Anti-aliasing pre-filter.** If the sampled signal is the steady-state output of a filter
with response `H_m` at the line frequencies `mΩ/2` whose gain above the Nyquist frequency is at
most `η` (`|H_m| ≤ η` for `|m| > N`), the record bin `j`, `|j| < N`, differs from the filtered
coefficient `H_j c_j` by at most `η Σ'_{|m| > N} |c_m|` (`Signal.AntiAliasing` for single
components). -/
@[tmio T, powerlib_foundation] theorem norm_recordBin_filtered_sub_le {T : ℝ} (hT : T ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (c H : ℤ → ℂ) (hc : Summable fun m => ‖c m‖)
    (hHc : Summable fun m => ‖H m * c m‖) {η : ℝ} (hH : ∀ m : ℤ, (N : ℤ) < |m| → ‖H m‖ ≤ η)
    {j : ℤ} (hj : |j| < N) :
    ‖recordBin N (samples (fun t => ∑' m, H m * c m * cexp (Real.pi * I * m * t / T)) 0 (T / N))
        j - H j * c j‖ ≤ η * ∑' m, if (N : ℤ) < |m| then ‖c m‖ else 0 := by
  refine (norm_recordBin_tsum_sub_le hT hN (fun m => H m * c m) hHc hj).trans ?_
  have hbs : Summable fun m => if (N : ℤ) < |m| then ‖c m‖ else 0 :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> simp) (fun m => by split_ifs <;> simp) hc
  have hbs' : Summable fun m => if (N : ℤ) < |m| then ‖H m * c m‖ else 0 :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
      (fun m => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hHc
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_) hbs' (hbs.mul_left η)
  split_ifs with h
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hH m h) (norm_nonneg _)
  · simp

/-- **Counterexample: a non-integer number of samples per pump period mixes the parities.** With
`2r + 1` samples per two pump periods (`h = 2T/(2r + 1)`), the integer line `e^{i(r+1)Ωt}` is
`T`-periodic, has exactly the samples of the half-integer line `e^{iΩt/2}`, and fills the
half-integer bin `Ω/2` (`2π/(2r + 1)` rad/sample) of the `(2r + 1)`-sample record over
`[0, 2T)` with amplitude `1`: a purely periodic signal shows full half-integer content. -/
@[tmio T, powerlib_foundation] theorem odd_record_alias {T : ℝ} (hT : T ≠ 0) (r : ℕ) :
    (∀ t : ℝ, cexp (2 * Real.pi * I * (r + 1) * ((t + T : ℝ) : ℂ) / T) =
        cexp (2 * Real.pi * I * (r + 1) * t / T)) ∧
      (∀ n : ℤ, samples (fun t => cexp (2 * Real.pi * I * (r + 1) * t / T)) 0
          (2 * T / (2 * r + 1)) n =
        samples (fun t => cexp (Real.pi * I * t / T)) 0 (2 * T / (2 * r + 1)) n) ∧
      dft (2 * r + 1) (2 * Real.pi / (2 * r + 1))
        (samples (fun t => cexp (2 * Real.pi * I * (r + 1) * t / T)) 0 (2 * T / (2 * r + 1)))
          0 = 1 := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hr : (2 * r + 1 : ℂ) ≠ 0 := by norm_cast
  have hr' : (2 * r + 1 : ℝ) ≠ 0 := by positivity
  have h2 : ∀ n : ℤ, samples (fun t => cexp (2 * Real.pi * I * (r + 1) * t / T)) 0
      (2 * T / (2 * r + 1)) n =
        samples (fun t => cexp (Real.pi * I * t / T)) 0 (2 * T / (2 * r + 1)) n := fun n => by
    simp only [samples, zero_add]
    rw [show 2 * Real.pi * I * (r + 1) * ((n * (2 * T / (2 * r + 1)) : ℝ) : ℂ) / T =
        Real.pi * I * ((n * (2 * T / (2 * r + 1)) : ℝ) : ℂ) / T + n * (2 * Real.pi * I) by
      push_cast; field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨fun t => ?_, h2, ?_⟩
  · rw [show 2 * Real.pi * I * (r + 1) * ((t + T : ℝ) : ℂ) / T =
        2 * Real.pi * I * (r + 1) * t / T + ((r + 1 : ℕ) : ℂ) * (2 * Real.pi * I) by
      push_cast; field_simp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · have hk : ∀ k : ℕ, samples (fun t => cexp (2 * Real.pi * I * (r + 1) * t / T)) 0
        (2 * T / (2 * r + 1)) ((0 : ℤ) + k) *
          cexp (-(((2 * Real.pi / (2 * r + 1) : ℝ) : ℂ) * (((0 : ℤ) + k : ℤ) : ℂ) * I)) = 1 := by
      intro k
      rw [h2]
      simp only [samples, zero_add]
      rw [← Complex.exp_add, show Real.pi * I * ((((k : ℤ) : ℝ) * (2 * T / (2 * r + 1)) : ℝ) : ℂ) /
          T + -(((2 * Real.pi / (2 * r + 1) : ℝ) : ℂ) * ((k : ℤ) : ℂ) * I) = 0 by
        push_cast; field_simp; ring, Complex.exp_zero]
    simp only [dft, wdft, mul_assoc (1 / ((2 * r + 1 : ℕ) : ℂ)), ← mul_sum]
    rw [sum_congr rfl fun k _ => hk k, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp


/-! ## Growth inside the window: Floquet records -/

/-- **Fold identity with growth.** A record with `y_{n+N} = μ y_n` (`n < N`; a Floquet mode of
multiplier `μ` sampled with `N` samples per pump period): the half-integer energy is
`|1 − μ|²/(4N) Σ_{n<N} |y_n|²`, the integer energy `|1 + μ|²/(4N) Σ_{n<N} |y_n|²`, and their
difference is `−(Re μ/N) Σ_{n<N} |y_n|²`. -/
@[tmio T, powerlib_foundation] theorem floquet_record_energy {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ)
    (μ : ℂ) (hμ : ∀ n : ℕ, n < N → y (n + N) = μ * y n) :
    ∑ k ∈ range N, ‖recordBin N y (2 * k + 1)‖ ^ 2 =
        (4 * N : ℝ)⁻¹ * ‖1 - μ‖ ^ 2 * ∑ n ∈ range N, ‖y n‖ ^ 2 ∧
      ∑ k ∈ range N, ‖recordBin N y (2 * k)‖ ^ 2 =
        (4 * N : ℝ)⁻¹ * ‖1 + μ‖ ^ 2 * ∑ n ∈ range N, ‖y n‖ ^ 2 ∧
      ∑ k ∈ range N, ‖recordBin N y (2 * k + 1)‖ ^ 2 -
          ∑ k ∈ range N, ‖recordBin N y (2 * k)‖ ^ 2 =
        -(μ.re / N) * ∑ n ∈ range N, ‖y n‖ ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have ho : ∑ k ∈ range N, ‖recordBin N y (2 * k + 1)‖ ^ 2 =
      (4 * N : ℝ)⁻¹ * ‖1 - μ‖ ^ 2 * ∑ n ∈ range N, ‖y n‖ ^ 2 := by
    rw [sum_sq_recordBin_odd hN, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [hμ n (Finset.mem_range.mp hn), show y n - μ * y n = (1 - μ) * y n by ring, norm_mul,
      mul_pow]
  have he : ∑ k ∈ range N, ‖recordBin N y (2 * k)‖ ^ 2 =
      (4 * N : ℝ)⁻¹ * ‖1 + μ‖ ^ 2 * ∑ n ∈ range N, ‖y n‖ ^ 2 := by
    rw [sum_sq_recordBin_even hN, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [hμ n (Finset.mem_range.mp hn), show y n + μ * y n = (1 + μ) * y n by ring, norm_mul,
      mul_pow]
  refine ⟨ho, he, ?_⟩
  rw [ho, he]
  have h1 : ‖1 - μ‖ ^ 2 = (1 - μ.re) ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖1 + μ‖ ^ 2 = (1 + μ.re) ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [h1, h2]
  field_simp
  ring

/-- **Growth keeps the half-integer signature.** For a Floquet record `y_{n+N} = μ y_n` with
`Re μ ≤ 0` (in particular a growing or decaying parametric mode with a real negative multiplier),
the half-integer energy is at least `(1/(4N)) Σ_{n<N} |y_n|²`: such a record is never read as
periodic; and for `Re μ < 0` and a nonzero record it strictly exceeds the integer energy. -/
@[tmio T, powerlib_foundation] theorem floquet_record_half_ge {N : ℕ} (hN : N ≠ 0) (y : ℤ → ℂ)
    (μ : ℂ) (hμ : ∀ n : ℕ, n < N → y (n + N) = μ * y n) (hre : μ.re ≤ 0) :
    (4 * N : ℝ)⁻¹ * ∑ n ∈ range N, ‖y n‖ ^ 2 ≤ ∑ k ∈ range N, ‖recordBin N y (2 * k + 1)‖ ^ 2 ∧
      (μ.re < 0 → (∃ n : ℕ, n < N ∧ y n ≠ 0) →
        ∑ k ∈ range N, ‖recordBin N y (2 * k)‖ ^ 2 <
          ∑ k ∈ range N, ‖recordBin N y (2 * k + 1)‖ ^ 2) := by
  obtain ⟨ho, -, hd⟩ := floquet_record_energy hN y μ hμ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hS : 0 ≤ ∑ n ∈ range N, ‖y n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, fun hlt ⟨n₀, hn₀, hne⟩ => ?_⟩
  · rw [ho]
    have h1 : 1 ≤ ‖1 - μ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      nlinarith [sq_nonneg μ.im]
    have : 0 ≤ (4 * N : ℝ)⁻¹ * ∑ n ∈ range N, ‖y n‖ ^ 2 := by positivity
    nlinarith
  · have hpos : 0 < ∑ n ∈ range N, ‖y n‖ ^ 2 :=
      lt_of_lt_of_le (by positivity : 0 < ‖y n₀‖ ^ 2)
        (single_le_sum (f := fun n : ℕ => ‖y n‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_range.mpr hn₀))
    have : 0 < -(μ.re / N) * ∑ n ∈ range N, ‖y n‖ ^ 2 := by
      have : 0 < -(μ.re / N) := by rw [neg_pos]; exact div_neg_of_neg_of_pos hlt hN0
      positivity
    linarith

/-- **Fold identity with growth, continuous signals.** For `f` continuous on `[0, 2T]` with
`f(t + T) = μ f(t)` on `[0, T]` (`μ` real): the half-integer energy over `[0, 2T]` is
`(1 − μ)² (1/(4T)) ∫₀ᵀ f²` and the integer energy `(1 + μ)² (1/(4T)) ∫₀ᵀ f²`
(`Subharmonic.hasSum_sq_coeff_odd`, `Subharmonic.hasSum_sq_coeff_even`). -/
@[tmio T, powerlib_foundation] theorem hasSum_sq_coeff_floquet {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (2 * T))) {μ : ℝ} (hμ : ∀ t ∈ Icc 0 T, f (t + T) = μ * f t) :
    HasSum (fun k : ℤ => ‖coeff (mul_pos two_pos hT) f (2 * k + 1)‖ ^ 2)
        ((1 - μ) ^ 2 * ((4 * T)⁻¹ * ∫ t in (0 : ℝ)..T, f t ^ 2)) ∧
      HasSum (fun k : ℤ => ‖coeff (mul_pos two_pos hT) f (2 * k)‖ ^ 2)
        ((1 + μ) ^ 2 * ((4 * T)⁻¹ * ∫ t in (0 : ℝ)..T, f t ^ 2)) := by
  have e1 : ∫ t in (0 : ℝ)..T, (f t - f (t + T)) ^ 2 =
      (1 - μ) ^ 2 * ∫ t in (0 : ℝ)..T, f t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    simp only [hμ t ht]; ring
  have e2 : ∫ t in (0 : ℝ)..T, (f t + f (t + T)) ^ 2 =
      (1 + μ) ^ 2 * ∫ t in (0 : ℝ)..T, f t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    simp only [hμ t ht]; ring
  refine ⟨?_, ?_⟩
  · have h := Subharmonic.hasSum_sq_coeff_odd hT hf
    rw [e1] at h
    convert h using 1; ring
  · have h := Subharmonic.hasSum_sq_coeff_even hT hf
    rw [e2] at h
    convert h using 1; ring

/-! ## Sampled Floquet modes -/

section Modes

variable {X : Type*} [Fintype X] [DecidableEq X] {A : ℝ → Matrix X X ℝ} {T : ℝ}

@[tmio T, powerlib_foundation] private theorem mode_record_shift (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {μ : ℝ} {w : X → ℝ}
    (hw : Periodic.monodromy A T 0 *ᵥ w = μ • w) {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : N ≠ 0)
    (i : X) (n : ℕ) :
    samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) ((n : ℤ) + N) =
      (μ : ℂ) * samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) n := by
  obtain ⟨h1, h2⟩ := samples_add_period (T := T) hN
    (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s n
  rw [h1, h2]
  have hnn : 0 ≤ s + n * (T / N) := by positivity
  rw [Periodic.transition_mulVec_add_period hA hP hT hw hnn]
  simp

@[tmio T, powerlib_foundation] private theorem mode_ne_zero (hA : Continuous A) {w : X → ℝ}
    (hw0 : w ≠ 0) (s : ℝ) : ∃ i : X, (Periodic.transition A s 0 *ᵥ w) i ≠ 0 := by
  have hx0 : Periodic.transition A s 0 *ᵥ w ≠ 0 := by
    intro h0
    have hdet : (Periodic.transition A s 0).det ≠ 0 := by
      rw [Periodic.det_transition hA]; exact (Real.exp_pos _).ne'
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, h0⟩)
  exact Function.ne_iff.mp hx0

/-- **A sampled `μ = −1` Floquet mode shows a half-integer bin and no integer bin.** For a
continuous `T`-periodic `A`, a real eigenvector `M w = −w`, `w ≠ 0`, of the monodromy matrix, `N`
samples per pump period and any start `s ≥ 0`: some state component of the mode
`x(t) = Φ(t, 0) w` has a `2N`-sample record with all integer bins zero and some half-integer bin
nonzero (the sampled form of `Subharmonic.antiperiodic_mode_coeff_odd`). -/
@[tmio T, powerlib_foundation] theorem antiperiodic_mode_recordBin (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {N : ℕ} (hN : N ≠ 0) {w : X → ℝ} (hw0 : w ≠ 0)
    (hw : Periodic.monodromy A T 0 *ᵥ w = -w) {s : ℝ} (hs : 0 ≤ s) :
    ∃ i : X,
      (∀ k : ℤ, recordBin N (samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s
        (T / N)) (2 * k) = 0) ∧
      ∃ k : ℤ, recordBin N (samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s
        (T / N)) (2 * k + 1) ≠ 0 := by
  have hw' : Periodic.monodromy A T 0 *ᵥ w = (-1 : ℝ) • w := by rw [hw, neg_one_smul]
  obtain ⟨i, hi⟩ := mode_ne_zero hA hw0 s
  have ha : ∀ n : ℕ, n < N →
      samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) ((n : ℤ) + N) =
        -samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) n := fun n _ => by
    rw [mode_record_shift hA hP hT hw' hs hN i n]; push_cast; ring
  refine ⟨i, (recordBin_even_eq_zero_iff hN _).mpr ha,
    (antiperiodic_record_ne_zero_iff hN ha).mp ⟨0, by omega, ?_⟩⟩
  simpa [samples] using hi

/-- **The sign of a real multiplier is read from the bin energies.** For a real eigenvector
`M w = μ w`, `w ≠ 0`, `N` samples per pump period and any start `s ≥ 0`, some component of the
mode has a nonzero record (`Σ_{n<N} |y_n|² > 0`) whose half-integer minus integer energy is
`−(μ/N) Σ_{n<N} |y_n|²`: the half-integer bins dominate iff `μ < 0` (period doubling, growing for
`μ < −1`), the integer bins iff `μ > 0`, whatever the growth `|μ|`. -/
@[tmio T, powerlib_foundation] theorem floquet_mode_record_energy (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {N : ℕ} (hN : N ≠ 0) {w : X → ℝ} (hw0 : w ≠ 0) {μ : ℝ}
    (hw : Periodic.monodromy A T 0 *ᵥ w = μ • w) {s : ℝ} (hs : 0 ≤ s) :
    ∃ i : X,
      0 < ∑ n ∈ range N,
        ‖samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) n‖ ^ 2 ∧
      ∑ k ∈ range N, ‖recordBin N (samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s
          (T / N)) (2 * k + 1)‖ ^ 2 -
        ∑ k ∈ range N, ‖recordBin N (samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ))
          s (T / N)) (2 * k)‖ ^ 2 =
        -(μ / N) * ∑ n ∈ range N,
          ‖samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) n‖ ^ 2 := by
  obtain ⟨i, hi⟩ := mode_ne_zero hA hw0 s
  refine ⟨i, ?_, ?_⟩
  · have h0 : 0 < ‖samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N)
        ((0 : ℕ) : ℤ)‖ ^ 2 := by
      have : samples (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N)
          ((0 : ℕ) : ℤ) ≠ 0 := by simpa [samples] using hi
      positivity
    exact lt_of_lt_of_le h0 (single_le_sum (f := fun n : ℕ => ‖samples
      (fun t => ((Periodic.transition A t 0 *ᵥ w) i : ℂ)) s (T / N) n‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)))
  · have h := (floquet_record_energy hN _ (μ : ℂ)
      (fun n _ => mode_record_shift hA hP hT hw hs hN i n)).2.2
    simpa using h

end Modes

end powerlib.ParametricResonance.SampledSignature
