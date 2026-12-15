import theorem.Signal.Window
import Mathlib.Algebra.Order.Chebyshev

/-! # Leakage between integer and half-integer frequencies in misaligned windows

A window of `M` samples (length `L = Mh`) is in general not a whole number of pump periods, and
the number of samples per pump period need not be an integer: the integer lines `kΩ` then leak
into a probe at a half-integer frequency `(j + ½)Ω`, and half-integer lines into integer probes.
This module bounds the leakage explicitly, for every window `w` (taper) through its total
variation `V(w) = |w_{M−1}| + Σ_{k<M−1} |w_{k+1} − w_k|` (`winVar`).
* Record level (`N` samples per pump period, `h = T/N`): the partial sums of an antiperiodic
  sequence are bounded by one period's `Σ_{n<N} |u_n|` (blocks cancel), and summation by parts
  gives `|Σ_{n<M} w_n p_n e^{−i(2j+1)πn/N}| ≤ V(w) Σ_{n<N} |p_n|` for an `N`-periodic `p` and
  any `M`; for the rectangular window this is `(T/L)` times the root-mean-square of `p` over one
  pump period, aligned or not. Symmetrically for antiperiodic content in integer probes.
* Line level (any `h`): an integer line is at least `Ω/2 = π/T` from a half-integer probe; for an
  unaliased offset `d` (`|d| h ≤ π`), `|sin(dh/2)| ≥ h/T` and `|W(dh)| ≤ (T/h) V(w)`
  (rectangular: `T/L`). With `N` samples per period every integer/half-integer offset is an odd
  multiple of `π/N`, where `|W| ≤ N V(w)`.
* A taper: the Fejér (triangular) window, the self-convolution of the rectangle, has
  `W(ν) = (Σ_{n<M} e^{iνn})²`, main lobe `M²` and `|W(ν)| ≤ 1/sin²(ν/2)`: relative leakage
  `(T/L)²` instead of `T/L`.

Scope.
* Arbitrary complex records `ℤ → ℂ`, arbitrary windows `w : ℕ → ℂ` of arbitrary length `M`
  (`Signal.CrossSpectrum.wdft`, `Signal.Window.winTF`), finite sums of complex lines.
  Deterministic: no noise, no quantization.
* Generic mathematics; no model family, no measured record (Rules §2a).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (the windowed
single-bin DFT (3-20), "a Kaiser window", the choice of the DFT bin at the oscillation
frequency); F. J. Harris, "On the use of windows for harmonic analysis with the discrete Fourier
transform", Proc. IEEE 66(1) (1978) (leakage, the Dirichlet and Fejér (Bartlett) kernels);
A. V. Oppenheim, R. W. Schafer, "Discrete-Time Signal Processing", 3rd ed. (2010), Ch. 10
(spectral analysis with windows); summation by parts (Abel), Mathlib `Finset.sum_range_by_parts`.

Results.
* `winVar`, `winVar_nonneg`, `winVar_rect` — the variation constant; `1/M` for the rectangular
  window `w ≡ 1/M`.
* `norm_sum_range_le_of_antiperiodic`, `norm_sum_range_le_of_periodic`,
  `norm_sum_mul_le_of_partial`, `norm_sum_mul_le_of_antiperiodic` — bounded partial sums of
  antiperiodic and of zero-mean periodic sequences, windowed sums `≤ V(w) B` from partial sums
  `≤ B`, so `≤ V(w) Σ_{n<N} |u_n|` for antiperiodic `u`.
* `wdft_eq_sum`, `norm_wdft_le_of_bound` — the windowed DFT from sample `0` as a plain sum;
  `|y_k| ≤ η` on the window gives `|Σ_{k<M} w_k y_k e^{−iθk}| ≤ (Σ_{k<M} |w_k|) η`.
* `norm_wdft_periodic_half_le`, `norm_wdft_antiperiodic_int_le` — leakage of periodic content
  into half-integer probes and of antiperiodic content into integer probes, any window length.
* `norm_dft_periodic_half_le`, `norm_dft_antiperiodic_int_le` — rectangular window: leakage at
  most `(T/L) · rms` (`N/M = T/L`).
* `one_div_le_abs_sin_odd`, `div_le_abs_sin_offset` — `|sin((2r + 1)π/(2N))| ≥ 1/N`;
  `|sin(dh/2)| ≥ h/T` for `π/T ≤ |d|`, `|d| h ≤ π`.
* `norm_winTF_odd_le`, `norm_winTF_offset_le`, `norm_wdft_lines_le` — Dirichlet-type bounds
  `N V(w)` and `(T/h) V(w)`; leakage of a sum of lines `≤ (T/h) V(w) Σ |a_i|`.
* `fejer`, `winTF_fejer`, `winTF_fejer_zero`, `norm_winTF_fejer_le`,
  `norm_winTF_fejer_offset_le` — the Fejér window: `W = D²`, `W(0) = M²`, `|W| ≤ 1/sin²`, and at
  the offsets `|W| ≤ N²`, `|W(dh)| ≤ (T/h)²`.

Corrections.
None: an extension of the window bounds of `theorem/Signal/Window.lean` to the leakage between
integer and half-integer frequencies.
-/

noncomputable section
namespace powerlib.Signal.Leakage

open Complex Finset
open powerlib.Signal.Window (winTF)
open powerlib.Signal.CrossSpectrum (wdft dft)

/-! ## Partial sums of antiperiodic sequences and summation by parts -/

/-- The total variation `|w[M−1]| + Σ_{k<M−1} |w[k+1] − w[k]|` of a window of length `M`, the
constant of the summation-by-parts bounds (`Window.norm_winTF_le_variation`). -/
def winVar (w : ℕ → ℂ) (M : ℕ) : ℝ := ‖w (M - 1)‖ + ∑ k ∈ range (M - 1), ‖w (k + 1) - w k‖

@[tmio T, powerlib_foundation] theorem winVar_nonneg (w : ℕ → ℂ) (M : ℕ) : 0 ≤ winVar w M :=
  add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

/-- **Partial sums of an antiperiodic sequence stay bounded.** If `u_{n+N} = −u_n` for all `n`,
every partial sum satisfies `|Σ_{n<m} u_n| ≤ Σ_{n<N} |u_n|`, whatever `m`: consecutive blocks of
`N` terms cancel. -/
@[tmio T, powerlib_foundation] theorem norm_sum_range_le_of_antiperiodic {N : ℕ} {u : ℕ → ℂ}
    (hu : ∀ n, u (n + N) = -u n) (m : ℕ) :
    ‖∑ n ∈ range m, u n‖ ≤ ∑ n ∈ range N, ‖u n‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : ∀ n, u n = 0 := fun n => by
      have h := hu n; simp only [add_zero] at h
      have : (2 : ℂ) * u n = 0 := by linear_combination h
      simpa using this
    simp [h0]
  set S : ℕ → ℂ := fun m => ∑ n ∈ range m, u n with hS
  have hshift : ∀ m, S (N + m) = S N - S m := fun m => by
    simp only [hS, sum_range_add, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [add_comm, hu]
  have hper : ∀ m, S (2 * N + m) = S m := fun m => by
    rw [two_mul, add_assoc, hshift, hshift]; ring
  have hq : ∀ q r, S (2 * N * q + r) = S r := fun q r => by
    induction q with
    | zero => simp
    | succ q ih => rw [show 2 * N * (q + 1) + r = 2 * N + (2 * N * q + r) by ring, hper, ih]
  have hsmall : ∀ r, r < 2 * N → ‖S r‖ ≤ ∑ n ∈ range N, ‖u n‖ := by
    intro r hr
    by_cases hrN : r ≤ N
    · exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono hrN)
        fun _ _ _ => norm_nonneg _)
    · push Not at hrN
      have hr' : r = N + (r - N) := by omega
      rw [hr', hshift, hS]
      simp only
      rw [← sum_Ico_eq_sub _ (by omega : r - N ≤ N)]
      exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
        (fun n hn => by simp only [mem_Ico] at hn; simp only [mem_range]; omega)
        fun _ _ _ => norm_nonneg _)
  have hm := Nat.div_add_mod m (2 * N)
  have h2N : 0 < 2 * N := by omega
  rw [show (∑ n ∈ range m, u n) = S m from rfl, ← hm, hq]
  exact hsmall _ (Nat.mod_lt _ h2N)

/-- **Partial sums of a zero-mean periodic sequence stay bounded.** If `u_{n+N} = u_n` and
`Σ_{n<N} u_n = 0`, every partial sum satisfies `|Σ_{n<m} u_n| ≤ Σ_{n<N} |u_n|`. -/
@[tmio T, powerlib_foundation] theorem norm_sum_range_le_of_periodic {N : ℕ}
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

/-- **Windowed sums from bounded partial sums** (summation by parts): if every partial sum
`|Σ_{n<m} u_n| ≤ B`, then `|Σ_{n<M} w_n u_n| ≤ V(w) B` with `V(w)` the total variation
`winVar w M`. -/
@[tmio T, powerlib_foundation] theorem norm_sum_mul_le_of_partial {u : ℕ → ℂ} {B : ℝ}
    (hB : ∀ m, ‖∑ n ∈ range m, u n‖ ≤ B) (w : ℕ → ℂ) (M : ℕ) :
    ‖∑ n ∈ range M, w n * u n‖ ≤ winVar w M * B := by
  have h := sum_range_by_parts w u M
  simp only [smul_eq_mul] at h
  rw [h, winVar, add_mul, sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB M) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

/-- **Windowed sums of an antiperiodic sequence** (summation by parts): for `u_{n+N} = −u_n`,
`|Σ_{n<M} w_n u_n| ≤ V(w) Σ_{n<N} |u_n|` with `V(w)` the total variation `winVar w M`. -/
@[tmio T, powerlib_foundation] theorem norm_sum_mul_le_of_antiperiodic {N : ℕ} {u : ℕ → ℂ}
    (hu : ∀ n, u (n + N) = -u n) (w : ℕ → ℂ) (M : ℕ) :
    ‖∑ n ∈ range M, w n * u n‖ ≤ winVar w M * ∑ n ∈ range N, ‖u n‖ :=
  norm_sum_mul_le_of_partial (norm_sum_range_le_of_antiperiodic hu) w M

/-! ## Periodic and antiperiodic parts seen through misaligned windows -/

/-- The windowed DFT (3-20) of the record from sample `0`, written as a plain sum. -/
@[tmio T, powerlib_foundation] theorem wdft_eq_sum (w : ℕ → ℂ) (M : ℕ) (θ : ℝ)
    (y : ℤ → ℂ) : wdft w M θ y 0 = ∑ n ∈ range M, w n * (y n * cexp (-(θ * (n : ℂ) * I))) := by
  simp only [wdft, zero_add]
  refine sum_congr rfl fun n _ => ?_
  push_cast; ring

/-- **Deviation bound of a windowed DFT.** `|y_k| ≤ η` on the window gives
`|Σ_{k<M} w_k y_k e^{−iθk}| ≤ (Σ_{k<M} |w_k|) η`. -/
@[tmio T, powerlib_foundation] theorem norm_wdft_le_of_bound (w : ℕ → ℂ) (M : ℕ) (θ : ℝ)
    {y : ℤ → ℂ} {η : ℝ} (hy : ∀ k : ℕ, k < M → ‖y k‖ ≤ η) :
    ‖wdft w M θ y 0‖ ≤ (∑ k ∈ Finset.range M, ‖w k‖) * η := by
  unfold wdft
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have he : ‖cexp (-(θ * (((0 : ℤ) + k : ℤ) : ℂ) * I))‖ = 1 := by
    rw [show -(θ * (((0 : ℤ) + k : ℤ) : ℂ) * I) = ((-(θ * k) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, he, mul_one, zero_add]
  exact mul_le_mul_of_nonneg_left (hy k (Finset.mem_range.mp hk)) (norm_nonneg _)

/-- **Leakage of a periodic component into a half-integer probe.** For a record that is
`N`-periodic (`p_{n+N} = p_n`: a `T`-periodic signal sampled with `h = T/N`), a window `w` of
any length `M` (no alignment with the pump period) and the probe at a half-integer frequency
`(j + ½)Ω`, i.e. `(2j + 1)π/N` rad/sample:
`|Σ_{n<M} w_n p_n e^{−i(2j+1)πn/N}| ≤ V(w) Σ_{n<N} |p_n|`. -/
@[tmio T, powerlib_foundation] theorem norm_wdft_periodic_half_le {N : ℕ} (hN : N ≠ 0)
    {p : ℤ → ℂ} (hp : ∀ n : ℕ, p ((n : ℤ) + N) = p n) (w : ℕ → ℂ) (M : ℕ) (j : ℤ) :
    ‖wdft w M ((2 * j + 1) * Real.pi / N) p 0‖ ≤ winVar w M * ∑ n ∈ range N, ‖p n‖ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [wdft_eq_sum]
  have hu : ∀ n : ℕ, p ((n + N : ℕ) : ℤ) * cexp (-((((2 * j + 1) * Real.pi / N : ℝ) : ℂ) *
      ((n + N : ℕ) : ℂ) * I)) = -(p n * cexp (-((((2 * j + 1) * Real.pi / N : ℝ) : ℂ) *
        (n : ℂ) * I))) := fun n => by
    rw [show ((n + N : ℕ) : ℤ) = (n : ℤ) + N by push_cast; ring, hp n,
      show -((((2 * j + 1) * Real.pi / N : ℝ) : ℂ) * ((n + N : ℕ) : ℂ) * I) =
        -((((2 * j + 1) * Real.pi / N : ℝ) : ℂ) * (n : ℂ) * I) +
          (-(j + 1) : ℤ) * (2 * Real.pi * I) +
          Real.pi * I by push_cast; field_simp; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have h := norm_sum_mul_le_of_antiperiodic (N := N)
    (u := fun n => p n * cexp (-((((2 * j + 1) * Real.pi / N : ℝ) : ℂ) * (n : ℂ) * I))) hu w M
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [norm_mul, show -((((2 * j + 1) * Real.pi / N : ℝ) : ℂ) * (n : ℂ) * I) =
    ((-((2 * j + 1) * Real.pi / N * n) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Leakage of an antiperiodic component into an integer probe.** For an `N`-antiperiodic
record (`q_{n+N} = −q_n`: a `T`-antiperiodic signal, pure half-integer content, sampled with
`h = T/N`), any window length `M` and the probe at an integer frequency `jΩ` (`2πj/N`
rad/sample): `|Σ_{n<M} w_n q_n e^{−2πijn/N}| ≤ V(w) Σ_{n<N} |q_n|`. -/
@[tmio T, powerlib_foundation] theorem norm_wdft_antiperiodic_int_le {N : ℕ} (hN : N ≠ 0)
    {q : ℤ → ℂ} (hq : ∀ n : ℕ, q ((n : ℤ) + N) = -q n) (w : ℕ → ℂ) (M : ℕ) (j : ℤ) :
    ‖wdft w M (2 * j * Real.pi / N) q 0‖ ≤ winVar w M * ∑ n ∈ range N, ‖q n‖ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [wdft_eq_sum]
  have hu : ∀ n : ℕ, q ((n + N : ℕ) : ℤ) * cexp (-(((2 * j * Real.pi / N : ℝ) : ℂ) *
      ((n + N : ℕ) : ℂ) * I)) = -(q n * cexp (-(((2 * j * Real.pi / N : ℝ) : ℂ) *
        (n : ℂ) * I))) := fun n => by
    rw [show ((n + N : ℕ) : ℤ) = (n : ℤ) + N by push_cast; ring, hq n,
      show -(((2 * j * Real.pi / N : ℝ) : ℂ) * ((n + N : ℕ) : ℂ) * I) =
        -(((2 * j * Real.pi / N : ℝ) : ℂ) * (n : ℂ) * I) + (-j : ℤ) * (2 * Real.pi * I) by
          push_cast; field_simp; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have h := norm_sum_mul_le_of_antiperiodic (N := N)
    (u := fun n => q n * cexp (-(((2 * j * Real.pi / N : ℝ) : ℂ) * (n : ℂ) * I))) hu w M
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [norm_mul, show -(((2 * j * Real.pi / N : ℝ) : ℂ) * (n : ℂ) * I) =
    ((-(2 * j * Real.pi / N * n)) : ℝ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]


@[tmio T, powerlib_foundation] private theorem sum_norm_le_sqrt (N : ℕ) (p : ℕ → ℂ) :
    ∑ n ∈ range N, ‖p n‖ ≤ √N * √(∑ n ∈ range N, ‖p n‖ ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n => ‖p n‖)
  simpa using this

/-- The rectangular window `w ≡ 1/M` of the scaled DFT has total variation `1/M`. -/
@[tmio T, powerlib_foundation] theorem winVar_rect (M : ℕ) :
    winVar (fun _ => (1 / M : ℂ)) M = 1 / M := by
  simp [winVar]

@[tmio T, powerlib_foundation] private theorem rect_bound {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (p : ℕ → ℂ) : 1 / (M : ℝ) * ∑ n ∈ range N, ‖p n‖ ≤
      N / M * √((∑ n ∈ range N, ‖p n‖ ^ 2) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have h := sum_norm_le_sqrt N p
  have e : (N : ℝ) / M * √((∑ n ∈ range N, ‖p n‖ ^ 2) / N) =
      1 / M * (√N * √(∑ n ∈ range N, ‖p n‖ ^ 2)) := by
    rw [Real.sqrt_div' _ hN0.le]
    calc (N : ℝ) / M * (√(∑ n ∈ range N, ‖p n‖ ^ 2) / √(N : ℝ)) =
        (N / √(N : ℝ)) * √(∑ n ∈ range N, ‖p n‖ ^ 2) * (1 / M) := by ring
      _ = √(N : ℝ) * √(∑ n ∈ range N, ‖p n‖ ^ 2) * (1 / M) := by rw [Real.div_sqrt]
      _ = _ := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Rectangular window: leakage `T/L` of a periodic component.** For the scaled DFT (3-20) of
`M` samples, an `N`-periodic record and a half-integer probe:
`|Y| ≤ (N/M) √((1/N) Σ_{n<N} |p_n|²)`. With `h = T/N` and the window length `L = Mh`,
`N/M = T/L`: the leakage is the root-mean-square of the periodic component over one pump
period times `T/L`, for every window length, aligned or not. -/
@[tmio T, powerlib_foundation] theorem norm_dft_periodic_half_le {N M : ℕ} (hN : N ≠ 0)
    (hM : M ≠ 0) {p : ℤ → ℂ} (hp : ∀ n : ℕ, p ((n : ℤ) + N) = p n) (j : ℤ) :
    ‖dft M ((2 * j + 1) * Real.pi / N) p 0‖ ≤
      N / M * √((∑ n ∈ range N, ‖p n‖ ^ 2) / N) := by
  rw [dft]
  refine (norm_wdft_periodic_half_le hN hp _ M j).trans ?_
  rw [winVar_rect M]
  exact rect_bound hN hM (fun n => p n)

/-- **Rectangular window: leakage `T/L` of an antiperiodic component** into an integer probe,
`|Y| ≤ (N/M) √((1/N) Σ_{n<N} |q_n|²)` (`N/M = T/L`). -/
@[tmio T, powerlib_foundation] theorem norm_dft_antiperiodic_int_le {N M : ℕ} (hN : N ≠ 0)
    (hM : M ≠ 0) {q : ℤ → ℂ} (hq : ∀ n : ℕ, q ((n : ℤ) + N) = -q n) (j : ℤ) :
    ‖dft M (2 * j * Real.pi / N) q 0‖ ≤ N / M * √((∑ n ∈ range N, ‖q n‖ ^ 2) / N) := by
  rw [dft]
  refine (norm_wdft_antiperiodic_int_le hN hq _ M j).trans ?_
  rw [winVar_rect M]
  exact rect_bound hN hM (fun n => q n)

/-! ## Offsets between integer and half-integer lines -/

/-- **An integer line is never closer than half a bin-spacing to a half-integer probe, modulo
aliasing.** With `N` samples per pump period, the offset between `kΩ` and `(j + ½)Ω` is an odd
multiple of `π/N` rad/sample, and `|sin((2r + 1)π/(2N))| ≥ 1/N` for every integer `r`. -/
@[tmio T, powerlib_foundation] theorem one_div_le_abs_sin_odd {N : ℕ} (hN : N ≠ 0) (r : ℤ) :
    1 / (N : ℝ) ≤ |Real.sin ((2 * r + 1) * Real.pi / (2 * N))| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hπ := Real.pi_pos
  set q : ℤ := round (((2 * r + 1 : ℤ) : ℝ) / (2 * N))
  set d : ℤ := 2 * r + 1 - 2 * N * q with hd
  have hdr : |((2 * r + 1 : ℤ) : ℝ) / (2 * N) - q| ≤ 1 / 2 := abs_sub_round _
  have hdabs : |(d : ℝ)| ≤ N := by
    have e : (d : ℝ) = 2 * N * (((2 * r + 1 : ℤ) : ℝ) / (2 * N) - q) := by
      rw [hd]; push_cast; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hd0 : d ≠ 0 := by
    have e : d = 2 * (r - N * q) + 1 := by rw [hd]; ring
    generalize r - N * q = m at e
    omega
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd0
  have hx : (2 * r + 1) * Real.pi / (2 * N) = d * Real.pi / (2 * N) + q * Real.pi := by
    rw [hd]; push_cast; field_simp; ring
  rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hxle : |(d : ℝ) * Real.pi / (2 * N)| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos (by positivity : (0 : ℝ) < 2 * N),
      div_le_iff₀ (by positivity)]
    nlinarith
  refine le_trans ?_ (Window.two_div_pi_mul_abs_le hxle)
  rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
  rw [show 2 / Real.pi * (|(d : ℝ)| * Real.pi / (2 * N)) = |(d : ℝ)| / N by field_simp]
  exact div_le_div_of_nonneg_right hd1 hN0.le

/-- **Band-limited offsets, any sampling interval.** If a line lies at least `Ω/2 = π/T` from the
probe frequency and the offset is not aliased (`|d| h ≤ π`), then `|sin(dh/2)| ≥ h/T`. -/
@[tmio T, powerlib_foundation] theorem div_le_abs_sin_offset {T h d : ℝ} (hh : 0 < h)
    (h1 : Real.pi / T ≤ |d|) (h2 : |d| * h ≤ Real.pi) :
    h / T ≤ |Real.sin (d * h / 2)| := by
  have hπ := Real.pi_pos
  have hxle : |d * h / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hh, abs_two]; linarith
  refine le_trans ?_ (Window.two_div_pi_mul_abs_le hxle)
  rw [abs_div, abs_mul, abs_of_pos hh, abs_two,
    show 2 / Real.pi * (|d| * h / 2) = |d| * h / Real.pi by field_simp, le_div_iff₀ hπ]
  have := mul_le_mul_of_nonneg_right h1 hh.le
  calc h / T * Real.pi = Real.pi / T * h := by ring
    _ ≤ |d| * h := this

/-- **Dirichlet-kernel bound at the integer/half-integer offsets.** For every window and every
odd multiple of `π/N`: `|W((2r + 1)π/N)| ≤ N V(w)`; for the rectangular window
`|W| ≤ N/M = T/L`. -/
@[tmio T, powerlib_foundation] theorem norm_winTF_odd_le {N : ℕ} (hN : N ≠ 0) (w : ℕ → ℂ)
    (M : ℕ) (r : ℤ) : ‖winTF w M ((2 * r + 1) * Real.pi / N)‖ ≤ N * winVar w M := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hs := one_div_le_abs_sin_odd hN r
  have he : (2 * r + 1) * Real.pi / N / 2 = (2 * r + 1) * Real.pi / (2 * N) := by ring
  have hpos : 0 < |Real.sin ((2 * r + 1) * Real.pi / N / 2)| := by
    rw [he]; exact lt_of_lt_of_le (by positivity) hs
  refine (Window.norm_winTF_le_variation w M (abs_pos.mp hpos)).trans ?_
  rw [div_le_iff₀ hpos, he, ← winVar]
  have hv := winVar_nonneg w M
  calc winVar w M = N * winVar w M * (1 / N) := by field_simp
    _ ≤ N * winVar w M * |Real.sin ((2 * r + 1) * Real.pi / (2 * N))| :=
        mul_le_mul_of_nonneg_left hs (by positivity)

/-- **Leakage of an offset line, any sampling interval.** If the offset `d` from the probe is at
least `Ω/2 = π/T` and not aliased (`|d| h ≤ π`): `|W(dh)| ≤ (T/h) V(w)`; for the rectangular
window `|W(dh)| ≤ T/(Mh) = T/L`. -/
@[tmio T, powerlib_foundation] theorem norm_winTF_offset_le {T h d : ℝ} (hT : 0 < T)
    (hh : 0 < h) (h1 : Real.pi / T ≤ |d|) (h2 : |d| * h ≤ Real.pi) (w : ℕ → ℂ) (M : ℕ) :
    ‖winTF w M (d * h)‖ ≤ T / h * winVar w M := by
  have hs := div_le_abs_sin_offset hh h1 h2
  have hpos : 0 < |Real.sin (d * h / 2)| := lt_of_lt_of_le (by positivity) hs
  refine (Window.norm_winTF_le_variation w M (abs_pos.mp hpos)).trans ?_
  rw [div_le_iff₀ hpos, ← winVar]
  have hv := winVar_nonneg w M
  calc winVar w M = T / h * winVar w M * (h / T) := by field_simp
    _ ≤ T / h * winVar w M * |Real.sin (d * h / 2)| :=
        mul_le_mul_of_nonneg_left hs (by positivity)

/-- **Leakage of a sum of lines into a probe.** A record `y_k = Σ_{i∈S} a_i e^{iν_i kh}` (lines
at `ν_i` rad/s sampled with interval `h`) probed at `ω` (`ωh` rad/sample) with any window: if
every line is at least `Ω/2 = π/T` from `ω` and its offset is not aliased (`|ν_i − ω| h ≤ π`),
`|Y(ω)| ≤ (T/h) V(w) Σ_{i∈S} |a_i|`; for the rectangular window `(T/L) Σ |a_i|`, `L = Mh`. -/
@[tmio T, powerlib_foundation] theorem norm_wdft_lines_le {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (ν : ι → ℝ) {T h ω : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hν : ∀ i ∈ S, Real.pi / T ≤ |ν i - ω| ∧ |ν i - ω| * h ≤ Real.pi) (w : ℕ → ℂ) (M : ℕ) :
    ‖wdft w M (ω * h) (fun k => ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0‖ ≤
      T / h * winVar w M * ∑ i ∈ S, ‖a i‖ := by
  have hsplit :
      wdft w M (ω * h) (fun k => ∑ i ∈ S, a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 =
        ∑ i ∈ S, wdft w M (ω * h) (fun k => a i * cexp (((ν i * h : ℝ) : ℂ) * (k : ℂ) * I)) 0 := by
    simp only [wdft, mul_sum, sum_mul]
    rw [sum_comm]
  rw [hsplit, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [Window.norm_wdft_cexp, show ν i * h - ω * h = (ν i - ω) * h by ring, mul_comm ‖a i‖]
  exact mul_le_mul_of_nonneg_right (norm_winTF_offset_le hT hh (hν i hi).1 (hν i hi).2 w M)
    (norm_nonneg _)

/-! ## A taper: the Fejér (triangular) window -/

/-- The Fejér (Bartlett, triangular) window of length `2M − 1`, the self-convolution of the
rectangular window of length `M`: `w_k = #{(a, b) : a, b < M, a + b = k}`. -/
def fejer (M k : ℕ) : ℂ := (((range M ×ˢ range M).filter (fun p => p.1 + p.2 = k)).card : ℂ)

/-- The Fejér window transform is the square of the Dirichlet sum:
`W(ν) = (Σ_{n<M} e^{iνn})²`. -/
@[tmio T, powerlib_foundation] theorem winTF_fejer (M : ℕ) (ν : ℝ) :
    winTF (fejer M) (2 * M - 1) ν = (∑ n ∈ range M, cexp (ν * (n : ℂ) * I)) ^ 2 := by
  have hmaps : ∀ p ∈ range M ×ˢ range M, (fun p : ℕ × ℕ => p.1 + p.2) p ∈ range (2 * M - 1) := by
    intro p hp
    simp only [mem_product, mem_range] at hp
    simp only [mem_range]
    omega
  rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to hmaps]
  simp only [winTF, fejer]
  refine sum_congr rfl fun k _ => ?_
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_filter] at hp
  rw [← Complex.exp_add, ← hp.2]
  push_cast
  ring_nf

/-- The main lobe of the Fejér window: `W(0) = M²`. -/
@[tmio T, powerlib_foundation] theorem winTF_fejer_zero (M : ℕ) :
    winTF (fejer M) (2 * M - 1) 0 = (M : ℂ) ^ 2 := by
  rw [winTF_fejer]; simp

/-- **Fejér leakage decays like `1/sin²`.** For `sin(ν/2) ≠ 0`: `|W(ν)| ≤ 1/sin²(ν/2)`, against
the main lobe `M²`; relative to it, `1/(M sin(ν/2))²`, the square of the rectangular ratio. -/
@[tmio T, powerlib_foundation] theorem norm_winTF_fejer_le (M : ℕ) {ν : ℝ}
    (hs : Real.sin (ν / 2) ≠ 0) : ‖winTF (fejer M) (2 * M - 1) ν‖ ≤ 1 / Real.sin (ν / 2) ^ 2 := by
  have h := Window.norm_winTF_le_variation (fun _ => (1 : ℂ)) M hs
  simp only [sub_self, norm_zero, sum_const_zero, add_zero, norm_one] at h
  have he : winTF (fun _ => (1 : ℂ)) M ν = ∑ n ∈ range M, cexp (ν * (n : ℂ) * I) := by
    simp [winTF]
  rw [he] at h
  rw [winTF_fejer, norm_pow]
  calc ‖∑ n ∈ range M, cexp (ν * (n : ℂ) * I)‖ ^ 2 ≤ (1 / |Real.sin (ν / 2)|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 1 / Real.sin (ν / 2) ^ 2 := by rw [div_pow, one_pow, sq_abs]

/-- **Fejér leakage at offsets, closed form.** With `N` samples per pump period, at every
integer/half-integer offset `(2r + 1)π/N`: `|W| ≤ N²` (relative to the main lobe `M²`:
`(N/M)²`); and for any sampling interval `h`, a band-limited offset `d` (`π/T ≤ |d|`,
`|d| h ≤ π`) gives `|W(dh)| ≤ (T/h)²` (relative: `(T/(Mh))²`). -/
@[tmio T, powerlib_foundation] theorem norm_winTF_fejer_offset_le (M : ℕ) :
    (∀ {N : ℕ}, N ≠ 0 → ∀ r : ℤ,
      ‖winTF (fejer M) (2 * M - 1) ((2 * r + 1) * Real.pi / N)‖ ≤ (N : ℝ) ^ 2) ∧
    (∀ {T h d : ℝ}, 0 < T → 0 < h → Real.pi / T ≤ |d| → |d| * h ≤ Real.pi →
      ‖winTF (fejer M) (2 * M - 1) (d * h)‖ ≤ (T / h) ^ 2) := by
  refine ⟨fun {N} hN r => ?_, fun {T h d} hT hh h1 h2 => ?_⟩
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hs := one_div_le_abs_sin_odd hN r
    have he : (2 * r + 1) * Real.pi / N / 2 = (2 * r + 1) * Real.pi / (2 * N) := by ring
    have hpos : 0 < |Real.sin ((2 * r + 1) * Real.pi / (2 * N))| :=
      lt_of_lt_of_le (by positivity) hs
    refine (norm_winTF_fejer_le M (by rw [he]; exact abs_pos.mp hpos)).trans ?_
    rw [he, ← sq_abs, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hs 2
    calc (1 : ℝ) = (N : ℝ) ^ 2 * (1 / N) ^ 2 := by field_simp
      _ ≤ (N : ℝ) ^ 2 * |Real.sin ((2 * r + 1) * Real.pi / (2 * N))| ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
  · have hs := div_le_abs_sin_offset hh h1 h2
    have hpos : 0 < |Real.sin (d * h / 2)| := lt_of_lt_of_le (by positivity) hs
    refine (norm_winTF_fejer_le M (abs_pos.mp hpos)).trans ?_
    rw [← sq_abs, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hs 2
    calc (1 : ℝ) = (T / h) ^ 2 * (h / T) ^ 2 := by field_simp
      _ ≤ (T / h) ^ 2 * |Real.sin (d * h / 2)| ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)

end powerlib.Signal.Leakage
