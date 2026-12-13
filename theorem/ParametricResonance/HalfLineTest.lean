import theorem.Attributes
import theorem.Stochastic.LineDetection

/-! # The statistical half-integer line test

The exact detection rules (`ParametricResonance/Signature`, `ParametricResonance/
SubharmonicContent`) read a parametric (antiperiodic, `μ = −1`) oscillation from a nonzero
Fourier coefficient at a half-integer frequency `(k + ½)Ω` of a noiseless continuous signal. On a
sampled record with additive white Gaussian noise "nonzero" becomes a test with known error
probabilities. A pump period is `N` samples, the window `2L` pump periods (`M = 2LN` samples);
bin `m` sits at `2πm/M` rad/sample, so the half-integer frequencies `(k + ½)·2π/N` are the bins
`m = L(2k + 1)` and the integer harmonics `j·2π/N` the bins `2Lj`.

Scope.
* Records `y_n = p_n + s_n + w_n` on `n = 0, …, M − 1`: `p` any `N`-periodic real sequence (the
  forced / integer-frequency content, arbitrary shape and amplitude), `s` any deterministic real
  sequence (the half-integer content; `halfLine_line` takes a single line
  `Re(a e^{i(2k+1)πn/N})`), `w_n ~ N(0, v)` i.i.d., `v ≠ 0` known; bins with `2k + 1 < N` (below
  Nyquist), `L ≥ 1`. Exactly aligned windows only (the pump period is an integer number `N` of
  samples and the window holds an even number `2L` of periods); leakage from an unaligned window
  and an unknown pump frequency are not covered. For unknown `v` use
  `Stochastic.LineDetection.cfar_falseAlarm` with reference bins (e.g. other half-integer bins
  known to be empty, or bins between harmonics).
* Generic mathematics (signals, probability), no model family, no measured record; the
  engineering classification modules are not imported.

Source: the half-frequency signature of parametric oscillation, IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §3.1, §3.4, as formalised in
`theorem/ParametricResonance/SubharmonicContent.lean` (continuous fold identity `coeff_fold`);
detection from measured records with false-alarm control, ENTSO-E/WindEurope Technical Group on
Forced Oscillations Report (2026); periodogram detection statistics, S. M. Kay, *Fundamentals of
Statistical Signal Processing, Vol. II* (1998), §7.6, and
`theorem/Stochastic/LineDetection.lean`.

Results.
* `dft_periodic_halfBin` — discrete fold identity: an `N`-periodic sequence has zero scaled DFT
  at every half-integer bin `L(2k + 1)` of a window of `2L` periods (integer content does not
  leak into an aligned odd bin).
* `dft_line` — a line `Re(a e^{2πimk/M})`, `0 < m < M/2`, has bin value `a/2`.
* `halfLine_falseAlarm` — H0 (`y = p + w`): `P(I_m(y) > γv) = e^{−γ}` exactly, whatever `p`.
* `halfLine_multi_falseAlarm` — bins `L(2k_j + 1)`, distinct `k_j`: sum test
  `e^{−γ} Σ_{i<|J|} γ^i/i!`, max test `1 − (1 − e^{−γ})^{|J|} ≤ |J| e^{−γ}` (exact).
* `halfLine_detectProb` — `P(I_m(p + s + w) > γv) = detectProb (v/(2M)) (γv/M) |Y_m(s)|`.
* `halfLine_line` — for the line of amplitude `|a|`: `P_D = detectProb (v/(2M)) (γv/M) (|a|/2)`
  for every phase and every `p`, and `P_D ≥ 1 − exp(−(M/v)(|a|/2 − √(γv/M))²)`.
* `halfLine_tendsto_one` — fixed `N, k, a ≠ 0, v, γ`: `P_D → 1` as `L → ∞` (false alarm fixed at
  `e^{−γ}`): the test is consistent.

Corrections.
* The noiseless rule "a nonzero half-integer coefficient indicates a parametric oscillation"
  becomes, on a noisy aligned record, a level-`e^{−γ}` test whose false-alarm probability is
  exact under any forced (periodic) content — the periodic part is annihilated at odd bins
  (`dft_periodic_halfBin`) — and whose power `detectProb (v/(2M)) (γv/M) (|a|/2)` depends on
  the line only through `M|a|²/v`; a weak half-integer line is missed with probability
  `1 − P_D`, which is bounded only through `M|a|²/v`, not from the bare nonzero-ness of `a`.
-/

noncomputable section
namespace powerlib.ParametricResonance.HalfLineTest

open MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal ENNReal
open powerlib.Signal.CrossSpectrum (dft dft_onBin)
open powerlib.Stochastic.LineDetection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## The discrete fold identity -/

@[tmio T, powerlib_foundation] private theorem periodic_iter {N : ℕ} {p : ℤ → ℂ}
    (hp : ∀ n, p (n + N) = p n) (q : ℕ) (n : ℤ) : p (n + q * N) = p n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show n + ((q + 1 : ℕ) : ℤ) * N = (n + q * N) + N by push_cast; ring, hp, ih]

@[tmio T, powerlib_foundation] private theorem sum_periodic_blocks {N : ℕ} {p : ℤ → ℂ}
    (hp : ∀ n, p (n + N) = p n) (e : ℂ) (q : ℕ) :
    ∑ j ∈ range (q * N), p j * e ^ j =
      (∑ i ∈ range q, (e ^ N) ^ i) * ∑ r ∈ range N, p r * e ^ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * N = q * N + N by ring, Finset.sum_range_add (fun j => p j * e ^ j), ih,
      Finset.sum_range_succ, add_mul, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := periodic_iter hp q r
    rw [show ((q * N + r : ℕ) : ℤ) = (r : ℤ) + q * N by push_cast; ring, h, pow_add, ← pow_mul,
      mul_comm N q]
    ring

/-- **Discrete fold identity: periodic content is invisible at half-integer bins.** On a window
of `2L` pump periods of `N` samples each (`M = 2LN`), an `N`-periodic record has zero scaled DFT
at every half-integer bin `m = L(2k + 1)`, i.e. at the frequency `(k + ½)·2π/N` per sample. -/
@[tmio T, powerlib_foundation] theorem dft_periodic_halfBin {N L k : ℕ} {p : ℤ → ℂ}
    (hp : ∀ n, p (n + N) = p n) :
    dft (2 * L * N) (2 * Real.pi * ((L * (2 * k + 1) : ℕ) : ℝ) / ((2 * L * N : ℕ) : ℝ)) p 0 =
      0 := by
  rcases Nat.eq_zero_or_pos (2 * L * N) with h0 | hpos
  · simp [dft, Signal.CrossSpectrum.wdft, h0]
  have hL : (L : ℝ) ≠ 0 := by
    have : L ≠ 0 := by intro h; simp [h] at hpos
    exact_mod_cast this
  have hN : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by intro h; simp [h] at hpos
    exact_mod_cast this
  set θ : ℝ := 2 * Real.pi * ((L * (2 * k + 1) : ℕ) : ℝ) / ((2 * L * N : ℕ) : ℝ) with hθ
  set e : ℂ := cexp (-(θ * I)) with he
  have hterm : ∀ j : ℕ, p (0 + (j : ℤ)) * cexp (-(θ * (((0 + j : ℤ)) : ℂ) * I)) = p j * e ^ j := by
    intro j
    rw [zero_add, he, ← Complex.exp_nat_mul]
    congr 2
    push_cast; ring
  have heN : e ^ N = -1 := by
    rw [he, ← Complex.exp_nat_mul]
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have : (N : ℂ) * -(θ * I) = -(((2 * k + 1 : ℕ) : ℂ) * (Real.pi * I)) := by
      rw [hθ]; push_cast
      field_simp
    rw [this, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
      Odd.neg_one_pow ⟨k, rfl⟩]
    norm_num
  have hgeom : ∑ i ∈ range (2 * L), (e ^ N) ^ i = 0 := by
    rw [heN, geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1), Even.neg_one_pow ⟨L, by ring⟩]
    simp
  simp only [dft, Signal.CrossSpectrum.wdft, mul_assoc (1 / ((2 * L * N : ℕ) : ℂ)),
    ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => hterm j, sum_periodic_blocks hp e (2 * L), hgeom,
    zero_mul, mul_zero]

/-- **The bin value of a half-integer line.** For `0 < m < M/2`, the line
`s_k = Re(a e^{2πimk/M})` (amplitude `|a|`, phase `arg a`) has scaled DFT `a/2` at bin `m`. -/
@[tmio T, powerlib_foundation] theorem dft_line {M m : ℕ} (hm : 0 < m) (h2m : 2 * m < M) (a : ℂ) :
    dft M (2 * Real.pi * m / M)
      (fun k => (((a * cexp ((2 * Real.pi * m / M : ℝ) * (k : ℂ) * I)).re : ℝ) : ℂ)) 0 =
        a / 2 := by
  have hM0 : M ≠ 0 := by omega
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
  refine dft_onBin hM0 ⟨(m : ℤ), by push_cast; field_simp⟩ (fun ℓ h => ?_) a 0
  have h1 : (2 * m : ℝ) = ℓ * M := by
    field_simp at h
    linarith [h]
  have h2 : ((2 * m : ℕ) : ℤ) = ℓ * M := by exact_mod_cast h1
  rcases lt_trichotomy ℓ 0 with hl | hl | hl
  · have : ℓ * (M : ℤ) < 0 := mul_neg_of_neg_of_pos hl (by exact_mod_cast Nat.pos_of_ne_zero hM0)
    omega
  · subst hl; simp at h2; omega
  · have : (M : ℤ) ≤ ℓ * M := le_mul_of_one_le_left (by positivity) hl
    omega

/-! ## The half-integer line test on `2L` pump periods -/

@[tmio T, powerlib_foundation] private theorem halfBin_pos {L k : ℕ} (hL : 0 < L) :
    0 < L * (2 * k + 1) := by positivity

@[tmio T, powerlib_foundation] private theorem halfBin_lt {N L k : ℕ} (hL : 0 < L)
    (hk : 2 * k + 1 < N) : 2 * (L * (2 * k + 1)) < 2 * L * N := by
  have := Nat.mul_lt_mul_of_pos_left hk (show 0 < 2 * L by omega)
  linarith

@[tmio T, powerlib_foundation] private theorem dft_periodic_add {N L k : ℕ} {p : ℤ → ℝ}
    (hp : ∀ n, p (n + N) = p n) (s : ℤ → ℝ) :
    dft (2 * L * N) (2 * Real.pi * ((L * (2 * k + 1) : ℕ) : ℝ) / ((2 * L * N : ℕ) : ℝ))
        (fun n => ((p n + s n : ℝ) : ℂ)) 0 =
      dft (2 * L * N) (2 * Real.pi * ((L * (2 * k + 1) : ℕ) : ℝ) / ((2 * L * N : ℕ) : ℝ))
        (fun n => (s n : ℂ)) 0 := by
  rw [dft_ofReal_add, dft_periodic_halfBin (p := fun n => (p n : ℂ)) (fun n => by simp [hp]),
    zero_add]

/-- **Exact false-alarm probability; integer content does not leak.** H0: the record on
`M = 2LN` samples (`2L` pump periods of `N` samples) is `y_n = p_n + w_n` with `p` `N`-periodic
(arbitrary integer-frequency content, any amplitude and shape) and white Gaussian noise
`w_n ~ N(0, v)`, `v ≠ 0`. At the half-integer bin `m = L(2k + 1)` (frequency `(k + ½)·2π/N`,
`2k + 1 < N`) the periodogram test has `P(I_m(y) > γv) = e^{−γ}` for every `γ ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem halfLine_falseAlarm {N L k M m : ℕ} (hM : M = 2 * L * N)
    (hm : m = L * (2 * k + 1)) (hL : 0 < L) (hk : 2 * k + 1 < N) {p : ℤ → ℝ}
    (hp : ∀ n, p (n + N) = p n) {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun j : Fin M => w j) P)
    (hlaw : ∀ j : Fin M, HasLaw (w j) (gaussianReal 0 v) P) {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | γ * v < periodogram M m (fun n => p n + w n ω)} = Real.exp (-γ) := by
  subst hM hm
  exact periodogram_falseAlarm (halfBin_pos hL) (halfBin_lt hL hk) hv hind hlaw
    (dft_periodic_halfBin (p := fun n => (p n : ℂ)) (fun n => by simp [hp])) hγ

/-- **Exact false-alarm probabilities of the multi-bin tests.** Same H0 as `halfLine_falseAlarm`,
half-integer bins `m_j = L(2k_j + 1)` for distinct `k_j` with `2k_j + 1 < N`:
`P(Σ_j I_{m_j}(y) > γv) = e^{−γ} Σ_{i<|J|} γ^i/i!` and
`P(max_j I_{m_j}(y) > γv) = 1 − (1 − e^{−γ})^{|J|} ≤ |J| e^{−γ}`. -/
@[tmio T, powerlib_foundation] theorem halfLine_multi_falseAlarm {N L M : ℕ} (hM : M = 2 * L * N)
    (hL : 0 < L) {J : Type*} [Fintype J] [Nonempty J] {k : J → ℕ} (hkinj : Function.Injective k)
    (hk : ∀ j, 2 * k j + 1 < N) {p : ℤ → ℝ} (hp : ∀ n, p (n + N) = p n) {w : ℤ → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin M => w j) P)
    (hlaw : ∀ j : Fin M, HasLaw (w j) (gaussianReal 0 v) P) {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | γ * v < ∑ j, periodogram M (L * (2 * k j + 1)) (fun n => p n + w n ω)} =
        Real.exp (-γ) * ∑ i ∈ range (Fintype.card J), γ ^ i / i.factorial ∧
      P.real {ω | ∃ j, γ * v < periodogram M (L * (2 * k j + 1)) (fun n => p n + w n ω)} =
        1 - (1 - Real.exp (-γ)) ^ Fintype.card J ∧
      P.real {ω | ∃ j, γ * v < periodogram M (L * (2 * k j + 1)) (fun n => p n + w n ω)} ≤
        Fintype.card J * Real.exp (-γ) := by
  subst hM
  have hinj : Function.Injective fun j => L * (2 * k j + 1) := by
    intro i j h
    have := Nat.eq_of_mul_eq_mul_left hL h
    exact hkinj (by omega)
  have hx : ∀ j, dft (2 * L * N) (2 * Real.pi * ((L * (2 * k j + 1) : ℕ) : ℝ) /
      ((2 * L * N : ℕ) : ℝ)) (fun n => (p n : ℂ)) 0 = 0 := fun j =>
    dft_periodic_halfBin (p := fun n => (p n : ℂ)) (fun n => by simp [hp])
  exact ⟨sum_periodogram_falseAlarm hinj (fun j => halfBin_pos hL) (fun j => halfBin_lt hL (hk j))
      hv hind hlaw hx hγ,
    max_periodogram_falseAlarm hinj (fun j => halfBin_pos hL) (fun j => halfBin_lt hL (hk j))
      hv hind hlaw hx hγ,
    max_periodogram_falseAlarm_le hinj (fun j => halfBin_pos hL) (fun j => halfBin_lt hL (hk j))
      hv hind hlaw hx hγ⟩

/-- **Exact detection probability: only the half-integer content at the bin matters.** Record
`y_n = p_n + s_n + w_n` on `M = 2LN` samples, `p` `N`-periodic, `s` any deterministic sequence,
white Gaussian noise `w_n ~ N(0, v)`. At `m = L(2k + 1)`, `2k + 1 < N`:
`P(I_m(y) > γv) = P_D(v/(2M), γv/M, |Y_m(s)|)` (`detectProb`, increasing in `|Y_m(s)|`). -/
@[tmio T, powerlib_foundation] theorem halfLine_detectProb {N L k M m : ℕ} (hM : M = 2 * L * N)
    (hm : m = L * (2 * k + 1)) (hL : 0 < L) (hk : 2 * k + 1 < N) {p : ℤ → ℝ}
    (hp : ∀ n, p (n + N) = p n) (s : ℤ → ℝ) {w : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hind : iIndepFun (fun j : Fin M => w j) P)
    (hlaw : ∀ j : Fin M, HasLaw (w j) (gaussianReal 0 v) P) (γ : ℝ) :
    P.real {ω | γ * v < periodogram M m (fun n => p n + s n + w n ω)} =
      detectProb (v / (2 * M)) (γ * v / M)
        ‖dft M (2 * Real.pi * m / M) (fun n => (s n : ℂ)) 0‖ := by
  subst hM hm
  rw [periodogram_detectProb (x := fun n => p n + s n) (halfBin_pos hL) (halfBin_lt hL hk) hind
    hlaw, dft_periodic_add hp]

/-- **The half-integer line.** With `s_n = Re(a e^{iθn})`, `θ = (2k + 1)π/N` (the line at
`(k + ½)·2π/N`, amplitude `|a|`, phase `arg a`), the exact detection probability is
`P_D(v/(2M), γv/M, |a|/2)` — the same for every phase and every periodic part `p` — and
`P_D ≥ 1 − exp(−(M/v)(|a|/2 − √(γv/M))²)` once `√(γv/M) ≤ |a|/2`. -/
@[tmio T, powerlib_foundation] theorem halfLine_line {N L k M : ℕ} (hM : M = 2 * L * N)
    (hL : 0 < L) (hk : 2 * k + 1 < N) {p : ℤ → ℝ} (hp : ∀ n, p (n + N) = p n) (a : ℂ)
    {w : ℤ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin M => w j) P)
    (hlaw : ∀ j : Fin M, HasLaw (w j) (gaussianReal 0 v) P) (γ : ℝ) :
    P.real {ω | γ * v < periodogram M (L * (2 * k + 1)) (fun n => p n +
        (a * cexp (((2 * k + 1) * Real.pi / N : ℝ) * (n : ℂ) * I)).re + w n ω)} =
        detectProb (v / (2 * M)) (γ * v / M) (‖a‖ / 2) ∧
      (√(γ * v / M) ≤ ‖a‖ / 2 →
        1 - Real.exp (-((M : ℝ) / v * (‖a‖ / 2 - √(γ * v / M)) ^ 2)) ≤
          P.real {ω | γ * v < periodogram M (L * (2 * k + 1)) (fun n => p n +
            (a * cexp (((2 * k + 1) * Real.pi / N : ℝ) * (n : ℂ) * I)).re + w n ω)}) := by
  subst hM
  have hθ : ((2 * k + 1) * Real.pi / N : ℝ) =
      2 * Real.pi * ((L * (2 * k + 1) : ℕ) : ℝ) / ((2 * L * N : ℕ) : ℝ) := by
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  have hD : P.real {ω | γ * v < periodogram (2 * L * N) (L * (2 * k + 1)) (fun n => p n +
      (a * cexp (((2 * k + 1) * Real.pi / N : ℝ) * (n : ℂ) * I)).re + w n ω)} =
      detectProb (v / (2 * ((2 * L * N : ℕ) : ℝ≥0))) (γ * v / ((2 * L * N : ℕ) : ℝ)) (‖a‖ / 2) := by
    rw [halfLine_detectProb rfl rfl hL hk hp _ hind hlaw, hθ, dft_line (halfBin_pos hL)
      (halfBin_lt hL hk), norm_div, Complex.norm_two]
  refine ⟨hD, fun hγa => ?_⟩
  have hM0 : 0 < 2 * L * N := by have := halfBin_lt (k := k) hL hk; omega
  have hMr : (0 : ℝ) < ((2 * L * N : ℕ) : ℝ) := by exact_mod_cast hM0
  have hs : v / (2 * ((2 * L * N : ℕ) : ℝ≥0)) ≠ 0 := by
    have : ((2 * L * N : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
    exact div_ne_zero hv (mul_ne_zero two_ne_zero this)
  rw [hD]
  have h := detectProb_ge hs hγa
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have e : (‖a‖ / 2 - √(γ * v / ((2 * L * N : ℕ) : ℝ))) ^ 2 /
      (2 * ((v / (2 * ((2 * L * N : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ)) =
      ((2 * L * N : ℕ) : ℝ) / v * (‖a‖ / 2 - √(γ * v / ((2 * L * N : ℕ) : ℝ))) ^ 2 := by
    push_cast; field_simp
  rw [e] at h
  exact h

/-- **Consistency of the half-integer line test.** Fix the pump period `N`, the half-integer
index `k` (`2k + 1 < N`), a line `s_n = Re(a e^{i(2k+1)πn/N})` with `a ≠ 0`, any `N`-periodic
part, i.i.d. noise `w_n ~ N(0, v)`, `v ≠ 0`, and a normalised threshold `γ`. Testing the bin
`L(2k + 1)` of the window of `2L` pump periods, the detection probability tends to `1` as
`L → ∞`, while the false-alarm probability is `e^{−γ}` for every `L` (`halfLine_falseAlarm`). -/
@[tmio T, powerlib_foundation] theorem halfLine_tendsto_one {N k : ℕ} (hk : 2 * k + 1 < N)
    {p : ℤ → ℝ} (hp : ∀ n, p (n + N) = p n) {a : ℂ} (ha : a ≠ 0) {w : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hind : iIndepFun w P) (hlaw : ∀ n, HasLaw (w n) (gaussianReal 0 v) P)
    (γ : ℝ) :
    Filter.Tendsto (fun L : ℕ => P.real {ω | γ * v < periodogram (2 * L * N) (L * (2 * k + 1))
      (fun n => p n + (a * cexp (((2 * k + 1) * Real.pi / N : ℝ) * (n : ℂ) * I)).re + w n ω)})
      Filter.atTop (nhds 1) := by
  have hN : 0 < N := by omega
  have hlim := tendsto_detectProb_atTop hv γ (show 0 < ‖a‖ / 2 by positivity)
  have hML : Filter.Tendsto (fun L : ℕ => 2 * L * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun L => by simp only [id]; nlinarith) Filter.tendsto_id
  refine (hlim.comp hML).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hindL : iIndepFun (fun j : Fin (2 * L * N) => w j) P :=
    hind.precomp (g := fun j : Fin (2 * L * N) => ((j : ℕ) : ℤ))
      (fun i j h => Fin.ext (by exact_mod_cast (show ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) from h)))
  exact ((halfLine_line rfl hL hk hp a hv hindL (fun j => hlaw _) γ).1).symm

end powerlib.ParametricResonance.HalfLineTest
