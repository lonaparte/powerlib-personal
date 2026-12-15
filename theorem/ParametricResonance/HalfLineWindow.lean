import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.RecordClassifierNoise
import theorem.Stochastic.WindowedDetection

/-! # The half-line stage on non-aligned windows: leakage and noise

The noise statements of `RecordClassifier` (`halfLine_falseAlarm`, `halfLine_detect`) and of
`RecordClassifierNoise` (`halfLine_noise`, `classifyRecord_noise`) assume the aligned rectangular
window `M = 2LN`, `w = 1/M`, where the forced (`N`-periodic) content is invisible at the
half-integer bins and the noise bins are independent circular Gaussians. On a window whose
length is not an integer number of pump periods (or a taper `w`), the periodic content leaks into
the half-integer probes, at most `ℓ = V(w) Σ_{n<N} |p_n|` (`Leakage.norm_wdft_periodic_half_le`,
`V` the total variation of the window), and the noise statistic is no longer circular. This
module carries the leakage through the false-alarm, detection and verdict-change bounds:
* false alarm: record `p + e` (`p` any `N`-periodic content), threshold `Λ ≥ ℓ`:
  `P(halfLine passes) ≤ 2|J| e^{−(Λ − ℓ)²/(4v‖w‖²)}`, `‖w‖² = Σ_{k<M} |w_k|²`;
* detection: record `p + q + e` with a tested bin where `|W_j(q)| ≥ a + ℓ`, `a > Λ`:
  `P(halfLine fails) ≤ 2 e^{−(a − Λ)²/(4v‖w‖²)}`;
* verdict change of the stage and of the procedure for any window:
  `P(halfLine(y + e) ≠ halfLine(y)) ≤ 2|J| e^{−η²/(4v‖w‖²)}` and
  `P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤ 3 e^{−η_s²/(2v)} + 2|J| e^{−η_h²/(4v‖w‖²)}`.

Model boundary.
* Record samples `y + e`, `e_n ~ N(0, v)`, `v ≠ 0`, independent on the window `0, …, M − 1`;
  any window `w : ℕ → ℂ`, any length `M`, any tested bins `J`, `N ≠ 0` samples per (estimated)
  pump period (the record need not contain an integer number of periods). For the rectangular
  window `‖w‖² = 1/M` and `V(w) = 1/M` (`Leakage.winVar_rect`): the false-alarm exponent is
  `M(Λ − ℓ)²/(4v)` with leakage `ℓ = Σ_{n<N} |p_n| / M`, against the exact `MΛ²/v` of the aligned
  case (`halfLine_falseAlarm`); the constant 4 and the factor 2 are the price of the non-circular
  noise statistic (real and imaginary parts bounded separately).
* The readings stay those of the clean record (as in `classifyRecord_noise`; readings computed
  from the samples: `theorem/ParametricResonance/RecordReadingNoise.lean`).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (windowed DFT,
window choice); ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026)
(detection of oscillations in records); F. J. Harris, Proc. IEEE 66(1) (1978) (leakage);
S. M. Kay, "Fundamentals of Statistical Signal Processing, Vol. II" (1998) §7.6.

Results.
* `halfLine_falseAlarm_window` — false alarm with the leakage of the periodic content.
* `halfLine_detect_window` — detection of a half-integer component against leakage and noise.
* `halfLine_noise_window`, `classifyRecord_noise_window` — verdict-change bounds on any window.

Corrections.
* `RecordClassifier`, `RecordClassifierNoise` (noise statements on the aligned rectangular window
  only): on every window the false alarm, detection and verdict-change probabilities are bounded
  as above, with the leakage of the forced content subtracted from the threshold.
-/

noncomputable section

namespace powerlib.ParametricResonance.RecordClassifier

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal
open powerlib.Signal.CrossSpectrum (wdft wdft_add)
open powerlib.Signal.Leakage (winVar norm_wdft_periodic_half_le)
open powerlib.Stochastic.LineDetection (prob_norm_wdft_gt_le prob_norm_wdft_add_gt_le
  prob_norm_wdft_add_le_le)
open powerlib.ParametricResonance.Ringdown (strobeSlack)

variable {S : Type*} {mS : MeasurableSpace S} {P : Measure S}

/-- The half-integer statistic of the record `x + e` is the windowed DFT of `x + e`. -/
@[tmio T, powerlib_foundation] private theorem halfStat_add_eq (c : Settings) (R : Record)
    (x e : ℤ → ℝ) (j : ℕ) :
    halfStat c { R with y := fun n => x n + e n } j =
      ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (x n : ℂ) + (e n : ℂ)) 0‖ := by
  simp only [halfStat, Complex.ofReal_add]

/-- **False alarm on any window, with leakage.** Record `p + e`, `p` any `N`-periodic content,
`e_n ~ N(0, v)` i.i.d. on the window, any window `w` and length `M`; threshold
`Λ ≥ ℓ = V(w) Σ_{n<N} |p_n|`: `P(halfLine passes) ≤ 2|J| e^{−(Λ − ℓ)²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem halfLine_falseAlarm_window (c : Settings) (R : Record)
    (hN : R.N ≠ 0) {p : ℤ → ℝ} (hp : ∀ n : ℤ, p (n + R.N) = p n) {e : ℤ → S → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P)
    (hΛ : winVar c.w R.M * ∑ n ∈ Finset.range R.N, |p n| ≤ c.Λ) :
    P.real {ω | halfLine c { R with y := fun n => p n + e n ω } = true} ≤
      2 * c.J.card * Real.exp (-((c.Λ - winVar c.w R.M * ∑ n ∈ Finset.range R.N, |p n|) ^ 2 /
        (4 * v * ∑ k ∈ Finset.range R.M, ‖c.w k‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set ℓ := winVar c.w R.M * ∑ n ∈ Finset.range R.N, |p n|
  have hset : {ω | halfLine c { R with y := fun n => p n + e n ω } = true} ⊆
      ⋃ j ∈ c.J, {ω | c.Λ < ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N)
        (fun n => (p n : ℂ) + (e n ω : ℂ)) 0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, halfLine_eq_true_iff] at hω
    obtain ⟨j, hj, hlt⟩ := hω
    rw [halfStat_add_eq] at hlt
    exact Set.mem_biUnion hj hlt
  refine (measureReal_mono hset (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hj : ∀ j ∈ c.J, P.real {ω | c.Λ < ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N)
      (fun n => (p n : ℂ) + (e n ω : ℂ)) 0‖} ≤
      2 * Real.exp (-((c.Λ - ℓ) ^ 2 / (4 * v * ∑ k ∈ Finset.range R.M, ‖c.w k‖ ^ 2))) := by
    intro j _
    have hleak := norm_wdft_periodic_half_le hN (p := fun n => (p n : ℂ))
      (fun n => by simp only [hp]) c.w R.M j
    simp only [Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast] at hleak
    exact prob_norm_wdft_add_gt_le hv hind hlaw c.w _ (fun n => (p n : ℂ)) hleak hΛ
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring_nf
  rfl

/-- **Detection on any window, against leakage and noise.** Record `p + q + e`, `p` any
`N`-periodic content, `q` any further content with `|W_j(q)| ≥ a + V(w) Σ_{n<N} |p_n|` at a tested
bin `j` and `a > Λ`: `P(halfLine fails) ≤ 2 e^{−(a − Λ)²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem halfLine_detect_window (c : Settings) (R : Record)
    (hN : R.N ≠ 0) {p q : ℤ → ℝ} (hp : ∀ n : ℤ, p (n + R.N) = p n) {e : ℤ → S → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P) {j : ℕ} (hj : j ∈ c.J) {a : ℝ}
    (hq : a + winVar c.w R.M * ∑ n ∈ Finset.range R.N, |p n| ≤
      ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (q n : ℂ)) 0‖) (ha : c.Λ < a) :
    P.real {ω | halfLine c { R with y := fun n => (p n + q n) + e n ω } = false} ≤
      2 * Real.exp (-((a - c.Λ) ^ 2 / (4 * v * ∑ k ∈ Finset.range R.M, ‖c.w k‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hleak := norm_wdft_periodic_half_le hN (p := fun n => (p n : ℂ))
    (fun n => by simp only [hp]) c.w R.M j
  simp only [Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast] at hleak
  have hx : a ≤ ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N)
      (fun n => ((p n + q n : ℝ) : ℂ)) 0‖ := by
    have hsplit : wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => ((p n + q n : ℝ) : ℂ)) 0 =
        wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (p n : ℂ)) 0 +
          wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (q n : ℂ)) 0 := by
      rw [← wdft_add]; simp only [Complex.ofReal_add]
    rw [hsplit]
    have := norm_sub_le (wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (p n : ℂ)) 0 +
      wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (q n : ℂ)) 0)
      (wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (p n : ℂ)) 0)
    rw [add_sub_cancel_left] at this
    linarith
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    (prob_norm_wdft_add_le_le hv hind hlaw c.w ((2 * j + 1) * Real.pi / R.N)
      (fun n => ((p n + q n : ℝ) : ℂ)) hx ha)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← Bool.not_eq_true, halfLine_eq_true_iff] at hω
  push Not at hω
  have := hω j hj
  rwa [halfStat_add_eq] at this

/-- **Half-line stage under noise on any window.** Any window and length, i.i.d. `N(0, v)` noise
on the window; if every tested statistic of the clean record is farther than `η ≥ 0` from `Λ`,
`P(halfLine(y + e) ≠ halfLine(y)) ≤ 2|J| e^{−η²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem halfLine_noise_window (c : Settings) (R : Record)
    {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P) {η : ℝ} (hη : 0 ≤ η)
    (hm : ∀ j ∈ c.J, η < |halfStat c R j - c.Λ|) :
    P.real {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} ≤
      2 * c.J.card * Real.exp (-(η ^ 2 / (4 * v * ∑ k ∈ Finset.range R.M, ‖c.w k‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsub : {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} ⊆
      ⋃ j ∈ c.J, {ω | η < ‖wdft c.w R.M ((2 * j + 1) * Real.pi / R.N)
        (fun n => (e n ω : ℂ)) 0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    by_contra hno
    push Not at hno
    apply hω
    have hj : ∀ j ∈ c.J, (c.Λ < halfStat c { R with y := fun n => R.y n + e n ω } j ↔
        c.Λ < halfStat c R j) := by
      intro j hj
      have h1 : |halfStat c { R with y := fun n => R.y n + e n ω } j - halfStat c R j| ≤ η := by
        rw [halfStat_add_eq, halfStat]
        have hs : wdft c.w R.M ((2 * j + 1) * Real.pi / R.N)
            (fun n => (R.y n : ℂ) + (e n ω : ℂ)) 0 =
            wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ)) 0 +
              wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (e n ω : ℂ)) 0 := wdft_add ..
        rw [hs]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [add_sub_cancel_left]
        exact hno j hj
      have h1' := abs_le.1 h1
      have h3 := hm j hj
      rcases lt_or_ge c.Λ (halfStat c R j) with h | h
      · rw [abs_of_pos (by linarith)] at h3
        exact ⟨fun _ => h, fun _ => by linarith⟩
      · rw [abs_of_nonpos (by linarith)] at h3
        exact ⟨fun h' => by linarith, fun h' => absurd h' (not_lt.2 h)⟩
    have hiff : (∃ j ∈ c.J, c.Λ < halfStat c { R with y := fun n => R.y n + e n ω } j) ↔
        ∃ j ∈ c.J, c.Λ < halfStat c R j :=
      ⟨fun ⟨j, hj', h⟩ => ⟨j, hj', (hj j hj').1 h⟩, fun ⟨j, hj', h⟩ => ⟨j, hj', (hj j hj').2 h⟩⟩
    simp only [halfLine, hiff]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => prob_norm_wdft_gt_le hv hind hlaw c.w _ hη).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring_nf
  rfl

/-- **Noise bound for the record classifier on any window.** As `classifyRecord_noise`, with any
window `w` and length `M` for the half-line stage:
`P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤ 3 e^{−η_s²/(2v)} + 2|J| e^{−η_h²/(4v‖w‖²)}`. -/
@[tmio T, powerlib_foundation] theorem classifyRecord_noise_window (c : Settings) (R : Record)
    {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ n : ℤ, HasLaw (e n) (gaussianReal 0 v) P) {Y ηs ηh : ℝ} (hηs : 0 ≤ ηs)
    (hηh : 0 ≤ ηh) (hY₀ : |R.y (c.k * R.N)| ≤ Y) (hY₁ : |R.y ((c.k + 1) * R.N)| ≤ Y)
    (hY₂ : |R.y ((c.k + 2) * R.N)| ≤ Y)
    (hms : 2 * Y * ηs + ηs ^ 2 < strobeSlack c.τ (R.y (c.k * R.N)) (R.y ((c.k + 1) * R.N))
      (R.y ((c.k + 2) * R.N)))
    (hmh : strobe c R = .parametric → ∀ j ∈ c.J, ηh < |halfStat c R j - c.Λ|) :
    P.real {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠ classifyRecord c R} ≤
      3 * Real.exp (-(ηs ^ 2 / (2 * v))) + 2 * c.J.card *
        Real.exp (-(ηh ^ 2 / (4 * v * ∑ k ∈ Finset.range R.M, ‖c.w k‖ ^ 2))) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hS := strobe_noise c R hv hlaw hηs hY₀ hY₁ hY₂ hms
  have hpos : 0 ≤ 2 * (c.J.card : ℝ) *
      Real.exp (-(ηh ^ 2 / (4 * v * ∑ k ∈ Finset.range R.M, ‖c.w k‖ ^ 2))) := by positivity
  have hstage : ∀ {R' : Record}, R'.N = R.N → R'.M = R.M → R'.slope = R.slope →
      R'.Ωh = R.Ωh → R'.ν₁ = R.ν₁ → R'.ν₂ = R.ν₂ → strobe c R' = strobe c R →
      (strobe c R = .parametric → halfLine c R' = halfLine c R) →
      classifyRecord c R' = classifyRecord c R := by
    intro R' _ _ _ hΩ h1 h2 hs hh
    have hl : lock c R' = lock c R := by unfold lock; rw [hΩ, h1]
    have hp : pairTest c R' = pairTest c R := by simp only [pairTest, hΩ, h1, h2]
    unfold classifyRecord
    rw [hs, hl, hp]
    by_cases h : strobe c R = .parametric
    · rw [hh h]
    · simp only [h, ↓reduceIte]
  by_cases hpar : strobe c R = .parametric
  · have hH := halfLine_noise_window c R hv hind (fun j => hlaw j) hηh (hmh hpar)
    have hsub : {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠
        classifyRecord c R} ⊆
        {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R} ∪
          {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hω (hstage rfl rfl rfl rfl rfl rfl hc.1 (fun _ => hc.2))
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  · have hsub : {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠
        classifyRecord c R} ⊆
        {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_not] at hc
      exact hω (hstage rfl rfl rfl rfl rfl rfl hc (fun h => absurd h hpar))
    exact (measureReal_mono hsub).trans (by linarith)

end powerlib.ParametricResonance.RecordClassifier
