import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.RecordClassifier
import theorem.Stochastic.CFARDetection

/-! # Noise robustness of the record classifier

`RecordClassifier.classifyRecord` is sound and complete on exact records; under white Gaussian
noise only the false alarm and the detection probability of its half-line stage were bounded
(`halfLine_falseAlarm`, `halfLine_detect`). This module bounds the probability that measurement
noise on the samples changes the verdict of a stage, and of the whole procedure, for an ARBITRARY
clean record decided with margin:
* the stroboscopic stage (`Ringdown.classifyStrobe`) keeps its verdict under every perturbation
  of the three samples below an explicit level `η` (`2Yη + η² < strobeSlack`, `Y` a bound of the
  clean samples): a deterministic margin lemma; with Gaussian sample noise the change has
  probability at most `3 e^{−η²/(2v)}`;
* the half-line stage changes only if the noise DFT at a tested bin exceeds the distance of the
  clean statistic to the threshold; with the exact false-alarm law of the noise-only test this
  has probability at most `|J| e^{−Mη²/v}`;
* the procedure: union bound over the stages that read the samples.

Model boundary.
* Record `y + e`: `e_n ~ N(0, v)`, `v ≠ 0`, for every `n` (the three stroboscopic samples need no
  independence), i.i.d. on the window `0, …, M − 1`; aligned rectangular window `w = 1/M`,
  `M = 2LN`, tested bins `2j + 1 < N` (the setting of `halfLine_falseAlarm`). The clean record is
  arbitrary (any deterministic `y : ℤ → ℝ`); the bounds are nontrivial when it is decided with
  margin.
* Unmodelled readings: the TR-110 slope `R.slope`, the pump estimate `R.Ωh` and the line
  frequencies `R.ν₁`, `R.ν₂` are fields of `Record` delivered by estimators that the library does
  not model; the noisy record keeps the clean readings, so the locking stage `lock`, the pair
  stage `pairTest` and the TR-110 verdict below "parametric" are unchanged by construction. Their
  sensitivity to noise (slope regression, frequency estimation) is not bounded here; readings
  computed from the samples by estimators (the sampled TR-110 slope, the recurrence frequency
  estimator, any reader with a deviation bound) are treated in
  `theorem/ParametricResonance/RecordReadingNoise.lean` (`classifyRecord_noise_readings`).
* Other windows: `theorem/ParametricResonance/HalfLineWindow.lean` (`classifyRecord_noise_window`,
  leakage of the forced content carried through the false alarm and detection bounds).
  Non-white or non-Gaussian noise is not treated here.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.2 (start-up slope
method), §3.4–§3.5 (spectral detection of oscillations in noisy measurements); ENTSO-E/WindEurope
Technical Group on Forced Oscillations, Report (2026) (detection of oscillations from noisy
records); S. M. Kay, "Fundamentals of Statistical Signal Processing, Vol. II" (1998) §7.6
(periodogram detection).

Results.
* `Ringdown.strobeSlack`, `Ringdown.classifyStrobe_add_eq` — the deterministic margin of the
  stroboscopic test: perturbations `|n_i| ≤ η` with `2Yη + η² < strobeSlack τ y₀ y₁ y₂` leave
  the verdict of `classifyStrobe` unchanged.
* `strobe_noise` — `P(strobe(y + e) ≠ strobe(y)) ≤ 3 e^{−η²/(2v)}` under that margin.
* `halfLine_noise` — `P(halfLine(y + e) ≠ halfLine(y)) ≤ |J| e^{−Mη²/v}` when every tested
  statistic of the clean record is farther than `η` from `Λ`.
* `classifyRecord_eq_of_stages` — equal stage verdicts give equal record verdicts;
  `classifyRecord_noise_of_halfLine` — `P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤
  3 e^{−η_s²/(2v)} + B` for any bound `B` of the half-line change, needed only when the clean
  stroboscopic verdict is "parametric".
* `classifyRecord_noise` — `P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤ 3 e^{−η_s²/(2v)} +
  |J| e^{−Mη_h²/v}`; the half-line margin is needed only when the clean stroboscopic verdict is
  "parametric".

Corrections.
* `RecordClassifier` (the natural, forced and combination verdicts are stated for exact records):
  every verdict of a record decided with margin survives white Gaussian sample noise with the
  probability above; the readings-based stages remain outside the noise model.
-/

noncomputable section

namespace powerlib.ParametricResonance.Ringdown

open powerlib.LTI.StartUp (classify)

/-- **Decision slack of the stroboscopic test.** For the test "`y₁ y₀ < 0` and
`|y₁² − y₀ y₂| ≤ τ y₁²`" of `classifyStrobe`: when it passes, the smaller of `−y₁ y₀` and
`(τ y₁² − |y₁² − y₀ y₂|)/(|τ| + 2)`; when it fails, the larger of `y₁ y₀` and
`(|y₁² − y₀ y₂| − τ y₁²)/(|τ| + 2)` (the maximum of the two expressions; positive iff the test
is decided with slack). -/
def strobeSlack (τ y₀ y₁ y₂ : ℝ) : ℝ :=
  max (min (-(y₁ * y₀)) ((τ * y₁ ^ 2 - |y₁ ^ 2 - y₀ * y₂|) / (|τ| + 2)))
    (max (y₁ * y₀) ((|y₁ ^ 2 - y₀ * y₂| - τ * y₁ ^ 2) / (|τ| + 2)))

/-- **Deterministic margin of the stroboscopic stage.** Clean samples `|y_i| ≤ Y`, perturbations
`|n_i| ≤ η`: if `2Yη + η² < strobeSlack τ y₀ y₁ y₂`, the verdict of `classifyStrobe` on the
perturbed samples equals the verdict on the clean ones (for every slope reading `S`). -/
@[tmio T, powerlib_foundation] theorem classifyStrobe_add_eq {τ y₀ y₁ y₂ n₀ n₁ n₂ Y η : ℝ}
    (hY₀ : |y₀| ≤ Y) (hY₁ : |y₁| ≤ Y) (hY₂ : |y₂| ≤ Y) (hn₀ : |n₀| ≤ η) (hn₁ : |n₁| ≤ η)
    (hn₂ : |n₂| ≤ η) (hm : 2 * Y * η + η ^ 2 < strobeSlack τ y₀ y₁ y₂) (ε S : ℝ) :
    classifyStrobe ε τ S (y₀ + n₀) (y₁ + n₁) (y₂ + n₂) = classifyStrobe ε τ S y₀ y₁ y₂ := by
  set D := 2 * Y * η + η ^ 2 with hD
  have abs_mul_le_of : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun ha hb => by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hY : 0 ≤ Y := (abs_nonneg _).trans hY₀
  have hη : 0 ≤ η := (abs_nonneg _).trans hn₀
  have hD0 : 0 ≤ D := by positivity
  have b10 := abs_le.1 (abs_mul_le_of hY₁ hn₀)
  have b01 := abs_le.1 (abs_mul_le_of hn₁ hY₀)
  have b11 := abs_le.1 (abs_mul_le_of hn₁ hY₁)
  have b02 := abs_le.1 (abs_mul_le_of hY₀ hn₂)
  have b20 := abs_le.1 (abs_mul_le_of hn₀ hY₂)
  have c10 := abs_le.1 (abs_mul_le_of hn₁ hn₀)
  have c11 := abs_le.1 (abs_mul_le_of hn₁ hn₁)
  have c02 := abs_le.1 (abs_mul_le_of hn₀ hn₂)
  -- the product `y₁ y₀`
  have hp : |(y₁ + n₁) * (y₀ + n₀) - y₁ * y₀| ≤ D := by
    rw [abs_le]; constructor <;> linarith
  -- the defect `y₁² − y₀ y₂`
  have hg : |((y₁ + n₁) ^ 2 - (y₀ + n₀) * (y₂ + n₂)) - (y₁ ^ 2 - y₀ * y₂)| ≤ 2 * D := by
    rw [abs_le]; constructor <;> linarith
  -- the scale `τ y₁²`
  have hs : |τ * (y₁ + n₁) ^ 2 - τ * y₁ ^ 2| ≤ |τ| * D := by
    have e : τ * (y₁ + n₁) ^ 2 - τ * y₁ ^ 2 = τ * (2 * (y₁ * n₁) + n₁ * n₁) := by ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    have b11' := abs_le.1 (abs_mul_le_of hY₁ hn₁)
    constructor <;> linarith
  have hga := abs_sub_abs_le_abs_sub ((y₁ + n₁) ^ 2 - (y₀ + n₀) * (y₂ + n₂)) (y₁ ^ 2 - y₀ * y₂)
  have hgb := abs_sub_abs_le_abs_sub (y₁ ^ 2 - y₀ * y₂) ((y₁ + n₁) ^ 2 - (y₀ + n₀) * (y₂ + n₂))
  rw [abs_sub_comm (y₁ ^ 2 - y₀ * y₂) ((y₁ + n₁) ^ 2 - (y₀ + n₀) * (y₂ + n₂))] at hgb
  have hpa := (abs_le.1 hp)
  have hsa := (abs_le.1 hs)
  have hτ2 : 0 < |τ| + 2 := by positivity
  have hiff : ((y₁ + n₁) * (y₀ + n₀) < 0 ∧
      |(y₁ + n₁) ^ 2 - (y₀ + n₀) * (y₂ + n₂)| ≤ τ * (y₁ + n₁) ^ 2) ↔
      (y₁ * y₀ < 0 ∧ |y₁ ^ 2 - y₀ * y₂| ≤ τ * y₁ ^ 2) := by
    unfold strobeSlack at hm
    rcases lt_max_iff.1 hm with h | h
    · obtain ⟨h1, h2⟩ := lt_min_iff.1 h
      rw [lt_div_iff₀ hτ2] at h2
      have : |τ| * D + 2 * D = D * (|τ| + 2) := by ring
      exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩
    · rcases lt_max_iff.1 h with h1 | h2
      · exact ⟨fun h' => absurd h'.1 (by linarith), fun h' => absurd h'.1 (by linarith)⟩
      · rw [lt_div_iff₀ hτ2] at h2
        have : |τ| * D + 2 * D = D * (|τ| + 2) := by ring
        exact ⟨fun h' => absurd h'.2 (by linarith), fun h' => absurd h'.2 (by linarith)⟩
  unfold classifyStrobe
  simp only [hiff]

end powerlib.ParametricResonance.Ringdown

namespace powerlib.ParametricResonance.RecordClassifier

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal
open powerlib.Signal.CrossSpectrum (wdft wdft_add)
open powerlib.ParametricResonance.Ringdown (strobeSlack classifyStrobe_add_eq)
open powerlib.Stochastic.LineDetection (prob_abs_gt_le)

variable {S : Type*} {mS : MeasurableSpace S} {P : Measure S}

/-- **Stroboscopic stage under Gaussian noise.** Record samples `y_n + e_n` with every
`e_n ~ N(0, v)` (no independence needed); clean stroboscopic samples bounded by `Y`; `η ≥ 0` with
`2Yη + η² < strobeSlack τ y_{kN} y_{(k+1)N} y_{(k+2)N}`: the stage verdict differs from the
clean one with probability at most `3 e^{−η²/(2v)}`. -/
@[tmio T, powerlib_foundation] theorem strobe_noise (c : Settings) (R : Record)
    {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hlaw : ∀ n : ℤ, HasLaw (e n) (gaussianReal 0 v) P)
    {Y η : ℝ} (hη : 0 ≤ η) (hY₀ : |R.y (c.k * R.N)| ≤ Y) (hY₁ : |R.y ((c.k + 1) * R.N)| ≤ Y)
    (hY₂ : |R.y ((c.k + 2) * R.N)| ≤ Y)
    (hm : 2 * Y * η + η ^ 2 < strobeSlack c.τ (R.y (c.k * R.N)) (R.y ((c.k + 1) * R.N))
      (R.y ((c.k + 2) * R.N))) :
    P.real {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R} ≤
      3 * Real.exp (-(η ^ 2 / (2 * v))) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  set i₀ : ℤ := c.k * R.N
  set i₁ : ℤ := (c.k + 1) * R.N
  set i₂ : ℤ := (c.k + 2) * R.N
  have hsub : {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R} ⊆
      ({ω | η < |e i₀ ω|} ∪ {ω | η < |e i₁ ω|}) ∪ {ω | η < |e i₂ ω|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    exact hω (classifyStrobe_add_eq hY₀ hY₁ hY₂ hc.1.1 hc.1.2 hc.2 hm c.ε R.slope)
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have h₀ := prob_abs_gt_le hv (hlaw i₀) hη
  have h₁ := prob_abs_gt_le hv (hlaw i₁) hη
  have h₂ := prob_abs_gt_le hv (hlaw i₂) hη
  have := measureReal_union_le (μ := P) {ω | η < |e i₀ ω|} {ω | η < |e i₁ ω|}
  linarith

/-- The half-integer statistic moves by at most the statistic of the perturbation:
`| |W(y + e)| − |W(y)| | ≤ |W(e)|`. -/
@[tmio T, powerlib_foundation] private theorem abs_halfStat_add_sub_le (c : Settings) (R : Record)
    (e : ℤ → ℝ) (j : ℕ) :
    |halfStat c { R with y := fun n => R.y n + e n } j - halfStat c R j| ≤
      halfStat c { R with y := fun n => (fun _ => (0 : ℝ)) n + e n } j := by
  simp only [halfStat]
  have h : wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => ((R.y n + e n : ℝ) : ℂ)) 0 =
      wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ)) 0 +
        wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => ((0 + e n : ℝ) : ℂ)) 0 := by
    rw [← wdft_add]
    congr 1
    funext n
    push_cast
    ring
  rw [h]
  simpa using abs_norm_sub_norm_le
    (wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ)) 0 +
      wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => ((0 + e n : ℝ) : ℂ)) 0)
    (wdft c.w R.M ((2 * j + 1) * Real.pi / R.N) (fun n => (R.y n : ℂ)) 0)

/-- **Half-line stage under white Gaussian noise, any clean record.** Aligned rectangular window
`M = 2LN`, tested bins `2j + 1 < N`, i.i.d. `N(0, v)` noise on the window; if every tested
statistic of the clean record is farther than `η ≥ 0` from the threshold,
`|halfStat_j(y) − Λ| > η`, the noisy verdict differs from the clean one with probability at most
`|J| e^{−Mη²/v}`. -/
@[tmio T, powerlib_foundation] theorem halfLine_noise (c : Settings) (R : Record) {L : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJN : ∀ j ∈ c.J, 2 * j + 1 < R.N) {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ j : Fin R.M, HasLaw (e j) (gaussianReal 0 v) P) {η : ℝ} (hη : 0 ≤ η)
    (hm : ∀ j ∈ c.J, η < |halfStat c R j - c.Λ|) :
    P.real {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} ≤
      c.J.card * Real.exp (-(R.M * η ^ 2 / v)) := by
  rcases c.J.eq_empty_or_nonempty with hJ | hJ
  · have h0 : ∀ R' : Record, halfLine c R' = false := by
      intro R'
      rw [← Bool.not_eq_true, halfLine_eq_true_iff]
      simp [hJ]
    simp only [h0, ne_eq, not_true_eq_false, Set.ofPred_false, measureReal_empty]
    positivity
  obtain ⟨j₀, hj₀⟩ := hJ
  have hN : 0 < R.N := by have := hJN j₀ hj₀; omega
  have hM0 : 0 < R.M := by rw [hM]; positivity
  have : IsProbabilityMeasure P := (hlaw ⟨0, hM0⟩).isProbabilityMeasure
  set c' : Settings := { c with Λ := η }
  have hsub : {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} ⊆
      {ω | halfLine c' { R with y := fun n => (fun _ => (0 : ℝ)) n + e n ω } = true} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [halfLine_eq_true_iff]
    by_contra hno
    push Not at hno
    apply hω
    have hj : ∀ j ∈ c.J, (c.Λ < halfStat c { R with y := fun n => R.y n + e n ω } j ↔
        c.Λ < halfStat c R j) := by
      intro j hj
      have h1 := abs_le.1 (abs_halfStat_add_sub_le c R (fun n => e n ω) j)
      have h2 : halfStat c { R with y := fun n => (fun _ => (0 : ℝ)) n + e n ω } j ≤ η :=
        hno j hj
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
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hΛ : c'.Λ = √((R.M * η ^ 2 / v) * v / R.M) := by
    have hM' : (R.M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
    rw [show (R.M * η ^ 2 / v) * v / R.M = η ^ 2 by field_simp, Real.sqrt_sq hη]
  have hfa := (halfLine_falseAlarm c' R hM hL hw ⟨j₀, hj₀⟩ hJN (p := fun _ => (0 : ℝ))
    (fun _ => rfl) hv hind hlaw (by positivity) hΛ).2
  exact (measureReal_mono hsub).trans hfa

/-- Two records with the same stage verdicts (the half-line verdict only where the stroboscopic
stage says "parametric") receive the same verdict. -/
@[tmio T, powerlib_foundation] theorem classifyRecord_eq_of_stages {c : Settings}
    {R R' : Record} (hs : strobe c R' = strobe c R)
    (hh : strobe c R = .parametric → halfLine c R' = halfLine c R) (hl : lock c R' = lock c R)
    (hp : pairTest c R' = pairTest c R) : classifyRecord c R' = classifyRecord c R := by
  unfold classifyRecord
  rw [hs, hl, hp]
  by_cases h : strobe c R = .parametric
  · rw [hh h]
  · simp only [h, ↓reduceIte]

/-- **Noise bound for the record classifier, any half-line bound.** Record `y + e`,
`e_n ~ N(0, v)` for every `n`; the readings (TR-110 slope, `Ω̂`, `ν̂₁`, `ν̂₂`) are those of the
clean record. If the clean stroboscopic samples are bounded by `Y` and decided with margin,
`2Yη_s + η_s² < strobeSlack`, and, when the clean stroboscopic verdict is "parametric", the
half-line verdict changes with probability at most `B ≥ 0`, then
`P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤ 3 e^{−η_s²/(2v)} + B`
(`strobe_noise`, `classifyRecord_eq_of_stages`). -/
@[tmio T, powerlib_foundation] theorem classifyRecord_noise_of_halfLine (c : Settings)
    (R : Record) {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hlaw : ∀ n : ℤ, HasLaw (e n) (gaussianReal 0 v) P) {Y ηs B : ℝ} (hηs : 0 ≤ ηs) (hB : 0 ≤ B)
    (hY₀ : |R.y (c.k * R.N)| ≤ Y) (hY₁ : |R.y ((c.k + 1) * R.N)| ≤ Y)
    (hY₂ : |R.y ((c.k + 2) * R.N)| ≤ Y)
    (hms : 2 * Y * ηs + ηs ^ 2 < strobeSlack c.τ (R.y (c.k * R.N)) (R.y ((c.k + 1) * R.N))
      (R.y ((c.k + 2) * R.N)))
    (hH : strobe c R = .parametric →
      P.real {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} ≤ B) :
    P.real {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠ classifyRecord c R} ≤
      3 * Real.exp (-(ηs ^ 2 / (2 * v))) + B := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hS := strobe_noise c R hv hlaw hηs hY₀ hY₁ hY₂ hms
  by_cases hpar : strobe c R = .parametric
  · have hH := hH hpar
    have hsub : {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠
        classifyRecord c R} ⊆
        {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R} ∪
          {ω | halfLine c { R with y := fun n => R.y n + e n ω } ≠ halfLine c R} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hω (classifyRecord_eq_of_stages hc.1 (fun _ => hc.2) rfl rfl)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  · have hsub : {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠
        classifyRecord c R} ⊆
        {ω | strobe c { R with y := fun n => R.y n + e n ω } ≠ strobe c R} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_not] at hc
      exact hω (classifyRecord_eq_of_stages hc (fun h => absurd h hpar) rfl rfl)
    exact (measureReal_mono hsub).trans (by linarith)

/-- **Noise bound for the record classifier.** Record `y + e`, `e_n ~ N(0, v)` for every `n`,
independent on the window (aligned rectangular window `M = 2LN`, tested bins `2j + 1 < N`); the
readings (TR-110 slope, `Ω̂`, `ν̂₁`, `ν̂₂`) are those of the clean record. If the clean
stroboscopic samples are bounded by `Y` and decided with margin, `2Yη_s + η_s² < strobeSlack`,
and, when the clean stroboscopic verdict is "parametric", every tested half-integer statistic is
farther than `η_h` from `Λ`, then
`P(classifyRecord(y + e) ≠ classifyRecord(y)) ≤ 3 e^{−η_s²/(2v)} + |J| e^{−Mη_h²/v}`
(`classifyRecord_noise_of_halfLine` with `halfLine_noise`). -/
@[tmio T, powerlib_foundation] theorem classifyRecord_noise (c : Settings) (R : Record) {L : ℕ}
    (hM : R.M = 2 * L * R.N) (hL : 0 < L) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJN : ∀ j ∈ c.J, 2 * j + 1 < R.N) {e : ℤ → S → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun (fun j : Fin R.M => e j) P)
    (hlaw : ∀ n : ℤ, HasLaw (e n) (gaussianReal 0 v) P) {Y ηs ηh : ℝ} (hηs : 0 ≤ ηs)
    (hηh : 0 ≤ ηh) (hY₀ : |R.y (c.k * R.N)| ≤ Y) (hY₁ : |R.y ((c.k + 1) * R.N)| ≤ Y)
    (hY₂ : |R.y ((c.k + 2) * R.N)| ≤ Y)
    (hms : 2 * Y * ηs + ηs ^ 2 < strobeSlack c.τ (R.y (c.k * R.N)) (R.y ((c.k + 1) * R.N))
      (R.y ((c.k + 2) * R.N)))
    (hmh : strobe c R = .parametric → ∀ j ∈ c.J, ηh < |halfStat c R j - c.Λ|) :
    P.real {ω | classifyRecord c { R with y := fun n => R.y n + e n ω } ≠ classifyRecord c R} ≤
    3 * Real.exp (-(ηs ^ 2 / (2 * v))) + c.J.card * Real.exp (-(R.M * ηh ^ 2 / v)) :=
  classifyRecord_noise_of_halfLine c R hv hlaw hηs (by positivity) hY₀ hY₁ hY₂ hms fun hpar =>
    halfLine_noise c R hM hL hw hJN hv hind (fun j => hlaw j) hηh (hmh hpar)

end powerlib.ParametricResonance.RecordClassifier
