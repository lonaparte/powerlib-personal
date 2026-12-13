import theorem.Signal.Prony

/-! # The ratio estimator of a dominant mode, with bounded measurement errors

A record `y_k` that is a dominant geometric term `a μᵏ` plus a remainder of size at most `B ρᵏ`,
`ρ < |μ|` — the stroboscopic samples of a free solution whose dominant multiplier is `μ`, every
other multiplier of modulus at most `ρ` — determines `μ` by the ratio of successive samples:
`|y_{k+1}/y_k − μ| ≤ C (ρ/|μ|)ᵏ` with the explicit constant `C = 2B(ρ + |μ|)/|a|`, from the
explicit index on which `2B(ρ/|μ|)ᵏ ≤ |a|`. For a real record and a real `μ` the sign of
`y_{k+1} y_k` is the sign of `μ` from the index on which the remainder is below the dominant
term, so a negative dominant mode is exactly an eventually alternating record. With measured
values `y_k + e_k`, `|e_k| ≤ η`, the same statements hold with the remainder `B ρᵏ + η`: the
ratio error gains the term `2(1 + |μ|)η/(|a||μ|ᵏ)`, which decays for a growing mode and grows for a
decaying one. The relative defect `|y_{k+1}² − y_k y_{k+2}|/y_{k+1}²` (the relative change of the
ratio over one step) is at most `20x` when every sample is within `x ≤ ½` of the dominant term
relative to it: a record dominated by one real mode is locally geometric.

Scope.
* Arbitrary complex (ratio) or real (sign, defect) sequences `y : ℕ → ℂ` / `u : ℕ → ℝ` with the
  stated domination hypotheses; exponential sums `expSum a μ` (`theorem/Signal/Prony.lean`) with
  one mode of strictly largest modulus are an instance (`expSum_sub_dominant`).
* Measurement errors are deterministic and bounded, `|e_k| ≤ η`; no probabilistic model (the
  stochastic chain is treated elsewhere). No model family.

Source: the power method for a dominant eigenvalue (R. von Mises, H. Pollaczek-Geiringer,
"Praktische Verfahren der Gleichungsauflösung", ZAMM 9 (1929)); IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §3.2–§3.3 (growth of a start-up from successive periods,
mode estimation from ringdowns).

Results.
* `expSum_sub_dominant` — `|Σ_i a_i μ_iᵏ − a_{i₀} μ_{i₀}ᵏ| ≤ (Σ_{i≠i₀} |a_i|) ρᵏ` when every
  other mode has `|μ_i| ≤ ρ`.
* `ratio_error_noisy` — with errors `|e_k| ≤ η` and `2(Bρᵏ + η) ≤ |a||μ|ᵏ`: the measured sample is
  nonzero and `|ỹ_{k+1}/ỹ_k − μ| ≤ 2(B(ρ + |μ|)ρᵏ + (1 + |μ|)η)/(|a||μ|ᵏ)`.
* `ratio_error`, `tendsto_ratio` — noiseless: `|y_{k+1}/y_k − μ| ≤ (2B(ρ + |μ|)/|a|)(ρ/|μ|)ᵏ` once
  `2B(ρ/|μ|)ᵏ ≤ |a|`; `y_{k+1}/y_k → μ` for `ρ < |μ|`.
* `real_dominant` — a real record dominated by a real mode has a real amplitude.
* `sign_ratio`, `sign_noisy`, `eventually_alternating_iff` — real record: if two successive samples
  lie within the dominant term's modulus of it, `y_{k+1} y_k < 0 ↔ μ < 0` and `> 0 ↔ μ > 0`; with
  errors, under `Bρʲ + η < |a||μ|ʲ` for `j = k, k + 1`; noiseless, the record is eventually
  alternating exactly when `μ < 0`.
* `geomDefect_le` — `|y_{k+1}² − y_k y_{k+2}| ≤ 20x y_{k+1}²` when `|y_j − aμʲ| ≤ x|a||μ|ʲ`,
  `j = k, k + 1, k + 2`, `x ≤ ½`.
-/

noncomputable section
namespace powerlib.Signal.DominantRatio
open Filter Topology Finset
open powerlib.Signal.Prony (expSum)

/-- **An exponential sum with one dominant mode.** If every mode but `i₀` has modulus at most
`ρ`, the sum differs from its dominant term by at most `(Σ_{i≠i₀} |a_i|) ρᵏ`. -/
@[tmio T, powerlib_foundation] theorem expSum_sub_dominant {n : ℕ} {a μ : Fin n → ℂ}
    {i₀ : Fin n} {ρ : ℝ} (hμ : ∀ i ≠ i₀, ‖μ i‖ ≤ ρ) (k : ℕ) :
    ‖expSum a μ k - a i₀ * μ i₀ ^ k‖ ≤ (∑ i ∈ univ.erase i₀, ‖a i‖) * ρ ^ k := by
  rw [expSum, ← add_sum_erase _ _ (mem_univ i₀), add_sub_cancel_left, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hμ i (ne_of_mem_erase hi)) k) (norm_nonneg _)

/-! ## The ratio estimator -/

/-- **The ratio estimator under bounded measurement errors.** If `|y_j − aμʲ| ≤ Bρʲ` and the
errors satisfy `|e_j| ≤ η`, then at every index with `2(Bρᵏ + η) ≤ |a||μ|ᵏ` the measured sample
`ỹ_k = y_k + e_k` is nonzero and
`|ỹ_{k+1}/ỹ_k − μ| ≤ 2(B(ρ + |μ|)ρᵏ + (1 + |μ|)η)/(|a||μ|ᵏ)`. -/
@[tmio T, powerlib_foundation] theorem ratio_error_noisy {y e : ℕ → ℂ} {a μ : ℂ} {B ρ η : ℝ}
    (hy : ∀ k, ‖y k - a * μ ^ k‖ ≤ B * ρ ^ k) (he : ∀ k, ‖e k‖ ≤ η) (ha : a ≠ 0) (hμ : μ ≠ 0)
    {k : ℕ} (hk : 2 * (B * ρ ^ k + η) ≤ ‖a‖ * ‖μ‖ ^ k) :
    y k + e k ≠ 0 ∧ ‖(y (k + 1) + e (k + 1)) / (y k + e k) - μ‖ ≤
      2 * (B * (ρ + ‖μ‖) * ρ ^ k + (1 + ‖μ‖) * η) / (‖a‖ * ‖μ‖ ^ k) := by
  have hL : 0 < ‖a‖ * ‖μ‖ ^ k := mul_pos (norm_pos_iff.mpr ha) (pow_pos (norm_pos_iff.mpr hμ) k)
  -- the measured sample is at least half the dominant term
  have hlow : ‖a‖ * ‖μ‖ ^ k / 2 ≤ ‖y k + e k‖ := by
    have h1 : ‖a * μ ^ k‖ ≤ ‖y k + e k‖ + ‖y k - a * μ ^ k‖ + ‖e k‖ := by
      calc ‖a * μ ^ k‖ = ‖(y k + e k) - (y k - a * μ ^ k) - e k‖ := by congr 1; ring
        _ ≤ ‖(y k + e k) - (y k - a * μ ^ k)‖ + ‖e k‖ := norm_sub_le _ _
        _ ≤ ‖y k + e k‖ + ‖y k - a * μ ^ k‖ + ‖e k‖ := by
          gcongr; exact norm_sub_le _ _
    rw [norm_mul, norm_pow] at h1
    linarith [hy k, he k]
  have hne : y k + e k ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlow
    linarith
  refine ⟨hne, ?_⟩
  -- the prediction error of one step
  have hnum : ‖(y (k + 1) + e (k + 1)) - μ * (y k + e k)‖ ≤
      B * (ρ + ‖μ‖) * ρ ^ k + (1 + ‖μ‖) * η := by
    have hid : (y (k + 1) + e (k + 1)) - μ * (y k + e k) =
        (y (k + 1) - a * μ ^ (k + 1)) - μ * (y k - a * μ ^ k) + (e (k + 1) - μ * e k) := by
      ring
    rw [hid]
    calc _ ≤ ‖(y (k + 1) - a * μ ^ (k + 1)) - μ * (y k - a * μ ^ k)‖ +
          ‖e (k + 1) - μ * e k‖ := norm_add_le _ _
      _ ≤ (‖y (k + 1) - a * μ ^ (k + 1)‖ + ‖μ‖ * ‖y k - a * μ ^ k‖) +
          (‖e (k + 1)‖ + ‖μ‖ * ‖e k‖) := by
        gcongr
        · exact (norm_sub_le _ _).trans (by rw [norm_mul])
        · exact (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ (B * ρ ^ (k + 1) + ‖μ‖ * (B * ρ ^ k)) + (η + ‖μ‖ * η) := by
        gcongr
        · exact hy (k + 1)
        · exact hy k
        · exact he (k + 1)
        · exact he k
      _ = B * (ρ + ‖μ‖) * ρ ^ k + (1 + ‖μ‖) * η := by ring
  have hpos : 0 < ‖y k + e k‖ := norm_pos_iff.mpr hne
  rw [show (y (k + 1) + e (k + 1)) / (y k + e k) - μ =
      ((y (k + 1) + e (k + 1)) - μ * (y k + e k)) / (y k + e k) by field_simp, norm_div,
    div_le_div_iff₀ hpos hL]
  have hN0 : 0 ≤ ‖(y (k + 1) + e (k + 1)) - μ * (y k + e k)‖ := norm_nonneg _
  nlinarith

/-- **The ratio estimator of a dominant mode.** If `|y_j − aμʲ| ≤ Bρʲ` (`a, μ ≠ 0`), then at every
index with `2B(ρ/|μ|)ᵏ ≤ |a|` the sample `y_k` is nonzero and
`|y_{k+1}/y_k − μ| ≤ (2B(ρ + |μ|)/|a|) (ρ/|μ|)ᵏ`. -/
@[tmio T, powerlib_foundation] theorem ratio_error {y : ℕ → ℂ} {a μ : ℂ} {B ρ : ℝ}
    (hy : ∀ k, ‖y k - a * μ ^ k‖ ≤ B * ρ ^ k) (ha : a ≠ 0) (hμ : μ ≠ 0) {k : ℕ}
    (hk : 2 * B * (ρ / ‖μ‖) ^ k ≤ ‖a‖) :
    y k ≠ 0 ∧ ‖y (k + 1) / y k - μ‖ ≤ 2 * B * (ρ + ‖μ‖) / ‖a‖ * (ρ / ‖μ‖) ^ k := by
  have hμk : 0 < ‖μ‖ ^ k := pow_pos (norm_pos_iff.mpr hμ) k
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hk' : 2 * (B * ρ ^ k + 0) ≤ ‖a‖ * ‖μ‖ ^ k := by
    have := mul_le_mul_of_nonneg_right hk hμk.le
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ hμk.ne'] at this
    linarith
  have h := ratio_error_noisy (e := fun _ => 0) (η := 0) hy (fun _ => by simp) ha hμ hk'
  simp only [add_zero, mul_zero] at h
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [div_pow]
  field_simp

/-- The ratio estimator converges to the dominant mode: `y_{k+1}/y_k → μ` when `ρ < |μ|`. -/
@[tmio T, powerlib_foundation] theorem tendsto_ratio {y : ℕ → ℂ} {a μ : ℂ} {B ρ : ℝ}
    (hy : ∀ k, ‖y k - a * μ ^ k‖ ≤ B * ρ ^ k) (ha : a ≠ 0) (hρ : 0 ≤ ρ) (hρμ : ρ < ‖μ‖) :
    Tendsto (fun k => y (k + 1) / y k) atTop (𝓝 μ) := by
  have hμ0 : 0 < ‖μ‖ := hρ.trans_lt hρμ
  have hμ : μ ≠ 0 := norm_pos_iff.mp hμ0
  have hq : Tendsto (fun k : ℕ => (ρ / ‖μ‖) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hμ0.le) ((div_lt_one hμ0).mpr hρμ)
  have hev : ∀ᶠ k in atTop, 2 * B * (ρ / ‖μ‖) ^ k ≤ ‖a‖ := by
    have h2 : Tendsto (fun k : ℕ => 2 * B * (ρ / ‖μ‖) ^ k) atTop (𝓝 0) := by
      simpa using hq.const_mul (2 * B)
    exact h2.eventually (ge_mem_nhds (norm_pos_iff.mpr ha))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hq.const_mul (2 * B * (ρ + ‖μ‖) / ‖a‖))
  filter_upwards [hev] with k hk
  exact (ratio_error hy ha hμ hk).2

/-! ## The sign of the ratio for a real record -/

/-- A real number within `|c|` of `c` has the sign of `c`. -/
@[tmio T, powerlib_foundation] private theorem mul_pos_of_abs_sub_lt {x c : ℝ}
    (h : |x - c| < |c|) : 0 < x * c := by
  have h' := abs_lt.mp h
  have h2 : (x - c) ^ 2 < |c| ^ 2 := sq_lt_sq' h'.1 h'.2
  rw [sq_abs] at h2
  nlinarith [sq_nonneg x]

/-- **The sign of the stroboscopic ratio.** If two successive real samples lie within the
modulus of the dominant term of it, `|y_j − aμʲ| < |a||μ|ʲ` for `j = k, k + 1`, then
`y_{k+1} y_k < 0 ↔ μ < 0` and `0 < y_{k+1} y_k ↔ 0 < μ`. -/
@[tmio T, powerlib_foundation] theorem sign_ratio {u : ℕ → ℝ} {a μ : ℝ} {k : ℕ}
    (h0 : |u k - a * μ ^ k| < |a| * |μ| ^ k)
    (h1 : |u (k + 1) - a * μ ^ (k + 1)| < |a| * |μ| ^ (k + 1)) :
    (u (k + 1) * u k < 0 ↔ μ < 0) ∧ (0 < u (k + 1) * u k ↔ 0 < μ) := by
  have p0 : 0 < u k * (a * μ ^ k) :=
    mul_pos_of_abs_sub_lt (by rwa [abs_mul, abs_pow])
  have p1 : 0 < u (k + 1) * (a * μ ^ (k + 1)) :=
    mul_pos_of_abs_sub_lt (by rwa [abs_mul, abs_pow])
  have hprod : 0 < (u (k + 1) * u k) * ((a * μ ^ k) ^ 2 * μ) := by
    have := mul_pos p1 p0
    calc 0 < u (k + 1) * (a * μ ^ (k + 1)) * (u k * (a * μ ^ k)) := this
      _ = (u (k + 1) * u k) * ((a * μ ^ k) ^ 2 * μ) := by ring
  have hsq : 0 < (a * μ ^ k) ^ 2 := by
    have : a * μ ^ k ≠ 0 := by
      intro h
      rw [h, mul_zero] at p0
      exact lt_irrefl _ p0
    positivity
  have hμpos : 0 < (a * μ ^ k) ^ 2 * μ → 0 < μ := fun h => by
    by_contra hc
    push Not at hc
    nlinarith
  have hμneg : (a * μ ^ k) ^ 2 * μ < 0 → μ < 0 := fun h => by
    by_contra hc
    push Not at hc
    nlinarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · have hμ := hμpos hQ
    exact ⟨⟨fun h => absurd h (not_lt.mpr hP.le), fun h => absurd h (not_lt.mpr hμ.le)⟩,
      ⟨fun _ => hμ, fun _ => hP⟩⟩
  · have hμ := hμneg hQ
    exact ⟨⟨fun _ => hμ, fun _ => hP⟩,
      ⟨fun h => absurd h (not_lt.mpr hP.le), fun h => absurd h (not_lt.mpr hμ.le)⟩⟩

/-- **The sign test under bounded measurement errors.** If `|u_j − aμʲ| ≤ Bρʲ`, `|e_j| ≤ η` and
`Bρʲ + η < |a||μ|ʲ` for `j = k, k + 1`, the measured samples `ũ = u + e` satisfy
`ũ_{k+1} ũ_k < 0 ↔ μ < 0` and `0 < ũ_{k+1} ũ_k ↔ 0 < μ`. -/
@[tmio T, powerlib_foundation] theorem sign_noisy {u e : ℕ → ℝ} {a μ B ρ η : ℝ}
    (hu : ∀ k, |u k - a * μ ^ k| ≤ B * ρ ^ k) (he : ∀ k, |e k| ≤ η) {k : ℕ}
    (hk : B * ρ ^ k + η < |a| * |μ| ^ k)
    (hk1 : B * ρ ^ (k + 1) + η < |a| * |μ| ^ (k + 1)) :
    ((u (k + 1) + e (k + 1)) * (u k + e k) < 0 ↔ μ < 0) ∧
      (0 < (u (k + 1) + e (k + 1)) * (u k + e k) ↔ 0 < μ) := by
  have hj : ∀ j, |(u j + e j) - a * μ ^ j| ≤ B * ρ ^ j + η := fun j =>
    calc |(u j + e j) - a * μ ^ j| = |(u j - a * μ ^ j) + e j| := by ring_nf
      _ ≤ |u j - a * μ ^ j| + |e j| := abs_add_le _ _
      _ ≤ B * ρ ^ j + η := add_le_add (hu j) (he j)
  exact sign_ratio (u := fun j => u j + e j) ((hj k).trans_lt hk) ((hj (k + 1)).trans_lt hk1)

/-- **Alternation of the record and the sign of the dominant mode.** If `|u_k − aμᵏ| ≤ Bρᵏ` with
`a ≠ 0` and `0 ≤ ρ < |μ|`, the record eventually alternates in sign (`u_{k+1} u_k < 0` for all
large `k`) exactly when `μ < 0`. -/
@[tmio T, powerlib_foundation] theorem eventually_alternating_iff {u : ℕ → ℝ} {a μ B ρ : ℝ}
    (hu : ∀ k, |u k - a * μ ^ k| ≤ B * ρ ^ k) (ha : a ≠ 0) (hρ : 0 ≤ ρ) (hρμ : ρ < |μ|) :
    (∀ᶠ k in atTop, u (k + 1) * u k < 0) ↔ μ < 0 := by
  have hμ0 : 0 < |μ| := hρ.trans_lt hρμ
  have hq : Tendsto (fun k : ℕ => B * (ρ / |μ|) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hμ0.le)
      ((div_lt_one hμ0).mpr hρμ)).const_mul B
  have hev : ∀ᶠ k in atTop, B * ρ ^ k < |a| * |μ| ^ k := by
    filter_upwards [hq.eventually (gt_mem_nhds (abs_pos.mpr ha))] with k hk
    have hμk : 0 < |μ| ^ k := pow_pos hμ0 k
    have := mul_lt_mul_of_pos_right hk hμk
    rwa [div_pow, mul_assoc, div_mul_cancel₀ _ hμk.ne'] at this
  have hsign : ∀ᶠ k in atTop, (u (k + 1) * u k < 0 ↔ μ < 0) := by
    filter_upwards [hev, (tendsto_add_atTop_nat 1).eventually hev] with k hk hk1
    have h := sign_noisy (e := fun _ => 0) (η := 0) (k := k) hu (fun _ => by simp)
      (by rwa [add_zero]) (by rwa [add_zero])
    simpa using h.1
  constructor
  · intro h
    obtain ⟨k, hk1, hk2⟩ := (h.and hsign).exists
    exact hk2.mp hk1
  · intro hμ
    filter_upwards [hsign] with k hk
    exact hk.mpr hμ

/-- **A real record with a real dominant mode has a real amplitude.** If a real record satisfies
`|u_k − aμᵏ| ≤ Bρᵏ` with a complex amplitude `a` and a real `μ`, `0 ≤ ρ < |μ|`, then `a` is real
and `|u_k − (Re a) μᵏ| ≤ Bρᵏ`. -/
@[tmio T, powerlib_foundation] theorem real_dominant {u : ℕ → ℝ} {a : ℂ} {μ B ρ : ℝ}
    (hu : ∀ k, ‖(u k : ℂ) - a * (μ : ℂ) ^ k‖ ≤ B * ρ ^ k) (hρ : 0 ≤ ρ) (hρμ : ρ < |μ|) :
    a.im = 0 ∧ ∀ k, |u k - a.re * μ ^ k| ≤ B * ρ ^ k := by
  have hμ0 : 0 < |μ| := hρ.trans_lt hρμ
  have him : ∀ k : ℕ, |a.im| * |μ| ^ k ≤ B * ρ ^ k := by
    intro k
    have h1 : ((u k : ℂ) - a * (μ : ℂ) ^ k).im = -(a.im * μ ^ k) := by
      rw [← Complex.ofReal_pow]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
      ring
    calc |a.im| * |μ| ^ k = |((u k : ℂ) - a * (μ : ℂ) ^ k).im| := by
          rw [h1, abs_neg, abs_mul, abs_pow]
      _ ≤ ‖(u k : ℂ) - a * (μ : ℂ) ^ k‖ := Complex.abs_im_le_norm _
      _ ≤ B * ρ ^ k := hu k
  have hlim : Tendsto (fun k : ℕ => B * (ρ / |μ|) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hμ0.le)
      ((div_lt_one hμ0).mpr hρμ)).const_mul B
  have hle : ∀ k : ℕ, |a.im| ≤ B * (ρ / |μ|) ^ k := by
    intro k
    have hμk : 0 < |μ| ^ k := pow_pos hμ0 k
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hμk]
    exact him k
  have hzero : |a.im| ≤ 0 := ge_of_tendsto' hlim hle
  have ha : a.im = 0 := abs_nonpos_iff.mp hzero
  refine ⟨ha, fun k => ?_⟩
  have h2 : ((u k : ℂ) - a * (μ : ℂ) ^ k).re = u k - a.re * μ ^ k := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, ha]
    ring
  calc |u k - a.re * μ ^ k| = |((u k : ℂ) - a * (μ : ℂ) ^ k).re| := by rw [h2]
    _ ≤ ‖(u k : ℂ) - a * (μ : ℂ) ^ k‖ := Complex.abs_re_le_norm _
    _ ≤ B * ρ ^ k := hu k

/-! ## Local geometricity of a record with one dominant real mode -/

/-- **The relative defect of a record dominated by one real mode.** If
`|u_j − aμʲ| ≤ x |a||μ|ʲ` for `j = k, k + 1, k + 2` with `x ≤ ½` (`a, μ ≠ 0`), then
`|u_{k+1}² − u_k u_{k+2}| ≤ 20x u_{k+1}²`: the ratio changes by at most the relative amount `20x`
over one step. -/
@[tmio T, powerlib_foundation] theorem geomDefect_le {u : ℕ → ℝ} {a μ x : ℝ} {k : ℕ}
    (ha : a ≠ 0) (hμ : μ ≠ 0) (hx : x ≤ 1 / 2)
    (h0 : |u k - a * μ ^ k| ≤ x * (|a| * |μ| ^ k))
    (h1 : |u (k + 1) - a * μ ^ (k + 1)| ≤ x * (|a| * |μ| ^ (k + 1)))
    (h2 : |u (k + 2) - a * μ ^ (k + 2)| ≤ x * (|a| * |μ| ^ (k + 2))) :
    |u (k + 1) ^ 2 - u k * u (k + 2)| ≤ 20 * x * u (k + 1) ^ 2 := by
  set A := a * μ ^ k with hA
  set r0 := u k - A
  set r1 := u (k + 1) - A * μ
  set r2 := u (k + 2) - A * μ ^ 2
  have hP : 0 < |A| := abs_pos.mpr (mul_ne_zero ha (pow_ne_zero k hμ))
  have hm : 0 < |μ| := abs_pos.mpr hμ
  have hAabs : |A| = |a| * |μ| ^ k := by rw [hA, abs_mul, abs_pow]
  have e0 : |r0| ≤ x * |A| := by rw [hAabs]; exact h0
  have e1 : |r1| ≤ x * |A| * |μ| := by
    have : r1 = u (k + 1) - a * μ ^ (k + 1) := by simp only [r1, hA]; ring
    rw [this, hAabs]
    calc _ ≤ x * (|a| * |μ| ^ (k + 1)) := h1
      _ = _ := by ring
  have e2 : |r2| ≤ x * |A| * |μ| ^ 2 := by
    have : r2 = u (k + 2) - a * μ ^ (k + 2) := by simp only [r2, hA]; ring
    rw [this, hAabs]
    calc _ ≤ x * (|a| * |μ| ^ (k + 2)) := h2
      _ = _ := by ring
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have : x * |A| < 0 := mul_neg_of_neg_of_pos hneg hP
    linarith [abs_nonneg r0]
  have hid : u (k + 1) ^ 2 - u k * u (k + 2) =
      2 * A * μ * r1 + r1 ^ 2 - A * r2 - A * μ ^ 2 * r0 - r0 * r2 := by
    simp only [r0, r1, r2]; ring
  -- the defect is at most `5x (|A||μ|)²`
  have hD : |u (k + 1) ^ 2 - u k * u (k + 2)| ≤ 5 * x * (|A| * |μ|) ^ 2 := by
    rw [hid]
    have t1 : |2 * A * μ * r1| ≤ 2 * x * (|A| * |μ|) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc 2 * |A| * |μ| * |r1| ≤ 2 * |A| * |μ| * (x * |A| * |μ|) := by gcongr
        _ = _ := by ring
    have t2 : |r1 ^ 2| ≤ x * x * (|A| * |μ|) ^ 2 := by
      rw [abs_pow]
      calc |r1| ^ 2 ≤ (x * |A| * |μ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e1 2
        _ = x * x * (|A| * |μ|) ^ 2 := by ring
    have t3 : |A * r2| ≤ x * (|A| * |μ|) ^ 2 := by
      rw [abs_mul]
      calc |A| * |r2| ≤ |A| * (x * |A| * |μ| ^ 2) := by gcongr
        _ = _ := by ring
    have t4 : |A * μ ^ 2 * r0| ≤ x * (|A| * |μ|) ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow]
      calc |A| * |μ| ^ 2 * |r0| ≤ |A| * |μ| ^ 2 * (x * |A|) := by gcongr
        _ = _ := by ring
    have t5 : |r0 * r2| ≤ x * x * (|A| * |μ|) ^ 2 := by
      rw [abs_mul]
      calc |r0| * |r2| ≤ (x * |A|) * (x * |A| * |μ| ^ 2) := by gcongr
        _ = x * x * (|A| * |μ|) ^ 2 := by ring
    calc |2 * A * μ * r1 + r1 ^ 2 - A * r2 - A * μ ^ 2 * r0 - r0 * r2|
        ≤ |2 * A * μ * r1| + |r1 ^ 2| + |A * r2| + |A * μ ^ 2 * r0| + |r0 * r2| := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _)) le_rfl)) le_rfl)) le_rfl)
      _ ≤ 2 * x * (|A| * |μ|) ^ 2 + x * x * (|A| * |μ|) ^ 2 + x * (|A| * |μ|) ^ 2 +
          x * (|A| * |μ|) ^ 2 + x * x * (|A| * |μ|) ^ 2 := by gcongr
      _ = (4 * x + 2 * (x * x)) * (|A| * |μ|) ^ 2 := by ring
      _ ≤ 5 * x * (|A| * |μ|) ^ 2 := by
        have : 2 * (x * x) ≤ x := by nlinarith
        have hsq0 : 0 ≤ (|A| * |μ|) ^ 2 := sq_nonneg _
        nlinarith
  -- the middle sample is at least half the dominant term
  have hmid : |A| * |μ| / 2 ≤ |u (k + 1)| := by
    have : |A * μ| ≤ |u (k + 1)| + |r1| := by
      calc |A * μ| = |u (k + 1) - r1| := by simp only [r1]; ring_nf
        _ ≤ |u (k + 1)| + |r1| := abs_sub _ _
    rw [abs_mul] at this
    have hx' : x * |A| * |μ| ≤ 1 / 2 * (|A| * |μ|) := by nlinarith [mul_pos hP hm]
    linarith
  have hsq : (|A| * |μ|) ^ 2 / 4 ≤ u (k + 1) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmid 2
    rw [sq_abs] at this
    linarith
  calc |u (k + 1) ^ 2 - u k * u (k + 2)| ≤ 5 * x * (|A| * |μ|) ^ 2 := hD
    _ ≤ 20 * x * u (k + 1) ^ 2 := by nlinarith

end powerlib.Signal.DominantRatio
