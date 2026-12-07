import theorem.ParametricResonance.SecondOrderAveraging
import theorem.ParametricResonance.TongueQuadratic

/-! # The tongue tip at second order: Floquet threshold, uniform in the second-order damping

At the tip of a first-order tongue the first-order slow matrix `S₁ = M̂₁₁` of a two-mode cluster
of `SecondOrderAveraging.Data` is singular, and the second-order coefficient decides: the roots of
`εS₁ + ε²S₂` (`S₂ = N̂₁₁`) are `ε²κ₂ + O(ε³)` and `ε tr S₁ + O(ε²)`, `κ₂ = tipCoeff S₁ S₂`. This
module turns the roots into Floquet statements through the cluster reduction of
`SecondOrderAveraging` (`Data.stable2_of`, `Data.unstable2_of`), at a fixed second-order
coefficient and uniformly over a compact family of them (`Data.monodromy_family`). In the
variables of `TongueQuadratic` this is the five-types threshold `x + χx² = 1` at Floquet level,
with one `ε₀` for a compact range of the second-order damping `σ₂`.

Model boundary.
* `SecondOrderAveraging.Data` on a cluster `ι = Fin 2 ⊕ Z`: both cluster multipliers
  `e^{Tλ} = c` with `|c| = 1`, the rest stable (`|e^{Tλ_z}| < 1`), `ω > 0`, `T = 2π/ω`; a
  first-order tip, `det S₁ = 0` and `Re tr S₁ < 0`; any remainder `‖R(t)‖ ≤ C_R` on `[0, T]`
  and any fundamental matrix `X(0) = I`.
* Proved at a fixed coefficient: `Re κ₂ < 0` gives `|μ| < 1` for every multiplier and
  `Re κ₂ > 0` a multiplier `|μ| > 1`, for all small `ε` (`Data.tip_stable2`, `Data.tip_unstable2`);
  in `TongueQuadratic`'s variables (`σ = εG/2 + ε²σ₂`, `ε₁ = 2σ/G`, `χ = ε₁²c/σ`, `x = ε/ε₁`,
  `Re κ₂ = c − σ₂`) the sign of `x + χx² − 1 = ε²(c − σ₂)/σ` decides at every `σ₂ ≠ c`
  (`Data.tip_threshold`).
* Uniform: the second-order harmonics `n(p)` vary continuously over a compact set `S`
  (`Data.withN`; `λ`, `M`, `ω` fixed). There are `C_b`, `ε₀ > 0` with `Re κ₂(p) ≤ −C_bε` ⇒ every
  `|μ| < 1` and `Re κ₂(p) ≥ C_bε` ⇒ some `|μ| > 1`, for all `0 < ε < ε₀` and `p ∈ S`
  (`Data.tip_unif`). For `σ₂ ∈ [a, b]` with `Re κ₂(σ₂) = c − σ₂` (a cluster damping `−ε²σ₂I`
  gives this, `tipCoeff_sub_smul_one`), the sign of `x + χx² − 1` decides whenever
  `|c − σ₂| ≥ C_bε` (`Data.tip_threshold_unif`): the Floquet threshold in `σ₂` is `c + O(ε)`
  uniformly on `[a, b]`, i.e. `x + χx² = 1` locates it with `O(ε)` relative error in `χx²`; on a
  range avoiding `c` one `ε₀` decides every `σ₂` (`Data.tip_threshold_compact`).
* Not claimed: the band `|c − σ₂| < C_bε` (where the third-order terms compete), two cluster roots
  closer than `sε` (a double root of the slow flow; with a Jordan block the second-order data do
  not decide, `AveragingUndecided.undecided` with `k = 1`), and the numerical values of the source
  (`χ = 0.272` for dVOC D, `ε = 4.02°` against Floquet `4.06°`, the `χ` column of
  `tab:principal`). The data come from a forced orbit through `SecondOrderOrbit` (`physJ_pump`,
  `orbit_physJ_second`); these statements for the physical system `physJ` and for the forced
  orbit of a smooth field are in `SecondOrderOrbitTip`.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3
(`χ = ε₁² Re s₂/σ`), §2 conclusion 4 (`ε = ε₁(√(1 + 4χ) − 1)/(2χ)`), §5 step 2.

Results.
* The tip roots: `tipCoeff`, `slow_sum_prod`, `small_root`, `continuous_tipCoeff`,
  `tipCoeff_sub_smul_one`, `slow_roots` (uniform over a compact set of `S₂`), `tip_est`,
  `tip_roots_unif`, `tip_roots_neg`, `tip_roots_pos`, `tipCoeff_std` (`κ₂ = (S₂₀₀ + S₂₁₁)/2 +
  (g S₂₁₀ + ḡ S₂₀₁)/(2G)` for `S₁ = [[−G/2, g/2], [ḡ/2, −G/2]]`).
* Floquet level: `Data.tip_stable2`, `Data.tip_unstable2`, `Data.tip_threshold`.
* Uniform: `Data.tip_unif`, `Data.tip_threshold_unif`, `Data.tip_threshold_compact`.

Corrections.
* Five-types §1.3, conclusion 4 and §5 step 2: the coefficient of `χ` that sets the Floquet
  threshold is `c = σ₂ + Re κ₂` (`Data.tip_threshold`, `Data.tip_threshold_unif`), not `Re s₂`;
  `SecondOrderAveraging` Corrections and `SecondOrderOrbit` give `N̂` for a forced orbit, and
  `SecondOrderOrbitTip.orbit_tip_threshold` the threshold end to end for a forced orbit.

Family and connection conclusions.
* None: generic statements about a modulated linear system in modal coordinates; no model family.
-/
noncomputable section
namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator

/-! ### The roots of the tip slow flow -/

/-- The second-order root coefficient of a cluster slow flow `εS₁ + ε²S₂` whose first-order
matrix `S₁` is singular with `tr S₁ ≠ 0` (a tongue tip): `κ₂ = tr S₂ − tr(S₁S₂)/tr S₁`, the
coefficient `l S₂ r/(l r)` of the null vectors of `S₁` (`slow_roots`). -/
def tipCoeff (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := S₂.trace - (S₁ * S₂).trace / S₁.trace

/-- The sum and product of the roots of `εS₁ + ε²S₂` for a singular `S₁`. -/
@[tmio T, powerlib_foundation] theorem slow_sum_prod {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) {ε : ℂ} {ν₁ ν₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (ε • S₁ + ε ^ 2 • S₂)).det =
      (z - ν₁) * (z - ν₂)) :
    ν₁ + ν₂ = ε * S₁.trace + ε ^ 2 * S₂.trace ∧
      ν₁ * ν₂ = ε ^ 3 * (S₁.trace * tipCoeff S₁ S₂) + ε ^ 4 * S₂.det := by
  obtain ⟨ht, hd⟩ := roots_two_spec h
  have hk : S₁.trace * tipCoeff S₁ S₂ = S₁.trace * S₂.trace - (S₁ * S₂).trace := by
    rw [tipCoeff]; field_simp
  refine ⟨?_, ?_⟩
  · rw [← ht, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  · rw [← hd, hk]
    rw [det_fin_two] at hdet
    rw [det_fin_two, det_fin_two, trace_fin_two, trace_fin_two, trace_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    linear_combination ε ^ 2 * hdet

/-- One root of the tip slow flow, the small one, given the ordering `|ν₁| ≤ |ν₂|`. -/
@[tmio T, powerlib_foundation] theorem small_root {τ k t2 d2 ν₁ ν₂ : ℂ} {ε a b g t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : t = ‖τ‖) (ht0 : 0 < t) (ha : ‖t2‖ ≤ a)
    (hb : ‖τ * k‖ + ‖d2‖ ≤ b) (hg : ‖d2 - k * t2‖ ≤ g) (hεa : ε * a ≤ t / 2)
    (hsum : ν₁ + ν₂ = ε * τ + (ε : ℂ) ^ 2 * t2)
    (hprod : ν₁ * ν₂ = (ε : ℂ) ^ 3 * (τ * k) + (ε : ℂ) ^ 4 * d2) (hle : ‖ν₁‖ ≤ ‖ν₂‖) :
    ‖ν₁ - (ε : ℂ) ^ 2 * k‖ ≤ 2 * (g + 16 * b ^ 2 / t ^ 2) / t * ε ^ 3 ∧
      ‖ν₂ - ε * τ‖ ≤ (a + 4 * b / t) * ε ^ 2 := by
  have hεn : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hb
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  -- `|ε p| ≥ ε t/2`
  have hp : ε * t / 2 ≤ ‖(ε : ℂ) * τ + (ε : ℂ) ^ 2 * t2‖ := by
    have e : (ε : ℂ) * τ + (ε : ℂ) ^ 2 * t2 = (ε : ℂ) * (τ + ε * t2) := by ring
    rw [e, norm_mul, hεn]
    have h1 : t - ε * a ≤ ‖τ + ε * t2‖ := by
      have := norm_sub_norm_le τ (-(ε * t2))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hεn] at this
      rw [ht]
      nlinarith [norm_nonneg t2]
    nlinarith
  have hν2 : ε * t / 4 ≤ ‖ν₂‖ := by
    have := norm_add_le ν₁ ν₂
    rw [hsum] at this
    linarith
  have hprodn : ‖ν₁‖ * ‖ν₂‖ ≤ ε ^ 3 * b := by
    rw [← norm_mul, hprod]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (_ ^ 3), norm_mul (_ ^ 4), norm_pow, norm_pow, hεn]
    have h4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    nlinarith [norm_nonneg (τ * k), norm_nonneg d2, pow_pos hε 3]
  have hν1 : ‖ν₁‖ ≤ 4 * b / t * ε ^ 2 := by
    have h1 : ‖ν₁‖ * (ε * t / 4) ≤ ε ^ 3 * b :=
      (mul_le_mul_of_nonneg_left hν2 (norm_nonneg _)).trans hprodn
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
    nlinarith [norm_nonneg ν₁, pow_pos hε 2]
  constructor
  · have key : (ν₁ - (ε : ℂ) ^ 2 * k) * ((ε : ℂ) * τ + (ε : ℂ) ^ 2 * t2) =
        (ε : ℂ) ^ 4 * (d2 - k * t2) + ν₁ ^ 2 := by
      linear_combination hprod - ν₁ * hsum
    have h1 : ‖ν₁ - (ε : ℂ) ^ 2 * k‖ * (ε * t / 2) ≤ ε ^ 4 * g + (4 * b / t * ε ^ 2) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans ?_
      rw [← norm_mul, key]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_pow, hεn]; exact mul_le_mul_of_nonneg_left hg (by positivity)
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hν1 2
    have e : ε ^ 4 * g + (4 * b / t * ε ^ 2) ^ 2 =
        (2 * (g + 16 * b ^ 2 / t ^ 2) / t * ε ^ 3) * (ε * t / 2) := by
      field_simp; ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  · have e : ν₂ - ε * τ = (ε : ℂ) ^ 2 * t2 - ν₁ := by linear_combination hsum
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, hεn]
    nlinarith [pow_pos hε 2]

/-- `κ₂ = tipCoeff S₁ S₂` is continuous in `S₂`. -/
@[tmio T, powerlib_foundation] theorem continuous_tipCoeff (S₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (tipCoeff S₁) := by
  show Continuous fun S₂ : Matrix (Fin 2) (Fin 2) ℂ => S₂.trace - (S₁ * S₂).trace / S₁.trace
  fun_prop

/-- **A second-order damping shifts the tip coefficient.** `tipCoeff S₁ (S₂ − σI) =
tipCoeff S₁ S₂ − σ` for `tr S₁ ≠ 0`: a term `−ε²σ₂ I` in the cluster lowers `κ₂` by `σ₂`. -/
@[tmio T, powerlib_foundation] theorem tipCoeff_sub_smul_one {S₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : S₁.trace ≠ 0) (S₂ : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℂ) :
    tipCoeff S₁ (S₂ - σ • 1) = tipCoeff S₁ S₂ - σ := by
  rw [tipCoeff, tipCoeff, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_sub,
    trace_smul, trace_smul, trace_one, Fintype.card_fin]
  field_simp
  push_cast
  ring

/-- **The roots of the tip slow flow, uniformly over a compact family.** If `det S₁ = 0` and
`τ = tr S₁ ≠ 0`, the two roots of `εS₁ + ε²S₂` are `ε²κ₂ + O(ε³)` and `ετ + O(ε²)`
(`κ₂ = tipCoeff S₁ S₂`) with one constant for all `S₂` in a compact set `𝒦` and
`0 < ε ≤ ε₀` (`small_root`; the coefficients of `small_root` are continuous in `S₂`). -/
@[tmio T, powerlib_foundation] theorem slow_roots {S₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) {𝒦 : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (h𝒦 : IsCompact 𝒦) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ S₂ ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det = (z - ν₁) * (z - ν₂)) →
      (‖ν₁ - (ε : ℂ) ^ 2 * tipCoeff S₁ S₂‖ ≤ C * ε ^ 3 ∧ ‖ν₂ - ε * S₁.trace‖ ≤ C * ε ^ 2) ∨
      (‖ν₂ - (ε : ℂ) ^ 2 * tipCoeff S₁ S₂‖ ≤ C * ε ^ 3 ∧ ‖ν₁ - ε * S₁.trace‖ ≤ C * ε ^ 2) := by
  set t := ‖S₁.trace‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 htr
  have hk := continuous_tipCoeff S₁
  have htc : Continuous fun S₂ : Matrix (Fin 2) (Fin 2) ℂ => S₂.trace :=
    continuous_id.matrix_trace
  have hdc : Continuous fun S₂ : Matrix (Fin 2) (Fin 2) ℂ => S₂.det := continuous_id.matrix_det
  obtain ⟨a, ha⟩ := h𝒦.exists_bound_of_continuousOn htc.continuousOn
  obtain ⟨b, hb⟩ := h𝒦.exists_bound_of_continuousOn
    ((continuous_const.mul hk).norm.add hdc.norm).continuousOn
  obtain ⟨g, hg⟩ := h𝒦.exists_bound_of_continuousOn (hdc.sub (hk.mul htc)).continuousOn
  set a' := |a| with ha'
  refine ⟨max (2 * (g + 16 * b ^ 2 / t ^ 2) / t) (a' + 4 * b / t), min 1 (t / (2 * (a' + 1))),
    by positivity, fun S₂ hS₂ ε hε hε0 ν₁ ν₂ h => ?_⟩
  have haS : ‖S₂.trace‖ ≤ a' := (ha S₂ hS₂).trans (le_abs_self _)
  have hbS : ‖S₁.trace * tipCoeff S₁ S₂‖ + ‖S₂.det‖ ≤ b :=
    (Real.le_norm_self _).trans (hb S₂ hS₂)
  have hgS : ‖S₂.det - tipCoeff S₁ S₂ * S₂.trace‖ ≤ g := hg S₂ hS₂
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hεa : ε * a' ≤ t / 2 := by
    have h1 : ε ≤ t / (2 * (a' + 1)) := hε0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg a]
  obtain ⟨hsum, hprod⟩ := slow_sum_prod hdet htr h
  have hC1 := le_max_left (2 * (g + 16 * b ^ 2 / t ^ 2) / t) (a' + 4 * b / t)
  have hC2 := le_max_right (2 * (g + 16 * b ^ 2 / t ^ 2) / t) (a' + 4 * b / t)
  have hε3 := pow_pos hε 3
  have hε2 := pow_pos hε 2
  rcases le_total ‖ν₁‖ ‖ν₂‖ with hle | hle
  · obtain ⟨h1, h2⟩ := small_root hε hε1 ht ht0 haS hbS hgS hεa hsum hprod hle
    exact Or.inl ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩
  · obtain ⟨h1, h2⟩ := small_root hε hε1 ht ht0 haS hbS hgS hεa
      (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod) hle
    exact Or.inr ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩

/-! ### The tongue tip -/

/-- **Root estimates at a tongue tip.** If `‖ν₁ − ε²κ₂‖ ≤ Cε³`, `‖ν₂ − ετ‖ ≤ Cε²`, `0 < ε ≤ 1`
and `ε(|κ₂| + 2C) ≤ |τ|/2`, then `|Re ν₁ − ε² Re κ₂| ≤ Cε³`, `Re ν₂ ≤ ε Re τ + Cε²` and the
roots are `|τ|ε/2` apart. -/
@[tmio T, powerlib_foundation] theorem tip_est {κ₂ τ ν₁ ν₂ : ℂ} {ε C : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hC : 0 ≤ C) (h₁ : ‖ν₁ - (ε : ℂ) ^ 2 * κ₂‖ ≤ C * ε ^ 3)
    (h₂ : ‖ν₂ - ε * τ‖ ≤ C * ε ^ 2) (hsep : ε * (‖κ₂‖ + 2 * C) ≤ ‖τ‖ / 2) :
    |ν₁.re - ε ^ 2 * κ₂.re| ≤ C * ε ^ 3 ∧ ν₂.re ≤ ε * τ.re + C * ε ^ 2 ∧
      ‖τ‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  have e1 : ν₁.re - ε ^ 2 * κ₂.re = (ν₁ - (ε : ℂ) ^ 2 * κ₂).re := by
    rw [Complex.sub_re, show (ε : ℂ) ^ 2 = ((ε ^ 2 : ℝ) : ℂ) by push_cast; ring,
      re_ofReal_mul]
  have e2 : ν₂.re - ε * τ.re = (ν₂ - ε * τ).re := by rw [Complex.sub_re, re_ofReal_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact (Complex.abs_re_le_norm _).trans h₁
  · have := (Complex.re_le_norm _).trans h₂
    rw [← e2] at this
    linarith
  · have e3 : (ε : ℂ) * τ = (ν₁ - (ε : ℂ) ^ 2 * κ₂) + (ε : ℂ) ^ 2 * κ₂ - (ν₁ - ν₂) -
        (ν₂ - ε * τ) := by ring
    have h3 : ε * ‖τ‖ ≤ C * ε ^ 3 + ε ^ 2 * ‖κ₂‖ + ‖ν₁ - ν₂‖ + C * ε ^ 2 := by
      have := norm_sub_le ((ν₁ - (ε : ℂ) ^ 2 * κ₂) + (ε : ℂ) ^ 2 * κ₂ - (ν₁ - ν₂))
        (ν₂ - ε * τ)
      have h4 := norm_sub_le ((ν₁ - (ε : ℂ) ^ 2 * κ₂) + (ε : ℂ) ^ 2 * κ₂) (ν₁ - ν₂)
      have h5 := norm_add_le (ν₁ - (ε : ℂ) ^ 2 * κ₂) ((ε : ℂ) ^ 2 * κ₂)
      rw [← e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at this
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le] at h5
      linarith
    have h6 : C * ε ^ 3 ≤ C * ε ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 (by norm_num)) hC
    have h7 := mul_le_mul_of_nonneg_left hsep hε.le
    linarith

/-- **The tip roots, uniformly over a compact family.** If `det S₁ = 0` and `τ = tr S₁ ≠ 0`,
there are `C ≥ 0` and `ε₀ > 0` such that for every `S₂` in a compact set `𝒦` and `0 < ε ≤ ε₀`
the two roots of `εS₁ + ε²S₂` are `|τ|ε/2` apart, one of them has
`|Re ν − ε² Re κ₂| ≤ Cε³` and the other `Re ν' ≤ ε Re τ + Cε²` (`κ₂ = tipCoeff S₁ S₂`;
`slow_roots`, `tip_est`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_unif {S₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) {𝒦 : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (h𝒦 : IsCompact 𝒦) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S₂ ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) →
      ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ ∧
        ((|ν₁.re - ε ^ 2 * (tipCoeff S₁ S₂).re| ≤ C * ε ^ 3 ∧
            ν₂.re ≤ ε * S₁.trace.re + C * ε ^ 2) ∨
          (|ν₂.re - ε ^ 2 * (tipCoeff S₁ S₂).re| ≤ C * ε ^ 3 ∧
            ν₁.re ≤ ε * S₁.trace.re + C * ε ^ 2)) := by
  obtain ⟨C, ε₁, hε₁, h⟩ := slow_roots hdet htr h𝒦
  obtain ⟨Bκ, hBκ⟩ := h𝒦.exists_bound_of_continuousOn (continuous_tipCoeff S₁).continuousOn
  have ht0 : 0 < ‖S₁.trace‖ := norm_pos_iff.2 htr
  refine ⟨|C|, min ε₁ (min 1 (‖S₁.trace‖ / (2 * (|Bκ| + 2 * |C|) + 1))), abs_nonneg C,
    lt_min hε₁ (lt_min one_pos (by positivity)), fun S₂ hS₂ ε hε hεε ν₁ ν₂ hν => ?_⟩
  have hε1 : ε ≤ 1 := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε ≤ ‖S₁.trace‖ / (2 * (|Bκ| + 2 * |C|) + 1) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hεs
  have hκ : ‖tipCoeff S₁ S₂‖ ≤ |Bκ| := (hBκ S₂ hS₂).trans (le_abs_self _)
  have hsep : ε * (‖tipCoeff S₁ S₂‖ + 2 * |C|) ≤ ‖S₁.trace‖ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hκ hε.le]
  have hCa : ∀ x : ℝ, 0 ≤ x → C * x ≤ |C| * x := fun x hx =>
    mul_le_mul_of_nonneg_right (le_abs_self C) hx
  rcases h S₂ hS₂ ε hε (hεε.trans (min_le_left _ _)) ν₁ ν₂ hν with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨e1, e2, e3⟩ := tip_est hε hε1 (abs_nonneg C) (h₁.trans (hCa _ (by positivity)))
      (h₂.trans (hCa _ (by positivity))) hsep
    exact ⟨e3, Or.inl ⟨e1, e2⟩⟩
  · obtain ⟨e1, e2, e3⟩ := tip_est hε hε1 (abs_nonneg C) (h₁.trans (hCa _ (by positivity)))
      (h₂.trans (hCa _ (by positivity))) hsep
    exact ⟨by rwa [norm_sub_rev], Or.inr ⟨e1, e2⟩⟩

/-- **The tip roots contract.** If `det S₁ = 0`, `Re tr S₁ < 0` and `Re κ₂ < 0`
(`κ₂ = tipCoeff S₁ S₂`), then for all small `ε > 0` both roots of `εS₁ + ε²S₂` have real part
`≤ ε² Re κ₂/2` and are `|tr S₁|ε/2` apart (`tip_roots_unif` for `𝒦 = {S₂}`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_neg {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace.re < 0) (hκ : (tipCoeff S₁ S₂).re < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) →
      ν₁.re ≤ -(-(tipCoeff S₁ S₂).re / 2 * ε ^ 2) ∧ ν₂.re ≤ -(-(tipCoeff S₁ S₂).re / 2 * ε ^ 2) ∧
        ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  have hτ : S₁.trace ≠ 0 := fun h => by rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := tip_roots_unif hdet hτ (isCompact_singleton (x := S₂))
  set κ₂ := tipCoeff S₁ S₂
  set τ := S₁.trace
  have hk : 0 < -κ₂.re := by linarith
  have hr : 0 < -τ.re := by linarith
  filter_upwards [Ioc_mem_nhdsGT hε₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < -κ₂.re / (2 * C + 1) from div_pos hk (by positivity)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < -τ.re / (C - κ₂.re + 1) from div_pos hr (by linarith))]
    with ε ⟨hε0, hεe⟩ ⟨_, hεk⟩ ⟨_, hεr⟩
  intro ν₁ ν₂ hν
  rw [lt_div_iff₀ (by positivity)] at hεk
  rw [lt_div_iff₀ (by linarith)] at hεr
  obtain ⟨hsep, hroots⟩ := h S₂ (mem_singleton S₂) ε hε0 hεe ν₁ ν₂ hν
  have hk3 := mul_le_mul_of_nonneg_right hεk.le (sq_nonneg ε)
  have hr2 := mul_le_mul_of_nonneg_right hεr.le hε0.le
  have key : ∀ x y : ℂ, |x.re - ε ^ 2 * κ₂.re| ≤ C * ε ^ 3 → y.re ≤ ε * τ.re + C * ε ^ 2 →
      x.re ≤ -(-κ₂.re / 2 * ε ^ 2) ∧ y.re ≤ -(-κ₂.re / 2 * ε ^ 2) := fun x y e1 e2 => by
    have := (abs_le.1 e1).2
    exact ⟨by nlinarith, by nlinarith⟩
  rcases hroots with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨(key ν₁ ν₂ e1 e2).1, (key ν₁ ν₂ e1 e2).2, hsep⟩
  · exact ⟨(key ν₂ ν₁ e1 e2).2, (key ν₂ ν₁ e1 e2).1, hsep⟩

/-- **A tip root grows.** If `det S₁ = 0`, `tr S₁ ≠ 0` and `Re κ₂ > 0`, then for all small
`ε > 0` the slow flow `εS₁ + ε²S₂` has a root with real part `≥ ε² Re κ₂/2`, `|tr S₁|ε/2` from
the other root (`tip_roots_unif` for `𝒦 = {S₂}`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_pos {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) (hκ : 0 < (tipCoeff S₁ S₂).re) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) ∧
      (tipCoeff S₁ S₂).re / 2 * ε ^ 2 ≤ ν₁.re ∧ ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := tip_roots_unif hdet htr (isCompact_singleton (x := S₂))
  set κ₂ := tipCoeff S₁ S₂
  filter_upwards [Ioc_mem_nhdsGT hε₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ₂.re / (2 * C + 1) by positivity)]
    with ε ⟨hε0, hεe⟩ ⟨_, hεk⟩
  rw [lt_div_iff₀ (by positivity)] at hεk
  have hk3 := mul_le_mul_of_nonneg_right hεk.le (sq_nonneg ε)
  obtain ⟨y₁, y₂, hy⟩ := exists_roots_two ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)
  obtain ⟨hsep, hroots⟩ := h S₂ (mem_singleton S₂) ε hε0 hεe y₁ y₂ hy
  have key : ∀ x : ℂ, |x.re - ε ^ 2 * κ₂.re| ≤ C * ε ^ 3 → κ₂.re / 2 * ε ^ 2 ≤ x.re :=
    fun x e1 => by
      have := (abs_le.1 e1).1
      nlinarith
  rcases hroots with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact ⟨y₁, y₂, hy, key y₁ e1, hsep⟩
  · exact ⟨y₂, y₁, fun z => by rw [hy, mul_comm], key y₂ e1, by rwa [norm_sub_rev]⟩

/-- **The tip coefficient of the standard tip.** For `S₁ = [[−G/2, g/2], [ḡ/2, −G/2]]` with
`|g| = G > 0` (the principal-resonance cluster at the first-order tip, damping `εG/2`, pump
`εg/2`): `det S₁ = 0`, `tr S₁ = −G` and
`κ₂ = (S₂₀₀ + S₂₁₁)/2 + (g S₂₁₀ + ḡ S₂₀₁)/(2G)`. -/
@[tmio T, powerlib_foundation] theorem tipCoeff_std {G : ℝ} {g : ℂ} (hG : 0 < G) (hg : ‖g‖ = G)
    (S₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (!![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)]).det = 0 ∧
      (!![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)]).trace = -G ∧
      tipCoeff !![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)] S₂ =
        (S₂ 0 0 + S₂ 1 1) / 2 + (g * S₂ 1 0 + starRingEnd ℂ g * S₂ 0 1) / (2 * G) := by
  have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have hgg : g * starRingEnd ℂ g = (G : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [det_fin_two_of]; linear_combination (-1 / 4 : ℂ) * hgg
  · rw [trace_fin_two_of]; ring
  · rw [tipCoeff, trace_fin_two_of, trace_fin_two, trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    field_simp
    ring


namespace Data

variable {α β : Type*} {Z : Type*} [Fintype Z] [DecidableEq Z] (e : Data (Fin 2 ⊕ Z) α β)

/-- **Floquet stability at a tongue tip.** With the cluster as in `modal_stable2` and a stable
rest, let the first-order cluster slow flow `S₁ = M̂₁₁` be singular with `Re tr S₁ < 0` (the tip
of the first-order tongue) and let `κ₂ = tipCoeff S₁ S₂` (`S₂ = N̂₁₁`) have `Re κ₂ < 0`: for all
small `ε > 0` every Floquet multiplier has `|μ| < 1` (`tip_roots_neg`, `modal_stable2`). -/
@[tmio T, powerlib_foundation] theorem tip_stable2 (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0)
    (hκ : (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re < 0) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hτ : e.Mhat.toBlocks₁₁.trace ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  exact e.modal_stable2 hω hc1 hc hrest (by linarith) (half_pos (norm_pos_iff.2 hτ))
    (tip_roots_neg hdet htr hκ) CR

/-- **Floquet instability at a tongue tip.** With the cluster as in `modal_unstable2`, a singular
`S₁ = M̂₁₁` with `tr S₁ ≠ 0` and `Re κ₂ > 0` (`κ₂ = tipCoeff S₁ S₂`, `S₂ = N̂₁₁`): for all small
`ε > 0` the monodromy has a multiplier `|μ| > 1` (`tip_roots_pos`, `modal_unstable2`). -/
@[tmio T, powerlib_foundation] theorem tip_unstable2 (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠ c)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace ≠ 0)
    (hκ : 0 < (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧ 1 < ‖μ‖ :=
  e.modal_unstable2 hω hc1 hc hnr (half_pos hκ) (half_pos (norm_pos_iff.2 htr))
    (tip_roots_pos hdet htr hκ) CR

/-- **The corrected threshold at Floquet level** (five-types conclusion 4), in `TongueQuadratic`'s
variables. At a first-order tip (`det S₁ = 0`, `Re tr S₁ < 0`, stable rest), let the critical
damping be `σ = εG/2 + ε²σ₂` (`G > 0` the first-order pump `|𝒢|`; `εσ₂` is carried by `S₂`) and
let `Re κ₂ = c − σ₂`, `κ₂ = tipCoeff S₁ S₂`: `c` is the true second-order growth coefficient.
With `ε₁ = 2σ/G`, `χ = ε₁² c/σ`, `x = ε/ε₁`: for all small `ε > 0`, `x + χx² < 1` gives Floquet
stability and `x + χx² > 1` a Floquet multiplier `|μ| > 1` (`σ(x + χx² − 1) = ε²(c − σ₂)`,
`growth_eq`; `tip_stable2`, `tip_unstable2`). -/
@[tmio T, powerlib_foundation] theorem tip_threshold (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0) {G c₂ σ₂ : ℝ}
    (hG : 0 < G) (hκ : (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  have hτ : e.Mhat.toBlocks₁₁.trace ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  have hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠ c := fun z h => by
    have := hrest z
    rw [h, hc1] at this
    exact lt_irrefl 1 this
  -- `σ(x + χx² − 1) = ε²(c − σ₂)` with `σ > 0` for small `ε`
  have hkey : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ → 0 < σ ∧
      σ * (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 - 1) =
        ε ^ 2 * (c₂ - σ₂) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < G / (2 * |σ₂| + 1) by positivity)]
      with ε ⟨hε0, hεG⟩ σ hσ
    rw [lt_div_iff₀ (by positivity)] at hεG
    have hσ0 : 0 < σ := by
      have h1 : -(ε * |σ₂|) ≤ ε * σ₂ := by
        have := neg_abs_le σ₂
        nlinarith
      have h2 : 0 < G / 2 + ε * σ₂ := by linarith
      rw [hσ, show ε * G / 2 + ε ^ 2 * σ₂ = ε * (G / 2 + ε * σ₂) by ring]
      exact mul_pos hε0 h2
    refine ⟨hσ0, ?_⟩
    rw [← growth_eq hσ0.ne' hG.ne' ε c₂, hσ]
    ring
  rcases lt_trichotomy c₂ σ₂ with h | h | h
  · filter_upwards [hkey, e.tip_stable2 hω hc1 hc hrest hdet htr (by rw [hκ]; linarith) CR]
      with ε hk hS σ hσ
    refine ⟨fun _ => hS, fun hx => absurd ?_ (not_lt.2 (le_of_lt h))⟩
    obtain ⟨hσ0, he⟩ := hk σ hσ
    have h1 := mul_pos hσ0 (sub_pos.2 hx)
    rw [he] at h1
    exact lt_of_mul_lt_mul_left (by linarith) (sq_nonneg ε)
  · filter_upwards [hkey, Ioo_mem_nhdsGT one_pos] with ε hk ⟨hε0, _⟩ σ hσ
    obtain ⟨hσ0, he⟩ := hk σ hσ
    rw [show c₂ - σ₂ = 0 by linarith, mul_zero] at he
    have h0 := (mul_eq_zero.1 he).resolve_left hσ0.ne'
    exact ⟨fun hx => absurd h0 (by linarith), fun hx => absurd h0 (by linarith)⟩
  · filter_upwards [hkey, Ioo_mem_nhdsGT one_pos,
      e.tip_unstable2 hω hc1 hc hnr hdet hτ (by rw [hκ]; linarith) CR]
      with ε hk ⟨hε0, _⟩ hU σ hσ
    refine ⟨fun hx => absurd ?_ (not_lt.2 (le_of_lt h)), fun _ => hU⟩
    obtain ⟨hσ0, he⟩ := hk σ hσ
    have h1 := mul_neg_of_pos_of_neg hσ0 (sub_neg.2 hx)
    rw [he] at h1
    have h2 : 0 < ε ^ 2 := by positivity
    by_contra h3
    exact absurd h1 (not_lt.2 (mul_nonneg h2.le (by linarith)))



/-- **Floquet stability and instability at a tongue tip, uniformly over a compact family.** With
the cluster as in `modal_stable2` (stable rest) and a first-order tip (`det S₁ = 0`,
`Re tr S₁ < 0`, `S₁ = M̂₁₁`), let the second-order coefficients `n(p)` depend continuously on `p`
in a compact set `S`, and `κ₂(p) = tipCoeff S₁ N̂(p)₁₁`. There are `C_b` and `ε₀ > 0` such that
for all `0 < ε < ε₀` and `p ∈ S`: `Re κ₂(p) ≤ −C_b ε` gives `|μ| < 1` for every Floquet
multiplier, `Re κ₂(p) ≥ C_b ε` a multiplier `|μ| > 1` (`monodromy_family`, `tip_roots_unif`,
`stable2_of`, `unstable2_of`, with every constant bounded over `S`). -/
@[tmio T, powerlib_foundation] theorem tip_unif (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0)
    {P : Type*} [TopologicalSpace P] {n : P → β → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ}
    (hn : ∀ b ∈ e.K₂, Continuous fun p => n p b) {S : Set P} (hS : IsCompact S) (CR : ℝ) :
    ∃ Cb ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ p ∈ S,
      ((tipCoeff e.Mhat.toBlocks₁₁ (e.withN (n p)).Nhat.toBlocks₁₁).re ≤ -(Cb * ε) →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((e.withN (n p)).sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (Cb * ε ≤ (tipCoeff e.Mhat.toBlocks₁₁ (e.withN (n p)).Nhat.toBlocks₁₁).re →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((e.withN (n p)).sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  set T := 2 * Real.pi / e.ω with hT
  have hT0 : 0 < T := by positivity
  set S₁ := e.Mhat.toBlocks₁₁ with hS₁
  set τ := S₁.trace with hτdef
  have hτ : τ ≠ 0 := fun h => by rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  set s := ‖τ‖ / 2 with hs
  have hs0 : 0 < s := half_pos (norm_pos_iff.2 hτ)
  have hnr : ∀ z, cexp ((T : ℂ) * e.lam (Sum.inr z)) ≠ c := fun z h => by
    have := hrest z
    rw [h, hc1] at this
    exact lt_irrefl 1 this
  obtain ⟨δ, hδ, hδz⟩ := exists_gap_lt_one hrest
  obtain ⟨d₀, hd₀, hd₀z⟩ := exists_gap_ne hnr
  -- the family and its bounds over `S`
  have hN : Continuous fun p => (e.withN (n p)).Nhat := e.continuous_Nhat hn
  have hS₂ : Continuous fun p => (e.withN (n p)).Nhat.toBlocks₁₁ :=
    continuous_matrix fun i j => hN.matrix_elem (Sum.inl i) (Sum.inl j)
  obtain ⟨C, ε₁, hC0, hε₁, hroots⟩ := tip_roots_unif hdet hτ (hS.image hS₂)
  obtain ⟨Bκ, hBκ⟩ :=
    hS.exists_bound_of_continuousOn ((continuous_tipCoeff S₁).comp hS₂).continuousOn
  obtain ⟨BN, hBN⟩ := hS.exists_bound_of_continuousOn hN.continuousOn
  have hV : Continuous fun p => (e.withN (n p)).V 0 := by
    have hp : Continuous fun p : P => (p, (0 : ℝ)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using (e.continuous_V hn).comp hp
  obtain ⟨BV, hBV⟩ := hS.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨Km, hKm⟩ := e.monodromy_family hω hn hS CR
  set K := |Km| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set b := ‖e.Mhat‖ + |BN| with hb
  have hb0 : 0 ≤ b := add_nonneg (norm_nonneg _) (abs_nonneg _)
  set w0 := ‖e.W 0‖ + |BV| + ‖e.W 0‖ * |BV| with hw0
  have hw00 : 0 ≤ w0 := add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))
    (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  clear_value w0
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := add_nonneg (mul_nonneg hT0.le hb0)
    (div_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg b)) zero_le_two)
  set En := ‖diagonal fun z => cexp ((T : ℂ) * e.lam (Sum.inr z))‖ with hEn
  have hEn0 : 0 ≤ En := norm_nonneg _
  set g := 2 * K + q₀ * (‖c‖ + En) with hg
  have hg0 : 0 ≤ g := add_nonneg (mul_nonneg zero_le_two hK0)
    (mul_nonneg hq₀0 (add_nonneg (norm_nonneg _) hEn0))
  set Bk := |Bκ| with hBk
  have hBk0 : 0 ≤ Bk := abs_nonneg _
  have hKK : 0 ≤ K * (K + q₀) := mul_nonneg hK0 (add_nonneg hK0 hq₀0)
  have hTs : 0 < T ^ 2 * s := by positivity
  -- the thresholds in `ε`
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₁ ∧ ε < 1 ∧ ε < 1 / (2 * w0 + 1) ∧
      ε < δ / (2 * K + q₀ + 1) ∧ ε < 1 / (2 * T * b + 1) ∧ ε < -τ.re / (C + Bk + 1) ∧
      ε < 1 / (6 * d₀⁻¹ * g + 1) ∧ ε < T * s / (32 * K + 1) := by
    filter_upwards [Ioc_mem_nhdsGT hε₁, Ioo_mem_nhdsGT one_pos,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * w0 + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (2 * K + q₀ + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * T * b + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < -τ.re / (C + Bk + 1) from
        div_pos (by linarith) (by positivity)),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (6 * d₀⁻¹ * g + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < T * s / (32 * K + 1) by positivity)]
      with ε h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set L := 2 * (512 * K * (K + q₀) + 2) / (T ^ 2 * s) with hL
  have hL0 : 0 ≤ L := by positivity
  have hLm : L * (T ^ 2 * s) = 2 * (512 * K * (K + q₀) + 2) := div_mul_cancel₀ _ hTs.ne'
  set Cb := 2 * C + (T ^ 3 * b ^ 4 + 2) + L with hCb
  have hT3 : 0 ≤ T ^ 3 * b ^ 4 := by positivity
  refine ⟨Cb, ε₀, hε₀, fun ε hε hεε p hp => ?_⟩
  obtain ⟨hε1', hε1, hεC, hεδ, hεT, hετ, hεR, hεs⟩ := hsub ⟨hε, hεε⟩
  -- the data at `p`
  have hNp : ‖(e.withN (n p)).Nhat‖ ≤ |BN| := (hBN p hp).trans (le_abs_self _)
  have hBn : ‖(e.withN (n p)).slow ε‖ ≤ ε * b := by
    have h1 : ‖(e.withN (n p)).slow ε‖ ≤ ε * (‖e.Mhat‖ + ‖(e.withN (n p)).Nhat‖) :=
      (e.withN (n p)).norm_slow_le hε.le hε1.le
    exact h1.trans (mul_le_mul_of_nonneg_left (by rw [hb]; linarith) hε.le)
  have hVp : ‖(e.withN (n p)).V 0‖ ≤ |BV| := (hBV p hp).trans (le_abs_self _)
  have hw : ‖e.W 0‖ + ‖(e.withN (n p)).V 0‖ + ‖e.W 0‖ * ‖(e.withN (n p)).V 0‖ ≤ w0 := by
    rw [hw0]
    linarith [mul_le_mul_of_nonneg_left hVp (norm_nonneg (e.W 0))]
  have hC : ‖(e.withN (n p)).nearId ε 0 - 1‖ ≤ 1 / 2 :=
    (e.withN (n p)).nearId_half hε.le hε1.le hw hεC
  have hκB : ‖tipCoeff S₁ (e.withN (n p)).Nhat.toBlocks₁₁‖ ≤ Bk :=
    (hBκ p hp).trans (le_abs_self _)
  have hre := (Complex.abs_re_le_norm (tipCoeff S₁ (e.withN (n p)).Nhat.toBlocks₁₁)).trans hκB
  have hrt := hroots _ (mem_image_of_mem _ hp) ε hε hε1'
  have hmK : ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 T, ‖R t‖ ≤ CR) → ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X ((e.withN (n p)).sys ε R t * X t) t) →
      ‖X T * (e.withN (n p)).nearId ε 0 - (e.withN (n p)).nearId ε 0 *
        NormedSpace.exp (T • diagonal e.lam) * (e.withN (n p)).flow2 ε T‖ ≤ K * ε ^ 3 :=
    fun R hR X hX0 hX => (hKm p hp ε hε.le hε1.le R hR X hX0 hX).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self Km).trans_eq hK.symm) (by positivity))
  set κr := (tipCoeff S₁ (e.withN (n p)).Nhat.toBlocks₁₁).re with hκr
  -- `ε(512K(K + q₀) + 2) ≤ T²sκ` once `C_b ε ≤ 2κ`
  have hCbε : Cb * ε = 2 * C * ε + (T ^ 3 * b ^ 4 + 2) * ε + L * ε := by rw [hCb]; ring
  have hn1 : 0 ≤ C * ε := mul_nonneg hC0 hε.le
  have hn2 : 0 ≤ T ^ 3 * b ^ 4 * ε := mul_nonneg hT3 hε.le
  have hn3 : 0 ≤ L * ε := mul_nonneg hL0 hε.le
  have hn4 : 0 ≤ K * (K + q₀) * ε := mul_nonneg hKK hε.le
  have hfin : ∀ κ : ℝ, Cb * ε ≤ 2 * κ →
      ε * (T ^ 3 * b ^ 4 + 1) < 2 * κ ∧ C * ε ≤ κ ∧
        ε * (512 * K * (K + q₀) + 1) < T ^ 2 * κ * s := fun κ hκ => by
    have h1 : L * ε * (T ^ 2 * s) ≤ Cb * ε * (T ^ 2 * s) :=
      mul_le_mul_of_nonneg_right (by linarith) hTs.le
    have h2 : Cb * ε * (T ^ 2 * s) ≤ 2 * κ * (T ^ 2 * s) := mul_le_mul_of_nonneg_right hκ hTs.le
    have h3 : L * ε * (T ^ 2 * s) = 2 * (512 * K * (K + q₀) + 2) * ε := by
      rw [mul_right_comm, hLm]
    refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · -- stability
    intro R hR X hX0 hX μ v hv hμv
    obtain ⟨h4, hCκ, h5⟩ := hfin (-κr / 2) (by linarith)
    have hroot : ∀ ν₁ ν₂ : ℂ, (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((ε : ℂ) • (e.withN (n p)).Mhat.toBlocks₁₁ +
          (ε : ℂ) ^ 2 • (e.withN (n p)).Nhat.toBlocks₁₁)).det = (z - ν₁) * (z - ν₂)) →
        ν₁.re ≤ -(-κr / 2 * ε ^ 2) ∧ ν₂.re ≤ -(-κr / 2 * ε ^ 2) ∧ s * ε ≤ ‖ν₁ - ν₂‖ := by
      intro ν₁ ν₂ hν
      obtain ⟨hsep, hr⟩ := hrt ν₁ ν₂ hν
      have hC3 := mul_le_mul_of_nonneg_right hCκ (sq_nonneg ε)
      have hτε : ε * (ε * (C + Bk + 1)) ≤ ε * -τ.re :=
        mul_le_mul_of_nonneg_left (by rw [lt_div_iff₀ (by positivity)] at hετ; linarith) hε.le
      have hκε : -κr / 2 * ε ^ 2 ≤ Bk * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [abs_le.1 hre]) (sq_nonneg ε)
      have hε2 := sq_nonneg ε
      have key : ∀ x y : ℂ, |x.re - ε ^ 2 * κr| ≤ C * ε ^ 3 →
          y.re ≤ ε * τ.re + C * ε ^ 2 →
          x.re ≤ -(-κr / 2 * ε ^ 2) ∧ y.re ≤ -(-κr / 2 * ε ^ 2) := fun x y e1 e2 => by
        have := (abs_le.1 e1).2
        constructor <;> linarith
      rcases hr with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨(key ν₁ ν₂ e1 e2).1, (key ν₁ ν₂ e1 e2).2, hsep⟩
      · exact ⟨(key ν₂ ν₁ e1 e2).2, (key ν₂ ν₁ e1 e2).1, hsep⟩
    have h4' : ε < 2 * (-κr / 2) / (T ^ 3 * b ^ 4 + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h5' : ε < T ^ 2 * (-κr / 2) * s / (128 * K * (K + q₀) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact (e.withN (n p)).stable2_of hω hc1 hc hδ hδz hε hε1 hK0 hb0 hs0 hBn hC hroot hεδ hεT
      h4' h5' (hmK R hR X hX0 hX) hv hμv
  · -- instability
    intro R hR X hX0 hX
    obtain ⟨-, hCκ, h5⟩ := hfin (κr / 2) (by linarith)
    have hCbε : 0 < Cb * ε := mul_pos (by rw [hCb]; positivity) hε
    obtain ⟨y₁, y₂, hy⟩ := exists_roots_two ((ε : ℂ) • S₁ +
      (ε : ℂ) ^ 2 • (e.withN (n p)).Nhat.toBlocks₁₁)
    obtain ⟨hsep, hr⟩ := hrt y₁ y₂ hy
    have hC3 := mul_le_mul_of_nonneg_right hCκ (sq_nonneg ε)
    have key : ∀ x : ℂ, |x.re - ε ^ 2 * κr| ≤ C * ε ^ 3 → κr / 2 * ε ^ 2 ≤ x.re :=
      fun x e1 => by
        have := (abs_le.1 e1).1
        linarith
    have hεR' : 6 * d₀⁻¹ * (ε * g) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hεR
      linarith
    have hεf : ε < T ^ 2 * (κr / 2) * s / (512 * K * (K + q₀) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    rcases hr with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact (e.withN (n p)).unstable2_of hω hc1 hc hd₀ hd₀z hε hε1.le hK0 hb0 (by linarith) hs0
        hBn hC hεR' hy (key y₁ e1) hsep hεT hεs hεf (hmK R hR X hX0 hX)
    · exact (e.withN (n p)).unstable2_of hω hc1 hc hd₀ hd₀z hε hε1.le hK0 hb0 (by linarith) hs0
        hBn hC hεR' (fun z => (hy z).trans (mul_comm _ _)) (key y₂ e1)
        (by rwa [norm_sub_rev] at hsep)
        hεT hεs hεf (hmK R hR X hX0 hX)

/-- **The corrected threshold, uniform in the second-order damping** (five-types conclusion 4).
In the setting of `tip_threshold`, let the second-order coefficients `n(σ₂)` depend continuously
on `σ₂ ∈ [a, b]` with `Re κ₂(σ₂) = c − σ₂` (`κ₂ = tipCoeff S₁ N̂(σ₂)₁₁`; `tipCoeff_sub_smul_one`
for a damping `−ε²σ₂ I` of the cluster). There are `C_b` and `ε₀ > 0` such that for all
`0 < ε < ε₀` and `σ₂ ∈ [a, b]` with `|c − σ₂| ≥ C_b ε`, the sign of `x + χx² − 1` decides
(`σ = εG/2 + ε²σ₂`, `ε₁ = 2σ/G`, `χ = ε₁²c/σ`, `x = ε/ε₁`): `< 0` gives `|μ| < 1` for every
Floquet multiplier, `> 0` a multiplier `|μ| > 1`. So the Floquet threshold in `σ₂` is
`c + O(ε)`, uniformly on `[a, b]`, and `x + χx² = 1` locates it with `O(ε)` relative error in the
correction `χx²` (`tip_unif`, `growth_eq`). -/
@[tmio T, powerlib_foundation] theorem tip_threshold_unif (hω : 0 < e.ω) {c : ℂ}
    (hc1 : ‖c‖ = 1) (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0)
    {n : ℝ → β → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} (hn : ∀ b ∈ e.K₂, Continuous fun σ₂ => n σ₂ b)
    {G c₂ a b : ℝ} (hG : 0 < G)
    (hκ : ∀ σ₂ ∈ Icc a b,
      (tipCoeff e.Mhat.toBlocks₁₁ (e.withN (n σ₂)).Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∃ Cb ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ σ₂ ∈ Icc a b, Cb * ε ≤ |c₂ - σ₂| →
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((e.withN (n σ₂)).sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((e.withN (n σ₂)).sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  obtain ⟨Cb, ε₀, hε₀, h⟩ := e.tip_unif hω hc1 hc hrest hdet htr hn isCompact_Icc CR
  refine ⟨Cb, min ε₀ (G / (2 * (|a| + |b|) + 1)), lt_min hε₀ (by positivity),
    fun ε hε hεε σ₂ hσ₂ hband σ hσ => ?_⟩
  have hεG : ε * (2 * (|a| + |b|) + 1) < G := by
    have := hεε.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have hσ₂b : |σ₂| ≤ |a| + |b| := by
    rcases hσ₂ with ⟨h1, h2⟩
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  -- `σ(x + χx² − 1) = ε²(c − σ₂)` with `σ > 0`
  have hσ0 : 0 < σ := by
    have h1 : -(ε * |σ₂|) ≤ ε * σ₂ := by
      have := neg_abs_le σ₂
      nlinarith
    have h2 : ε * |σ₂| ≤ ε * (|a| + |b|) := mul_le_mul_of_nonneg_left hσ₂b hε.le
    have h3 : 0 < G / 2 + ε * σ₂ := by nlinarith
    rw [hσ, show ε * G / 2 + ε ^ 2 * σ₂ = ε * (G / 2 + ε * σ₂) by ring]
    exact mul_pos hε h3
  have he : σ * (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 - 1) =
      ε ^ 2 * (c₂ - σ₂) := by
    rw [← growth_eq hσ0.ne' hG.ne' ε c₂, hσ]
    ring
  obtain ⟨hS, hU⟩ := h ε hε (hεε.trans_le (min_le_left _ _)) σ₂ hσ₂
  have hε2 : 0 < ε ^ 2 := by positivity
  refine ⟨fun hx => hS ?_, fun hx => hU ?_⟩
  · have h1 := mul_neg_of_pos_of_neg hσ0 (sub_neg.2 hx)
    rw [he] at h1
    have h2 : c₂ - σ₂ < 0 := by
      by_contra h3
      exact absurd h1 (not_lt.2 (mul_nonneg hε2.le (by linarith)))
    rw [abs_of_neg h2] at hband
    rw [hκ σ₂ hσ₂]
    linarith
  · have h1 := mul_pos hσ0 (sub_pos.2 hx)
    rw [he] at h1
    have h2 : 0 < c₂ - σ₂ := pos_of_mul_pos_right h1 hε2.le
    rw [abs_of_pos h2] at hband
    rw [hκ σ₂ hσ₂]
    exact hband

/-- **The corrected threshold on a compact range avoiding `c`.** In the setting of
`tip_threshold_unif`, if `c ∉ [a, b]`, a single `ε₀ > 0` serves every `σ₂ ∈ [a, b]`: for
`0 < ε < ε₀` the sign of `x + χx² − 1` decides Floquet stability (`tip_threshold_unif` with
`ε < dist(c, [a, b])/C_b`). -/
@[tmio T, powerlib_foundation] theorem tip_threshold_compact (hω : 0 < e.ω) {c : ℂ}
    (hc1 : ‖c‖ = 1) (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0)
    {n : ℝ → β → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} (hn : ∀ b ∈ e.K₂, Continuous fun σ₂ => n σ₂ b)
    {G c₂ a b : ℝ} (hG : 0 < G) (hc₂ : c₂ ∉ Icc a b)
    (hκ : ∀ σ₂ ∈ Icc a b,
      (tipCoeff e.Mhat.toBlocks₁₁ (e.withN (n σ₂)).Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ σ₂ ∈ Icc a b,
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((e.withN (n σ₂)).sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((e.withN (n σ₂)).sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  obtain ⟨Cb, ε₀, hε₀, h⟩ := e.tip_threshold_unif hω hc1 hc hrest hdet htr hn hG hκ CR
  -- `|c − σ₂| ≥ d > 0` on `[a, b]`
  obtain ⟨d, hd, hdσ⟩ : ∃ d > 0, ∀ σ₂ ∈ Icc a b, d ≤ |c₂ - σ₂| := by
    rcases (not_and_or.1 (show ¬(a ≤ c₂ ∧ c₂ ≤ b) from hc₂)) with h1 | h1
    · exact ⟨a - c₂, by linarith, fun σ₂ hσ₂ => by
        rw [abs_sub_comm, abs_of_pos (by linarith [hσ₂.1])]; linarith [hσ₂.1]⟩
    · exact ⟨c₂ - b, by linarith, fun σ₂ hσ₂ => by
        rw [abs_of_pos (by linarith [hσ₂.2])]; linarith [hσ₂.2]⟩
  refine ⟨min ε₀ (d / (|Cb| + 1)), lt_min hε₀ (by positivity),
    fun ε hε hεε σ₂ hσ₂ => h ε hε (hεε.trans_le (min_le_left _ _)) σ₂ hσ₂ ?_⟩
  have h1 : ε < d / (|Cb| + 1) := hεε.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h1
  have h2 : Cb * ε ≤ |Cb| * ε := mul_le_mul_of_nonneg_right (le_abs_self Cb) hε.le
  linarith [hdσ σ₂ hσ₂]

end Data

end powerlib.ParametricResonance.SecondOrderAveraging
