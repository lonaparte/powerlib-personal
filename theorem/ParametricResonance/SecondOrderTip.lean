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
* Uniform: the eigenvalues `λ(p)`, the first-order harmonics `m(p)` and the second-order
  harmonics `n(p)` vary continuously over a compact set `S` (`Data.fam`; `ω` fixed, one resonance
  pattern of `λ(p)` on `S`). There are `C_b`, `ε₀ > 0` with `Re κ₂(p) ≤ −C_bε` ⇒ every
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
  `continuousOn_tipCoeff` (continuous on `tr S₁ ≠ 0`), `exists_lower_unif` (finitely many
  continuous positive functions are `≥ δ > 0` on a compact set), `tipCoeff_sub_smul_one`,
  `slow_roots` (uniform over a compact set of `S₂`), `tip_est`,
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

/-- `κ₂ = tipCoeff S₁ S₂` is continuous in `(S₁, S₂)` where `tr S₁ ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem continuousOn_tipCoeff :
    ContinuousOn (fun S : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      tipCoeff S.1 S.2) {S | S.1.trace ≠ 0} := by
  show ContinuousOn (fun S : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
    S.2.trace - (S.1 * S.2).trace / S.1.trace) _
  exact (continuous_snd.matrix_trace.continuousOn).sub
    ((continuous_fst.matrix_mul continuous_snd).matrix_trace.continuousOn.div
      continuous_fst.matrix_trace.continuousOn fun S hS => hS)

/-- **A uniform positive lower bound on a compact set.** Finitely many functions `g_i`, continuous
and positive on a compact set `S`, are `≥ δ > 0` on `S` (`Σ_i g_i⁻¹` is bounded on `S`). -/
@[tmio T, powerlib_foundation] theorem exists_lower_unif {κ P : Type*} [Fintype κ]
    [TopologicalSpace P] {S : Set P} (hS : IsCompact S) {g : κ → P → ℝ}
    (hg : ∀ i, ContinuousOn (g i) S) (hpos : ∀ i, ∀ p ∈ S, 0 < g i p) :
    ∃ δ > 0, ∀ i, ∀ p ∈ S, δ ≤ g i p := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (continuousOn_finsetSum Finset.univ
    fun i _ => (hg i).inv₀ fun p hp => (hpos i p hp).ne')
  refine ⟨(|B| + 1)⁻¹, by positivity, fun i p hp => ?_⟩
  have h1 : (g i p)⁻¹ ≤ ∑ j, (g j p)⁻¹ :=
    Finset.single_le_sum (f := fun j => (g j p)⁻¹) (fun j _ => (inv_pos.2 (hpos j p hp)).le)
      (Finset.mem_univ i)
  have h2 : ∑ j, (g j p)⁻¹ ≤ B := (Real.le_norm_self _).trans
    (by simpa only [Finset.sum_apply, Pi.inv_apply] using hB p hp)
  rw [inv_le_comm₀ (by positivity) (hpos i p hp)]
  linarith [le_abs_self B]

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
`τ = tr S₁ ≠ 0` for every pair `(S₁, S₂)` of a compact set `𝒦`, the two roots of `εS₁ + ε²S₂` are
`ε²κ₂ + O(ε³)` and `ετ + O(ε²)` (`κ₂ = tipCoeff S₁ S₂`) with one constant for all `(S₁, S₂) ∈ 𝒦`
and `0 < ε ≤ ε₀` (`small_root`; its coefficients are continuous on `𝒦` and `|τ|` is bounded below
there). -/
@[tmio T, powerlib_foundation] theorem slow_roots
    {𝒦 : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)} (h𝒦 : IsCompact 𝒦)
    (hdet : ∀ S ∈ 𝒦, S.1.det = 0) (htr : ∀ S ∈ 𝒦, S.1.trace ≠ 0) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ S ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((ε : ℂ) • S.1 + (ε : ℂ) ^ 2 • S.2)).det = (z - ν₁) * (z - ν₂)) →
      (‖ν₁ - (ε : ℂ) ^ 2 * tipCoeff S.1 S.2‖ ≤ C * ε ^ 3 ∧ ‖ν₂ - ε * S.1.trace‖ ≤ C * ε ^ 2) ∨
      (‖ν₂ - (ε : ℂ) ^ 2 * tipCoeff S.1 S.2‖ ≤ C * ε ^ 3 ∧ ‖ν₁ - ε * S.1.trace‖ ≤ C * ε ^ 2) := by
  have hk : ContinuousOn (fun S : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      tipCoeff S.1 S.2) 𝒦 := continuousOn_tipCoeff.mono fun S hS => htr S hS
  have hτ : Continuous fun S : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      S.1.trace := continuous_fst.matrix_trace
  have htc : Continuous fun S : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      S.2.trace := continuous_snd.matrix_trace
  have hdc : Continuous fun S : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      S.2.det := continuous_snd.matrix_det
  obtain ⟨t, ht0, ht⟩ := exists_lower_unif (κ := Unit) h𝒦 (g := fun _ S => ‖S.1.trace‖)
    (fun _ => hτ.norm.continuousOn) fun _ S hS => norm_pos_iff.2 (htr S hS)
  obtain ⟨a, ha⟩ := h𝒦.exists_bound_of_continuousOn htc.continuousOn
  obtain ⟨b, hb⟩ := h𝒦.exists_bound_of_continuousOn
    ((hτ.continuousOn.mul hk).norm.add hdc.norm.continuousOn)
  obtain ⟨g, hg⟩ := h𝒦.exists_bound_of_continuousOn (hdc.continuousOn.sub (hk.mul htc.continuousOn))
  set a' := |a| with ha'
  set b' := |b| with hb'
  set g' := |g| with hg'
  refine ⟨max (2 * (g' + 16 * b' ^ 2 / t ^ 2) / t) (a' + 4 * b' / t), min 1 (t / (2 * (a' + 1))),
    by positivity, fun S hS ε hε hε0 ν₁ ν₂ h => ?_⟩
  have htS : t ≤ ‖S.1.trace‖ := ht () S hS
  have hτS : 0 < ‖S.1.trace‖ := ht0.trans_le htS
  have haS : ‖S.2.trace‖ ≤ a' := (ha S hS).trans (le_abs_self _)
  have hbS : ‖S.1.trace * tipCoeff S.1 S.2‖ + ‖S.2.det‖ ≤ b' :=
    (Real.le_norm_self _).trans ((hb S hS).trans (le_abs_self _))
  have hgS : ‖S.2.det - tipCoeff S.1 S.2 * S.2.trace‖ ≤ g' := (hg S hS).trans (le_abs_self _)
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hεa : ε * a' ≤ ‖S.1.trace‖ / 2 := by
    have h1 : ε ≤ t / (2 * (a' + 1)) := hε0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg a]
  obtain ⟨hsum, hprod⟩ := slow_sum_prod (hdet S hS) (htr S hS) h
  have hb0 : 0 ≤ b' := abs_nonneg _
  have hg0 : 0 ≤ g' := abs_nonneg _
  -- the constants of `small_root` at `‖τ‖ ≥ t`
  have hm1 : 2 * (g' + 16 * b' ^ 2 / ‖S.1.trace‖ ^ 2) / ‖S.1.trace‖ ≤
      2 * (g' + 16 * b' ^ 2 / t ^ 2) / t := by
    gcongr
  have hm2 : a' + 4 * b' / ‖S.1.trace‖ ≤ a' + 4 * b' / t := by gcongr
  have hC1 := (hm1.trans (le_max_left (2 * (g' + 16 * b' ^ 2 / t ^ 2) / t)
    (a' + 4 * b' / t)))
  have hC2 := (hm2.trans (le_max_right (2 * (g' + 16 * b' ^ 2 / t ^ 2) / t)
    (a' + 4 * b' / t)))
  have hε3 := pow_pos hε 3
  have hε2 := pow_pos hε 2
  rcases le_total ‖ν₁‖ ‖ν₂‖ with hle | hle
  · obtain ⟨h1, h2⟩ := small_root hε hε1 rfl hτS haS hbS hgS hεa hsum hprod hle
    exact Or.inl ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩
  · obtain ⟨h1, h2⟩ := small_root hε hε1 rfl hτS haS hbS hgS hεa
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

/-- **The tip roots, uniformly over a compact family.** If `det S₁ = 0` and `τ = tr S₁ ≠ 0` for
every pair `(S₁, S₂)` of a compact set `𝒦`, there are `C ≥ 0` and `ε₀ > 0` such that for every
`(S₁, S₂) ∈ 𝒦` and `0 < ε ≤ ε₀` the two roots of `εS₁ + ε²S₂` are `|τ|ε/2` apart, one of them
has `|Re ν − ε² Re κ₂| ≤ Cε³` and the other `Re ν' ≤ ε Re τ + Cε²` (`κ₂ = tipCoeff S₁ S₂`;
`slow_roots`, `tip_est`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_unif
    {𝒦 : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)} (h𝒦 : IsCompact 𝒦)
    (hdet : ∀ S ∈ 𝒦, S.1.det = 0) (htr : ∀ S ∈ 𝒦, S.1.trace ≠ 0) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S.1 + (ε : ℂ) ^ 2 • S.2)).det =
        (z - ν₁) * (z - ν₂)) →
      ‖S.1.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ ∧
        ((|ν₁.re - ε ^ 2 * (tipCoeff S.1 S.2).re| ≤ C * ε ^ 3 ∧
            ν₂.re ≤ ε * S.1.trace.re + C * ε ^ 2) ∨
          (|ν₂.re - ε ^ 2 * (tipCoeff S.1 S.2).re| ≤ C * ε ^ 3 ∧
            ν₁.re ≤ ε * S.1.trace.re + C * ε ^ 2)) := by
  obtain ⟨C, ε₁, hε₁, h⟩ := slow_roots h𝒦 hdet htr
  obtain ⟨Bκ, hBκ⟩ := h𝒦.exists_bound_of_continuousOn
    (continuousOn_tipCoeff.mono fun S hS => htr S hS)
  obtain ⟨t, ht0, ht⟩ := exists_lower_unif (κ := Unit) h𝒦 (g := fun _ S => ‖S.1.trace‖)
    (fun _ => continuous_fst.matrix_trace.norm.continuousOn)
    fun _ S hS => norm_pos_iff.2 (htr S hS)
  refine ⟨|C|, min ε₁ (min 1 (t / (2 * (|Bκ| + 2 * |C|) + 1))), abs_nonneg C,
    lt_min hε₁ (lt_min one_pos (by positivity)), fun S hS ε hε hεε ν₁ ν₂ hν => ?_⟩
  have hε1 : ε ≤ 1 := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε ≤ t / (2 * (|Bκ| + 2 * |C|) + 1) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hεs
  have htS : t ≤ ‖S.1.trace‖ := ht () S hS
  have hκ : ‖tipCoeff S.1 S.2‖ ≤ |Bκ| := (hBκ S hS).trans (le_abs_self _)
  have hsep : ε * (‖tipCoeff S.1 S.2‖ + 2 * |C|) ≤ ‖S.1.trace‖ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hκ hε.le]
  have hCa : ∀ x : ℝ, 0 ≤ x → C * x ≤ |C| * x := fun x hx =>
    mul_le_mul_of_nonneg_right (le_abs_self C) hx
  rcases h S hS ε hε (hεε.trans (min_le_left _ _)) ν₁ ν₂ hν with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨e1, e2, e3⟩ := tip_est hε hε1 (abs_nonneg C) (h₁.trans (hCa _ (by positivity)))
      (h₂.trans (hCa _ (by positivity))) hsep
    exact ⟨e3, Or.inl ⟨e1, e2⟩⟩
  · obtain ⟨e1, e2, e3⟩ := tip_est hε hε1 (abs_nonneg C) (h₁.trans (hCa _ (by positivity)))
      (h₂.trans (hCa _ (by positivity))) hsep
    exact ⟨by rwa [norm_sub_rev], Or.inr ⟨e1, e2⟩⟩

/-- **The tip roots contract.** If `det S₁ = 0`, `Re tr S₁ < 0` and `Re κ₂ < 0`
(`κ₂ = tipCoeff S₁ S₂`), then for all small `ε > 0` both roots of `εS₁ + ε²S₂` have real part
`≤ ε² Re κ₂/2` and are `|tr S₁|ε/2` apart (`tip_roots_unif` for `𝒦 = {(S₁, S₂)}`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_neg {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace.re < 0) (hκ : (tipCoeff S₁ S₂).re < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) →
      ν₁.re ≤ -(-(tipCoeff S₁ S₂).re / 2 * ε ^ 2) ∧ ν₂.re ≤ -(-(tipCoeff S₁ S₂).re / 2 * ε ^ 2) ∧
        ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  have hτ : S₁.trace ≠ 0 := fun h => by rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := tip_roots_unif (isCompact_singleton (x := (S₁, S₂)))
    (fun _ h => by rw [mem_singleton_iff.1 h]; exact hdet)
    (fun _ h => by rw [mem_singleton_iff.1 h]; exact hτ)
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
  obtain ⟨hsep, hroots⟩ := h (S₁, S₂) (mem_singleton _) ε hε0 hεe ν₁ ν₂ hν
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
the other root (`tip_roots_unif` for `𝒦 = {(S₁, S₂)}`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_pos {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) (hκ : 0 < (tipCoeff S₁ S₂).re) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) ∧
      (tipCoeff S₁ S₂).re / 2 * ε ^ 2 ≤ ν₁.re ∧ ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := tip_roots_unif (isCompact_singleton (x := (S₁, S₂)))
    (fun _ h => by rw [mem_singleton_iff.1 h]; exact hdet)
    (fun _ h => by rw [mem_singleton_iff.1 h]; exact htr)
  set κ₂ := tipCoeff S₁ S₂
  filter_upwards [Ioc_mem_nhdsGT hε₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ₂.re / (2 * C + 1) by positivity)]
    with ε ⟨hε0, hεe⟩ ⟨_, hεk⟩
  rw [lt_div_iff₀ (by positivity)] at hεk
  have hk3 := mul_le_mul_of_nonneg_right hεk.le (sq_nonneg ε)
  obtain ⟨y₁, y₂, hy⟩ := exists_roots_two ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)
  obtain ⟨hsep, hroots⟩ := h (S₁, S₂) (mem_singleton _) ε hε0 hεe y₁ y₂ hy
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



/-- One member of the family of `tip_unif`: with the gaps `δ`, `d₀`, the root separation `s`, the
bounds `b`, `K` and the thresholds in `ε` given, `Re κ₂ ≤ −C_b ε` gives `|μ| < 1` for every
eigenvalue of `X` and `Re κ₂ ≥ C_b ε` an eigenvalue `|μ| > 1` (`stable2_of`, `unstable2_of`). -/
@[tmio T, powerlib_foundation] private theorem tip_point (e : Data (Fin 2 ⊕ Z) α β)
    (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c) {T q₀ : ℝ}
    (hT : T = 2 * Real.pi / e.ω) {δ d₀ ε K b s C Bk r₀ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ ≤ 1 - δ) (hd₀ : 0 < d₀)
    (hd₀z : ∀ z, d₀ ≤ ‖c - cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖)
    (hε : 0 < ε) (hε1 : ε < 1) (hK : 0 ≤ K) (hb : 0 ≤ b) (hs : 0 < s) (hC0 : 0 ≤ C)
    (hq₀ : q₀ = T * b + T ^ 2 * b ^ 2 / 2) (hBn : ‖e.slow ε‖ ≤ ε * b)
    (hC : ‖e.nearId ε 0 - 1‖ ≤ 1 / 2)
    (hκB : |(tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re| ≤ Bk)
    (hrt : ∀ ν₁ ν₂ : ℂ, (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((ε : ℂ) • e.Mhat.toBlocks₁₁ + (ε : ℂ) ^ 2 • e.Nhat.toBlocks₁₁)).det =
        (z - ν₁) * (z - ν₂)) →
      ‖e.Mhat.toBlocks₁₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ ∧
        ((|ν₁.re - ε ^ 2 * (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re| ≤ C * ε ^ 3 ∧
            ν₂.re ≤ ε * e.Mhat.toBlocks₁₁.trace.re + C * ε ^ 2) ∨
          (|ν₂.re - ε ^ 2 * (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re| ≤ C * ε ^ 3 ∧
            ν₁.re ≤ ε * e.Mhat.toBlocks₁₁.trace.re + C * ε ^ 2)))
    (hts : s ≤ ‖e.Mhat.toBlocks₁₁.trace‖ / 2) (hr₀ : r₀ ≤ -e.Mhat.toBlocks₁₁.trace.re)
    (hEn : ‖c‖ + ‖diagonal fun z => cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ ≤ 2)
    (hεδ : ε < δ / (2 * K + q₀ + 1)) (hεT : ε < 1 / (2 * T * b + 1))
    (hετ : ε < r₀ / (C + Bk + 1)) (hεR : ε < 1 / (6 * d₀⁻¹ * (2 * K + q₀ * 2) + 1))
    (hεs : ε < T * s / (32 * K + 1)) {X : Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ}
    (hm : ‖X * e.nearId ε 0 - e.nearId ε 0 *
      NormedSpace.exp ((2 * Real.pi / e.ω) • diagonal e.lam) * e.flow2 ε (2 * Real.pi / e.ω)‖ ≤
        K * ε ^ 3) :
    ((tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re ≤
        -((2 * C + (T ^ 3 * b ^ 4 + 2) + 2 * (512 * K * (K + q₀) + 2) / (T ^ 2 * s)) * ε) →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    ((2 * C + (T ^ 3 * b ^ 4 + 2) + 2 * (512 * K * (K + q₀) + 2) / (T ^ 2 * s)) * ε ≤
        (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re →
      ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X *ᵥ v = μ • v ∧ 1 < ‖μ‖) := by
  subst hT hq₀
  set T := 2 * Real.pi / e.ω with hT
  have hT0 : 0 < T := by positivity
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := by positivity
  have hKK : 0 ≤ K * (K + q₀) := mul_nonneg hK (add_nonneg hK hq₀0)
  have hTs : 0 < T ^ 2 * s := by positivity
  set L := 2 * (512 * K * (K + q₀) + 2) / (T ^ 2 * s) with hL
  have hL0 : 0 ≤ L := by positivity
  have hLm : L * (T ^ 2 * s) = 2 * (512 * K * (K + q₀) + 2) := div_mul_cancel₀ _ hTs.ne'
  set Cb := 2 * C + (T ^ 3 * b ^ 4 + 2) + L with hCb
  have hT3 : 0 ≤ T ^ 3 * b ^ 4 := by positivity
  set τ := e.Mhat.toBlocks₁₁.trace with hτ
  set κr := (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re with hκr
  have hre := abs_le.1 hκB
  have hBk : 0 ≤ Bk := (abs_nonneg _).trans hκB
  have hn1 : 0 ≤ C * ε := mul_nonneg hC0 hε.le
  have hn2 : 0 ≤ T ^ 3 * b ^ 4 * ε := mul_nonneg hT3 hε.le
  have hn3 : 0 ≤ L * ε := mul_nonneg hL0 hε.le
  have hn4 : 0 ≤ K * (K + q₀) * ε := mul_nonneg hKK hε.le
  have hCbε : Cb * ε = 2 * C * ε + (T ^ 3 * b ^ 4 + 2) * ε + L * ε := by rw [hCb]; ring
  have hfin : ∀ κ : ℝ, Cb * ε ≤ 2 * κ →
      ε * (T ^ 3 * b ^ 4 + 1) < 2 * κ ∧ C * ε ≤ κ ∧
        ε * (512 * K * (K + q₀) + 1) < T ^ 2 * κ * s := fun κ hκ => by
    have h1 : L * ε * (T ^ 2 * s) ≤ Cb * ε * (T ^ 2 * s) :=
      mul_le_mul_of_nonneg_right (by linarith) hTs.le
    have h2 : Cb * ε * (T ^ 2 * s) ≤ 2 * κ * (T ^ 2 * s) := mul_le_mul_of_nonneg_right hκ hTs.le
    have h3 : L * ε * (T ^ 2 * s) = 2 * (512 * K * (K + q₀) + 2) * ε := by
      rw [mul_right_comm, hLm]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hsε := mul_le_mul_of_nonneg_right hts hε.le
  refine ⟨fun hneg μ v hv hμv => ?_, fun hpos => ?_⟩
  · -- stability
    obtain ⟨h4, hCκ, h5⟩ := hfin (-κr / 2) (by linarith)
    have hroot : ∀ ν₁ ν₂ : ℂ, (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((ε : ℂ) • e.Mhat.toBlocks₁₁ + (ε : ℂ) ^ 2 • e.Nhat.toBlocks₁₁)).det =
          (z - ν₁) * (z - ν₂)) →
        ν₁.re ≤ -(-κr / 2 * ε ^ 2) ∧ ν₂.re ≤ -(-κr / 2 * ε ^ 2) ∧ s * ε ≤ ‖ν₁ - ν₂‖ := by
      intro ν₁ ν₂ hν
      obtain ⟨hsep, hr⟩ := hrt ν₁ ν₂ hν
      have hC3 := mul_le_mul_of_nonneg_right hCκ (sq_nonneg ε)
      have hτε : ε * (ε * (C + Bk + 1)) ≤ ε * -τ.re :=
        mul_le_mul_of_nonneg_left (by rw [lt_div_iff₀ (by positivity)] at hετ; linarith) hε.le
      have hκε : -κr / 2 * ε ^ 2 ≤ Bk * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
      have hε2 := sq_nonneg ε
      have key : ∀ x y : ℂ, |x.re - ε ^ 2 * κr| ≤ C * ε ^ 3 →
          y.re ≤ ε * τ.re + C * ε ^ 2 →
          x.re ≤ -(-κr / 2 * ε ^ 2) ∧ y.re ≤ -(-κr / 2 * ε ^ 2) := fun x y e1 e2 => by
        have := (abs_le.1 e1).2
        constructor <;> linarith
      rcases hr with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨(key ν₁ ν₂ e1 e2).1, (key ν₁ ν₂ e1 e2).2, by linarith⟩
      · exact ⟨(key ν₂ ν₁ e1 e2).2, (key ν₂ ν₁ e1 e2).1, by linarith⟩
    have h4' : ε < 2 * (-κr / 2) / (T ^ 3 * b ^ 4 + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h5' : ε < T ^ 2 * (-κr / 2) * s / (128 * K * (K + q₀) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact e.stable2_of hω hc1 hc hδ hδz hε hε1 hK hb hs hBn hC hroot hεδ hεT h4' h5' hm hv hμv
  · -- instability
    obtain ⟨-, hCκ, h5⟩ := hfin (κr / 2) (by linarith)
    obtain ⟨y₁, y₂, hy⟩ := exists_roots_two ((ε : ℂ) • e.Mhat.toBlocks₁₁ +
      (ε : ℂ) ^ 2 • e.Nhat.toBlocks₁₁)
    obtain ⟨hsep, hr⟩ := hrt y₁ y₂ hy
    have hC3 := mul_le_mul_of_nonneg_right hCκ (sq_nonneg ε)
    have key : ∀ x : ℂ, |x.re - ε ^ 2 * κr| ≤ C * ε ^ 3 → κr / 2 * ε ^ 2 ≤ x.re :=
      fun x e1 => by
        have := (abs_le.1 e1).1
        linarith
    have hεR' : 6 * d₀⁻¹ * (ε * (2 * K + q₀ * (‖c‖ + ‖diagonal fun z =>
        cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖))) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hεR
      have h1 := mul_le_mul_of_nonneg_left hEn hq₀0
      have h2 : 0 ≤ 6 * d₀⁻¹ * ε := by positivity
      have h3 := mul_le_mul_of_nonneg_left (show 2 * K + q₀ * (‖c‖ + ‖diagonal fun z =>
        cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖) ≤ 2 * K + q₀ * 2 by linarith) h2
      have e1 : 6 * d₀⁻¹ * (ε * (2 * K + q₀ * (‖c‖ + ‖diagonal fun z =>
          cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖))) =
          6 * d₀⁻¹ * ε * (2 * K + q₀ * (‖c‖ + ‖diagonal fun z =>
          cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖)) := by ring
      have e2 : 6 * d₀⁻¹ * ε * (2 * K + q₀ * 2) = ε * (6 * d₀⁻¹ * (2 * K + q₀ * 2)) := by ring
      linarith
    have hεf : ε < T ^ 2 * (κr / 2) * s / (512 * K * (K + q₀) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    rcases hr with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact e.unstable2_of hω hc1 hc hd₀ hd₀z hε hε1.le hK hb (by linarith) hs
        hBn hC hεR' hy (key y₁ e1) (by linarith) hεT hεs hεf hm
    · exact e.unstable2_of hω hc1 hc hd₀ hd₀z hε hε1.le hK hb (by linarith) hs
        hBn hC hεR' (fun z => (hy z).trans (mul_comm _ _)) (key y₂ e1)
        (by rw [norm_sub_rev] at hsep; linarith) hεT hεs hεf hm

/-- **Floquet stability and instability at a tongue tip, uniformly over a compact family.** Let the
eigenvalues `λ(p)` and the coefficients `m_a(p)`, `n_b(p)` of a family (`fam`) depend continuously
on `p` with a fixed resonance pattern, and let `S` be compact. For every `p ∈ S` let the cluster be
as in `modal_stable2` (`e^{Tλ_i(p)} = c(p)`, `|c(p)| = 1`, stable rest) at a first-order tip
(`det S₁(p) = 0`, `Re tr S₁(p) < 0`, `S₁ = M̂₁₁`), and `κ₂(p) = tipCoeff S₁(p) N̂(p)₁₁`. There are
`C_b` and `ε₀ > 0` such that for all `0 < ε < ε₀` and `p ∈ S`: `Re κ₂(p) ≤ −C_b ε` gives
`|μ| < 1` for every Floquet multiplier, `Re κ₂(p) ≥ C_b ε` a multiplier `|μ| > 1`
(`monodromy_family`, `tip_roots_unif`, `stable2_of`, `unstable2_of`; every constant is bounded
over `S`, the gaps of the rest and `|tr S₁|` below by `exists_lower_unif`). -/
@[tmio T, powerlib_foundation] theorem tip_unif {P : Type*} [TopologicalSpace P]
    {lam : P → Fin 2 ⊕ Z → ℂ} {K : Finset α} {f : α → ℤ}
    {m : P → α → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} {K₂ : Finset β} {f₂ : β → ℤ}
    {n : P → β → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} {ω : ℝ} (hω : 0 < ω) (hlam : Continuous lam)
    (hm : ∀ a ∈ K, Continuous fun p => m p a) (hn : ∀ b ∈ K₂, Continuous fun p => n p b)
    (hres : ∀ (k : ℤ) i j p q, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {S : Set P} (hS : IsCompact S) {c : P → ℂ} (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace.re < 0) (CR : ℝ) :
    ∃ Cb ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ p ∈ S,
      ((tipCoeff (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁
          (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁).re ≤ -(Cb * ε) →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((fam lam K f m K₂ f₂ n ω p).sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (Cb * ε ≤ (tipCoeff (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁
          (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁).re →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((fam lam K f m K₂ f₂ n ω p).sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  set T := 2 * Real.pi / ω with hT
  have hT0 : 0 < T := by positivity
  -- continuity of the data
  have hMh : Continuous fun p => (fam lam K f m K₂ f₂ n ω p).Mhat := continuous_Mhat hm hres
  have hNh : Continuous fun p => (fam lam K f m K₂ f₂ n ω p).Nhat :=
    continuous_Nhat hlam hm hn hres
  have hS₁ : Continuous fun p => (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁ :=
    continuous_matrix fun i j => hMh.matrix_elem (Sum.inl i) (Sum.inl j)
  have hS₂ : Continuous fun p => (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁ :=
    continuous_matrix fun i j => hNh.matrix_elem (Sum.inl i) (Sum.inl j)
  have hτ : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace ≠ 0 := fun p hp h => by
    have := htr p hp
    rw [h, Complex.zero_re] at this
    exact lt_irrefl 0 this
  have hEc : ∀ i, Continuous fun p => cexp ((T : ℂ) * lam p i) := fun i =>
    Complex.continuous_exp.comp (continuous_const.mul ((continuous_apply i).comp hlam))
  have hnr : ∀ p ∈ S, ∀ z, cexp ((T : ℂ) * lam p (Sum.inr z)) ≠ c p := fun p hp z h => by
    have := hrest p hp z
    rw [h, hc1 p hp] at this
    exact lt_irrefl 1 this
  -- the gaps, uniformly over `S`
  obtain ⟨δ, hδ, hδz⟩ := exists_lower_unif hS
    (g := fun z p => 1 - ‖cexp ((T : ℂ) * lam p (Sum.inr z))‖)
    (fun z => (continuous_const.sub (hEc (Sum.inr z)).norm).continuousOn)
    fun z p hp => sub_pos.2 (hrest p hp z)
  obtain ⟨d₀, hd₀, hd₀z⟩ := exists_lower_unif hS
    (g := fun z p => ‖cexp ((T : ℂ) * lam p (Sum.inl 0)) - cexp ((T : ℂ) * lam p (Sum.inr z))‖)
    (fun z => ((hEc (Sum.inl 0)).sub (hEc (Sum.inr z))).norm.continuousOn)
    fun z p hp => norm_pos_iff.2 (by rw [hc p hp 0]; exact sub_ne_zero.2 (hnr p hp z).symm)
  obtain ⟨t₀, ht₀, ht₀p⟩ := exists_lower_unif (κ := Unit) hS
    (g := fun _ p => ‖(fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace‖)
    (fun _ => hS₁.matrix_trace.norm.continuousOn) fun _ p hp => norm_pos_iff.2 (hτ p hp)
  obtain ⟨r₀, hr₀, hr₀p⟩ := exists_lower_unif (κ := Unit) hS
    (g := fun _ p => -(fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace.re)
    (fun _ => (Complex.continuous_re.comp hS₁.matrix_trace).neg.continuousOn)
    fun _ p hp => neg_pos.2 (htr p hp)
  set s := t₀ / 2 with hs
  have hs0 : 0 < s := half_pos ht₀
  -- the roots and the bounds over `S`
  obtain ⟨C, ε₁, hC0, hε₁, hroots⟩ := tip_roots_unif (hS.image (hS₁.prodMk hS₂))
    (fun _ ⟨p, hp, e⟩ => e ▸ hdet p hp) (fun _ ⟨p, hp, e⟩ => e ▸ hτ p hp)
  obtain ⟨Bκ, hBκ⟩ := hS.exists_bound_of_continuousOn (continuousOn_tipCoeff.comp
    (hS₁.prodMk hS₂).continuousOn fun p hp => hτ p hp)
  obtain ⟨BN, hBN⟩ := hS.exists_bound_of_continuousOn (hMh.norm.add hNh.norm).continuousOn
  have hW : Continuous fun p => (fam lam K f m K₂ f₂ n ω p).W 0 :=
    ((continuous_W hlam hm hres).comp (continuous_id.prodMk continuous_const) :)
  have hV : Continuous fun p => (fam lam K f m K₂ f₂ n ω p).V 0 :=
    ((continuous_V hlam hm hn hres).comp (continuous_id.prodMk continuous_const) :)
  obtain ⟨BW, hBW⟩ := hS.exists_bound_of_continuousOn
    ((hW.norm.add hV.norm).add (hW.norm.mul hV.norm)).continuousOn
  obtain ⟨Km, hKm⟩ := monodromy_family hω hlam hm hn hres hS CR
  set K' := |Km| with hK
  have hK0 : 0 ≤ K' := abs_nonneg _
  set b := |BN| with hb
  have hb0 : 0 ≤ b := abs_nonneg _
  set w0 := |BW| with hw0
  have hw00 : 0 ≤ w0 := abs_nonneg _
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := add_nonneg (mul_nonneg hT0.le hb0)
    (div_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg b)) zero_le_two)
  set g := 2 * K' + q₀ * 2 with hg
  have hg0 : 0 ≤ g := by positivity
  set Bk := |Bκ| with hBk
  have hBk0 : 0 ≤ Bk := abs_nonneg _
  -- the thresholds in `ε`
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₁ ∧ ε < 1 ∧ ε < 1 / (2 * w0 + 1) ∧
      ε < δ / (2 * K' + q₀ + 1) ∧ ε < 1 / (2 * T * b + 1) ∧ ε < r₀ / (C + Bk + 1) ∧
      ε < 1 / (6 * d₀⁻¹ * g + 1) ∧ ε < T * s / (32 * K' + 1) := by
    filter_upwards [Ioc_mem_nhdsGT hε₁, Ioo_mem_nhdsGT one_pos,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * w0 + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (2 * K' + q₀ + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * T * b + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ / (C + Bk + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (6 * d₀⁻¹ * g + 1) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < T * s / (32 * K' + 1) by positivity)]
      with ε h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨2 * C + (T ^ 3 * b ^ 4 + 2) + 2 * (512 * K' * (K' + q₀) + 2) / (T ^ 2 * s), ε₀, hε₀,
    fun ε hε hεε p hp => ?_⟩
  obtain ⟨hε1', hε1, hεC, hεδ, hεT, hετ, hεR, hεs⟩ := hsub ⟨hε, hεε⟩
  -- the data at `p`
  have hBn : ‖(fam lam K f m K₂ f₂ n ω p).slow ε‖ ≤ ε * b :=
    ((fam lam K f m K₂ f₂ n ω p).norm_slow_le hε.le hε1.le).trans
      (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans
        ((hBN p hp).trans (le_abs_self _))) hε.le)
  have hw : ‖(fam lam K f m K₂ f₂ n ω p).W 0‖ + ‖(fam lam K f m K₂ f₂ n ω p).V 0‖ +
      ‖(fam lam K f m K₂ f₂ n ω p).W 0‖ * ‖(fam lam K f m K₂ f₂ n ω p).V 0‖ ≤ w0 :=
    (Real.le_norm_self _).trans ((hBW p hp).trans (le_abs_self _))
  have hrt : ∀ ν₁ ν₂ : ℂ, (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((ε : ℂ) • (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁ +
        (ε : ℂ) ^ 2 • (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁)).det =
        (z - ν₁) * (z - ν₂)) →
      ‖(fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ ∧
        ((|ν₁.re - ε ^ 2 * (tipCoeff (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁
              (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁).re| ≤ C * ε ^ 3 ∧
            ν₂.re ≤ ε * (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace.re + C * ε ^ 2) ∨
          (|ν₂.re - ε ^ 2 * (tipCoeff (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁
              (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁).re| ≤ C * ε ^ 3 ∧
            ν₁.re ≤ ε * (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace.re + C * ε ^ 2)) :=
    hroots _ (mem_image_of_mem _ hp) ε hε hε1'
  have hts : t₀ / 2 ≤ ‖(fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace‖ / 2 := by
    have := ht₀p () p hp
    exact (by linarith : t₀ / 2 ≤ ‖(fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace‖ / 2)
  have hδe : ∀ z, ‖cexp ((T : ℂ) * lam p (Sum.inr z))‖ ≤ 1 - δ := fun z => by
    have := hδz z p hp
    linarith
  have hd₀e : ∀ z, d₀ ≤ ‖c p - cexp ((T : ℂ) * lam p (Sum.inr z))‖ := fun z => by
    have := hd₀z z p hp
    rwa [hc p hp 0] at this
  have hEn : ‖c p‖ + ‖diagonal fun z => cexp ((T : ℂ) * lam p (Sum.inr z))‖ ≤ 2 := by
    rw [hc1 p hp, Matrix.linfty_opNorm_diagonal]
    have : ‖fun z => cexp ((T : ℂ) * lam p (Sum.inr z))‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => (hrest p hp z).le
    linarith
  have hpt := fun X : Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ => tip_point
    (fam lam K f m K₂ f₂ n ω p) hω (hc1 p hp) (hc p hp) rfl hδ hδe hd₀ hd₀e hε hε1 hK0 hb0 hs0
    hC0 rfl hBn ((fam lam K f m K₂ f₂ n ω p).nearId_half hε.le hε1.le hw hεC)
    ((Complex.abs_re_le_norm _).trans ((hBκ p hp).trans (le_abs_self _))) hrt hts
    (hr₀p () p hp) hEn hεδ hεT hετ hεR hεs (X := X)
  refine ⟨fun hneg R hR X hX0 hX => (hpt (X T) ?_).1 hneg,
    fun hpos R hR X hX0 hX => (hpt (X T) ?_).2 hpos⟩ <;>
  exact (hKm p hp ε hε.le hε1.le R hR X hX0 hX).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self Km).trans_eq hK.symm) (by positivity))

/-- **The corrected threshold, uniformly over a compact family** (five-types conclusion 4). In the
setting of `tip_unif`, let `Re κ₂(p) = c(p) − σ₂(p)` on `S` with `σ₂` continuous on `S`
(`κ₂(p) = tipCoeff S₁(p) N̂(p)₁₁`; `tipCoeff_sub_smul_one` for a damping `−ε²σ₂ I` of the
cluster). There are `C_b` and `ε₀ > 0` such that for all `0 < ε < ε₀` and `p ∈ S` with
`|c(p) − σ₂(p)| ≥ C_b ε`, the sign of `x + χx² − 1` decides (`σ = εG/2 + ε²σ₂(p)`, `ε₁ = 2σ/G`,
`χ = ε₁²c(p)/σ`, `x = ε/ε₁`): `< 0` gives `|μ| < 1` for every Floquet multiplier, `> 0` a
multiplier `|μ| > 1`. For `p = σ₂ ∈ [a, b]` and a constant `c` the Floquet threshold in `σ₂` is
`c + O(ε)` uniformly on `[a, b]`, and `x + χx² = 1` locates it with `O(ε)` relative error in the
correction `χx²` (`tip_unif`, `growth_eq`). -/
@[tmio T, powerlib_foundation] theorem tip_threshold_unif {P : Type*} [TopologicalSpace P]
    {lam : P → Fin 2 ⊕ Z → ℂ} {K : Finset α} {f : α → ℤ}
    {m : P → α → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} {K₂ : Finset β} {f₂ : β → ℤ}
    {n : P → β → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} {ω : ℝ} (hω : 0 < ω) (hlam : Continuous lam)
    (hm : ∀ a ∈ K, Continuous fun p => m p a) (hn : ∀ b ∈ K₂, Continuous fun p => n p b)
    (hres : ∀ (k : ℤ) i j p q, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {S : Set P} (hS : IsCompact S) {c : P → ℂ} (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace.re < 0) {G : ℝ}
    (hG : 0 < G) {σ₂ c₂ : P → ℝ} (hσ₂ : ContinuousOn σ₂ S)
    (hκ : ∀ p ∈ S, (tipCoeff (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁
      (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁).re = c₂ p - σ₂ p) (CR : ℝ) :
    ∃ Cb ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ p ∈ S, Cb * ε ≤ |c₂ p - σ₂ p| →
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ p →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((fam lam K f m K₂ f₂ n ω p).sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((fam lam K f m K₂ f₂ n ω p).sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  obtain ⟨Cb, ε₀, hε₀, h⟩ := tip_unif hω hlam hm hn hres hS hc1 hc hrest hdet htr CR
  obtain ⟨Bσ, hBσ⟩ := hS.exists_bound_of_continuousOn hσ₂
  refine ⟨Cb, min ε₀ (G / (2 * |Bσ| + 1)), lt_min hε₀ (by positivity),
    fun ε hε hεε p hp hband σ hσ => ?_⟩
  have hεG : ε * (2 * |Bσ| + 1) < G := by
    have := hεε.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have hσ₂b : |σ₂ p| ≤ |Bσ| := (hBσ p hp).trans (le_abs_self _)
  -- `σ(x + χx² − 1) = ε²(c − σ₂)` with `σ > 0`
  have hσ0 : 0 < σ := by
    have h1 : -(ε * |σ₂ p|) ≤ ε * σ₂ p := by
      have := neg_abs_le (σ₂ p)
      nlinarith
    have h2 : ε * |σ₂ p| ≤ ε * |Bσ| := mul_le_mul_of_nonneg_left hσ₂b hε.le
    have h3 : 0 < G / 2 + ε * σ₂ p := by nlinarith
    rw [hσ, show ε * G / 2 + ε ^ 2 * σ₂ p = ε * (G / 2 + ε * σ₂ p) by ring]
    exact mul_pos hε h3
  have he : σ * (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 - 1) =
      ε ^ 2 * (c₂ p - σ₂ p) := by
    rw [← growth_eq hσ0.ne' hG.ne' ε (c₂ p), hσ]
    ring
  obtain ⟨hS', hU⟩ := h ε hε (hεε.trans_le (min_le_left _ _)) p hp
  have hε2 : 0 < ε ^ 2 := by positivity
  refine ⟨fun hx => hS' ?_, fun hx => hU ?_⟩
  · have h1 := mul_neg_of_pos_of_neg hσ0 (sub_neg.2 hx)
    rw [he] at h1
    have h2 : c₂ p - σ₂ p < 0 := by
      by_contra h3
      exact absurd h1 (not_lt.2 (mul_nonneg hε2.le (by linarith)))
    rw [abs_of_neg h2] at hband
    rw [hκ p hp]
    linarith
  · have h1 := mul_pos hσ0 (sub_pos.2 hx)
    rw [he] at h1
    have h2 : 0 < c₂ p - σ₂ p := pos_of_mul_pos_right h1 hε2.le
    rw [abs_of_pos h2] at hband
    rw [hκ p hp]
    exact hband

/-- **The corrected threshold on a compact family avoiding `c`.** In the setting of
`tip_threshold_unif`, if `c` is continuous on `S` and `c(p) ≠ σ₂(p)` for every `p ∈ S`, a single
`ε₀ > 0` serves every `p ∈ S`: for `0 < ε < ε₀` the sign of `x + χx² − 1` decides Floquet
stability (`tip_threshold_unif` with `ε < min_S |c − σ₂|/C_b`, `exists_lower_unif`). -/
@[tmio T, powerlib_foundation] theorem tip_threshold_compact {P : Type*} [TopologicalSpace P]
    {lam : P → Fin 2 ⊕ Z → ℂ} {K : Finset α} {f : α → ℤ}
    {m : P → α → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} {K₂ : Finset β} {f₂ : β → ℤ}
    {n : P → β → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ} {ω : ℝ} (hω : 0 < ω) (hlam : Continuous lam)
    (hm : ∀ a ∈ K, Continuous fun p => m p a) (hn : ∀ b ∈ K₂, Continuous fun p => n p b)
    (hres : ∀ (k : ℤ) i j p q, ((k * ω : ℝ) : ℂ) * I - lam p i + lam p j = 0 →
      ((k * ω : ℝ) : ℂ) * I - lam q i + lam q j = 0)
    {S : Set P} (hS : IsCompact S) {c : P → ℂ} (hc1 : ∀ p ∈ S, ‖c p‖ = 1)
    (hc : ∀ p ∈ S, ∀ i, cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inl i)) = c p)
    (hrest : ∀ p ∈ S, ∀ z, ‖cexp ((2 * Real.pi / ω : ℝ) * lam p (Sum.inr z))‖ < 1)
    (hdet : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.det = 0)
    (htr : ∀ p ∈ S, (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁.trace.re < 0) {G : ℝ}
    (hG : 0 < G) {σ₂ c₂ : P → ℝ} (hσ₂ : ContinuousOn σ₂ S)
    (hc₂ : ContinuousOn c₂ S) (hne : ∀ p ∈ S, c₂ p ≠ σ₂ p)
    (hκ : ∀ p ∈ S, (tipCoeff (fam lam K f m K₂ f₂ n ω p).Mhat.toBlocks₁₁
      (fam lam K f m K₂ f₂ n ω p).Nhat.toBlocks₁₁).re = c₂ p - σ₂ p) (CR : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ p ∈ S,
      ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ p →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((fam lam K f m K₂ f₂ n ω p).sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ p / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X ((fam lam K f m K₂ f₂ n ω p).sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  obtain ⟨Cb, ε₀, hε₀, h⟩ := tip_threshold_unif hω hlam hm hn hres hS hc1 hc hrest hdet htr hG
    hσ₂ hκ CR
  obtain ⟨d, hd, hdσ⟩ := exists_lower_unif (κ := Unit) hS (g := fun _ p => |c₂ p - σ₂ p|)
    (fun _ => (hc₂.sub hσ₂).abs) fun _ p hp => abs_pos.2 (sub_ne_zero.2 (hne p hp))
  refine ⟨min ε₀ (d / (|Cb| + 1)), lt_min hε₀ (by positivity),
    fun ε hε hεε p hp => h ε hε (hεε.trans_le (min_le_left _ _)) p hp ?_⟩
  have h1 : ε < d / (|Cb| + 1) := hεε.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h1
  have h2 : Cb * ε ≤ |Cb| * ε := mul_le_mul_of_nonneg_right (le_abs_self Cb) hε.le
  linarith [hdσ () p hp]

end Data

end powerlib.ParametricResonance.SecondOrderAveraging
