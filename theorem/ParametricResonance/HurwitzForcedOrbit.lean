import theorem.ParametricResonance.StableHurwitz

/-! # Forced orbit of a stable field, the Jacobian along it, and the averaged 2:1 pair

`SmoothForcedOrbit` treats a field whose Jacobian has a critical pair `±jω/2`. When the Jacobian is
Hurwitz instead, the same construction gives the forced orbit for every drive frequency. This file
also turns the definition of the modulation `A₁` into a theorem about the actual orbit,
`J(t) = A₀ + ε Re{A₁ e^{jωt}} + O(ε²)`. Finally it gives the eigenvalues and the instability index
of the averaged 2:1 matrix of a mode pair.

Model boundary.
* `F : ℝ^X × ℝ → ℝ^X`, `ContDiffAt ℝ 3 F q₀`, `F q₀ = 0`, drive `w₀ + ε V̂ cos ωt`.
* The orbit theorem asks `∂ₓF(q₀)` Hurwitz (`LinearSystems.IsHurwitz`: every complex eigenvalue
  has negative real part), any `ω > 0`.
* The averaged pair is the matrix `[[−σ + jΔ, εg/2], [εg*/2, −σ − jΔ]]` of the source's first-order
  averaging; statements are inside that matrix. The Floquet statements for the actual system are
  `smooth_orbit_floquet_stable` and `smooth_orbit_floquet_unstable`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2.1–§2.2. Also the slides
"Hidden Instability of Grid-Following Converters Under Small Grid Angle Variations" (KTH,
2026-11-27): pp. 10, 15, 26–28 (forced response, definition of `A₁`, growth rates, instability
index, appendix on the first-order response).

Results.
* `exists_minv_of_hurwitz`: `I − e^{TA}` is invertible for Hurwitz `A`.
* `smooth_forced_orbit_hurwitz`: for all small `ε > 0`, existence of the periodic orbit in the
  ball of radius `cε`, uniqueness there, and `‖y − ε Re{z e^{jωt}}‖ ≤ Cε²`.
* `jac_orbit_expansion`: `‖J(y(t)) − A₀ − ε Re{A₁ e^{jωt}}‖ ≤ Kε²` along every
  `y = ε Re{z e^{jωt}} + O(ε²)` (the remainder bound `jacRem_bound`).
* `field_orbit_expansion`: the relative dynamics about such a `y`,
  `‖F(y + ξ) − F(y) − [A₀ + ε Re{A₁ e^{jωt}}]ξ‖ ≤ Kε²‖ξ‖ + L‖ξ‖²`.
* `slow_det`, `slow_re_max`: the characteristic polynomial `(μ + σ)² + Δ² − ε²|g|²/4`. Its largest
  real part is `−σ + √(ε²|g|²/4 − Δ²)`, attained by a root.
* `slow_growth_iff`, `slow_crit_tuned`: `Re μ₊ > 0 ⟺ ε𝒜 > 1` with `𝒜 = |g|/(2√(σ² + Δ²))`
  (the threshold arithmetic `lt_norm_half_sq_iff`); at exact tuning `ε_crit = 2σ/|g|`.
* `slow_index_eq`: with `σ = −ε Re λ₁`, `Δ = ε Im λ₁` the index `ε𝒜 = |g|/(2|λ₁|)` does not depend
  on `ε`.

Corrections.
None.

Family and connection conclusions.
None: static evidence on periodically forced ODEs and on the averaged 2:1 matrix.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbit
open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open TwoToOne (modReal)
open BlockAveraging (expS)

/-- For a Hurwitz matrix `A` and `T > 0`, `I − e^{TA}` is invertible: the monodromy of the linear
part has no multiplier `1`. -/
@[tmio T, powerlib_foundation] theorem exists_minv_of_hurwitz {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : LinearSystems.IsHurwitz A) {T : ℝ} (hT : 0 < T) :
    ∃ Minv : Matrix (Fin m) (Fin m) ℝ, Minv * (1 - expS A T) = 1 ∧ (1 - expS A T) * Minv = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1
    (LTI.isUnit_one_sub_of_spectralRadius_lt_one (spectralRadius_expS_of_hurwitz hA hT))
  exact ⟨(1 - expS A T)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu⟩

/-- The forced orbit of a `C³` field with a Hurwitz Jacobian, for any drive frequency: for all
small `ε > 0` the drive `w₀ + ε V̂ cos ωt` has a `2π/ω`-periodic solution in the ball of radius
`cε`, unique there, and every such solution is `ε Re{z e^{jωt}} + O(ε²)`, `z` the first-order
forced response. -/
@[tmio T, powerlib_foundation] theorem smooth_forced_orbit_hurwitz {m : ℕ}
    {F : (Fin m → ℝ) × ℝ → Fin m → ℝ} {q0 : (Fin m → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) (hA : LinearSystems.IsHurwitz (matX F q0)) {Vh ω : ℝ} (hω : 0 < ω)
    {z : Fin m → ℂ} (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ)) :
    ∃ c C ε1, 0 ≤ c ∧ 0 ≤ C ∧ 0 < ε1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 →
      (∃ y : ℝ → Fin m → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t)))) t) ∧
      (∀ y1 y2 : ℝ → Fin m → ℝ, (∀ t, y1 (t + 2 * Real.pi / ω) = y1 t) →
        (∀ t, ‖y1 t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y1 (F (q0.1 + y1 t, q0.2 + ε * (Vh * Real.cos (ω * t)))) t) →
        (∀ t, y2 (t + 2 * Real.pi / ω) = y2 t) → (∀ t, ‖y2 t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y2 (F (q0.1 + y2 t, q0.2 + ε * (Vh * Real.cos (ω * t)))) t) →
        y1 = y2) ∧
      ∀ y : ℝ → Fin m → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t)))) t) →
        ∀ t, ‖y t - ε • harm z ω t‖ ≤ C * ε ^ 2 := by
  obtain ⟨hd, hdp, hβ, hG⟩ := cos_drive F q0 Vh hω.ne'
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨K, ρ, ε0, -, -, hK, hρ, hε0, -, -, hNc, hN0, hNL, -, -, -⟩ :=
    smooth_estimates_vec hF hF0 hd ha 0
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_hurwitz hA (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨hb, hbp, hNp, -, hpp, hpd, -⟩ := smooth_link_vec F q0 hω.ne' hd hdp hβ hG hz 0
  obtain ⟨c, C, ε1, hc, hC, hε1, -, -, H⟩ :=
    forced_orbit (by positivity) hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL
  have e : ∀ ε t y, matX F q0 *ᵥ y + (ε • smBV F q0 (fun t => Vh * Real.cos (ω * t)) t +
      smNV F q0 (fun t => Vh * Real.cos (ω * t)) 0 ε t y) =
      F (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) := by
    intro ε t y
    rw [smNV_rhs]
    simp
  refine ⟨c, C, ε1, hc, hC, hε1, fun ε hε hε' => ?_⟩
  obtain ⟨⟨y, hy1, hy2, hy3⟩, huniq, hexp⟩ := H ε hε hε'
  refine ⟨⟨y, hy1, hy2, fun t => by rw [← e]; exact hy3 t⟩,
    fun y1 y2 h1 h2 h3 h4 h5 h6 => huniq y1 y2 h1 h2 (fun t => by rw [e]; exact h3 t) h4 h5
      (fun t => by rw [e]; exact h6 t),
    fun y hy1 hy2 hy3 t => hexp y hy1 hy2 (fun t => by rw [e]; exact hy3 t) (harm z ω) hpp hpd t⟩

/-- Along any state `y = ε Re{z e^{jωt}} + O(ε²)` (in particular along the forced orbit), the
Jacobian is `A₀ + ε Re{A₁ e^{jωt}} + O(ε²)`, `A₁ = smA1` the modulation of the cosine drive. -/
@[tmio T, powerlib_foundation] theorem jac_orbit_expansion {X : Type*} [Fintype X] [DecidableEq X]
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : ω ≠ 0) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ)) {c C : ℝ} (hc : 0 ≤ c) :
    ∃ K ε2, 0 ≤ K ∧ 0 < ε2 ∧ ∀ ε, 0 ≤ ε → ε ≤ ε2 → ∀ (t : ℝ) (y : X → ℝ), ‖y‖ ≤ c * ε →
      ‖y - ε • harm z ω t‖ ≤ C * ε ^ 2 →
      ‖matX F (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) - matX F q0 -
        ε • modReal (smA1 F q0 Vh z) ω t‖ ≤ K * ε ^ 2 := by
  obtain ⟨hd, hdp, hβ, hG⟩ := cos_drive F q0 Vh hω
  have hda : ∀ t, ‖Vh * Real.cos (ω * t)‖ ≤ |Vh| := fun t => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨-, ρ, ε0, KJ, KD, -, hρ, hε0, hKJ, hKD, -, -, -, hDx, -, hJ⟩ :=
    smooth_estimates_vec hF hF0 hd hda 0
  obtain ⟨-, -, -, -, -, -, hlink⟩ := smooth_link_vec F q0 hω hd hdp hβ hG hz 0
  refine ⟨KJ * (c ^ 2 + 1) + KD * |C|, min ε0 (ρ / (c + 1)), by positivity,
    lt_min hε0 (by positivity), fun ε hε hε2 t y hy hye => ?_⟩
  have hcρ : c * ε ≤ ρ := by
    have h1 : ε ≤ ρ / (c + 1) := hε2.trans (min_le_right _ _)
    calc c * ε ≤ (c + 1) * ε := by nlinarith
      _ ≤ (c + 1) * (ρ / (c + 1)) := by gcongr
      _ = ρ := by field_simp
  rcases hε.eq_or_lt with rfl | hεp
  · simp [norm_le_zero_iff.1 (by simpa using hy : ‖y‖ ≤ 0)]
  -- the deviation from the first-order Jacobian is `ε²` times the remainder of `jacRem_bound`
  have hb := jacRem_bound hεp hKJ hKD hDx (hJ ε hε (hε2.trans (min_le_left _ _)))
    (y := fun _ => y) (yp := fun _ => harm z ω t) (C := |C|) (fun _ => hy) hcρ
    (fun _ => hye.trans (by gcongr; exact le_abs_self C)) t
  have key : matX F (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) - matX F q0 -
      ε • modReal (smA1 F q0 Vh z) ω t = ε ^ 2 • jacRem (smJV F q0 (fun t => Vh * Real.cos (ω * t))
        0) (matX F q0) (smDx F q0) (smDuV F q0 (fun t => Vh * Real.cos (ω * t)) 0) (fun _ => y)
        (fun _ => harm z ω t) ε t := by
    simp only [jacRem, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hεp.ne'), one_smul, hlink,
      zero_add]
    simp [smJV, smA1]
  rw [key, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- The relative dynamics about any state `y = ε Re{z e^{jωt}} + O(ε²)` (in particular about the
forced orbit): `F(y + ξ) − F(y) = [A₀ + ε Re{A₁ e^{jωt}}] ξ + O(ε²‖ξ‖ + ‖ξ‖²)`, from
`jac_orbit_expansion` and the quadratic Taylor remainder. -/
@[tmio T, powerlib_foundation] theorem field_orbit_expansion {X : Type*} [Fintype X]
    [DecidableEq X] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : ω ≠ 0) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ)) {c C : ℝ} (hc : 0 ≤ c) :
    ∃ K L r ε3, 0 ≤ K ∧ 0 ≤ L ∧ 0 < r ∧ 0 < ε3 ∧ ∀ ε, 0 ≤ ε → ε ≤ ε3 →
      ∀ (t : ℝ) (y ξ : X → ℝ), ‖y‖ ≤ c * ε → ‖y - ε • harm z ω t‖ ≤ C * ε ^ 2 → ‖ξ‖ ≤ r →
        ‖F (q0.1 + y + ξ, q0.2 + ε * (Vh * Real.cos (ω * t))) -
            F (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) -
          (matX F q0 + ε • modReal (smA1 F q0 Vh z) ω t) *ᵥ ξ‖ ≤
          K * ε ^ 2 * ‖ξ‖ + L * ‖ξ‖ ^ 2 := by
  obtain ⟨K, ε2, hK, hε2, HJ⟩ := jac_orbit_expansion hF hF0 hω hz (C := C) hc
  obtain ⟨R, L, hR, hL, hd, hl⟩ := exists_lipschitz_ball (hF.of_le (by norm_num))
  refine ⟨K, L, R / 3, min ε2 (R / (3 * (c + |Vh| + 1))), hK, hL, by positivity,
    lt_min hε2 (by positivity), fun ε hε hε' t y ξ hy hye hξ => ?_⟩
  have hεR : ε * (3 * (c + |Vh| + 1)) ≤ R :=
    (le_div_iff₀ (by positivity)).1 (hε'.trans (min_le_right _ _))
  set q : (X → ℝ) × ℝ := (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) with hqdef
  have hqd : ‖q - q0‖ ≤ R / 3 := by
    have e : q - q0 = (y, ε * (Vh * Real.cos (ω * t))) :=
      Prod.ext (by simp [hqdef]) (by simp [hqdef])
    rw [e, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε]
    have h1 := mul_nonneg hε (abs_nonneg Vh)
    have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ω * t)) h1
    exact max_le (by nlinarith) (by nlinarith)
  have ht := quad_remainder hL hd hl (a := q) (h := (ξ, 0)) fun q' hq' => by
    rw [mem_closedBall, dist_eq_norm, norm_prod_zero] at hq'
    rw [mem_closedBall, dist_eq_norm, ← sub_add_sub_cancel q' q q0]
    linarith [norm_add_le (q' - q) (q - q0)]
  rw [norm_prod_zero, ← matX_mulVec] at ht
  have e2 : q + (ξ, 0) = (q0.1 + y + ξ, q0.2 + ε * (Vh * Real.cos (ω * t))) := by simp [hqdef]
  rw [e2] at ht
  have hJ := HJ ε hε (hε'.trans (min_le_left _ _)) t y hy hye
  have key : F (q0.1 + y + ξ, q0.2 + ε * (Vh * Real.cos (ω * t))) - F q -
      (matX F q0 + ε • modReal (smA1 F q0 Vh z) ω t) *ᵥ ξ =
      (F (q0.1 + y + ξ, q0.2 + ε * (Vh * Real.cos (ω * t))) - F q - matX F q *ᵥ ξ) +
        (matX F q - matX F q0 - ε • modReal (smA1 F q0 Vh z) ω t) *ᵥ ξ := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec]
    abel
  rw [key]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ L * ‖ξ‖ ^ 2 + K * ε ^ 2 * ‖ξ‖ :=
        add_le_add ht ((Matrix.linfty_opNorm_mulVec _ _).trans (by gcongr))
    _ = K * ε ^ 2 * ‖ξ‖ + L * ‖ξ‖ ^ 2 := by ring

/-! ### The averaged 2:1 pair -/

/-- The characteristic polynomial of the averaged 2:1 matrix
`M = [[−σ + jΔ, εg/2], [εg*/2, −σ − jΔ]]` of the pair `(c, c*)`. -/
@[tmio T, powerlib_foundation] theorem slow_det (σ Δ ε : ℝ) (g μ : ℂ) :
    (!![-(σ : ℂ) + Δ * I, ε * g / 2; ε * (starRingEnd ℂ) g / 2, -(σ : ℂ) - Δ * I] -
      μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (μ + σ) ^ 2 + Δ ^ 2 - (ε : ℂ) ^ 2 * (‖g‖ : ℂ) ^ 2 / 4 := by
  rw [Matrix.det_fin_two]
  simp
  have h : g * (starRingEnd ℂ) g = (‖g‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  linear_combination (-(ε : ℂ) ^ 2 / 4) * h - (Δ : ℂ) ^ 2 * Complex.I_sq

/-- The roots of the averaged pair: the largest real part is `−σ + √(ε²|g|²/4 − Δ²)` (the
square root of a negative number read as `0`), attained by `μ₊`. -/
@[tmio T, powerlib_foundation] theorem slow_re_max (σ Δ ε : ℝ) (g : ℂ) :
    (∀ μ : ℂ, (μ + σ) ^ 2 + Δ ^ 2 - (ε : ℂ) ^ 2 * (‖g‖ : ℂ) ^ 2 / 4 = 0 →
      μ.re ≤ -σ + Real.sqrt (ε ^ 2 * ‖g‖ ^ 2 / 4 - Δ ^ 2)) ∧
    ∃ μ : ℂ, (μ + σ) ^ 2 + Δ ^ 2 - (ε : ℂ) ^ 2 * (‖g‖ : ℂ) ^ 2 / 4 = 0 ∧
      μ.re = -σ + Real.sqrt (ε ^ 2 * ‖g‖ ^ 2 / 4 - Δ ^ 2) := by
  set R := ε ^ 2 * ‖g‖ ^ 2 / 4 - Δ ^ 2 with hR
  have hRc : (R : ℂ) = (ε : ℂ) ^ 2 * (‖g‖ : ℂ) ^ 2 / 4 - (Δ : ℂ) ^ 2 := by
    rw [hR]; push_cast; ring
  constructor
  · intro μ hμ
    have h : (μ + σ) ^ 2 = (R : ℂ) := by linear_combination hμ - hRc
    set w := μ + σ
    have hre : w.re ^ 2 - w.im ^ 2 = R := by
      have := congrArg Complex.re h; simp [pow_two] at this; linarith
    have him : w.re * w.im = 0 := by
      have := congrArg Complex.im h; simp [pow_two] at this; linarith
    have hw : μ.re = -σ + w.re := by simp [w]
    rw [hw]
    rcases mul_eq_zero.1 him with h0 | h0
    · rw [h0]; linarith [Real.sqrt_nonneg R]
    · rw [h0] at hre
      have : w.re ^ 2 = R := by linarith
      have hs : Real.sqrt R = |w.re| := by rw [← this, Real.sqrt_sq_eq_abs]
      linarith [le_abs_self w.re]
  · by_cases h0 : 0 ≤ R
    · refine ⟨-σ + Real.sqrt R, ?_, by simp⟩
      have hsq : (Real.sqrt R : ℂ) ^ 2 = R := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
      linear_combination hsq + hRc
    · refine ⟨-σ + Real.sqrt (-R) * I, ?_, ?_⟩
      · have hsq : (Real.sqrt (-R) : ℂ) ^ 2 = -R := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
        linear_combination (Real.sqrt (-R) : ℂ) ^ 2 * Complex.I_sq - hsq + hRc
      · simp [Real.sqrt_eq_zero'.2 (le_of_lt (not_le.1 h0))]

/-- The instability index: `Re μ₊ > 0 ⟺ ε 𝒜 > 1`, `𝒜 = |g|/(2√(σ² + Δ²))`, for `σ > 0`,
`ε ≥ 0`; the threshold is `ε_crit = 1/𝒜`, `2σ/|g|` at exact tuning. -/
@[tmio T, powerlib_foundation] theorem slow_growth_iff {σ Δ ε : ℝ} (g : ℂ) (hσ : 0 < σ)
    (hε : 0 ≤ ε) :
    0 < -σ + Real.sqrt (ε ^ 2 * ‖g‖ ^ 2 / 4 - Δ ^ 2) ↔
      1 < ε * (‖g‖ / (2 * Real.sqrt (σ ^ 2 + Δ ^ 2))) := by
  have hs : 0 < Real.sqrt (σ ^ 2 + Δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖(ε : ℂ) * g / 2‖ ^ 2 = ε ^ 2 * ‖g‖ ^ 2 / 4 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε, Complex.norm_two]; ring
  have e1 : (0 < -σ + Real.sqrt (ε ^ 2 * ‖g‖ ^ 2 / 4 - Δ ^ 2)) ↔
      σ < Real.sqrt (ε ^ 2 * ‖g‖ ^ 2 / 4 - Δ ^ 2) := by
    constructor <;> intro h <;> linarith
  rw [e1, Real.lt_sqrt hσ.le, mul_div_assoc', one_lt_div (by positivity),
    ← lt_norm_half_sq_iff hε (by positivity) g, hn]
  constructor <;> intro h <;> linarith

/-- With the decay `σ = −ε Re λ₁` and the detuning `Δ = ε Im λ₁` of order `ε` the index does not
depend on `ε > 0`: `ε𝒜 = |g|/(2|λ₁|)`. -/
@[tmio T, powerlib_foundation] theorem slow_index_eq {g l1 : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ε * (‖g‖ / (2 * Real.sqrt ((-(ε * l1.re)) ^ 2 + (ε * l1.im) ^ 2))) = ‖g‖ / (2 * ‖l1‖) := by
  have hs : Real.sqrt ((-(ε * l1.re)) ^ 2 + (ε * l1.im) ^ 2) = ε * ‖l1‖ := by
    rw [show (-(ε * l1.re)) ^ 2 + (ε * l1.im) ^ 2 = ε ^ 2 * (l1.re * l1.re + l1.im * l1.im) by
      ring, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, Complex.norm_def,
      Complex.normSq_apply]
  rw [hs]
  by_cases h : ‖l1‖ = 0
  · simp [h]
  · field_simp

/-- At exact tuning the threshold is `ε_crit = 2σ/|g|`. -/
@[tmio T, powerlib_foundation] theorem slow_crit_tuned {σ : ℝ} (g : ℂ) (hσ : 0 < σ) :
    1 / (‖g‖ / (2 * Real.sqrt (σ ^ 2 + 0 ^ 2))) = 2 * σ / ‖g‖ := by
  rw [show σ ^ 2 + (0 : ℝ) ^ 2 = σ ^ 2 by ring, Real.sqrt_sq hσ.le]
  field_simp

end powerlib.ParametricResonance.ForcedOrbit
