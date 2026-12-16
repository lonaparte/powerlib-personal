import theorem.LTI.FrequencyExclusion
import theorem.Criteria.Hurwitz

/-! # The frequency signature of combination resonance and of the tongue mode

A Floquet mode of a real `T`-periodic linear system with multiplier `u = e^{iθ}` (after the
normalization `e^{−σt}` of a growing mode `e^{λT}`, `λ = σ + iθ/T`) has its long-window content at
`θ/T + Ωℤ` (`Ω = 2π/T`, `Periodic.Combination.tendsto_windowMean_zero`); a real solution is
`(z + z̄)/2` and pairs it with `−θ/T + Ωℤ`. This module proves the resulting line relations, the
combination rule (no LTI model explains such a pair, and a single Floquet pair that explains it has
a non-real multiplier), their window form for rational multipliers `e^{2πip/N}` (the window lemma
`Signature.integral_window_eq_zero_of_root`), and the signature of the principal tongue mode
(`μ ≤ −1`): half-integer content and the rule-P½ verdict of `LTI.FrequencyExclusion`.

Scope.
* Signals: complex `z` continuous on `[0, ∞)` with `z(t + T) = u z(t)`, `|u| = 1`; real records
  `g = (z + z̄)/2` (componentwise for vector records). Lines are non-vanishing long-window mean
  contents `windowMean` (`Periodic.CombinationFrequencies`), or nonzero Fourier coefficients over
  `[0, NT]` for rational multipliers.
* The tongue: `ẋ = A(t) x` on `ℝ^X` (finite `X`), `A` continuous and `T`-periodic, a real
  multiplier `μ ≤ −1` with a real eigenvector; LTI explanations as in
  `LTI.FrequencyExclusion` (bounded or `e^{ρt}`-bounded state, continuous input). Times `t ≥ 0`.
* Generic mathematics; no model family, no measured record (Rules §2a). Soundness of every verdict
  is relative to the linear class (LTI versus linear time-periodic explanations).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1, §3.4–§3.5 (lines of
natural and forced oscillations); ENTSO-E/WindEurope Technical Group on Forced Oscillations,
Report (2026) (sub- and interharmonic lines in converter-dominated systems); combination resonance
(Nayfeh–Mook, *Nonlinear Oscillations*, 1979, §5.4; Yakubovich–Starzhinskii, *Linear Differential
Equations with Periodic Coefficients*, 1975); `Periodic.CombinationResonance` (multipliers
`e^{±iωT} μ` of the rotated system), `Periodic.CombinationFrequencies` (`windowMean`,
`normalized_mode`, `combination_mean`), `ParametricResonance.Signature`,
`ParametricResonance.SubharmonicContent`.

Results.
* `tendsto_windowMean_pair` — the lines of `(z + z̄)/2` lie in `(θ/T + Ωℤ) ∪ (−θ/T + Ωℤ)`.
* `pair_relation` — two lines of one pair satisfy `ν₁ − ν₂ ∈ Ωℤ` or `ν₁ + ν₂ ∈ Ωℤ`;
  `pair_sum_baseBand` — two distinct lines in `(0, Ω)` satisfy `ν₁ + ν₂ = Ω`;
  `im_ne_zero_of_line` — a line off `(Ω/2)ℤ` forces a non-real multiplier.
* `combination_rule` — two lines absent from the input: every LTI explanation with a bounded state
  has natural modes at both `iν₁` and `iν₂`; every single-pair explanation obeys the pair relation
  and, for `ν₁ ∉ (Ω/2)ℤ`, has a non-real multiplier.
* `coeff_window_pair` — rational multiplier `e^{2πip/N}`: over `[0, NT]` the coefficients of
  `(z + z̄)/2` vanish off `m ≡ ±p (mod N)`, and any two nonzero ones have `N ∣ m₁ ∓ m₂`.
* `tongue_signature` — the principal tongue mode `Φ(t, 0) w`, `μ ≤ −1`: its normalized form
  `e^{−ρt} x(t)` has a nonzero half-integer coefficient over `[0, 2T]` and no integer one, and
  every LTI explanation with a `T`-periodic input has an eigenvalue on `ρ + i(ℤ + ½)Ω`;
  `tongue_not_hurwitz` — no Hurwitz LTI model explains it.

Corrections.
* The sum relation `ν₁ + ν₂ ∈ Ωℤ` is not specific to sum-type combination resonance: the lines of
  every real Floquet pair with a non-real multiplier come in mirror pairs `±θ/T + Ωℤ`
  (`pair_relation`, `pair_sum_baseBand`), whatever the mechanism that made it grow. The line set
  identifies a complex multiplier pair (a combination-type resonance, `im_ne_zero_of_line`) and,
  with rule P, a time-varying plant; whether the resonance is of sum type (`ω₁ + ω₂ ≈ kΩ`) or
  difference type (`|ω₁ − ω₂| ≈ kΩ`) depends on the natural frequencies, not on the line set.
* Difference-type combinations do not resonate when the energy is definite, at the level of the
  first-order slow flow: `DifferenceCombination.difference_no_resonance` and
  `difference_energy` (definite conserved form `ω₁|a₁|² + ω₂|a₂|²`, imaginary exponents), against
  `sum_resonance` (indefinite form, real exponent for `|σ| < 2|β|/√(ω₁ω₂)`). The averaging step
  from the time-periodic system to the slow flow is proved elsewhere: to first order for the two
  oscillators (`CombinationOscillators.difference_no_first_order_growth`,
  `CombinationOscillators.sum_first_order_unstable`); at Floquet level
  (`CombinationAveraging.combination_stable`, `CombinationAveraging.combination_unstable`,
  `CombinationAveraging.krein_diff_stable`, `CombinationAveraging.krein_sum_unstable`); and for the
  undamped difference resonance with equal Krein signs
  (`KreinStrongStability.krein_strong_stable`: multipliers on the unit circle). An `O(ε²)`
  statement for the individual multipliers in the undamped difference case is not proved.
-/

noncomputable section
namespace powerlib.ParametricResonance.CombinationSignature

open Complex Matrix Set Filter Topology Function ComplexConjugate
open powerlib.Periodic (monodromy transition)
open powerlib.Periodic.Combination (windowMean tendsto_windowMean_zero normalized_mode
  windowMean_add windowMean_const_mul windowMean_congr)
open powerlib.SpecialFunctions.PeriodicWaves (coeff coeff_eq_integral kernelExp coeff_congr_Icc)
open powerlib.LTI.FrequencyExclusion (meanVec)

variable {T : ℝ}

/-! ## The lines of a real Floquet pair -/

@[tmio T, powerlib_foundation] private theorem freq_of_cexp_eq_one (hT : 0 < T) {ν : ℝ}
    (h : cexp (-((ν : ℂ) * I) * T) = 1) : ∃ m : ℤ, ν = m * (2 * Real.pi / T) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨-n, ?_⟩
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h2 : ((ν : ℂ) * T) * I = ((-n * (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast; linear_combination -hn
  have h3 : (ν * T : ℝ) = -n * (2 * Real.pi) := by
    have := mul_right_cancel₀ Complex.I_ne_zero h2
    exact_mod_cast this
  push_cast
  field_simp
  linarith

/-- **The lines of a real Floquet pair.** Let `g` be the real part `g = (z + z̄)/2` (on `[0, ∞)`)
of a continuous Floquet signal `z(t + T) = u z(t)` with `|u| = 1` (`u = e^{iθ}`; for a growing
mode `e^{λT}`, apply this to the normalized record `e^{−σt} g`). Then the mean content of `g`
vanishes at every `ν` with `u e^{−iνT} ≠ 1` and `ū e^{−iνT} ≠ 1`: the lines of `g` lie in
`(θ/T + Ωℤ) ∪ (−θ/T + Ωℤ)`, `Ω = 2π/T`. -/
@[tmio T, powerlib_foundation] theorem tendsto_windowMean_pair (hT : 0 < T) {g : ℝ → ℝ}
    {z : ℝ → ℂ} (hz : ContinuousOn z (Ici 0))
    (hgz : ∀ t, 0 ≤ t → (g t : ℂ) = (z t + conj (z t)) / 2) {u : ℂ} (hu : ‖u‖ = 1)
    (hzu : ∀ t, 0 ≤ t → z (t + T) = u * z t) {ν : ℝ}
    (h₁ : u * cexp (-(ν * I) * T) ≠ 1) (h₂ : conj u * cexp (-(ν * I) * T) ≠ 1) :
    Tendsto (windowMean T (fun t => (g t : ℂ)) ν) atTop (𝓝 0) := by
  have hzc : ContinuousOn (fun t => conj (z t)) (Ici 0) :=
    Complex.continuous_conj.comp_continuousOn hz
  have t₁ := tendsto_windowMean_zero hT hz hu.le hzu h₁
  have t₂ := tendsto_windowMean_zero hT hzc (by rw [Complex.norm_conj]; exact hu.le)
    (fun t ht => by rw [hzu t ht, map_mul]) h₂
  have h := (t₁.add t₂).div_const 2
  rw [add_zero, zero_div] at h
  refine h.congr fun n => ?_
  rw [windowMean_congr hT.le (f := fun t => (g t : ℂ))
      (g := fun t => (1 / 2 : ℂ) * z t + (1 / 2 : ℂ) * conj (z t))
      (fun t ht => by rw [hgz t ht]; ring) ν n,
    windowMean_add hT.le (f := fun t => (1 / 2 : ℂ) * z t)
      (g := fun t => (1 / 2 : ℂ) * conj (z t)) (continuousOn_const.mul hz)
      (continuousOn_const.mul hzc),
    windowMean_const_mul z, windowMean_const_mul (fun t => conj (z t))]
  ring

/-- **The line-pair relation.** Two lines `ν₁`, `ν₂` of one Floquet pair with multiplier `u`,
`|u| = 1` (each a frequency of `z` or of `z̄`: `u e^{−iνT} = 1` or `ū e^{−iνT} = 1`), satisfy
`ν₁ − ν₂ ∈ Ωℤ` (both from `z` or both from `z̄`) or `ν₁ + ν₂ ∈ Ωℤ` (one from each). -/
@[tmio T, powerlib_foundation] theorem pair_relation (hT : 0 < T) {u : ℂ} (hu : ‖u‖ = 1)
    {ν₁ ν₂ : ℝ}
    (h₁ : u * cexp (-(ν₁ * I) * T) = 1 ∨ conj u * cexp (-(ν₁ * I) * T) = 1)
    (h₂ : u * cexp (-(ν₂ * I) * T) = 1 ∨ conj u * cexp (-(ν₂ * I) * T) = 1) :
    (∃ m : ℤ, ν₁ - ν₂ = m * (2 * Real.pi / T)) ∨ (∃ m : ℤ, ν₁ + ν₂ = m * (2 * Real.pi / T)) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hdiff : ∀ v : ℂ, v ≠ 0 → v * cexp (-(ν₁ * I) * T) = 1 → v * cexp (-(ν₂ * I) * T) = 1 →
      cexp (-(((ν₁ - ν₂ : ℝ) : ℂ) * I) * T) = 1 := by
    intro v hv e₁ e₂
    have e : cexp (-(ν₁ * I) * T) = cexp (-(ν₂ * I) * T) :=
      mul_left_cancel₀ hv (e₁.trans e₂.symm)
    rw [show -(((ν₁ - ν₂ : ℝ) : ℂ) * I) * T = -(ν₁ * I) * T + (ν₂ * I) * T by push_cast; ring,
      Complex.exp_add, e, ← Complex.exp_add]
    simp
  have hsum : ∀ v w : ℂ, v * w = 1 → v * cexp (-(ν₁ * I) * T) = 1 →
      w * cexp (-(ν₂ * I) * T) = 1 → cexp (-(((ν₁ + ν₂ : ℝ) : ℂ) * I) * T) = 1 := by
    intro v w hvw e₁ e₂
    rw [show -(((ν₁ + ν₂ : ℝ) : ℂ) * I) * T = -(ν₁ * I) * T + -(ν₂ * I) * T by push_cast; ring,
      Complex.exp_add]
    linear_combination cexp (-(↑ν₂ * I) * ↑T) * w * e₁ + e₂ - cexp (-(↑ν₁ * I) * ↑T) *
      cexp (-(↑ν₂ * I) * ↑T) * hvw
  have hc0 : conj u ≠ 0 := (map_ne_zero _).mpr hu0
  have huc' : conj u * u = 1 := by rw [mul_comm]; exact huc
  rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂
  · exact Or.inl (freq_of_cexp_eq_one hT (hdiff u hu0 e₁ e₂))
  · exact Or.inr (freq_of_cexp_eq_one hT (hsum u (conj u) huc e₁ e₂))
  · exact Or.inr (freq_of_cexp_eq_one hT (hsum (conj u) u huc' e₁ e₂))
  · exact Or.inl (freq_of_cexp_eq_one hT (hdiff (conj u) hc0 e₁ e₂))

/-- **Two lines of one pair in the base band are mirror images.** Two distinct lines
`ν₁ ≠ ν₂` of one Floquet pair (`|u| = 1`) in the base band `(0, Ω)` satisfy `ν₁ + ν₂ = Ω`. -/
@[tmio T, powerlib_foundation] theorem pair_sum_baseBand (hT : 0 < T) {u : ℂ} (hu : ‖u‖ = 1)
    {ν₁ ν₂ : ℝ}
    (h₁ : u * cexp (-(ν₁ * I) * T) = 1 ∨ conj u * cexp (-(ν₁ * I) * T) = 1)
    (h₂ : u * cexp (-(ν₂ * I) * T) = 1 ∨ conj u * cexp (-(ν₂ * I) * T) = 1)
    (hne : ν₁ ≠ ν₂) (hb₁ : ν₁ ∈ Ioo 0 (2 * Real.pi / T)) (hb₂ : ν₂ ∈ Ioo 0 (2 * Real.pi / T)) :
    ν₁ + ν₂ = 2 * Real.pi / T := by
  have hΩ : 0 < 2 * Real.pi / T := div_pos (by positivity) hT
  rcases pair_relation hT hu h₁ h₂ with ⟨m, hm⟩ | ⟨m, hm⟩
  · exfalso
    have hlt : (m : ℝ) < 1 := by
      by_contra hc; push Not at hc
      nlinarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
    have hgt : (-1 : ℝ) < m := by
      by_contra hc; push Not at hc
      nlinarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
    have : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast hlt
      have h2 : -1 < m := by exact_mod_cast hgt
      omega
    rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact hne hm
  · have hlt : (m : ℝ) < 2 := by
      by_contra hc; push Not at hc
      nlinarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
    have hgt : (0 : ℝ) < m := by
      by_contra hc; push Not at hc
      nlinarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
    have : m = 1 := by
      have h1 : m < 2 := by exact_mod_cast hlt
      have h2 : 0 < m := by exact_mod_cast hgt
      omega
    rw [hm, this, Int.cast_one, one_mul]

/-- **A line off the half-integer lattice forces a non-real multiplier.** If `ν` is a line of a
Floquet pair with `|u| = 1` and `ν ∉ (Ω/2)ℤ` (`ν ≠ jπ/T`), then `u` is not real: the pair is not
the principal (`u = −1`, `(k + ½)Ω`) or integer (`u = 1`, `kΩ`) resonance. -/
@[tmio T, powerlib_foundation] theorem im_ne_zero_of_line (hT : 0 < T) {u : ℂ} {ν : ℝ}
    (h : u * cexp (-(ν * I) * T) = 1 ∨ conj u * cexp (-(ν * I) * T) = 1)
    (hν : ∀ j : ℤ, ν ≠ j * (Real.pi / T)) : u.im ≠ 0 := by
  intro him
  have hreal : conj u = u := Complex.conj_eq_iff_im.mpr him
  have e : u * cexp (-(ν * I) * T) = 1 := by rcases h with h | h <;> [exact h; rwa [hreal] at h]
  have hu : u = (u.re : ℂ) := (Complex.re_add_im u).symm.trans (by rw [him]; simp)
  have hE : cexp (-(ν * I) * T) = cexp (((-(ν * T)) : ℝ) * I) := by congr 1; push_cast; ring
  have him1 := congrArg Complex.im e
  rw [hu, hE, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him1
  have hre : u.re ≠ 0 := by
    intro h0
    rw [hu, h0] at e
    simp at e
  have hs : Real.sin (-(ν * T)) = 0 := (mul_eq_zero.mp him1).resolve_left hre
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hs
  refine hν (-j) ?_
  push_cast
  field_simp
  linarith

/-! ## The combination rule -/

variable {ι κ o : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype o]

/-- **The combination rule.** Let a record `(u, y)` have two lines `ν₁`, `ν₂` absent from the
input (mean contents of `u` vanish at both, those of `y` do not).
* No LTI model without natural modes at `iν₁` and `iν₂` explains it: every LTI explanation with a
  bounded state has `det(iν₁I − A) = 0` and `det(iν₂I − A) = 0` (rule P twice; an LTI model needs
  two undamped modes exactly at the two lines).
* Every explanation of the output by one real Floquet pair (`y = (z + z̄)/2`,
  `z(t + T) = μ z(t)`, `|μ| = 1`) has both lines among its frequencies, so
  `ν₁ − ν₂ ∈ Ωℤ` or `ν₁ + ν₂ ∈ Ωℤ`; and when `ν₁ ∉ (Ω/2)ℤ` its multiplier is not real
  (a combination-type resonance, not the principal one).
Within the linear class, a pair with `ν₁ + ν₂ ∈ Ωℤ` and neither line in `(Ω/2)ℤ`, at frequencies
where `A` has no eigenvalue, is therefore the signature of a time-varying (parametric) plant with a
complex multiplier pair. -/
@[tmio T, powerlib_foundation] theorem combination_rule (hT : 0 < T) {u : ℝ → κ → ℝ}
    {y : ℝ → o → ℝ} (hu : ContinuousOn u (Ici 0)) {ν₁ ν₂ : ℝ}
    (hU₁ : Tendsto (meanVec T u ν₁) atTop (𝓝 0)) (hU₂ : Tendsto (meanVec T u ν₂) atTop (𝓝 0))
    (hY₁ : ¬ Tendsto (meanVec T y ν₁) atTop (𝓝 0))
    (hY₂ : ¬ Tendsto (meanVec T y ν₂) atTop (𝓝 0)) :
    (∀ (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix o ι ℝ) (D : Matrix o κ ℝ)
        (x : ℝ → ι → ℝ) (K : ℝ), (∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) →
        (∀ t, 0 ≤ t → ‖x t‖ ≤ K) → (∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t) →
        (Linear.characteristicMatrix A (ν₁ * I)).det = 0 ∧
          (Linear.characteristicMatrix A (ν₂ * I)).det = 0) ∧
    (∀ (z : ℝ → o → ℂ) (μ : ℂ), ‖μ‖ = 1 → ContinuousOn z (Ici 0) →
        (∀ t, 0 ≤ t → z (t + T) = μ • z t) →
        (∀ t, 0 ≤ t → ∀ j, (y t j : ℂ) = (z t j + conj (z t j)) / 2) →
        ((∃ m : ℤ, ν₁ - ν₂ = m * (2 * Real.pi / T)) ∨
          (∃ m : ℤ, ν₁ + ν₂ = m * (2 * Real.pi / T))) ∧
        ((∀ j : ℤ, ν₁ ≠ j * (Real.pi / T)) → μ.im ≠ 0)) := by
  refine ⟨fun A B C D x K hx hK hy => ⟨LTI.FrequencyExclusion.det_eq_zero_of_line hT hu hx hK
    hy hU₁ hY₁, LTI.FrequencyExclusion.det_eq_zero_of_line hT hu hx hK hy hU₂ hY₂⟩, ?_⟩
  intro z μ hμ hz hzμ hyz
  -- a line of the record is a frequency of the pair
  have hline : ∀ ν : ℝ, ¬ Tendsto (meanVec T y ν) atTop (𝓝 0) →
      μ * cexp (-(ν * I) * T) = 1 ∨ conj μ * cexp (-(ν * I) * T) = 1 := by
    intro ν hY
    by_contra hc
    push Not at hc
    refine hY (tendsto_pi_nhds.mpr fun j => ?_)
    exact tendsto_windowMean_pair hT ((continuous_apply j).comp_continuousOn hz)
      (fun t ht => hyz t ht j) hμ
      (fun t ht => by simp only [Function.comp_apply, hzμ t ht, Pi.smul_apply, smul_eq_mul])
      hc.1 hc.2
  exact ⟨pair_relation hT hμ (hline ν₁ hY₁) (hline ν₂ hY₂),
    fun hν => im_ne_zero_of_line hT (hline ν₁ hY₁) hν⟩


/-! ## Rational multipliers on an adapted window -/

/-- **The lines of a rational Floquet pair on an adapted window** (`μ = e^{2πip/N}`, the window
lemma `Signature.integral_window_eq_zero_of_root` applied to `z` and to `z̄`). Let
`g = (z + z̄)/2` on `[0, ∞)` with `z` continuous and `z(t + T) = e^{2πip/N} z(t)`. Over the window
`[0, NT]` (index `m` at the frequency `mΩ/N`):
* `c_m(g) = 0` unless `m ≡ p` or `m ≡ −p (mod N)`;
* any two nonzero coefficients `c_{m₁}(g)`, `c_{m₂}(g)` have `N ∣ m₁ − m₂` or `N ∣ m₁ + m₂`, i.e.
  their frequencies satisfy `ν₁ − ν₂ ∈ Ωℤ` or `ν₁ + ν₂ ∈ Ωℤ`. -/
@[tmio T, powerlib_foundation] theorem coeff_window_pair (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {p : ℤ} {g : ℝ → ℝ} {z : ℝ → ℂ} (hz : ContinuousOn z (Ici 0))
    (hgz : ∀ t, 0 ≤ t → (g t : ℂ) = (z t + conj (z t)) / 2)
    (hzp : ∀ t, 0 ≤ t → z (t + T) = cexp (2 * Real.pi * I * p / N) * z t) :
    (∀ m : ℤ, ¬ (N : ℤ) ∣ m - p → ¬ (N : ℤ) ∣ m + p →
      coeff (mul_pos (Nat.cast_pos.mpr hN) hT) g m = 0) ∧
    (∀ m₁ m₂ : ℤ, coeff (mul_pos (Nat.cast_pos.mpr hN) hT) g m₁ ≠ 0 →
      coeff (mul_pos (Nat.cast_pos.mpr hN) hT) g m₂ ≠ 0 →
      (N : ℤ) ∣ m₁ - m₂ ∨ (N : ℤ) ∣ m₁ + m₂) := by
  have hL : (0 : ℝ) < N * T := mul_pos (Nat.cast_pos.mpr hN) hT
  have hzc : ContinuousOn (fun t => conj (z t)) (Ici 0) :=
    Complex.continuous_conj.comp_continuousOn hz
  have hzcp : ∀ t, 0 ≤ t →
      conj (z (t + T)) = cexp (2 * Real.pi * I * ((-p : ℤ) : ℂ) / N) * conj (z t) := by
    intro t ht
    rw [hzp t ht, map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast,
      map_ofNat]
    push_cast
    ring
  have hint : ∀ f : ℝ → ℂ, ContinuousOn f (Ici 0) → ∀ m : ℤ,
      IntervalIntegrable (fun x : ℝ => cexp (-(2 * Real.pi * I * m / (N * T)) * x) * f x)
        MeasureTheory.volume 0 (N * T) := by
    intro f hf m
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (hf.mono ?_)
    intro x hx
    rw [uIcc_of_le hL.le] at hx
    exact hx.1
  have hvan : ∀ m : ℤ, ¬ (N : ℤ) ∣ m - p → ¬ (N : ℤ) ∣ m + p →
      coeff (mul_pos (Nat.cast_pos.mpr hN) hT) g m = 0 := by
    intro m h₁ h₂
    have i₁ := Signature.integral_window_eq_zero_of_root hT hz hN hzp h₁
    have i₂ := Signature.integral_window_eq_zero_of_root hT hzc hN (p := -p) hzcp
      (by rwa [sub_neg_eq_add])
    rw [coeff_eq_integral]
    have e : ∫ x in (0 : ℝ)..N * T, cexp (kernelExp (N * T) m * x) * (g x : ℂ) =
        (1 / 2 : ℂ) * (∫ x in (0 : ℝ)..N * T, cexp (-(2 * Real.pi * I * m / (N * T)) * x) * z x) +
        (1 / 2 : ℂ) * (∫ x in (0 : ℝ)..N * T,
          cexp (-(2 * Real.pi * I * m / (N * T)) * x) * conj (z x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hint z hz m).const_mul _) ((hint _ hzc m).const_mul _)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hL.le] at hx
      simp only [kernelExp]
      rw [hgz x hx.1]
      push_cast
      ring
    rw [e, i₁, i₂]
    ring
  refine ⟨hvan, fun m₁ m₂ h₁ h₂ => ?_⟩
  have hp : ∀ m : ℤ, coeff (mul_pos (Nat.cast_pos.mpr hN) hT) g m ≠ 0 →
      (N : ℤ) ∣ m - p ∨ (N : ℤ) ∣ m + p := by
    intro m hm
    by_contra hc
    push Not at hc
    exact hm (hvan m hc.1 hc.2)
  rcases hp m₁ h₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hp m₂ h₂ with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨a - b, by rw [mul_sub]; linarith⟩
  · exact Or.inr ⟨a + b, by rw [mul_add]; linarith⟩
  · exact Or.inr ⟨a + b, by rw [mul_add]; linarith⟩
  · exact Or.inl ⟨a - b, by rw [mul_sub]; linarith⟩

/-! ## The tongue mode: half-integer content and the P½ verdict -/

section Tongue

variable {X : Type*} [Fintype X] [DecidableEq X] {A : ℝ → Matrix X X ℝ}

/-- **The tongue mode carries half-integer content and is classified parametric by rule P½.**
Let `ẋ = A(t) x` be continuous and `T`-periodic and let its monodromy have a real multiplier
`μ ≤ −1` (the principal tongue) with a real eigenvector `w ≠ 0`; `ρ = ln(−μ)/T ≥ 0`. The mode
`x(t) = Φ(t, 0) w` satisfies:
* half-integer content: its normalized form `e^{−ρt} x(t)` has a nonzero coefficient at an odd
  index over `[0, 2T]` (a line at some `(k + ½)Ω`), and no content at even indices (`kΩ`);
* rule P½: every LTI model `ẋ' = A' x' + B u`, `x = C x' + D u`, with a continuous `T`-periodic
  input and state growth at most `e^{ρt}`, that reproduces the mode on `[0, ∞)` has an eigenvalue
  of `A'` on `ρ + i(ℤ + ½)Ω`. -/
@[tmio T, powerlib_foundation] theorem tongue_signature (hA : Continuous A)
    (hP : Function.Periodic A T) (hT : 0 < T) {μ : ℝ} (hμ : μ ≤ -1) {w : X → ℝ} (hw0 : w ≠ 0)
    (hw : monodromy A T 0 *ᵥ w = μ • w) :
    (∃ (i : X) (k : ℤ), coeff (mul_pos two_pos hT)
      (fun t => Real.exp (-(Real.log (-μ) / T * t)) * (transition A t 0 *ᵥ w) i) (2 * k + 1) ≠ 0) ∧
    (∀ (i : X) (m : ℤ), Even m → coeff (mul_pos two_pos hT)
      (fun t => Real.exp (-(Real.log (-μ) / T * t)) * (transition A t 0 *ᵥ w) i) m = 0) ∧
    ∀ (A' : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix X ι ℝ) (D : Matrix X κ ℝ)
      (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (K : ℝ), ContinuousOn u (Ici 0) →
      (∀ t, 0 ≤ t → u (t + T) = u t) →
      (∀ t, 0 ≤ t → HasDerivAt x (A' *ᵥ x t + B *ᵥ u t) t) →
      (∀ t, 0 ≤ t → ‖Real.exp (-(Real.log (-μ) / T * t)) • x t‖ ≤ K) →
      (∀ t, 0 ≤ t → transition A t 0 *ᵥ w = C *ᵥ x t + D *ᵥ u t) →
      ∃ k : ℤ, (Linear.characteristicMatrix A'
        ((Real.log (-μ) / T : ℝ) + (((2 * k + 1) * Real.pi / T : ℝ) : ℂ) * I)).det = 0 := by
  have hμ0 : μ < 0 := by linarith
  obtain ⟨hmono, hshift, -⟩ := normalized_mode hA hP hT hμ0 hw
  set ρ := Real.log (-μ) / T with hρ
  set B' : ℝ → Matrix X X ℝ := fun r => A r - ρ • 1 with hB'def
  have hB : Continuous B' := hA.sub continuous_const
  have hBP : Function.Periodic B' T := fun r => by simp only [hB'def, hP r]
  have h2T := mul_pos two_pos hT
  have hcongr : ∀ i, ∀ t ∈ Icc 0 (2 * T), (transition B' (0 + t) 0 *ᵥ w) i =
      Real.exp (-(ρ * t)) * (transition A t 0 *ᵥ w) i := fun i t ht => by
    rw [zero_add, hshift t ht.1, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, k, hik⟩ := Subharmonic.antiperiodic_mode_coeff_odd hB hBP hT hw0 hmono
      (s := 0) le_rfl
    exact ⟨i, k, by rwa [coeff_congr_Icc h2T (hcongr i)] at hik⟩
  · intro i m hm
    have := Signature.antiperiodic_mode_coeff_even hB hBP hT hmono (s := 0) le_rfl i hm
    rwa [coeff_congr_Icc h2T (hcongr i)] at this
  · intro A' B C D x u K hu huT hx hK hy
    have hρ0 : 0 ≤ ρ := div_nonneg (Real.log_nonneg (by linarith)) hT.le
    have heρ : Real.exp (ρ * T) = -μ := by
      rw [hρ, div_mul_cancel₀ _ hT.ne', Real.exp_log (by linarith)]
    refine LTI.FrequencyExclusion.det_eq_zero_of_halfInteger hT hρ0 hu huT hx hK hy
      (fun t ht => ?_) ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
    · rw [Periodic.transition_mulVec_add_period hA hP hT hw ht, heρ, neg_neg]
    · have h1 : transition A 0 0 = 1 := LinearSystems.stateTransitionMatrix_self 0
      rw [h1, Matrix.one_mulVec]
      exact hw0

/-- **No Hurwitz LTI model explains a tongue mode.** In the setting of `tongue_signature`, no LTI
model `ẋ' = A' x' + B u`, `x = C x' + D u` with `A'` Hurwitz, a continuous `T`-periodic input and
state growth at most `e^{ρt}` reproduces the mode: `A'` would need an eigenvalue with real part
`ρ ≥ 0`. In particular a stable small-signal (frozen) model with any `T`-periodic injection does
not. -/
@[tmio T, powerlib_foundation] theorem tongue_not_hurwitz {n : ℕ} (hA : Continuous A)
    (hP : Function.Periodic A T) (hT : 0 < T) {μ : ℝ} (hμ : μ ≤ -1) {w : X → ℝ} (hw0 : w ≠ 0)
    (hw : monodromy A T 0 *ᵥ w = μ • w) {A' : Matrix (Fin n) (Fin n) ℝ}
    (hA' : LinearSystems.IsHurwitz A') (B : Matrix (Fin n) κ ℝ) (C : Matrix X (Fin n) ℝ)
    (D : Matrix X κ ℝ) {x : ℝ → Fin n → ℝ} {u : ℝ → κ → ℝ} {K : ℝ}
    (hu : ContinuousOn u (Ici 0)) (huT : ∀ t, 0 ≤ t → u (t + T) = u t)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A' *ᵥ x t + B *ᵥ u t) t)
    (hK : ∀ t, 0 ≤ t → ‖Real.exp (-(Real.log (-μ) / T * t)) • x t‖ ≤ K) :
    ¬ ∀ t, 0 ≤ t → transition A t 0 *ᵥ w = C *ᵥ x t + D *ᵥ u t := by
  intro hy
  obtain ⟨k, hk⟩ := (tongue_signature hA hP hT hμ hw0 hw).2.2 A' B C D x u K hu huT hx hK hy
  refine Criteria.det_characteristicMatrix_ne_zero_of_isHurwitz hA' ?_ hk
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  exact div_nonneg (Real.log_nonneg (by linarith)) hT.le

end Tongue

end powerlib.ParametricResonance.CombinationSignature
