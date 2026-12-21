import theorem.ParametricResonance.MarginRate

/-! # The margin rate of the full core at fixed `ε`

`BlockAveraging.monodromy_blocks_uniform` writes the monodromy of the `n`-state core
`ẋ = (A₀ + ε(Re{A₁ e^{jωt}} + B) + ε²R_ε(t))x` (`BlockAveraging.fullN`) in blocks
`P = −(I + εT M_slow) + O(ε²)`, `Q, R = O(ε)`, `S = e^{TA_s} + O(ε)` with one constant for every
compact set of first-order matrices `A₁`, and with it the margin expansion
`margin(μ_c) = εT(α₀ − w(r)) + O(ε²)` of a weakened core (`c ↦ c − r c_e`) holds with one constant
for all `r` in a neighbourhood of `0` (`BlockMargin.averagingN_margin_expansion_uniform`). Here
the exact margin at fixed `ε` is shown to have the slow-flow rate `T Re(c_e c̄)/w` as a secant
rate: `(m(ε, r) − m(ε, 0))/(εr) → T Re(c_e c̄)/w` as `ε, r → 0` with `ε/|r| → 0`
(`averagingN_margin_secant_rate`).

Scope.
* Generic: the core of `MarginRate.averagingN_margin_rate` (`fullN`, a continuous bounded `O(ε²)`
  remainder independent of `r`, `ρ(e^{TA_s}) < 1`, `Δ² < |c|²`), with the family of first-order
  matrices `A(r)` continuous in `r` (so that `{A(r) : |r| ≤ r₀}` is compact).
* The exact margin at fixed `ε` is `1 − |μ_c|` for any critical multiplier `μ_c` (real, of
  maximal modulus); the statements hold for every choice of critical multipliers.
* What is proved is a secant rate in the regime `ε ≤ κ|r|`, `|r| ≤ ρ`. The uniform `O(ε²)`
  bound does not control the `r`-derivative of the remainder. The Duhamel derivative of the
  monodromy (`Periodic.hasDerivAt_transition_param`), the derivative of a simple multiplier
  (`Semisimple.hasDerivAt_simple_eigenvalue`) and the resulting pointwise derivative of the exact
  margin at fixed `ε` for a simple critical multiplier
  (`MarginDerivative.fullN_hasDerivAt_margin`) are in
  `theorem/ParametricResonance/MarginDerivative.lean`; its comparison with the slow-flow rate up
  to `O(ε²)` uniformly in `r`, `m'(ε, r) = −εT w'(r) + O(ε²)`, is
  `MarginDerivativeUniform.fullN_margin_derivative_uniform` (the critical multiplier is negative
  and simple, with eigenvectors `w v ≠ 0`; no hypothesis at it).

Source: wave-13 brief, items 4 and 8; `BlockAveraging.monodromy_blocks_uniform`,
`BlockMargin.averagingN_margin_expansion_uniform`, `MarginRate.averagingN_margin_rate`,
`EarlyWarning.margin_sensitivity`; J. A. Sanders, F. Verhulst, J. Murdock, *Averaging Methods in
Nonlinear Dynamical Systems* (2007), ch. 2 (first-order averaging with uniform constants); IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023), §3.3 (energy-based source location).

Results.
* `averagingN_margin_secant_rate` — the secant rate of the exact margin at fixed `ε`.

Corrections.
* `MarginRate` (only the iterated limit `ε → 0`, then `r → 0`): the `O(ε²)` constant is uniform
  in `r`, and the exact margin at fixed `ε` has the slow-flow rate as its secant rate for
  `ε ≪ |r| ≪ 1`; the pointwise `r`-derivative at fixed `ε` exists for a simple critical
  multiplier (`MarginDerivative`), and it equals `−εT w'(r) + O(ε²)` uniformly in `r`
  (`MarginDerivativeUniform`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section

namespace powerlib.ParametricResonance.MarginRate

open Complex Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Margin (margin margin_ofReal)
open TwoToOne (left right)
open BlockAveraging (expS fullN shiftRe shiftIm)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The margin rate of the full core at fixed `ε`, as a secant rate.** In the setting of
`BlockMargin.averagingN_margin_expansion_uniform`, let `w = √(|c|² − Δ²)` and `T = 2π/ω`. For
every `η > 0` there are `ρ, κ > 0` such that for `0 < |r| ≤ ρ`, `0 < ε ≤ κ|r|` and any
critical multipliers `μ₀` of the core at `(ε, 0)` and `μ_r` at `(ε, r)` (real, every multiplier of
modulus at most theirs): `|(margin(μ_r) − margin(μ₀))/(εr) − T Re(c_e c̄)/w| ≤ η`. The exact
margin at fixed `ε` changes with the weakening `r` at `ε` times the slow-flow rate, up to `η`,
for `ε ≪ |r| ≪ 1`. -/
@[tmio T, powerlib_foundation] theorem averagingN_margin_secant_rate {s d ω : ℝ}
    (hω : 0 < ω) (As : Matrix Y Y ℝ) (A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hA : Continuous A) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c cₑ : ℂ}
    (hpump : ∀ r : ℝ, Element.pump (A r).toBlocks₁₁ left right / 2 = c - (r : ℂ) * cₑ)
    (hsplit : (d - shiftIm B) ^ 2 < ‖c‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∃ κ > 0, ∀ r ε : ℝ, r ≠ 0 → |r| ≤ ρ → 0 < ε → ε ≤ κ * |r| → ∀ μ₀ μr : ℝ,
      (μ₀ : ℂ) ∈ spectrum ℂ
        ((Periodic.monodromy (fullN s d ω As (A 0) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) →
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As (A 0) B Rm ε) (2 * Real.pi / ω)
        0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μ₀|) →
      (μr : ℂ) ∈ spectrum ℂ
        ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) →
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω)
        0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μr|) →
      |(margin μr - margin μ₀) / (ε * r) - 2 * Real.pi / ω * ((cₑ * (starRingEnd ℂ) c).re /
        Real.sqrt (‖c‖ ^ 2 - (d - shiftIm B) ^ 2))| ≤ η := by
  set T := 2 * Real.pi / ω with hTdef
  set f : ℝ → ℝ := fun r => T * (s - shiftRe B -
    Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)) with hf
  set rate := T * ((cₑ * (starRingEnd ℂ) c).re / Real.sqrt (‖c‖ ^ 2 - (d - shiftIm B) ^ 2))
    with hrate
  obtain ⟨r₀, hr₀, ε₀, hε₀, K, hK, hunif⟩ :=
    BlockMargin.averagingN_margin_expansion_uniform hω As A hA B Rm hε1 hRc hRb hpump hsplit hρ
  have hder : HasDerivAt f rate 0 := slowCoefficient_hasDerivAt
    (Real.sqrt_pos.mpr (by linarith)) (Real.sq_sqrt (by linarith))
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (hasDerivAt_iff_tendsto_slope.1 hder) (η / 2) (by positivity)
  set ρ := min r₀ (δ₁ / 2) with hρdef
  have hρ0 : 0 < ρ := lt_min hr₀ (by positivity)
  set κ := min (ε₀ / ρ) (η / (4 * (K + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ0, κ, hκ0, fun r ε hr0 hr hε hεr μ₀ μr h0 hc0 hr' hcr => ?_⟩
  have hrpos : 0 < |r| := abs_pos.2 hr0
  have hεε₀ : ε ≤ ε₀ := by
    calc ε ≤ κ * |r| := hεr
      _ ≤ ε₀ / ρ * ρ := mul_le_mul (min_le_left _ _) hr (abs_nonneg r) (by positivity)
      _ = ε₀ := by field_simp
  -- the margins of any two critical multipliers agree
  have hsame : ∀ (x y : ℝ) (Mx : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ), (x : ℂ) ∈ spectrum ℂ Mx →
      (∀ μ ∈ spectrum ℂ Mx, ‖μ‖ ≤ |x|) → (y : ℂ) ∈ spectrum ℂ Mx →
      (∀ μ ∈ spectrum ℂ Mx, ‖μ‖ ≤ |y|) → margin x = margin y := by
    intro x y Mx hx hxc hy hyc
    have h1 := hxc _ hy
    have h2 := hyc _ hx
    rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
    rw [margin_ofReal, margin_ofReal, le_antisymm h2 h1]
  obtain ⟨m0, hm0, hm0c, he0⟩ := hunif 0 (by simp; exact hr₀.le) ε hε hεε₀
  obtain ⟨m1, hm1, hm1c, he1⟩ := hunif r (hr.trans (min_le_left _ _)) ε hε hεε₀
  rw [hsame μ₀ m0 _ h0 hc0 hm0 hm0c, hsame μr m1 _ hr' hcr hm1 hm1c]
  have hf0 : ε * f 0 = ε * (T * (s - shiftRe B -
      Real.sqrt (‖c - ((0 : ℝ) : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2))) := rfl
  -- the slope of the first-order coefficient
  have hsl : |(f r - f 0) / r - rate| ≤ η / 2 := by
    have hmem : r ∈ ({0}ᶜ : Set ℝ) := hr0
    have hd : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact hr.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have := hslope hmem hd
    rw [Real.dist_eq, slope_def_field, sub_zero] at this
    exact this.le
  -- the remainders
  set e0 := margin m0 - ε * f 0 with he0def
  set e1 := margin m1 - ε * f r with he1def
  have hsplit' : (margin m1 - margin m0) / (ε * r) - rate =
      ((f r - f 0) / r - rate) + (e1 - e0) / (ε * r) := by
    rw [he0def, he1def]
    field_simp
    ring
  have hrem : |(e1 - e0) / (ε * r)| ≤ η / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ (by positivity)]
    have h1 : |e1 - e0| ≤ 2 * K * ε ^ 2 := by
      have := abs_sub e1 e0
      linarith [he0, he1]
    have h2 : ε ≤ η / (4 * (K + 1)) * |r| :=
      hεr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg r))
    have h3 : 2 * K * ε ≤ η / 2 * |r| := by
      have h4 : 2 * K * ε ≤ 2 * K * (η / (4 * (K + 1)) * |r|) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 2 * K * (η / (4 * (K + 1)) * |r|) ≤ η / 2 * |r| := by
        rw [show 2 * K * (η / (4 * (K + 1)) * |r|) = (K / (K + 1)) * (η / 2 * |r|) by
          field_simp; ring]
        have : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have : 0 ≤ η / 2 * |r| := by positivity
        nlinarith
      linarith
    calc |e1 - e0| ≤ 2 * K * ε ^ 2 := h1
      _ = (2 * K * ε) * ε := by ring
      _ ≤ (η / 2 * |r|) * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = η / 2 * (ε * |r|) := by ring
  rw [hsplit']
  calc |((f r - f 0) / r - rate) + (e1 - e0) / (ε * r)|
      ≤ |(f r - f 0) / r - rate| + |(e1 - e0) / (ε * r)| := abs_add_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hsl hrem
    _ = η := by ring

end powerlib.ParametricResonance.MarginRate
