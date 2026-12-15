import theorem.ParametricResonance.BlockMargin
import theorem.ParametricResonance.EarlyWarning

/-! # The margin rate of the full periodic system and the slow-flow element power

`EarlyWarning.margin_sensitivity` and `EarlyWarning.tuned_sensitivity` compute, in the slow flow
`Ȧ = −(α₀ + iΔ)A + cĀ`, the rate at which weakening an element (`c ↦ c − r c_e`) changes the flip
margin, and identify it at exact tuning with the element power `P_e = 2 Re(c_e Ā²)` on the
critical mode. This file transfers the statement to the monodromy of the full `n`-state core
`ẋ = (A₀ + εA₁(t) + ε²R)x` of `BlockAveraging` (`fullN`): the margin of its critical Floquet
multiplier is `εT(α₀ − w) + O(ε²)`, `w = √(|c|² − Δ²)`
(`BlockMargin.averagingN_margin_expansion`), and the first-order coefficient `T(α₀ − w(r))` of
the weakened system has the slow-flow rate `T Re(c_e c̄)/w` at `r = 0`; at exact tuning `Δ = 0`
this rate is `T P_e/(2|A|²)` and is positive iff the element injects energy
(`averagingN_margin_rate`, `averagingN_tuned_margin_rate`).

Scope.
* Generic: the `n`-state core of `BlockAveraging.averagingN_unstable` (`fullN`, any continuous
  bounded `O(ε²)` remainder, `ρ(e^{TA_s}) < 1`), in the regime of real, distinct slow-flow
  exponents `Δ² < |c|²` (inside or outside the tongue); `T = 2π/ω`.
* The weakening of an element is a family `A(r)` of first-order matrices whose pump coefficient
  is `c − r c_e` (`Element.pump`); the remainder `R` is the same for all `r`.
* What is proved here is the iterated limit: for each fixed `r` near `0`,
  `margin(μ_c(ε, r)) = εT(α₀ − w(r)) + O_r(ε²)`, and `d/dr [T(α₀ − w(r))]` at `r = 0` is the
  slow-flow rate. The `O(ε²)` bound uniform in `r` and the slow-flow rate as the secant rate of
  the exact margin at fixed `ε` (`ε ≪ |r| ≪ 1`) are `MarginRateUniform`
  (`averagingN_margin_expansion_uniform`, `averagingN_margin_secant_rate`, from
  `BlockAveraging.monodromy_blocks_uniform`); the pointwise `r`-derivative at fixed `ε` is not
  proved.

Source: wave-13 brief, item 4; `EarlyWarning.margin_sensitivity`, `EarlyWarning.tuned_sensitivity`,
`EarlyWarning.elementPower_critical`, `BlockMargin.block_margin`, `BlockAveraging.monodromy_blocks`;
IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023), §3.3 (energy-based source
location); Landau–Lifshitz, *Mechanics*, §27.

Results.
* `slowCoefficient_hasDerivAt` — `d/dr [T(α₀ − √(|c − r c_e|² − Δ²))] = T Re(c_e c̄)/w` at `0`.
* `averagingN_margin_rate` — both together for a family of weakened cores.
* `averagingN_tuned_margin_rate` — at `Δ = 0` the rate is `T P_e/(2|A|²)`, positive iff `P_e > 0`.

Corrections.
None.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers, energy attribution).
-/

noncomputable section
namespace powerlib.ParametricResonance.MarginRate

open Complex Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Margin (margin)
open EarlyWarning (elementPower)
open TwoToOne (left right)
open BlockAveraging (expS fullN shiftRe shiftIm)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The slow-flow rate of the first-order margin coefficient.** For `w > 0`,
`w² = |c|² − Δ²`: `r ↦ T(α₀ − √(|c − r c_e|² − Δ²))` has derivative `T Re(c_e c̄)/w` at `r = 0`
(weakening an element with `Re(c_e c̄) > 0` increases the margin to first order). -/
@[tmio T, powerlib_foundation] theorem slowCoefficient_hasDerivAt {α₀ Δ T w : ℝ} {c cₑ : ℂ}
    (hw : 0 < w) (hw2 : w ^ 2 = ‖c‖ ^ 2 - Δ ^ 2) :
    HasDerivAt (fun r : ℝ => T * (α₀ - Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)))
      (T * ((cₑ * (starRingEnd ℂ) c).re / w)) 0 := by
  set q := (cₑ * (starRingEnd ℂ) c).re with hq'
  have hsq : ∀ r : ℝ, ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 =
      (‖c‖ ^ 2 - Δ ^ 2) + r * (-2 * q) + r ^ 2 * ‖cₑ‖ ^ 2 := by
    intro r
    simp only [hq', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h1 : HasDerivAt (fun r : ℝ => r * (-2 * q)) (1 * (-2 * q)) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const (-2 * q)
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2 * ‖cₑ‖ ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖cₑ‖ ^ 2)
  have hqd : HasDerivAt (fun r : ℝ => ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2) (-2 * q) 0 := by
    have := (h1.const_add (‖c‖ ^ 2 - Δ ^ 2)).add h2
    convert this using 1
    · funext r
      simp only [Pi.add_apply]
      exact hsq r
    · ring
  have hq0 : ‖c - ((0 : ℝ) : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 = w ^ 2 := by
    simp [hw2]
  have hsqrt := hqd.sqrt (by rw [hq0]; positivity)
  rw [hq0, Real.sqrt_sq hw.le] at hsqrt
  have hfin := (hsqrt.const_sub α₀).const_mul T
  convert hfin using 1
  field_simp

/-- **The margin rate of a weakened core.** Let `A(r)` be a family of first-order matrices of the
`n`-state core whose pump coefficient is `c − r c_e` (weakening the element `c_e` by `r`), with
`Δ² < |c|²`, `w = √(|c|² − Δ²)`, `ρ(e^{TA_s}) < 1`. Then
* for every `r` near `0` the critical multiplier of the full monodromy has
  `margin(μ_c) = εT(α₀ − w(r)) + O(ε²)`, `w(r) = √(|c − r c_e|² − Δ²)`;
* the first-order coefficient `T(α₀ − w(r))` has derivative `T Re(c_e c̄)/w` at `r = 0`, the
  slow-flow rate of `EarlyWarning.margin_sensitivity` at first order in `ε`. -/
@[tmio T, powerlib_foundation] theorem averagingN_margin_rate {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c cₑ : ℂ}
    (hpump : ∀ r : ℝ, Element.pump (A r).toBlocks₁₁ left right / 2 = c - (r : ℂ) * cₑ)
    (hsplit : (d - shiftIm B) ^ 2 < ‖c‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    (∀ᶠ r in 𝓝 (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ
      ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω)
        0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
      |margin μc - ε * (2 * Real.pi / ω * (s - shiftRe B -
          Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)))| ≤ K * ε ^ 2) ∧
    HasDerivAt (fun r : ℝ => 2 * Real.pi / ω * (s - shiftRe B -
        Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)))
      (2 * Real.pi / ω * ((cₑ * (starRingEnd ℂ) c).re /
        Real.sqrt (‖c‖ ^ 2 - (d - shiftIm B) ^ 2))) 0 := by
  refine ⟨?_, slowCoefficient_hasDerivAt (Real.sqrt_pos.mpr (by linarith))
    (Real.sq_sqrt (by linarith))⟩
  have hcont : ContinuousAt (fun r : ℝ => ‖c - (r : ℂ) * cₑ‖ ^ 2) 0 := by fun_prop
  have hev := (continuousAt_const (y := (d - shiftIm B) ^ 2)).eventually_lt hcont
    (by simpa using hsplit)
  filter_upwards [hev] with r hr
  have h := BlockMargin.averagingN_margin_expansion (s := s) hω As (A r) B Rm hε1 hRc hRb
    (by rw [hpump]; exact hr) hρ
  simpa only [hpump] using h

/-- **At exact tuning the margin rate of the full core is the element power.** In the setting of
`averagingN_margin_rate` with `Δ = d − b = 0` and `c ≠ 0`, let `A_c ≠ 0` be a critical mode of the
slow flow, `−α₀A_c + cĀ_c = (|c| − α₀)A_c`. Then the first-order margin coefficient has
derivative `T P_e/(2|A_c|²)` at `r = 0`, `P_e = 2 Re(c_e Ā_c²)` the power of the element on the
critical mode, and this rate is positive iff `P_e > 0`. -/
@[tmio T, powerlib_foundation] theorem averagingN_tuned_margin_rate {α₀ T : ℝ} (hT : 0 < T)
    {c cₑ Ac : ℂ} (hc : c ≠ 0) (hAc0 : Ac ≠ 0)
    (hAc : slowFlowField α₀ 0 c Ac = ((‖c‖ - α₀ : ℝ) : ℂ) * Ac) :
    HasDerivAt (fun r : ℝ => T * (α₀ - Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - 0 ^ 2)))
        (T * (elementPower cₑ Ac / (2 * ‖Ac‖ ^ 2))) 0 ∧
      (0 < elementPower cₑ Ac ↔ 0 < T * (elementPower cₑ Ac / (2 * ‖Ac‖ ^ 2))) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hApos : 0 < ‖Ac‖ := norm_pos_iff.2 hAc0
  have hP := EarlyWarning.elementPower_critical hc hAc cₑ
  have hval : elementPower cₑ Ac / (2 * ‖Ac‖ ^ 2) = (cₑ * (starRingEnd ℂ) c).re / ‖c‖ := by
    rw [hP]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hval]
    exact slowCoefficient_hasDerivAt hcpos (by ring)
  · have hc' : 0 < T / (2 * ‖Ac‖ ^ 2) := by positivity
    rw [show T * (elementPower cₑ Ac / (2 * ‖Ac‖ ^ 2)) =
      T / (2 * ‖Ac‖ ^ 2) * elementPower cₑ Ac by ring]
    exact (mul_pos_iff_of_pos_left hc').symm

end powerlib.ParametricResonance.MarginRate
