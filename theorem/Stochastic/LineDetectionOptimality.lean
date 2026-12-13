import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.LineDetection
import theorem.Stochastic.NeymanPearson

/-! # The energy (periodogram) test is most powerful for a line of unknown phase

For one bin observation `z = (Re, Im)` of a spectral line of known bin amplitude `A ≠ 0` and
phase uniform on `[0, 2π)` in circular Gaussian noise, the energy (periodogram) test
`|z|² > t` is the Neyman–Pearson test of the phase-averaged likelihood ratio, hence most
powerful at its level among all tests of the bin observation (in particular among all tests
invariant under phase rotation, and among all threshold tests `1{I > c}`).

Scope.
* One bin, observation in `ℝ × ℝ` with Lebesgue measure, per-component noise variance `s ≠ 0`
  (`s = v/(2M)` for the DFT bin of `theorem/Stochastic/LineDetection.lean`), known amplitude.
  The alternative density `binDensity1 = f₀ Λ` is the uniform-phase mixture (`binDensity1_eq`);
  its integrability is a hypothesis of `energyTest_most_powerful` (not derived here).
* Unknown amplitude (UMP over `A`) follows because the region `{|z|² > t}` does not depend on
  `A`; this is the same statement for every `A ≠ 0` and is not restated. Several bins and the
  CFAR test with unknown `v` are not covered.
* Generic mathematics; no model.

Source: S. M. Kay, *Fundamentals of Statistical Signal Processing, Vol. II* (1998), §7.6
(unknown-phase sinusoid, `I₀` likelihood ratio); `Stochastic.LineDetection.phaseAvgLR_lt_iff`
(monotone likelihood ratio) and `Stochastic.NeymanPearson.integral_mul_le_threshold`; spectral
detection of forced and parametric oscillations: IEEE PES TR-110 "Forced Oscillations in Power
Systems" (2023) §3, ENTSO-E/WindEurope TG on Forced Oscillations Report (2026).

Corrections.
* Sharpens the scope note of `theorem/Stochastic/LineDetection.lean` ("the Neyman–Pearson /
  UMP-invariant optimality itself is not formalised"): optimality among all tests of the bin
  observation is proved here (known amplitude, one bin).

Results.
* `binDensity0`, `binDensity1`, `binDensity1_eq` — the bin densities under H0 and H1.
* `energyTest_most_powerful` — the energy test is most powerful at its level.
-/

noncomputable section
namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The density of a noise-only bin observation `z = (z₁, z₂)` (circular Gaussian, per-component
variance `s`): `f₀(z) = φ_s(z₁) φ_s(z₂)`. -/
def binDensity0 (s : ℝ≥0) (z : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 s z.1 * gaussianPDFReal 0 s z.2

/-- The density of the bin observation for a line of known bin amplitude `A` and uniform phase,
`f₁(z) = (1/2π) ∫₀^{2π} φ_s(z₁ − A cos ϑ) φ_s(z₂ − A sin ϑ) dϑ = f₀(z) Λ(z)`. -/
def binDensity1 (s : ℝ≥0) (A : ℝ) (z : ℝ × ℝ) : ℝ :=
  binDensity0 s z * phaseAvgLR s A z

/-- `binDensity1` is the phase average of the shifted noise densities:
`f₁(z) = (1/2π) ∫₀^{2π} φ_s(z₁ − A cos ϑ) φ_s(z₂ − A sin ϑ) dϑ`. -/
@[tmio T, powerlib_foundation] theorem binDensity1_eq {s : ℝ≥0} (hs : s ≠ 0) (A : ℝ)
    (z : ℝ × ℝ) :
    binDensity1 s A z = (∫ ϑ in (0 : ℝ)..2 * Real.pi, gaussianPDFReal 0 s (z.1 - A * Real.cos ϑ) *
      gaussianPDFReal 0 s (z.2 - A * Real.sin ϑ)) / (2 * Real.pi) := by
  have h0 : 0 < binDensity0 s z :=
    mul_pos (gaussianPDFReal_pos 0 s _ hs) (gaussianPDFReal_pos 0 s _ hs)
  rw [binDensity1, phaseAvgLR, ← binDensity0]
  field_simp

@[tmio T, powerlib_foundation] private theorem phaseAvgLR_nonneg {s : ℝ≥0} (hs : s ≠ 0) (A : ℝ)
    (z : ℝ × ℝ) : 0 ≤ phaseAvgLR s A z := by
  rw [phaseAvgLR_eq hs]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
  exact fun _ _ => (Real.cosh_pos _).le

/-- **Optimality of the energy detector (Neyman–Pearson).** For a line of known bin amplitude
`A ≠ 0` and unknown phase uniform on `[0, 2π)` in circular Gaussian noise (`s ≠ 0`), the energy
test `|z|² > t` (`t ≥ 0`) is most powerful at its level among all randomized tests `0 ≤ φ ≤ 1` of
the bin observation: if `∫ φ f₀ ≤ P₀(|z|² > t)` then `∫ φ f₁ ≤ P₁(|z|² > t)`. The densities are
`binDensity0` and the phase-averaged `binDensity1`; integrability of `f₁` is a hypothesis. -/
@[tmio T, powerlib_foundation] theorem energyTest_most_powerful {s : ℝ≥0} (hs : s ≠ 0) {A : ℝ}
    (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) (hf₁ : Integrable (binDensity1 s A) volume)
    {φ : ℝ × ℝ → ℝ} (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1)
    (hsize : ∫ z, φ z * binDensity0 s z ≤ ∫ z in {z : ℝ × ℝ | t < z.1 ^ 2 + z.2 ^ 2},
      binDensity0 s z) :
    ∫ z, φ z * binDensity1 s A z ≤
      ∫ z in {z : ℝ × ℝ | t < z.1 ^ 2 + z.2 ^ 2}, binDensity1 s A z := by
  have hf₀ : Integrable (binDensity0 s) volume :=
    (integrable_gaussianPDFReal 0 s).mul_prod (integrable_gaussianPDFReal 0 s)
  set c := phaseAvgLR s A (√t, 0) with hc
  have hreg : {z : ℝ × ℝ | t < z.1 ^ 2 + z.2 ^ 2} =
      {z | c * binDensity0 s z < binDensity1 s A z} := by
    ext z
    simp only [mem_ofPred_eq, binDensity1]
    have h0 : 0 < binDensity0 s z :=
      mul_pos (gaussianPDFReal_pos 0 s _ hs) (gaussianPDFReal_pos 0 s _ hs)
    rw [mul_comm c, mul_lt_mul_iff_right₀ h0, hc, phaseAvgLR_lt_iff hs hA]
    simp [Real.sq_sqrt ht]
  exact NeymanPearson.integral_mul_le_threshold hf₀ hf₁ (phaseAvgLR_nonneg hs A _)
    (T := fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (by fun_prop) hreg hφm hφ hsize

end powerlib.Stochastic.LineDetection
