import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.LineDetection

/-! # Detection with Gaussian noise: the two-sided tail

The two-sided tail of a centred Gaussian variable, read off the exponential law of the energy of a
circular Gaussian pair (`detectProb_zero`): `P(|X| > η) ≤ e^{−η²/(2v)}`.

Scope.
* One real random variable with law `N(0, v)`, `v ≠ 0`, on an arbitrary probability space.
* Generic mathematics; no model.

Source: S. M. Kay, "Fundamentals of Statistical Signal Processing, Vol. II" (1998) §2.2 (Gaussian
tails) and §7.6 (periodogram detection); detection of oscillations from records as in IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023) §3.

Results.
* `prob_abs_gt_le` — `P(|X| > η) ≤ e^{−η²/(2v)}` for `X ~ N(0, v)`, `η ≥ 0`.
-/

noncomputable section
namespace powerlib.Stochastic.LineDetection

open MeasureTheory ProbabilityTheory Complex Finset Filter Topology
open scoped NNReal ENNReal
open powerlib.Signal.CrossSpectrum (dft)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Two-sided Gaussian tail.** If `X ~ N(0, v)`, `v ≠ 0`, then
`P(|X| > η) ≤ e^{−η²/(2v)}` for `η ≥ 0` (one coordinate of a circular pair: the bound is the
exponential law `detectProb_zero` of `X² + Y²`). -/
@[tmio T, powerlib_foundation] theorem prob_abs_gt_le {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) {η : ℝ} (hη : 0 ≤ η) :
    P.real {ω | η < |X ω|} ≤ Real.exp (-(η ^ 2 / (2 * v))) := by
  set ν := gaussianReal 0 v
  have hA : MeasurableSet {x : ℝ | η < |x|} := measurableSet_lt measurable_const (by fun_prop)
  rw [hX.measureReal_eq (p := fun x => η < |x|) hA]
  have hsub : {x : ℝ | η < |x|} ×ˢ (Set.univ : Set ℝ) ⊆
      {p : ℝ × ℝ | η ^ 2 < (0 + p.1) ^ 2 + p.2 ^ 2} := by
    rintro ⟨a, b⟩ ⟨ha, -⟩
    simp only [Set.mem_ofPred_eq, zero_add] at ha ⊢
    have h1 : η ^ 2 < |a| ^ 2 := by gcongr
    rw [sq_abs] at h1
    nlinarith [sq_nonneg b]
  have hprod : ν.real {x : ℝ | η < |x|} =
      (ν.prod ν).real ({x : ℝ | η < |x|} ×ˢ (Set.univ : Set ℝ)) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  rw [hprod]
  refine (measureReal_mono hsub).trans_eq ?_
  rw [← detectProb, detectProb_zero hv (sq_nonneg η)]

end powerlib.Stochastic.LineDetection
