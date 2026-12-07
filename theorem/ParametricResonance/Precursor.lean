import theorem.Periodic.HarmonicTransfer
import theorem.LinearAlgebra.SemisimplePerturbation
import theorem.ParametricResonance.SlowFlowBranches

/-! # The precursor of parametric resonance: amplification of the half-frequency response

Near the boundary of a half-frequency (flip) tongue a periodic system still has a bounded steady
response to a small probe at half the pump frequency, but it is amplified without bound: the EMP
steady state of `theorem/Periodic/HarmonicTransfer.lean` has `x(0) = (zI − M)⁻¹ g`, `z = e^{iωT}`,
`g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`, and at `ω = Ω/2` (`ωT = π`, `z = −1`) the resolvent is evaluated
next to the critical multiplier `μ_c → −1`. The amplification is measurable before instability: it
is the deterministic precursor of the parametric oscillation.

* Every resolvent is at least the inverse distance to the spectrum,
  `‖(zI − E)⁻¹‖ ≥ 1/dist(z, σ(E))`.
* Modal component, exact and for every EMP response (no invertibility assumed): for left
  eigenvectors `W M = μ W`, `(e^{iωT} − μ) W x(0) = W g`. Hence `‖x(0)‖ ≥ ‖W g‖/(‖W‖ |z − μ|)`,
  and at `z = μ` there is no EMP response when `W g ≠ 0`.
* Upper bound with the eigenprojection `P = V W` of a semisimple multiplier and its reduced
  resolvent `G`: `‖x(0) − P g/(z − μ)‖ ≤ 2 ‖G‖ ‖g − P g‖` for `|z − μ| ‖G‖ ≤ 1/2`.
* Two-state systems, exactly: `d x(0) = (M − (1 + tr M) I) g` with the flip distance
  `d = 1 + tr M + det M = det(I + M) = (1 + μ_c)(1 + det M/μ_c)`; for the resonant normal form
  `d` is between `T² e^{−2σT} δ` and `T² δ`, `δ = σ² + (ω/2 − Ω)² − |c|²` the distance to the
  tongue boundary in the model parameters, so the half-frequency gain is of order `1/δ`.

Scope.
* `ẋ = A(t) x + e^{iωt} b(t)` with `A` continuous, real, `T`-periodic (finite state space, sup norm,
  operator `L∞` norm) and `b` continuous `T`-periodic; EMP responses as in
  `theorem/Periodic/HarmonicTransfer.lean` (global solutions with `T`-periodic profile). The
  precursor is the response at `t = 0` of the profile (`x(0) = p(0)`), i.e. the forced Floquet
  state over one period; its harmonics are `Periodic.HarmonicTransfer.harmonicTransfer`.
* Resolvent bounds: complex square matrices on a finite index type. Semisimple multipliers with
  eigenbases `V`, `W` and multiplicity `|m|` (`LinearAlgebra.Semisimple.reducedResolvent`); a
  simple multiplier is `m = Unit`, `V = r`, `W = lᵀ`, `l r = 1`, `P = r lᵀ`.
* Two-state class: every continuous `T`-periodic `2 × 2` system (damped Mathieu/Hill-type swing
  equations in state form, the resonant normal form `ParametricResonance.NormalForm.nfMatrix`).
  The square-wave (Meissner) model has a discontinuous `A` and is outside the EMP theorems; the
  algebraic identities apply to its monodromy matrix.
* Deterministic probing only; the stochastic (ambient-noise) version is not formalized here.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1 (resonance between a
forced oscillation and a poorly damped mode: the response is amplified by the proximity of the
forcing frequency to a natural mode) and §3.5 (forced response `(jω I − A)⁻¹ B` of each harmonic);
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (parametric excitation
in converter-dominated systems, probing and ambient monitoring of the margin); Yakubovich–
Starzhinskii, *Linear Differential Equations with Periodic Coefficients* (multipliers, the forced
periodic solution, resonance at multipliers); Kato, *Perturbation Theory for Linear Operators*,
Ch. I §5 (eigenprojection, reduced resolvent); Wereley (1991) (harmonic transfer functions).

Results.
* `inv_norm_sub_le_norm_resolvent`, `inv_infDist_le_norm_resolvent` — `‖(zI − E)⁻¹‖ ≥ 1/|z − μ|`
  for every eigenvalue `μ`, and `≥ 1/dist(z, σ(E))`.
* `mul_resolvent_of_left`, `modal_le_norm_resolvent_mulVec` — `W (zI − E)⁻¹ = W/(z − e)` and the
  lower bound `‖W g‖/(‖W‖ |z − e|)`.
* `resolvent_sub_modal`, `precursor_bounds` — semisimple eigenvalue: the non-modal part is
  bounded by `2 ‖G‖ ‖g − P g‖`; two-sided bounds.
* `emp_modal`, `emp_modal_le`, `emp_precursor_bounds` — the same for the EMP steady state of a
  periodic system (unique existence included).
* `det_characteristicMatrix_neg_one`, `one_add_trace_add_det_eq`, `half_frequency_two_state`,
  `half_frequency_gain_two_state` — two-state systems at `ωT = π`: `d x(0) = (M − (1 + tr M) I) g`,
  `‖x(0)‖ = ‖n‖/|d|` for `d ≠ 0`, no EMP response for `d = 0`, `n ≠ 0`.
* `nf_flip_distance`, `nf_flip_distance_bounds`, `nf_half_frequency_precursor` — resonant normal
  form: `d = (1 − e^{(w − σ)T})(1 − e^{−(w + σ)T})`, `T² e^{−2σT} δ ≤ d ≤ T² δ`, and
  `‖n‖/(T² δ) ≤ ‖x(0)‖ ≤ e^{2σT} ‖n‖/(T² δ)`.

Corrections.
* "The gain grows like `c/|1 + μ_c|`" holds with `c ∝ ‖W g‖` (lower bound) and `‖P g‖` (upper
  bound): when the probe does not excite the critical mode (`W g = 0`, e.g. an input direction
  orthogonal to the left Floquet vector) the response stays bounded as `μ_c → −1`, and at the
  boundary an EMP response then still exists (non-uniquely); amplification and resonance both
  require `W g ≠ 0` (two-state: `n ≠ 0`).
* In the two-state class the exact distance is `|1 + tr M + det M| = |1 + μ_c| |1 + μ₂|`, not
  `|1 + μ_c|` alone; the factor `|1 + μ₂| ≥ 1 − |μ₂|` stays away from `0` when the second
  multiplier is damped (`|μ₂| < 1`).
-/

noncomputable section
namespace powerlib.ParametricResonance.Precursor

open Set Matrix Function Complex
open scoped Matrix.Norms.Operator

/-! ## The resolvent near the spectrum -/

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The resolvent is at least the inverse distance to every eigenvalue.** For an eigenvalue `μ`
of `E` and `zI − E` invertible, `‖(zI − E)⁻¹‖ ≥ 1/|z − μ|` (operator `L∞` norm): the eigenvector
`v` has `(zI − E)⁻¹ v = v/(z − μ)`. -/
@[tmio T, powerlib_foundation] theorem inv_norm_sub_le_norm_resolvent {E : Matrix ι ι ℂ}
    {μ z : ℂ} (hμ : μ ∈ spectrum ℂ E) (hz : IsUnit (z • (1 : Matrix ι ι ℂ) - E)) :
    1 / ‖z - μ‖ ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ := by
  obtain ⟨v, hv0, hv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
  have hdet : IsUnit (z • (1 : Matrix ι ι ℂ) - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hz
  have h1 : (z • (1 : Matrix ι ι ℂ) - E) *ᵥ v = (z - μ) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
  have h2 : v = (z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ ((z - μ) • v) := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h3 : ‖v‖ ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ * (‖z - μ‖ * ‖v‖) := by
    conv_lhs => rw [h2]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    rw [norm_smul]
  rcases eq_or_lt_of_le (norm_nonneg (z - μ)) with h0 | hpos
  · rw [← h0, div_zero]; exact norm_nonneg _
  · rw [div_le_iff₀ hpos]
    have h4 : ‖v‖ * 1 ≤ ‖v‖ * (‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ * ‖z - μ‖) := by
      calc ‖v‖ * 1 = ‖v‖ := mul_one _
        _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hvpos

/-- **`‖(zI − E)⁻¹‖ ≥ 1/dist(z, σ(E))`.** For a complex matrix on a nonempty index type and `z` in
the resolvent set. -/
@[tmio T, powerlib_foundation] theorem inv_infDist_le_norm_resolvent [Nonempty ι]
    {E : Matrix ι ι ℂ} {z : ℂ} (hz : IsUnit (z • (1 : Matrix ι ι ℂ) - E)) :
    1 / Metric.infDist z (spectrum ℂ E) ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ := by
  have hne : (spectrum ℂ E).Nonempty := by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' E)
    exact ⟨c, by
      rw [← Matrix.spectrum_toLin']; exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hc⟩
  have hdet : IsUnit (z • (1 : Matrix ι ι ℂ) - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hz
  set R := ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹‖ with hRdef
  have hR : 0 < R := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have h := Matrix.nonsing_inv_mul (z • (1 : Matrix ι ι ℂ) - E) hdet
    rw [h0, Matrix.zero_mul] at h
    exact zero_ne_one h
  have hle : 1 / R ≤ Metric.infDist z (spectrum ℂ E) := by
    by_contra h
    obtain ⟨μ, hμ, hlt⟩ := (Metric.infDist_lt_iff hne).mp (not_le.mp h)
    rw [dist_eq_norm] at hlt
    rcases eq_or_lt_of_le (norm_nonneg (z - μ)) with h0 | hpos
    · have hzμ : z = μ := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      apply spectrum.mem_iff.mp hμ
      rw [Algebra.algebraMap_eq_smul_one, ← hzμ]
      exact hz
    · have h1 := inv_norm_sub_le_norm_resolvent hμ hz
      rw [← hRdef] at h1
      have h2 : 1 / R ≤ ‖z - μ‖ := by
        rw [div_le_iff₀ hR]
        rw [div_le_iff₀ hpos] at h1
        linarith
      linarith
  calc 1 / Metric.infDist z (spectrum ℂ E) ≤ 1 / (1 / R) :=
        one_div_le_one_div_of_le (by positivity) hle
    _ = R := one_div_one_div R

variable {m : Type*} [Fintype m]

omit [Fintype m] in
@[tmio T, powerlib_foundation] private theorem left_eq_smul {E : Matrix ι ι ℂ} {W : Matrix m ι ℂ}
    {e z : ℂ} (hWE : W * E = e • W) (R : Matrix ι ι ℂ)
    (hR : (z • (1 : Matrix ι ι ℂ) - E) * R = 1) : W = (z - e) • (W * R) := by
  have h1 : W * (z • (1 : Matrix ι ι ℂ) - E) = (z - e) • W := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hWE, sub_smul]
  calc W = W * ((z • (1 : Matrix ι ι ℂ) - E) * R) := by rw [hR, Matrix.mul_one]
    _ = (z - e) • (W * R) := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul]

omit [Fintype m] in
/-- **The modal component of the resolvent.** If the rows of `W` are left eigenvectors,
`W E = e W`, then `W (zI − E)⁻¹ = W/(z − e)` for every `z` in the resolvent set: the component of
the response along the eigenprojection is the forcing component divided by `z − e`, exactly. -/
@[tmio T, powerlib_foundation] theorem mul_resolvent_of_left {E : Matrix ι ι ℂ}
    {W : Matrix m ι ℂ} {e z : ℂ} (hWE : W * E = e • W)
    (hz : IsUnit (z • (1 : Matrix ι ι ℂ) - E)) :
    W * (z • (1 : Matrix ι ι ℂ) - E)⁻¹ = (z - e)⁻¹ • W := by
  have hdet : IsUnit (z • (1 : Matrix ι ι ℂ) - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hz
  have h := left_eq_smul hWE _ (Matrix.mul_nonsing_inv _ hdet)
  by_cases hze : z - e = 0
  · rw [hze, zero_smul] at h
    rw [h, Matrix.zero_mul, smul_zero]
  · conv_rhs => rw [h]
    rw [smul_smul, inv_mul_cancel₀ hze, one_smul]

/-- **Lower bound by the modal component.** If `W E = e W` and `zI − E` is invertible, then
`‖(zI − E)⁻¹ g‖ ≥ ‖W g‖/(‖W‖ |z − e|)` for every forcing vector `g`. -/
@[tmio T, powerlib_foundation] theorem modal_le_norm_resolvent_mulVec {E : Matrix ι ι ℂ}
    {W : Matrix m ι ℂ} {e z : ℂ} (hWE : W * E = e • W)
    (hz : IsUnit (z • (1 : Matrix ι ι ℂ) - E)) (g : ι → ℂ) :
    ‖W *ᵥ g‖ / ‖W‖ / ‖z - e‖ ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ g‖ := by
  have hdet : IsUnit (z • (1 : Matrix ι ι ℂ) - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hz
  have h := left_eq_smul hWE _ (Matrix.mul_nonsing_inv _ hdet)
  have h1 : ‖W *ᵥ g‖ ≤ ‖z - e‖ * (‖W‖ * ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ g‖) := by
    conv_lhs => rw [h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, norm_smul]
    exact mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg W) with hW | hW
  · rw [← hW, div_zero, zero_div]; exact norm_nonneg _
  rcases eq_or_lt_of_le (norm_nonneg (z - e)) with hze | hze
  · rw [← hze, div_zero]; exact norm_nonneg _
  rw [div_div, div_le_iff₀ (mul_pos hW hze)]
  linarith [h1]

variable [DecidableEq m]

@[tmio T, powerlib_foundation] private theorem reduced_mul {E : Matrix ι ι ℂ} {e : ℂ}
    {V : Matrix ι m ℂ} {W : Matrix m ι ℂ} (hEV : E * V = e • V) (hWE : W * E = e • W)
    (hWV : W * V = 1) (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) :
    LinearAlgebra.Semisimple.reducedResolvent E e V W * (E - e • (1 : Matrix ι ι ℂ)) =
      1 - V * W := by
  set A := E - e • (1 : Matrix ι ι ℂ) + V * W with hA
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LinearAlgebra.Semisimple.isUnit_bordered hEV hWE hWV hmult)
  have hAV : A * V = V := by
    rw [hA, Matrix.add_mul, Matrix.sub_mul, hEV, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, hWV, Matrix.mul_one]
    abel
  have hWA : W * A = W := by
    rw [hA, Matrix.mul_add, Matrix.mul_sub, hWE, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, hWV, Matrix.one_mul]
    abel
  have hAiV : A⁻¹ * V = V := by
    conv_lhs => rw [← hAV]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have e1 : E - e • (1 : Matrix ι ι ℂ) = A - V * W := by rw [hA]; abel
  rw [LinearAlgebra.Semisimple.reducedResolvent, ← hA, e1, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, ← Matrix.mul_assoc A⁻¹ V W, hAiV,
    Matrix.mul_assoc V W A, hWA, Matrix.mul_assoc V W (V * W), ← Matrix.mul_assoc W V W, hWV,
    Matrix.one_mul]
  abel

/-- **The non-modal part of the response is bounded.** Let `e` be a semisimple eigenvalue of `E`
of multiplicity `m` with right and left eigenbases `E V = e V`, `W E = e W`, `W V = I`
(eigenprojection `P = V W`) and reduced resolvent `G` (`LinearAlgebra.Semisimple.reducedResolvent`).
For `z ≠ e` with `|z − e| ‖G‖ ≤ 1/2`, `zI − E` is invertible and
`‖(zI − E)⁻¹ g − P g/(z − e)‖ ≤ 2 ‖G‖ ‖g − P g‖`. -/
@[tmio T, powerlib_foundation] theorem resolvent_sub_modal {E : Matrix ι ι ℂ} {e : ℂ}
    {V : Matrix ι m ℂ} {W : Matrix m ι ℂ} (hEV : E * V = e • V) (hWE : W * E = e • W)
    (hWV : W * V = 1) (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) {z : ℂ}
    (hz : z ≠ e)
    (hzG : ‖z - e‖ * ‖LinearAlgebra.Semisimple.reducedResolvent E e V W‖ ≤ 1 / 2)
    (g : ι → ℂ) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - E) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ g - (z - e)⁻¹ • ((V * W) *ᵥ g)‖ ≤
        2 * ‖LinearAlgebra.Semisimple.reducedResolvent E e V W‖ * ‖g - (V * W) *ᵥ g‖ := by
  classical
  obtain ⟨hu, -⟩ := LinearAlgebra.Semisimple.resolvent_semisimple hEV hWE hWV hmult hz hzG
  refine ⟨hu, ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  set R := (z • (1 : Matrix ι ι ℂ) - E)⁻¹ with hR
  set G := LinearAlgebra.Semisimple.reducedResolvent E e V W with hG
  set h := g - (V * W) *ᵥ g with hh
  have hze : z - e ≠ 0 := sub_ne_zero.mpr hz
  have hRV : R * V = (z - e)⁻¹ • V := by
    have h1 : (z • (1 : Matrix ι ι ℂ) - E) * V = (z - e) • V := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hEV, sub_smul]
    have h2 : V = (z - e) • (R * V) := by
      calc V = (R * (z • (1 : Matrix ι ι ℂ) - E)) * V := by
            rw [hR, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = (z - e) • (R * V) := by rw [Matrix.mul_assoc, h1, Matrix.mul_smul]
    conv_rhs => rw [h2]
    rw [smul_smul, inv_mul_cancel₀ hze, one_smul]
  have hy : R *ᵥ g - (z - e)⁻¹ • ((V * W) *ᵥ g) = R *ᵥ h := by
    rw [hh, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRV, Matrix.smul_mul,
      Matrix.smul_mulVec]
  rw [hy]
  set y := R *ᵥ h with hydef
  have hWh : W *ᵥ h = 0 := by
    rw [hh, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hWV, Matrix.one_mul,
      sub_self]
  have hWy : W *ᵥ y = 0 := by
    rw [hydef, Matrix.mulVec_mulVec, hR, mul_resolvent_of_left hWE hu, Matrix.smul_mulVec, hWh,
      smul_zero]
  have hRy : (z • (1 : Matrix ι ι ℂ) - E) *ᵥ y = h := by
    rw [hydef, Matrix.mulVec_mulVec, hR, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hzE : z • (1 : Matrix ι ι ℂ) - E = (z - e) • (1 : Matrix ι ι ℂ) - (E - e • 1) := by
    rw [sub_smul]; abel
  have hGz : G * (z • (1 : Matrix ι ι ℂ) - E) = (z - e) • G - (1 - V * W) := by
    rw [hzE, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hG,
      reduced_mul hEV hWE hWV hmult]
  have hGh : G *ᵥ h = (z - e) • (G *ᵥ y) - y := by
    rw [← hRy, Matrix.mulVec_mulVec, hGz, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hWy, Matrix.mulVec_zero,
      sub_zero]
  have hyeq : y = (z - e) • (G *ᵥ y) - G *ᵥ h := by rw [hGh]; abel
  have hn : ‖y‖ ≤ ‖z - e‖ * (‖G‖ * ‖y‖) + ‖G‖ * ‖h‖ := by
    conv_lhs => rw [hyeq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (Matrix.linfty_opNorm_mulVec _ _))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)
  have h2 : ‖z - e‖ * (‖G‖ * ‖y‖) ≤ 1 / 2 * ‖y‖ := by
    calc ‖z - e‖ * (‖G‖ * ‖y‖) = (‖z - e‖ * ‖G‖) * ‖y‖ := by ring
      _ ≤ 1 / 2 * ‖y‖ := mul_le_mul_of_nonneg_right hzG (norm_nonneg _)
  linarith

/-- **Two-sided precursor bounds at a semisimple eigenvalue.** Under the hypotheses of
`resolvent_sub_modal`, for every forcing vector `g`,
`‖W g‖/(‖W‖ |z − e|) ≤ ‖(zI − E)⁻¹ g‖ ≤ ‖P g‖/|z − e| + 2 ‖G‖ ‖g − P g‖`, `P = V W`: the
response grows exactly like `1/|z − e|` as `z → e` iff the forcing excites the eigenprojection. -/
@[tmio T, powerlib_foundation] theorem precursor_bounds {E : Matrix ι ι ℂ} {e : ℂ}
    {V : Matrix ι m ℂ} {W : Matrix m ι ℂ} (hEV : E * V = e • V) (hWE : W * E = e • W)
    (hWV : W * V = 1) (hmult : E.charpoly.rootMultiplicity e = Fintype.card m) {z : ℂ}
    (hz : z ≠ e)
    (hzG : ‖z - e‖ * ‖LinearAlgebra.Semisimple.reducedResolvent E e V W‖ ≤ 1 / 2)
    (g : ι → ℂ) :
    ‖W *ᵥ g‖ / ‖W‖ / ‖z - e‖ ≤ ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ g‖ ∧
      ‖(z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ g‖ ≤ ‖(V * W) *ᵥ g‖ / ‖z - e‖ +
        2 * ‖LinearAlgebra.Semisimple.reducedResolvent E e V W‖ * ‖g - (V * W) *ᵥ g‖ := by
  obtain ⟨hu, hb⟩ := resolvent_sub_modal hEV hWE hWV hmult hz hzG g
  refine ⟨modal_le_norm_resolvent_mulVec hWE hu g, ?_⟩
  have h1 := norm_le_insert' ((z • (1 : Matrix ι ι ℂ) - E)⁻¹ *ᵥ g) ((z - e)⁻¹ • ((V * W) *ᵥ g))
  rw [norm_smul, norm_inv] at h1
  have h2 : ‖z - e‖⁻¹ * ‖(V * W) *ᵥ g‖ = ‖(V * W) *ᵥ g‖ / ‖z - e‖ := by ring
  linarith

end Resolvent

/-! ## The precursor of the EMP response -/

section EMP

open powerlib.Periodic (monodromy transition)
open powerlib.Periodic.HarmonicTransfer

variable {X : Type*} [Fintype X] [DecidableEq X] {A : ℝ → Matrix X X ℝ} {T : ℝ}
variable {m : Type*} [Fintype m]

omit [Fintype m] in
/-- **The modal component of every EMP response.** Let the rows of `W` be left eigenvectors of
the complexified monodromy matrix for the multiplier `μ`, `W M = μ W`. Every global solution
`x(t) = e^{iωt} p(t)`, `p` `T`-periodic, of `ẋ = A(t) x + e^{iωt} b(t)` satisfies
`(e^{iωT} − μ) W x(0) = W g`, `g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`; no invertibility is assumed. -/
@[tmio T, powerlib_foundation] theorem emp_modal (hA : Continuous A) (hP : Periodic A T)
    {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ} {μ : ℂ}
    {W : Matrix m X ℂ} (hWM : W * Linear.complexify (monodromy A T 0) = μ • W)
    {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) :
    (cexp (↑(ω * T) * I) - μ) • (W *ᵥ x 0) = W *ᵥ ∫ s in (0 : ℝ)..T,
      Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s) := by
  have h := (twisted_iff hA hP (continuous_empInput hb ω) (empInput_add_period hbP ω)
    (x := x) hx).mp ((twisted_iff_periodic ω x).mpr hper)
  have h1 : W * Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I)) =
      (cexp (↑(ω * T) * I) - μ) • W := by
    rw [Linear.characteristicMatrix, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hWM,
      sub_smul]
  have h2 := congrArg (W *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec] at h2
  exact h2

/-- **Lower bound for every EMP response.** Under the hypotheses of `emp_modal`,
`‖x(0)‖ ≥ ‖W g‖/(‖W‖ |e^{iωT} − μ|)`: the steady response to a probe at `ω` grows at least like
the inverse distance of `e^{iωT}` to the multiplier `μ` whenever the probe excites the mode. -/
@[tmio T, powerlib_foundation] theorem emp_modal_le (hA : Continuous A) (hP : Periodic A T)
    {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ} {μ : ℂ}
    {W : Matrix m X ℂ} (hWM : W * Linear.complexify (monodromy A T 0) = μ • W)
    {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) :
    ‖W *ᵥ ∫ s in (0 : ℝ)..T,
        Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s)‖ / ‖W‖ /
      ‖cexp (↑(ω * T) * I) - μ‖ ≤ ‖x 0‖ := by
  rw [← emp_modal hA hP hb hbP hWM hx hper, norm_smul]
  have h1 : ‖W *ᵥ x 0‖ ≤ ‖W‖ * ‖x 0‖ := Matrix.linfty_opNorm_mulVec _ _
  rcases eq_or_lt_of_le (norm_nonneg W) with hW | hW
  · rw [← hW, div_zero, zero_div]; exact norm_nonneg _
  rcases eq_or_lt_of_le (norm_nonneg (cexp (↑(ω * T) * I) - μ)) with hz | hz
  · rw [← hz, div_zero]; exact norm_nonneg _
  rw [div_div, div_le_iff₀ (mul_pos hW hz)]
  nlinarith

variable [DecidableEq m]

/-- **Two-sided precursor bounds for the EMP steady state.** Let `μ` be a semisimple Floquet
multiplier with eigenbases `M V = μ V`, `W M = μ W`, `W V = I` of the complexified monodromy
matrix `M` (algebraic multiplicity `|m|`), `P = V W`, `G` its reduced resolvent, and let the probe
frequency satisfy `z = e^{iωT} ≠ μ`, `|z − μ| ‖G‖ ≤ 1/2`. Then the EMP response to `e^{iωt} b(t)`
exists and is unique, and its initial value `x(0) = p(0)` satisfies
`‖W g‖/(‖W‖ |z − μ|) ≤ ‖x(0)‖ ≤ ‖P g‖/|z − μ| + 2 ‖G‖ ‖g − P g‖`,
`g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`. -/
@[tmio T, powerlib_foundation] theorem emp_precursor_bounds (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    {μ : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hMV : Linear.complexify (monodromy A T 0) * V = μ • V)
    (hWM : W * Linear.complexify (monodromy A T 0) = μ • W) (hWV : W * V = 1)
    (hmult : (Linear.complexify (monodromy A T 0)).charpoly.rootMultiplicity μ = Fintype.card m)
    (hz : cexp (↑(ω * T) * I) ≠ μ)
    (hzG : ‖cexp (↑(ω * T) * I) - μ‖ *
      ‖LinearAlgebra.Semisimple.reducedResolvent (Linear.complexify (monodromy A T 0)) μ V W‖ ≤
        1 / 2) :
    (∃! x : ℝ → X → ℂ, (∀ t, HasDerivAt x
        (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t) ∧
        Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) ∧
    ‖W *ᵥ cperiodForcing A (empInput ω b) T‖ / ‖W‖ / ‖cexp (↑(ω * T) * I) - μ‖ ≤
      ‖empResponse A T ω b 0‖ ∧
    ‖empResponse A T ω b 0‖ ≤
      ‖(V * W) *ᵥ cperiodForcing A (empInput ω b) T‖ / ‖cexp (↑(ω * T) * I) - μ‖ +
        2 * ‖LinearAlgebra.Semisimple.reducedResolvent
          (Linear.complexify (monodromy A T 0)) μ V W‖ *
          ‖cperiodForcing A (empInput ω b) T - (V * W) *ᵥ cperiodForcing A (empInput ω b) T‖ := by
  obtain ⟨hu, -⟩ := resolvent_sub_modal hMV hWM hWV hmult hz hzG 0
  have hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  obtain ⟨x, hx, hxu⟩ := emp_existsUnique hA hP hb hbP hdet
  refine ⟨⟨x, hx.1, fun y hy => hxu y ⟨hy, ?_⟩⟩, ?_⟩
  · have := hxu y
    have hy0 := eq_twistedResponse hA hP (continuous_empInput hb ω) (empInput_add_period hbP ω)
      hdet hy.1 ((twisted_iff_periodic ω y).mpr hy.2)
    rw [hy0, twistedResponse_zero]
    rfl
  have h0 : empResponse A T ω b 0 = (cexp (↑(ω * T) * I) • (1 : Matrix X X ℂ) -
      Linear.complexify (monodromy A T 0))⁻¹ *ᵥ cperiodForcing A (empInput ω b) T :=
    twistedResponse_zero _ _ _ _
  rw [h0]
  exact precursor_bounds hMV hWM hWV hmult hz hzG _

end EMP

/-! ## Two-state systems: the exact half-frequency gain -/

section TwoState

open powerlib.Periodic (monodromy transition)
open powerlib.Periodic.HarmonicTransfer

variable {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}

@[tmio T, powerlib_foundation] private theorem two_state_identity (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Linear.complexify M - ((1 + M.trace : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        Linear.characteristicMatrix M (-1) =
      ((1 + M.trace + M.det : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Linear.characteristicMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.one_apply] <;> ring

/-- `det(−I − M) = 1 + tr M + det M = det(I + M)` for a real `2 × 2` matrix. -/
@[tmio T, powerlib_foundation] theorem det_characteristicMatrix_neg_one
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Linear.characteristicMatrix M (-1)).det = ((1 + M.trace + M.det : ℝ) : ℂ) := by
  simp [Linear.characteristicMatrix, Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- **The flip distance is the product over the multipliers.** If `μ ≠ 0` is a Floquet multiplier
of a real `2 × 2` matrix `M` (the other one is `det M/μ`), then
`1 + tr M + det M = (1 + μ)(1 + det M/μ)`. -/
@[tmio T, powerlib_foundation] theorem one_add_trace_add_det_eq (M : Matrix (Fin 2) (Fin 2) ℝ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (Linear.complexify M)) (hμ0 : μ ≠ 0) :
    ((1 + M.trace + M.det : ℝ) : ℂ) = (1 + μ) * (1 + (M.det : ℂ) / μ) := by
  have hdet : (Linear.characteristicMatrix M μ).det = 0 := by
    by_contra h
    apply spectrum.mem_iff.mp hμ
    rw [Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr h
  have hq : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 := by
    rw [← hdet]
    simp [Linear.characteristicMatrix, Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  field_simp
  push_cast
  linear_combination (-1 : ℂ) * hq

/-- **The exact half-frequency gain of a two-state periodic system.** Let `A` be a continuous
`T`-periodic real `2 × 2` matrix, `b` a continuous `T`-periodic input, and probe at half the
pump frequency, `ω T = π` (`e^{iωT} = −1`). Every EMP response `x(t) = e^{iωt} p(t)`
(`p` `T`-periodic) satisfies `d x(0) = (M − (1 + tr M) I) g` with the flip distance
`d = 1 + tr M + det M = det(I + M)` and `g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`. -/
@[tmio T, powerlib_foundation] theorem half_frequency_two_state (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → Fin 2 → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hω : ω * T = Real.pi) {x : ℝ → Fin 2 → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) :
    ((1 + (monodromy A T 0).trace + (monodromy A T 0).det : ℝ) : ℂ) • x 0 =
      (Linear.complexify (monodromy A T 0) -
          ((1 + (monodromy A T 0).trace : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ∫ s in (0 : ℝ)..T, Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s) := by
  have h := (twisted_iff hA hP (continuous_empInput hb ω) (empInput_add_period hbP ω)
    (x := x) hx).mp ((twisted_iff_periodic ω x).mpr hper)
  have hz : cexp (↑(ω * T) * I) = -1 := by
    rw [hω, Complex.exp_pi_mul_I]
  rw [hz] at h
  have h2 := congrArg ((Linear.complexify (monodromy A T 0) -
    ((1 + (monodromy A T 0).trace : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, two_state_identity, Matrix.smul_mulVec, Matrix.one_mulVec]
    at h2
  exact h2

/-- **Precursor gain and resonance of a two-state system at half the pump frequency.** Under the
hypotheses of `half_frequency_two_state`, with `d = 1 + tr M + det M` and
`n = (M − (1 + tr M) I) g`:
* if `d ≠ 0`, the EMP response exists, is unique, and `‖x(0)‖ = ‖n‖/|d|`; for a multiplier
  `μ_c ≠ 0`, `|d| = |1 + μ_c| |1 + det M/μ_c|` (`one_add_trace_add_det_eq`);
* if `d = 0` (a multiplier `−1`: the boundary of the half-frequency tongue) and `n ≠ 0`, no EMP
  response exists (resonance). -/
@[tmio T, powerlib_foundation] theorem half_frequency_gain_two_state (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → Fin 2 → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hω : ω * T = Real.pi) :
    (((1 + (monodromy A T 0).trace + (monodromy A T 0).det : ℝ) ≠ 0) →
      ∃! x : ℝ → Fin 2 → ℂ, ((∀ t, HasDerivAt x
        (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t) ∧
        Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) ∧
        ‖x 0‖ = ‖(Linear.complexify (monodromy A T 0) -
          ((1 + (monodromy A T 0).trace : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
          ∫ s in (0 : ℝ)..T, Linear.complexify (transition A T s) *ᵥ
            (cexp (↑(ω * s) * I) • b s)‖ /
          |1 + (monodromy A T 0).trace + (monodromy A T 0).det|) ∧
    (((1 + (monodromy A T 0).trace + (monodromy A T 0).det : ℝ) = 0) →
      (Linear.complexify (monodromy A T 0) -
          ((1 + (monodromy A T 0).trace : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
          ∫ s in (0 : ℝ)..T, Linear.complexify (transition A T s) *ᵥ
            (cexp (↑(ω * s) * I) • b s) ≠ 0 →
      ¬ ∃ x : ℝ → Fin 2 → ℂ, (∀ t, HasDerivAt x
        (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t) ∧
        Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) := by
  have hz : cexp (↑(ω * T) * I) = -1 := by rw [hω, Complex.exp_pi_mul_I]
  refine ⟨fun hd => ?_, fun hd hn ⟨x, hx, hper⟩ => ?_⟩
  · have hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0 := by
      rw [hz, det_characteristicMatrix_neg_one]
      exact_mod_cast hd
    obtain ⟨x, hx, hxu⟩ := emp_existsUnique hA hP hb hbP hdet
    refine ⟨x, ⟨hx.1, ?_⟩, fun y hy => hxu y ⟨hy.1, ?_⟩⟩
    · have h := half_frequency_two_state hA hP hb hbP hω hx.1.1 hx.1.2
      rw [← h, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      field_simp
    · have hy0 := eq_twistedResponse hA hP (continuous_empInput hb ω)
        (empInput_add_period hbP ω) hdet hy.1.1 ((twisted_iff_periodic ω y).mpr hy.1.2)
      rw [hy0, twistedResponse_zero]
      rfl
  · have h := half_frequency_two_state hA hP hb hbP hω hx hper
    rw [hd, Complex.ofReal_zero, zero_smul] at h
    exact hn h.symm

end TwoState

/-! ## The resonant normal form: the distance to the tongue boundary in its parameters -/

section NormalForm

open powerlib.Periodic (monodromy transition)
open powerlib.ParametricResonance.NormalForm (nfMatrix)

@[tmio T, powerlib_foundation] private theorem one_sub_exp_neg_bounds (x : ℝ) :
    x * Real.exp (-x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  constructor
  · have h := Real.add_one_le_exp x
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-x)).le]
  · have := Real.add_one_le_exp (-x)
    linarith

/-- **The flip distance of the resonant normal form.** For the normal form `nfMatrix σ Ω ω c`
(pump frequency `ω > 0`, period `T = 2π/ω`, detuning `Δ = ω/2 − Ω`) and `w` with
`w² = |c|² − Δ²`, the monodromy matrix `M = −e^{T S}` (`NormalForm.monodromy_nf`) has
`1 + tr M + det M = (1 − e^{(w − σ)T})(1 − e^{−(w + σ)T})`. -/
@[tmio T, powerlib_foundation] theorem nf_flip_distance (σ Ω : ℝ) {ω : ℝ} (hω : 0 < ω) (c : ℂ)
    {w : ℝ} (hw : w ^ 2 = ‖c‖ ^ 2 - (ω / 2 - Ω) ^ 2) :
    1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace +
        (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).det =
      (1 - Real.exp ((w - σ) * (2 * Real.pi / ω))) *
        (1 - Real.exp (-(w + σ) * (2 * Real.pi / ω))) := by
  rw [NormalForm.monodromy_nf σ Ω hω c]
  set T := 2 * Real.pi / ω with hT
  set S := slowFlowMatrix σ (ω / 2 - Ω) c with hS
  have htr : (NormedSpace.exp (T • S)).trace =
      Real.exp ((-σ + w) * T) + Real.exp ((-σ - w) * T) := by
    have h := Branches.trace_exp_slowFlow σ (ω / 2 - Ω) c (w := (w : ℂ))
      (by rw [← Complex.ofReal_pow, hw]) T
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    ring_nf
  have hdet : (NormedSpace.exp (T • S)).det = Real.exp (T * (-2 * σ)) := by
    rw [Periodic.det_exp_smul, hS, trace_slowFlowMatrix]
  rw [Matrix.trace_neg, Matrix.det_neg, htr, hdet, Fintype.card_fin]
  have e1 : Real.exp ((-σ + w) * T) = Real.exp ((w - σ) * T) := by ring_nf
  have e2 : Real.exp ((-σ - w) * T) = Real.exp (-(w + σ) * T) := by ring_nf
  have e3 : Real.exp (T * (-2 * σ)) = Real.exp ((w - σ) * T) * Real.exp (-(w + σ) * T) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2, e3]
  ring

/-- **The flip distance in the model parameters.** If `σ > 0` and
`(ω/2 − Ω)² ≤ |c|² < σ² + (ω/2 − Ω)²` (stable, `NormalForm.schurStable_monodromy_nf_iff`, on the
side of the half-frequency tongue where the slow-flow eigenvalues are real), then with
`T = 2π/ω` and the distance to the tongue boundary `δ = σ² + (ω/2 − Ω)² − |c|² > 0`:
`T² e^{−2σT} δ ≤ 1 + tr M + det M ≤ T² δ`. -/
@[tmio T, powerlib_foundation] theorem nf_flip_distance_bounds {σ : ℝ} (hσ : 0 < σ) (Ω : ℝ)
    {ω : ℝ} (hω : 0 < ω) (c : ℂ) (hc : (ω / 2 - Ω) ^ 2 ≤ ‖c‖ ^ 2)
    (hs : ‖c‖ ^ 2 < σ ^ 2 + (ω / 2 - Ω) ^ 2) :
    (2 * Real.pi / ω) ^ 2 * Real.exp (-(2 * σ * (2 * Real.pi / ω))) *
        (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2) ≤
      1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace +
        (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).det ∧
    1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace +
        (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).det ≤
      (2 * Real.pi / ω) ^ 2 * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2) := by
  set w := Real.sqrt (‖c‖ ^ 2 - (ω / 2 - Ω) ^ 2) with hwdef
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = ‖c‖ ^ 2 - (ω / 2 - Ω) ^ 2 := Real.sq_sqrt (by linarith)
  rw [nf_flip_distance σ Ω hω c hw2]
  set T := 2 * Real.pi / ω with hT
  have hT0 : 0 < T := by positivity
  have hwσ : w < σ := by nlinarith
  have ha : 0 ≤ (σ - w) * T := (mul_pos (by linarith) hT0).le
  have hb : 0 ≤ (σ + w) * T := (mul_pos (by linarith) hT0).le
  obtain ⟨la, ua⟩ := one_sub_exp_neg_bounds ((σ - w) * T)
  obtain ⟨lb, ub⟩ := one_sub_exp_neg_bounds ((σ + w) * T)
  rw [show (w - σ) * T = -((σ - w) * T) by ring, show -(w + σ) * T = -((σ + w) * T) by ring]
  have hδ : σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2 = (σ - w) * (σ + w) := by
    rw [show (σ - w) * (σ + w) = σ ^ 2 - w ^ 2 by ring, hw2]; ring
  have hexp : Real.exp (-(2 * σ * T)) =
      Real.exp (-((σ - w) * T)) * Real.exp (-((σ + w) * T)) := by
    rw [← Real.exp_add]; ring_nf
  have hla : 0 ≤ (σ - w) * T * Real.exp (-((σ - w) * T)) := mul_nonneg ha (Real.exp_pos _).le
  have hlb : 0 ≤ (σ + w) * T * Real.exp (-((σ + w) * T)) := mul_nonneg hb (Real.exp_pos _).le
  constructor
  · calc T ^ 2 * Real.exp (-(2 * σ * T)) * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2) =
          ((σ - w) * T * Real.exp (-((σ - w) * T))) *
            ((σ + w) * T * Real.exp (-((σ + w) * T))) := by rw [hexp, hδ]; ring
      _ ≤ _ := mul_le_mul la lb hlb (hla.trans la)
  · calc _ ≤ ((σ - w) * T) * ((σ + w) * T) := mul_le_mul ua ub (hlb.trans lb) ha
      _ = _ := by rw [hδ]; ring

/-- **The half-frequency precursor of the resonant normal form.** Under the hypotheses of
`nf_flip_distance_bounds`, probe the normal form at half the pump frequency, `ω/2`, with a
continuous `T`-periodic input `b` (`T = 2π/ω`). Every EMP response (it exists and is unique by
`half_frequency_gain_two_state`, the flip distance being positive) satisfies
`‖n‖/(T² δ) ≤ ‖x(0)‖ ≤ e^{2σT} ‖n‖/(T² δ)`, `δ = σ² + (ω/2 − Ω)² − |c|²`,
`n = (M − (1 + tr M) I) ∫₀ᵀ Φ(T, s) e^{iωs/2} b(s) ds`: the half-frequency gain diverges like
`1/δ` at the tongue boundary `|c|² = σ² + (ω/2 − Ω)²`. -/
@[tmio T, powerlib_foundation] theorem nf_half_frequency_precursor {σ : ℝ} (hσ : 0 < σ) (Ω : ℝ)
    {ω : ℝ} (hω : 0 < ω) (c : ℂ) (hc : (ω / 2 - Ω) ^ 2 ≤ ‖c‖ ^ 2)
    (hs : ‖c‖ ^ 2 < σ ^ 2 + (ω / 2 - Ω) ^ 2) {b : ℝ → Fin 2 → ℂ} (hb : Continuous b)
    (hbP : Periodic b (2 * Real.pi / ω)) {x : ℝ → Fin 2 → ℂ}
    (hx : ∀ t, HasDerivAt x
      (Linear.complexify (nfMatrix σ Ω ω c t) *ᵥ x t + cexp (↑(ω / 2 * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω / 2 * t) * I)) • x t) (2 * Real.pi / ω)) :
    ‖(Linear.complexify (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0) -
          ((1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace : ℝ) : ℂ) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ∫ s in (0 : ℝ)..(2 * Real.pi / ω),
          Linear.complexify (transition (nfMatrix σ Ω ω c) (2 * Real.pi / ω) s) *ᵥ
            (cexp (↑(ω / 2 * s) * I) • b s)‖ /
        ((2 * Real.pi / ω) ^ 2 * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2)) ≤ ‖x 0‖ ∧
    ‖x 0‖ ≤ Real.exp (2 * σ * (2 * Real.pi / ω)) *
      ‖(Linear.complexify (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0) -
          ((1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace : ℝ) : ℂ) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ∫ s in (0 : ℝ)..(2 * Real.pi / ω),
          Linear.complexify (transition (nfMatrix σ Ω ω c) (2 * Real.pi / ω) s) *ᵥ
            (cexp (↑(ω / 2 * s) * I) • b s)‖ /
        ((2 * Real.pi / ω) ^ 2 * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2)) := by
  have hω' : ω / 2 * (2 * Real.pi / ω) = Real.pi := by field_simp
  have h := half_frequency_two_state (NormalForm.continuous_nfMatrix σ Ω ω c)
    (NormalForm.periodic_nfMatrix σ Ω hω.ne' c) hb hbP hω' hx hper
  obtain ⟨hlo, hup⟩ := nf_flip_distance_bounds hσ Ω hω c hc hs
  set d := 1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace +
    (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).det with hd
  set n := (Linear.complexify (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0) -
      ((1 + (monodromy (nfMatrix σ Ω ω c) (2 * Real.pi / ω) 0).trace : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
      ∫ s in (0 : ℝ)..(2 * Real.pi / ω),
        Linear.complexify (transition (nfMatrix σ Ω ω c) (2 * Real.pi / ω) s) *ᵥ
          (cexp (↑(ω / 2 * s) * I) • b s) with hn
  set T := 2 * Real.pi / ω with hT
  have hT0 : 0 < T := by positivity
  have hδ : 0 < σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2 := by linarith
  have hE : 0 < T ^ 2 * Real.exp (-(2 * σ * T)) * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2) := by
    positivity
  have hd0 : 0 < d := hE.trans_le hlo
  have hx0 : ‖x 0‖ = ‖n‖ / d := by
    rw [← h, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
    field_simp
  rw [hx0]
  constructor
  · exact div_le_div_of_nonneg_left (norm_nonneg _) hd0 hup
  · calc ‖n‖ / d ≤ ‖n‖ / (T ^ 2 * Real.exp (-(2 * σ * T)) *
          (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2)) := div_le_div_of_nonneg_left (norm_nonneg _) hE hlo
      _ = Real.exp (2 * σ * T) * ‖n‖ / (T ^ 2 * (σ ^ 2 + (ω / 2 - Ω) ^ 2 - ‖c‖ ^ 2)) := by
        rw [Real.exp_neg]
        field_simp

end NormalForm

end powerlib.ParametricResonance.Precursor
