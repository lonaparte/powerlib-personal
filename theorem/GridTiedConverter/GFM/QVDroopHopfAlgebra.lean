import theorem.GridTiedConverter.GFM.QVDroopHopfDataNum3

/-! # Q–V droop on the Hopf surface, part `Algebra`

Part `Algebra` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopf_right` — The critical right eigenvector of the droop Jacobian on the Hopf surface:
  `J hopfQ = iω hopfQ` (`M, ω_q, c ≠ 0`).
* `hopf_leftY` — The unnormalised conjugate left eigenvector of the droop Jacobian on the Hopf
  surface: `Jᵀ hopfY = iω hopfY` (`M, ω_q, c ≠ 0`).
* `hopf_dotYQ` — The pairing of the critical eigenvectors: `hopfY · hopfQ = hopfN0`.
* `hopfN0_ne` — The normalisation `hopfN0 = 2iω (ω_q k + iω)(D + M ω_q k + iMω)` is nonzero for
  `ω > 0`, `L = D + M ω_q k > 0`.
* `hopf_det` — The determinant of the droop Jacobian on the Hopf surface: `det J = −ω² L/M`.
* `hopf_det2` — The determinant of `2iω − J` on the Hopf surface: `−3ω² L/M − 6ω³ i`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.
-/

noncomputable section
namespace powerlib.GFM.QVDroop
open Complex Matrix Polynomial
open powerlib.Dynamics (State mk3 mk3_zero mk3_one mk3_two state3_ext)
open powerlib.NormalForm.LyapunovCoefficient
open powerlib.Criteria (droopJacobian)

section Core

variable {M D ω w k c μ : ℝ}

/-- The critical right eigenvector of the droop Jacobian on the Hopf surface:
`J hopfQ = iω hopfQ` (`M, ω_q, c ≠ 0`). -/
@[tmio M, powerlib_domain] theorem hopf_right (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    Linear.complexify (hopfJ M D ω w k c) *ᵥ hopfQ ω w k c = ((w : ℂ) * I) • hopfQ ω w k c := by
  ext i; fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, droopJacobian, hopfQ, hopfA,
    hopfB, Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; try ring)

/-- The unnormalised conjugate left eigenvector of the droop Jacobian on the Hopf surface:
`Jᵀ hopfY = iω hopfY` (`M, ω_q, c ≠ 0`). -/
@[tmio M, powerlib_domain] theorem hopf_leftY (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    (Linear.complexify (hopfJ M D ω w k c))ᵀ *ᵥ hopfY M D ω w k c =
      ((w : ℂ) * I) • hopfY M D ω w k c := by
  ext i; fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, droopJacobian, hopfY, hopfA,
    hopfB, Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; try ring)

/-- The pairing of the critical eigenvectors: `hopfY · hopfQ = hopfN0`. -/
@[tmio M, powerlib_domain] theorem hopf_dotYQ (hω : ω ≠ 0) (hc : c ≠ 0) :
    hopfY M D ω w k c ⬝ᵥ hopfQ ω w k c = hopfN0 M D ω w k := by
  simp [dotProduct, Fin.sum_univ_three, hopfY, hopfQ, hopfN0, hopfB, Complex.ext_iff,
    -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; try ring)

/-- The normalisation `hopfN0 = 2iω (ω_q k + iω)(D + M ω_q k + iMω)` is nonzero for `ω > 0`,
`L = D + M ω_q k > 0`. -/
@[tmio M, powerlib_domain] theorem hopfN0_ne (hw : 0 < w) (hL : 0 < hopfL M D ω k) :
    hopfN0 M D ω w k ≠ 0 := by
  have e : hopfN0 M D ω w k = (2 * (w : ℂ) * I) * (((ω * k : ℝ) : ℂ) + (w : ℂ) * I) *
      (((D + M * k * ω : ℝ) : ℂ) + ((M * w : ℝ) : ℂ) * I) := by
    apply Complex.ext <;>
      simp [hopfN0, -Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_add,
        -Complex.ofReal_neg, -Complex.ofReal_sub] <;> ring
  rw [e]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hw.ne')) I_ne_zero
  · intro h; have := congrArg Complex.im h; simp at this; exact hw.ne' this
  · intro h; have := congrArg Complex.re h; simp [hopfL] at this hL; linarith

/-- The determinant of the droop Jacobian on the Hopf surface: `det J = −ω² L/M`. -/
@[tmio M, powerlib_domain] theorem hopf_det (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    (Linear.complexify (hopfJ M D ω w k c)).det =
      ((-(w ^ 2 * hopfL M D ω k / M) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp [droopJacobian, hopfA, hopfB, hopfL, Complex.ext_iff, -Complex.ofReal_mul,
    -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub,
    -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- The determinant of `2iω − J` on the Hopf surface: `−3ω² L/M − 6ω³ i`. -/
@[tmio M, powerlib_domain] theorem hopf_det2 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    (shift2 (Linear.complexify (hopfJ M D ω w k c)) w).det =
      ((-(3 * w ^ 2 * hopfL M D ω k / M)) : ℝ) + ((-6 * w ^ 3 : ℝ) : ℂ) * I := by
  rw [shift2, Matrix.det_fin_three]
  simp [droopJacobian, hopfA, hopfB, hopfL, Complex.ext_iff, -Complex.ofReal_mul,
    -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub,
    -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; try ring)


end Core
end powerlib.GFM.QVDroop
