import theorem.GridTiedConverter.GFM.QVDroopHopfAlgebra

/-! # Q–V droop on the Hopf surface, part `InternalR`

Part `InternalR` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopf_r` — identity `Linear.complexify … = …`
* `hopf_s` — identity `shift2 … = …`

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

namespace Internal

@[tmio M, powerlib_domain] theorem hopf_r (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (hL : hopfL M D ω k ≠ 0) :
    Linear.complexify (hopfJ M D ω w k c) *ᵥ hopfR M D ω w k c μ =
      bForm M ω (hopfA M D ω w k) (hopfB D ω w k c) c k μ (hopfQ ω w k c)
        (star (hopfQ ω w k c)) := by
  ext i; fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, droopJacobian, hopfR, hopfR0,
    hopfR2, bForm, hopfQ, hopfA, hopfB, Complex.ext_iff, -Complex.ofReal_mul,
    -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub,
    -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; (try simp only [hopfL]); ring)

@[tmio M, powerlib_domain] theorem hopf_s (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (h4 : hopfQ4 M D ω w k ≠ 0) :
    shift2 (Linear.complexify (hopfJ M D ω w k c)) w *ᵥ hopfS M D ω w k c μ =
      bForm M ω (hopfA M D ω w k) (hopfB D ω w k c) c k μ (hopfQ ω w k c) (hopfQ ω w k c) := by
  ext i; fin_cases i
  all_goals simp [shift2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, droopJacobian, hopfS,
    hopfS0re, hopfS0im, hopfS1re, hopfS1im, hopfS2re, hopfS2im, bForm, hopfQ, hopfA, hopfB,
    Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; (try simp only [hopfQ4, hopfL]); ring)


end Internal
end Core
end powerlib.GFM.QVDroop
