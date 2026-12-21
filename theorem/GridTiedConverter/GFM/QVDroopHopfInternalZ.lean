import theorem.GridTiedConverter.GFM.QVDroopHopfInternalR

/-! # Q–V droop on the Hopf surface, part `InternalZ`

Part `InternalZ` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopf_Z1` — identity `hopfY … = …`
* `hopf_Z2` — identity `hopfY … = …`
* `hopf_Z3_lin` — `⟨ȳ, B(q̄, v)⟩` is linear in `v₀`, `v₂`.
* `hopf_Z3` — identity `hopfY … = …`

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

@[tmio M, powerlib_domain] theorem hopf_Z1 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    hopfY M D ω w k c ⬝ᵥ cForm M ω (hopfA M D ω w k) c μ (hopfQ ω w k c) (hopfQ ω w k c)
        (star (hopfQ ω w k c)) =
      ((hopfZ1re M D ω w k c μ : ℝ) : ℂ) + ((hopfZ1im M D ω w k c μ : ℝ) : ℂ) * I := by
  simp [dotProduct, Fin.sum_univ_three, cForm, hopfY, hopfQ, hopfA, hopfB, hopfZ1re, hopfZ1im,
    Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; ring)

@[tmio M, powerlib_domain] theorem hopf_Z2 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (hL : hopfL M D ω k ≠ 0) :
    hopfY M D ω w k c ⬝ᵥ bForm M ω (hopfA M D ω w k) (hopfB D ω w k c) c k μ (hopfQ ω w k c)
        (hopfR M D ω w k c μ) =
      ((hopfZ2re M D ω w k c μ : ℝ) : ℂ) + ((hopfZ2im M D ω w k c μ : ℝ) : ℂ) * I := by
  simp [dotProduct, Fin.sum_univ_three, bForm, hopfY, hopfQ, hopfR, hopfR0, hopfR2, hopfA,
    hopfB, hopfZ2re, hopfZ2im, hopfZ2reN, hopfZ2imN, Complex.ext_iff, -Complex.ofReal_mul,
    -Complex.ofReal_div,
    -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add,
    -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; ring)

/-- `⟨ȳ, B(q̄, v)⟩` is linear in `v₀`, `v₂`. -/
@[tmio M, powerlib_domain] theorem hopf_Z3_lin (v : Fin 3 → ℂ) :
    hopfY M D ω w k c ⬝ᵥ bForm M ω (hopfA M D ω w k) (hopfB D ω w k c) c k μ
        (star (hopfQ ω w k c)) v =
      v 0 * (hopfY M D ω w k c 1 * (((c / M : ℝ) : ℂ) * star (hopfQ ω w k c) 0 +
          ((μ * hopfA M D ω w k / M : ℝ) : ℂ) * star (hopfQ ω w k c) 2) +
        hopfY M D ω w k c 2 * (((ω * hopfA M D ω w k : ℝ) : ℂ) * star (hopfQ ω w k c) 0 -
          ((ω * μ * c : ℝ) : ℂ) * star (hopfQ ω w k c) 2)) +
      v 2 * (hopfY M D ω w k c 1 * (((μ * hopfA M D ω w k / M : ℝ) : ℂ) *
          star (hopfQ ω w k c) 0 - ((μ * (hopfB D ω w k c - μ * c) / M : ℝ) : ℂ) *
          star (hopfQ ω w k c) 2) +
        hopfY M D ω w k c 2 * (-((ω * μ * c : ℝ) : ℂ) * star (hopfQ ω w k c) 0 +
          ((ω * μ * (k - 1 + μ * hopfA M D ω w k) : ℝ) : ℂ) * star (hopfQ ω w k c) 2)) := by
  simp only [dotProduct, Fin.sum_univ_three, bForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

@[tmio M, powerlib_domain] theorem hopf_Z3 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (h4 : hopfQ4 M D ω w k ≠ 0) :
    hopfY M D ω w k c ⬝ᵥ bForm M ω (hopfA M D ω w k) (hopfB D ω w k c) c k μ
        (star (hopfQ ω w k c)) (hopfS M D ω w k c μ) =
      ((hopfZ3re M D ω w k c μ : ℝ) : ℂ) + ((hopfZ3im M D ω w k c μ : ℝ) : ℂ) * I := by
  rw [hopf_Z3_lin]
  simp only [hopfS, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp [hopfY, hopfQ, hopfA, hopfB, Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div,
    -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add,
    -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals
    simp only [hopfS0re, hopfS0im, hopfS2re, hopfS2im, hopfZ3re, hopfZ3im, hopfZ3reN, hopfZ3imN]
    field_simp
    ring

end Internal
end Core
end powerlib.GFM.QVDroop
