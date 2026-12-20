import theorem.GridTiedConverter.GFM.QVDroopVirtualHopfData

/-! # Q–V droop with a virtual impedance on the Hopf surface, part `Resolvent`

Part `Resolvent` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`; see its header for the
model boundary and the literature.

Results
* `hopf_r` — identity `Linear.complexify … = …`
* `hopf_s` — identity `shift2 … = …`
* `hopf_Z1` — identity `QVDroop.hopfY … = …`
* `hopf_Z2` — identity `QVDroop.hopfY … = …`
* `hopf_Z3_lin` — `⟨ȳ, B(q̄, v)⟩` is linear in `v₀`, `v₂`.
* `hopf_Z3` — identity `QVDroop.hopfY … = …`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`.
-/

noncomputable section
namespace powerlib.GFM.QVDroopVirtual
open Complex Matrix Polynomial
open powerlib.Dynamics (State mk3 mk3_zero mk3_one mk3_two state3_ext)
open powerlib.NormalForm.LyapunovCoefficient
open powerlib.Criteria (droopJacobian)

section Core

variable {M D ω w k c μ ρ τ : ℝ}

namespace Internal

@[tmio M, powerlib_domain] theorem hopf_r (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (hL : QVDroop.hopfL M D ω k ≠ 0) :
    Linear.complexify (QVDroop.hopfJ M D ω w k c) *ᵥ hopfR M D ω w k c μ ρ τ =
      bForm M ω (QVDroop.hopfA M D ω w k) (QVDroop.hopfB D ω w k c) c k μ ρ τ
        (QVDroop.hopfQ ω w k c) (star (QVDroop.hopfQ ω w k c)) := by
  ext i; fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, droopJacobian, hopfR, hopfR0,
    hopfR2, bForm, QVDroop.hopfQ, QVDroop.hopfA, QVDroop.hopfB, Complex.ext_iff,
    -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; (try simp only [QVDroop.hopfL]); ring)

@[tmio M, powerlib_domain] theorem hopf_s (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (h4 : QVDroop.hopfQ4 M D ω w k ≠ 0) :
    shift2 (Linear.complexify (QVDroop.hopfJ M D ω w k c)) w *ᵥ hopfS M D ω w k c μ ρ τ =
      bForm M ω (QVDroop.hopfA M D ω w k) (QVDroop.hopfB D ω w k c) c k μ ρ τ
        (QVDroop.hopfQ ω w k c) (QVDroop.hopfQ ω w k c) := by
  ext i; fin_cases i
  all_goals simp [shift2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, droopJacobian, hopfS,
    hopfS0re, hopfS0im, hopfS1re, hopfS1im, hopfS2re, hopfS2im, bForm, QVDroop.hopfQ,
    QVDroop.hopfA, QVDroop.hopfB, Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div,
    -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add,
    -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; (try simp only [QVDroop.hopfQ4, QVDroop.hopfL]); ring)

@[tmio M, powerlib_domain] theorem hopf_Z1 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    QVDroop.hopfY M D ω w k c ⬝ᵥ cForm M ω (QVDroop.hopfA M D ω w k) c μ ρ τ
        (QVDroop.hopfQ ω w k c) (QVDroop.hopfQ ω w k c) (star (QVDroop.hopfQ ω w k c)) =
      ((hopfZ1re M D ω w k c μ ρ τ : ℝ) : ℂ) + ((hopfZ1im M D ω w k c μ ρ τ : ℝ) : ℂ) * I := by
  simp [dotProduct, Fin.sum_univ_three, cForm, QVDroop.hopfY, QVDroop.hopfQ, QVDroop.hopfA,
    QVDroop.hopfB, hopfZ1re, hopfZ1im, Complex.ext_iff, -Complex.ofReal_mul,
    -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_sub,
    -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; ring)

@[tmio M, powerlib_domain] theorem hopf_Z2 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (hL : QVDroop.hopfL M D ω k ≠ 0) :
    QVDroop.hopfY M D ω w k c ⬝ᵥ bForm M ω (QVDroop.hopfA M D ω w k) (QVDroop.hopfB D ω w k c)
        c k μ ρ τ (QVDroop.hopfQ ω w k c) (hopfR M D ω w k c μ ρ τ) =
      ((hopfZ2re M D ω w k c μ ρ τ : ℝ) : ℂ) + ((hopfZ2im M D ω w k c μ ρ τ : ℝ) : ℂ) * I := by
  simp [dotProduct, Fin.sum_univ_three, bForm, QVDroop.hopfY, QVDroop.hopfQ, hopfR, hopfR0,
    hopfR2, QVDroop.hopfA, QVDroop.hopfB, hopfZ2re, hopfZ2im, hopfZ2reN, hopfZ2imN,
    Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (field_simp; ring)

/-- `⟨ȳ, B(q̄, v)⟩` is linear in `v₀`, `v₂`. -/
@[tmio M, powerlib_domain] theorem hopf_Z3_lin (v : Fin 3 → ℂ) :
    QVDroop.hopfY M D ω w k c ⬝ᵥ bForm M ω (QVDroop.hopfA M D ω w k) (QVDroop.hopfB D ω w k c)
        c k μ ρ τ (star (QVDroop.hopfQ ω w k c)) v =
      v 0 * (QVDroop.hopfY M D ω w k c 1 * (-((ρ / M : ℝ) : ℂ) * star (QVDroop.hopfQ ω w k c) 0 +
          ((μ * QVDroop.hopfA M D ω w k / M : ℝ) : ℂ) * star (QVDroop.hopfQ ω w k c) 2) +
        QVDroop.hopfY M D ω w k c 2 * (((ω * τ : ℝ) : ℂ) * star (QVDroop.hopfQ ω w k c) 0 -
          ((ω * μ * c : ℝ) : ℂ) * star (QVDroop.hopfQ ω w k c) 2)) +
      v 2 * (QVDroop.hopfY M D ω w k c 1 * (((μ * QVDroop.hopfA M D ω w k / M : ℝ) : ℂ) *
          star (QVDroop.hopfQ ω w k c) 0 -
          ((μ * (QVDroop.hopfB D ω w k c + μ * ρ) / M : ℝ) : ℂ) *
          star (QVDroop.hopfQ ω w k c) 2) +
        QVDroop.hopfY M D ω w k c 2 * (-((ω * μ * c : ℝ) : ℂ) * star (QVDroop.hopfQ ω w k c) 0 +
          ((ω * μ * (k - 1 + μ * τ) : ℝ) : ℂ) * star (QVDroop.hopfQ ω w k c) 2)) := by
  simp only [dotProduct, Fin.sum_univ_three, bForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

@[tmio M, powerlib_domain] theorem hopf_Z3 (hM : M ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (h4 : QVDroop.hopfQ4 M D ω w k ≠ 0) :
    QVDroop.hopfY M D ω w k c ⬝ᵥ bForm M ω (QVDroop.hopfA M D ω w k) (QVDroop.hopfB D ω w k c)
        c k μ ρ τ (star (QVDroop.hopfQ ω w k c)) (hopfS M D ω w k c μ ρ τ) =
      ((hopfZ3re M D ω w k c μ ρ τ : ℝ) : ℂ) + ((hopfZ3im M D ω w k c μ ρ τ : ℝ) : ℂ) * I := by
  rw [hopf_Z3_lin]
  simp only [hopfS, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp [QVDroop.hopfY, QVDroop.hopfQ, QVDroop.hopfA, QVDroop.hopfB, Complex.ext_iff,
    -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals
    simp only [hopfS0re, hopfS0im, hopfS2re, hopfS2im, hopfZ3re, hopfZ3im, hopfZ3reN, hopfZ3imN]
    field_simp
    ring


end Internal

end Core

end QVDroopVirtual

end powerlib.GFM
