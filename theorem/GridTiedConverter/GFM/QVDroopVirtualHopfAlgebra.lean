import theorem.GridTiedConverter.GFM.QVDroopVirtualHopfData

/-! # Q–V droop with a virtual impedance on the Hopf surface, part `Algebra`

Part `Algebra` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`; see its header for the
model boundary and the literature.

Results
* `hopfNum_eq` — The numerator identity:
  `6 ω² (ω² + ω_q² k²) hopfNum = Re(Z) Re(n₀) + ω Im(Z) Im(n₀)` with the cleared pairing numerators.
* `hopf_final` — theorem
* `hopfNum_neg_hopfA` — **Consistency with the model without virtual impedance**: at its curvatures
  `ρ = −c`, `τ = a = M ω² − D ω_q k` the numerator is `QVDroop.hopfNum`.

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

/-- The numerator identity: `6 ω² (ω² + ω_q² k²) hopfNum = Re(Z) Re(n₀) + ω Im(Z) Im(n₀)` with the
cleared pairing numerators. -/
@[tmio M, powerlib_domain] theorem hopfNum_eq :
    6 * w ^ 2 * (w ^ 2 + ω ^ 2 * k ^ 2) * hopfNum M D ω w k c μ ρ τ =
      (3 * c ^ 2 * w ^ 2 * QVDroop.hopfL M D ω k * QVDroop.hopfQ4 M D ω w k *
            hopfZ1re M D ω w k c μ ρ τ -
          6 * QVDroop.hopfQ4 M D ω w k * hopfZ2reN M D ω w k c μ ρ τ +
          QVDroop.hopfL M D ω k * hopfZ3reN M D ω w k c μ ρ τ) *
          (-2 * w ^ 2 * (D + 2 * M * k * ω)) +
        w * (3 * c ^ 2 * w * QVDroop.hopfL M D ω k * QVDroop.hopfQ4 M D ω w k *
            hopfZ1im M D ω w k c μ ρ τ -
          6 * QVDroop.hopfQ4 M D ω w k * hopfZ2imN M D ω w k c μ ρ τ +
          QVDroop.hopfL M D ω k * hopfZ3imN M D ω w k c μ ρ τ) *
          (2 * w * (D * k * ω + M * k ^ 2 * ω ^ 2 - M * w ^ 2)) := by
  simp only [hopfNum, hopfNum1, hopfNum2, hopfNum3, hopfZ1re, hopfZ1im, hopfZ2reN, hopfZ2imN,
    hopfZ3reN, hopfZ3imN, QVDroop.hopfL, QVDroop.hopfQ4]
  poly_rfl

@[tmio M, powerlib_domain] theorem hopf_final (hc : c ≠ 0) (hw : 0 < w)
    (hL : 0 < QVDroop.hopfL M D ω k) :
    1 / (2 * w) * ((((hopfZ1re M D ω w k c μ ρ τ : ℝ) : ℂ) +
        ((hopfZ1im M D ω w k c μ ρ τ : ℝ) : ℂ) * I -
        2 * (((hopfZ2re M D ω w k c μ ρ τ : ℝ) : ℂ) + ((hopfZ2im M D ω w k c μ ρ τ : ℝ) : ℂ) * I) +
        (((hopfZ3re M D ω w k c μ ρ τ : ℝ) : ℂ) + ((hopfZ3im M D ω w k c μ ρ τ : ℝ) : ℂ) * I)) /
        QVDroop.hopfN0 M D ω w k).re =
      hopfNum M D ω w k c μ ρ τ / QVDroop.hopfDen M D ω w k c := by
  have hQ1 : 0 < QVDroop.hopfQ1 M D ω w k := by unfold QVDroop.hopfQ1; positivity
  have hQ4 : 0 < QVDroop.hopfQ4 M D ω w k := by unfold QVDroop.hopfQ4; positivity
  have hk2 : 0 < w ^ 2 + ω ^ 2 * k ^ 2 := by positivity
  have hn : Complex.normSq (QVDroop.hopfN0 M D ω w k) =
      4 * w ^ 2 * (w ^ 2 + ω ^ 2 * k ^ 2) * QVDroop.hopfQ1 M D ω w k := by
    simp [Complex.normSq_apply, QVDroop.hopfN0, QVDroop.hopfQ1, QVDroop.hopfL,
      -Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_add, -Complex.ofReal_neg,
      -Complex.ofReal_sub]
    poly_rfl
  rw [Complex.div_re, hn]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, QVDroop.hopfN0]
  have key := hopfNum_eq (M := M) (D := D) (ω := ω) (w := w) (k := k) (c := c) (μ := μ) (ρ := ρ)
    (τ := τ)
  rw [QVDroop.hopfDen, hopfZ2re, hopfZ2im, hopfZ3re, hopfZ3im]
  generalize hopfNum M D ω w k c μ ρ τ = N at key ⊢
  generalize hopfZ1re M D ω w k c μ ρ τ = z1r at key ⊢
  generalize hopfZ1im M D ω w k c μ ρ τ = z1i at key ⊢
  generalize hopfZ2reN M D ω w k c μ ρ τ = z2r at key ⊢
  generalize hopfZ2imN M D ω w k c μ ρ τ = z2i at key ⊢
  generalize hopfZ3reN M D ω w k c μ ρ τ = z3r at key ⊢
  generalize hopfZ3imN M D ω w k c μ ρ τ = z3i at key ⊢
  generalize QVDroop.hopfL M D ω k = L at key hL hQ1 hQ4 ⊢
  generalize QVDroop.hopfQ1 M D ω w k = Q1 at hQ1 ⊢
  generalize QVDroop.hopfQ4 M D ω w k = Q4 at key hQ4 ⊢
  field_simp
  linear_combination (-1 : ℝ) * key


end Internal

/-- **Consistency with the model without virtual impedance**: at its curvatures `ρ = −c`,
`τ = a = M ω² − D ω_q k` the numerator is `QVDroop.hopfNum`. -/
@[tmio M, powerlib_domain] theorem hopfNum_neg_hopfA :
    hopfNum M D ω w k c μ (-c) (QVDroop.hopfA M D ω w k) = QVDroop.hopfNum M D ω w k c μ := by
  simp only [hopfNum, hopfNum1, hopfNum2, hopfNum3, QVDroop.hopfNum, QVDroop.hopfNum1,
    QVDroop.hopfNum2, QVDroop.hopfNum3, QVDroop.hopfA]
  poly_rfl


end Core

end QVDroopVirtual

end powerlib.GFM
