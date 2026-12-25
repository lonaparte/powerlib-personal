import theorem.Dynamics.PolyIdentity
import theorem.GridTiedConverter.GFM.QVDroopHopfInternalZ

/-! # Q–V droop on the Hopf surface, part `InternalFinal`

Part `InternalFinal` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopfNum_eq` — The numerator identity:
  `6 ω² (ω² + ω_q² k²) hopfNum = Re(Z) Re(n₀) + ω Im(Z) Im(n₀)` with the cleared pairing numerators.
* `hopf_final` — theorem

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

/-- The numerator identity: `6 ω² (ω² + ω_q² k²) hopfNum = Re(Z) Re(n₀) + ω Im(Z) Im(n₀)` with the
cleared pairing numerators. -/
@[tmio M, powerlib_domain] theorem hopfNum_eq :
    6 * w ^ 2 * (w ^ 2 + ω ^ 2 * k ^ 2) * hopfNum M D ω w k c μ =
      (3 * c ^ 2 * w ^ 2 * hopfL M D ω k * hopfQ4 M D ω w k * hopfZ1re M D ω w k c μ -
          6 * hopfQ4 M D ω w k * hopfZ2reN M D ω w k c μ +
          hopfL M D ω k * hopfZ3reN M D ω w k c μ) * (-2 * w ^ 2 * (D + 2 * M * k * ω)) +
        w * (3 * c ^ 2 * w * hopfL M D ω k * hopfQ4 M D ω w k * hopfZ1im M D ω w k c μ -
          6 * hopfQ4 M D ω w k * hopfZ2imN M D ω w k c μ +
          hopfL M D ω k * hopfZ3imN M D ω w k c μ) *
          (2 * w * (D * k * ω + M * k ^ 2 * ω ^ 2 - M * w ^ 2)) := by
  simp only [hopfNum, hopfNum1, hopfNum2, hopfNum3, hopfZ1re, hopfZ1im, hopfZ2reN, hopfZ2imN,
    hopfZ3reN, hopfZ3imN, hopfL, hopfQ4]
  poly_rfl

@[tmio M, powerlib_domain] theorem hopf_final (hc : c ≠ 0) (hw : 0 < w)
    (hL : 0 < hopfL M D ω k) :
    1 / (2 * w) * ((((hopfZ1re M D ω w k c μ : ℝ) : ℂ) + ((hopfZ1im M D ω w k c μ : ℝ) : ℂ) * I -
        2 * (((hopfZ2re M D ω w k c μ : ℝ) : ℂ) + ((hopfZ2im M D ω w k c μ : ℝ) : ℂ) * I) +
        (((hopfZ3re M D ω w k c μ : ℝ) : ℂ) + ((hopfZ3im M D ω w k c μ : ℝ) : ℂ) * I)) /
        hopfN0 M D ω w k).re =
      hopfNum M D ω w k c μ / hopfDen M D ω w k c := by
  have hQ1 : 0 < hopfQ1 M D ω w k := by unfold hopfQ1; positivity
  have hQ4 : 0 < hopfQ4 M D ω w k := by unfold hopfQ4; positivity
  have hk2 : 0 < w ^ 2 + ω ^ 2 * k ^ 2 := by positivity
  have hn : Complex.normSq (hopfN0 M D ω w k) =
      4 * w ^ 2 * (w ^ 2 + ω ^ 2 * k ^ 2) * hopfQ1 M D ω w k := by
    simp [Complex.normSq_apply, hopfN0, hopfQ1, hopfL, -Complex.ofReal_mul, -Complex.ofReal_pow,
      -Complex.ofReal_add, -Complex.ofReal_neg, -Complex.ofReal_sub]
    poly_rfl
  rw [Complex.div_re, hn]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, hopfN0]
  have key := hopfNum_eq (M := M) (D := D) (ω := ω) (w := w) (k := k) (c := c) (μ := μ)
  rw [hopfDen, hopfZ2re, hopfZ2im, hopfZ3re, hopfZ3im]
  generalize hopfNum M D ω w k c μ = N at key ⊢
  generalize hopfZ1re M D ω w k c μ = z1r at key ⊢
  generalize hopfZ1im M D ω w k c μ = z1i at key ⊢
  generalize hopfZ2reN M D ω w k c μ = z2r at key ⊢
  generalize hopfZ2imN M D ω w k c μ = z2i at key ⊢
  generalize hopfZ3reN M D ω w k c μ = z3r at key ⊢
  generalize hopfZ3imN M D ω w k c μ = z3i at key ⊢
  generalize hopfL M D ω k = L at key hL hQ1 hQ4 ⊢
  generalize hopfQ1 M D ω w k = Q1 at hQ1 ⊢
  generalize hopfQ4 M D ω w k = Q4 at key hQ4 ⊢
  field_simp
  linear_combination (-1 : ℝ) * key

end Internal
end Core
end powerlib.GFM.QVDroop
