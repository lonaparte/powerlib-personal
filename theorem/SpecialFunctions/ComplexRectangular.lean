import theorem.Attributes
import dependencies.Mathlib

/-! # Real parts and squared norms of complex numbers in rectangular form (foundation)

The real part and the squared norm of `−a − b j` and the squared norm of `c j/4` for real
`a, b, c`, and the real and imaginary parts `a x/(x² + y²)`, `−a y/(x² + y²)` of `a/(x + y j)`
(the conductance and susceptance of an admittance `a/Z` with real `a` and `Z = x + y j`, as in a
reflected impedance `(ωM)²/Z`). The first three are the arithmetic of the first-order Floquet
threshold of a pumped critical pair, where the eigenvalue shift is `λ₁ = −a − b j` (damping
`Re λ₁ = −a`) and the pump coefficient is `g = c j/2` or `c j/4`; the squared norm of `c j/2` is
`ParametricResonance.BlockCoreClosedForm.norm_ofReal_mul_I_div_two_sq`.

Scope.
* Generic complex arithmetic of real parameters; no model family.

Source: elementary algebra, `‖x + y j‖² = x² + y²` (`Complex.sq_norm`, `Complex.normSq_apply`),
`Re(z/w) = Re(z w̄)/|w|²` (`Complex.div_re`, `Complex.div_im`).

Results.
* `re_neg_ofReal_sub_ofReal_mul_I` — `Re(−a − b j) = −a`.
* `norm_neg_ofReal_sub_ofReal_mul_I_sq` — `‖−a − b j‖² = a² + b²`.
* `norm_ofReal_mul_I_div_two_div_two_sq` — `‖c j/4‖² = c²/16`.
* `re_ofReal_div_ofReal_add_ofReal_mul_I`, `im_ofReal_div_ofReal_add_ofReal_mul_I` —
  `Re(a/(x + y j)) = a x/(x² + y²)`, `Im(a/(x + y j)) = −a y/(x² + y²)`.

Corrections.
None.

Family and connection conclusions.
None: static algebra.
-/

namespace powerlib.SpecialFunctions

open Complex

/-- `Re(−a − b j) = −a` for real `a, b`. -/
@[tmio T, powerlib_foundation] theorem re_neg_ofReal_sub_ofReal_mul_I (a b : ℝ) :
    (-(a : ℂ) - (b : ℂ) * I).re = -a := by
  simp

/-- `‖−a − b j‖² = a² + b²` for real `a, b`. -/
@[tmio T, powerlib_foundation] theorem norm_neg_ofReal_sub_ofReal_mul_I_sq (a b : ℝ) :
    ‖-(a : ℂ) - (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- `‖c j/4‖² = c²/16` for real `c` (written `c j/2/2`). -/
@[tmio T, powerlib_foundation] theorem norm_ofReal_mul_I_div_two_div_two_sq (c : ℝ) :
    ‖(c : ℂ) * I / 2 / 2‖ ^ 2 = c ^ 2 / 16 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- `Re(a/(x + y j)) = a x/(x² + y²)` for real `a, x, y`. -/
@[tmio T, powerlib_foundation] theorem re_ofReal_div_ofReal_add_ofReal_mul_I (a x y : ℝ) :
    ((a : ℂ) / ((x : ℂ) + (y : ℂ) * I)).re = a * x / (x ^ 2 + y ^ 2) := by
  simp only [Complex.div_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- `Im(a/(x + y j)) = −a y/(x² + y²)` for real `a, x, y`. -/
@[tmio T, powerlib_foundation] theorem im_ofReal_div_ofReal_add_ofReal_mul_I (a x y : ℝ) :
    ((a : ℂ) / ((x : ℂ) + (y : ℂ) * I)).im = -(a * y / (x ^ 2 + y ^ 2)) := by
  simp only [Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

end powerlib.SpecialFunctions
