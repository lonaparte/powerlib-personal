import theorem.Attributes
import dependencies.Mathlib

/-! # Real parts and squared norms of complex numbers in rectangular form (foundation)

The real part and the squared norm of `−a − b j` and the squared norm of `c j/4` for real
`a, b, c`. They are the arithmetic of the first-order Floquet threshold of a pumped critical pair,
where the eigenvalue shift is `λ₁ = −a − b j` (damping `Re λ₁ = −a`) and the pump coefficient is
`g = c j/2` or `c j/4`; the squared norm of `c j/2` is
`ParametricResonance.BlockCoreClosedForm.norm_ofReal_mul_I_div_two_sq`.

Scope.
* Generic complex arithmetic of real parameters; no model family.

Source: elementary algebra, `‖x + y j‖² = x² + y²` (`Complex.sq_norm`, `Complex.normSq_apply`).

Results.
* `re_neg_ofReal_sub_ofReal_mul_I` — `Re(−a − b j) = −a`.
* `norm_neg_ofReal_sub_ofReal_mul_I_sq` — `‖−a − b j‖² = a² + b²`.
* `norm_ofReal_mul_I_div_two_div_two_sq` — `‖c j/4‖² = c²/16`.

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

end powerlib.SpecialFunctions
