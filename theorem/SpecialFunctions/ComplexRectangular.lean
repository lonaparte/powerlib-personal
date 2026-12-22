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
* `neg_ofReal_mul_div_parts` — `Re` and `‖·‖²` of `−c(νj + a)/(2(νj + σ))`, `σ ≠ 0`.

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

/-- `Re` and `‖·‖²` of `−c(νj + a)/(2(νj + σ))` for real `c, a, σ, ν`, `σ ≠ 0`:
`−(c/2)(σa + ν²)/(σ² + ν²)` and `(c/2)²(a² + ν²)/(σ² + ν²)`. -/
@[tmio T, powerlib_foundation] theorem neg_ofReal_mul_div_parts (c a σ ν : ℝ) (hσ : σ ≠ 0) :
    (-(c : ℂ) * (((ν : ℂ) * I + a) / (2 * ((ν : ℂ) * I + σ)))).re =
        -(c / 2) * ((σ * a + ν ^ 2) / (σ ^ 2 + ν ^ 2)) ∧
      ‖-(c : ℂ) * (((ν : ℂ) * I + a) / (2 * ((ν : ℂ) * I + σ)))‖ ^ 2 =
        (c / 2) ^ 2 * ((a ^ 2 + ν ^ 2) / (σ ^ 2 + ν ^ 2)) := by
  have hd : σ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have e : -(c : ℂ) * (((ν : ℂ) * I + a) / (2 * ((ν : ℂ) * I + σ))) =
      ((-(c / 2) * ((σ * a + ν ^ 2) / (σ ^ 2 + ν ^ 2)) : ℝ) : ℂ) +
        ((-(c / 2) * ((σ * ν - a * ν) / (σ ^ 2 + ν ^ 2)) : ℝ) : ℂ) * I := by
    have hz : (ν : ℂ) * I + σ ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      exact hσ this
    have hdc : ((σ ^ 2 + ν ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast at hdc ⊢
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  refine ⟨by ring, ?_⟩
  field_simp
  ring

end powerlib.SpecialFunctions
