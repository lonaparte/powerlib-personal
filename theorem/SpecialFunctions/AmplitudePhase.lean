import dependencies.Mathlib
import theorem.Attributes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Amplitude-phase form of a pair of reals and of a complex phasor (foundation)

A pair `(W, f)` with amplitude `B = √(W² + f²)` and phase `a = arcsin (f / B)` in `[−π/2, π/2]`
is `(±B cos a, B sin a)`: the cosine part is `B cos a = |W|`, so the phase reproduces `W` up to its
sign (the sine part `B sin a = f` is `SpecialFunctions.mul_sin_arcsin_div`). A complex phasor `A`
rotated by `e^{jθ}` has the polar parts `Re(A e^{jθ}) = |A| cos(θ + arg A)` and
`Im(A e^{jθ}) = |A| sin(θ + arg A)`.

Scope.
* Pure trigonometry of real and complex numbers; no model family. No hypothesis on `(W, f)`: for
  `B = 0` both sides vanish; no hypothesis on `A` (`arg 0 = 0`, both sides vanish).

Source: the amplitude-phase form `W cos x + f sin x = B sin(x + a)` of a sinusoid (elementary
trigonometry, `Real.cos_arcsin`); used by the line potentials of a lossless cycle
(`theorem/PowerSystem/Network/Swing/CycleMinimum.lean`, amplitude `amp` and base angle `base`)
and the representatives in `(−π/2, π/2)` of angles with positive cosine
(`theorem/PowerSystem/Network/Swing/Four.lean`, `exists_rep_of_cos_pos`); the polar form
`|A| e^{j arg A} = A` (Mathlib `Complex.norm_mul_exp_arg_mul_I`).

Results.
* `sqrt_mul_cos_arcsin`: `√(W² + f²) cos (arcsin (f / √(W² + f²))) = |W|`.
* `cos_arcsin_sin`: `cos (arcsin (sin x)) = |cos x|` (the case `(W, f) = (cos x, sin x)`, `B = 1`).
* `re_mul_exp_mul_I`, `im_mul_exp_mul_I`: `Re(A e^{jθ}) = |A| cos(θ + arg A)`,
  `Im(A e^{jθ}) = |A| sin(θ + arg A)`.

Family and connection conclusions.
* None: foundation only.
-/

noncomputable section
namespace powerlib.SpecialFunctions
open Real

/-- The cosine part of the amplitude-phase form: with `B = √(W² + f²)`,
`B cos (arcsin (f / B)) = |W|`. -/
@[tmio T, powerlib_foundation] theorem sqrt_mul_cos_arcsin (W f : ℝ) :
    √(W ^ 2 + f ^ 2) * cos (arcsin (f / √(W ^ 2 + f ^ 2))) = |W| := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = √(W ^ 2 + f ^ 2) := ⟨_, rfl⟩
  rw [← hBdef]
  have hB2 : B ^ 2 = W ^ 2 + f ^ 2 := by rw [hBdef, sq_sqrt (by positivity)]
  rcases (hBdef ▸ sqrt_nonneg _ : 0 ≤ B).eq_or_lt with h0 | hB
  · have hW : W = 0 := by nlinarith [sq_nonneg W, sq_nonneg f]
    rw [← h0, hW, zero_mul, abs_zero]
  rw [cos_arcsin]
  have : 1 - (f / B) ^ 2 = W ^ 2 / B ^ 2 := by
    rw [eq_div_iff (by positivity), sub_mul, div_pow, div_mul_cancel₀ _ (by positivity)]
    linarith
  rw [this, sqrt_div' _ (sq_nonneg _), sqrt_sq hB.le, sqrt_sq_eq_abs]
  field_simp

/-- An angle and its arcsine-of-sine representative have cosines of the same magnitude. -/
@[tmio T, powerlib_foundation] theorem cos_arcsin_sin (x : ℝ) : cos (arcsin (sin x)) = |cos x| := by
  have h := sqrt_mul_cos_arcsin (cos x) (sin x)
  rwa [cos_sq_add_sin_sq, sqrt_one, div_one, one_mul] at h

/-- The real part of a rotated phasor in polar form: `Re(A e^{jθ}) = |A| cos(θ + arg A)`. -/
@[tmio T, powerlib_foundation] theorem re_mul_exp_mul_I (A : ℂ) (θ : ℝ) :
    (A * Complex.exp (θ * Complex.I)).re = ‖A‖ * cos (θ + Complex.arg A) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, add_comm (Complex.arg A)]

/-- The imaginary part of a rotated phasor in polar form: `Im(A e^{jθ}) = |A| sin(θ + arg A)`. -/
@[tmio T, powerlib_foundation] theorem im_mul_exp_mul_I (A : ℂ) (θ : ℝ) :
    (A * Complex.exp (θ * Complex.I)).im = ‖A‖ * sin (θ + Complex.arg A) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, add_comm (Complex.arg A)]

end powerlib.SpecialFunctions
