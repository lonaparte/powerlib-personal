import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import theorem.Attributes

/-! # The real part of the projection-formula combination (foundation)

Kuznetsov's projection formula for the first Lyapunov coefficient, evaluated on a model whose
eigenvectors and resolvent responses are given in closed form, reduces to the real part of a
combination `c⁻¹ y₁ − 2 (b c)⁻¹ y₂ + (d c)⁻¹ y₃` of three complex responses `y₁, y₂, y₃` with two
complex normalisations `c`, `d` and a real scale `b`. Over a common real denominator that real
part is one real polynomial `Z` in the real and imaginary parts.

Scope.
* Generic algebra over `ℝ` and `ℂ`: complex numbers given by their real and imaginary parts,
  `c = c_r + i c_i`, `d = d_r + i d_i`, `y_k = y_{kr} + i y_{ki}`, a real `b ≠ 0`, `c, d ≠ 0`. No
  model, no family; the instances supply the closed forms of their own responses.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 (the projection
formula for the first Lyapunov coefficient); the identity is checked by `field_simp; ring`.

Results.
* `projZ`: the real numerator `Z(c, d, y₁, y₂, y₃, b)` of the combination.
* `re_projCombination_eq`: `Re(c⁻¹ y₁ − 2 b⁻¹ c⁻¹ y₂ + d⁻¹ c⁻¹ y₃) = Z / (b |c|² |d|²)`.
* `projZ_split`: `Z` is linear in the pairings `y₂`, `y₃`, so a response quadratic in a parameter
  `ν` splits `Z` by the degree in `ν`.

Read by the closed forms of the first Lyapunov coefficient of the four-state VSM on an R–L line
(`theorem/GridTiedConverter/GFM/HopfLyapunovCurrentAlgebraBase.lean` and its successors) and of
the PSC on an R–L line (`theorem/GridTiedConverter/GFM/HopfLinePSCBautinKey.lean` and its
successors).

Family and connection conclusions.
* None: foundation only.
-/

noncomputable section
namespace powerlib.NormalForm.LyapunovCoefficient
open Complex

/-- **The real numerator of the projection-formula combination**:
`Z = (b Re(d y₁) − 2 Re(d y₂) + b Re y₃) Re(c d) + (b Im(d y₁) − 2 Im(d y₂) + b Im y₃) Im(c d)`
in the real and imaginary parts of `c`, `d`, `y₁`, `y₂`, `y₃`. -/
def projZ (cr ci dr di y1r y1i y2r y2i y3r y3i b : ℝ) : ℝ :=
  (b * (dr * y1r - di * y1i) - 2 * (dr * y2r - di * y2i) + b * y3r) * (cr * dr - ci * di) +
    (b * (dr * y1i + di * y1r) - 2 * (dr * y2i + di * y2r) + b * y3i) * (cr * di + ci * dr)

/-- **The real part of the projection-formula combination**: for `b ≠ 0`, `c, d ≠ 0`,
`Re(c⁻¹ y₁ − 2 b⁻¹ c⁻¹ y₂ + d⁻¹ c⁻¹ y₃) = Z / (b |c|² |d|²)` (`Z = projZ`). -/
@[tmio T, powerlib_foundation] theorem re_projCombination_eq
    (cr ci dr di y1r y1i y2r y2i y3r y3i b : ℝ)
    (hb : b ≠ 0) (hc : cr ^ 2 + ci ^ 2 ≠ 0) (hd : dr ^ 2 + di ^ 2 ≠ 0) :
    (((cr : ℂ) + ci * I)⁻¹ * ((y1r : ℂ) + y1i * I) -
        2 * ((b : ℂ)⁻¹ * (((cr : ℂ) + ci * I)⁻¹ * ((y2r : ℂ) + y2i * I))) +
        ((dr : ℂ) + di * I)⁻¹ * (((cr : ℂ) + ci * I)⁻¹ * ((y3r : ℂ) + y3i * I))).re =
      projZ cr ci dr di y1r y1i y2r y2i y3r y3i b /
        (b * ((cr ^ 2 + ci ^ 2) * (dr ^ 2 + di ^ 2))) := by
  unfold projZ
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul,
      sub_zero, zero_add, add_zero, mul_one, neg_zero, zero_div]
  have hc' : cr * cr + ci * ci ≠ 0 := by rw [← sq, ← sq]; exact hc
  have hd' : dr * dr + di * di ≠ 0 := by rw [← sq, ← sq]; exact hd
  have hb' : b * b + 0 * 0 ≠ 0 := by simpa using mul_ne_zero hb hb
  field_simp
  ring

/-- **`Z` is linear in the pairings**: responses `y₂`, `y₃` quadratic in `ν` (and `y₁` free of
`ν`) split `Z` by the degree in `ν`. -/
@[tmio T, powerlib_foundation] theorem projZ_split
    (cr ci dr di y1r y1i u0 u1 u2 v0 v1 v2 x0 x1 x2 z0 z1 z2 ν b : ℝ) :
    projZ cr ci dr di y1r y1i (u0 + ν * u1 + ν ^ 2 * u2) (v0 + ν * v1 + ν ^ 2 * v2)
        (x0 + ν * x1 + ν ^ 2 * x2) (z0 + ν * z1 + ν ^ 2 * z2) b =
      projZ cr ci dr di y1r y1i u0 v0 x0 z0 b + ν * projZ cr ci dr di 0 0 u1 v1 x1 z1 b +
        ν ^ 2 * projZ cr ci dr di 0 0 u2 v2 x2 z2 b := by
  unfold projZ
  ring

end powerlib.NormalForm.LyapunovCoefficient
