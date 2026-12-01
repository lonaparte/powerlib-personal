import theorem.Criteria.RouthComplex

/-! # The Bilharz determinants of complex cubics, quartics and quintics (foundation)

Routh–Hurwitz for complex polynomials in determinant form (Bilharz): a complex polynomial is
Hurwitz iff the even-order leading principal minors `Δ₂, Δ₄, …, Δ_{2n}` of its Bilharz matrix are
positive. The determinants are given here as explicit polynomials in the real and imaginary parts
of the coefficients, so that the criterion of a model with symbolic parameters is a list of
explicit polynomial inequalities in those parameters.

Scope.
* Static algebra of complex polynomials of degree 3 and 4 (any nonzero complex leading
  coefficient) and 5 (monic). "Hurwitz" means every root has negative real part. No model family
  is defined.

Source: H. Bilharz, *Z. Angew. Math. Mech.* 24 (1944) 77–82 (the determinant criterion for complex
coefficients); E. Frank, *Bull. Amer. Math. Soc.* 52 (1946) 144–157; M. Marden, *Geometry of
Polynomials* (1966), §40. The Bilharz matrix of `f` of degree `n`: write `j^{−n} f(j y) = P(y) +
j Q(y)` with real `P, Q`; its rows are the coefficient rows of `P` and `−Q` (leading coefficient
first), the `k`-th pair shifted by `k − 1` places. The determinants were expanded by exact
fraction-free elimination over `ℤ[x, y]` (computer algebra, discovery evidence) and every identity
used below is checked here by `ring`. The proof is the complex Routh step
(`Criteria.hurwitz_iff_routhStepC`): it is a row elimination of the Bilharz matrix, so the
determinants of `f` are those of its Routh-reduced polynomial times powers of `Re a_{n−1}`, and
multiplying a polynomial by `c ≠ 0` multiplies `Δ_{2k}` by `|c|^{2k}`.

Results.
* Polynomials (`BilharzPoly`, in the parts `cr, ci, x_k, y_k` of `c` and `a_k = x_k + j y_k`):
  `cubic2`, `cubic4`, `cubic6` (`c s³ + a₂ s² + a₁ s + a₀`; 2, 11, 34 terms), `quartic2`, …,
  `quartic8` (`c s⁴ + a₃ s³ + … + a₀`; 2, 11, 72, 219 terms), `quintic2`, …, `quintic10`
  (`s⁵ + a₄ s⁴ + … + a₀`; 1, 4, 28, 181, 549 terms; the larger ones are sums of parts of at most
  40 terms). Their complex forms `cubicBilharz2` … `quinticBilharz10`.
* **Complex cubic, complex leading coefficient**: `complexCubicHom_roots_re_neg_iff` (`c ≠ 0`);
  for `c = 1` the three determinants are the conditions of
  `Criteria.complexCubic_roots_re_neg_iff` (`Δ₆ = complexCubicDet`).
* **Complex quartic**: `complexQuartic_roots_re_neg_iff` (monic: `Δ₂ = Re a₃`, `Δ₄`, `Δ₆`, `Δ₈`
  positive) and `complexQuarticHom_roots_re_neg_iff` (`c ≠ 0`).
* **Complex quintic**: `complexQuintic_roots_re_neg_iff` (monic: `Δ₂ = Re a₄`, `Δ₄`, …, `Δ₁₀`
  positive).

Family and connection conclusions.
* None: static algebra. Model families read the criteria through their characteristic
  polynomials (`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerRouth.lean`).
-/

noncomputable section
namespace powerlib.Criteria
open Polynomial
open scoped ComplexConjugate

/-! ## The determinants as polynomials -/

namespace BilharzPoly

/-- The Bilharz determinant `Δ₂` of the cubic `c s³ + a₂ s² + a₁ s + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (2 terms). -/
def cubic2 (cr ci x2 y2 _x1 _y1 _x0 _y0 : ℝ) : ℝ :=
  cr * x2 + ci * y2

/-- The Bilharz determinant `Δ₄` of the cubic `c s³ + a₂ s² + a₁ s + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (11 terms). -/
def cubic4 (cr ci x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -cr ^ 2 * x2 * x0 - cr ^ 2 * y1 ^ 2 - cr * ci * x2 * y0 - cr * ci * y2 * x0
  + 2 * cr * ci * x1 * y1 + cr * x2 ^ 2 * x1 + cr * x2 * y2 * y1 - ci ^ 2 * y2 * y0
  - ci ^ 2 * x1 ^ 2 + ci * x2 * y2 * x1 + ci * y2 ^ 2 * y1

/-- The Bilharz determinant `Δ₆` of the cubic `c s³ + a₂ s² + a₁ s + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (34 terms). -/
def cubic6 (cr ci x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  cr ^ 3 * x0 ^ 3 + 3 * cr ^ 2 * ci * x0 ^ 2 * y0 - 2 * cr ^ 2 * x2 * x1 * x0 ^ 2
  - 3 * cr ^ 2 * x2 * y1 * x0 * y0 + cr ^ 2 * y2 * y1 * x0 ^ 2 - cr ^ 2 * x1 * y1 ^ 2 * x0
  - cr ^ 2 * y1 ^ 3 * y0 + 3 * cr * ci ^ 2 * x0 * y0 ^ 2 - cr * ci * x2 * x1 * x0 * y0
  - 3 * cr * ci * x2 * y1 * y0 ^ 2 - 3 * cr * ci * y2 * x1 * x0 ^ 2
  - cr * ci * y2 * y1 * x0 * y0 + 2 * cr * ci * x1 ^ 2 * y1 * x0
  + 2 * cr * ci * x1 * y1 ^ 2 * y0 - cr * x2 ^ 3 * y0 ^ 2 + 2 * cr * x2 ^ 2 * y2 * x0 * y0
  + cr * x2 ^ 2 * x1 ^ 2 * x0 + cr * x2 ^ 2 * x1 * y1 * y0 - cr * x2 * y2 ^ 2 * x0 ^ 2
  + cr * x2 * y2 * x1 * y1 * x0 + cr * x2 * y2 * y1 ^ 2 * y0 + ci ^ 3 * y0 ^ 3
  + ci ^ 2 * x2 * x1 * y0 ^ 2 - 3 * ci ^ 2 * y2 * x1 * x0 * y0 - 2 * ci ^ 2 * y2 * y1 * y0 ^ 2
  - ci ^ 2 * x1 ^ 3 * x0 - ci ^ 2 * x1 ^ 2 * y1 * y0 - ci * x2 ^ 2 * y2 * y0 ^ 2
  + 2 * ci * x2 * y2 ^ 2 * x0 * y0 + ci * x2 * y2 * x1 ^ 2 * x0 + ci * x2 * y2 * x1 * y1 * y0
  - ci * y2 ^ 3 * x0 ^ 2 + ci * y2 ^ 2 * x1 * y1 * x0 + ci * y2 ^ 2 * y1 ^ 2 * y0

/-- The Bilharz determinant `Δ₂` of the quartic `c s⁴ + a₃ s³ + … + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (2 terms). -/
def quartic2 (cr ci x3 y3 _x2 _y2 _x1 _y1 _x0 _y0 : ℝ) : ℝ :=
  cr * x3 + ci * y3

/-- The Bilharz determinant `Δ₄` of the quartic `c s⁴ + a₃ s³ + … + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (11 terms). -/
def quartic4 (cr ci x3 y3 x2 y2 x1 y1 _x0 _y0 : ℝ) : ℝ :=
  -cr ^ 2 * x3 * x1 - cr ^ 2 * y2 ^ 2 - cr * ci * x3 * y1 - cr * ci * y3 * x1
  + 2 * cr * ci * x2 * y2 + cr * x3 ^ 2 * x2 + cr * x3 * y3 * y2 - ci ^ 2 * y3 * y1
  - ci ^ 2 * x2 ^ 2 + ci * x3 * y3 * x2 + ci * y3 ^ 2 * y2

/-- Terms 1–40 of `quartic6`. -/
def quartic6_0 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -cr ^ 3 * x3 * y0 ^ 2 + 2 * cr ^ 3 * y2 * x1 * y0 + cr ^ 3 * x1 ^ 3
  + 2 * cr ^ 2 * ci * x3 * x0 * y0 - cr ^ 2 * ci * y3 * y0 ^ 2 - 2 * cr ^ 2 * ci * x2 * x1 * y0
  - 2 * cr ^ 2 * ci * y2 * x1 * x0 + 2 * cr ^ 2 * ci * y2 * y1 * y0
  + 3 * cr ^ 2 * ci * x1 ^ 2 * y1 + cr ^ 2 * x3 ^ 2 * x1 * x0 + 2 * cr ^ 2 * x3 ^ 2 * y1 * y0
  - cr ^ 2 * x3 * y3 * x1 * y0 - 2 * cr ^ 2 * x3 * x2 * x1 ^ 2 + cr ^ 2 * x3 * y2 ^ 2 * x0
  - 3 * cr ^ 2 * x3 * y2 * x1 * y1 + cr ^ 2 * y3 * y2 ^ 2 * y0 + cr ^ 2 * y3 * y2 * x1 ^ 2
  - cr ^ 2 * x2 * y2 ^ 2 * x1 - cr ^ 2 * y2 ^ 3 * y1 - cr * ci ^ 2 * x3 * x0 ^ 2
  + 2 * cr * ci ^ 2 * y3 * x0 * y0 + 2 * cr * ci ^ 2 * x2 * x1 * x0
  - 2 * cr * ci ^ 2 * x2 * y1 * y0 - 2 * cr * ci ^ 2 * y2 * y1 * x0
  + 3 * cr * ci ^ 2 * x1 * y1 ^ 2 - cr * ci * x3 ^ 2 * y1 * x0 + 3 * cr * ci * x3 * y3 * x1 * x0
  + 3 * cr * ci * x3 * y3 * y1 * y0 - 2 * cr * ci * x3 * x2 * y2 * x0
  - cr * ci * x3 * x2 * x1 * y1 - 3 * cr * ci * x3 * y2 * y1 ^ 2 - cr * ci * y3 ^ 2 * x1 * y0
  - 2 * cr * ci * y3 * x2 * y2 * y0 - 3 * cr * ci * y3 * x2 * x1 ^ 2
  - cr * ci * y3 * y2 * x1 * y1 + 2 * cr * ci * x2 ^ 2 * y2 * x1
  + 2 * cr * ci * x2 * y2 ^ 2 * y1 - cr * x3 ^ 3 * x2 * x0 - cr * x3 ^ 3 * y1 ^ 2
  - cr * x3 ^ 2 * y3 * x2 * y0

/-- Terms 41–72 of `quartic6`. -/
def quartic6_1 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -cr * x3 ^ 2 * y3 * y2 * x0 + 2 * cr * x3 ^ 2 * y3 * x1 * y1 + cr * x3 ^ 2 * x2 ^ 2 * x1
  + cr * x3 ^ 2 * x2 * y2 * y1 - cr * x3 * y3 ^ 2 * y2 * y0 - cr * x3 * y3 ^ 2 * x1 ^ 2
  + cr * x3 * y3 * x2 * y2 * x1 + cr * x3 * y3 * y2 ^ 2 * y1 - ci ^ 3 * y3 * x0 ^ 2
  + 2 * ci ^ 3 * x2 * y1 * x0 + ci ^ 3 * y1 ^ 3 - ci ^ 2 * x3 * y3 * y1 * x0
  + ci ^ 2 * x3 * x2 ^ 2 * x0 + ci ^ 2 * x3 * x2 * y1 ^ 2 + 2 * ci ^ 2 * y3 ^ 2 * x1 * x0
  + ci ^ 2 * y3 ^ 2 * y1 * y0 + ci ^ 2 * y3 * x2 ^ 2 * y0 - 3 * ci ^ 2 * y3 * x2 * x1 * y1
  - 2 * ci ^ 2 * y3 * y2 * y1 ^ 2 - ci ^ 2 * x2 ^ 3 * x1 - ci ^ 2 * x2 ^ 2 * y2 * y1
  - ci * x3 ^ 2 * y3 * x2 * x0 - ci * x3 ^ 2 * y3 * y1 ^ 2 - ci * x3 * y3 ^ 2 * x2 * y0
  - ci * x3 * y3 ^ 2 * y2 * x0 + 2 * ci * x3 * y3 ^ 2 * x1 * y1 + ci * x3 * y3 * x2 ^ 2 * x1
  + ci * x3 * y3 * x2 * y2 * y1 - ci * y3 ^ 3 * y2 * y0 - ci * y3 ^ 3 * x1 ^ 2
  + ci * y3 ^ 2 * x2 * y2 * x1 + ci * y3 ^ 2 * y2 ^ 2 * y1

/-- The Bilharz determinant `Δ₆` of the quartic `c s⁴ + a₃ s³ + … + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (72 terms, 2 parts). -/
def quartic6 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  quartic6_0 cr ci x3 y3 x2 y2 x1 y1 x0 y0 + quartic6_1 cr ci x3 y3 x2 y2 x1 y1 x0 y0

/-- Terms 1–40 of `quartic8`. -/
def quartic8_0 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  cr ^ 4 * y0 ^ 4 - 4 * cr ^ 3 * ci * x0 * y0 ^ 3 - 4 * cr ^ 3 * x3 * x1 * x0 * y0 ^ 2
  - 3 * cr ^ 3 * x3 * y1 * y0 ^ 3 - cr ^ 3 * y3 * x1 * y0 ^ 3 - 2 * cr ^ 3 * x2 * y2 * y0 ^ 3
  - cr ^ 3 * x2 * x1 ^ 2 * y0 ^ 2 + 2 * cr ^ 3 * y2 ^ 2 * x0 * y0 ^ 2
  + 4 * cr ^ 3 * y2 * x1 ^ 2 * x0 * y0 + 3 * cr ^ 3 * y2 * x1 * y1 * y0 ^ 2
  + cr ^ 3 * x1 ^ 4 * x0 + cr ^ 3 * x1 ^ 3 * y1 * y0 + 6 * cr ^ 2 * ci ^ 2 * x0 ^ 2 * y0 ^ 2
  + 8 * cr ^ 2 * ci * x3 * x1 * x0 ^ 2 * y0 + 5 * cr ^ 2 * ci * x3 * y1 * x0 * y0 ^ 2
  - cr ^ 2 * ci * y3 * x1 * x0 * y0 ^ 2 - 4 * cr ^ 2 * ci * y3 * y1 * y0 ^ 3
  + 2 * cr ^ 2 * ci * x2 ^ 2 * y0 ^ 3 + 2 * cr ^ 2 * ci * x2 * y2 * x0 * y0 ^ 2
  - 2 * cr ^ 2 * ci * x2 * x1 ^ 2 * x0 * y0 - 5 * cr ^ 2 * ci * x2 * x1 * y1 * y0 ^ 2
  - 4 * cr ^ 2 * ci * y2 ^ 2 * x0 ^ 2 * y0 - 4 * cr ^ 2 * ci * y2 * x1 ^ 2 * x0 ^ 2
  + 2 * cr ^ 2 * ci * y2 * x1 * y1 * x0 * y0 + 3 * cr ^ 2 * ci * y2 * y1 ^ 2 * y0 ^ 2
  + 3 * cr ^ 2 * ci * x1 ^ 3 * y1 * x0 + 3 * cr ^ 2 * ci * x1 ^ 2 * y1 ^ 2 * y0
  + 3 * cr ^ 2 * x3 ^ 2 * x2 * x0 * y0 ^ 2 - 4 * cr ^ 2 * x3 ^ 2 * y2 * x0 ^ 2 * y0
  + 2 * cr ^ 2 * x3 ^ 2 * x1 ^ 2 * x0 ^ 2 + 5 * cr ^ 2 * x3 ^ 2 * x1 * y1 * x0 * y0
  + 3 * cr ^ 2 * x3 ^ 2 * y1 ^ 2 * y0 ^ 2 + 3 * cr ^ 2 * x3 * y3 * x2 * y0 ^ 3
  - 5 * cr ^ 2 * x3 * y3 * y2 * x0 * y0 ^ 2 - cr ^ 2 * x3 * y3 * x1 ^ 2 * x0 * y0
  - cr ^ 2 * x3 * y3 * x1 * y1 * y0 ^ 2 + 2 * cr ^ 2 * x3 * x2 ^ 2 * x1 * y0 ^ 2
  - 4 * cr ^ 2 * x3 * x2 * y2 * x1 * x0 * y0 + cr ^ 2 * x3 * x2 * y2 * y1 * y0 ^ 2
  - 2 * cr ^ 2 * x3 * x2 * x1 ^ 3 * x0

/-- Terms 41–80 of `quartic8`. -/
def quartic8_1 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -2 * cr ^ 2 * x3 * x2 * x1 ^ 2 * y1 * y0 + 4 * cr ^ 2 * x3 * y2 ^ 2 * x1 * x0 ^ 2
  + cr ^ 2 * x3 * y2 ^ 2 * y1 * x0 * y0 - 3 * cr ^ 2 * x3 * y2 * x1 ^ 2 * y1 * x0
  - 3 * cr ^ 2 * x3 * y2 * x1 * y1 ^ 2 * y0 - cr ^ 2 * y3 ^ 2 * y2 * y0 ^ 3
  - cr ^ 2 * y3 * x2 * y2 * x1 * y0 ^ 2 + 3 * cr ^ 2 * y3 * y2 ^ 2 * x1 * x0 * y0
  + 2 * cr ^ 2 * y3 * y2 ^ 2 * y1 * y0 ^ 2 + cr ^ 2 * y3 * y2 * x1 ^ 3 * x0
  + cr ^ 2 * y3 * y2 * x1 ^ 2 * y1 * y0 + cr ^ 2 * x2 ^ 2 * y2 ^ 2 * y0 ^ 2
  - 2 * cr ^ 2 * x2 * y2 ^ 3 * x0 * y0 - cr ^ 2 * x2 * y2 ^ 2 * x1 ^ 2 * x0
  - cr ^ 2 * x2 * y2 ^ 2 * x1 * y1 * y0 + cr ^ 2 * y2 ^ 4 * x0 ^ 2
  - cr ^ 2 * y2 ^ 3 * x1 * y1 * x0 - cr ^ 2 * y2 ^ 3 * y1 ^ 2 * y0
  - 4 * cr * ci ^ 3 * x0 ^ 3 * y0 - 4 * cr * ci ^ 2 * x3 * x1 * x0 ^ 3
  - cr * ci ^ 2 * x3 * y1 * x0 ^ 2 * y0 + 5 * cr * ci ^ 2 * y3 * x1 * x0 ^ 2 * y0
  + 8 * cr * ci ^ 2 * y3 * y1 * x0 * y0 ^ 2 - 4 * cr * ci ^ 2 * x2 ^ 2 * x0 * y0 ^ 2
  + 2 * cr * ci ^ 2 * x2 * y2 * x0 ^ 2 * y0 + 3 * cr * ci ^ 2 * x2 * x1 ^ 2 * x0 ^ 2
  + 2 * cr * ci ^ 2 * x2 * x1 * y1 * x0 * y0 - 4 * cr * ci ^ 2 * x2 * y1 ^ 2 * y0 ^ 2
  + 2 * cr * ci ^ 2 * y2 ^ 2 * x0 ^ 3 - 5 * cr * ci ^ 2 * y2 * x1 * y1 * x0 ^ 2
  - 2 * cr * ci ^ 2 * y2 * y1 ^ 2 * x0 * y0 + 3 * cr * ci ^ 2 * x1 ^ 2 * y1 ^ 2 * x0
  + 3 * cr * ci ^ 2 * x1 * y1 ^ 3 * y0 - 2 * cr * ci * x3 ^ 2 * x2 * x0 ^ 2 * y0
  + 4 * cr * ci * x3 ^ 2 * y2 * x0 ^ 3 - cr * ci * x3 ^ 2 * x1 * y1 * x0 ^ 2
  - cr * ci * x3 ^ 2 * y1 ^ 2 * x0 * y0 + 2 * cr * ci * x3 * y3 * x2 * x0 * y0 ^ 2
  + 2 * cr * ci * x3 * y3 * y2 * x0 ^ 2 * y0 + 5 * cr * ci * x3 * y3 * x1 ^ 2 * x0 ^ 2

/-- Terms 81–120 of `quartic8`. -/
def quartic8_2 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  10 * cr * ci * x3 * y3 * x1 * y1 * x0 * y0 + 5 * cr * ci * x3 * y3 * y1 ^ 2 * y0 ^ 2
  + cr * ci * x3 * x2 ^ 2 * y1 * y0 ^ 2 - 4 * cr * ci * x3 * x2 * y2 * x1 * x0 ^ 2
  - 8 * cr * ci * x3 * x2 * y2 * y1 * x0 * y0 - cr * ci * x3 * x2 * x1 ^ 2 * y1 * x0
  - cr * ci * x3 * x2 * x1 * y1 ^ 2 * y0 + 3 * cr * ci * x3 * y2 ^ 2 * y1 * x0 ^ 2
  - 3 * cr * ci * x3 * y2 * x1 * y1 ^ 2 * x0 - 3 * cr * ci * x3 * y2 * y1 ^ 3 * y0
  + 4 * cr * ci * y3 ^ 2 * x2 * y0 ^ 3 - 2 * cr * ci * y3 ^ 2 * y2 * x0 * y0 ^ 2
  - cr * ci * y3 ^ 2 * x1 ^ 2 * x0 * y0 - cr * ci * y3 ^ 2 * x1 * y1 * y0 ^ 2
  + 3 * cr * ci * y3 * x2 ^ 2 * x1 * y0 ^ 2 - 8 * cr * ci * y3 * x2 * y2 * x1 * x0 * y0
  - 4 * cr * ci * y3 * x2 * y2 * y1 * y0 ^ 2 - 3 * cr * ci * y3 * x2 * x1 ^ 3 * x0
  - 3 * cr * ci * y3 * x2 * x1 ^ 2 * y1 * y0 + cr * ci * y3 * y2 ^ 2 * x1 * x0 ^ 2
  - cr * ci * y3 * y2 * x1 ^ 2 * y1 * x0 - cr * ci * y3 * y2 * x1 * y1 ^ 2 * y0
  - 2 * cr * ci * x2 ^ 3 * y2 * y0 ^ 2 + 4 * cr * ci * x2 ^ 2 * y2 ^ 2 * x0 * y0
  + 2 * cr * ci * x2 ^ 2 * y2 * x1 ^ 2 * x0 + 2 * cr * ci * x2 ^ 2 * y2 * x1 * y1 * y0
  - 2 * cr * ci * x2 * y2 ^ 3 * x0 ^ 2 + 2 * cr * ci * x2 * y2 ^ 2 * x1 * y1 * x0
  + 2 * cr * ci * x2 * y2 ^ 2 * y1 ^ 2 * y0 + cr * x3 ^ 4 * x0 ^ 3
  + 3 * cr * x3 ^ 3 * y3 * x0 ^ 2 * y0 - 2 * cr * x3 ^ 3 * x2 * x1 * x0 ^ 2
  - 3 * cr * x3 ^ 3 * x2 * y1 * x0 * y0 + cr * x3 ^ 3 * y2 * y1 * x0 ^ 2
  - cr * x3 ^ 3 * x1 * y1 ^ 2 * x0 - cr * x3 ^ 3 * y1 ^ 3 * y0
  + 3 * cr * x3 ^ 2 * y3 ^ 2 * x0 * y0 ^ 2 - cr * x3 ^ 2 * y3 * x2 * x1 * x0 * y0
  - 3 * cr * x3 ^ 2 * y3 * x2 * y1 * y0 ^ 2 - 3 * cr * x3 ^ 2 * y3 * y2 * x1 * x0 ^ 2

/-- Terms 121–160 of `quartic8`. -/
def quartic8_3 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -cr * x3 ^ 2 * y3 * y2 * y1 * x0 * y0 + 2 * cr * x3 ^ 2 * y3 * x1 ^ 2 * y1 * x0
  + 2 * cr * x3 ^ 2 * y3 * x1 * y1 ^ 2 * y0 - cr * x3 ^ 2 * x2 ^ 3 * y0 ^ 2
  + 2 * cr * x3 ^ 2 * x2 ^ 2 * y2 * x0 * y0 + cr * x3 ^ 2 * x2 ^ 2 * x1 ^ 2 * x0
  + cr * x3 ^ 2 * x2 ^ 2 * x1 * y1 * y0 - cr * x3 ^ 2 * x2 * y2 ^ 2 * x0 ^ 2
  + cr * x3 ^ 2 * x2 * y2 * x1 * y1 * x0 + cr * x3 ^ 2 * x2 * y2 * y1 ^ 2 * y0
  + cr * x3 * y3 ^ 3 * y0 ^ 3 + cr * x3 * y3 ^ 2 * x2 * x1 * y0 ^ 2
  - 3 * cr * x3 * y3 ^ 2 * y2 * x1 * x0 * y0 - 2 * cr * x3 * y3 ^ 2 * y2 * y1 * y0 ^ 2
  - cr * x3 * y3 ^ 2 * x1 ^ 3 * x0 - cr * x3 * y3 ^ 2 * x1 ^ 2 * y1 * y0
  - cr * x3 * y3 * x2 ^ 2 * y2 * y0 ^ 2 + 2 * cr * x3 * y3 * x2 * y2 ^ 2 * x0 * y0
  + cr * x3 * y3 * x2 * y2 * x1 ^ 2 * x0 + cr * x3 * y3 * x2 * y2 * x1 * y1 * y0
  - cr * x3 * y3 * y2 ^ 3 * x0 ^ 2 + cr * x3 * y3 * y2 ^ 2 * x1 * y1 * x0
  + cr * x3 * y3 * y2 ^ 2 * y1 ^ 2 * y0 + ci ^ 4 * x0 ^ 4 - ci ^ 3 * x3 * y1 * x0 ^ 3
  - 3 * ci ^ 3 * y3 * x1 * x0 ^ 3 - 4 * ci ^ 3 * y3 * y1 * x0 ^ 2 * y0
  + 2 * ci ^ 3 * x2 ^ 2 * x0 ^ 2 * y0 - 2 * ci ^ 3 * x2 * y2 * x0 ^ 3
  + 3 * ci ^ 3 * x2 * x1 * y1 * x0 ^ 2 + 4 * ci ^ 3 * x2 * y1 ^ 2 * x0 * y0
  - ci ^ 3 * y2 * y1 ^ 2 * x0 ^ 2 + ci ^ 3 * x1 * y1 ^ 3 * x0 + ci ^ 3 * y1 ^ 4 * y0
  - ci ^ 2 * x3 ^ 2 * x2 * x0 ^ 3 - 5 * ci ^ 2 * x3 * y3 * x2 * x0 ^ 2 * y0
  + 3 * ci ^ 2 * x3 * y3 * y2 * x0 ^ 3 - ci ^ 2 * x3 * y3 * x1 * y1 * x0 ^ 2
  - ci ^ 2 * x3 * y3 * y1 ^ 2 * x0 * y0 + 2 * ci ^ 2 * x3 * x2 ^ 2 * x1 * x0 ^ 2

/-- Terms 161–200 of `quartic8`. -/
def quartic8_4 (_cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  3 * ci ^ 2 * x3 * x2 ^ 2 * y1 * x0 * y0 - ci ^ 2 * x3 * x2 * y2 * y1 * x0 ^ 2
  + ci ^ 2 * x3 * x2 * x1 * y1 ^ 2 * x0 + ci ^ 2 * x3 * x2 * y1 ^ 3 * y0
  - 4 * ci ^ 2 * y3 ^ 2 * x2 * x0 * y0 ^ 2 + 3 * ci ^ 2 * y3 ^ 2 * y2 * x0 ^ 2 * y0
  + 3 * ci ^ 2 * y3 ^ 2 * x1 ^ 2 * x0 ^ 2 + 5 * ci ^ 2 * y3 ^ 2 * x1 * y1 * x0 * y0
  + 2 * ci ^ 2 * y3 ^ 2 * y1 ^ 2 * y0 ^ 2 + ci ^ 2 * y3 * x2 ^ 2 * x1 * x0 * y0
  + 4 * ci ^ 2 * y3 * x2 ^ 2 * y1 * y0 ^ 2 + ci ^ 2 * y3 * x2 * y2 * x1 * x0 ^ 2
  - 4 * ci ^ 2 * y3 * x2 * y2 * y1 * x0 * y0 - 3 * ci ^ 2 * y3 * x2 * x1 ^ 2 * y1 * x0
  - 3 * ci ^ 2 * y3 * x2 * x1 * y1 ^ 2 * y0 + 2 * ci ^ 2 * y3 * y2 ^ 2 * y1 * x0 ^ 2
  - 2 * ci ^ 2 * y3 * y2 * x1 * y1 ^ 2 * x0 - 2 * ci ^ 2 * y3 * y2 * y1 ^ 3 * y0
  + ci ^ 2 * x2 ^ 4 * y0 ^ 2 - 2 * ci ^ 2 * x2 ^ 3 * y2 * x0 * y0
  - ci ^ 2 * x2 ^ 3 * x1 ^ 2 * x0 - ci ^ 2 * x2 ^ 3 * x1 * y1 * y0
  + ci ^ 2 * x2 ^ 2 * y2 ^ 2 * x0 ^ 2 - ci ^ 2 * x2 ^ 2 * y2 * x1 * y1 * x0
  - ci ^ 2 * x2 ^ 2 * y2 * y1 ^ 2 * y0 + ci * x3 ^ 3 * y3 * x0 ^ 3
  + 3 * ci * x3 ^ 2 * y3 ^ 2 * x0 ^ 2 * y0 - 2 * ci * x3 ^ 2 * y3 * x2 * x1 * x0 ^ 2
  - 3 * ci * x3 ^ 2 * y3 * x2 * y1 * x0 * y0 + ci * x3 ^ 2 * y3 * y2 * y1 * x0 ^ 2
  - ci * x3 ^ 2 * y3 * x1 * y1 ^ 2 * x0 - ci * x3 ^ 2 * y3 * y1 ^ 3 * y0
  + 3 * ci * x3 * y3 ^ 3 * x0 * y0 ^ 2 - ci * x3 * y3 ^ 2 * x2 * x1 * x0 * y0
  - 3 * ci * x3 * y3 ^ 2 * x2 * y1 * y0 ^ 2 - 3 * ci * x3 * y3 ^ 2 * y2 * x1 * x0 ^ 2
  - ci * x3 * y3 ^ 2 * y2 * y1 * x0 * y0 + 2 * ci * x3 * y3 ^ 2 * x1 ^ 2 * y1 * x0
  + 2 * ci * x3 * y3 ^ 2 * x1 * y1 ^ 2 * y0 - ci * x3 * y3 * x2 ^ 3 * y0 ^ 2

/-- Terms 201–219 of `quartic8`. -/
def quartic8_5 (_cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  2 * ci * x3 * y3 * x2 ^ 2 * y2 * x0 * y0 + ci * x3 * y3 * x2 ^ 2 * x1 ^ 2 * x0
  + ci * x3 * y3 * x2 ^ 2 * x1 * y1 * y0 - ci * x3 * y3 * x2 * y2 ^ 2 * x0 ^ 2
  + ci * x3 * y3 * x2 * y2 * x1 * y1 * x0 + ci * x3 * y3 * x2 * y2 * y1 ^ 2 * y0
  + ci * y3 ^ 4 * y0 ^ 3 + ci * y3 ^ 3 * x2 * x1 * y0 ^ 2 - 3 * ci * y3 ^ 3 * y2 * x1 * x0 * y0
  - 2 * ci * y3 ^ 3 * y2 * y1 * y0 ^ 2 - ci * y3 ^ 3 * x1 ^ 3 * x0
  - ci * y3 ^ 3 * x1 ^ 2 * y1 * y0 - ci * y3 ^ 2 * x2 ^ 2 * y2 * y0 ^ 2
  + 2 * ci * y3 ^ 2 * x2 * y2 ^ 2 * x0 * y0 + ci * y3 ^ 2 * x2 * y2 * x1 ^ 2 * x0
  + ci * y3 ^ 2 * x2 * y2 * x1 * y1 * y0 - ci * y3 ^ 2 * y2 ^ 3 * x0 ^ 2
  + ci * y3 ^ 2 * y2 ^ 2 * x1 * y1 * x0 + ci * y3 ^ 2 * y2 ^ 2 * y1 ^ 2 * y0

/-- The Bilharz determinant `Δ₈` of the quartic `c s⁴ + a₃ s³ + … + a₀`, `c = cr + j ci`,
in the real and imaginary parts of the coefficients (219 terms, 6 parts). -/
def quartic8 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  quartic8_0 cr ci x3 y3 x2 y2 x1 y1 x0 y0 + quartic8_1 cr ci x3 y3 x2 y2 x1 y1 x0 y0
    + quartic8_2 cr ci x3 y3 x2 y2 x1 y1 x0 y0 + quartic8_3 cr ci x3 y3 x2 y2 x1 y1 x0 y0
    + quartic8_4 cr ci x3 y3 x2 y2 x1 y1 x0 y0 + quartic8_5 cr ci x3 y3 x2 y2 x1 y1 x0 y0

/-- The Bilharz determinant `Δ₂` of the monic quintic `s⁵ + a₄ s⁴ + … + a₀`,
in the real and imaginary parts of the coefficients (1 terms). -/
def quintic2 (x4 _y4 _x3 _y3 _x2 _y2 _x1 _y1 _x0 _y0 : ℝ) : ℝ :=
  x4

/-- The Bilharz determinant `Δ₄` of the monic quintic `s⁵ + a₄ s⁴ + … + a₀`,
in the real and imaginary parts of the coefficients (4 terms). -/
def quintic4 (x4 y4 x3 y3 x2 _y2 _x1 _y1 _x0 _y0 : ℝ) : ℝ :=
  x4 ^ 2 * x3 + x4 * y4 * y3 - x4 * x2 - y3 ^ 2

/-- The Bilharz determinant `Δ₆` of the monic quintic `s⁵ + a₄ s⁴ + … + a₀`,
in the real and imaginary parts of the coefficients (28 terms). -/
def quintic6 (x4 y4 x3 y3 x2 y2 x1 y1 x0 _y0 : ℝ) : ℝ :=
  -x4 ^ 3 * x3 * x1 - x4 ^ 3 * y2 ^ 2 - x4 ^ 2 * y4 * x3 * y1 - x4 ^ 2 * y4 * y3 * x1
  + 2 * x4 ^ 2 * y4 * x2 * y2 + x4 ^ 2 * x3 ^ 2 * x2 + x4 ^ 2 * x3 * y3 * y2
  - x4 * y4 ^ 2 * y3 * y1 - x4 * y4 ^ 2 * x2 ^ 2 + x4 * y4 * x3 * y3 * x2
  + x4 * y4 * y3 ^ 2 * y2 + x4 ^ 2 * x3 * x0 + x4 ^ 2 * x2 * x1 + 2 * x4 ^ 2 * y2 * y1
  + x4 * y4 * y3 * x0 - x4 * y4 * x2 * y1 - 2 * x4 * x3 * x2 ^ 2 + x4 * y3 ^ 2 * x1
  - 3 * x4 * y3 * x2 * y2 + y4 * y3 ^ 2 * y1 + y4 * y3 * x2 ^ 2 - x3 * y3 ^ 2 * x2 - y3 ^ 3 * y2
  - x4 * x2 * x0 - x4 * y1 ^ 2 - y3 ^ 2 * x0 + 2 * y3 * x2 * y1 + x2 ^ 3

/-- Terms 1–40 of `quintic8`. -/
def quintic8_0 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -x4 ^ 4 * x3 * y0 ^ 2 + 2 * x4 ^ 4 * y2 * x1 * y0 + x4 ^ 4 * x1 ^ 3
  + 2 * x4 ^ 3 * y4 * x3 * x0 * y0 - x4 ^ 3 * y4 * y3 * y0 ^ 2 - 2 * x4 ^ 3 * y4 * x2 * x1 * y0
  - 2 * x4 ^ 3 * y4 * y2 * x1 * x0 + 2 * x4 ^ 3 * y4 * y2 * y1 * y0
  + 3 * x4 ^ 3 * y4 * x1 ^ 2 * y1 + x4 ^ 3 * x3 ^ 2 * x1 * x0 + 2 * x4 ^ 3 * x3 ^ 2 * y1 * y0
  - x4 ^ 3 * x3 * y3 * x1 * y0 - 2 * x4 ^ 3 * x3 * x2 * x1 ^ 2 + x4 ^ 3 * x3 * y2 ^ 2 * x0
  - 3 * x4 ^ 3 * x3 * y2 * x1 * y1 + x4 ^ 3 * y3 * y2 ^ 2 * y0 + x4 ^ 3 * y3 * y2 * x1 ^ 2
  - x4 ^ 3 * x2 * y2 ^ 2 * x1 - x4 ^ 3 * y2 ^ 3 * y1 - x4 ^ 2 * y4 ^ 2 * x3 * x0 ^ 2
  + 2 * x4 ^ 2 * y4 ^ 2 * y3 * x0 * y0 + 2 * x4 ^ 2 * y4 ^ 2 * x2 * x1 * x0
  - 2 * x4 ^ 2 * y4 ^ 2 * x2 * y1 * y0 - 2 * x4 ^ 2 * y4 ^ 2 * y2 * y1 * x0
  + 3 * x4 ^ 2 * y4 ^ 2 * x1 * y1 ^ 2 - x4 ^ 2 * y4 * x3 ^ 2 * y1 * x0
  + 3 * x4 ^ 2 * y4 * x3 * y3 * x1 * x0 + 3 * x4 ^ 2 * y4 * x3 * y3 * y1 * y0
  - 2 * x4 ^ 2 * y4 * x3 * x2 * y2 * x0 - x4 ^ 2 * y4 * x3 * x2 * x1 * y1
  - 3 * x4 ^ 2 * y4 * x3 * y2 * y1 ^ 2 - x4 ^ 2 * y4 * y3 ^ 2 * x1 * y0
  - 2 * x4 ^ 2 * y4 * y3 * x2 * y2 * y0 - 3 * x4 ^ 2 * y4 * y3 * x2 * x1 ^ 2
  - x4 ^ 2 * y4 * y3 * y2 * x1 * y1 + 2 * x4 ^ 2 * y4 * x2 ^ 2 * y2 * x1
  + 2 * x4 ^ 2 * y4 * x2 * y2 ^ 2 * y1 - x4 ^ 2 * x3 ^ 3 * x2 * x0 - x4 ^ 2 * x3 ^ 3 * y1 ^ 2
  - x4 ^ 2 * x3 ^ 2 * y3 * x2 * y0

/-- Terms 41–80 of `quintic8`. -/
def quintic8_1 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -x4 ^ 2 * x3 ^ 2 * y3 * y2 * x0 + 2 * x4 ^ 2 * x3 ^ 2 * y3 * x1 * y1
  + x4 ^ 2 * x3 ^ 2 * x2 ^ 2 * x1 + x4 ^ 2 * x3 ^ 2 * x2 * y2 * y1
  - x4 ^ 2 * x3 * y3 ^ 2 * y2 * y0 - x4 ^ 2 * x3 * y3 ^ 2 * x1 ^ 2
  + x4 ^ 2 * x3 * y3 * x2 * y2 * x1 + x4 ^ 2 * x3 * y3 * y2 ^ 2 * y1 - x4 * y4 ^ 3 * y3 * x0 ^ 2
  + 2 * x4 * y4 ^ 3 * x2 * y1 * x0 + x4 * y4 ^ 3 * y1 ^ 3 - x4 * y4 ^ 2 * x3 * y3 * y1 * x0
  + x4 * y4 ^ 2 * x3 * x2 ^ 2 * x0 + x4 * y4 ^ 2 * x3 * x2 * y1 ^ 2
  + 2 * x4 * y4 ^ 2 * y3 ^ 2 * x1 * x0 + x4 * y4 ^ 2 * y3 ^ 2 * y1 * y0
  + x4 * y4 ^ 2 * y3 * x2 ^ 2 * y0 - 3 * x4 * y4 ^ 2 * y3 * x2 * x1 * y1
  - 2 * x4 * y4 ^ 2 * y3 * y2 * y1 ^ 2 - x4 * y4 ^ 2 * x2 ^ 3 * x1
  - x4 * y4 ^ 2 * x2 ^ 2 * y2 * y1 - x4 * y4 * x3 ^ 2 * y3 * x2 * x0
  - x4 * y4 * x3 ^ 2 * y3 * y1 ^ 2 - x4 * y4 * x3 * y3 ^ 2 * x2 * y0
  - x4 * y4 * x3 * y3 ^ 2 * y2 * x0 + 2 * x4 * y4 * x3 * y3 ^ 2 * x1 * y1
  + x4 * y4 * x3 * y3 * x2 ^ 2 * x1 + x4 * y4 * x3 * y3 * x2 * y2 * y1
  - x4 * y4 * y3 ^ 3 * y2 * y0 - x4 * y4 * y3 ^ 3 * x1 ^ 2 + x4 * y4 * y3 ^ 2 * x2 * y2 * x1
  + x4 * y4 * y3 ^ 2 * y2 ^ 2 * y1 + x4 ^ 3 * x2 * y0 ^ 2 - 2 * x4 ^ 3 * y2 * x0 * y0
  - 3 * x4 ^ 3 * x1 ^ 2 * x0 - 2 * x4 ^ 3 * x1 * y1 * y0 + 2 * x4 ^ 2 * y4 * y2 * x0 ^ 2
  - 4 * x4 ^ 2 * y4 * x1 * y1 * x0 - 2 * x4 ^ 2 * y4 * y1 ^ 2 * y0 - x4 ^ 2 * x3 ^ 2 * x0 ^ 2

/-- Terms 81–120 of `quintic8`. -/
def quintic8_2 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -x4 ^ 2 * x3 * y3 * x0 * y0 + 2 * x4 ^ 2 * x3 * x2 * x1 * x0 - 4 * x4 ^ 2 * x3 * x2 * y1 * y0
  + x4 ^ 2 * x3 * y2 * y1 * x0 + 3 * x4 ^ 2 * x3 * x1 * y1 ^ 2 + x4 ^ 2 * y3 ^ 2 * y0 ^ 2
  + 3 * x4 ^ 2 * y3 * x2 * x1 * y0 - 4 * x4 ^ 2 * y3 * y2 * y1 * y0
  - 4 * x4 ^ 2 * y3 * x1 ^ 2 * y1 + 2 * x4 ^ 2 * x2 ^ 2 * x1 ^ 2
  + 5 * x4 ^ 2 * x2 * y2 * x1 * y1 + 3 * x4 ^ 2 * y2 ^ 2 * y1 ^ 2 - x4 * y4 ^ 2 * x2 * x0 ^ 2
  - x4 * y4 ^ 2 * y1 ^ 2 * x0 - x4 * y4 * x3 * y3 * x0 ^ 2 + 5 * x4 * y4 * x3 * x2 * y1 * x0
  + 3 * x4 * y4 * x3 * y1 ^ 3 - 3 * x4 * y4 * y3 ^ 2 * x0 * y0 - x4 * y4 * y3 * x2 * x1 * x0
  + 3 * x4 * y4 * y3 * x2 * y1 * y0 + 5 * x4 * y4 * y3 * y2 * y1 * x0
  - 5 * x4 * y4 * y3 * x1 * y1 ^ 2 - x4 * y4 * x2 ^ 2 * x1 * y1 - x4 * y4 * x2 * y2 * y1 ^ 2
  + 2 * x4 * x3 ^ 2 * x2 ^ 2 * x0 + 2 * x4 * x3 ^ 2 * x2 * y1 ^ 2 - x4 * x3 * y3 ^ 2 * x1 * x0
  - 2 * x4 * x3 * y3 ^ 2 * y1 * y0 + 2 * x4 * x3 * y3 * x2 ^ 2 * y0
  + 3 * x4 * x3 * y3 * x2 * y2 * x0 - 4 * x4 * x3 * y3 * x2 * x1 * y1
  + x4 * x3 * y3 * y2 * y1 ^ 2 - 2 * x4 * x3 * x2 ^ 3 * x1 - 2 * x4 * x3 * x2 ^ 2 * y2 * y1
  + x4 * y3 ^ 3 * x1 * y0 + 3 * x4 * y3 ^ 2 * x2 * y2 * y0 + 4 * x4 * y3 ^ 2 * x2 * x1 ^ 2
  + x4 * y3 ^ 2 * y2 * x1 * y1 - 3 * x4 * y3 * x2 ^ 2 * y2 * x1 - 3 * x4 * y3 * x2 * y2 ^ 2 * y1

/-- Terms 121–160 of `quintic8`. -/
def quintic8_3 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  y4 ^ 2 * y3 ^ 2 * x0 ^ 2 - 2 * y4 ^ 2 * y3 * x2 * y1 * x0 - y4 ^ 2 * y3 * y1 ^ 3
  + y4 * x3 * y3 ^ 2 * y1 * x0 - y4 * x3 * y3 * x2 ^ 2 * x0 - y4 * x3 * y3 * x2 * y1 ^ 2
  - 2 * y4 * y3 ^ 3 * x1 * x0 - y4 * y3 ^ 3 * y1 * y0 - y4 * y3 ^ 2 * x2 ^ 2 * y0
  + 3 * y4 * y3 ^ 2 * x2 * x1 * y1 + 2 * y4 * y3 ^ 2 * y2 * y1 ^ 2 + y4 * y3 * x2 ^ 3 * x1
  + y4 * y3 * x2 ^ 2 * y2 * y1 + x3 ^ 2 * y3 ^ 2 * x2 * x0 + x3 ^ 2 * y3 ^ 2 * y1 ^ 2
  + x3 * y3 ^ 3 * x2 * y0 + x3 * y3 ^ 3 * y2 * x0 - 2 * x3 * y3 ^ 3 * x1 * y1
  - x3 * y3 ^ 2 * x2 ^ 2 * x1 - x3 * y3 ^ 2 * x2 * y2 * y1 + y3 ^ 4 * y2 * y0 + y3 ^ 4 * x1 ^ 2
  - y3 ^ 3 * x2 * y2 * x1 - y3 ^ 3 * y2 ^ 2 * y1 + 3 * x4 ^ 2 * x1 * x0 ^ 2
  + 2 * x4 ^ 2 * y1 * x0 * y0 + x4 * y4 * y1 * x0 ^ 2 - 2 * x4 * x3 * y1 ^ 2 * x0
  - x4 * y3 * x2 * x0 * y0 - x4 * y3 * y2 * x0 ^ 2 + 6 * x4 * y3 * x1 * y1 * x0
  + 3 * x4 * y3 * y1 ^ 2 * y0 - 3 * x4 * x2 ^ 2 * x1 * x0 + 2 * x4 * x2 ^ 2 * y1 * y0
  - 3 * x4 * x2 * y2 * y1 * x0 - 4 * x4 * x2 * x1 * y1 ^ 2 - 3 * x4 * y2 * y1 ^ 3
  + 2 * y4 * y3 * x2 * x0 ^ 2 + y4 * y3 * y1 ^ 2 * x0 - 2 * y4 * x2 ^ 2 * y1 * x0

/-- Terms 161–181 of `quintic8`. -/
def quintic8_4 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -y4 * x2 * y1 ^ 3 + x3 * y3 ^ 2 * x0 ^ 2 - 2 * x3 * y3 * x2 * y1 * x0 - 2 * x3 * y3 * y1 ^ 3
  - x3 * x2 ^ 3 * x0 - x3 * x2 ^ 2 * y1 ^ 2 + y3 ^ 3 * x0 * y0 - 3 * y3 ^ 2 * x2 * x1 * x0
  - 2 * y3 ^ 2 * x2 * y1 * y0 - 3 * y3 ^ 2 * y2 * y1 * x0 + 2 * y3 ^ 2 * x1 * y1 ^ 2
  - y3 * x2 ^ 3 * y0 + 4 * y3 * x2 ^ 2 * x1 * y1 + 3 * y3 * x2 * y2 * y1 ^ 2 + x2 ^ 4 * x1
  + x2 ^ 3 * y2 * y1 - x4 * x0 ^ 3 - 2 * y3 * y1 * x0 ^ 2 + x2 ^ 2 * x0 ^ 2
  + 3 * x2 * y1 ^ 2 * x0 + y1 ^ 4

/-- The Bilharz determinant `Δ₈` of the monic quintic `s⁵ + a₄ s⁴ + … + a₀`,
in the real and imaginary parts of the coefficients (181 terms, 5 parts). -/
def quintic8 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  quintic8_0 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic8_1 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic8_2 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic8_3 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic8_4 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0

/-- Terms 1–40 of `quintic10`. -/
def quintic10_0 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  x4 ^ 5 * y0 ^ 4 - 4 * x4 ^ 4 * y4 * x0 * y0 ^ 3 - 4 * x4 ^ 4 * x3 * x1 * x0 * y0 ^ 2
  - 3 * x4 ^ 4 * x3 * y1 * y0 ^ 3 - x4 ^ 4 * y3 * x1 * y0 ^ 3 - 2 * x4 ^ 4 * x2 * y2 * y0 ^ 3
  - x4 ^ 4 * x2 * x1 ^ 2 * y0 ^ 2 + 2 * x4 ^ 4 * y2 ^ 2 * x0 * y0 ^ 2
  + 4 * x4 ^ 4 * y2 * x1 ^ 2 * x0 * y0 + 3 * x4 ^ 4 * y2 * x1 * y1 * y0 ^ 2
  + x4 ^ 4 * x1 ^ 4 * x0 + x4 ^ 4 * x1 ^ 3 * y1 * y0 + 6 * x4 ^ 3 * y4 ^ 2 * x0 ^ 2 * y0 ^ 2
  + 8 * x4 ^ 3 * y4 * x3 * x1 * x0 ^ 2 * y0 + 5 * x4 ^ 3 * y4 * x3 * y1 * x0 * y0 ^ 2
  - x4 ^ 3 * y4 * y3 * x1 * x0 * y0 ^ 2 - 4 * x4 ^ 3 * y4 * y3 * y1 * y0 ^ 3
  + 2 * x4 ^ 3 * y4 * x2 ^ 2 * y0 ^ 3 + 2 * x4 ^ 3 * y4 * x2 * y2 * x0 * y0 ^ 2
  - 2 * x4 ^ 3 * y4 * x2 * x1 ^ 2 * x0 * y0 - 5 * x4 ^ 3 * y4 * x2 * x1 * y1 * y0 ^ 2
  - 4 * x4 ^ 3 * y4 * y2 ^ 2 * x0 ^ 2 * y0 - 4 * x4 ^ 3 * y4 * y2 * x1 ^ 2 * x0 ^ 2
  + 2 * x4 ^ 3 * y4 * y2 * x1 * y1 * x0 * y0 + 3 * x4 ^ 3 * y4 * y2 * y1 ^ 2 * y0 ^ 2
  + 3 * x4 ^ 3 * y4 * x1 ^ 3 * y1 * x0 + 3 * x4 ^ 3 * y4 * x1 ^ 2 * y1 ^ 2 * y0
  + 3 * x4 ^ 3 * x3 ^ 2 * x2 * x0 * y0 ^ 2 - 4 * x4 ^ 3 * x3 ^ 2 * y2 * x0 ^ 2 * y0
  + 2 * x4 ^ 3 * x3 ^ 2 * x1 ^ 2 * x0 ^ 2 + 5 * x4 ^ 3 * x3 ^ 2 * x1 * y1 * x0 * y0
  + 3 * x4 ^ 3 * x3 ^ 2 * y1 ^ 2 * y0 ^ 2 + 3 * x4 ^ 3 * x3 * y3 * x2 * y0 ^ 3
  - 5 * x4 ^ 3 * x3 * y3 * y2 * x0 * y0 ^ 2 - x4 ^ 3 * x3 * y3 * x1 ^ 2 * x0 * y0
  - x4 ^ 3 * x3 * y3 * x1 * y1 * y0 ^ 2 + 2 * x4 ^ 3 * x3 * x2 ^ 2 * x1 * y0 ^ 2
  - 4 * x4 ^ 3 * x3 * x2 * y2 * x1 * x0 * y0 + x4 ^ 3 * x3 * x2 * y2 * y1 * y0 ^ 2
  - 2 * x4 ^ 3 * x3 * x2 * x1 ^ 3 * x0

/-- Terms 41–80 of `quintic10`. -/
def quintic10_1 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -2 * x4 ^ 3 * x3 * x2 * x1 ^ 2 * y1 * y0 + 4 * x4 ^ 3 * x3 * y2 ^ 2 * x1 * x0 ^ 2
  + x4 ^ 3 * x3 * y2 ^ 2 * y1 * x0 * y0 - 3 * x4 ^ 3 * x3 * y2 * x1 ^ 2 * y1 * x0
  - 3 * x4 ^ 3 * x3 * y2 * x1 * y1 ^ 2 * y0 - x4 ^ 3 * y3 ^ 2 * y2 * y0 ^ 3
  - x4 ^ 3 * y3 * x2 * y2 * x1 * y0 ^ 2 + 3 * x4 ^ 3 * y3 * y2 ^ 2 * x1 * x0 * y0
  + 2 * x4 ^ 3 * y3 * y2 ^ 2 * y1 * y0 ^ 2 + x4 ^ 3 * y3 * y2 * x1 ^ 3 * x0
  + x4 ^ 3 * y3 * y2 * x1 ^ 2 * y1 * y0 + x4 ^ 3 * x2 ^ 2 * y2 ^ 2 * y0 ^ 2
  - 2 * x4 ^ 3 * x2 * y2 ^ 3 * x0 * y0 - x4 ^ 3 * x2 * y2 ^ 2 * x1 ^ 2 * x0
  - x4 ^ 3 * x2 * y2 ^ 2 * x1 * y1 * y0 + x4 ^ 3 * y2 ^ 4 * x0 ^ 2
  - x4 ^ 3 * y2 ^ 3 * x1 * y1 * x0 - x4 ^ 3 * y2 ^ 3 * y1 ^ 2 * y0
  - 4 * x4 ^ 2 * y4 ^ 3 * x0 ^ 3 * y0 - 4 * x4 ^ 2 * y4 ^ 2 * x3 * x1 * x0 ^ 3
  - x4 ^ 2 * y4 ^ 2 * x3 * y1 * x0 ^ 2 * y0 + 5 * x4 ^ 2 * y4 ^ 2 * y3 * x1 * x0 ^ 2 * y0
  + 8 * x4 ^ 2 * y4 ^ 2 * y3 * y1 * x0 * y0 ^ 2 - 4 * x4 ^ 2 * y4 ^ 2 * x2 ^ 2 * x0 * y0 ^ 2
  + 2 * x4 ^ 2 * y4 ^ 2 * x2 * y2 * x0 ^ 2 * y0 + 3 * x4 ^ 2 * y4 ^ 2 * x2 * x1 ^ 2 * x0 ^ 2
  + 2 * x4 ^ 2 * y4 ^ 2 * x2 * x1 * y1 * x0 * y0 - 4 * x4 ^ 2 * y4 ^ 2 * x2 * y1 ^ 2 * y0 ^ 2
  + 2 * x4 ^ 2 * y4 ^ 2 * y2 ^ 2 * x0 ^ 3 - 5 * x4 ^ 2 * y4 ^ 2 * y2 * x1 * y1 * x0 ^ 2
  - 2 * x4 ^ 2 * y4 ^ 2 * y2 * y1 ^ 2 * x0 * y0 + 3 * x4 ^ 2 * y4 ^ 2 * x1 ^ 2 * y1 ^ 2 * x0
  + 3 * x4 ^ 2 * y4 ^ 2 * x1 * y1 ^ 3 * y0 - 2 * x4 ^ 2 * y4 * x3 ^ 2 * x2 * x0 ^ 2 * y0
  + 4 * x4 ^ 2 * y4 * x3 ^ 2 * y2 * x0 ^ 3 - x4 ^ 2 * y4 * x3 ^ 2 * x1 * y1 * x0 ^ 2
  - x4 ^ 2 * y4 * x3 ^ 2 * y1 ^ 2 * x0 * y0 + 2 * x4 ^ 2 * y4 * x3 * y3 * x2 * x0 * y0 ^ 2
  + 2 * x4 ^ 2 * y4 * x3 * y3 * y2 * x0 ^ 2 * y0 + 5 * x4 ^ 2 * y4 * x3 * y3 * x1 ^ 2 * x0 ^ 2

/-- Terms 81–120 of `quintic10`. -/
def quintic10_2 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  10 * x4 ^ 2 * y4 * x3 * y3 * x1 * y1 * x0 * y0 + 5 * x4 ^ 2 * y4 * x3 * y3 * y1 ^ 2 * y0 ^ 2
  + x4 ^ 2 * y4 * x3 * x2 ^ 2 * y1 * y0 ^ 2 - 4 * x4 ^ 2 * y4 * x3 * x2 * y2 * x1 * x0 ^ 2
  - 8 * x4 ^ 2 * y4 * x3 * x2 * y2 * y1 * x0 * y0 - x4 ^ 2 * y4 * x3 * x2 * x1 ^ 2 * y1 * x0
  - x4 ^ 2 * y4 * x3 * x2 * x1 * y1 ^ 2 * y0 + 3 * x4 ^ 2 * y4 * x3 * y2 ^ 2 * y1 * x0 ^ 2
  - 3 * x4 ^ 2 * y4 * x3 * y2 * x1 * y1 ^ 2 * x0 - 3 * x4 ^ 2 * y4 * x3 * y2 * y1 ^ 3 * y0
  + 4 * x4 ^ 2 * y4 * y3 ^ 2 * x2 * y0 ^ 3 - 2 * x4 ^ 2 * y4 * y3 ^ 2 * y2 * x0 * y0 ^ 2
  - x4 ^ 2 * y4 * y3 ^ 2 * x1 ^ 2 * x0 * y0 - x4 ^ 2 * y4 * y3 ^ 2 * x1 * y1 * y0 ^ 2
  + 3 * x4 ^ 2 * y4 * y3 * x2 ^ 2 * x1 * y0 ^ 2 - 8 * x4 ^ 2 * y4 * y3 * x2 * y2 * x1 * x0 * y0
  - 4 * x4 ^ 2 * y4 * y3 * x2 * y2 * y1 * y0 ^ 2 - 3 * x4 ^ 2 * y4 * y3 * x2 * x1 ^ 3 * x0
  - 3 * x4 ^ 2 * y4 * y3 * x2 * x1 ^ 2 * y1 * y0 + x4 ^ 2 * y4 * y3 * y2 ^ 2 * x1 * x0 ^ 2
  - x4 ^ 2 * y4 * y3 * y2 * x1 ^ 2 * y1 * x0 - x4 ^ 2 * y4 * y3 * y2 * x1 * y1 ^ 2 * y0
  - 2 * x4 ^ 2 * y4 * x2 ^ 3 * y2 * y0 ^ 2 + 4 * x4 ^ 2 * y4 * x2 ^ 2 * y2 ^ 2 * x0 * y0
  + 2 * x4 ^ 2 * y4 * x2 ^ 2 * y2 * x1 ^ 2 * x0 + 2 * x4 ^ 2 * y4 * x2 ^ 2 * y2 * x1 * y1 * y0
  - 2 * x4 ^ 2 * y4 * x2 * y2 ^ 3 * x0 ^ 2 + 2 * x4 ^ 2 * y4 * x2 * y2 ^ 2 * x1 * y1 * x0
  + 2 * x4 ^ 2 * y4 * x2 * y2 ^ 2 * y1 ^ 2 * y0 + x4 ^ 2 * x3 ^ 4 * x0 ^ 3
  + 3 * x4 ^ 2 * x3 ^ 3 * y3 * x0 ^ 2 * y0 - 2 * x4 ^ 2 * x3 ^ 3 * x2 * x1 * x0 ^ 2
  - 3 * x4 ^ 2 * x3 ^ 3 * x2 * y1 * x0 * y0 + x4 ^ 2 * x3 ^ 3 * y2 * y1 * x0 ^ 2
  - x4 ^ 2 * x3 ^ 3 * x1 * y1 ^ 2 * x0 - x4 ^ 2 * x3 ^ 3 * y1 ^ 3 * y0
  + 3 * x4 ^ 2 * x3 ^ 2 * y3 ^ 2 * x0 * y0 ^ 2 - x4 ^ 2 * x3 ^ 2 * y3 * x2 * x1 * x0 * y0
  - 3 * x4 ^ 2 * x3 ^ 2 * y3 * x2 * y1 * y0 ^ 2 - 3 * x4 ^ 2 * x3 ^ 2 * y3 * y2 * x1 * x0 ^ 2

/-- Terms 121–160 of `quintic10`. -/
def quintic10_3 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -x4 ^ 2 * x3 ^ 2 * y3 * y2 * y1 * x0 * y0 + 2 * x4 ^ 2 * x3 ^ 2 * y3 * x1 ^ 2 * y1 * x0
  + 2 * x4 ^ 2 * x3 ^ 2 * y3 * x1 * y1 ^ 2 * y0 - x4 ^ 2 * x3 ^ 2 * x2 ^ 3 * y0 ^ 2
  + 2 * x4 ^ 2 * x3 ^ 2 * x2 ^ 2 * y2 * x0 * y0 + x4 ^ 2 * x3 ^ 2 * x2 ^ 2 * x1 ^ 2 * x0
  + x4 ^ 2 * x3 ^ 2 * x2 ^ 2 * x1 * y1 * y0 - x4 ^ 2 * x3 ^ 2 * x2 * y2 ^ 2 * x0 ^ 2
  + x4 ^ 2 * x3 ^ 2 * x2 * y2 * x1 * y1 * x0 + x4 ^ 2 * x3 ^ 2 * x2 * y2 * y1 ^ 2 * y0
  + x4 ^ 2 * x3 * y3 ^ 3 * y0 ^ 3 + x4 ^ 2 * x3 * y3 ^ 2 * x2 * x1 * y0 ^ 2
  - 3 * x4 ^ 2 * x3 * y3 ^ 2 * y2 * x1 * x0 * y0 - 2 * x4 ^ 2 * x3 * y3 ^ 2 * y2 * y1 * y0 ^ 2
  - x4 ^ 2 * x3 * y3 ^ 2 * x1 ^ 3 * x0 - x4 ^ 2 * x3 * y3 ^ 2 * x1 ^ 2 * y1 * y0
  - x4 ^ 2 * x3 * y3 * x2 ^ 2 * y2 * y0 ^ 2 + 2 * x4 ^ 2 * x3 * y3 * x2 * y2 ^ 2 * x0 * y0
  + x4 ^ 2 * x3 * y3 * x2 * y2 * x1 ^ 2 * x0 + x4 ^ 2 * x3 * y3 * x2 * y2 * x1 * y1 * y0
  - x4 ^ 2 * x3 * y3 * y2 ^ 3 * x0 ^ 2 + x4 ^ 2 * x3 * y3 * y2 ^ 2 * x1 * y1 * x0
  + x4 ^ 2 * x3 * y3 * y2 ^ 2 * y1 ^ 2 * y0 + x4 * y4 ^ 4 * x0 ^ 4
  - x4 * y4 ^ 3 * x3 * y1 * x0 ^ 3 - 3 * x4 * y4 ^ 3 * y3 * x1 * x0 ^ 3
  - 4 * x4 * y4 ^ 3 * y3 * y1 * x0 ^ 2 * y0 + 2 * x4 * y4 ^ 3 * x2 ^ 2 * x0 ^ 2 * y0
  - 2 * x4 * y4 ^ 3 * x2 * y2 * x0 ^ 3 + 3 * x4 * y4 ^ 3 * x2 * x1 * y1 * x0 ^ 2
  + 4 * x4 * y4 ^ 3 * x2 * y1 ^ 2 * x0 * y0 - x4 * y4 ^ 3 * y2 * y1 ^ 2 * x0 ^ 2
  + x4 * y4 ^ 3 * x1 * y1 ^ 3 * x0 + x4 * y4 ^ 3 * y1 ^ 4 * y0
  - x4 * y4 ^ 2 * x3 ^ 2 * x2 * x0 ^ 3 - 5 * x4 * y4 ^ 2 * x3 * y3 * x2 * x0 ^ 2 * y0
  + 3 * x4 * y4 ^ 2 * x3 * y3 * y2 * x0 ^ 3 - x4 * y4 ^ 2 * x3 * y3 * x1 * y1 * x0 ^ 2
  - x4 * y4 ^ 2 * x3 * y3 * y1 ^ 2 * x0 * y0 + 2 * x4 * y4 ^ 2 * x3 * x2 ^ 2 * x1 * x0 ^ 2

/-- Terms 161–200 of `quintic10`. -/
def quintic10_4 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  3 * x4 * y4 ^ 2 * x3 * x2 ^ 2 * y1 * x0 * y0 - x4 * y4 ^ 2 * x3 * x2 * y2 * y1 * x0 ^ 2
  + x4 * y4 ^ 2 * x3 * x2 * x1 * y1 ^ 2 * x0 + x4 * y4 ^ 2 * x3 * x2 * y1 ^ 3 * y0
  - 4 * x4 * y4 ^ 2 * y3 ^ 2 * x2 * x0 * y0 ^ 2 + 3 * x4 * y4 ^ 2 * y3 ^ 2 * y2 * x0 ^ 2 * y0
  + 3 * x4 * y4 ^ 2 * y3 ^ 2 * x1 ^ 2 * x0 ^ 2 + 5 * x4 * y4 ^ 2 * y3 ^ 2 * x1 * y1 * x0 * y0
  + 2 * x4 * y4 ^ 2 * y3 ^ 2 * y1 ^ 2 * y0 ^ 2 + x4 * y4 ^ 2 * y3 * x2 ^ 2 * x1 * x0 * y0
  + 4 * x4 * y4 ^ 2 * y3 * x2 ^ 2 * y1 * y0 ^ 2 + x4 * y4 ^ 2 * y3 * x2 * y2 * x1 * x0 ^ 2
  - 4 * x4 * y4 ^ 2 * y3 * x2 * y2 * y1 * x0 * y0 - 3 * x4 * y4 ^ 2 * y3 * x2 * x1 ^ 2 * y1 * x0
  - 3 * x4 * y4 ^ 2 * y3 * x2 * x1 * y1 ^ 2 * y0 + 2 * x4 * y4 ^ 2 * y3 * y2 ^ 2 * y1 * x0 ^ 2
  - 2 * x4 * y4 ^ 2 * y3 * y2 * x1 * y1 ^ 2 * x0 - 2 * x4 * y4 ^ 2 * y3 * y2 * y1 ^ 3 * y0
  + x4 * y4 ^ 2 * x2 ^ 4 * y0 ^ 2 - 2 * x4 * y4 ^ 2 * x2 ^ 3 * y2 * x0 * y0
  - x4 * y4 ^ 2 * x2 ^ 3 * x1 ^ 2 * x0 - x4 * y4 ^ 2 * x2 ^ 3 * x1 * y1 * y0
  + x4 * y4 ^ 2 * x2 ^ 2 * y2 ^ 2 * x0 ^ 2 - x4 * y4 ^ 2 * x2 ^ 2 * y2 * x1 * y1 * x0
  - x4 * y4 ^ 2 * x2 ^ 2 * y2 * y1 ^ 2 * y0 + x4 * y4 * x3 ^ 3 * y3 * x0 ^ 3
  + 3 * x4 * y4 * x3 ^ 2 * y3 ^ 2 * x0 ^ 2 * y0 - 2 * x4 * y4 * x3 ^ 2 * y3 * x2 * x1 * x0 ^ 2
  - 3 * x4 * y4 * x3 ^ 2 * y3 * x2 * y1 * x0 * y0 + x4 * y4 * x3 ^ 2 * y3 * y2 * y1 * x0 ^ 2
  - x4 * y4 * x3 ^ 2 * y3 * x1 * y1 ^ 2 * x0 - x4 * y4 * x3 ^ 2 * y3 * y1 ^ 3 * y0
  + 3 * x4 * y4 * x3 * y3 ^ 3 * x0 * y0 ^ 2 - x4 * y4 * x3 * y3 ^ 2 * x2 * x1 * x0 * y0
  - 3 * x4 * y4 * x3 * y3 ^ 2 * x2 * y1 * y0 ^ 2 - 3 * x4 * y4 * x3 * y3 ^ 2 * y2 * x1 * x0 ^ 2
  - x4 * y4 * x3 * y3 ^ 2 * y2 * y1 * x0 * y0 + 2 * x4 * y4 * x3 * y3 ^ 2 * x1 ^ 2 * y1 * x0
  + 2 * x4 * y4 * x3 * y3 ^ 2 * x1 * y1 ^ 2 * y0 - x4 * y4 * x3 * y3 * x2 ^ 3 * y0 ^ 2

/-- Terms 201–240 of `quintic10`. -/
def quintic10_5 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  2 * x4 * y4 * x3 * y3 * x2 ^ 2 * y2 * x0 * y0 + x4 * y4 * x3 * y3 * x2 ^ 2 * x1 ^ 2 * x0
  + x4 * y4 * x3 * y3 * x2 ^ 2 * x1 * y1 * y0 - x4 * y4 * x3 * y3 * x2 * y2 ^ 2 * x0 ^ 2
  + x4 * y4 * x3 * y3 * x2 * y2 * x1 * y1 * x0 + x4 * y4 * x3 * y3 * x2 * y2 * y1 ^ 2 * y0
  + x4 * y4 * y3 ^ 4 * y0 ^ 3 + x4 * y4 * y3 ^ 3 * x2 * x1 * y0 ^ 2
  - 3 * x4 * y4 * y3 ^ 3 * y2 * x1 * x0 * y0 - 2 * x4 * y4 * y3 ^ 3 * y2 * y1 * y0 ^ 2
  - x4 * y4 * y3 ^ 3 * x1 ^ 3 * x0 - x4 * y4 * y3 ^ 3 * x1 ^ 2 * y1 * y0
  - x4 * y4 * y3 ^ 2 * x2 ^ 2 * y2 * y0 ^ 2 + 2 * x4 * y4 * y3 ^ 2 * x2 * y2 ^ 2 * x0 * y0
  + x4 * y4 * y3 ^ 2 * x2 * y2 * x1 ^ 2 * x0 + x4 * y4 * y3 ^ 2 * x2 * y2 * x1 * y1 * y0
  - x4 * y4 * y3 ^ 2 * y2 ^ 3 * x0 ^ 2 + x4 * y4 * y3 ^ 2 * y2 ^ 2 * x1 * y1 * x0
  + x4 * y4 * y3 ^ 2 * y2 ^ 2 * y1 ^ 2 * y0 + 4 * x4 ^ 3 * x3 * x0 ^ 2 * y0 ^ 2
  + 5 * x4 ^ 3 * y3 * x0 * y0 ^ 3 + 6 * x4 ^ 3 * x2 * x1 * x0 * y0 ^ 2
  + 5 * x4 ^ 3 * x2 * y1 * y0 ^ 3 - 8 * x4 ^ 3 * y2 * x1 * x0 ^ 2 * y0
  - 7 * x4 ^ 3 * y2 * y1 * x0 * y0 ^ 2 - 4 * x4 ^ 3 * x1 ^ 3 * x0 ^ 2
  - 7 * x4 ^ 3 * x1 ^ 2 * y1 * x0 * y0 - 3 * x4 ^ 3 * x1 * y1 ^ 2 * y0 ^ 2
  - 8 * x4 ^ 2 * y4 * x3 * x0 ^ 3 * y0 - 11 * x4 ^ 2 * y4 * y3 * x0 ^ 2 * y0 ^ 2
  - 4 * x4 ^ 2 * y4 * x2 * x1 * x0 ^ 2 * y0 - 2 * x4 ^ 2 * y4 * x2 * y1 * x0 * y0 ^ 2
  + 8 * x4 ^ 2 * y4 * y2 * x1 * x0 ^ 3 + 6 * x4 ^ 2 * y4 * y2 * y1 * x0 ^ 2 * y0
  - 5 * x4 ^ 2 * y4 * x1 ^ 2 * y1 * x0 ^ 2 - 8 * x4 ^ 2 * y4 * x1 * y1 ^ 2 * x0 * y0
  - 3 * x4 ^ 2 * y4 * y1 ^ 3 * y0 ^ 2 - 4 * x4 ^ 2 * x3 ^ 2 * x1 * x0 ^ 3
  - x4 ^ 2 * x3 ^ 2 * y1 * x0 ^ 2 * y0 - 6 * x4 ^ 2 * x3 * y3 * x1 * x0 ^ 2 * y0

/-- Terms 241–280 of `quintic10`. -/
def quintic10_6 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  x4 ^ 2 * x3 * y3 * y1 * x0 * y0 ^ 2 - 8 * x4 ^ 2 * x3 * x2 ^ 2 * x0 * y0 ^ 2
  + 12 * x4 ^ 2 * x3 * x2 * y2 * x0 ^ 2 * y0 + 2 * x4 ^ 2 * x3 * x2 * x1 ^ 2 * x0 ^ 2
  - 2 * x4 ^ 2 * x3 * x2 * x1 * y1 * x0 * y0 - 7 * x4 ^ 2 * x3 * x2 * y1 ^ 2 * y0 ^ 2
  - 4 * x4 ^ 2 * x3 * y2 ^ 2 * x0 ^ 3 - 2 * x4 ^ 2 * x3 * y2 * x1 * y1 * x0 ^ 2
  + x4 ^ 2 * x3 * y2 * y1 ^ 2 * x0 * y0 + 3 * x4 ^ 2 * x3 * x1 ^ 2 * y1 ^ 2 * x0
  + 3 * x4 ^ 2 * x3 * x1 * y1 ^ 3 * y0 + x4 ^ 2 * y3 ^ 2 * x1 * x0 * y0 ^ 2
  + 5 * x4 ^ 2 * y3 ^ 2 * y1 * y0 ^ 3 - 5 * x4 ^ 2 * y3 * x2 ^ 2 * y0 ^ 3
  + 4 * x4 ^ 2 * y3 * x2 * y2 * x0 * y0 ^ 2 + 3 * x4 ^ 2 * y3 * x2 * x1 ^ 2 * x0 * y0
  + 7 * x4 ^ 2 * y3 * x2 * x1 * y1 * y0 ^ 2 + x4 ^ 2 * y3 * y2 ^ 2 * x0 ^ 2 * y0
  + x4 ^ 2 * y3 * y2 * x1 ^ 2 * x0 ^ 2 - 10 * x4 ^ 2 * y3 * y2 * x1 * y1 * x0 * y0
  - 7 * x4 ^ 2 * y3 * y2 * y1 ^ 2 * y0 ^ 2 - 4 * x4 ^ 2 * y3 * x1 ^ 3 * y1 * x0
  - 4 * x4 ^ 2 * y3 * x1 ^ 2 * y1 ^ 2 * y0 - 2 * x4 ^ 2 * x2 ^ 3 * x1 * y0 ^ 2
  + 4 * x4 ^ 2 * x2 ^ 2 * y2 * x1 * x0 * y0 - 3 * x4 ^ 2 * x2 ^ 2 * y2 * y1 * y0 ^ 2
  + 2 * x4 ^ 2 * x2 ^ 2 * x1 ^ 3 * x0 + 2 * x4 ^ 2 * x2 ^ 2 * x1 ^ 2 * y1 * y0
  - 2 * x4 ^ 2 * x2 * y2 ^ 2 * x1 * x0 ^ 2 + 6 * x4 ^ 2 * x2 * y2 ^ 2 * y1 * x0 * y0
  + 5 * x4 ^ 2 * x2 * y2 * x1 ^ 2 * y1 * x0 + 5 * x4 ^ 2 * x2 * y2 * x1 * y1 ^ 2 * y0
  - 3 * x4 ^ 2 * y2 ^ 3 * y1 * x0 ^ 2 + 3 * x4 ^ 2 * y2 ^ 2 * x1 * y1 ^ 2 * x0
  + 3 * x4 ^ 2 * y2 ^ 2 * y1 ^ 3 * y0 + 4 * x4 * y4 ^ 2 * x3 * x0 ^ 4
  + 7 * x4 * y4 ^ 2 * y3 * x0 ^ 3 * y0 - 2 * x4 * y4 ^ 2 * x2 * x1 * x0 ^ 3
  - 3 * x4 * y4 ^ 2 * x2 * y1 * x0 ^ 2 * y0 + x4 * y4 ^ 2 * y2 * y1 * x0 ^ 3

/-- Terms 281–320 of `quintic10`. -/
def quintic10_7 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -x4 * y4 ^ 2 * x1 * y1 ^ 2 * x0 ^ 2 - x4 * y4 ^ 2 * y1 ^ 3 * x0 * y0
  - 3 * x4 * y4 * x3 ^ 2 * y1 * x0 ^ 3 - 2 * x4 * y4 * x3 * y3 * x1 * x0 ^ 3
  - 10 * x4 * y4 * x3 * y3 * y1 * x0 ^ 2 * y0 + 4 * x4 * y4 * x3 * x2 ^ 2 * x0 ^ 2 * y0
  - 4 * x4 * y4 * x3 * x2 * y2 * x0 ^ 3 + 8 * x4 * y4 * x3 * x2 * x1 * y1 * x0 ^ 2
  + 11 * x4 * y4 * x3 * x2 * y1 ^ 2 * x0 * y0 - 3 * x4 * y4 * x3 * y2 * y1 ^ 2 * x0 ^ 2
  + 3 * x4 * y4 * x3 * x1 * y1 ^ 3 * x0 + 3 * x4 * y4 * x3 * y1 ^ 4 * y0
  - 8 * x4 * y4 * y3 ^ 2 * x1 * x0 ^ 2 * y0 - 13 * x4 * y4 * y3 ^ 2 * y1 * x0 * y0 ^ 2
  + 3 * x4 * y4 * y3 * x2 ^ 2 * x0 * y0 ^ 2 + 2 * x4 * y4 * y3 * x2 * y2 * x0 ^ 2 * y0
  - 2 * x4 * y4 * y3 * x2 * x1 ^ 2 * x0 ^ 2 + 7 * x4 * y4 * y3 * x2 * y1 ^ 2 * y0 ^ 2
  - 5 * x4 * y4 * y3 * y2 ^ 2 * x0 ^ 3 + 10 * x4 * y4 * y3 * y2 * x1 * y1 * x0 ^ 2
  + 5 * x4 * y4 * y3 * y2 * y1 ^ 2 * x0 * y0 - 5 * x4 * y4 * y3 * x1 ^ 2 * y1 ^ 2 * x0
  - 5 * x4 * y4 * y3 * x1 * y1 ^ 3 * y0 + x4 * y4 * x2 ^ 3 * y1 * y0 ^ 2
  - 2 * x4 * y4 * x2 ^ 2 * y2 * y1 * x0 * y0 - x4 * y4 * x2 ^ 2 * x1 ^ 2 * y1 * x0
  - x4 * y4 * x2 ^ 2 * x1 * y1 ^ 2 * y0 + x4 * y4 * x2 * y2 ^ 2 * y1 * x0 ^ 2
  - x4 * y4 * x2 * y2 * x1 * y1 ^ 2 * x0 - x4 * y4 * x2 * y2 * y1 ^ 3 * y0
  - 2 * x4 * x3 ^ 3 * x2 * x0 ^ 3 - 6 * x4 * x3 ^ 2 * y3 * x2 * x0 ^ 2 * y0
  - x4 * x3 ^ 2 * y3 * y2 * x0 ^ 3 + 4 * x4 * x3 ^ 2 * x2 ^ 2 * x1 * x0 ^ 2
  + 6 * x4 * x3 ^ 2 * x2 ^ 2 * y1 * x0 * y0 - 2 * x4 * x3 ^ 2 * x2 * y2 * y1 * x0 ^ 2
  + 2 * x4 * x3 ^ 2 * x2 * x1 * y1 ^ 2 * x0 + 2 * x4 * x3 ^ 2 * x2 * y1 ^ 3 * y0
  - 9 * x4 * x3 * y3 ^ 2 * x2 * x0 * y0 ^ 2 + x4 * x3 * y3 ^ 2 * y2 * x0 ^ 2 * y0

/-- Terms 321–360 of `quintic10`. -/
def quintic10_8 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -2 * x4 * x3 * y3 ^ 2 * x1 ^ 2 * x0 ^ 2 - 5 * x4 * x3 * y3 ^ 2 * x1 * y1 * x0 * y0
  - 3 * x4 * x3 * y3 ^ 2 * y1 ^ 2 * y0 ^ 2 + 2 * x4 * x3 * y3 * x2 ^ 2 * x1 * x0 * y0
  + 6 * x4 * x3 * y3 * x2 ^ 2 * y1 * y0 ^ 2 + 8 * x4 * x3 * y3 * x2 * y2 * x1 * x0 ^ 2
  + 5 * x4 * x3 * y3 * x2 * y2 * y1 * x0 * y0 - 4 * x4 * x3 * y3 * x2 * x1 ^ 2 * y1 * x0
  - 4 * x4 * x3 * y3 * x2 * x1 * y1 ^ 2 * y0 - x4 * x3 * y3 * y2 ^ 2 * y1 * x0 ^ 2
  + x4 * x3 * y3 * y2 * x1 * y1 ^ 2 * x0 + x4 * x3 * y3 * y2 * y1 ^ 3 * y0
  + 2 * x4 * x3 * x2 ^ 4 * y0 ^ 2 - 4 * x4 * x3 * x2 ^ 3 * y2 * x0 * y0
  - 2 * x4 * x3 * x2 ^ 3 * x1 ^ 2 * x0 - 2 * x4 * x3 * x2 ^ 3 * x1 * y1 * y0
  + 2 * x4 * x3 * x2 ^ 2 * y2 ^ 2 * x0 ^ 2 - 2 * x4 * x3 * x2 ^ 2 * y2 * x1 * y1 * x0
  - 2 * x4 * x3 * x2 ^ 2 * y2 * y1 ^ 2 * y0 - 5 * x4 * y3 ^ 3 * x2 * y0 ^ 3
  + 2 * x4 * y3 ^ 3 * y2 * x0 * y0 ^ 2 + x4 * y3 ^ 3 * x1 ^ 2 * x0 * y0
  + x4 * y3 ^ 3 * x1 * y1 * y0 ^ 2 - 4 * x4 * y3 ^ 2 * x2 ^ 2 * x1 * y0 ^ 2
  + 11 * x4 * y3 ^ 2 * x2 * y2 * x1 * x0 * y0 + 6 * x4 * y3 ^ 2 * x2 * y2 * y1 * y0 ^ 2
  + 4 * x4 * y3 ^ 2 * x2 * x1 ^ 3 * x0 + 4 * x4 * y3 ^ 2 * x2 * x1 ^ 2 * y1 * y0
  - x4 * y3 ^ 2 * y2 ^ 2 * x1 * x0 ^ 2 + x4 * y3 ^ 2 * y2 * x1 ^ 2 * y1 * x0
  + x4 * y3 ^ 2 * y2 * x1 * y1 ^ 2 * y0 + 3 * x4 * y3 * x2 ^ 3 * y2 * y0 ^ 2
  - 6 * x4 * y3 * x2 ^ 2 * y2 ^ 2 * x0 * y0 - 3 * x4 * y3 * x2 ^ 2 * y2 * x1 ^ 2 * x0
  - 3 * x4 * y3 * x2 ^ 2 * y2 * x1 * y1 * y0 + 3 * x4 * y3 * x2 * y2 ^ 3 * x0 ^ 2
  - 3 * x4 * y3 * x2 * y2 ^ 2 * x1 * y1 * x0 - 3 * x4 * y3 * x2 * y2 ^ 2 * y1 ^ 2 * y0
  - y4 ^ 3 * y3 * x0 ^ 4 + y4 ^ 2 * x3 * y3 * y1 * x0 ^ 3

/-- Terms 361–400 of `quintic10`. -/
def quintic10_9 (_x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  3 * y4 ^ 2 * y3 ^ 2 * x1 * x0 ^ 3 + 4 * y4 ^ 2 * y3 ^ 2 * y1 * x0 ^ 2 * y0
  - 2 * y4 ^ 2 * y3 * x2 ^ 2 * x0 ^ 2 * y0 + 2 * y4 ^ 2 * y3 * x2 * y2 * x0 ^ 3
  - 3 * y4 ^ 2 * y3 * x2 * x1 * y1 * x0 ^ 2 - 4 * y4 ^ 2 * y3 * x2 * y1 ^ 2 * x0 * y0
  + y4 ^ 2 * y3 * y2 * y1 ^ 2 * x0 ^ 2 - y4 ^ 2 * y3 * x1 * y1 ^ 3 * x0
  - y4 ^ 2 * y3 * y1 ^ 4 * y0 + y4 * x3 ^ 2 * y3 * x2 * x0 ^ 3
  + 5 * y4 * x3 * y3 ^ 2 * x2 * x0 ^ 2 * y0 - 3 * y4 * x3 * y3 ^ 2 * y2 * x0 ^ 3
  + y4 * x3 * y3 ^ 2 * x1 * y1 * x0 ^ 2 + y4 * x3 * y3 ^ 2 * y1 ^ 2 * x0 * y0
  - 2 * y4 * x3 * y3 * x2 ^ 2 * x1 * x0 ^ 2 - 3 * y4 * x3 * y3 * x2 ^ 2 * y1 * x0 * y0
  + y4 * x3 * y3 * x2 * y2 * y1 * x0 ^ 2 - y4 * x3 * y3 * x2 * x1 * y1 ^ 2 * x0
  - y4 * x3 * y3 * x2 * y1 ^ 3 * y0 + 4 * y4 * y3 ^ 3 * x2 * x0 * y0 ^ 2
  - 3 * y4 * y3 ^ 3 * y2 * x0 ^ 2 * y0 - 3 * y4 * y3 ^ 3 * x1 ^ 2 * x0 ^ 2
  - 5 * y4 * y3 ^ 3 * x1 * y1 * x0 * y0 - 2 * y4 * y3 ^ 3 * y1 ^ 2 * y0 ^ 2
  - y4 * y3 ^ 2 * x2 ^ 2 * x1 * x0 * y0 - 4 * y4 * y3 ^ 2 * x2 ^ 2 * y1 * y0 ^ 2
  - y4 * y3 ^ 2 * x2 * y2 * x1 * x0 ^ 2 + 4 * y4 * y3 ^ 2 * x2 * y2 * y1 * x0 * y0
  + 3 * y4 * y3 ^ 2 * x2 * x1 ^ 2 * y1 * x0 + 3 * y4 * y3 ^ 2 * x2 * x1 * y1 ^ 2 * y0
  - 2 * y4 * y3 ^ 2 * y2 ^ 2 * y1 * x0 ^ 2 + 2 * y4 * y3 ^ 2 * y2 * x1 * y1 ^ 2 * x0
  + 2 * y4 * y3 ^ 2 * y2 * y1 ^ 3 * y0 - y4 * y3 * x2 ^ 4 * y0 ^ 2
  + 2 * y4 * y3 * x2 ^ 3 * y2 * x0 * y0 + y4 * y3 * x2 ^ 3 * x1 ^ 2 * x0
  + y4 * y3 * x2 ^ 3 * x1 * y1 * y0 - y4 * y3 * x2 ^ 2 * y2 ^ 2 * x0 ^ 2
  + y4 * y3 * x2 ^ 2 * y2 * x1 * y1 * x0 + y4 * y3 * x2 ^ 2 * y2 * y1 ^ 2 * y0

/-- Terms 401–440 of `quintic10`. -/
def quintic10_10 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -x3 ^ 3 * y3 ^ 2 * x0 ^ 3 - 3 * x3 ^ 2 * y3 ^ 3 * x0 ^ 2 * y0
  + 2 * x3 ^ 2 * y3 ^ 2 * x2 * x1 * x0 ^ 2 + 3 * x3 ^ 2 * y3 ^ 2 * x2 * y1 * x0 * y0
  - x3 ^ 2 * y3 ^ 2 * y2 * y1 * x0 ^ 2 + x3 ^ 2 * y3 ^ 2 * x1 * y1 ^ 2 * x0
  + x3 ^ 2 * y3 ^ 2 * y1 ^ 3 * y0 - 3 * x3 * y3 ^ 4 * x0 * y0 ^ 2
  + x3 * y3 ^ 3 * x2 * x1 * x0 * y0 + 3 * x3 * y3 ^ 3 * x2 * y1 * y0 ^ 2
  + 3 * x3 * y3 ^ 3 * y2 * x1 * x0 ^ 2 + x3 * y3 ^ 3 * y2 * y1 * x0 * y0
  - 2 * x3 * y3 ^ 3 * x1 ^ 2 * y1 * x0 - 2 * x3 * y3 ^ 3 * x1 * y1 ^ 2 * y0
  + x3 * y3 ^ 2 * x2 ^ 3 * y0 ^ 2 - 2 * x3 * y3 ^ 2 * x2 ^ 2 * y2 * x0 * y0
  - x3 * y3 ^ 2 * x2 ^ 2 * x1 ^ 2 * x0 - x3 * y3 ^ 2 * x2 ^ 2 * x1 * y1 * y0
  + x3 * y3 ^ 2 * x2 * y2 ^ 2 * x0 ^ 2 - x3 * y3 ^ 2 * x2 * y2 * x1 * y1 * x0
  - x3 * y3 ^ 2 * x2 * y2 * y1 ^ 2 * y0 - y3 ^ 5 * y0 ^ 3 - y3 ^ 4 * x2 * x1 * y0 ^ 2
  + 3 * y3 ^ 4 * y2 * x1 * x0 * y0 + 2 * y3 ^ 4 * y2 * y1 * y0 ^ 2 + y3 ^ 4 * x1 ^ 3 * x0
  + y3 ^ 4 * x1 ^ 2 * y1 * y0 + y3 ^ 3 * x2 ^ 2 * y2 * y0 ^ 2
  - 2 * y3 ^ 3 * x2 * y2 ^ 2 * x0 * y0 - y3 ^ 3 * x2 * y2 * x1 ^ 2 * x0
  - y3 ^ 3 * x2 * y2 * x1 * y1 * y0 + y3 ^ 3 * y2 ^ 3 * x0 ^ 2 - y3 ^ 3 * y2 ^ 2 * x1 * y1 * x0
  - y3 ^ 3 * y2 ^ 2 * y1 ^ 2 * y0 - 5 * x4 ^ 2 * x2 * x0 ^ 2 * y0 ^ 2
  + 4 * x4 ^ 2 * y2 * x0 ^ 3 * y0 + 6 * x4 ^ 2 * x1 ^ 2 * x0 ^ 3
  + 11 * x4 ^ 2 * x1 * y1 * x0 ^ 2 * y0 + 5 * x4 ^ 2 * y1 ^ 2 * x0 * y0 ^ 2
  + 6 * x4 * y4 * x2 * x0 ^ 3 * y0

/-- Terms 441–480 of `quintic10`. -/
def quintic10_11 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -4 * x4 * y4 * y2 * x0 ^ 4 + x4 * y4 * x1 * y1 * x0 ^ 3 + x4 * y4 * y1 ^ 2 * x0 ^ 2 * y0
  + 2 * x4 * x3 ^ 2 * x0 ^ 4 + 7 * x4 * x3 * y3 * x0 ^ 3 * y0 + 2 * x4 * x3 * x2 * x1 * x0 ^ 3
  - 4 * x4 * x3 * x2 * y1 * x0 ^ 2 * y0 + 5 * x4 * x3 * y2 * y1 * x0 ^ 3
  - 2 * x4 * x3 * x1 * y1 ^ 2 * x0 ^ 2 - 2 * x4 * x3 * y1 ^ 3 * x0 * y0
  + 5 * x4 * y3 ^ 2 * x0 ^ 2 * y0 ^ 2 + 2 * x4 * y3 * x2 * x1 * x0 ^ 2 * y0
  - 5 * x4 * y3 * x2 * y1 * x0 * y0 ^ 2 - 5 * x4 * y3 * y2 * x1 * x0 ^ 3
  + x4 * y3 * y2 * y1 * x0 ^ 2 * y0 + 8 * x4 * y3 * x1 ^ 2 * y1 * x0 ^ 2
  + 13 * x4 * y3 * x1 * y1 ^ 2 * x0 * y0 + 5 * x4 * y3 * y1 ^ 3 * y0 ^ 2
  + 5 * x4 * x2 ^ 3 * x0 * y0 ^ 2 - 8 * x4 * x2 ^ 2 * y2 * x0 ^ 2 * y0
  - 4 * x4 * x2 ^ 2 * x1 ^ 2 * x0 ^ 2 - 3 * x4 * x2 ^ 2 * x1 * y1 * x0 * y0
  + 5 * x4 * x2 ^ 2 * y1 ^ 2 * y0 ^ 2 + 3 * x4 * x2 * y2 ^ 2 * x0 ^ 3
  - 2 * x4 * x2 * y2 * x1 * y1 * x0 ^ 2 - 9 * x4 * x2 * y2 * y1 ^ 2 * x0 * y0
  - 4 * x4 * x2 * x1 ^ 2 * y1 ^ 2 * x0 - 4 * x4 * x2 * x1 * y1 ^ 3 * y0
  + 3 * x4 * y2 ^ 2 * y1 ^ 2 * x0 ^ 2 - 3 * x4 * y2 * x1 * y1 ^ 3 * x0
  - 3 * x4 * y2 * y1 ^ 4 * y0 - y4 ^ 2 * x2 * x0 ^ 4 - 3 * y4 * x3 * y3 * x0 ^ 4
  + y4 * x3 * x2 * y1 * x0 ^ 3 - 3 * y4 * y3 ^ 2 * x0 ^ 3 * y0 + 5 * y4 * y3 * x2 * x1 * x0 ^ 3
  + 7 * y4 * y3 * x2 * y1 * x0 ^ 2 * y0 - y4 * y3 * y2 * y1 * x0 ^ 3
  + y4 * y3 * x1 * y1 ^ 2 * x0 ^ 2 + y4 * y3 * y1 ^ 3 * x0 * y0

/-- Terms 481–520 of `quintic10`. -/
def quintic10_12 (_x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  -2 * y4 * x2 ^ 3 * x0 ^ 2 * y0 + 2 * y4 * x2 ^ 2 * y2 * x0 ^ 3
  - 3 * y4 * x2 ^ 2 * x1 * y1 * x0 ^ 2 - 4 * y4 * x2 ^ 2 * y1 ^ 2 * x0 * y0
  + y4 * x2 * y2 * y1 ^ 2 * x0 ^ 2 - y4 * x2 * x1 * y1 ^ 3 * x0 - y4 * x2 * y1 ^ 4 * y0
  + 2 * x3 ^ 2 * y3 * y1 * x0 ^ 3 + x3 ^ 2 * x2 ^ 2 * x0 ^ 3 + 3 * x3 * y3 ^ 2 * x1 * x0 ^ 3
  + 7 * x3 * y3 ^ 2 * y1 * x0 ^ 2 * y0 + 3 * x3 * y3 * x2 ^ 2 * x0 ^ 2 * y0
  - x3 * y3 * x2 * y2 * x0 ^ 3 - 4 * x3 * y3 * x2 * x1 * y1 * x0 ^ 2
  - 6 * x3 * y3 * x2 * y1 ^ 2 * x0 * y0 + 2 * x3 * y3 * y2 * y1 ^ 2 * x0 ^ 2
  - 2 * x3 * y3 * x1 * y1 ^ 3 * x0 - 2 * x3 * y3 * y1 ^ 4 * y0 - 2 * x3 * x2 ^ 3 * x1 * x0 ^ 2
  - 3 * x3 * x2 ^ 3 * y1 * x0 * y0 + x3 * x2 ^ 2 * y2 * y1 * x0 ^ 2
  - x3 * x2 ^ 2 * x1 * y1 ^ 2 * x0 - x3 * x2 ^ 2 * y1 ^ 3 * y0 + 3 * y3 ^ 3 * x1 * x0 ^ 2 * y0
  + 5 * y3 ^ 3 * y1 * x0 * y0 ^ 2 + 5 * y3 ^ 2 * x2 ^ 2 * x0 * y0 ^ 2
  - 7 * y3 ^ 2 * x2 * y2 * x0 ^ 2 * y0 - 4 * y3 ^ 2 * x2 * x1 ^ 2 * x0 ^ 2
  - 7 * y3 ^ 2 * x2 * x1 * y1 * x0 * y0 - 5 * y3 ^ 2 * x2 * y1 ^ 2 * y0 ^ 2
  + 3 * y3 ^ 2 * y2 ^ 2 * x0 ^ 3 - 5 * y3 ^ 2 * y2 * x1 * y1 * x0 ^ 2
  - 3 * y3 ^ 2 * y2 * y1 ^ 2 * x0 * y0 + 2 * y3 ^ 2 * x1 ^ 2 * y1 ^ 2 * x0
  + 2 * y3 ^ 2 * x1 * y1 ^ 3 * y0 - y3 * x2 ^ 3 * x1 * x0 * y0 - 5 * y3 * x2 ^ 3 * y1 * y0 ^ 2
  - y3 * x2 ^ 2 * y2 * x1 * x0 ^ 2 + 6 * y3 * x2 ^ 2 * y2 * y1 * x0 * y0
  + 4 * y3 * x2 ^ 2 * x1 ^ 2 * y1 * x0

/-- Terms 521–549 of `quintic10`. -/
def quintic10_13 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  4 * y3 * x2 ^ 2 * x1 * y1 ^ 2 * y0 - 3 * y3 * x2 * y2 ^ 2 * y1 * x0 ^ 2
  + 3 * y3 * x2 * y2 * x1 * y1 ^ 2 * x0 + 3 * y3 * x2 * y2 * y1 ^ 3 * y0 - x2 ^ 5 * y0 ^ 2
  + 2 * x2 ^ 4 * y2 * x0 * y0 + x2 ^ 4 * x1 ^ 2 * x0 + x2 ^ 4 * x1 * y1 * y0
  - x2 ^ 3 * y2 ^ 2 * x0 ^ 2 + x2 ^ 3 * y2 * x1 * y1 * x0 + x2 ^ 3 * y2 * y1 ^ 2 * y0
  - 4 * x4 * x1 * x0 ^ 4 - 5 * x4 * y1 * x0 ^ 3 * y0 + y4 * y1 * x0 ^ 4 - 2 * x3 * x2 * x0 ^ 4
  - x3 * y1 ^ 2 * x0 ^ 3 - 5 * y3 * x2 * x0 ^ 3 * y0 + 3 * y3 * y2 * x0 ^ 4
  - 4 * y3 * x1 * y1 * x0 ^ 3 - 5 * y3 * y1 ^ 2 * x0 ^ 2 * y0 + 2 * x2 ^ 2 * x1 * x0 ^ 3
  + 5 * x2 ^ 2 * y1 * x0 ^ 2 * y0 - 3 * x2 * y2 * y1 * x0 ^ 3 + 4 * x2 * x1 * y1 ^ 2 * x0 ^ 2
  + 5 * x2 * y1 ^ 3 * x0 * y0 - y2 * y1 ^ 3 * x0 ^ 2 + x1 * y1 ^ 4 * x0 + y1 ^ 5 * y0 + x0 ^ 5

/-- The Bilharz determinant `Δ₁₀` of the monic quintic `s⁵ + a₄ s⁴ + … + a₀`,
in the real and imaginary parts of the coefficients (549 terms, 14 parts). -/
def quintic10 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) : ℝ :=
  quintic10_0 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_1 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic10_2 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_3 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic10_4 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_5 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic10_6 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_7 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic10_8 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_9 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic10_10 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_11 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0
    + quintic10_12 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 + quintic10_13 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0

end BilharzPoly

/-! ## The determinants of complex coefficients -/

/-- The Bilharz determinant `Δ₂` of `c s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.cubic2`). -/
def cubicBilharz2 (c a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.cubic2 c.re c.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₄` of `c s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.cubic4`). -/
def cubicBilharz4 (c a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.cubic4 c.re c.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₆` of `c s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.cubic6`). -/
def cubicBilharz6 (c a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.cubic6 c.re c.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₂` of `c s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.quartic2`). -/
def quarticBilharz2 (c a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quartic2 c.re c.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₄` of `c s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.quartic4`). -/
def quarticBilharz4 (c a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quartic4 c.re c.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₆` of `c s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.quartic6`). -/
def quarticBilharz6 (c a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quartic6 c.re c.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₈` of `c s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` (`BilharzPoly.quartic8`). -/
def quarticBilharz8 (c a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quartic8 c.re c.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₂` of `s⁵ + a₄ s⁴ + … + a₀` (`BilharzPoly.quintic2`). -/
def quinticBilharz2 (a4 a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quintic2 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₄` of `s⁵ + a₄ s⁴ + … + a₀` (`BilharzPoly.quintic4`). -/
def quinticBilharz4 (a4 a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quintic4 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₆` of `s⁵ + a₄ s⁴ + … + a₀` (`BilharzPoly.quintic6`). -/
def quinticBilharz6 (a4 a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quintic6 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₈` of `s⁵ + a₄ s⁴ + … + a₀` (`BilharzPoly.quintic8`). -/
def quinticBilharz8 (a4 a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quintic8 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

/-- The Bilharz determinant `Δ₁₀` of `s⁵ + a₄ s⁴ + … + a₀` (`BilharzPoly.quintic10`). -/
def quinticBilharz10 (a4 a3 a2 a1 a0 : ℂ) : ℝ :=
  BilharzPoly.quintic10 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im

end powerlib.Criteria
