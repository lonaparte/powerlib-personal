import theorem.Criteria.BilharzPolynomial

/-! # The Bilharz determinants: the complex cubic with a complex leading coefficient

The Bilharz criterion for `c s³ + a₂ s² + a₁ s + a₀`, `c ≠ 0`: every root has negative real part iff
the three Bilharz determinants `Δ₂, Δ₄, Δ₆` (`BilharzPoly.cubic2`, `cubic4`, `cubic6`) are
positive. The monic case reduces to `Criteria.complexCubic_roots_re_neg_iff`; dividing by `c`
multiplies `Δ_{2k}` by `|c|^{−2k}`.

Source: proof split of the Bilharz criteria; the determinant polynomials, the literature (Bilharz
1944; Frank 1946; Marden, §40) and the method are in the header of
`theorem/Criteria/BilharzPolynomial.lean`.

Results
* `complexCubicHom_roots_re_neg_iff` — for `c ≠ 0`, every root of `c s³ + a₂ s² + a₁ s + a₀` has
  negative real part iff `Δ₂, Δ₄, Δ₆ > 0`.

Scope.
* Static algebra of complex cubics; no model family.
-/

noncomputable section
namespace powerlib.Criteria
open Polynomial
open scoped ComplexConjugate

section Identities

open BilharzPoly

/-- For a monic cubic the determinants are the conditions of `complexCubic_roots_re_neg_iff`. -/
@[tmio T, powerlib_foundation] private theorem cubic_one (h2 h1 h0 : ℂ) :
    cubic2 1 0 h2.re h2.im h1.re h1.im h0.re h0.im = h2.re ∧
      cubic4 1 0 h2.re h2.im h1.re h1.im h0.re h0.im =
        h2.re * (h1.re * h2.re + h1.im * h2.im - h0.re) - h1.im ^ 2 ∧
      cubic6 1 0 h2.re h2.im h1.re h1.im h0.re h0.im = complexCubicDet h2 h1 h0 := by
  simp only [cubic2, cubic4, cubic6, complexCubicDet]
  exact ⟨by ring, by ring, by ring⟩

@[tmio T, powerlib_foundation] private theorem cubic_scale2 (cr ci x2 y2 x1 y1 x0 y0 : ℝ) :
    cubic2 cr ci (cr * x2 - ci * y2) (cr * y2 + ci * x2) (cr * x1 - ci * y1) (cr * y1 + ci * x1)
      (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 1 * cubic2 1 0 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.cubic2]
  ring

@[tmio T, powerlib_foundation] private theorem cubic_scale4 (cr ci x2 y2 x1 y1 x0 y0 : ℝ) :
    cubic4 cr ci (cr * x2 - ci * y2) (cr * y2 + ci * x2) (cr * x1 - ci * y1) (cr * y1 + ci * x1)
      (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 2 * cubic4 1 0 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.cubic4]
  ring

@[tmio T, powerlib_foundation] private theorem cubic_scale6 (cr ci x2 y2 x1 y1 x0 y0 : ℝ) :
    cubic6 cr ci (cr * x2 - ci * y2) (cr * y2 + ci * x2) (cr * x1 - ci * y1) (cr * y1 + ci * x1)
      (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 3 * cubic6 1 0 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.cubic6]
  ring

end Identities

/-! ## The complex cubic with a complex leading coefficient -/

section Cubic

open BilharzPoly

/-- The determinants of `c h` for a monic `h`: `|c|^{2k}` times those of `h`, which are the three
conditions of `complexCubic_roots_re_neg_iff`. -/
@[tmio T, powerlib_foundation] private theorem cubicBilharz_mul (c h2 h1 h0 : ℂ) :
    cubicBilharz2 c (c * h2) (c * h1) (c * h0) = Complex.normSq c * h2.re ∧
      cubicBilharz4 c (c * h2) (c * h1) (c * h0) = Complex.normSq c ^ 2 *
        (h2.re * (h1.re * h2.re + h1.im * h2.im - h0.re) - h1.im ^ 2) ∧
      cubicBilharz6 c (c * h2) (c * h1) (c * h0) =
        Complex.normSq c ^ 3 * complexCubicDet h2 h1 h0 := by
  obtain ⟨o2, o4, o6⟩ := cubic_one h2 h1 h0
  simp only [cubicBilharz2, cubicBilharz4, cubicBilharz6, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply, cubic_scale2, cubic_scale4, cubic_scale6, o2, o4, o6, pow_one,
    and_self]

/-- The roots of `c s³ + …` are those of the monic cubic with coefficients `aₖ/c`. -/
@[tmio T, powerlib_foundation] private theorem cubic_roots_div {c : ℂ} (hc : c ≠ 0)
    (a2 a1 a0 : ℂ) :
    (∀ s : ℂ, c * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 = 0 → s.re < 0) ↔
      ∀ s : ℂ, s ^ 3 + a2 / c * s ^ 2 + a1 / c * s + a0 / c = 0 → s.re < 0 := by
  refine forall_congr' fun s => imp_congr_left ?_
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; field_simp at h; linear_combination h

/-- **Bilharz for the complex cubic with a complex leading coefficient.** For `c ≠ 0`, every root
of `c s³ + a₂ s² + a₁ s + a₀` has negative real part iff its Bilharz determinants `Δ₂, Δ₄, Δ₆` are
positive. -/
@[tmio T, powerlib_foundation] theorem complexCubicHom_roots_re_neg_iff {c : ℂ} (hc : c ≠ 0)
    (a2 a1 a0 : ℂ) :
    (∀ s : ℂ, c * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 = 0 → s.re < 0) ↔
      0 < cubicBilharz2 c a2 a1 a0 ∧ 0 < cubicBilharz4 c a2 a1 a0 ∧
        0 < cubicBilharz6 c a2 a1 a0 := by
  have hN : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
  have e : ∀ a : ℂ, c * (a / c) = a := fun a => by field_simp
  obtain ⟨m2, m4, m6⟩ := cubicBilharz_mul c (a2 / c) (a1 / c) (a0 / c)
  rw [e, e, e] at m2 m4 m6
  rw [cubic_roots_div hc, complexCubic_roots_re_neg_iff, m2, m4, m6, mul_pos_iff_of_pos_left hN,
    mul_pos_iff_of_pos_left (pow_pos hN 2), mul_pos_iff_of_pos_left (pow_pos hN 3)]

end Cubic

end powerlib.Criteria
