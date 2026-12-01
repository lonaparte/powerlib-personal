import theorem.Criteria.Routh3

/-! # Routh–Hurwitz criterion for monic real quartics and real 4×4 matrices

The degree-four Routh–Hurwitz criterion in both directions, its instability witnesses and its
matrix form in any state dimension, with thin generic semantic corollaries at the end.

Scope.
* No model family is defined or fixed here. Every statement is static algebra about real
  polynomials and matrices, or a generic semantic implication about an arbitrary field, so all of
  them are foundation results (Rules §3). Model families that use these criteria publish their
  engineering conclusions as connection statements (pattern:
  `theorem/GridTiedConverter/PLL/PIPLLFamily.lean`).

Source: standard Routh–Hurwitz criterion for degree four (shared criteria interface for the
work-sync formalization).

Results.
* Monic real quartic `s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0`. Every complex root has
  negative real part **iff** `0 < a3`, `0 < a1`, `0 < a0` and
  `a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1` (`quartic_hurwitz_iff`). These are the Routh-array
  conditions; the remaining classical conditions `0 < a2` and `a1 < a3 * a2` follow from them
  (`quartic_routh_a2_pos`, `quartic_routh_a1_lt`). Sufficient direction:
  `quartic_roots_re_neg_of`; necessary direction: `quartic_routh_of_roots_re_neg`. Any
  positive leading coefficient: `quartic_hurwitz`.
* Hopf surface: `a₁ = a₃Ω²`, `a₀ = (a₂ − Ω²)Ω²`, `a₂ > Ω²` for some `Ω > 0` iff
  `0 < a₁ < a₃a₂` and `a₁² + a₃²a₀ = a₃a₂a₁` (`quartic_hopf_iff`), with `Ω = √(a₁/a₃)`
  (`quartic_hopf_freq`); there the quartic is `(s² + Ω²)(s² + a₃s + a₂ − Ω²)` and, for `a₃ > 0`,
  every root other than `±jΩ` has negative real part (`quartic_hopf_re_neg`).
* Factorization: every monic real quartic is a product of two monic real quadratics
  (`quartic_factor_quadratics`, from the fundamental theorem of algebra `Complex.exists_root`
  and the real cubic root `exists_cubic_real_root`), and the third Hurwitz determinant of such
  a product is `b p ((b + p)(b q + c p) + (c − q)²)` (`quartic_hurwitzDet_eq`).
* Instability: if every root has nonpositive real part, all coefficients and the third Hurwitz
  determinant are nonnegative (`quartic_coeffs_nonneg_of_roots_re_nonpos`); hence a negative
  coefficient or a negative third Hurwitz determinant gives a root with positive real part
  (`exists_quartic_root_re_pos_of_violation`; for `a3 < 0` this is the Vieta statement that the
  roots sum to `-a3`). `a0 < 0` gives a positive real root
  (`exists_quartic_root_pos_of_const_neg`, an instance of
  `Criteria.exists_pos_root_of_coeff_zero_neg`).
* Matrix interface for any state dimension: if `det (s • 1 - A)` is identified with the
  quartic for every `s`, `IsHurwitz A` iff the Routh conditions hold
  (`isHurwitz_iff_of_det_characteristicMatrix_quartic`, through the generic interface
  `Criteria.isHurwitz_iff_of_det_characteristicMatrix`), and a strict sign violation gives an
  eigenpair with positive real part (shape of `unstable_of_exists_complex_eigenvalue_re_pos`).
  `det_characteristicMatrix_fin_four` computes the coefficients of a general 4×4 matrix
  (`invariants_of_blockTriangular_fin_four`: those of a block-triangular matrix from its two
  diagonal 2×2 blocks);
  `isHurwitz_fin_four_iff` is the 4×4 iff in trace / principal-minor / determinant form and
  `isHurwitz_companion_four_iff` the companion form. `RouthFin4 J` is that condition list and
  `RouthViolationFin4 J` its strict violation (each disjunct places a characteristic root in the
  open right half plane, `exists_eigenvalue_re_pos_of_violation_fin_four`). For a matrix whose
  characteristic determinant is a given monic quartic, its trace, principal-minor sums and
  determinant are the quartic's coefficients (`coeffs_of_det_characteristicMatrix_quartic`), so
  `RouthFin4` and `RouthViolationFin4` are the quartic Routh conditions and their strict violation
  (`routhFin4_iff_of_det_characteristicMatrix_quartic`,
  `routhViolationFin4_iff_of_det_characteristicMatrix_quartic`).
* Semantic corollaries: linearization at an equilibrium of a caller-supplied `ContDiff ℝ 1`
  field on `EuclideanSpace ℝ (Fin n)` (any dimension, quartic characteristic polynomial:
  `locallyExponentiallyStable_of_jacobian_quartic`, `unstable_of_jacobian_quartic_violation`)
  or `EuclideanSpace ℝ (Fin 4)` (`locallyExponentiallyStable_of_jacobian_fin_four`,
  `unstable_of_jacobian_violation_fin_four`, whose disjunct `A.det < 0` is the saddle case), and the
  attractive sentences of a linear field `x' = A (x - e)`, for every attractive sentence, in
  both directions
  (`holds_affine_iff_of_det_characteristicMatrix_quartic`, `holds_affine_fin_four_iff`). They only
  repackage `hurwitz_linearization_locally_exponentially_stable`,
  `unstable_of_exists_complex_eigenvalue_re_pos` and `Linear.holds_iff_isHurwitz`.

Proof of the sufficient direction: for a root `x + i y` with `x ≥ 0`, the imaginary part forces
`y = 0` (impossible: all terms positive) or `y² (4x + a3) = 4x³ + 3a3x² + 2a2x + a1`;
substituting into the real part gives a degree-six polynomial in `x` whose coefficients are all
nonpositive and whose constant term `a3²a0 − a3a2a1 + a1²` is negative.

Proof of the necessary direction: factor the quartic as `(s² + b s + c)(s² + p s + q)` over ℝ
(a complex root `x + i y` with `y ≠ 0` gives the factor `s² − 2x s + x² + y²`; a real root `r`
leaves a real cubic, which has a real root `r'`, giving the factor `(s − r)(s − r')`). Each
factor's roots are roots of the quartic, so the quadratic criterion
`quadratic_roots_re_neg_iff` gives `b, c, p, q > 0`; then `a3, a1, a0 > 0` and the Hurwitz
determinant identity gives the last condition.
-/

noncomputable section
namespace powerlib.Criteria
open Matrix Polynomial

/-! ## Monic real quartics -/

section Quartic

@[tmio T, powerlib_foundation] theorem quartic_root_re_im {a3 a2 a1 a0 : ℝ} {s : ℂ}
    (hs : s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0) :
    s.re ^ 4 - 6 * s.re ^ 2 * s.im ^ 2 + s.im ^ 4 + a3 * (s.re ^ 3 - 3 * s.re * s.im ^ 2) +
        a2 * (s.re ^ 2 - s.im ^ 2) + a1 * s.re + a0 = 0 ∧
      s.im * (4 * s.re ^ 3 - 4 * s.re * s.im ^ 2 + a3 * (3 * s.re ^ 2 - s.im ^ 2) +
        2 * a2 * s.re + a1) = 0 := by
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hr hi
  exact ⟨by linear_combination hr, by linear_combination hi⟩

/-- The classical Routh condition `a1 < a3 * a2`, implied by the minimal set. -/
@[tmio T, powerlib_foundation] theorem quartic_routh_a1_lt {a3 a2 a1 a0 : ℝ} (h3 : 0 < a3)
    (h1 : 0 < a1) (h0 : 0 < a0) (hg : a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1) :
    a1 < a3 * a2 := by
  have hpos : 0 < a3 ^ 2 * a0 := by positivity
  have hlt : a1 * a1 < a1 * (a3 * a2) := by nlinarith
  exact lt_of_mul_lt_mul_left hlt h1.le

/-- The classical Routh condition `0 < a2`, implied by the minimal set. -/
@[tmio T, powerlib_foundation] theorem quartic_routh_a2_pos {a3 a2 a1 a0 : ℝ} (h3 : 0 < a3)
    (h1 : 0 < a1) (h0 : 0 < a0) (hg : a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1) : 0 < a2 := by
  have h32 : a1 < a3 * a2 := quartic_routh_a1_lt h3 h1 h0 hg
  by_contra h2
  push Not at h2
  nlinarith

/-- **Routh–Hurwitz (sufficient), degree four.** -/
@[tmio T, powerlib_foundation] theorem quartic_roots_re_neg_of {a3 a2 a1 a0 : ℝ} (h3 : 0 < a3)
    (h1 : 0 < a1) (h0 : 0 < a0) (hg : a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1) (s : ℂ)
    (hs : s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0) :
    s.re < 0 := by
  have h2 := quartic_routh_a2_pos h3 h1 h0 hg
  obtain ⟨hr, hi⟩ := quartic_root_re_im hs
  set x := s.re
  set y := s.im
  by_contra hx
  push Not at hx
  rcases mul_eq_zero.mp hi with hy | hq
  · rw [hy] at hr
    have : 0 < x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 := by positivity
    linarith
  · -- Coefficients of the eliminated degree-six polynomial.
    have hc0 : a3 ^ 2 * a0 - a3 * a2 * a1 + a1 ^ 2 < 0 := by linarith
    have h4 : 4 * a0 ≤ a3 * a1 + a2 ^ 2 := by
      have hsq : a3 ^ 2 * (4 * a0) ≤ a3 ^ 2 * (a3 * a1 + a2 ^ 2) := by
        nlinarith [sq_nonneg (a3 * a2 - 2 * a1), mul_pos (pow_pos h3 3) h1]
      exact le_of_mul_le_mul_left hsq (pow_pos h3 2)
    have hc1 : -2 * a3 ^ 2 * a1 - 2 * a3 * a2 ^ 2 + 8 * a3 * a0 ≤ 0 := by nlinarith
    have hc2 : -8 * a3 ^ 2 * a2 - 4 * a3 * a1 - 4 * a2 ^ 2 + 16 * a0 ≤ 0 := by
      nlinarith [mul_pos (pow_pos h3 2) h2]
    have hc3 : -8 * a3 ^ 3 - 32 * a3 * a2 ≤ 0 := by nlinarith [pow_pos h3 3, mul_pos h3 h2]
    have hc4 : -48 * a3 ^ 2 - 32 * a2 ≤ 0 := by nlinarith [pow_pos h3 2]
    have hc5 : -96 * a3 ≤ 0 := by linarith
    have t1 := mul_nonpos_of_nonpos_of_nonneg hc1 hx
    have t2 := mul_nonpos_of_nonpos_of_nonneg hc2 (pow_nonneg hx 2)
    have t3 := mul_nonpos_of_nonpos_of_nonneg hc3 (pow_nonneg hx 3)
    have t4 := mul_nonpos_of_nonpos_of_nonneg hc4 (pow_nonneg hx 4)
    have t5 := mul_nonpos_of_nonpos_of_nonneg hc5 (pow_nonneg hx 5)
    have t6 : 0 ≤ x ^ 6 := pow_nonneg hx 6
    have key : (a3 ^ 2 * a0 - a3 * a2 * a1 + a1 ^ 2) +
        (-2 * a3 ^ 2 * a1 - 2 * a3 * a2 ^ 2 + 8 * a3 * a0) * x +
        (-8 * a3 ^ 2 * a2 - 4 * a3 * a1 - 4 * a2 ^ 2 + 16 * a0) * x ^ 2 +
        (-8 * a3 ^ 3 - 32 * a3 * a2) * x ^ 3 + (-48 * a3 ^ 2 - 32 * a2) * x ^ 4 +
        (-96 * a3) * x ^ 5 - 64 * x ^ 6 = 0 := by
      linear_combination (4 * x + a3) ^ 2 * hr +
        ((4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1) + (4 * x + a3) * y ^ 2 -
          (6 * x ^ 2 + 3 * a3 * x + a2) * (4 * x + a3)) * hq
    linarith


/-- **Routh–Hurwitz (sufficient), degree four, any positive leading coefficient**:
`a₄s⁴ + a₃s³ + a₂s² + a₁s + a₀` with `a₄, a₃, a₁, a₀ > 0` and `a₄a₁² + a₃²a₀ < a₃a₂a₁` (the
monic criterion `quartic_roots_re_neg_of` after division by `a₄`). -/
@[tmio T, powerlib_foundation] theorem quartic_hurwitz (a4 a3 a2 a1 a0 : ℝ) (h4 : 0 < a4)
    (h3 : 0 < a3) (h1 : 0 < a1) (h0 : 0 < a0) (hg : a4 * a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1)
    (s : ℂ) (hs : (a4 : ℂ) * s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s +
      (a0 : ℂ) = 0) : s.re < 0 := by
  have ha : (a4 : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  refine quartic_roots_re_neg_of (a2 := a2 / a4) (div_pos h3 h4) (div_pos h1 h4)
    (div_pos h0 h4) ?_ s ?_
  · have key : a3 / a4 * (a2 / a4) * (a1 / a4) - ((a1 / a4) ^ 2 + (a3 / a4) ^ 2 * (a0 / a4)) =
        (a3 * a2 * a1 - (a4 * a1 ^ 2 + a3 ^ 2 * a0)) / a4 ^ 3 := by
      field_simp
    have : 0 < (a3 * a2 * a1 - (a4 * a1 ^ 2 + a3 ^ 2 * a0)) / a4 ^ 3 :=
      div_pos (by linarith) (pow_pos h4 3)
    linarith
  · push_cast
    field_simp
    linear_combination hs

/-- Value of the monic real quartic. -/
def quarticEval (a3 a2 a1 a0 x : ℝ) : ℝ := x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0

/-- `a0 < 0`: a positive real root (`Criteria.exists_pos_root_of_coeff_zero_neg`). -/
@[tmio T, powerlib_foundation] theorem exists_quartic_root_pos_of_const_neg {a3 a2 a1 a0 : ℝ}
    (h0 : a0 < 0) : ∃ r : ℝ, 0 < r ∧ r ^ 4 + a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_pos_root_of_coeff_zero_neg
    (p := X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0) (by monicity!) (by simpa using h0)
  exact ⟨r, hr, by simpa using hroot⟩

@[tmio T, powerlib_foundation] theorem quartic_real_root_complex {a3 a2 a1 a0 r : ℝ}
    (h : r ^ 4 + a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 = 0) :
    (r : ℂ) ^ 4 + (a3 : ℂ) * (r : ℂ) ^ 3 + (a2 : ℂ) * (r : ℂ) ^ 2 + (a1 : ℂ) * (r : ℂ) +
      (a0 : ℂ) = 0 := by
  exact_mod_cast h

/-! ### Necessary direction and instability -/

/-- Fundamental theorem of algebra (`Complex.exists_root`) for the monic real quartic. -/
@[tmio T, powerlib_foundation] theorem exists_quartic_root (a3 a2 a1 a0 : ℝ) :
    ∃ s : ℂ, s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 := by
  set f : ℂ[X] := X ^ 4 + C (a3 : ℂ) * X ^ 3 + C (a2 : ℂ) * X ^ 2 + C (a1 : ℂ) * X + C (a0 : ℂ)
  have hdeg : f.degree = 4 := by
    simp only [f]
    compute_degree!
  obtain ⟨z, hz⟩ := Complex.exists_root (f := f) (by rw [hdeg]; norm_num)
  exact ⟨z, by simpa [f] using hz⟩

/-- Every monic real quartic is a product of two monic real quadratics
`(s ^ 2 + b s + c) (s ^ 2 + p s + q)`, in coefficient form. -/
@[tmio T, powerlib_foundation] theorem quartic_factor_quadratics (a3 a2 a1 a0 : ℝ) :
    ∃ b c p q : ℝ, a3 = b + p ∧ a2 = c + q + b * p ∧ a1 = b * q + c * p ∧ a0 = c * q := by
  obtain ⟨z, hz⟩ := exists_quartic_root a3 a2 a1 a0
  obtain ⟨hr, hi⟩ := quartic_root_re_im hz
  set x := z.re
  set y := z.im
  rcases mul_eq_zero.mp hi with hy | hq
  · rw [hy] at hr
    obtain ⟨r, hr'⟩ := exists_cubic_real_root (a3 + x) (a2 + x * a3 + x ^ 2)
      (a1 + x * a2 + x ^ 2 * a3 + x ^ 3)
    exact ⟨-(x + r), x * r, a3 + x + r, a2 + x * a3 + x ^ 2 + r * (a3 + x) + r ^ 2,
      by ring, by ring, by linear_combination hr', by linear_combination (-x) * hr' + hr⟩
  · exact ⟨-2 * x, x ^ 2 + y ^ 2, a3 + 2 * x, a2 + 2 * a3 * x + 3 * x ^ 2 - y ^ 2,
      by ring, by ring, by linear_combination hq, by linear_combination hr - x * hq⟩

/-- The quartic in factored form. -/
@[tmio T, powerlib_foundation] theorem quartic_eq_mul_quadratics {a3 a2 a1 a0 b c p q : ℝ}
    (h3 : a3 = b + p) (h2 : a2 = c + q + b * p) (h1 : a1 = b * q + c * p) (h0 : a0 = c * q)
    (s : ℂ) :
    s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) =
      (s ^ 2 + (b : ℂ) * s + (c : ℂ)) * (s ^ 2 + (p : ℂ) * s + (q : ℂ)) := by
  subst h3 h2 h1 h0
  push_cast
  ring

/-- The third Hurwitz determinant of a product of two monic quadratics:
`a3 a2 a1 − a1² − a3² a0 = b p ((b + p)(b q + c p) + (c − q)²)`. -/
@[tmio T, powerlib_foundation] theorem quartic_hurwitzDet_eq {a3 a2 a1 a0 b c p q : ℝ}
    (h3 : a3 = b + p) (h2 : a2 = c + q + b * p) (h1 : a1 = b * q + c * p) (h0 : a0 = c * q) :
    a3 * a2 * a1 - a1 ^ 2 - a3 ^ 2 * a0 = b * p * ((b + p) * (b * q + c * p) + (c - q) ^ 2) := by
  subst h3 h2 h1 h0
  ring

@[tmio T, powerlib_foundation] private theorem quadratic_coeffs_nonneg_of_roots_re_nonpos {a1 a0 : ℝ}
    (H : ∀ s : ℂ, s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 → s.re ≤ 0) : 0 ≤ a1 ∧ 0 ≤ a0 := by
  constructor
  · by_contra h
    obtain ⟨s, hs, hre⟩ := exists_quadratic_root_re_pos_of_linear_neg (a0 := a0) (not_le.mp h)
    exact absurd (H s hs) (not_le.mpr hre)
  · by_contra h
    obtain ⟨r, hr, hroot⟩ := exists_quadratic_root_pos_of_const_neg (a1 := a1) (not_le.mp h)
    have := H r (quadratic_real_root_complex hroot)
    rw [Complex.ofReal_re] at this
    linarith

/-- **Routh–Hurwitz (necessary), degree four.** If every complex root has negative real part,
the Routh conditions hold. -/
@[tmio T, powerlib_foundation] theorem quartic_routh_of_roots_re_neg {a3 a2 a1 a0 : ℝ}
    (H : ∀ s : ℂ, s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 →
      s.re < 0) :
    0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1 := by
  obtain ⟨b, c, p, q, h3, h2, h1, h0⟩ := quartic_factor_quadratics a3 a2 a1 a0
  have hbc : 0 < b ∧ 0 < c := by
    rw [← quadratic_roots_re_neg_iff]
    intro s hs
    exact H s (by rw [quartic_eq_mul_quadratics h3 h2 h1 h0, hs, zero_mul])
  have hpq : 0 < p ∧ 0 < q := by
    rw [← quadratic_roots_re_neg_iff]
    intro s hs
    exact H s (by rw [quartic_eq_mul_quadratics h3 h2 h1 h0, hs, mul_zero])
  obtain ⟨hb, hc⟩ := hbc
  obtain ⟨hp, hq⟩ := hpq
  have hdet := quartic_hurwitzDet_eq h3 h2 h1 h0
  have ha1 : 0 < a1 := by rw [h1]; positivity
  refine ⟨by rw [h3]; positivity, ha1, by rw [h0]; positivity, ?_⟩
  have : 0 < b * p * ((b + p) * (b * q + c * p) + (c - q) ^ 2) := by positivity
  linarith

/-- **Routh–Hurwitz, degree four, both directions** (minimal Routh list). -/
@[tmio T, powerlib_foundation] theorem quartic_hurwitz_iff (a3 a2 a1 a0 : ℝ) :
    (∀ s : ℂ, s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 →
      s.re < 0) ↔
      0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1 :=
  ⟨quartic_routh_of_roots_re_neg, fun ⟨h3, h1, h0, hg⟩ => quartic_roots_re_neg_of h3 h1 h0 hg⟩

/-- The Hopf surface of a monic real quartic: for `a₃ > 0`, the conditions `a₁ = a₃Ω²`,
`a₀ = (a₂ − Ω²)Ω²`, `a₂ > Ω²` hold for some `Ω > 0` exactly on the Routh boundary
`a₁² + a₃²a₀ = a₃a₂a₁` with `0 < a₁ < a₃a₂`. -/
@[tmio T, powerlib_foundation] theorem quartic_hopf_iff {a3 a2 a1 a0 : ℝ} (h3 : 0 < a3) :
    (∃ Ω : ℝ, 0 < Ω ∧ a1 = a3 * Ω ^ 2 ∧ a0 = (a2 - Ω ^ 2) * Ω ^ 2 ∧ 0 < a2 - Ω ^ 2) ↔
      0 < a1 ∧ a1 < a3 * a2 ∧ a1 ^ 2 + a3 ^ 2 * a0 = a3 * a2 * a1 := by
  constructor
  · rintro ⟨Ω, hΩ, hA, hB, hq⟩
    refine ⟨by rw [hA]; positivity, by rw [hA]; nlinarith, ?_⟩
    rw [hA, hB]; ring
  · rintro ⟨h1, h2, hD⟩
    have hr : 0 < a1 / a3 := div_pos h1 h3
    refine ⟨Real.sqrt (a1 / a3), Real.sqrt_pos.2 hr, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt hr.le]; field_simp
    · rw [Real.sq_sqrt hr.le]
      field_simp
      linear_combination hD
    · rw [Real.sq_sqrt hr.le, sub_pos, div_lt_iff₀ h3]
      linarith

/-- The Hopf frequency of a monic quartic is `Ω = √(a₁/a₃)`. -/
@[tmio T, powerlib_foundation] theorem quartic_hopf_freq {a3 a1 Ω : ℝ} (h3 : 0 < a3)
    (hΩ : 0 < Ω) (hA : a1 = a3 * Ω ^ 2) : Ω = Real.sqrt (a1 / a3) := by
  rw [hA, mul_div_cancel_left₀ _ h3.ne', Real.sqrt_sq hΩ.le]

/-- On the Hopf surface `a₁ = a₃Ω²`, `a₀ = (a₂ − Ω²)Ω²` a monic real quartic is
`(s² + Ω²)(s² + a₃s + a₂ − Ω²)`; with `a₃ > 0` and `a₂ > Ω²` every root other than `±jΩ` lies in
the open left half plane. -/
@[tmio T, powerlib_foundation] theorem quartic_hopf_re_neg {a3 a2 a1 a0 Ω : ℝ}
    (hA : a1 = a3 * Ω ^ 2) (hB : a0 = (a2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < a3) (hq : 0 < a2 - Ω ^ 2)
    {μ : ℂ} (hμ : μ ^ 4 + (a3 : ℂ) * μ ^ 3 + (a2 : ℂ) * μ ^ 2 + (a1 : ℂ) * μ + (a0 : ℂ) = 0)
    (h1 : μ ≠ Ω * Complex.I) (h2 : μ ≠ -(Ω * Complex.I)) : μ.re < 0 := by
  rw [quartic_eq_mul_quadratics (b := 0) (c := Ω ^ 2) (p := a3) (q := a2 - Ω ^ 2) (by ring)
    (by ring) (by rw [hA]; ring) (by rw [hB]; ring)] at hμ
  rcases mul_eq_zero.1 hμ with h | h
  · refine absurd ?_ (mul_ne_zero (sub_ne_zero.2 h1) fun h0 => h2 (eq_neg_of_add_eq_zero_left h0))
    push_cast at h
    linear_combination h - (Ω : ℂ) ^ 2 * Complex.I_sq
  · exact (quadratic_roots_re_neg_iff _ _).2 ⟨h3, hq⟩ μ h

/-- Closed-half-plane version: if every root has nonpositive real part, all coefficients and
the third Hurwitz determinant are nonnegative. -/
@[tmio T, powerlib_foundation] theorem quartic_coeffs_nonneg_of_roots_re_nonpos {a3 a2 a1 a0 : ℝ}
    (H : ∀ s : ℂ, s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 →
      s.re ≤ 0) :
    0 ≤ a3 ∧ 0 ≤ a2 ∧ 0 ≤ a1 ∧ 0 ≤ a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 ≤ a3 * a2 * a1 := by
  obtain ⟨b, c, p, q, h3, h2, h1, h0⟩ := quartic_factor_quadratics a3 a2 a1 a0
  obtain ⟨hb, hc⟩ := quadratic_coeffs_nonneg_of_roots_re_nonpos (a1 := b) (a0 := c)
    fun s hs => H s (by rw [quartic_eq_mul_quadratics h3 h2 h1 h0, hs, zero_mul])
  obtain ⟨hp, hq⟩ := quadratic_coeffs_nonneg_of_roots_re_nonpos (a1 := p) (a0 := q)
    fun s hs => H s (by rw [quartic_eq_mul_quadratics h3 h2 h1 h0, hs, mul_zero])
  have hdet := quartic_hurwitzDet_eq h3 h2 h1 h0
  refine ⟨by rw [h3]; positivity, by rw [h2]; positivity, by rw [h1]; positivity,
    by rw [h0]; positivity, ?_⟩
  have : 0 ≤ b * p * ((b + p) * (b * q + c * p) + (c - q) ^ 2) := by positivity
  linarith

/-- A strict violation of a Routh sign condition (a negative coefficient, or a negative third
Hurwitz determinant) gives a root with positive real part. -/
@[tmio T, powerlib_foundation] theorem exists_quartic_root_re_pos_of_violation {a3 a2 a1 a0 : ℝ}
    (h : a3 < 0 ∨ a2 < 0 ∨ a1 < 0 ∨ a0 < 0 ∨ a3 * a2 * a1 < a1 ^ 2 + a3 ^ 2 * a0) :
    ∃ s : ℂ, s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 ∧
      0 < s.re := by
  by_contra hn
  push Not at hn
  obtain ⟨h3, h2, h1, h0, hg⟩ := quartic_coeffs_nonneg_of_roots_re_nonpos hn
  rcases h with h | h | h | h | h <;> linarith

/-- If the strict Routh conditions fail, some root has nonnegative real part. -/
@[tmio T, powerlib_foundation] theorem exists_quartic_root_re_nonneg {a3 a2 a1 a0 : ℝ}
    (h : ¬ (0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1)) :
    ∃ s : ℂ, s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) = 0 ∧
      0 ≤ s.re := by
  rw [← quartic_hurwitz_iff] at h
  push Not at h
  exact h

end Quartic

/-! ## Matrix interface -/

section Matrix

variable {n : ℕ}

/-- **Routh–Hurwitz (both directions), matrix form**: if the characteristic determinant of `A`
is the quartic, `IsHurwitz A` iff the Routh conditions hold. -/
@[tmio T, powerlib_foundation] theorem isHurwitz_iff_of_det_characteristicMatrix_quartic
    (A : Matrix (Fin n) (Fin n) ℝ) {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ)) :
    LinearSystems.IsHurwitz A ↔
      0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1 :=
  (isHurwitz_iff_of_det_characteristicMatrix A fun s => by rw [hchar]).trans
    (quartic_hurwitz_iff a3 a2 a1 a0)

/-- A strict violation of a quartic Routh sign condition gives an eigenpair with positive real
part, in the shape of `unstable_of_exists_complex_eigenvalue_re_pos`. -/
@[tmio T, powerlib_foundation] theorem
    exists_eigenvalue_re_pos_of_det_characteristicMatrix_quartic_violation
    (A : Matrix (Fin n) (Fin n) ℝ) {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ))
    (h : a3 < 0 ∨ a2 < 0 ∨ a1 < 0 ∨ a0 < 0 ∨ a3 * a2 * a1 < a1 ^ 2 + a3 ^ 2 * a0) :
    ∃ (μ : ℂ) (v : Fin n → ℂ),
      v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 0 < μ.re := by
  obtain ⟨s, hs, hre⟩ := exists_quartic_root_re_pos_of_violation h
  exact exists_eigenpair_re_pos_of_characteristic_root A (by rw [hchar]; exact hs) hre

end Matrix

/-! ## Real 4×4 matrices -/

section FinFour

/-- Sum of the six principal 2×2 minors of a 4×4 matrix (the coefficient `a2`). -/
def principalMinorSum2Fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 0 0 * A 3 3 - A 0 3 * A 3 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
    (A 1 1 * A 3 3 - A 1 3 * A 3 1) + (A 2 2 * A 3 3 - A 2 3 * A 3 2)

/-- Sum of the four principal 3×3 minors of a 4×4 matrix (the coefficient `a1` is its
negative). -/
def principalMinorSum3Fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0) +
    (A 0 0 * A 1 1 * A 3 3 - A 0 0 * A 1 3 * A 3 1 - A 0 1 * A 1 0 * A 3 3 +
      A 0 1 * A 1 3 * A 3 0 + A 0 3 * A 1 0 * A 3 1 - A 0 3 * A 1 1 * A 3 0) +
    (A 0 0 * A 2 2 * A 3 3 - A 0 0 * A 2 3 * A 3 2 - A 0 2 * A 2 0 * A 3 3 +
      A 0 2 * A 2 3 * A 3 0 + A 0 3 * A 2 0 * A 3 2 - A 0 3 * A 2 2 * A 3 0) +
    (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
      A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)

/-- Leibniz expansion of a 4×4 determinant. -/
@[tmio T, powerlib_foundation] theorem det_fin_four {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 - A 0 0 * A 1 1 * A 2 3 * A 3 2
       - A 0 0 * A 1 2 * A 2 1 * A 3 3 + A 0 0 * A 1 2 * A 2 3 * A 3 1
       + A 0 0 * A 1 3 * A 2 1 * A 3 2 - A 0 0 * A 1 3 * A 2 2 * A 3 1
       - A 0 1 * A 1 0 * A 2 2 * A 3 3 + A 0 1 * A 1 0 * A 2 3 * A 3 2
       + A 0 1 * A 1 2 * A 2 0 * A 3 3 - A 0 1 * A 1 2 * A 2 3 * A 3 0
       - A 0 1 * A 1 3 * A 2 0 * A 3 2 + A 0 1 * A 1 3 * A 2 2 * A 3 0
       + A 0 2 * A 1 0 * A 2 1 * A 3 3 - A 0 2 * A 1 0 * A 2 3 * A 3 1
       - A 0 2 * A 1 1 * A 2 0 * A 3 3 + A 0 2 * A 1 1 * A 2 3 * A 3 0
       + A 0 2 * A 1 3 * A 2 0 * A 3 1 - A 0 2 * A 1 3 * A 2 1 * A 3 0
       - A 0 3 * A 1 0 * A 2 1 * A 3 2 + A 0 3 * A 1 0 * A 2 2 * A 3 1
       + A 0 3 * A 1 1 * A 2 0 * A 3 2 - A 0 3 * A 1 1 * A 2 2 * A 3 0
       - A 0 3 * A 1 2 * A 2 0 * A 3 1 + A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- Invariants of a block-triangular 4×4 matrix (lower-left 2×2 block zero), in terms of the
traces and determinants of its diagonal blocks `P` (rows/columns `0, 1`) and `Q` (`2, 3`):
`tr = tr P + tr Q`, `m₂ = det P + det Q + tr P tr Q`, `m₃ = tr P det Q + tr Q det P`,
`det = det P det Q`. -/
@[tmio T, powerlib_foundation] theorem invariants_of_blockTriangular_fin_four
    {J : Matrix (Fin 4) (Fin 4) ℝ} (e20 : J 2 0 = 0) (e21 : J 2 1 = 0) (e30 : J 3 0 = 0)
    (e31 : J 3 1 = 0) :
    J.trace = (J 0 0 + J 1 1) + (J 2 2 + J 3 3) ∧
      principalMinorSum2Fin4 J = (J 0 0 * J 1 1 - J 0 1 * J 1 0) +
        (J 2 2 * J 3 3 - J 2 3 * J 3 2) + (J 0 0 + J 1 1) * (J 2 2 + J 3 3) ∧
      principalMinorSum3Fin4 J = (J 0 0 + J 1 1) * (J 2 2 * J 3 3 - J 2 3 * J 3 2) +
        (J 2 2 + J 3 3) * (J 0 0 * J 1 1 - J 0 1 * J 1 0) ∧
      J.det = (J 0 0 * J 1 1 - J 0 1 * J 1 0) * (J 2 2 * J 3 3 - J 2 3 * J 3 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
    ring
  · simp only [principalMinorSum2Fin4, e20, e21, e30, e31]
    ring
  · simp only [principalMinorSum3Fin4, e20, e21, e30, e31]
    ring
  · rw [det_fin_four]
    simp only [e20, e21, e30, e31]
    ring

/-- Characteristic determinant of a 4×4 matrix:
`det (s • 1 - A) = s⁴ − tr A s³ + m₂ s² − m₃ s + det A`. -/
@[tmio T, powerlib_foundation] theorem det_characteristicMatrix_fin_four
    (A : Matrix (Fin 4) (Fin 4) ℝ) (s : ℂ) :
    (Linear.characteristicMatrix A s).det =
      s ^ 4 - (A.trace : ℂ) * s ^ 3 + (principalMinorSum2Fin4 A : ℂ) * s ^ 2 -
        (principalMinorSum3Fin4 A : ℂ) * s + (A.det : ℂ) := by
  simp only [Linear.characteristicMatrix, principalMinorSum2Fin4, principalMinorSum3Fin4,
    Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.det_fin_three, Matrix.trace, Matrix.submatrix_apply, Matrix.diag_apply]
  simp [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  ring

/-- **Routh–Hurwitz for real 4×4 matrices, both directions** in trace / principal-minor /
determinant form. -/
@[tmio T, powerlib_foundation] theorem isHurwitz_fin_four_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    LinearSystems.IsHurwitz A ↔
      A.trace < 0 ∧ principalMinorSum3Fin4 A < 0 ∧ 0 < A.det ∧
        principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det <
          A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A := by
  rw [isHurwitz_iff_of_det_characteristicMatrix_quartic (a3 := -A.trace)
    (a2 := principalMinorSum2Fin4 A) (a1 := -principalMinorSum3Fin4 A) (a0 := A.det) A
    (fun s => by rw [det_characteristicMatrix_fin_four]; push_cast; ring), neg_pos, neg_pos]
  have e1 : (-principalMinorSum3Fin4 A) ^ 2 + (-A.trace) ^ 2 * A.det =
      principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det := by ring
  have e2 : -A.trace * principalMinorSum2Fin4 A * -principalMinorSum3Fin4 A =
      A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A := by ring
  rw [e1, e2]

/-- A strict violation of a 4×4 Routh sign condition (`0 < tr A`, `m₂ < 0`, `0 < m₃`,
`det A < 0`, or a negative third Hurwitz determinant) gives an eigenvalue with positive real
part. -/
@[tmio T, powerlib_foundation] theorem exists_eigenvalue_re_pos_of_violation_fin_four
    (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : 0 < A.trace ∨ principalMinorSum2Fin4 A < 0 ∨ 0 < principalMinorSum3Fin4 A ∨ A.det < 0 ∨
      A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A <
        principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det) :
    ∃ (μ : ℂ) (v : Fin 4 → ℂ),
      v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 0 < μ.re := by
  refine exists_eigenvalue_re_pos_of_det_characteristicMatrix_quartic_violation
    (a3 := -A.trace) (a2 := principalMinorSum2Fin4 A) (a1 := -principalMinorSum3Fin4 A)
    (a0 := A.det) A (fun s => by rw [det_characteristicMatrix_fin_four]; push_cast; ring) ?_
  have e1 : (-principalMinorSum3Fin4 A) ^ 2 + (-A.trace) ^ 2 * A.det =
      principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det := by ring
  have e2 : -A.trace * principalMinorSum2Fin4 A * -principalMinorSum3Fin4 A =
      A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A := by ring
  rw [e1, e2, neg_lt_zero, neg_lt_zero]
  exact h

/-- Companion form of `s ^ 4 + a3 s ^ 3 + a2 s ^ 2 + a1 s + a0`. -/
@[tmio T, powerlib_foundation] theorem isHurwitz_companion_four_iff (a0 a1 a2 a3 : ℝ) :
    LinearSystems.IsHurwitz
        !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -a0, -a1, -a2, -a3] ↔
      0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1 := by
  refine isHurwitz_iff_of_det_characteristicMatrix_quartic _ fun s => ?_
  rw [det_characteristicMatrix_fin_four]
  simp [Matrix.trace, Fin.sum_univ_four, principalMinorSum2Fin4, principalMinorSum3Fin4,
    det_fin_four]

/-- The 4×4 Routh conditions on a matrix `J`: `tr J < 0`, `m₃(J) < 0`, `det J > 0` and
`m₃² + tr² det < tr m₂ m₃`. -/
def RouthFin4 (J : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  J.trace < 0 ∧ Criteria.principalMinorSum3Fin4 J < 0 ∧ 0 < J.det ∧
    Criteria.principalMinorSum3Fin4 J ^ 2 + J.trace ^ 2 * J.det <
      J.trace * Criteria.principalMinorSum2Fin4 J * Criteria.principalMinorSum3Fin4 J

/-- A strict violation of the 4×4 Routh conditions on a matrix `J`: `tr J > 0`, `m₂(J) < 0`,
`m₃(J) > 0`, `det J < 0` or `tr m₂ m₃ < m₃² + tr² det`; each places a characteristic root in the
open right half plane (`Criteria.exists_eigenvalue_re_pos_of_violation_fin_four`). -/
def RouthViolationFin4 (J : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 < J.trace ∨ Criteria.principalMinorSum2Fin4 J < 0 ∨ 0 < Criteria.principalMinorSum3Fin4 J ∨
    J.det < 0 ∨ J.trace * Criteria.principalMinorSum2Fin4 J * Criteria.principalMinorSum3Fin4 J <
      Criteria.principalMinorSum3Fin4 J ^ 2 + J.trace ^ 2 * J.det


/-- A 4×4 matrix whose characteristic determinant is the monic quartic with coefficients
`a3, a2, a1, a0` has `tr A = −a3`, `m₂(A) = a2`, `m₃(A) = −a1` and `det A = a0`: the two monic
quartics agree at `s = 0, 1, −1, 2` (`det_characteristicMatrix_fin_four`). -/
@[tmio T, powerlib_foundation] theorem coeffs_of_det_characteristicMatrix_quartic
    (A : Matrix (Fin 4) (Fin 4) ℝ) {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ)) :
    A.trace = -a3 ∧ principalMinorSum2Fin4 A = a2 ∧ principalMinorSum3Fin4 A = -a1 ∧
      A.det = a0 := by
  have h : ∀ s : ℝ, s ^ 4 - A.trace * s ^ 3 + principalMinorSum2Fin4 A * s ^ 2 -
      principalMinorSum3Fin4 A * s + A.det = s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 := by
    intro s
    have hs := hchar s
    rw [det_characteristicMatrix_fin_four] at hs
    exact_mod_cast hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  norm_num at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The 4×4 Routh conditions of a matrix are the quartic Routh conditions of its characteristic
polynomial (`coeffs_of_det_characteristicMatrix_quartic`). -/
@[tmio T, powerlib_foundation] theorem routhFin4_iff_of_det_characteristicMatrix_quartic
    (A : Matrix (Fin 4) (Fin 4) ℝ) {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ)) :
    RouthFin4 A ↔ 0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1 := by
  obtain ⟨ht, h2, h3, hd⟩ := coeffs_of_det_characteristicMatrix_quartic A hchar
  have e1 : (-a1) ^ 2 + (-a3) ^ 2 * a0 = a1 ^ 2 + a3 ^ 2 * a0 := by ring
  have e2 : -a3 * a2 * -a1 = a3 * a2 * a1 := by ring
  simp only [RouthFin4, ht, h2, h3, hd, neg_lt_zero, e1, e2]

/-- A strict violation of the 4×4 Routh conditions of a matrix is a strict violation of the
quartic Routh conditions of its characteristic polynomial: a negative coefficient or a negative
third Hurwitz determinant (`coeffs_of_det_characteristicMatrix_quartic`). -/
@[tmio T, powerlib_foundation] theorem routhViolationFin4_iff_of_det_characteristicMatrix_quartic
    (A : Matrix (Fin 4) (Fin 4) ℝ) {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ)) :
    RouthViolationFin4 A ↔
      a3 < 0 ∨ a2 < 0 ∨ a1 < 0 ∨ a0 < 0 ∨ a3 * a2 * a1 < a1 ^ 2 + a3 ^ 2 * a0 := by
  obtain ⟨ht, h2, h3, hd⟩ := coeffs_of_det_characteristicMatrix_quartic A hchar
  have e1 : (-a1) ^ 2 + (-a3) ^ 2 * a0 = a1 ^ 2 + a3 ^ 2 * a0 := by ring
  have e2 : -a3 * a2 * -a1 = a3 * a2 * a1 := by ring
  simp only [RouthViolationFin4, ht, h2, h3, hd, neg_pos, e1, e2]

end FinFour

/-! ## Semantic corollaries (linearization and linear fields)

These are generic semantic implications about an arbitrary caller-supplied field: foundation
results (Rules §3), not model-specific engineering conclusions. A model family that uses them
publishes its conclusions as connection statements (see
`theorem/GridTiedConverter/PLL/PIPLLFamily.lean`). -/

section Semantic

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- Linearization at an equilibrium of a `C¹` field on `ℝⁿ` whose Jacobian has a quartic
characteristic polynomial satisfying the Routh conditions: local exponential stability. -/
@[tmio T, powerlib_foundation] theorem locallyExponentiallyStable_of_jacobian_quartic
    {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hf : ContDiff ℝ 1 f) (heq : f x_eq = 0)
    (hJac : fderiv ℝ f x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
    {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ))
    (h3 : 0 < a3) (h1 : 0 < a1) (h0 : 0 < a0) (hg : a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1) :
    LocallyExponentiallyStable f x_eq :=
  hurwitz_linearization_locally_exponentially_stable A hf heq hJac
    ((isHurwitz_iff_of_det_characteristicMatrix_quartic A hchar).2 ⟨h3, h1, h0, hg⟩)

/-- Linearization at an equilibrium of a `C¹` field on `ℝ⁴`: a Jacobian satisfying the 4×4
Routh conditions gives local exponential stability. -/
@[tmio T, powerlib_foundation] theorem locallyExponentiallyStable_of_jacobian_fin_four
    {f : ℝ⁴ → ℝ⁴} {x_eq : ℝ⁴}
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hf : ContDiff ℝ 1 f) (heq : f x_eq = 0)
    (hJac : fderiv ℝ f x_eq = Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A)
    (htr : A.trace < 0) (hm3 : principalMinorSum3Fin4 A < 0) (hdet : 0 < A.det)
    (hg : principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det <
      A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A) :
    LocallyExponentiallyStable f x_eq :=
  hurwitz_linearization_locally_exponentially_stable A hf heq hJac
    ((isHurwitz_fin_four_iff A).2 ⟨htr, hm3, hdet, hg⟩)

/-- Linearization at an equilibrium of a `C¹` field on `ℝⁿ` whose Jacobian has a quartic
characteristic polynomial with a strict Routh sign violation (a negative coefficient or a
negative third Hurwitz determinant): instability. -/
@[tmio T, powerlib_foundation] theorem unstable_of_jacobian_quartic_violation
    {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hf : ContDiff ℝ 1 f) (heq : f x_eq = 0)
    (hJac : fderiv ℝ f x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
    {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ))
    (h : a3 < 0 ∨ a2 < 0 ∨ a1 < 0 ∨ a0 < 0 ∨ a3 * a2 * a1 < a1 ^ 2 + a3 ^ 2 * a0) :
    Unstable f x_eq :=
  unstable_of_exists_complex_eigenvalue_re_pos A hf heq hJac
    (exists_eigenvalue_re_pos_of_det_characteristicMatrix_quartic_violation A hchar h)

/-- Continuous-time linear field `x' = A (x - e)` whose state matrix has a quartic
characteristic polynomial: every attractive sentence of the Flow semantics (in particular global
exponential stability) holds at `e` iff the Routh conditions hold. -/
@[tmio T, powerlib_foundation] theorem holds_affine_iff_of_det_characteristicMatrix_quartic
    (A : Matrix (Fin n) (Fin n) ℝ) (e : ℝⁿ) {P : Flow.Property} (hP : P.Attractive)
    {a3 a2 a1 a0 : ℝ}
    (hchar : ∀ s : ℂ, (Linear.characteristicMatrix A s).det =
      s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ)) :
    P.holds (LinearSystems.affineLinearVectorField A e) e ↔
      0 < a3 ∧ 0 < a1 ∧ 0 < a0 ∧ a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1 :=
  (Linear.holds_iff_isHurwitz e hP).trans
    (isHurwitz_iff_of_det_characteristicMatrix_quartic A hchar)

/-- Linearization at an equilibrium of a `C¹` field on `ℝ⁴`: a Jacobian with a strict 4×4
Routh sign violation gives instability. -/
@[tmio T, powerlib_foundation] theorem unstable_of_jacobian_violation_fin_four
    {f : ℝ⁴ → ℝ⁴} {x_eq : ℝ⁴}
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hf : ContDiff ℝ 1 f) (heq : f x_eq = 0)
    (hJac : fderiv ℝ f x_eq = Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A)
    (h : 0 < A.trace ∨ principalMinorSum2Fin4 A < 0 ∨ 0 < principalMinorSum3Fin4 A ∨ A.det < 0 ∨
      A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A <
        principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det) :
    Unstable f x_eq :=
  unstable_of_exists_complex_eigenvalue_re_pos A hf heq hJac
    (exists_eigenvalue_re_pos_of_violation_fin_four A h)

/-- Four-state continuous-time linear field `x' = A (x - e)`: every attractive sentence of the
Flow semantics (in particular global exponential stability) holds at `e` iff the 4×4 Routh
conditions hold. -/
@[tmio T, powerlib_foundation] theorem holds_affine_fin_four_iff (A : Matrix (Fin 4) (Fin 4) ℝ)
    (e : ℝ⁴) {P : Flow.Property} (hP : P.Attractive) :
    P.holds (LinearSystems.affineLinearVectorField A e) e ↔
      A.trace < 0 ∧ principalMinorSum3Fin4 A < 0 ∧ 0 < A.det ∧
        principalMinorSum3Fin4 A ^ 2 + A.trace ^ 2 * A.det <
          A.trace * principalMinorSum2Fin4 A * principalMinorSum3Fin4 A :=
  (Linear.holds_iff_isHurwitz e hP).trans (isHurwitz_fin_four_iff A)

end Semantic

end powerlib.Criteria
