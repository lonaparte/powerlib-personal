import theorem.Criteria.BilharzCubic
import theorem.Dynamics.PolyIdentity

/-! # The Bilharz determinants: the complex quartic

The Bilharz criterion for complex quartics: the monic quartic by the complex Routh step
(`Criteria.hurwitz_iff_routhStepC`) down to the cubic of `theorem/Criteria/BilharzCubic.lean`,
then any nonzero complex leading coefficient by scaling.

Source: proof split of the Bilharz criteria; the determinant polynomials, the literature (Bilharz
1944; Frank 1946; Marden, §40) and the method are in the header of
`theorem/Criteria/BilharzPolynomial.lean`.

Results
* `complexQuartic_roots_re_neg_iff` — every root of `s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` has negative
  real part iff `Δ₂ = Re a₃`, `Δ₄`, `Δ₆`, `Δ₈` are positive.
* `complexQuarticHom_roots_re_neg_iff` — the same for `c s⁴ + ⋯ + a₀`, `c ≠ 0`, with the
  determinants `Δ₂, Δ₄, Δ₆, Δ₈` of the non-monic quartic.

Scope.
* Static algebra of complex quartics; no model family.
-/

noncomputable section
namespace powerlib.Criteria
open Polynomial
open scoped ComplexConjugate

section Identities

open BilharzPoly

@[tmio T, powerlib_foundation] private theorem quartic_scale2 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic2 cr ci (cr * x3 - ci * y3) (cr * y3 + ci * x3) (cr * x2 - ci * y2) (cr * y2 + ci * x2)
      (cr * x1 - ci * y1) (cr * y1 + ci * x1) (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 1 * quartic2 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic2]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quartic_scale4 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic4 cr ci (cr * x3 - ci * y3) (cr * y3 + ci * x3) (cr * x2 - ci * y2) (cr * y2 + ci * x2)
      (cr * x1 - ci * y1) (cr * y1 + ci * x1) (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 2 * quartic4 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic4]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quartic_scale6 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic6 cr ci (cr * x3 - ci * y3) (cr * y3 + ci * x3) (cr * x2 - ci * y2) (cr * y2 + ci * x2)
      (cr * x1 - ci * y1) (cr * y1 + ci * x1) (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 3 * quartic6 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic6_0, BilharzPoly.quartic6_1, BilharzPoly.quartic6]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quartic_scale8 (cr ci x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic8 cr ci (cr * x3 - ci * y3) (cr * y3 + ci * x3) (cr * x2 - ci * y2) (cr * y2 + ci * x2)
      (cr * x1 - ci * y1) (cr * y1 + ci * x1) (cr * x0 - ci * y0) (cr * y0 + ci * x0) =
      (cr * cr + ci * ci) ^ 4 * quartic8 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic8_0, BilharzPoly.quartic8_1, BilharzPoly.quartic8_2,
    BilharzPoly.quartic8_3, BilharzPoly.quartic8_4, BilharzPoly.quartic8_5, BilharzPoly.quartic8]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quartic_step4 (x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    cubic2 (x3 * x3) (x3 * y3 - y2) (x3 * x2 - x1) (x3 * y2) (x3 * x1) (x3 * y1 - y0) (x3 * x0)
      (x3 * y0) =
      x3 ^ 1 * quartic4 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.cubic2, BilharzPoly.quartic4]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quartic_step6 (x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    cubic4 (x3 * x3) (x3 * y3 - y2) (x3 * x2 - x1) (x3 * y2) (x3 * x1) (x3 * y1 - y0) (x3 * x0)
      (x3 * y0) =
      x3 ^ 3 * quartic6 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.cubic4, BilharzPoly.quartic6_0, BilharzPoly.quartic6_1,
    BilharzPoly.quartic6]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quartic_step8 (x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    cubic6 (x3 * x3) (x3 * y3 - y2) (x3 * x2 - x1) (x3 * y2) (x3 * x1) (x3 * y1 - y0) (x3 * x0)
      (x3 * y0) =
      x3 ^ 5 * quartic8 1 0 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.cubic6, BilharzPoly.quartic8_0, BilharzPoly.quartic8_1,
    BilharzPoly.quartic8_2, BilharzPoly.quartic8_3, BilharzPoly.quartic8_4, BilharzPoly.quartic8_5,
    BilharzPoly.quartic8]
  poly_rfl

end Identities

/-! ## The complex quartic -/

section Quartic

open BilharzPoly

/-- The monic complex quartic `X⁴ + a₃ X³ + a₂ X² + a₁ X + a₀`. -/
private def quarticC (a3 a2 a1 a0 : ℂ) : ℂ[X] :=
  X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0

@[tmio T, powerlib_foundation] private theorem quarticC_natDegree (a3 a2 a1 a0 : ℂ) :
    (quarticC a3 a2 a1 a0).natDegree = 4 := by
  unfold quarticC; compute_degree!

@[tmio T, powerlib_foundation] private theorem quarticC_monic (a3 a2 a1 a0 : ℂ) :
    (quarticC a3 a2 a1 a0).Monic := by
  unfold quarticC; monicity!

@[tmio T, powerlib_foundation] private theorem quarticC_nextCoeff (a3 a2 a1 a0 : ℂ) :
    (quarticC a3 a2 a1 a0).nextCoeff = a3 := by
  rw [nextCoeff_of_natDegree_pos (by rw [quarticC_natDegree]; norm_num), quarticC_natDegree]
  simp [quarticC, coeff_X_pow]

@[tmio T, powerlib_foundation] private theorem quarticC_eval (a3 a2 a1 a0 s : ℂ) :
    (quarticC a3 a2 a1 a0).eval s = s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 := by
  simp [quarticC]

/-- The Bilharz step of the quartic, multiplied by `x₃ = Re a₃`: the cubic with coefficients
`x₃ a₃ − j Im a₂`, `x₃ a₂ − Re a₁`, `x₃ a₁ − j Im a₀`, `x₃ a₀`. -/
@[tmio T, powerlib_foundation] private theorem eval_routhStepC_quarticC {a3 a2 a1 a0 : ℂ}
    (hx : a3.re ≠ 0) (s : ℂ) :
    (routhStepC (quarticC a3 a2 a1 a0)).eval s * a3.re =
      ⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩ * s ^ 3
        + ⟨a3.re * a2.re - a1.re, a3.re * a2.im⟩ * s ^ 2
        + ⟨a3.re * a1.re, a3.re * a1.im - a0.im⟩ * s + ⟨a3.re * a0.re, a3.re * a0.im⟩ := by
  have k3 : (⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩ : ℂ) = a3.re * a3 - a2.im * Complex.I := by
    apply Complex.ext <;> simp
  have k2 : (⟨a3.re * a2.re - a1.re, a3.re * a2.im⟩ : ℂ) = a3.re * a2 - a1.re := by
    apply Complex.ext <;> simp
  have k1 : (⟨a3.re * a1.re, a3.re * a1.im - a0.im⟩ : ℂ) = a3.re * a1 - a0.im * Complex.I := by
    apply Complex.ext <;> simp
  have k0 : (⟨a3.re * a0.re, a3.re * a0.im⟩ : ℂ) = a3.re * a0 := by
    apply Complex.ext <;> simp
  rw [k3, k2, k1, k0, eval_routhStepC, quarticC_natDegree,
    (quarticC_monic a3 a2 a1 a0).leadingCoeff, quarticC_nextCoeff, quarticC_eval, quarticC_eval]
  simp only [map_add, map_mul, map_pow, map_neg, Complex.conj_conj, Complex.one_re]
  have e3 : conj a3 = 2 * (a3.re : ℂ) - a3 := by
    have := Complex.add_conj a3; push_cast at this; linear_combination this
  have e2 : conj a2 = a2 - 2 * (a2.im : ℂ) * Complex.I := by
    have := Complex.sub_conj a2; push_cast at this; linear_combination -this
  have e1 : conj a1 = 2 * (a1.re : ℂ) - a1 := by
    have := Complex.add_conj a1; push_cast at this; linear_combination this
  have e0 : conj a0 = a0 - 2 * (a0.im : ℂ) * Complex.I := by
    have := Complex.sub_conj a0; push_cast at this; linear_combination -this
  have hx' : (a3.re : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [e3, e2, e1, e0]
  push_cast
  field_simp
  ring

/-- **Bilharz for the monic complex quartic.** Every root of `s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` has
negative real part iff its Bilharz determinants `Δ₂ = Re a₃`, `Δ₄`, `Δ₆`, `Δ₈` are positive. -/
@[tmio T, powerlib_foundation] theorem complexQuartic_roots_re_neg_iff (a3 a2 a1 a0 : ℂ) :
    (∀ s : ℂ, s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 = 0 → s.re < 0) ↔
      0 < quarticBilharz2 1 a3 a2 a1 a0 ∧ 0 < quarticBilharz4 1 a3 a2 a1 a0 ∧
        0 < quarticBilharz6 1 a3 a2 a1 a0 ∧ 0 < quarticBilharz8 1 a3 a2 a1 a0 := by
  have hstep := hurwitz_iff_routhStepC (f := quarticC a3 a2 a1 a0)
    (by rw [quarticC_natDegree]; norm_num) one_pos
    (by rw [(quarticC_monic a3 a2 a1 a0).leadingCoeff, Complex.ofReal_one])
  simp only [quarticC_eval, quarticC_nextCoeff] at hstep
  have h2 : quarticBilharz2 1 a3 a2 a1 a0 = a3.re := by
    simp only [quarticBilharz2, quartic2, Complex.one_re, Complex.one_im]; poly_rfl
  rw [hstep, h2]
  refine and_congr_right fun hx => ?_
  have hG : (⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.zero_re] at this
    nlinarith
  have hroots : (∀ s, (routhStepC (quarticC a3 a2 a1 a0)).eval s = 0 → s.re < 0) ↔
      ∀ s : ℂ, ⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩ * s ^ 3 +
        ⟨a3.re * a2.re - a1.re, a3.re * a2.im⟩ * s ^ 2 +
        ⟨a3.re * a1.re, a3.re * a1.im - a0.im⟩ * s + ⟨a3.re * a0.re, a3.re * a0.im⟩ = 0 →
          s.re < 0 := by
    refine forall_congr' fun s => imp_congr_left ?_
    rw [← eval_routhStepC_quarticC hx.ne' s]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hx.ne')
  rw [hroots, complexCubicHom_roots_re_neg_iff hG]
  have i4 : cubicBilharz2 ⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩
      ⟨a3.re * a2.re - a1.re, a3.re * a2.im⟩ ⟨a3.re * a1.re, a3.re * a1.im - a0.im⟩
      ⟨a3.re * a0.re, a3.re * a0.im⟩ = a3.re ^ 1 * quarticBilharz4 1 a3 a2 a1 a0 :=
    quartic_step4 a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  have i6 : cubicBilharz4 ⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩
      ⟨a3.re * a2.re - a1.re, a3.re * a2.im⟩ ⟨a3.re * a1.re, a3.re * a1.im - a0.im⟩
      ⟨a3.re * a0.re, a3.re * a0.im⟩ = a3.re ^ 3 * quarticBilharz6 1 a3 a2 a1 a0 :=
    quartic_step6 a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  have i8 : cubicBilharz6 ⟨a3.re * a3.re, a3.re * a3.im - a2.im⟩
      ⟨a3.re * a2.re - a1.re, a3.re * a2.im⟩ ⟨a3.re * a1.re, a3.re * a1.im - a0.im⟩
      ⟨a3.re * a0.re, a3.re * a0.im⟩ = a3.re ^ 5 * quarticBilharz8 1 a3 a2 a1 a0 :=
    quartic_step8 a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  rw [i4, i6, i8, mul_pos_iff_of_pos_left (pow_pos hx 1), mul_pos_iff_of_pos_left (pow_pos hx 3),
    mul_pos_iff_of_pos_left (pow_pos hx 5)]

/-- The determinants of `c h` for a monic quartic `h`: `|c|^{2k}` times those of `h`. -/
@[tmio T, powerlib_foundation] private theorem quarticBilharz_mul (c h3 h2 h1 h0 : ℂ) :
    quarticBilharz2 c (c * h3) (c * h2) (c * h1) (c * h0) =
        Complex.normSq c * quarticBilharz2 1 h3 h2 h1 h0 ∧
      quarticBilharz4 c (c * h3) (c * h2) (c * h1) (c * h0) =
        Complex.normSq c ^ 2 * quarticBilharz4 1 h3 h2 h1 h0 ∧
      quarticBilharz6 c (c * h3) (c * h2) (c * h1) (c * h0) =
        Complex.normSq c ^ 3 * quarticBilharz6 1 h3 h2 h1 h0 ∧
      quarticBilharz8 c (c * h3) (c * h2) (c * h1) (c * h0) =
        Complex.normSq c ^ 4 * quarticBilharz8 1 h3 h2 h1 h0 := by
  simp only [quarticBilharz2, quarticBilharz4, quarticBilharz6, quarticBilharz8, Complex.mul_re,
    Complex.mul_im, Complex.normSq_apply, Complex.one_re, Complex.one_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quartic_scale2, pow_one]
  · rw [quartic_scale4]
  · rw [quartic_scale6]
  · rw [quartic_scale8]

/-- **Bilharz for the complex quartic with a complex leading coefficient.** For `c ≠ 0`, every
root of `c s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` has negative real part iff its Bilharz determinants
`Δ₂, Δ₄, Δ₆, Δ₈` are positive. -/
@[tmio T, powerlib_foundation] theorem complexQuarticHom_roots_re_neg_iff {c : ℂ} (hc : c ≠ 0)
    (a3 a2 a1 a0 : ℂ) :
    (∀ s : ℂ, c * s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 = 0 → s.re < 0) ↔
      0 < quarticBilharz2 c a3 a2 a1 a0 ∧ 0 < quarticBilharz4 c a3 a2 a1 a0 ∧
        0 < quarticBilharz6 c a3 a2 a1 a0 ∧ 0 < quarticBilharz8 c a3 a2 a1 a0 := by
  have hN : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
  have e : ∀ a : ℂ, c * (a / c) = a := fun a => by field_simp
  have hroots : (∀ s : ℂ, c * s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 = 0 → s.re < 0) ↔
      ∀ s : ℂ, s ^ 4 + a3 / c * s ^ 3 + a2 / c * s ^ 2 + a1 / c * s + a0 / c = 0 → s.re < 0 := by
    refine forall_congr' fun s => imp_congr_left ?_
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; field_simp at h; linear_combination h
  obtain ⟨m2, m4, m6, m8⟩ := quarticBilharz_mul c (a3 / c) (a2 / c) (a1 / c) (a0 / c)
  rw [e, e, e, e] at m2 m4 m6 m8
  rw [hroots, complexQuartic_roots_re_neg_iff, m2, m4, m6, m8, mul_pos_iff_of_pos_left hN,
    mul_pos_iff_of_pos_left (pow_pos hN 2), mul_pos_iff_of_pos_left (pow_pos hN 3),
    mul_pos_iff_of_pos_left (pow_pos hN 4)]

end Quartic

end powerlib.Criteria
