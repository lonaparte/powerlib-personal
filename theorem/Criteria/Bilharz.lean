import theorem.Criteria.BilharzBase

/-! # The Bilharz determinants: the monic complex quintic

The Bilharz criterion for monic complex quintics, by the complex Routh step
(`Criteria.hurwitz_iff_routhStepC`) down to the monic quartic of
`theorem/Criteria/BilharzQuartic.lean`: every root of `s⁵ + a₄ s⁴ + ⋯ + a₀` has negative real part
iff `Δ₂ = Re a₄`, `Δ₄`, …, `Δ₁₀` (`quinticBilharz2` … `quinticBilharz10`) are positive. This
module is the public entry of the Bilharz criteria (cubic, quartic, quintic) and imports them all.

Source: H. Bilharz, *Z. Angew. Math. Mech.* 24 (1944) 77–82; E. Frank, *Bull. Amer. Math. Soc.*
52 (1946) 144–157; M. Marden, *Geometry of Polynomials* (1966), §40; the determinant polynomials
and the method are in the header of `theorem/Criteria/BilharzPolynomial.lean`.

Results
* `complexQuintic_roots_re_neg_iff` — every root of the monic complex quintic has negative real
  part iff `Δ₂ = Re a₄`, `Δ₄`, `Δ₆`, `Δ₈`, `Δ₁₀` are positive.
* Re-exported: `complexCubicHom_roots_re_neg_iff`, `complexQuartic_roots_re_neg_iff`,
  `complexQuarticHom_roots_re_neg_iff`.

Scope.
* Static algebra of complex polynomials of degree 3 and 4 (nonzero complex leading coefficient)
  and 5 (monic); no model family. Model families read the criteria through their characteristic
  polynomials (`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerRouth.lean`).
-/

noncomputable section
namespace powerlib.Criteria
open Polynomial
open scoped ComplexConjugate

section Identities

open BilharzPoly

@[tmio T, powerlib_foundation] private theorem quintic_step4 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic2 (x4 * x4) (x4 * y4 - y3) (x4 * x3 - x2) (x4 * y3) (x4 * x2) (x4 * y2 - y1)
      (x4 * x1 - x0) (x4 * y1) (x4 * x0) (x4 * y0) =
      x4 ^ 1 * quintic4 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic2, BilharzPoly.quintic4]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quintic_step6 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic4 (x4 * x4) (x4 * y4 - y3) (x4 * x3 - x2) (x4 * y3) (x4 * x2) (x4 * y2 - y1)
      (x4 * x1 - x0) (x4 * y1) (x4 * x0) (x4 * y0) =
      x4 ^ 3 * quintic6 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic4, BilharzPoly.quintic6]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quintic_step8 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic6 (x4 * x4) (x4 * y4 - y3) (x4 * x3 - x2) (x4 * y3) (x4 * x2) (x4 * y2 - y1)
      (x4 * x1 - x0) (x4 * y1) (x4 * x0) (x4 * y0) =
      x4 ^ 5 * quintic8 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic6_0, BilharzPoly.quartic6_1, BilharzPoly.quartic6,
    BilharzPoly.quintic8_0, BilharzPoly.quintic8_1, BilharzPoly.quintic8_2, BilharzPoly.quintic8_3,
    BilharzPoly.quintic8_4, BilharzPoly.quintic8]
  poly_rfl

@[tmio T, powerlib_foundation] private theorem quintic_step10 (x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ) :
    quartic8 (x4 * x4) (x4 * y4 - y3) (x4 * x3 - x2) (x4 * y3) (x4 * x2) (x4 * y2 - y1)
      (x4 * x1 - x0) (x4 * y1) (x4 * x0) (x4 * y0) =
      x4 ^ 7 * quintic10 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 := by
  simp only [BilharzPoly.quartic8_0, BilharzPoly.quartic8_1, BilharzPoly.quartic8_2,
    BilharzPoly.quartic8_3, BilharzPoly.quartic8_4, BilharzPoly.quartic8_5, BilharzPoly.quartic8,
    BilharzPoly.quintic10_0, BilharzPoly.quintic10_1, BilharzPoly.quintic10_2,
    BilharzPoly.quintic10_3, BilharzPoly.quintic10_4, BilharzPoly.quintic10_5,
    BilharzPoly.quintic10_6, BilharzPoly.quintic10_7, BilharzPoly.quintic10_8,
    BilharzPoly.quintic10_9, BilharzPoly.quintic10_10, BilharzPoly.quintic10_11,
    BilharzPoly.quintic10_12, BilharzPoly.quintic10_13, BilharzPoly.quintic10]
  poly_rfl

end Identities

section Quintic

open BilharzPoly

/-- The monic complex quintic `X⁵ + a₄ X⁴ + a₃ X³ + a₂ X² + a₁ X + a₀`. -/
private def quinticC (a4 a3 a2 a1 a0 : ℂ) : ℂ[X] :=
  X ^ 5 + C a4 * X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0

@[tmio T, powerlib_foundation] private theorem quinticC_natDegree (a4 a3 a2 a1 a0 : ℂ) :
    (quinticC a4 a3 a2 a1 a0).natDegree = 5 := by
  unfold quinticC; compute_degree!

@[tmio T, powerlib_foundation] private theorem quinticC_monic (a4 a3 a2 a1 a0 : ℂ) :
    (quinticC a4 a3 a2 a1 a0).Monic := by
  unfold quinticC; monicity!

@[tmio T, powerlib_foundation] private theorem quinticC_nextCoeff (a4 a3 a2 a1 a0 : ℂ) :
    (quinticC a4 a3 a2 a1 a0).nextCoeff = a4 := by
  rw [nextCoeff_of_natDegree_pos (by rw [quinticC_natDegree]; norm_num), quinticC_natDegree]
  simp [quinticC, coeff_X_pow]

@[tmio T, powerlib_foundation] private theorem quinticC_eval (a4 a3 a2 a1 a0 s : ℂ) :
    (quinticC a4 a3 a2 a1 a0).eval s =
      s ^ 5 + a4 * s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 := by
  simp [quinticC]

/-- The Bilharz step of the quintic, multiplied by `x₄ = Re a₄`: the quartic with coefficients
`x₄ a₄ − j Im a₃`, `x₄ a₃ − Re a₂`, `x₄ a₂ − j Im a₁`, `x₄ a₁ − Re a₀`, `x₄ a₀`. -/
@[tmio T, powerlib_foundation] private theorem eval_routhStepC_quinticC {a4 a3 a2 a1 a0 : ℂ}
    (hx : a4.re ≠ 0) (s : ℂ) :
    (routhStepC (quinticC a4 a3 a2 a1 a0)).eval s * a4.re =
      ⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩ * s ^ 4
        + ⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ * s ^ 3
        + ⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩ * s ^ 2
        + ⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ * s + ⟨a4.re * a0.re, a4.re * a0.im⟩ := by
  have k4 : (⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩ : ℂ) = a4.re * a4 - a3.im * Complex.I := by
    apply Complex.ext <;> simp
  have k3 : (⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ : ℂ) = a4.re * a3 - a2.re := by
    apply Complex.ext <;> simp
  have k2 : (⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩ : ℂ) = a4.re * a2 - a1.im * Complex.I := by
    apply Complex.ext <;> simp
  have k1 : (⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ : ℂ) = a4.re * a1 - a0.re := by
    apply Complex.ext <;> simp
  have k0 : (⟨a4.re * a0.re, a4.re * a0.im⟩ : ℂ) = a4.re * a0 := by
    apply Complex.ext <;> simp
  rw [k4, k3, k2, k1, k0, eval_routhStepC, quinticC_natDegree,
    (quinticC_monic a4 a3 a2 a1 a0).leadingCoeff, quinticC_nextCoeff, quinticC_eval,
    quinticC_eval]
  simp only [map_add, map_mul, map_pow, map_neg, Complex.conj_conj, Complex.one_re]
  have e4 : conj a4 = 2 * (a4.re : ℂ) - a4 := by
    have := Complex.add_conj a4; push_cast at this; linear_combination this
  have e3 : conj a3 = a3 - 2 * (a3.im : ℂ) * Complex.I := by
    have := Complex.sub_conj a3; push_cast at this; linear_combination -this
  have e2 : conj a2 = 2 * (a2.re : ℂ) - a2 := by
    have := Complex.add_conj a2; push_cast at this; linear_combination this
  have e1 : conj a1 = a1 - 2 * (a1.im : ℂ) * Complex.I := by
    have := Complex.sub_conj a1; push_cast at this; linear_combination -this
  have e0 : conj a0 = 2 * (a0.re : ℂ) - a0 := by
    have := Complex.add_conj a0; push_cast at this; linear_combination this
  have hx' : (a4.re : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [e4, e3, e2, e1, e0]
  push_cast
  field_simp
  ring

/-- **Bilharz for the monic complex quintic.** Every root of
`s⁵ + a₄ s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` has negative real part iff its Bilharz determinants
`Δ₂ = Re a₄`, `Δ₄`, `Δ₆`, `Δ₈`, `Δ₁₀` are positive. -/
@[tmio T, powerlib_foundation] theorem complexQuintic_roots_re_neg_iff (a4 a3 a2 a1 a0 : ℂ) :
    (∀ s : ℂ, s ^ 5 + a4 * s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 = 0 → s.re < 0) ↔
      0 < quinticBilharz2 a4 a3 a2 a1 a0 ∧ 0 < quinticBilharz4 a4 a3 a2 a1 a0 ∧
        0 < quinticBilharz6 a4 a3 a2 a1 a0 ∧ 0 < quinticBilharz8 a4 a3 a2 a1 a0 ∧
        0 < quinticBilharz10 a4 a3 a2 a1 a0 := by
  have hstep := hurwitz_iff_routhStepC (f := quinticC a4 a3 a2 a1 a0)
    (by rw [quinticC_natDegree]; norm_num) one_pos
    (by rw [(quinticC_monic a4 a3 a2 a1 a0).leadingCoeff, Complex.ofReal_one])
  simp only [quinticC_eval, quinticC_nextCoeff] at hstep
  have h2 : quinticBilharz2 a4 a3 a2 a1 a0 = a4.re := by
    simp only [quinticBilharz2, quintic2]
  rw [hstep, h2]
  refine and_congr_right fun hx => ?_
  have hG : (⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.zero_re] at this
    nlinarith
  have hroots : (∀ s, (routhStepC (quinticC a4 a3 a2 a1 a0)).eval s = 0 → s.re < 0) ↔
      ∀ s : ℂ, ⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩ * s ^ 4 +
        ⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ * s ^ 3 +
        ⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩ * s ^ 2 +
        ⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ * s + ⟨a4.re * a0.re, a4.re * a0.im⟩ = 0 →
          s.re < 0 := by
    refine forall_congr' fun s => imp_congr_left ?_
    rw [← eval_routhStepC_quinticC hx.ne' s]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hx.ne')
  rw [hroots, complexQuarticHom_roots_re_neg_iff hG]
  have i4 : quarticBilharz2 ⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩
      ⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ ⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩
      ⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ ⟨a4.re * a0.re, a4.re * a0.im⟩ =
        a4.re ^ 1 * quinticBilharz4 a4 a3 a2 a1 a0 :=
    quintic_step4 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  have i6 : quarticBilharz4 ⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩
      ⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ ⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩
      ⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ ⟨a4.re * a0.re, a4.re * a0.im⟩ =
        a4.re ^ 3 * quinticBilharz6 a4 a3 a2 a1 a0 :=
    quintic_step6 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  have i8 : quarticBilharz6 ⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩
      ⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ ⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩
      ⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ ⟨a4.re * a0.re, a4.re * a0.im⟩ =
        a4.re ^ 5 * quinticBilharz8 a4 a3 a2 a1 a0 :=
    quintic_step8 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  have i10 : quarticBilharz8 ⟨a4.re * a4.re, a4.re * a4.im - a3.im⟩
      ⟨a4.re * a3.re - a2.re, a4.re * a3.im⟩ ⟨a4.re * a2.re, a4.re * a2.im - a1.im⟩
      ⟨a4.re * a1.re - a0.re, a4.re * a1.im⟩ ⟨a4.re * a0.re, a4.re * a0.im⟩ =
        a4.re ^ 7 * quinticBilharz10 a4 a3 a2 a1 a0 :=
    quintic_step10 a4.re a4.im a3.re a3.im a2.re a2.im a1.re a1.im a0.re a0.im
  rw [i4, i6, i8, i10, mul_pos_iff_of_pos_left (pow_pos hx 1),
    mul_pos_iff_of_pos_left (pow_pos hx 3), mul_pos_iff_of_pos_left (pow_pos hx 5),
    mul_pos_iff_of_pos_left (pow_pos hx 7)]

end Quintic

end powerlib.Criteria
