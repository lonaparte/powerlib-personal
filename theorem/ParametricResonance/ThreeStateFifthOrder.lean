import theorem.ParametricResonance.AllOrdersIdentification
import theorem.ParametricResonance.ThreeStateFourthOrder

/-! # The same-row three-state core at fourth and fifth order

`ThreeStateThirdOrder.sr_third_order` decides the same-row core `BlockAveraging.fullN 0 0 2ν [l]
(srA a ρ) (srB s b ρ) 0 ε` (the critical pair with damping `s`, the pump `a` in one equation, the
stable mode `l < 0` coupled through `b`, `ρ`) on its first-order boundary `a² = 16s²` by the sign
of `thirdK = s³(7s(l² + 9ν²) − 24bρν²)/(16ν²(l² + 9ν²))`, and leaves the doubly degenerate set
`7s(l² + 9ν²) = 24bρν²` open. This file evaluates the harmonic recursion of
`BlockAllOrdersHarmonic` for this core to fifth order and decides the doubly degenerate set.

* The recursion in closed form (private): `c₁ … c₄` at the harmonics `|m| ≤ 5`, and `a₁ … a₅`,
  `b₁ … b₅` as polynomials in `a, s, b, ρ`, the critical unit `(jν)⁻¹` and the resolvents
  `(jmν − l)⁻¹` (`BlockAllOrdersHarmonic.cS_succ`, each step an identity modulo `j² = −1`); their
  real and imaginary parts; the decisive quantities `harmK 0 … harmK 4` of
  `AllOrdersIdentification.harmK` as rational functions of `(a, s, b, ρ, l, ν)`.
* `sr_harmK3`: on the first-order boundary `a² = 16s²`, the fourth-order quantity is a multiple
  of the third-order one, `harmK 3 = −4bρl(l² + 5ν²)/((l² + ν²)(l² + 9ν²)) · thirdK`, i.e.
  `harmK 3 = −bρl s³(l² + 5ν²)(7s(l² + 9ν²) − 24bρν²)/(4ν²(l² + ν²)(l² + 9ν²)²)`: it vanishes with
  `thirdK`.
* `sr_harmK4`: on the doubly degenerate set, `harmK 4 = −5s⁶(5l² + 13ν²)/(2304ν⁴(l² + 25ν²)) < 0`
  (the stable mode enters through the resolvent at the fifth harmonic `5ν`).
* `sr_fifth_order`: on the doubly degenerate set (`s > 0`, `l < 0`) the coefficients of the
  critical exponent are `κ₀ = κ₁ = κ₂ = κ₃ = 0` and `κ₄ = T harmK 4/(2 Re a₁) =
  5π s⁵(5l² + 13ν²)/(4608ν⁵(l² + 25ν²)) > 0` (`T = π/ν`, `Re a₁ = −s`,
  `AllOrdersIdentification.frameKappa_harmonic`), and the core is Floquet unstable for all small
  `ε > 0` (`AllOrdersIdentification.core_all_orders_harmonic`): the doubly degenerate set is
  never stable.

Scope.
* Generic mathematics: the same-row core of `ThreeStateThirdOrder` (`Fin 2 ⊕ Fin 1`, one real
  stable mode), `ν > 0`; the boundary identities need `ν ≠ 0` only, the verdict `s > 0`, `l < 0`;
  statements for all sufficiently small `ε > 0`.
* The intermediate coefficients are private; they are the harmonic recursion evaluated for the
  data (checked by computer algebra outside the library, proved here by `linear_combination`
  modulo `j² = −1`, `ring` and `field_simp`).
* Generic mathematics; no model family. The machine instance is
  `theorem/PowerSystem/Synchronous/FluxDecayDoublyDegenerate.lean`.

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (Model
boundary: "the sign of the first nonvanishing `κₖ` at the doubly degenerate points (no closed
form of `κ₃` or beyond)"); `AllOrdersIdentification.harmK_eq`,
`AllOrdersIdentification.frameKappa_harmonic`, `AllOrdersIdentification.core_all_orders_harmonic`,
`BlockAllOrdersHarmonic.cS_succ`, `BlockAllOrdersHarmonic.cS_eq_zero`,
`ThreeStateThirdOrder.sr_third_order`; the harmonic reduction of a linear periodic system
(Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5).

Results.
* `sr_harmK3` — the fourth-order quantity on the first-order boundary.
* `sr_harmK4` — the fifth-order quantity on the doubly degenerate set.
* `sr_fifth_order` — `κ₀ = ⋯ = κ₃ = 0`, `κ₄ > 0` and Floquet instability there.

Corrections.
* `κ₃ = 0` at the doubly degenerate points is structural, not numerical: on the first-order
  boundary the fourth-order quantity is proportional to the third-order one.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateFifthOrder

open Matrix Complex Filter Topology Finset
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic
open AllOrdersIdentification (harmK harmK_eq)
open ThreeStateThirdOrderGeneral (ip iq iy rs star_rs)
open ThreeStateThirdOrder (mulVec3 res_one srA srB rho_one)

/-! ## The harmonic recursion for one real stable mode in closed form -/

/-- The critical resolvent unit `(jν)⁻¹`. -/
private def cu (ν : ℝ) : ℂ := (I * (ν : ℂ))⁻¹

/-- A vector of `ℂ^{Fin 2 ⊕ Fin 1}` by its components `(p, q, y)`. -/
private def v3 (p q y : ℂ) : Fin 2 ⊕ Fin 1 → ℂ := Sum.elim ![p, q] ![y]

@[tmio T, powerlib_foundation] private theorem star_cu (ν : ℝ) : star (cu ν) = -cu ν := by
  simp only [cu, star_inv₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [neg_mul, inv_neg]

@[tmio T, powerlib_foundation] private theorem star_ofReal' (x : ℝ) : star (x : ℂ) = x :=
    Complex.conj_ofReal x

@[tmio T, powerlib_foundation] private theorem star_I' : star I = -I := Complex.conj_I

@[tmio T, powerlib_foundation] private theorem v3_p (p q y : ℂ) : v3 p q y ip = p := rfl

@[tmio T, powerlib_foundation] private theorem v3_q (p q y : ℂ) : v3 p q y iq = q := rfl

@[tmio T, powerlib_foundation] private theorem v3_y (p q y : ℂ) : v3 p q y iy = y := rfl

@[tmio T, powerlib_foundation] private theorem eq_v3 {v : Fin 2 ⊕ Fin 1 → ℂ} {p q y : ℂ} (h0 : v ip
    = p) (h1 : v iq = q)
    (h2 : v iy = y) : v = v3 p q y := by
  funext i; rcases i with k | k
  · fin_cases k
    · exact h0
    · exact h1
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact h2

@[tmio T, powerlib_foundation] private theorem cj_v3 (p q y : ℂ) : cj (v3 p q y) = v3 (star q) (star
    p) (star y) := by
  funext i; rcases i with k | k
  · fin_cases k <;> rfl
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl

@[tmio T, powerlib_foundation] private theorem solve_eq (D : HData (Fin 1)) {l : ℝ} (hAs : D.As =
    !![l]) (hν : D.ν ≠ 0) {m : ℤ}
    (hm : m ≠ 0) (v : Fin 2 ⊕ Fin 1 → ℂ) :
    D.solve m v = v3 (v ip * ((m : ℂ) - 1)⁻¹ * cu D.ν) (v iq * ((m : ℂ) + 1)⁻¹ * cu D.ν)
      (v iy * rs D.ν l m) := by
  have hz : I * (m : ℂ) * (D.ν : ℂ) - l ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
    rcases this with h1 | h1
    · exact hm h1
    · exact hν h1
  funext i; rcases i with k | k
  · fin_cases k <;> simp [v3, HData.solve, cu, div_eq_mul_inv] <;> ring
  · fin_cases k
    simp [v3, HData.solve, res_one D hAs hz, rs, dotProduct, mul_comm]

@[tmio T, powerlib_foundation] private theorem aS_zero (D : HData (Fin 1)) : aS D 0 = 0 := rfl

@[tmio T, powerlib_foundation] private theorem bS_zero (D : HData (Fin 1)) : bS D 0 = 0 := rfl

@[tmio T, powerlib_foundation] private theorem aS_succ' (D : HData (Fin 1)) (n : ℕ) : aS D (n + 1) =
    D.lin (cS D n) 1 ip := rfl

@[tmio T, powerlib_foundation] private theorem bS_succ' (D : HData (Fin 1)) (n : ℕ) : bS D (n + 1) =
    D.lin (cS D n) (-1) iq := rfl

@[tmio T, powerlib_foundation] private theorem cS_zero_one (D : HData (Fin 1)) : cS D 0 1 = v3 1 0 0
    := by
  rw [cS_zero]; exact eq_v3 (by simp [c0]) (by simp [c0]) (by simp [c0])

@[tmio T, powerlib_foundation] private theorem cS_zero_ne (D : HData (Fin 1)) (m : ℤ) (h : m ≠ 1) :
    cS D 0 m = v3 0 0 0 := by
  rw [cS_zero]; exact eq_v3 (by simp [c0, h]) (by simp [c0, h]) (by simp [c0, h])

@[tmio T, powerlib_foundation] private theorem cS_v3_zero (D : HData (Fin 1)) (n : ℕ) (m : ℤ) (h : 2
    * (n : ℤ) + 1 < |m|) :
    cS D n m = v3 0 0 0 := by
  rw [cS_eq_zero D n m (Or.inr h)]; exact eq_v3 rfl rfl rfl

/-! ## Real and imaginary parts -/

@[tmio T, powerlib_foundation] private theorem cu_re (ν : ℝ) : (cu ν).re = 0 := by
  simp [cu, Complex.inv_re, Complex.normSq_apply]

@[tmio T, powerlib_foundation] private theorem cu_im (ν : ℝ) : (cu ν).im = -ν⁻¹ := by
  simp [cu, Complex.inv_im, Complex.normSq_apply]

@[tmio T, powerlib_foundation] private theorem rs_re' (ν l : ℝ) (m : ℤ) : (rs ν l m).re = -l * (l ^
    2 + (m : ℝ) ^ 2 * ν ^ 2)⁻¹ := by
  simp [rs, Complex.inv_re, Complex.normSq_apply, div_eq_mul_inv]; left; ring

@[tmio T, powerlib_foundation] private theorem rs_im' (ν l : ℝ) (m : ℤ) :
    (rs ν l m).im = -((m : ℝ) * ν) * (l ^ 2 + (m : ℝ) ^ 2 * ν ^ 2)⁻¹ := by
  simp [rs, Complex.inv_im, Complex.normSq_apply, div_eq_mul_inv]; left; ring

@[tmio T, powerlib_foundation] private theorem rs_re_m9 (ν l : ℝ) : (rs ν l (-9)).re = -l * (l ^ 2 +
    81 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_m9 (ν l : ℝ) : (rs ν l (-9)).im = 9 * ν * (l ^
    2 + 81 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_m7 (ν l : ℝ) : (rs ν l (-7)).re = -l * (l ^ 2 +
    49 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_m7 (ν l : ℝ) : (rs ν l (-7)).im = 7 * ν * (l ^
    2 + 49 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_m5 (ν l : ℝ) : (rs ν l (-5)).re = -l * (l ^ 2 +
    25 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_m5 (ν l : ℝ) : (rs ν l (-5)).im = 5 * ν * (l ^
    2 + 25 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_m3 (ν l : ℝ) : (rs ν l (-3)).re = -l * (l ^ 2 +
    9 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_m3 (ν l : ℝ) : (rs ν l (-3)).im = 3 * ν * (l ^
    2 + 9 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_m1 (ν l : ℝ) : (rs ν l (-1)).re = -l * (l ^ 2 +
    ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_m1 (ν l : ℝ) : (rs ν l (-1)).im = ν * (l ^ 2 +
    ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_p1 (ν l : ℝ) : (rs ν l (1)).re = -l * (l ^ 2 +
    ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_p1 (ν l : ℝ) : (rs ν l (1)).im = -ν * (l ^ 2 +
    ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_p3 (ν l : ℝ) : (rs ν l (3)).re = -l * (l ^ 2 +
    9 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_p3 (ν l : ℝ) : (rs ν l (3)).im = -(3 * ν) * (l
    ^ 2 + 9 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_p5 (ν l : ℝ) : (rs ν l (5)).re = -l * (l ^ 2 +
    25 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_p5 (ν l : ℝ) : (rs ν l (5)).im = -(5 * ν) * (l
    ^ 2 + 25 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_p7 (ν l : ℝ) : (rs ν l (7)).re = -l * (l ^ 2 +
    49 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_p7 (ν l : ℝ) : (rs ν l (7)).im = -(7 * ν) * (l
    ^ 2 + 49 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_re_p9 (ν l : ℝ) : (rs ν l (9)).re = -l * (l ^ 2 +
    81 * ν ^ 2)⁻¹ := by
  rw [rs_re']; norm_num

@[tmio T, powerlib_foundation] private theorem rs_im_p9 (ν l : ℝ) : (rs ν l (9)).im = -(9 * ν) * (l
    ^ 2 + 81 * ν ^ 2)⁻¹ := by
  rw [rs_im']; norm_num

open Lean Parser Tactic in
/-- Real and imaginary parts of polynomials in the harmonic atoms. -/
local macro "reim_simp" : tactic =>
  `(tactic| simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, cu_re, cu_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
    Complex.one_im, Complex.zero_re, Complex.zero_im, rs_re_m9, rs_im_m9, rs_re_m7, rs_im_m7,
        rs_re_m5, rs_im_m5, rs_re_m3, rs_im_m3, rs_re_m1, rs_im_m1, rs_re_p1, rs_im_p1, rs_re_p3,
        rs_im_p3, rs_re_p5, rs_im_p5, rs_re_p7, rs_im_p7, rs_re_p9, rs_im_p9])


/-! ## The same-row core `sr` -/

section sr

variable {a s b ρ l ν : ℝ}

@[tmio T, powerlib_foundation] private theorem sr_C : (coreData (2 * ν) !![l] (srA a ρ) (srB s b
    ρ)).C =
    fromBlocks !![-(s : ℂ), (s : ℂ); (s : ℂ), -(s : ℂ)]
      !![((1 : ℂ) / 2) * I * (b : ℂ); -((1 : ℂ) / 2) * I * (b : ℂ)]
      !![(2 : ℂ) * I * (ρ : ℂ) * (s : ℂ), -(2 : ℂ) * I * (ρ : ℂ) * (s : ℂ)] !![(b : ℂ) * (ρ : ℂ)] :=
          by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, srB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem sr_Ap : (coreData (2 * ν) !![l] (srA a ρ) (srB s b
    ρ)).Ap =
    fromBlocks !![((1 : ℂ) / 4) * I * (a : ℂ), ((1 : ℂ) / 4) * I * (a : ℂ);
        -((1 : ℂ) / 4) * I * (a : ℂ), -((1 : ℂ) / 4) * I * (a : ℂ)] !![0; 0]
      !![((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ), ((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ)] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, srA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem sr_Am : (coreData (2 * ν) !![l] (srA a ρ) (srB s b
    ρ)).Am =
    fromBlocks !![((1 : ℂ) / 4) * I * (a : ℂ), ((1 : ℂ) / 4) * I * (a : ℂ);
        -((1 : ℂ) / 4) * I * (a : ℂ), -((1 : ℂ) / 4) * I * (a : ℂ)] !![0; 0]
      !![((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ), ((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ)] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, srA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem sr_ν :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by
  simp [coreData]

open Lean Parser Tactic in
/-- The unfolding of one step of the recursion. -/
local macro "sr_simp" " [" ls:simpLemma,* "]" : tactic =>
  `(tactic| simp only [rhsS, HData.lin, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mulVec3,
    v3_p, v3_q, v3_y, cj_v3, aS_zero, bS_zero, zero_mul, zero_sub, sub_zero, Int.reduceNeg,
    Int.reduceSub, Int.reduceAdd, Nat.reduceSub, Nat.reduceAdd, Int.cast_neg, Int.cast_ofNat,
    Int.cast_one, star_add, star_sub, star_neg, star_mul', star_pow, star_zero, star_one, star_div₀,
    star_ofNat, star_ofReal', star_I', star_cu, star_rs, neg_neg, sr_ν, $ls,*])

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_pp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C ip ip =
      -(s : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_pq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C ip iq =
      (s : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_py :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C ip iy =
      ((1 : ℂ) / 2) * I * (b : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_qp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C iq ip =
      (s : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_qq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C iq iq =
      -(s : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_qy :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C iq iy =
      -((1 : ℂ) / 2) * I * (b : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_yp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C iy ip =
      (2 : ℂ) * I * (ρ : ℂ) * (s : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_yq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C iy iq =
      -(2 : ℂ) * I * (ρ : ℂ) * (s : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_C_yy :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).C iy iy =
      (b : ℂ) * (ρ : ℂ) := by
  rw [sr_C]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_pp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap ip ip =
      ((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_pq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap ip iq =
      ((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_py :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap ip iy =
      0 := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_qp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap iq ip =
      -((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_qq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap iq iq =
      -((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_qy :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap iq iy =
      0 := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_yp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap iy ip =
      ((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_yq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap iy iq =
      ((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Ap_yy :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Ap iy iy =
      0 := by
  rw [sr_Ap]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_pp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am ip ip =
      ((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_pq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am ip iq =
      ((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_py :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am ip iy =
      0 := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_qp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am iq ip =
      -((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_qq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am iq iq =
      -((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_qy :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am iq iy =
      0 := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_yp :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am iy ip =
      ((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_yq :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am iy iq =
      ((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_Am_yy :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).Am iy iy =
      0 := by
  rw [sr_Am]; rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c0_m5 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 (-5) = v3 0 0 0 :=
  cS_zero_ne _ (-5) (by decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c0_m3 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 (-3) = v3 0 0 0 :=
  cS_zero_ne _ (-3) (by decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c0_m1 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 (-1) = v3 0 0 0 :=
  cS_zero_ne _ (-1) (by decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c0_p1 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 (1) = v3 1 0 0 :=
  cS_zero_one _

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c0_p3 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 (3) = v3 0 0 0 :=
  cS_zero_ne _ (3) (by decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c0_p5 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 (5) = v3 0 0 0 :=
  cS_zero_ne _ (5) (by decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_m7 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (-7) = v3 0 0 0 :=
  cS_v3_zero _ 1 (-7) (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_m5 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (-5) = v3 0 0 0 :=
  cS_v3_zero _ 1 (-5) (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_p5 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (5) = v3 0 0 0 :=
  cS_v3_zero _ 1 (5) (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_p7 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (7) = v3 0 0 0 :=
  cS_v3_zero _ 1 (7) (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_m7 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (-7) = v3 0 0 0 :=
  cS_v3_zero _ 2 (-7) (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_p7 :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (7) = v3 0 0 0 :=
  cS_v3_zero _ 2 (7) (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a1  :
    aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 =
      -(s : ℂ) := by
  rw [aS_succ' _ 0]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7]
  linear_combination
    (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b1  :
    bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 =
      -((1 : ℂ) / 4) * I * (a : ℂ) := by
  rw [bS_succ' _ 0]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1]
  linear_combination
    (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_m3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (-3) = v3
      (0)
      (0)
      (0) := by
  rw [cS_succ _ 0, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_m1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (-1) = v3
      (-((1 : ℂ) / 8) * cu ν * I * (a : ℂ))
      (0)
      (((1 : ℂ) / 2) * rs ν l (-1) * (a : ℂ) * (ρ : ℂ)) := by
  rw [cS_succ _ 0, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_p1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (1) = v3
      (0)
      (((1 : ℂ) / 2) * cu ν * (s : ℂ))
      ((2 : ℂ) * I * rs ν l (1) * (ρ : ℂ) * (s : ℂ)) := by
  rw [cS_succ _ 0, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c1_p3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 (3) = v3
      (((1 : ℂ) / 8) * cu ν * I * (a : ℂ))
      (-((1 : ℂ) / 16) * cu ν * I * (a : ℂ))
      (((1 : ℂ) / 2) * rs ν l (3) * (a : ℂ) * (ρ : ℂ)) := by
  rw [cS_succ _ 0, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7, sr_a1, sr_b1]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a2 (hν : ν ≠ 0) :
    aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 =
      ((1 : ℂ) / 2) * cu ν * (s : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * (a : ℂ) ^ 2 - rs ν l (1)
      * (b : ℂ) * (ρ : ℂ) * (s : ℂ) := by
  rw [aS_succ' _ 1]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7,
      sr_a1, sr_b1]
  linear_combination
    (-((1 : ℂ) / 64) * cu ν * (a : ℂ) ^ 2 + rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ)) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b2 (hν : ν ≠ 0) :
    bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 =
      -((1 : ℂ) / 4) * cu ν * I * (a : ℂ) * (s : ℂ) - ((1 : ℂ) / 4) * I * rs ν l (-1) * (a :
      ℂ) * (b : ℂ) * (ρ : ℂ) := by
  rw [bS_succ' _ 1]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7,
      sr_a1, sr_b1, sr_a2 hν]
  linear_combination
    (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_m5 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (-5) = v3
      (0)
      (0)
      (0) := by
  rw [cS_succ _ 1, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7,
      sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7,
      sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_p7,
      sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_m3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (-3) = v3
      (-((3 : ℂ) / 256) * cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 32) * cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 8) * I * (ρ : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν *
       I * rs ν l (-3) * (ρ : ℂ) * (a : ℂ) ^ 2) := by
  rw [cS_succ _ 1, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (((3 : ℂ) / 256) * cu ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (-((1 : ℂ) / 32) * cu ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_m1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (-1) = v3
      (-((1 : ℂ) / 8) * cu ν * I * rs ν l (-1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ))
      (0)
      ((a : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 + ((1 : ℂ) / 2) * (a : ℂ) * (b : ℂ) *
       rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 2) * cu ν * rs ν l (-1) * (a : ℂ) * (ρ :
       ℂ) * (s : ℂ)) := by
  rw [cS_succ _ 1, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (-((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 - ((1 : ℂ) / 4) * cu ν
      * rs ν l (-1) * (a : ℂ) * (ρ : ℂ) * (s : ℂ)) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_p1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (1) = v3
      (0)
      (((1 : ℂ) / 128) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 2) * cu ν * rs ν l (1) * (b :
       ℂ) * (ρ : ℂ) * (s : ℂ))
      ((2 : ℂ) * I * (ρ : ℂ) * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 8) * I * (ρ : ℂ) *
       rs ν l (1) ^ 2 * (a : ℂ) ^ 2 - cu ν * I * rs ν l (1) * (ρ : ℂ) * (s : ℂ) ^ 2 + (2 :
       ℂ) * I * (b : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * I
       * rs ν l (1) * (ρ : ℂ) * (a : ℂ) ^ 2) := by
  rw [cS_succ _ 1, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (-((1 : ℂ) / 128) * cu ν ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 2) * cu ν * rs ν l (1) * (b :
      ℂ) * (ρ : ℂ) * (s : ℂ)) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_p3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (3) = v3
      (((1 : ℂ) / 32) * I * (a : ℂ) * (s : ℂ) * cu ν ^ 2 + ((1 : ℂ) / 8) * cu ν * I * rs ν l
       (3) * (a : ℂ) * (b : ℂ) * (ρ : ℂ))
      (-((1 : ℂ) / 16) * cu ν * I * rs ν l (3) * (a : ℂ) * (b : ℂ) * (ρ : ℂ))
      (((1 : ℂ) / 2) * (a : ℂ) * (b : ℂ) * rs ν l (3) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 2) * (a
       : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (3) ^ 2 - ((1 : ℂ) / 8) * cu ν * rs ν l (3) * (a :
       ℂ) * (ρ : ℂ) * (s : ℂ)) := by
  rw [cS_succ _ 1, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν]
    linear_combination
      (((3 : ℂ) / 8) * cu ν * rs ν l (3) * (a : ℂ) * (ρ : ℂ) * (s : ℂ)) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c2_p5 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 (5) = v3
      (-((1 : ℂ) / 256) * cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 384) * cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 32) * cu ν * I * rs ν l (5) * (ρ : ℂ) * (a : ℂ) ^ 2) := by
  rw [cS_succ _ 1, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2
          hν]
    linear_combination
      (((1 : ℂ) / 256) * cu ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2
          hν]
    linear_combination
      (-((1 : ℂ) / 384) * cu ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2 hν, sr_b2
          hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a3 (hν : ν ≠ 0) :
    aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 =
      -(b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 - (s : ℂ) * rs ν l (1) ^ 2 * (b : ℂ)
      ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2
      + cu ν * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l
      (3) * (b : ℂ) * (ρ : ℂ) * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l (-1) * (b : ℂ)
      * (ρ : ℂ) * (a : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (a
      : ℂ) ^ 2 := by
  rw [aS_succ' _ 2]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2
      hν, sr_b2 hν]
  linear_combination
    (((1 : ℂ) / 128) * (s : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2
    * (s : ℂ) ^ 2 + (s : ℂ) * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 16) *
    (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 2) * cu ν * rs ν l (1) *
    (b : ℂ) * (ρ : ℂ) * (s : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (-1) * (b : ℂ) * (ρ :
    ℂ) * (a : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (a : ℂ) ^ 2
    + ((1 : ℂ) / 64) * cu ν * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * (a : ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b3 (hν : ν ≠ 0) :
    bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 =
      -((7 : ℂ) / 1024) * I * cu ν ^ 2 * (a : ℂ) ^ 3 - ((1 : ℂ) / 4) * I * (a : ℂ) * rs ν l
      (-1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 2) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ)
      * (s : ℂ) * rs ν l (-1) ^ 2 - ((3 : ℂ) / 8) * cu ν * I * rs ν l (-1) * (a : ℂ) * (b :
      ℂ) * (ρ : ℂ) * (s : ℂ) - ((1 : ℂ) / 8) * cu ν * I * rs ν l (1) * (a : ℂ) * (b : ℂ) *
      (ρ : ℂ) * (s : ℂ) := by
  rw [bS_succ' _ 2]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2
      hν, sr_b2 hν, sr_a3 hν]
  linear_combination
    (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c3_m5 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 (-5) = v3
      (-((17 : ℂ) / 18432) * I * cu ν ^ 3 * (a : ℂ) ^ 3)
      (((3 : ℂ) / 2048) * I * cu ν ^ 3 * (a : ℂ) ^ 3)
      (-((1 : ℂ) / 128) * cu ν * (ρ : ℂ) * rs ν l (-5) ^ 2 * (a : ℂ) ^ 3 + ((5 : ℂ) / 512) *
       rs ν l (-5) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3) := by
  rw [cS_succ _ 2, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2
      hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2
      hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_a1, sr_b1, sr_a2
      hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (((1 : ℂ) / 128) * cu ν * (ρ : ℂ) * rs ν l (-5) ^ 2 * (a : ℂ) ^ 3) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c3_m3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 (-3) = v3
      (-((3 : ℂ) / 256) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((3 : ℂ) / 256) * rs ν l (-1) *
       (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 - ((3 : ℂ) / 256) * rs ν l (-3) * (b : ℂ)
       * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν
       l (-3) ^ 2 * (a : ℂ) ^ 2)
      (((9 : ℂ) / 512) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * (b : ℂ)
       * (ρ : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * rs ν l (-1) * (b : ℂ) *
       (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) *
       cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 4) * I * (b : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ)
       / 4) * I * (ρ : ℂ) * (s : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 - ((11 : ℂ) / 128) * I *
       rs ν l (-3) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I
       * (b : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * I * rs ν l
       (-1) * (b : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 32) * cu ν
       * I * (ρ : ℂ) * (s : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I *
       rs ν l (-1) * rs ν l (-3) * (b : ℂ) * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 2, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν, sr_a1,
      sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (((1 : ℂ) / 256) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * (b : ℂ) *
      (ρ : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 + ((3 : ℂ) / 256) * rs ν l (-1) * (b : ℂ) * (ρ
      : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((3 : ℂ) / 256) * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * cu
      ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν, sr_a1,
      sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (-((3 : ℂ) / 256) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) * rs ν l (-1) *
      (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) * rs ν l (-3) * (b : ℂ) *
      (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l
      (-3) ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν, sr_a1,
      sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c3_m1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 (-1) = v3
      (-((11 : ℂ) / 2048) * I * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 32) * I * (a : ℂ) * cu ν
       ^ 3 * (s : ℂ) ^ 2 - ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * rs ν l (-1) ^ 2 * (b : ℂ) ^
       2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 4) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) *
       rs ν l (-1) ^ 2)
      (0)
      (((1 : ℂ) / 32) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 2) * (a : ℂ) *
       rs ν l (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((3 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) * rs
       ν l (-1) ^ 3 * (s : ℂ) ^ 2 + ((7 : ℂ) / 512) * rs ν l (-1) * (ρ : ℂ) * cu ν ^ 2 * (a
       : ℂ) ^ 3 + cu ν * (a : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 2 * (s : ℂ) ^ 2 + ((5 : ℂ) / 2) *
       (a : ℂ) * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 2) * rs ν l
       (1) * (a : ℂ) * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 4) *
       cu ν * (a : ℂ) * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 4) *
       cu ν * rs ν l (1) * rs ν l (-1) * (a : ℂ) * (b : ℂ) * (s : ℂ) * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 2, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (-((1 : ℂ) / 32) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) / 2) * (a : ℂ) *
      (ρ : ℂ) * rs ν l (-1) ^ 3 * (s : ℂ) ^ 2 - ((1 : ℂ) / 128) * cu ν * (ρ : ℂ) * rs ν l
      (-1) ^ 2 * (a : ℂ) ^ 3 - (a : ℂ) * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (ρ : ℂ) ^ 2 -
      ((3 : ℂ) / 4) * cu ν * (a : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) /
      4) * cu ν * (a : ℂ) * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c3_p1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 (1) = v3
      (0)
      (-((1 : ℂ) / 8) * cu ν ^ 3 * (s : ℂ) ^ 3 + ((1 : ℂ) / 64) * (s : ℂ) * cu ν ^ 3 * (a :
       ℂ) ^ 2 + ((1 : ℂ) / 2) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 +
       ((1 : ℂ) / 2) * cu ν * (s : ℂ) * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 :
       ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 128)
       * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 128) * rs ν l
       (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2)
      ((2 : ℂ) * I * (ρ : ℂ) * rs ν l (1) ^ 3 * (s : ℂ) ^ 3 - (2 : ℂ) * cu ν * I * (ρ : ℂ) *
       rs ν l (1) ^ 2 * (s : ℂ) ^ 3 + (2 : ℂ) * I * (s : ℂ) * rs ν l (1) ^ 3 * (b : ℂ) ^ 2 *
       (ρ : ℂ) ^ 3 + (6 : ℂ) * I * (b : ℂ) * rs ν l (1) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 +
       ((1 : ℂ) / 4) * I * (b : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) /
       8) * I * (ρ : ℂ) * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 - (2 : ℂ) * cu ν * I * (b :
       ℂ) * rs ν l (1) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I * (ρ : ℂ)
       * (s : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * I * (b : ℂ) * rs ν
       l (1) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * I * rs ν l (-1) * (b : ℂ) *
       rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I * rs ν l (1) *
       rs ν l (-1) * (b : ℂ) * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * I * rs ν
       l (1) * rs ν l (3) * (b : ℂ) * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 2, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (-((5 : ℂ) / 256) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 2) * cu ν * (b : ℂ) *
      (ρ : ℂ) * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 2) * cu ν * (s : ℂ) * rs ν l (1) ^
      2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1)
      ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 128) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a :
      ℂ) ^ 2 - ((1 : ℂ) / 128) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 +
      ((1 : ℂ) / 4) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c3_p3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 (3) = v3
      (((23 : ℂ) / 6144) * I * cu ν ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) / 32) * I * (a : ℂ) * cu ν
       ^ 3 * (s : ℂ) ^ 2 + ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * rs ν l (3) ^ 2 * (b : ℂ) ^ 2
       * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * I * rs ν l (3) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * (s :
       ℂ) * cu ν ^ 2 + ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs
       ν l (3) ^ 2 + ((1 : ℂ) / 8) * I * rs ν l (1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * (s : ℂ)
       * cu ν ^ 2)
      (-((11 : ℂ) / 12288) * I * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 64) * I * (a : ℂ) * cu
       ν ^ 3 * (s : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I * (a : ℂ) * rs ν l (3) ^ 2 * (b : ℂ)
       ^ 2 * (ρ : ℂ) ^ 2 - ((3 : ℂ) / 64) * I * rs ν l (1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) *
       (s : ℂ) * cu ν ^ 2 - ((1 : ℂ) / 16) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * (s :
       ℂ) * rs ν l (3) ^ 2 + ((3 : ℂ) / 64) * I * rs ν l (3) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) *
       (s : ℂ) * cu ν ^ 2)
      (((1 : ℂ) / 32) * (ρ : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 2) * (a : ℂ) *
       (ρ : ℂ) * rs ν l (3) ^ 3 * (s : ℂ) ^ 2 + ((1 : ℂ) / 2) * (a : ℂ) * rs ν l (3) ^ 3 *
       (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 128) * cu ν * (ρ : ℂ) * rs ν l (3) ^ 2 * (a :
       ℂ) ^ 3 + ((5 : ℂ) / 1536) * rs ν l (3) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 + (a : ℂ) *
       (b : ℂ) * (s : ℂ) * rs ν l (3) ^ 3 * (ρ : ℂ) ^ 2 - ((3 : ℂ) / 8) * cu ν * (a : ℂ) *
       (ρ : ℂ) * rs ν l (3) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 16) * rs ν l (3) * (a : ℂ) * (ρ :
       ℂ) * cu ν ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 2) * rs ν l (1) * (a : ℂ) * (b : ℂ) * (s :
       ℂ) * rs ν l (3) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 2) * cu ν * (a : ℂ) * (b : ℂ) * (s :
       ℂ) * rs ν l (3) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 4) * cu ν * rs ν l (1) * rs ν l (3) *
       (a : ℂ) * (b : ℂ) * (s : ℂ) * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 2, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν]
    linear_combination
      (-((1 : ℂ) / 32) * (ρ : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * (ρ
      : ℂ) * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 + ((1 : ℂ) / 16) * rs ν l (3) * (a : ℂ) * (ρ : ℂ)
      * cu ν ^ 2 * (s : ℂ) ^ 2 + ((3 : ℂ) / 8) * cu ν * (a : ℂ) * (b : ℂ) * (s : ℂ) * rs ν l
      (3) ^ 2 * (ρ : ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c3_p5 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 (5) = v3
      (-((1 : ℂ) / 768) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 256) * rs ν l (3) *
       (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 256) * rs ν l (5) * (b : ℂ) *
       (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 1536) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((1 : ℂ) / 384) * rs ν l (3) *
       (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 384) * rs ν l (5) * (b : ℂ) *
       (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 32) * cu ν * I * (b : ℂ) * rs ν l (5) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 +
       ((1 : ℂ) / 32) * cu ν * I * (ρ : ℂ) * (s : ℂ) * rs ν l (5) ^ 2 * (a : ℂ) ^ 2 + ((1 :
       ℂ) / 384) * I * rs ν l (5) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) /
       32) * cu ν * I * rs ν l (3) * rs ν l (5) * (b : ℂ) * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 2, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3
      hν, sr_b3 hν]
    linear_combination
      (((1 : ℂ) / 512) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((1 : ℂ) / 256) * rs ν l (3) * (b
      : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 256) * rs ν l (5) * (b : ℂ) * (ρ
      : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3
      hν, sr_b3 hν]
    linear_combination
      (-((1 : ℂ) / 768) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 384) * rs ν l (3) *
      (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 384) * rs ν l (5) * (b : ℂ) *
      (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3
      hν, sr_b3 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a4 (hν : ν ≠ 0) :
    aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 =
      -((1 : ℂ) / 8) * cu ν ^ 3 * (s : ℂ) ^ 4 + ((31 : ℂ) / 49152) * cu ν ^ 3 * (a : ℂ) ^ 4
      + ((3 : ℂ) / 256) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - (b : ℂ) * (ρ : ℂ) * rs ν l
      (1) ^ 3 * (s : ℂ) ^ 3 - (s : ℂ) * rs ν l (1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - (3 : ℂ)
      * rs ν l (1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 8) * rs ν l
      (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((3 : ℂ) / 16) * (b : ℂ) * (ρ : ℂ)
      * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 16) * rs ν l (-1) * rs ν l (1) ^
      2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (3) ^ 2 *
      (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l (-1) ^ 2 * (a
      : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * rs ν l (1) ^ 2 * (a :
      ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 2) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l
      (1) ^ 2 * (s : ℂ) ^ 3 + ((3 : ℂ) / 2) * cu ν * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ)
      ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 256) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν
      ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) * rs ν l (3) * (a : ℂ) ^ 2 * (b
      : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l
      (3) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 16) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l
      (1) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 16) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l
      (-1) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l (1) * rs ν l (-1) * (a : ℂ) ^
      2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 256) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * (s
      : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 := by
  rw [aS_succ' _ 3]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2
      hν, sr_a3 hν, sr_b3 hν]
  linear_combination
    (-((31 : ℂ) / 49152) * cu ν ^ 3 * (a : ℂ) ^ 4 + ((1 : ℂ) / 256) * cu ν ^ 3 * (a : ℂ) ^ 2
    * (s : ℂ) ^ 2 + (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 * (s : ℂ) ^ 3 + (s : ℂ) * rs ν l (1)
    ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + (3 : ℂ) * rs ν l (1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 *
    (s : ℂ) ^ 2 + ((1 : ℂ) / 8) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 -
    cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (s : ℂ) ^ 3 - cu ν * rs ν l (1) ^ 2 * (b :
    ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (-1) ^ 2 * (a : ℂ) ^
    2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 *
    (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 16) * rs ν l (-1) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2
    * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b
    : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 16) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (1) ^ 3 *
    (a : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (a
    : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (1) * rs ν l (-1) * (a : ℂ) ^ 2 * (b : ℂ) ^ 2
    * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 *
    (a : ℂ) ^ 2 - ((1 : ℂ) / 256) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * (a
    : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * rs ν l (1) * rs ν l (3) * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 *
    (ρ : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (3) ^ 2 * (a
    : ℂ) ^ 2 + ((5 : ℂ) / 256) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * (a :
    ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b4 (hν : ν ≠ 0) :
    bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 =
      -((11 : ℂ) / 1024) * I * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 16) * I * (a :
      ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 - ((1 : ℂ) / 4) * I * (a : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ)
      ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 64) * I * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ)
      ^ 3 - ((5 : ℂ) / 4) * I * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ)
      ^ 2 - ((5 : ℂ) / 1024) * I * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3
      - ((3 : ℂ) / 4) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (s : ℂ) ^ 2 -
      ((3 : ℂ) / 256) * I * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 - ((1 :
      ℂ) / 128) * cu ν * I * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 3 - ((1 : ℂ) /
      512) * I * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 - ((1 : ℂ) / 512) *
      I * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 + ((1 : ℂ) / 256) * cu ν *
      I * (b : ℂ) * (ρ : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 3 - ((3 : ℂ) / 4) * cu ν * I * (a
      : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 2) * cu ν * I *
      (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 4) * I *
      rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 :
      ℂ) / 8) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 - ((1
      : ℂ) / 8) * cu ν * I * (a : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2
      - ((1 : ℂ) / 8) * cu ν * I * rs ν l (1) * rs ν l (-1) * (a : ℂ) * (s : ℂ) * (b : ℂ) ^
      2 * (ρ : ℂ) ^ 2 := by
  rw [bS_succ' _ 3]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2
      hν, sr_a3 hν, sr_b3 hν, sr_a4 hν]
  linear_combination
    (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c4_m3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 (-3) = v3
      (-((301 : ℂ) / 589824) * cu ν ^ 4 * (a : ℂ) ^ 4 - ((3 : ℂ) / 1024) * cu ν ^ 4 * (a :
       ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 256) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 *
       (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((3 : ℂ) / 256) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^
       2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2
       * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((13 : ℂ) / 512) * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * (s
       : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((11 : ℂ) / 1024) * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) *
       (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((3 : ℂ) / 128) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu
       ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 - ((3 : ℂ) / 256) * rs ν l (-1) * rs ν l (-3) *
       cu ν ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * (b : ℂ)
       * (ρ : ℂ) * (s : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 + ((1 : ℂ) / 64) * cu ν * rs ν l
       (-1) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 64) *
       (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) /
       1024) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2)
      (((257 : ℂ) / 147456) * cu ν ^ 4 * (a : ℂ) ^ 4 + ((1 : ℂ) / 512) * cu ν ^ 4 * (a : ℂ)
       ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^
       2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ)
       ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (b :
       ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l
       (-3) ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (-1) * rs ν l (-3) ^ 2 * (a :
       ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) *
       cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 128) * rs ν l (1) * (b : ℂ) *
       (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((1 : ℂ) / 16) * (b : ℂ) * (ρ : ℂ) * (s
       : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * rs ν l (-1) * rs ν
       l (-3) * cu ν ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((5 : ℂ) / 512) * rs ν
       l (-1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((13 : ℂ) / 256) * rs
       ν l (-3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2)
      (((1 : ℂ) / 128) * I * (ρ : ℂ) * rs ν l (-3) ^ 4 * (a : ℂ) ^ 4 - ((89 : ℂ) / 36864) *
       I * rs ν l (-3) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 - ((1 : ℂ) / 256) * cu ν * I * (ρ
       : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 4 + ((1 : ℂ) / 192) * I * (ρ : ℂ) * cu ν ^ 2 * rs
       ν l (-3) ^ 2 * (a : ℂ) ^ 4 + ((3 : ℂ) / 8) * I * (ρ : ℂ) * rs ν l (-3) ^ 4 * (a : ℂ)
       ^ 2 * (s : ℂ) ^ 2 + ((3 : ℂ) / 8) * I * rs ν l (-3) ^ 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 *
       (ρ : ℂ) ^ 3 - ((11 : ℂ) / 256) * I * rs ν l (-3) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 *
       (s : ℂ) ^ 2 - ((5 : ℂ) / 128) * I * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^
       2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ)
       ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 4) * cu ν * I * (ρ : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^
       2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 4) * I * rs ν l (-1) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 *
       (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 8) * I * rs ν l (-1) ^ 2 * rs ν l (-3) ^ 2 *
       (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((3 : ℂ) / 4) * I * (b : ℂ) * (s : ℂ) * rs
       ν l (-3) ^ 4 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((11 : ℂ) / 64) * I * (b : ℂ) * (s : ℂ) *
       cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I *
       rs ν l (-1) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 - ((1 : ℂ) /
       16) * cu ν * I * rs ν l (-3) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ)
       ^ 3 + ((1 : ℂ) / 4) * I * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * rs ν l (-3) ^ 2 * (a
       : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * I * rs ν l (1) * (b : ℂ) * (s : ℂ) * rs ν l
       (-3) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 8) * cu ν * I * (b : ℂ) * (s : ℂ) *
       rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 8) * I * rs ν l (-1) * (b :
       ℂ) * (s : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((11 : ℂ) / 128) * I *
       rs ν l (-1) * rs ν l (-3) * (b : ℂ) * (s : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2
       - ((1 : ℂ) / 8) * cu ν * I * rs ν l (-3) * (b : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (a :
       ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 32) * cu ν * I * rs ν l (-1) * (b : ℂ) * (s : ℂ) *
       rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 3, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2
      hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (((137 : ℂ) / 294912) * cu ν ^ 4 * (a : ℂ) ^ 4 - ((3 : ℂ) / 1024) * cu ν ^ 4 * (a : ℂ)
      ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^
      2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 256) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ)
      ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 256) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (b :
      ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l
      (-3) ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (-1) * rs ν l (-3) ^ 2 * (a :
      ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 128) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) *
      cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 + ((1 : ℂ) / 512) * rs ν l (1) * (b : ℂ) * (ρ
      : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((3 : ℂ) / 128) * (b : ℂ) * (ρ : ℂ) * (s :
      ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 + ((3 : ℂ) / 256) * rs ν l (-1) * rs ν l
      (-3) * cu ν ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 1024) * rs ν l
      (-1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((9 : ℂ) / 512) * rs ν l
      (-3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2
      hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (-((221 : ℂ) / 147456) * cu ν ^ 4 * (a : ℂ) ^ 4 + ((3 : ℂ) / 256) * cu ν ^ 4 * (a : ℂ)
      ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b :
      ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2 * (b
      : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 16) * cu ν * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 * (b :
      ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((23 : ℂ) / 512) * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) *
      cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 16) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs
      ν l (-1) ^ 2 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) * rs ν l (-1) * rs ν l (-3) * cu ν ^ 2 *
      (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 128) * rs ν l (1) * (b : ℂ) * (ρ
      : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 256) * rs ν l (-1) * (b : ℂ) * (ρ
      : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 + ((1 : ℂ) / 16) * cu ν * (b : ℂ) * (ρ : ℂ) *
      (s : ℂ) * rs ν l (-3) ^ 3 * (a : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l (-1) * rs ν l
      (-3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128) * (b : ℂ) * (ρ :
      ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2
      hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c4_m1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 (-1) = v3
      (-((11 : ℂ) / 1024) * I * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 -
       ((7 : ℂ) / 2048) * I * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 - ((1
       : ℂ) / 8) * cu ν * I * (a : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 :
       ℂ) / 128) * cu ν * I * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) /
       512) * I * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 256)
       * I * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 + ((1 : ℂ) / 512)
       * I * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 3 - ((5 : ℂ) / 8) *
       cu ν * I * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((3 : ℂ)
       / 8) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (s : ℂ) ^ 2 - ((1 :
       ℂ) / 16) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (s : ℂ) ^ 2
       - ((1 : ℂ) / 32) * I * rs ν l (1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ)
       ^ 2 + ((1 : ℂ) / 8) * I * rs ν l (-1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s :
       ℂ) ^ 2 - ((1 : ℂ) / 8) * cu ν * I * rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2
       * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2)
      (0)
      (((1 : ℂ) / 2) * (a : ℂ) * rs ν l (-1) ^ 4 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 4 + (2 : ℂ) * (a
       : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 4 * (s : ℂ) ^ 3 + ((1 : ℂ) / 8) * (b : ℂ) * rs ν l
       (-1) ^ 4 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * (ρ : ℂ) * (s : ℂ) * rs ν l
       (-1) ^ 4 * (a : ℂ) ^ 3 + (7 : ℂ) * (a : ℂ) * (b : ℂ) * rs ν l (-1) ^ 4 * (ρ : ℂ) ^ 2
       * (s : ℂ) ^ 2 - ((1 : ℂ) / 8) * rs ν l (-1) * (a : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ)
       ^ 3 - ((1 : ℂ) / 128) * cu ν * (b : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2
       + ((1 : ℂ) / 32) * cu ν * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 + ((1 :
       ℂ) / 32) * rs ν l (1) * (b : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 :
       ℂ) / 32) * (b : ℂ) * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 +
       ((3 : ℂ) / 2) * cu ν * (a : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (s : ℂ) ^ 3 + ((3 : ℂ) /
       128) * (b : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((7 : ℂ) /
       256) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 + ((9 : ℂ) / 2) *
       (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 4 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((11 : ℂ) / 512) *
       rs ν l (-1) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 + cu ν * (a : ℂ) * (s : ℂ) *
       rs ν l (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l
       (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 2) * (a : ℂ) * (b : ℂ) * rs ν l (1)
       ^ 2 * rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 2) * (a : ℂ) * (s : ℂ)
       * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + (4 : ℂ) * cu ν * (a
       : ℂ) * (b : ℂ) * rs ν l (-1) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 128) * cu ν
       * rs ν l (-1) * (b : ℂ) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) /
       128) * cu ν * rs ν l (-3) * (b : ℂ) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 +
       ((1 : ℂ) / 64) * cu ν * rs ν l (-1) * (b : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 3 * (ρ :
       ℂ) ^ 2 + ((1 : ℂ) / 128) * cu ν * rs ν l (1) * (b : ℂ) * rs ν l (-1) ^ 2 * (a : ℂ) ^
       3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128) * cu ν * rs ν l (3) * (b : ℂ) * rs ν l (-1) ^ 2 *
       (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 256) * rs ν l (1) * rs ν l (-1) * (b : ℂ) * cu
       ν ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 256) * rs ν l (3) * rs ν l (-1) * (b :
       ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 2) * rs ν l (1) * (a : ℂ) * (b
       : ℂ) * rs ν l (-1) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((5 : ℂ) / 512) * rs ν l (-1) *
       rs ν l (-3) * (b : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 2) * cu ν *
       rs ν l (1) * (a : ℂ) * (b : ℂ) * rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 :
       ℂ) / 4) * cu ν * rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (b : ℂ) ^ 2 * (ρ
       : ℂ) ^ 3 + ((1 : ℂ) / 4) * cu ν * rs ν l (-1) * (a : ℂ) * (b : ℂ) * rs ν l (1) ^ 2 *
       (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 4) * cu ν * rs ν l (-1) * (a : ℂ) * (s : ℂ) *
       rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3) := by
  rw [cS_succ _ 3, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_a1, sr_b1,
      sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_a1, sr_b1,
      sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_a1, sr_b1,
      sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (-((3 : ℂ) / 32) * (b : ℂ) * rs ν l (-1) ^ 4 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((3 : ℂ) /
      32) * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 4 * (a : ℂ) ^ 3 - ((1 : ℂ) / 2) * (a : ℂ) * (ρ
      : ℂ) * rs ν l (-1) ^ 4 * (s : ℂ) ^ 3 - cu ν * (a : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (s
      : ℂ) ^ 3 - (3 : ℂ) * (a : ℂ) * (b : ℂ) * rs ν l (-1) ^ 4 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 -
      ((11 : ℂ) / 512) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 - ((11
      : ℂ) / 1024) * rs ν l (-1) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 - ((3 : ℂ) /
      2) * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 4 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 - ((3 : ℂ) / 64)
      * cu ν * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) / 4) * (a : ℂ) *
      (ρ : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (s : ℂ) ^ 3 - ((1 : ℂ) / 32) * rs ν l (1) * (b
      : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * (b : ℂ) *
      rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 16) * rs ν l (-1) * (a : ℂ) *
      (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 - ((5 : ℂ) / 2) * cu ν * (a : ℂ) * (b : ℂ) * rs ν l
      (-1) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 4) * cu ν * (a : ℂ) * (s : ℂ) * rs ν
      l (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) * (b : ℂ)
      * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128) * cu ν * rs ν l (-3) *
      (b : ℂ) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 4) * cu ν * rs ν l
      (1) * (a : ℂ) * (b : ℂ) * rs ν l (-1) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c4_p1 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 (1) = v3
      (0)
      (((71 : ℂ) / 98304) * cu ν ^ 4 * (a : ℂ) ^ 4 - ((1 : ℂ) / 256) * cu ν ^ 4 * (a : ℂ) ^
       2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 2) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 * (s : ℂ)
       ^ 3 + ((1 : ℂ) / 2) * cu ν * (s : ℂ) * rs ν l (1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 -
       ((3 : ℂ) / 8) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 - ((1 : ℂ) /
       4) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (s : ℂ) ^ 3 + ((1 : ℂ) / 16) *
       cu ν * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128) *
       cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128)
       * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 2)
       * cu ν * rs ν l (1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 32) *
       cu ν * rs ν l (-1) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 :
       ℂ) / 32) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 +
       ((1 : ℂ) / 64) * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 +
       ((1 : ℂ) / 128) * rs ν l (1) * rs ν l (3) * cu ν ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ
       : ℂ) ^ 2 + ((1 : ℂ) / 128) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2
       * (a : ℂ) ^ 2 + ((1 : ℂ) / 512) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3
       * (a : ℂ) ^ 2 + ((3 : ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (1) ^ 3
       * (a : ℂ) ^ 2 + ((15 : ℂ) / 512) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^
       3 * (a : ℂ) ^ 2)
      ((2 : ℂ) * I * (ρ : ℂ) * rs ν l (1) ^ 4 * (s : ℂ) ^ 4 + ((1 : ℂ) / 128) * I * (ρ : ℂ)
       * rs ν l (1) ^ 4 * (a : ℂ) ^ 4 + ((1 : ℂ) / 2) * I * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1)
       ^ 2 * (s : ℂ) ^ 4 - (3 : ℂ) * cu ν * I * (ρ : ℂ) * rs ν l (1) ^ 3 * (s : ℂ) ^ 4 + (2
       : ℂ) * I * (s : ℂ) * rs ν l (1) ^ 4 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 4 + (12 : ℂ) * I * (b :
       ℂ) * rs ν l (1) ^ 4 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 3 + (12 : ℂ) * I * rs ν l (1) ^ 4 * (b
       : ℂ) ^ 2 * (ρ : ℂ) ^ 3 * (s : ℂ) ^ 2 - ((31 : ℂ) / 24576) * I * rs ν l (1) * (ρ : ℂ)
       * cu ν ^ 3 * (a : ℂ) ^ 4 - ((1 : ℂ) / 512) * cu ν * I * (ρ : ℂ) * rs ν l (1) ^ 3 * (a
       : ℂ) ^ 4 + ((1 : ℂ) / 4) * I * rs ν l (1) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 4 + ((3 :
       ℂ) / 4) * I * (ρ : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((3 : ℂ) / 8) *
       I * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((15 : ℂ) / 2048) * I
       * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 4 - (9 : ℂ) * cu ν * I * (b : ℂ) *
       rs ν l (1) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 3 - (3 : ℂ) * cu ν * I * rs ν l (1) ^ 3 * (b
       : ℂ) ^ 2 * (ρ : ℂ) ^ 3 * (s : ℂ) ^ 2 - ((5 : ℂ) / 32) * cu ν * I * (ρ : ℂ) * rs ν l
       (1) ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 32) * I * (ρ : ℂ) * cu ν ^ 2 * rs ν
       l (1) ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 128) * I * rs ν l (1) * (ρ : ℂ) *
       cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * I * rs ν l (1) ^ 3 *
       (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 4) * I * rs ν l (-1) * rs ν l
       (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 8) * I * rs ν l (1) ^
       2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((3 : ℂ) / 2) * I *
       (b : ℂ) * (s : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 2) * I *
       rs ν l (-1) * (b : ℂ) * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 :
       ℂ) / 4) * cu ν * I * (b : ℂ) * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 -
       ((1 : ℂ) / 16) * cu ν * I * rs ν l (1) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2
       * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 16) * cu ν * I * rs ν l (-1) * rs ν l (1) ^ 2 * (a : ℂ) ^
       2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 4) * I * (b : ℂ) * (s : ℂ) * rs ν l (1) ^
       2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * I * rs ν l
       (1) * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 32) * cu
       ν * I * rs ν l (3) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((3 :
       ℂ) / 128) * I * (b : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ)
       ^ 2 - ((3 : ℂ) / 128) * I * rs ν l (1) * rs ν l (3) * (b : ℂ) * (s : ℂ) * cu ν ^ 2 *
       (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 8) * cu ν * I * rs ν l (1) * (b : ℂ) * (s : ℂ)
       * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 8) * cu ν * I * rs ν l
       (-1) * (b : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) /
       16) * cu ν * I * rs ν l (3) * (b : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (ρ :
       ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * I * rs ν l (1) * (b : ℂ) * (s : ℂ) * rs ν l (3) ^ 2
       * (a : ℂ) ^ 2 * (ρ : ℂ) ^ 2) := by
  rw [cS_succ _ 3, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (-((77 : ℂ) / 98304) * cu ν ^ 4 * (a : ℂ) ^ 4 + ((1 : ℂ) / 512) * cu ν ^ 4 * (a : ℂ) ^
      2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 2) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (s :
      ℂ) ^ 3 + ((1 : ℂ) / 2) * cu ν ^ 2 * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s :
      ℂ) ^ 2 - ((3 : ℂ) / 2) * cu ν * rs ν l (1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^
      2 - ((1 : ℂ) / 2) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 * (s : ℂ) ^ 3 - ((1 : ℂ)
      / 2) * cu ν * (s : ℂ) * rs ν l (1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 16) *
      cu ν * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 128) * cu
      ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 128) *
      cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((17 : ℂ) / 512)
      * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((3 : ℂ) / 32) *
      cu ν * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 - ((3 : ℂ) / 128) *
      rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 - ((1 : ℂ) / 32) *
      cu ν * rs ν l (-1) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 :
      ℂ) / 64) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 - ((1
      : ℂ) / 128) * rs ν l (1) * rs ν l (3) * cu ν ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ)
      ^ 2 - ((1 : ℂ) / 128) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a :
      ℂ) ^ 2 + ((1 : ℂ) / 512) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a :
      ℂ) ^ 2) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_c4_p3 (hν : ν ≠ 0) :
    cS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 (3) = v3
      (-((1 : ℂ) / 64) * I * (a : ℂ) * cu ν ^ 4 * (s : ℂ) ^ 3 + ((71 : ℂ) / 24576) * I * (s
       : ℂ) * cu ν ^ 4 * (a : ℂ) ^ 3 - ((1 : ℂ) / 6144) * I * rs ν l (5) * (b : ℂ) * (ρ : ℂ)
       * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * rs ν l (3) ^ 3 * (b :
       ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 128) * cu ν * I * (b : ℂ) * (ρ : ℂ) * rs ν l (3) ^
       3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 128) * I * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2
       * (a : ℂ) ^ 3 + ((1 : ℂ) / 256) * I * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a
       : ℂ) ^ 3 + ((1 : ℂ) / 512) * I * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ)
       ^ 3 + ((3 : ℂ) / 512) * I * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^
       3 + ((17 : ℂ) / 3072) * I * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 -
       ((9 : ℂ) / 128) * I * rs ν l (1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^
       2 - ((5 : ℂ) / 32) * I * (a : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (b : ℂ) ^ 2
       * (ρ : ℂ) ^ 2 - ((3 : ℂ) / 128) * I * rs ν l (3) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν
       ^ 3 * (s : ℂ) ^ 2 - ((1 : ℂ) / 8) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν
       l (3) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 4) * cu ν * I * (a : ℂ) * (s : ℂ) * rs ν l (3) ^
       3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ :
       ℂ) * rs ν l (3) ^ 3 * (s : ℂ) ^ 2 + ((1 : ℂ) / 8) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) *
       cu ν ^ 2 * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 8) * I * (a : ℂ) * (s : ℂ) * cu
       ν ^ 2 * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * cu ν * I * rs ν
       l (1) * (a : ℂ) * (s : ℂ) * rs ν l (3) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) /
       8) * I * rs ν l (1) * rs ν l (3) * (a : ℂ) * (s : ℂ) * cu ν ^ 2 * (b : ℂ) ^ 2 * (ρ :
       ℂ) ^ 2)
      (-((19 : ℂ) / 12288) * I * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 -
       ((3 : ℂ) / 1024) * I * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 3 -
       ((1 : ℂ) / 16) * cu ν * I * (a : ℂ) * rs ν l (3) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 -
       ((1 : ℂ) / 256) * cu ν * I * (b : ℂ) * (ρ : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 - ((1 :
       ℂ) / 512) * I * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 - ((1 :
       ℂ) / 1024) * I * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) /
       4096) * I * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) /
       12288) * I * rs ν l (5) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 - ((3 : ℂ) / 64)
       * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (s : ℂ) ^ 2 - ((3 :
       ℂ) / 64) * I * (a : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ)
       ^ 2 - ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * (s : ℂ) * rs ν l (3) ^ 3 * (b : ℂ) ^ 2 *
       (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (3) ^
       3 * (s : ℂ) ^ 2 + ((3 : ℂ) / 32) * I * (a : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2
       * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 64) * I * rs ν l (1) * (a : ℂ) * (b : ℂ) *
       (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 2 + ((5 : ℂ) / 64) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) *
       cu ν ^ 2 * rs ν l (3) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 64) * I * rs ν l (1) * rs ν l
       (3) * (a : ℂ) * (s : ℂ) * cu ν ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu
       ν * I * rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l (3) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2)
      (((1 : ℂ) / 2) * (a : ℂ) * (ρ : ℂ) * rs ν l (3) ^ 4 * (s : ℂ) ^ 3 + ((1 : ℂ) / 2) * (a
       : ℂ) * rs ν l (3) ^ 4 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 4 + ((3 : ℂ) / 32) * (b : ℂ) * rs ν l
       (3) ^ 4 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 32) * (ρ : ℂ) * (s : ℂ) * rs ν l (3)
       ^ 4 * (a : ℂ) ^ 3 - ((11 : ℂ) / 6144) * rs ν l (3) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 *
       (a : ℂ) ^ 3 - ((5 : ℂ) / 8) * cu ν * (a : ℂ) * (ρ : ℂ) * rs ν l (3) ^ 3 * (s : ℂ) ^ 3
       - ((1 : ℂ) / 1536) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 +
       ((1 : ℂ) / 32) * rs ν l (1) * (b : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 +
       ((1 : ℂ) / 32) * rs ν l (3) * (a : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 + ((1 : ℂ) /
       32) * rs ν l (-1) * (b : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ) /
       32) * (b : ℂ) * rs ν l (1) ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 :
       ℂ) / 128) * cu ν * (ρ : ℂ) * (s : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 + ((3 : ℂ) / 2) *
       (a : ℂ) * (b : ℂ) * rs ν l (3) ^ 4 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((3 : ℂ) / 2) * (a :
       ℂ) * (s : ℂ) * rs ν l (3) ^ 4 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((3 : ℂ) / 128) * cu ν *
       (b : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((5 : ℂ) / 768) * (b : ℂ) * cu
       ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + rs ν l (1) * (a : ℂ) * (b : ℂ) *
       rs ν l (3) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l
       (3) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 2) * (a : ℂ) * (b : ℂ) * rs ν l (1)
       ^ 2 * rs ν l (3) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 2) * (a : ℂ) * (s : ℂ)
       * rs ν l (1) ^ 2 * rs ν l (3) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 - ((7 : ℂ) / 8) * cu ν
       * (a : ℂ) * (s : ℂ) * rs ν l (3) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 - ((3 : ℂ) / 2) * cu
       ν * (a : ℂ) * (b : ℂ) * rs ν l (3) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 1536)
       * rs ν l (3) * rs ν l (5) * (b : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((1 : ℂ)
       / 64) * cu ν * rs ν l (3) * (b : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 +
       ((1 : ℂ) / 128) * cu ν * rs ν l (1) * (b : ℂ) * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 * (ρ :
       ℂ) ^ 2 + ((1 : ℂ) / 256) * rs ν l (1) * rs ν l (3) * (b : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 3
       * (ρ : ℂ) ^ 2 + ((5 : ℂ) / 32) * (a : ℂ) * (b : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (ρ :
       ℂ) ^ 2 * (s : ℂ) ^ 2 - ((11 : ℂ) / 32) * rs ν l (1) * rs ν l (3) * (a : ℂ) * (b : ℂ)
       * cu ν ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 8) * cu ν * rs ν l (1) * (a : ℂ)
       * (b : ℂ) * rs ν l (3) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 4) * cu ν * rs ν
       l (1) * (a : ℂ) * (s : ℂ) * rs ν l (3) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((1 : ℂ) /
       4) * cu ν * rs ν l (3) * (a : ℂ) * (b : ℂ) * rs ν l (1) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^
       2 + ((1 : ℂ) / 4) * cu ν * rs ν l (3) * (a : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 * (b : ℂ)
       ^ 2 * (ρ : ℂ) ^ 3) := by
  rw [cS_succ _ 3, solve_eq _ rfl (by rw [sr_ν]; exact hν) (by decide)]
  refine eq_v3 ?_ ?_ ?_
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_c4_p1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_c4_p1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (0) * Complex.I_sq
  · sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_c4_p1 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν, sr_b4 hν]
    linear_combination
      (-((1 : ℂ) / 16) * (b : ℂ) * rs ν l (3) ^ 4 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) /
      16) * (ρ : ℂ) * (s : ℂ) * rs ν l (3) ^ 4 * (a : ℂ) ^ 3 - ((3 : ℂ) / 32) * rs ν l (3) *
      (a : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 - ((1 : ℂ) / 32) * rs ν l (1) * (b : ℂ) *
      rs ν l (3) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * rs ν l (-1) * (b : ℂ) *
      rs ν l (3) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * (b : ℂ) * rs ν l
      (3) ^ 3 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 128) * cu ν * (ρ : ℂ) * (s : ℂ) * rs
      ν l (3) ^ 3 * (a : ℂ) ^ 3 + ((3 : ℂ) / 512) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l
      (3) ^ 2 * (a : ℂ) ^ 3 + ((19 : ℂ) / 2048) * rs ν l (3) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3
      * (a : ℂ) ^ 3 - ((7 : ℂ) / 32) * (a : ℂ) * (b : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (ρ :
      ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) * (b : ℂ) * rs ν l (3) ^ 2 *
      (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (-1) * (b : ℂ) * rs ν l (3)
      ^ 2 * (a : ℂ) ^ 3 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 8) * cu ν * (a : ℂ) * (b : ℂ) * rs ν l
      (3) ^ 3 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((3 : ℂ) / 8) * cu ν * (a : ℂ) * (s : ℂ) * rs ν
      l (3) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 3 + ((11 : ℂ) / 32) * rs ν l (1) * rs ν l (3) * (a
      : ℂ) * (b : ℂ) * cu ν ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a5 (hν : ν ≠ 0) :
    aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 5 =
      -(b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 4 * (s : ℂ) ^ 4 - (s : ℂ) * rs ν l (1) ^ 4 * (b : ℂ)
      ^ 4 * (ρ : ℂ) ^ 4 - (6 : ℂ) * rs ν l (1) ^ 4 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 3
      - (6 : ℂ) * rs ν l (1) ^ 4 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 * (s : ℂ) ^ 2 - ((3 : ℂ) / 16)
      * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 256) * (b : ℂ)
      * (ρ : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 4 + (2 : ℂ) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l
      (1) ^ 3 * (s : ℂ) ^ 4 + (2 : ℂ) * cu ν * rs ν l (1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 *
      (s : ℂ) ^ 2 + (6 : ℂ) * cu ν * rs ν l (1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^
      3 - ((49 : ℂ) / 49152) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 - ((5
      : ℂ) / 1024) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 4 - ((3 : ℂ)
      / 4) * (s : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((3 : ℂ) /
      8) * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 2) *
      rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 4 - ((1 : ℂ) / 2) * (b : ℂ) * (ρ
      : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (s : ℂ) ^ 4 - ((1 : ℂ) / 8) * rs ν l (-1) * rs ν l
      (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 16) * rs ν l (1) ^ 2 *
      rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * rs
      ν l (3) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 1024) * cu ν * (b :
      ℂ) * (ρ : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 4 - ((1 : ℂ) / 1024) * (b : ℂ) * (ρ : ℂ) *
      cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 4 - ((1 : ℂ) / 1024) * (b : ℂ) * (ρ : ℂ) * cu ν
      ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 4 - ((1 : ℂ) / 2048) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2
      * rs ν l (-3) ^ 2 * (a : ℂ) ^ 4 + ((1 : ℂ) / 32) * cu ν * rs ν l (-1) ^ 3 * (a : ℂ) ^
      2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 64) * cu ν * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 *
      (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 512) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^
      3 * (a : ℂ) ^ 4 + ((1 : ℂ) / 1024) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 * (a :
      ℂ) ^ 4 + ((1 : ℂ) / 49152) * rs ν l (5) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 +
      ((7 : ℂ) / 8192) * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 + ((19 :
      ℂ) / 49152) * rs ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 + ((37 : ℂ) /
      16384) * rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 - ((3 : ℂ) / 128) *
      (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 :
      ℂ) / 4) * rs ν l (-1) * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ)
      ^ 2 - ((1 : ℂ) / 8) * (s : ℂ) * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b :
      ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * (s : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 2
      * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) * rs ν l (3) ^ 2 * (a
      : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * rs ν l (3) * rs ν l (1)
      ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * (b : ℂ) * (ρ :
      ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 64) * rs ν l (-1) * (b :
      ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l
      (1) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 32) * cu
      ν * rs ν l (-1) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ)
      / 64) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 +
      ((1 : ℂ) / 128) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^
      2 + ((3 : ℂ) / 16) * cu ν * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ
      : ℂ) ^ 2 + ((3 : ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 2 *
      (s : ℂ) ^ 2 + ((3 : ℂ) / 128) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b
      : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((5 : ℂ) / 32) * cu ν * (s : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^
      2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((5 : ℂ) / 256) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν
      l (3) ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((7 : ℂ) / 128) * rs ν l (1) * (b : ℂ) * (ρ :
      ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((11 : ℂ) / 64) * cu ν * (b : ℂ) * (ρ : ℂ)
      * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((15 : ℂ) / 256) * (b : ℂ) * (ρ : ℂ) *
      cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l
      (1) * (s : ℂ) * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) /
      32) * cu ν * rs ν l (3) * (s : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ :
      ℂ) ^ 2 + ((3 : ℂ) / 32) * cu ν * rs ν l (1) * (s : ℂ) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2
      * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((3 : ℂ) / 32) * cu ν * rs ν l (-1) * (s : ℂ) * rs ν l
      (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 := by
  rw [aS_succ' _ 4]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_c4_p1 hν, sr_c4_p3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν,
      sr_b4 hν]
  linear_combination
    (-((1 : ℂ) / 256) * cu ν ^ 4 * (a : ℂ) ^ 2 * (s : ℂ) ^ 3 + ((71 : ℂ) / 98304) * (s : ℂ) *
    cu ν ^ 4 * (a : ℂ) ^ 4 + (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 4 * (s : ℂ) ^ 4 + (s : ℂ) * rs
    ν l (1) ^ 4 * (b : ℂ) ^ 4 * (ρ : ℂ) ^ 4 + (6 : ℂ) * rs ν l (1) ^ 4 * (b : ℂ) ^ 2 * (ρ :
    ℂ) ^ 2 * (s : ℂ) ^ 3 + (6 : ℂ) * rs ν l (1) ^ 4 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 * (s : ℂ) ^
    2 + ((1 : ℂ) / 256) * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 4 + ((3 : ℂ) / 16)
    * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((37 : ℂ) / 16384) * rs ν l
    (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 - ((19 : ℂ) / 49152) * rs ν l (1) * (b
    : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 - ((9 : ℂ) / 2) * cu ν * rs ν l (1) ^ 3 * (b :
    ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 3 - ((7 : ℂ) / 8192) * rs ν l (-3) * (b : ℂ) * (ρ : ℂ)
    * cu ν ^ 3 * (a : ℂ) ^ 4 - ((3 : ℂ) / 2) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 *
    (s : ℂ) ^ 4 - ((3 : ℂ) / 2) * cu ν * rs ν l (1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 * (s :
    ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (-1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^
    3 - ((1 : ℂ) / 64) * cu ν * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 -
    ((1 : ℂ) / 512) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 4 - ((1 : ℂ) /
    1024) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 4 - ((1 : ℂ) / 49152) * rs
    ν l (5) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 + ((1 : ℂ) / 4) * (b : ℂ) * (ρ : ℂ)
    * cu ν ^ 2 * rs ν l (1) ^ 2 * (s : ℂ) ^ 4 + ((1 : ℂ) / 8) * rs ν l (1) * (b : ℂ) * (ρ :
    ℂ) * cu ν ^ 3 * (s : ℂ) ^ 4 + ((1 : ℂ) / 8) * rs ν l (-1) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2
    * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 16) * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (a :
    ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 64) * cu ν * rs ν l (3) ^ 3 * (a : ℂ) ^
    2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 + ((1 : ℂ) / 1024) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (3)
    ^ 3 * (a : ℂ) ^ 4 + ((1 : ℂ) / 1024) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 *
    (a : ℂ) ^ 4 + ((1 : ℂ) / 1024) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a :
    ℂ) ^ 4 + ((1 : ℂ) / 2048) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 4
    + ((3 : ℂ) / 4) * (s : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 +
    ((3 : ℂ) / 8) * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 4 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((5 :
    ℂ) / 1024) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 4 + ((49 : ℂ) /
    49152) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 4 - ((13 : ℂ) / 512) * rs
    ν l (1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((7 : ℂ) / 256) *
    (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((5 : ℂ) /
    32) * cu ν * (s : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((5 :
    ℂ) / 64) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 :
    ℂ) / 32) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3
    : ℂ) / 256) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2
    - ((3 : ℂ) / 512) * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^
    2 - ((1 : ℂ) / 8) * cu ν * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ :
    ℂ) ^ 2 - ((1 : ℂ) / 32) * cu ν * rs ν l (1) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^
    3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 32) * cu ν * rs ν l (-1) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 *
    (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 64) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (-1)
    ^ 2 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 64) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 *
    (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 4) * rs ν l (-1) * (s : ℂ) * rs ν l
    (1) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 8) * (s : ℂ) * rs ν l (1)
    ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν
    * (s : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) *
    rs ν l (-1) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 + ((1 : ℂ) / 32)
    * (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 :
    ℂ) / 64) * cu ν * rs ν l (1) * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3
    + ((1 : ℂ) / 64) * cu ν * rs ν l (3) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 * (ρ :
    ℂ) ^ 3 + ((1 : ℂ) / 64) * cu ν * (b : ℂ) * (ρ : ℂ) * rs ν l (3) ^ 3 * (a : ℂ) ^ 2 * (s :
    ℂ) ^ 2 - ((3 : ℂ) / 32) * cu ν * rs ν l (1) * (s : ℂ) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 2 *
    (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * cu ν * rs ν l (-1) * (s : ℂ) * rs ν l (1) ^
    2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν * rs ν l (1) * (s :
    ℂ) * rs ν l (3) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 32) * cu ν *
    rs ν l (3) * (s : ℂ) * rs ν l (1) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 :
    ℂ) / 128) * rs ν l (1) * rs ν l (3) * (s : ℂ) * cu ν ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 *
    (ρ : ℂ) ^ 2) * Complex.I_sq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b5 (hν : ν ≠ 0) :
    bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 5 =
      -((1153 : ℂ) / 2359296) * I * cu ν ^ 4 * (a : ℂ) ^ 5 + ((5 : ℂ) / 4096) * I * cu ν ^ 4
      * (a : ℂ) ^ 3 * (s : ℂ) ^ 2 - ((1 : ℂ) / 4) * I * (a : ℂ) * rs ν l (-1) ^ 4 * (b : ℂ)
      ^ 4 * (ρ : ℂ) ^ 4 - ((1 : ℂ) / 16) * I * rs ν l (-1) ^ 4 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 *
      (ρ : ℂ) ^ 2 - I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 4 * (s : ℂ) ^ 3 - ((17 :
      ℂ) / 1024) * I * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2
      - ((9 : ℂ) / 4) * I * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 4 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3
      - ((7 : ℂ) / 2) * I * (a : ℂ) * rs ν l (-1) ^ 4 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ)
      ^ 2 - ((5 : ℂ) / 1024) * I * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 *
      (ρ : ℂ) ^ 2 - ((1 : ℂ) / 16) * I * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 4 * (a
      : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * I * rs ν l (1) ^ 3 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ
      : ℂ) ^ 2 - ((1 : ℂ) / 64) * I * rs ν l (1) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 * (b : ℂ) ^
      2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 64) * I * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3
      * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 512) * I * cu ν ^ 2 * rs ν l (1) ^ 2 * (a :
      ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 512) * I * cu ν ^ 2 * rs ν l (3) ^ 2 *
      (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128) * cu ν * I * rs ν l (-3) ^ 3
      * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 256) * cu ν * I * rs ν l (-1) ^
      3 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((103 : ℂ) / 4096) * I * rs ν l (-1) *
      (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 - ((31 : ℂ) / 4096) * I * rs ν l
      (1) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 - ((21 : ℂ) / 8) * cu ν * I
      * (a : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((9 : ℂ) / 8)
      * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * rs ν l (-1) ^ 3 * (s : ℂ) ^ 3 - ((5 : ℂ) /
      8) * cu ν * I * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((5
      : ℂ) / 256) * I * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (-1) ^ 2 * (a : ℂ) ^
      3 - ((5 : ℂ) / 512) * I * rs ν l (-1) * rs ν l (-3) * cu ν ^ 2 * (a : ℂ) ^ 3 * (b : ℂ)
      ^ 2 * (ρ : ℂ) ^ 2 - ((5 : ℂ) / 512) * I * rs ν l (-3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) *
      cu ν ^ 3 * (a : ℂ) ^ 3 - ((3 : ℂ) / 4) * I * rs ν l (1) * (a : ℂ) * rs ν l (-1) ^ 3 *
      (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 8) * cu ν * I * (a : ℂ) * rs ν l
      (1) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((3 : ℂ) / 128) * cu ν * I * (b :
      ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (1) ^ 3 * (a : ℂ) ^ 3 - ((3 : ℂ) / 128) * cu ν * I *
      (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (a : ℂ) ^ 3 - ((1 : ℂ) / 2) * I * rs ν
      l (1) * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) /
      4) * I * (a : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (b : ℂ) ^ 3 * (ρ : ℂ)
      ^ 3 - ((1 : ℂ) / 4) * I * (a : ℂ) * rs ν l (1) ^ 2 * rs ν l (-1) ^ 2 * (b : ℂ) ^ 2 *
      (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) *
      rs ν l (1) ^ 3 * (s : ℂ) ^ 3 - ((1 : ℂ) / 8) * cu ν * I * (a : ℂ) * (s : ℂ) * rs ν l
      (1) ^ 3 * (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 16) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ)
      * cu ν ^ 2 * rs ν l (-1) ^ 2 * (s : ℂ) ^ 3 - ((1 : ℂ) / 64) * cu ν * I * rs ν l (-1) *
      rs ν l (1) ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 128) * I * (b :
      ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (a : ℂ) ^ 3 - ((1 : ℂ) / 256) *
      cu ν * I * rs ν l (1) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 -
      ((1 : ℂ) / 256) * cu ν * I * rs ν l (3) * rs ν l (-1) ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2
      * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 512) * I * rs ν l (1) * rs ν l (3) * cu ν ^ 2 * (a : ℂ) ^ 3
      * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 512) * I * rs ν l (1) * rs ν l (-1) * cu ν ^
      2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 512) * I * rs ν l (3) * rs ν
      l (-1) * cu ν ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - ((1 : ℂ) / 512) * I * (b
      : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 2 * rs ν l (3) ^ 2 * (a : ℂ) ^ 3 - ((1 : ℂ) / 2048)
      * I * rs ν l (3) * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * cu ν ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) /
      16) * I * rs ν l (1) * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 + ((1 : ℂ)
      / 16) * I * (a : ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 2 * rs ν l (1) ^ 2 * (s : ℂ) ^ 3 +
      ((1 : ℂ) / 128) * cu ν * I * rs ν l (-1) * rs ν l (-3) ^ 2 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2
      * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 128) * cu ν * I * (b : ℂ) * (ρ : ℂ) * (s : ℂ) * rs ν l (-3)
      ^ 3 * (a : ℂ) ^ 3 + ((1 : ℂ) / 256) * cu ν * I * rs ν l (-3) * rs ν l (-1) ^ 2 * (a :
      ℂ) ^ 3 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 + ((1 : ℂ) / 512) * I * (b : ℂ) * (ρ : ℂ) * (s : ℂ)
      * cu ν ^ 2 * rs ν l (-3) ^ 2 * (a : ℂ) ^ 3 + ((3 : ℂ) / 16) * I * rs ν l (-1) * (a :
      ℂ) * (b : ℂ) * (ρ : ℂ) * cu ν ^ 3 * (s : ℂ) ^ 3 - ((3 : ℂ) / 8) * cu ν * I * rs ν l
      (1) * (a : ℂ) * rs ν l (-1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 - ((1 : ℂ) /
      8) * cu ν * I * rs ν l (1) * (a : ℂ) * (s : ℂ) * rs ν l (-1) ^ 2 * (b : ℂ) ^ 3 * (ρ :
      ℂ) ^ 3 - ((1 : ℂ) / 8) * cu ν * I * rs ν l (-1) * (a : ℂ) * (s : ℂ) * rs ν l (1) ^ 2 *
      (b : ℂ) ^ 3 * (ρ : ℂ) ^ 3 - ((1 : ℂ) / 8) * cu ν * I * rs ν l (-1) * (a : ℂ) * rs ν l
      (1) ^ 2 * (b : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
  rw [bS_succ' _ 4]
  sr_simp [sr_C_pp, sr_C_pq, sr_C_py, sr_C_qp, sr_C_qq, sr_C_qy, sr_C_yp, sr_C_yq,
      sr_C_yy, sr_Ap_pp, sr_Ap_pq, sr_Ap_py, sr_Ap_qp, sr_Ap_qq, sr_Ap_qy, sr_Ap_yp, sr_Ap_yq,
      sr_Ap_yy, sr_Am_pp, sr_Am_pq, sr_Am_py, sr_Am_qp, sr_Am_qq, sr_Am_qy, sr_Am_yp, sr_Am_yq,
      sr_Am_yy, sr_c0_m5, sr_c0_m3, sr_c0_m1, sr_c0_p1, sr_c0_p3, sr_c0_p5, sr_c1_m7, sr_c1_m5,
      sr_c1_m3 hν, sr_c1_m1 hν, sr_c1_p1 hν, sr_c1_p3 hν, sr_c1_p5, sr_c1_p7, sr_c2_m7, sr_c2_m5 hν,
      sr_c2_m3 hν, sr_c2_m1 hν, sr_c2_p1 hν, sr_c2_p3 hν, sr_c2_p5 hν, sr_c2_p7, sr_c3_m5 hν,
      sr_c3_m3 hν, sr_c3_m1 hν, sr_c3_p1 hν, sr_c3_p3 hν, sr_c3_p5 hν, sr_c4_m3 hν, sr_c4_m1 hν,
      sr_c4_p1 hν, sr_c4_p3 hν, sr_a1, sr_b1, sr_a2 hν, sr_b2 hν, sr_a3 hν, sr_b3 hν, sr_a4 hν,
      sr_b4 hν, sr_a5 hν]
  linear_combination
    (0) * Complex.I_sq


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a1_re :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1).re =
      -s := by
  rw [sr_a1]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a1_im :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1).im =
      0 := by
  rw [sr_a1]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b1_re :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1).re =
      0 := by
  rw [sr_b1]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b1_im :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1).im =
      -(a / 4) := by
  rw [sr_b1]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a2_re (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2).re =
      (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * s := by
  rw [sr_a2 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a2_im (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2).im =
      -(ν⁻¹ * a ^ 2 / 64) - (ν⁻¹ * s ^ 2 / 2) + (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * s := by
  rw [sr_a2 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b2_re (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2).re =
      -(ν⁻¹ * a * s / 4) + ((l ^ 2 + ν ^ 2)⁻¹ * a * b * ν * ρ / 4) := by
  rw [sr_b2 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b2_im (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2).im =
      (l ^ 2 + ν ^ 2)⁻¹ * a * b * l * ρ / 4 := by
  rw [sr_b2 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a3_re (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3).re =
      ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * a ^ 2 / 64 - ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * s ^ 2
      + (3 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν * ρ * a ^ 2 / 64) - (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2
      * a ^ 2 * l ^ 2 / 16) + (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * ν ^ 2 / 16) - s * (l ^ 2 + ν
      ^ 2)⁻¹ ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 + s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 - b * ρ
      * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * l ^ 2 * s ^ 2 + b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * ν ^ 2 * s ^ 2 := by
  rw [sr_a3 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a3_im (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3).im =
      3 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * a ^ 2 / 64 + ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * s
      ^ 2 - (ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * l * ρ * a ^ 2 / 64) - (b * l * ν * ρ * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * a ^ 2 / 8) - 2 * l * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ρ ^ 2 - 2 * b * l * ν
      * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * s ^ 2 := by
  rw [sr_a3 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b3_re (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3).re =
      ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * a * b * l * ρ * s / 2 - (a * l * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 *
      ρ ^ 2 / 2) - a * b * l * ν * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 := by
  rw [sr_b3 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b3_im (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3).im =
      7 * ν⁻¹ ^ 2 * a ^ 3 / 1024 - (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * a * b * ν * ρ * s / 4) - (a * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 4) + (a * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2
      / 4) - (a * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * l ^ 2 / 2) + (a * b * ρ * s * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * ν ^ 2 / 2) := by
  rw [sr_b3 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a4_re (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4).re =
      -(3 * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * s * ν⁻¹ ^ 2 * a ^ 2 / 256) + (3 * (l ^ 2 + 9 * ν ^ 2)⁻¹
      * b * l * ρ * s * ν⁻¹ ^ 2 * a ^ 2 / 256) - (ν⁻¹ * l * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^
      2 * ρ ^ 2 / 32) + 3 * ν⁻¹ * l * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ρ ^ 2 * s ^ 2 + 3 * ν⁻¹ *
      b * l * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * s ^ 3 - (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^
      2)⁻¹ * l * ν * a ^ 2 * b ^ 2 * ρ ^ 2 / 16) - (3 * ν⁻¹ * l * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a
      ^ 2 * b ^ 2 * ρ ^ 2 / 32) - (3 * ν⁻¹ * b * l * ν * ρ * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 /
      32) + (3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 16) - (5 * l * (l ^ 2 + ν ^
      2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 16) + (3 * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^
      2 * l ^ 3 / 16) - (9 * b * l * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^ 2 / 16) + s * (l ^
      2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 3 * ρ ^ 3 - 3 * l * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 2 *
      ρ ^ 3 + 3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 * s ^ 2 - 9 * l * (l ^ 2 + ν ^ 2)⁻¹
      ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 2 + b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l ^ 3 * s ^ 3 - 3 * b *
      l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 2 * s ^ 3 := by
  rw [sr_a4 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a4_im (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4).im =
      31 * ν⁻¹ ^ 3 * a ^ 4 / 49152 + (3 * ν⁻¹ ^ 3 * a ^ 2 * s ^ 2 / 256) - (ν⁻¹ ^ 3 * s ^ 4 / 8) -
      (3 * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * s * ν⁻¹ ^ 2 * a ^ 2 / 256) + (9 * (l ^ 2 + 9 * ν ^ 2)⁻¹ *
      b * ν * ρ * s * ν⁻¹ ^ 2 * a ^ 2 / 256) - (5 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l
      ^ 2 * ρ ^ 2 / 64) + (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 64) - (ν⁻¹
      * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * l ^ 2 / 8) + (ν⁻¹ * b * ρ * s * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * a ^ 2 * ν ^ 2 / 8) - (3 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^
      2 / 2) + (3 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 2 / 2) - (3 * ν⁻¹ * b
      * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * l ^ 2 * s ^ 3 / 2) + (3 * ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 *
      ν ^ 2 * s ^ 3 / 2) + (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * a ^ 2 * b ^ 2 * l ^ 2
      * ρ ^ 2 / 64) - (3 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * a ^ 2 * b ^ 2 * ν ^ 2 *
      ρ ^ 2 / 64) + (ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 64) - (9 *
      ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 64) + (ν⁻¹ * b * ρ * s * (l
      ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * l ^ 2 / 64) - (9 * ν⁻¹ * b * ρ * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^
      2 * a ^ 2 * ν ^ 2 / 64) + (7 * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 16)
      - ((l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 16) + (9 * b * ν * ρ * s * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 3 * a ^ 2 * l ^ 2 / 16) - (3 * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^ 3 /
      16) + 3 * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 2 * ρ ^ 3 - s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 *
      b ^ 3 * ν ^ 3 * ρ ^ 3 + 9 * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 2 - 3 * (l
      ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 2 + 3 * b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l
      ^ 2 * s ^ 3 - b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 3 * s ^ 3 := by
  rw [sr_a4 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b4_re (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4).re =
      11 * s * ν⁻¹ ^ 3 * a ^ 3 / 1024 - (a * ν⁻¹ ^ 3 * s ^ 3 / 16) - (5 * (l ^ 2 + ν ^ 2)⁻¹ * b * ν
      * ρ * ν⁻¹ ^ 2 * a ^ 3 / 512) - (9 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 2 * a ^ 3 /
      1024) - (ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * l ^ 2 / 128) + (ν⁻¹ * b * ρ * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 2 * a ^ 3 * ν ^ 2 / 128) - (3 * ν⁻¹ * a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * l ^ 2
      * ρ ^ 2 / 4) + (ν⁻¹ * a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 2) - (7 * ν⁻¹ *
      a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * l ^ 2 * s ^ 2 / 8) + (7 * ν⁻¹ * a * b * ρ * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * ν ^ 2 * s ^ 2 / 8) + (ν⁻¹ * b * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * l ^ 2 /
      256) - (9 * ν⁻¹ * b * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * ν ^ 2 / 256) + (3 * b * ν * ρ *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * l ^ 2 / 64) - (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * ν ^ 3 /
      64) + (3 * a * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 2 * ρ ^ 3 / 4) - (a * (l ^ 2 + ν ^ 2)⁻¹
      ^ 3 * b ^ 3 * ν ^ 3 * ρ ^ 3 / 4) + 4 * a * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 2 * ρ ^
      2 - a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 + (9 * a * b * ν * ρ * (l ^ 2 + ν ^
      2)⁻¹ ^ 3 * l ^ 2 * s ^ 2 / 4) - (3 * a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 3 * s ^ 2 / 4) :=
          by
  rw [sr_b4 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b4_im (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4).im =
      -(7 * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 2 * a ^ 3 / 512) - (7 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b
      * l * ρ * ν⁻¹ ^ 2 * a ^ 3 / 1024) - (ν⁻¹ * b * l * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 / 64)
      + (3 * ν⁻¹ * a * l * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ρ ^ 2 / 4) + (5 * ν⁻¹ * a * b * l
      * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * s ^ 2 / 4) - (3 * ν⁻¹ * b * l * ν * ρ * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 2 * a ^ 3 / 128) + (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * l ^ 3 / 64) - (3 * b * l *
      ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * ν ^ 2 / 64) + (a * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 3 *
      ρ ^ 3 / 4) - (3 * a * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 2 * ρ ^ 3 / 4) + (3 * a * s * (l
      ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 / 2) - (7 * a * l * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^
      2 * ν ^ 2 * ρ ^ 2 / 2) + (3 * a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l ^ 3 * s ^ 2 / 4) - (9 * a
      * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 2 * s ^ 2 / 4) := by
  rw [sr_b4 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a5_re (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 5).re =
      -(23 * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * a ^ 4 / 12288) + (9 * (l ^ 2 + ν ^ 2)⁻¹ * b *
      ν * ρ * ν⁻¹ ^ 3 * a ^ 2 * s ^ 2 / 128) - ((l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * s ^ 4 / 2)
      - (91 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * a ^ 4 / 16384) + (3 * (l ^ 2 + 9 * ν ^
      2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * a ^ 2 * s ^ 2 / 128) + (5 * (l ^ 2 + 25 * ν ^ 2)⁻¹ * b * ν * ρ *
      ν⁻¹ ^ 3 * a ^ 4 / 49152) + (3 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 * l ^ 2 / 512)
      - (3 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 * ν ^ 2 / 512) + (3 * s * ν⁻¹ ^ 2 * (l
      ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 128) - (3 * s * ν⁻¹ ^ 2 * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 128) - (19 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^
      2 * a ^ 2 * l ^ 2 * s ^ 2 / 256) + (19 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * ν ^
      2 * s ^ 2 / 256) + (b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * l ^ 2 * s ^ 4 / 2) - (b * ρ *
      ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * ν ^ 2 * s ^ 4 / 2) + (3 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 2 * a ^ 4 * l ^ 2 / 2048) - (27 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 *
      ν ^ 2 / 2048) - (3 * s * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 /
      128) + (27 * s * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 128) -
      (5 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * l ^ 2 * s ^ 2 / 256) + (45 * b * ρ
      * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * ν ^ 2 * s ^ 2 / 256) + (3 * ν⁻¹ * b * ν * ρ *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 * l ^ 2 / 1024) - (ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 *
      ν ^ 3 / 1024) + (3 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * l ^ 2 * ρ ^ 3 / 64) -
      (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * ν ^ 3 * ρ ^ 3 / 64) - (3 * ν⁻¹ * ν * s * (l ^ 2
      + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 32) + (ν⁻¹ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^
      2 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 32) - (15 * ν⁻¹ * b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * l ^
      2 * s ^ 2 / 64) + (5 * ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^ 3 * s ^ 2 / 64) - 6 *
      ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 2 * ρ ^ 3 * s ^ 2 + 2 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹
      ^ 3 * b ^ 3 * ν ^ 3 * ρ ^ 3 * s ^ 2 - 18 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 2 * ρ
      ^ 2 * s ^ 3 + 6 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 3 - 6 * ν⁻¹ * b *
      ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l ^ 2 * s ^ 4 + 2 * ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^
      3 * s ^ 4 + (5 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 3 * l ^
      2 * ρ ^ 3 / 64) - (3 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 3 * ν
      ^ 3 * ρ ^ 3 / 64) + (5 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 *
      b ^ 2 * l ^ 2 * ρ ^ 2 / 32) - (3 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a
      ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 32) + (7 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^
      2 * a ^ 2 * b ^ 3 * l ^ 2 * ρ ^ 3 / 64) - (9 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹
      ^ 2 * a ^ 2 * b ^ 3 * ν ^ 3 * ρ ^ 3 / 64) + (7 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * ν * s * (l ^ 2 + 9
      * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 32) - (9 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * s * (l ^
      2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 32) + (9 * ν⁻¹ * b * ν * ρ * (l ^ 2 + 9
      * ν ^ 2)⁻¹ ^ 3 * a ^ 4 * l ^ 2 / 1024) - (27 * ν⁻¹ * b * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 4
      * ν ^ 3 / 1024) + (9 * ν⁻¹ * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * l ^ 2 * ρ ^ 3 /
      64) - (27 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * ν ^ 3 * ρ ^ 3 / 64) + (9 * ν⁻¹ *
      ν * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 32) - (27 * ν⁻¹ * s * (l ^
      2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 32) + (9 * ν⁻¹ * b * ν * ρ * (l ^ 2 + 9
      * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * l ^ 2 * s ^ 2 / 64) - (27 * ν⁻¹ * b * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 *
      a ^ 2 * ν ^ 3 * s ^ 2 / 64) - (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * l ^ 4 / 256) + (3 * b *
      ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * l ^ 2 * ν ^ 2 / 128) - (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a
      ^ 4 * ν ^ 4 / 256) - (3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * l ^ 4 * ρ ^ 3 / 8) + (l ^ 2
      + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * l ^ 2 * ν ^ 2 * ρ ^ 3 - ((l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^
      3 * ν ^ 4 * ρ ^ 3 / 8) - (9 * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * l ^ 4 * ρ ^ 2 / 8) +
      (17 * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * l ^ 2 * ν ^ 2 * ρ ^ 2 / 4) - (5 * s * (l ^ 2
      + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * ν ^ 4 * ρ ^ 2 / 8) - (3 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^
      2 * l ^ 4 * s ^ 2 / 8) + (9 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * l ^ 2 * ν ^ 2 * s ^ 2 /
      4) - (3 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * ν ^ 4 * s ^ 2 / 8) - s * (l ^ 2 + ν ^ 2)⁻¹ ^
      4 * b ^ 4 * l ^ 4 * ρ ^ 4 + 6 * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * l ^ 2 * ν ^ 2 * ρ ^ 4 - s
      * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * ν ^ 4 * ρ ^ 4 - 6 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l ^ 4 *
      ρ ^ 3 * s ^ 2 + 36 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l ^ 2 * ν ^ 2 * ρ ^ 3 * s ^ 2 - 6 * (l ^
      2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * ν ^ 4 * ρ ^ 3 * s ^ 2 - 6 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * l ^ 4 *
      ρ ^ 2 * s ^ 3 + 36 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * l ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 3 - 6 * (l ^
      2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * ν ^ 4 * ρ ^ 2 * s ^ 3 - b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 4 * s ^
      4 + 6 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 2 * ν ^ 2 * s ^ 4 - b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4
      * ν ^ 4 * s ^ 4 := by
  rw [sr_a5 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_a5_im (hν : ν ≠ 0) :
    (aS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 5).im =
      -(65 * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 3 * a ^ 4 / 24576) - (5 * (l ^ 2 + ν ^ 2)⁻¹ * b *
      l * ρ * ν⁻¹ ^ 3 * a ^ 2 * s ^ 2 / 128) + ((l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 3 * s ^ 4 / 2)
      + (7 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 3 * a ^ 4 / 49152) - ((l ^ 2 + 9 * ν ^ 2)⁻¹ *
      b * l * ρ * ν⁻¹ ^ 3 * a ^ 2 * s ^ 2 / 128) - ((l ^ 2 + 25 * ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 3 * a
      ^ 4 / 49152) + (b * l * ν * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 / 128) + (3 * l * ν *
      s * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ρ ^ 2 / 64) - (11 * b * l * ν * ρ * ν⁻¹
      ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 128) + b * l * ν * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * s ^ 4 + (3 * b * l * ν * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 / 1024) -
      (9 * l * ν * s * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ρ ^ 2 / 64) - (15 * b *
      l * ν * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 128) + (3 * ν⁻¹ * b * ρ * (l
      ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 * l ^ 3 / 1024) - (9 * ν⁻¹ * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a
      ^ 4 * ν ^ 2 / 1024) + (7 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * l ^ 3 * ρ ^ 3 / 64) -
      (5 * ν⁻¹ * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * ν ^ 2 * ρ ^ 3 / 64) + (17 * ν⁻¹ * s *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 32) - (27 * ν⁻¹ * l * s * (l ^ 2 + ν ^
      2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 32) + (17 * ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a
      ^ 2 * l ^ 3 * s ^ 2 / 64) - (51 * ν⁻¹ * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^ 2 * s
      ^ 2 / 64) + 2 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 3 * ρ ^ 3 * s ^ 2 - 6 * ν⁻¹ * l * (l
      ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 2 * ρ ^ 3 * s ^ 2 + 6 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 *
      l ^ 3 * ρ ^ 2 * s ^ 3 - 18 * ν⁻¹ * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 3 +
      2 * ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l ^ 3 * s ^ 4 - 6 * ν⁻¹ * b * l * ρ * (l ^ 2 + ν ^
      2)⁻¹ ^ 3 * ν ^ 2 * s ^ 4 - (ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^
      3 * l ^ 3 * ρ ^ 3 / 64) + (7 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2
      * b ^ 3 * ν ^ 2 * ρ ^ 3 / 64) - (ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^
      2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 32) + (7 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * l * s * (l ^ 2 + ν ^ 2)⁻¹
      ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 32) - (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^
      2 * a ^ 2 * b ^ 3 * l ^ 3 * ρ ^ 3 / 64) + (15 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * l * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 2 * a ^ 2 * b ^ 3 * ν ^ 2 * ρ ^ 3 / 64) - (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * s * (l ^ 2 + 9 * ν
      ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 32) + (15 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * l * s * (l
      ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 32) - (ν⁻¹ * b * ρ * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 3 * a ^ 4 * l ^ 3 / 1024) + (27 * ν⁻¹ * b * l * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 4 *
      ν ^ 2 / 1024) - (ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * l ^ 3 * ρ ^ 3 / 64) + (27 *
      ν⁻¹ * l * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * ν ^ 2 * ρ ^ 3 / 64) - (ν⁻¹ * s * (l ^ 2
      + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 32) + (27 * ν⁻¹ * l * s * (l ^ 2 + 9 * ν
      ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 32) - (ν⁻¹ * b * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 *
      a ^ 2 * l ^ 3 * s ^ 2 / 64) + (27 * ν⁻¹ * b * l * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^
      2 * s ^ 2 / 64) - (b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * l ^ 3 / 64) + (b * l * ρ * (l ^
      2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * ν ^ 3 / 64) - ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * l ^ 3 * ρ
      ^ 3 + (l * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * ν ^ 3 * ρ ^ 3 / 2) - (7 * ν * s * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 2) + (5 * l * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2
      * b ^ 2 * ν ^ 3 * ρ ^ 2 / 2) - (3 * b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * l ^ 3 * s ^ 2
      / 2) + (3 * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * ν ^ 3 * s ^ 2 / 2) - 4 * ν * s * (l ^
      2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * l ^ 3 * ρ ^ 4 + 4 * l * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * ν ^ 3 *
      ρ ^ 4 - 24 * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l ^ 3 * ρ ^ 3 * s ^ 2 + 24 * l * (l ^ 2 + ν ^
      2)⁻¹ ^ 4 * b ^ 3 * ν ^ 3 * ρ ^ 3 * s ^ 2 - 24 * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * l ^ 3 * ρ
      ^ 2 * s ^ 3 + 24 * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 3 - 4 * b * ν * ρ *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 3 * s ^ 4 + 4 * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * ν ^ 3 * s ^ 4
          := by
  rw [sr_a5 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b5_re (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 5).re =
      -(67 * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * s * ν⁻¹ ^ 3 * a ^ 3 / 2048) + ((l ^ 2 + ν ^ 2)⁻¹ * a *
      b * l * ρ * ν⁻¹ ^ 3 * s ^ 3 / 4) - (21 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * l * ρ * s * ν⁻¹ ^ 3 * a ^
      3 / 2048) + (15 * l * ν * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ρ ^ 2 / 512) + (3
      * b * l * ν * ρ * s * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 / 128) + (a * b * l * ν * ρ *
      ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * s ^ 3 / 4) + (7 * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹
      * l * ν * ν⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ρ ^ 2 / 256) + (9 * l * ν * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ρ ^ 2 / 512) - (3 * b * l * ν * ρ * s * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 2 * a ^ 3 / 128) + (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 / 32) -
      (ν⁻¹ * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 64) + (3 * ν⁻¹ * b * ρ * s
      * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * l ^ 3 / 64) - (9 * ν⁻¹ * b * l * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^
      3 * a ^ 3 * ν ^ 2 / 64) + ν⁻¹ * a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 3 * ρ ^ 3 - 2 *
      ν⁻¹ * a * l * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 2 * ρ ^ 3 + (7 * ν⁻¹ * a * (l ^ 2 + ν ^
      2)⁻¹ ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 * s ^ 2 / 2) - (17 * ν⁻¹ * a * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b
      ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 2 / 2) + (5 * ν⁻¹ * a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l ^ 3 * s ^
      3 / 4) - (15 * ν⁻¹ * a * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 2 * s ^ 3 / 4) + (3 * ν⁻¹ *
      (l ^ 2 + 9 * ν ^ 2)⁻¹ * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 64) - (ν⁻¹
      * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 / 128) + (15 *
      ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * l * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 128)
      - (ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 / 128) + (27 * ν⁻¹ * l * (l
      ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 128) - (ν⁻¹ * b * ρ * s * (l ^ 2 + 9
      * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * l ^ 3 / 128) + (27 * ν⁻¹ * b * l * ρ * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3
      * a ^ 3 * ν ^ 2 / 128) - (9 * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * b ^ 2 * l ^ 3 * ρ ^ 2 / 32)
      + (7 * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 32) - (b * ν * ρ * s * (l ^
      2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * l ^ 3 / 4) + (b * l * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * ν ^ 3
      / 4) - a * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * l ^ 3 * ρ ^ 4 + a * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 *
      b ^ 4 * ν ^ 3 * ρ ^ 4 - 10 * a * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l ^ 3 * ρ ^ 3 + 8 * a
      * l * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * ν ^ 3 * ρ ^ 3 - (31 * a * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 4
      * b ^ 2 * l ^ 3 * ρ ^ 2 * s ^ 2 / 2) + (25 * a * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * ν ^ 3 * ρ
      ^ 2 * s ^ 2 / 2) - 4 * a * b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 3 * s ^ 3 + 4 * a * b * l *
      ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * ν ^ 3 * s ^ 3 := by
  rw [sr_b5 hν]
  reim_simp
  try ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_b5_im (hν : ν ≠ 0) :
    (bS (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 5).im =
      -(1153 * ν⁻¹ ^ 4 * a ^ 5 / 2359296) + (5 * ν⁻¹ ^ 4 * a ^ 3 * s ^ 2 / 4096) + (9 * (l ^ 2 + ν ^
      2)⁻¹ * b * ν * ρ * s * ν⁻¹ ^ 3 * a ^ 3 / 512) - ((l ^ 2 + ν ^ 2)⁻¹ * a * b * ν * ρ * ν⁻¹ ^ 3 *
      s ^ 3 / 8) + (57 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν * ρ * s * ν⁻¹ ^ 3 * a ^ 3 / 2048) + (21 * ν⁻¹
      ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 / 1024) - (17 * ν⁻¹ ^ 2 * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 1024) + (7 * b * ρ * s * ν⁻¹ ^ 2 * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * a ^ 3 * l ^ 2 / 256) - (7 * b * ρ * s * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * ν
      ^ 2 / 256) + (7 * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν⁻¹ ^ 2 * a ^ 3 * b ^ 2 * l ^ 2
      * ρ ^ 2 / 512) - (15 * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν
      ^ 2 * ρ ^ 2 / 512) + (7 * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2
      / 1024) - (63 * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 1024) +
      (9 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 / 128) - (ν⁻¹ * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 128) - (3 * ν⁻¹ * a * ν * s * (l ^ 2 + ν ^ 2)⁻¹
      ^ 3 * b ^ 3 * l ^ 2 * ρ ^ 3 / 2) + (ν⁻¹ * a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 3 * ρ ^
      3 / 2) - 7 * ν⁻¹ * a * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 2 + 2 * ν⁻¹ * a
      * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 2 - 3 * ν⁻¹ * a * b * ν * ρ * (l ^ 2 + ν
      ^ 2)⁻¹ ^ 3 * l ^ 2 * s ^ 3 + ν⁻¹ * a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 3 * s ^ 3 + (3 *
      ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 / 128)
      - (3 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 /
      128) + (7 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * l ^ 2 *
      ρ ^ 2 / 128) - (9 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 3 * b ^ 2 * ν ^
      3 * ρ ^ 2 / 128) + (9 * ν⁻¹ * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 /
      128) - (27 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 128) + (9 * ν⁻¹
      * b * ν * ρ * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * l ^ 2 / 128) - (27 * ν⁻¹ * b * ρ * s *
      (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 3 * ν ^ 3 / 128) - (3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * b ^ 2
      * l ^ 4 * ρ ^ 2 / 32) + (11 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * b ^ 2 * l ^ 2 * ν ^ 2 * ρ ^ 2 /
      32) - ((l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * b ^ 2 * ν ^ 4 * ρ ^ 2 / 16) - (b * ρ * s * (l ^ 2 + ν ^
      2)⁻¹ ^ 4 * a ^ 3 * l ^ 4 / 16) + (3 * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * l ^ 2 * ν ^
      2 / 8) - (b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 3 * ν ^ 4 / 16) - (a * (l ^ 2 + ν ^ 2)⁻¹ ^ 4
      * b ^ 4 * l ^ 4 * ρ ^ 4 / 4) + (3 * a * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * l ^ 2 * ν ^ 2 * ρ ^ 4
      / 2) - (a * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * ν ^ 4 * ρ ^ 4 / 4) - 3 * a * s * (l ^ 2 + ν ^ 2)⁻¹
      ^ 4 * b ^ 3 * l ^ 4 * ρ ^ 3 + 13 * a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l ^ 2 * ν ^ 2 * ρ ^
      3 - 2 * a * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * ν ^ 4 * ρ ^ 3 - (9 * a * (l ^ 2 + ν ^ 2)⁻¹ ^ 4
      * b ^ 2 * l ^ 4 * ρ ^ 2 * s ^ 2 / 2) + (41 * a * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * l ^ 2 * ν ^ 2
      * ρ ^ 2 * s ^ 2 / 2) - 3 * a * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * ν ^ 4 * ρ ^ 2 * s ^ 2 - a * b *
      ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 4 * s ^ 3 + 6 * a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 2 * ν
      ^ 2 * s ^ 3 - a * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * ν ^ 4 * s ^ 3 := by
  rw [sr_b5 hν]
  reim_simp
  try ring


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_P0 :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 =
      -(a ^ 2 / 16) + s ^ 2 := by
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    sr_a1_re, sr_a1_im, sr_b1_re, sr_b1_im]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_P1 (hν : ν ≠ 0) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 =
      (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * a ^ 2 / 8 - 2 * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * s ^ 2 := by
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    sr_a1_re, sr_a1_im, sr_b1_re, sr_b1_im, sr_a2_re hν, sr_a2_im hν, sr_b2_re hν, sr_b2_im hν]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_P2 (hν : ν ≠ 0) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 =
      15 * ν⁻¹ ^ 2 * a ^ 4 / 4096 - (3 * ν⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 64) + (ν⁻¹ ^ 2 * s ^ 4 / 4) -
      (ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * s * a ^ 2 / 16) + ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ *
      s ^ 3 - (3 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν * ρ * s * a ^ 2 / 32) - (3 * (l ^ 2 + ν ^
      2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 / 16) + ((l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^
      2 * ρ ^ 2 / 16) - (b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * l ^ 2 / 8) + (b * ρ * s * (l ^
      2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * ν ^ 2 / 8) + 3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s
      ^ 2 - (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 2 + 2 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^
      2 * l ^ 2 * s ^ 3 - 2 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * ν ^ 2 * s ^ 3 := by
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    sr_a1_re, sr_a1_im, sr_b1_re, sr_b1_im, sr_a2_re hν, sr_a2_im hν, sr_b2_re hν, sr_b2_im hν,
    sr_a3_re hν, sr_a3_im hν, sr_b3_re hν, sr_b3_im hν]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_P3 (hν : ν ≠ 0) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 =
      -(3 * (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 2 * a ^ 4 / 256) + (25 * (l ^ 2 + ν ^ 2)⁻¹ * b * l
      * ρ * ν⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 128) - (l ^ 2 + ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 2 * s ^ 4 - (3 *
      (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * l * ρ * ν⁻¹ ^ 2 * a ^ 4 / 1024) - ((l ^ 2 + 9 * ν ^ 2)⁻¹ * b * l *
      ρ * ν⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 128) - (ν⁻¹ * b * l * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 /
      256) + (ν⁻¹ * l * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ρ ^ 2 / 4) + (5 * ν⁻¹ * b *
      l * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 16) - 4 * ν⁻¹ * l * ν * (l ^ 2 + ν ^ 2)⁻¹
      ^ 2 * b ^ 2 * ρ ^ 2 * s ^ 3 - 4 * ν⁻¹ * b * l * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * s ^ 4 + (3 *
      ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * l * ν * s * a ^ 2 * b ^ 2 * ρ ^ 2 / 16) - (3
      * ν⁻¹ * b * l * ν * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 / 256) + (3 * ν⁻¹ * l * ν * s * (l ^
      2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ρ ^ 2 / 16) + (3 * ν⁻¹ * b * l * ν * ρ * (l ^ 2 + 9 * ν
      ^ 2)⁻¹ ^ 2 * a ^ 2 * s ^ 2 / 16) + (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 * l ^ 3 / 128) - (3
      * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 * ν ^ 2 / 128) + ((l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 *
      b ^ 3 * l ^ 3 * ρ ^ 3 / 4) - (l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * ν ^ 2 * ρ ^ 3 / 4) +
      (s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 3 * ρ ^ 2 / 2) - l * s * (l ^ 2 + ν ^ 2)⁻¹ ^
      3 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 - 4 * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * l ^ 3 * ρ ^ 3 * s ^ 2
      + 4 * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 2 * ρ ^ 3 * s ^ 2 - 8 * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 *
      b ^ 2 * l ^ 3 * ρ ^ 2 * s ^ 3 + 16 * l * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 3
      - 2 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * l ^ 3 * s ^ 4 + 6 * b * l * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 *
      ν ^ 2 * s ^ 4 := by
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    sr_a1_re, sr_a1_im, sr_b1_re, sr_b1_im, sr_a2_re hν, sr_a2_im hν, sr_b2_re hν, sr_b2_im hν,
    sr_a3_re hν, sr_a3_im hν, sr_b3_re hν, sr_b3_im hν, sr_a4_re hν, sr_a4_im hν, sr_b4_re hν,
    sr_b4_im hν]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem sr_P4 (hν : ν ≠ 0) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 =
      -(2933 * ν⁻¹ ^ 4 * a ^ 6 / 9437184) + (245 * ν⁻¹ ^ 4 * a ^ 4 * s ^ 2 / 49152) - (5 * ν⁻¹ ^ 4 *
      a ^ 2 * s ^ 4 / 128) + (ν⁻¹ ^ 4 * s ^ 6 / 8) + (15 * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * s * ν⁻¹ ^
      3 * a ^ 4 / 2048) - (35 * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * a ^ 2 * s ^ 3 / 256) + (3
      * (l ^ 2 + ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * s ^ 5 / 4) + (5 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν *
      ρ * s * ν⁻¹ ^ 3 * a ^ 4 / 256) - (21 * (l ^ 2 + 9 * ν ^ 2)⁻¹ * b * ν * ρ * ν⁻¹ ^ 3 * a ^ 2 * s
      ^ 3 / 256) - (5 * (l ^ 2 + 25 * ν ^ 2)⁻¹ * b * ν * ρ * s * ν⁻¹ ^ 3 * a ^ 4 / 24576) + (103 *
      ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 4096) - (29 * ν⁻¹ ^ 2 * (l ^
      2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 4096) + (9 * b * ρ * s * ν⁻¹ ^ 2 * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 2 * a ^ 4 * l ^ 2 / 1024) - (9 * b * ρ * s * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^
      4 * ν ^ 2 / 1024) - (61 * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s
      ^ 2 / 128) + (15 * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 2 /
      128) - (15 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * l ^ 2 * s ^ 3 / 128) + (15 * b
      * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * ν ^ 2 * s ^ 3 / 128) + (5 * ν⁻¹ ^ 2 * (l ^ 2 +
      ν ^ 2)⁻¹ ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 4 / 2) - (ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * b ^ 2 *
      ν ^ 2 * ρ ^ 2 * s ^ 4 / 2) + (b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * l ^ 2 * s ^ 5 / 2) -
      (b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * ν ^ 2 * s ^ 5 / 2) + (17 * (l ^ 2 + ν ^ 2)⁻¹ * (l ^
      2 + 9 * ν ^ 2)⁻¹ * ν⁻¹ ^ 2 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 2048) - (15 * (l ^ 2 + ν ^ 2)⁻¹ *
      (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν⁻¹ ^ 2 * a ^ 4 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 2048) - (3 * (l ^ 2 + ν ^
      2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 2 / 128) + (3 *
      (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 2 /
      128) + (13 * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 4096) - (99
      * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * ν ^ 2 * ρ ^ 2 / 4096) - (3 * b * ρ * s
      * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 * l ^ 2 / 2048) + (27 * b * ρ * s * ν⁻¹ ^ 2 * (l
      ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 4 * ν ^ 2 / 2048) + (ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2
      * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 2 / 32) - (9 * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^
      2 * ν ^ 2 * ρ ^ 2 * s ^ 2 / 32) + (3 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * l
      ^ 2 * s ^ 3 / 128) - (27 * b * ρ * ν⁻¹ ^ 2 * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * ν ^ 2 * s ^ 3
      / 128) + (5 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 256) - (ν⁻¹ *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 4 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 256) - (5 * ν⁻¹ * ν * s * (l ^ 2 + ν ^
      2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * l ^ 2 * ρ ^ 3 / 8) + (ν⁻¹ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^
      3 * ν ^ 3 * ρ ^ 3 / 8) - (33 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2
      * s ^ 2 / 16) + (9 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 2 / 16)
      - (9 * ν⁻¹ * b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * l ^ 2 * s ^ 3 / 16) + (3 * ν⁻¹ * b *
      ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^ 3 * s ^ 3 / 16) + 10 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3
      * b ^ 3 * l ^ 2 * ρ ^ 3 * s ^ 3 - 2 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 3 * ν ^ 3 * ρ ^ 3 * s
      ^ 3 + 28 * ν⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 4 - 8 * ν⁻¹ * (l ^ 2
      + ν ^ 2)⁻¹ ^ 3 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 4 + 9 * ν⁻¹ * b * ν * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 *
      l ^ 2 * s ^ 5 - 3 * ν⁻¹ * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 3 * ν ^ 3 * s ^ 5 + (5 * ν⁻¹ * (l ^ 2 +
      9 * ν ^ 2)⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 512) - (3 * ν⁻¹ *
      (l ^ 2 + 9 * ν ^ 2)⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 512) - (9 *
      ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 3 * l ^ 2 * ρ ^ 3 /
      32) + (3 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 3 * ν ^ 3 * ρ
      ^ 3 / 32) - (11 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * ν * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l
      ^ 2 * ρ ^ 2 * s ^ 2 / 32) + (9 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ ^ 2 * a ^ 2 *
      b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 2 / 32) + (19 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * ν * (l ^ 2 + 9 * ν ^
      2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 512) - (9 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 *
      ν ^ 2)⁻¹ ^ 2 * a ^ 4 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 512) - (3 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹ * ν * s *
      (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 3 * l ^ 2 * ρ ^ 3 / 8) - (19 * ν⁻¹ * (l ^ 2 + ν ^ 2)⁻¹
      * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 2 / 32) + (9 * ν⁻¹ * (l
      ^ 2 + ν ^ 2)⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 2 * a ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 2 / 32) + (9
      * ν⁻¹ * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 4 * b ^ 2 * l ^ 2 * ρ ^ 2 / 256) - (27 * ν⁻¹ * (l
      ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 4 * b ^ 2 * ν ^ 3 * ρ ^ 2 / 256) + (9 * ν⁻¹ * b * ν * ρ * s * (l
      ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 4 * l ^ 2 / 512) - (27 * ν⁻¹ * b * ρ * s * (l ^ 2 + 9 * ν ^ 2)⁻¹
      ^ 3 * a ^ 4 * ν ^ 3 / 512) - (9 * ν⁻¹ * ν * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * l
      ^ 2 * ρ ^ 3 / 32) + (27 * ν⁻¹ * s * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 3 * ν ^ 3 * ρ ^ 3
      / 32) - (9 * ν⁻¹ * ν * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * l ^ 2 * ρ ^ 2 * s ^ 2 / 16)
      + (27 * ν⁻¹ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * b ^ 2 * ν ^ 3 * ρ ^ 2 * s ^ 2 / 16) - (9 *
      ν⁻¹ * b * ν * ρ * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * l ^ 2 * s ^ 3 / 32) + (27 * ν⁻¹ * b * ρ
      * (l ^ 2 + 9 * ν ^ 2)⁻¹ ^ 3 * a ^ 2 * ν ^ 3 * s ^ 3 / 32) - (13 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^
      4 * b ^ 2 * l ^ 4 * ρ ^ 2 / 256) + (23 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * b ^ 2 * l ^ 2 * ν ^ 2
      * ρ ^ 2 / 128) - (5 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * b ^ 2 * ν ^ 4 * ρ ^ 2 / 256) - (3 * b *
      ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * l ^ 4 / 128) + (9 * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4
      * a ^ 4 * l ^ 2 * ν ^ 2 / 64) - (3 * b * ρ * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 4 * ν ^ 4 / 128)
      - (5 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 4 * l ^ 4 * ρ ^ 4 / 16) + (5 * (l ^ 2 + ν ^ 2)⁻¹ ^
      4 * a ^ 2 * b ^ 4 * l ^ 2 * ν ^ 2 * ρ ^ 4 / 8) - ((l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 4 * ν ^
      4 * ρ ^ 4 / 16) - (5 * s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * l ^ 4 * ρ ^ 3 / 4) + (17 *
      s * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * l ^ 2 * ν ^ 2 * ρ ^ 3 / 4) - (s * (l ^ 2 + ν ^
      2)⁻¹ ^ 4 * a ^ 2 * b ^ 3 * ν ^ 4 * ρ ^ 3 / 2) - ((l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * l ^ 4
      * ρ ^ 2 * s ^ 2 / 8) + (3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * l ^ 2 * ν ^ 2 * ρ ^ 2 * s
      ^ 2 / 2) - (3 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * b ^ 2 * ν ^ 4 * ρ ^ 2 * s ^ 2 / 8) + (b * ρ *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * l ^ 4 * s ^ 3 / 4) - (3 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^
      2 * l ^ 2 * ν ^ 2 * s ^ 3 / 2) + (b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * a ^ 2 * ν ^ 4 * s ^ 3 / 4) +
      5 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * l ^ 4 * ρ ^ 4 * s ^ 2 - 10 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4
      * l ^ 2 * ν ^ 2 * ρ ^ 4 * s ^ 2 + (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 4 * ν ^ 4 * ρ ^ 4 * s ^ 2 + 20 *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l ^ 4 * ρ ^ 3 * s ^ 3 - 68 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * l
      ^ 2 * ν ^ 2 * ρ ^ 3 * s ^ 3 + 8 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 3 * ν ^ 4 * ρ ^ 3 * s ^ 3 + 15 *
      (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * l ^ 4 * ρ ^ 2 * s ^ 4 - 70 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * l
      ^ 2 * ν ^ 2 * ρ ^ 2 * s ^ 4 + 11 * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * b ^ 2 * ν ^ 4 * ρ ^ 2 * s ^ 4 + 2 *
      b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 4 * s ^ 5 - 12 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * l ^ 2 * ν
      ^ 2 * s ^ 5 + 2 * b * ρ * (l ^ 2 + ν ^ 2)⁻¹ ^ 4 * ν ^ 4 * s ^ 5 := by
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    sr_a1_re, sr_a1_im, sr_b1_re, sr_b1_im, sr_a2_re hν, sr_a2_im hν, sr_b2_re hν, sr_b2_im hν,
    sr_a3_re hν, sr_a3_im hν, sr_b3_re hν, sr_b3_im hν, sr_a4_re hν, sr_a4_im hν, sr_b4_re hν,
    sr_b4_im hν, sr_a5_re hν, sr_a5_im hν, sr_b5_re hν, sr_b5_im hν]
  ring

/-! ## The decisive quantities on the boundaries -/

/-- The two branches `a = ±4s` of the first-order boundary. -/
@[tmio T, powerlib_foundation] private theorem sr_branch {a s : ℝ} (h1 : a ^ 2 = 16 * s ^ 2) :
    a = 4 * s ∨ a = -(4 * s) := by
  have h' : (a - 4 * s) * (a + 4 * s) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h' with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The doubly degenerate condition solved for the damping. -/
@[tmio T, powerlib_foundation] private theorem sr_damping (hν : 0 < ν)
    (h2 : 7 * s * (l ^ 2 + 9 * ν ^ 2) = 24 * b * ρ * ν ^ 2) :
    s = 24 * b * ρ * ν ^ 2 / (7 * (l ^ 2 + 9 * ν ^ 2)) := by
  rw [eq_div_iff (by positivity)]; linarith

set_option maxHeartbeats 16000000 in
@[tmio T, powerlib_foundation] private theorem sr_H0_zero (h1 : a ^ 2 = 16 * s ^ 2) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 0 = 0 := by
  rw [sr_P0]; linarith

set_option maxHeartbeats 16000000 in
@[tmio T, powerlib_foundation] private theorem sr_H1_zero (hν : 0 < ν) (h1 : a ^ 2 = 16 * s ^ 2) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 1 = 0 := by
  rw [sr_P1 hν.ne', h1]; ring

set_option maxHeartbeats 16000000 in
@[tmio T, powerlib_foundation] private theorem sr_H2_zero (hν : 0 < ν) (h1 : a ^ 2 = 16 * s ^ 2)
    (h2 : 7 * s * (l ^ 2 + 9 * ν ^ 2) = 24 * b * ρ * ν ^ 2) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 2 = 0 := by
  have h0 : ν ≠ 0 := hν.ne'
  have hd1 : l ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hd3 : l ^ 2 + 9 * ν ^ 2 ≠ 0 := by positivity
  rw [sr_P2 h0]
  have hs' := sr_damping hν h2
  rcases sr_branch h1 with h | h <;> subst h <;> subst hs' <;> field_simp <;> ring

set_option maxHeartbeats 16000000 in
/-- **The fourth-order quantity of the same-row core on its first-order boundary.** For
`a² = 16s²` and `ν > 0`:
`harmK 3 = −bρl s³(l² + 5ν²)(7s(l² + 9ν²) − 24bρν²)/(4ν²(l² + ν²)(l² + 9ν²)²)`, the multiple
`−4bρl(l² + 5ν²)/((l² + ν²)(l² + 9ν²))` of the third-order quantity
`thirdK = s³(7s(l² + 9ν²) − 24bρν²)/(16ν²(l² + 9ν²))` of `ThreeStateThirdOrder.sr_third_order`:
where the third-order verdict is silent, so is the fourth-order one. -/
@[tmio T, powerlib_foundation] theorem sr_harmK3 (hν : 0 < ν) (h1 : a ^ 2 = 16 * s ^ 2) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 =
      -(b * ρ * l * s ^ 3 * (l ^ 2 + 5 * ν ^ 2) *
        (7 * s * (l ^ 2 + 9 * ν ^ 2) - 24 * b * ρ * ν ^ 2)) /
        (4 * ν ^ 2 * (l ^ 2 + ν ^ 2) * (l ^ 2 + 9 * ν ^ 2) ^ 2) := by
  have h0 : ν ≠ 0 := hν.ne'
  have hd1 : l ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hd3 : l ^ 2 + 9 * ν ^ 2 ≠ 0 := by positivity
  have hd5 : l ^ 2 + 25 * ν ^ 2 ≠ 0 := by positivity
  rw [sr_P3 h0]
  rcases sr_branch h1 with h | h <;> subst h <;> field_simp <;> ring

set_option maxHeartbeats 16000000 in
@[tmio T, powerlib_foundation] private theorem sr_H3_zero (hν : 0 < ν) (h1 : a ^ 2 = 16 * s ^ 2)
    (h2 : 7 * s * (l ^ 2 + 9 * ν ^ 2) = 24 * b * ρ * ν ^ 2) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 3 = 0 := by
  rw [sr_harmK3 hν h1, h2, sub_self, mul_zero, neg_zero, zero_div]

set_option maxHeartbeats 16000000 in
/-- **The fifth-order quantity of the same-row core on its doubly degenerate set.** For
`a² = 16s²`, `7s(l² + 9ν²) = 24bρν²` and `ν > 0`:
`harmK 4 = −5s⁶(5l² + 13ν²)/(2304ν⁴(l² + 25ν²))`, negative for `s ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem sr_harmK4 (hν : 0 < ν) (h1 : a ^ 2 = 16 * s ^ 2)
    (h2 : 7 * s * (l ^ 2 + 9 * ν ^ 2) = 24 * b * ρ * ν ^ 2) :
    harmK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) 4 =
      -(5 * s ^ 6 * (5 * l ^ 2 + 13 * ν ^ 2)) / (2304 * ν ^ 4 * (l ^ 2 + 25 * ν ^ 2)) := by
  have h0 : ν ≠ 0 := hν.ne'
  have hd1 : l ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hd3 : l ^ 2 + 9 * ν ^ 2 ≠ 0 := by positivity
  have hd5 : l ^ 2 + 25 * ν ^ 2 ≠ 0 := by positivity
  rw [sr_P4 h0]
  have hs' := sr_damping hν h2
  rcases sr_branch h1 with h | h <;> subst h <;> subst hs' <;> field_simp <;> ring

/-- **The same-row core on its doubly degenerate set: unstable at fifth order.** For `ν > 0`,
`l < 0`, `s > 0` on the first-order boundary `a² = 16s²` with `7s(l² + 9ν²) = 24bρν²` (where
`ThreeStateThirdOrder.sr_third_order` is silent), the coefficients of the critical exponent of
`BlockAveraging.fullN 0 0 2ν [l] (srA a ρ) (srB s b ρ) 0 ε` are `κ₀ = κ₁ = κ₂ = κ₃ = 0` and
`κ₄ = 5π s⁵(5l² + 13ν²)/(4608ν⁵(l² + 25ν²)) > 0` (`κ₄ = T harmK 4/(2 Re a₁)`, `T = π/ν`,
`Re a₁ = −s`, `AllOrdersIdentification.frameKappa_harmonic`), and for all small `ε > 0` the core
is Floquet unstable (`AllOrdersIdentification.core_all_orders_harmonic`, `sr_harmK4`). -/
@[tmio T, powerlib_foundation] theorem sr_fifth_order (hν : 0 < ν) (hl : l < 0) (hs : 0 < s)
    (h1 : a ^ 2 = 16 * s ^ 2) (h2 : 7 * s * (l ^ 2 + 9 * ν ^ 2) = 24 * b * ρ * ν ^ 2) :
    (∀ j < 4, BlockAllOrders.frameKappa (BlockAveraging.Fzc 0 0 (2 * ν)
      (2 * Real.pi / (2 * ν)) !![l] (srA a ρ) (srB s b ρ)) (2 * Real.pi / (2 * ν))
        (BlockAveraging.expS !![l] (2 * Real.pi / (2 * ν))) j = 0) ∧
    BlockAllOrders.frameKappa (BlockAveraging.Fzc 0 0 (2 * ν) (2 * Real.pi / (2 * ν)) !![l]
      (srA a ρ) (srB s b ρ)) (2 * Real.pi / (2 * ν))
        (BlockAveraging.expS !![l] (2 * Real.pi / (2 * ν))) 4 =
      5 * Real.pi * s ^ 5 * (5 * l ^ 2 + 13 * ν ^ 2) / (4608 * ν ^ 5 * (l ^ 2 + 25 * ν ^ 2)) ∧
    0 < 5 * Real.pi * s ^ 5 * (5 * l ^ 2 + 13 * ν ^ 2) / (4608 * ν ^ 5 * (l ^ 2 + 25 * ν ^ 2)) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (BlockAveraging.fullN 0 0 (2 * ν) !![l] (srA a ρ) (srB s b ρ) 0 ε)
      (2 * Real.pi / (2 * ν)) := by
  have hB : srB s b ρ + fromBlocks (slowFlowMatrix 0 0 0) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      srB s b ρ := by
    have h : slowFlowMatrix 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
    rw [h, Matrix.fromBlocks_zero, add_zero]
  have hω : (0 : ℝ) < 2 * ν := by positivity
  have ha1 : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).a1.re = -s := by
    rw [← (cS_low _).2.2.2.1, sr_a1_re]
  have hK : ∀ i < 4, harmK (coreData (2 * ν) !![l] (srA a ρ)
      (srB s b ρ + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)) i = 0 := by
    intro i hi
    rw [hB]
    interval_cases i
    exacts [sr_H0_zero h1, sr_H1_zero hν h1, sr_H2_zero hν h1 h2, sr_H3_zero hν h1 h2]
  have ha : (coreData (2 * ν) !![l] (srA a ρ)
      (srB s b ρ + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)).a1.re < 0 := by
    rw [hB, ha1]; linarith
  obtain ⟨k0, k4⟩ := AllOrdersIdentification.frameKappa_harmonic (s := 0) (d := 0) hω !![l]
    (srA a ρ) (srB s b ρ) (rho_one hν hl) ha.ne (by norm_num : 1 ≤ 4) hK
  have hv := (AllOrdersIdentification.core_all_orders_harmonic (s := 0) (d := 0) hω !![l]
    (srA a ρ) (srB s b ρ) (rho_one hν hl) ha (by norm_num : 1 ≤ 4) hK).2
  rw [hB] at k4 hv
  have h4 := sr_harmK4 hν h1 h2
  rw [h4, ha1] at k4
  have hp : 0 < s ^ 6 * (5 * l ^ 2 + 13 * ν ^ 2) := by positivity
  refine ⟨k0, ?_, by positivity, hv ?_⟩
  · rw [k4]
    field_simp
    ring
  · rw [h4]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

end sr

end powerlib.ParametricResonance.ThreeStateFifthOrder
