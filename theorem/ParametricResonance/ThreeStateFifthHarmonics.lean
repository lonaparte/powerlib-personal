import theorem.ParametricResonance.ThreeStateFourthOrder

/-! # The general three-state core: the fourth-order harmonics in closed form

`BlockAllOrdersHarmonic.cS` is the harmonic recursion at every order; its fifth-order
coefficients `a₅ = (lin c₄)(1)_p`, `b₅ = (lin c₄)(−1)_q` need the fourth-order harmonics
`c₄(m)` at `m = −3, −1, 1, 3` (`BlockFourthOrderClosedForm.c4`, `= cS D 4` by
`BlockAllOrdersHarmonic.cS_low`). This file evaluates them for the general three-state core of
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean` (one real stable mode `l`, real
modal data `C`, `P = A_p`, `M = A_m`), continuing
`theorem/ParametricResonance/ThreeStateFourthOrder.lean` (`c₃(m)`, `m = −3, −1, 1, 3`).

* The third-order harmonics at `m = ±5` (private): the new inputs of `c₄(±3)`.
* `c4_m3`, `c4_m1`, `c4_p1`, `c4_p3`: for harmonic data with `A_s = [l]`, `ν ≠ 0` and real modal
  matrices (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ`), each component of
  `c₄(m)` is a polynomial in the modal entries, the critical unit `(jν)⁻¹` and the resolvents
  `rs ν l k = (jkν − l)⁻¹` (`k = −5, …, 5` odd), every monomial a product of four of these
  inverse frequencies; printed grouped by these products. `c₄(1)` has no `p`-part and `c₄(−1)`
  no `q`-part (the solvability conditions). Monomial counts `(p, q, y)`: `(248, 268, 337)` at
  `m = −3`, `(355, –, 496)` at `m = −1`, `(–, 468, 570)` at `m = 1`, `(340, 386, 465)` at `m = 3`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Fin 1` with one real stable mode and real modal
  matrices, `ν ≠ 0` (no sign of `l` is needed: `jkν − l ≠ 0` for odd `k`).
* The closed forms are the recursion evaluated symbolically (computer algebra outside the
  library); proved here by `simp` and `ring`.
* Used by `theorem/ParametricResonance/ThreeStateFifthShift.lean` and
  `theorem/ParametricResonance/ThreeStateFifthOrderGeneral.lean` (`a₅`, `b₅`, the fifth-order
  quantity `AllOrdersIdentification.harmK 4` and the verdict).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fifth order of the general three-state core,
the item "fifth and higher orders" of `theorem/ParametricResonance/ThreeStateFourthOrder.lean`);
`BlockFourthOrderClosedForm.c4`, `BlockFourthOrderClosedForm.rhs4`,
`ThreeStateFourthOrder.c3_m3` … `ThreeStateFourthOrder.c3_p3`,
`ThreeStateThirdOrderGeneral.solve_eq`; harmonic balance for linear periodic systems
(Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5).

Results.
* `c4_m3`, `c4_m1`, `c4_p1`, `c4_p3` — the fourth-order harmonics for one real stable mode.

Corrections.
None: an extension (the fourth-order harmonics of `ThreeStateFourthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateFifthHarmonics

open Matrix Complex
open BlockThirdOrderClosedForm
open BlockFourthOrderClosedForm (c4 rhs4)
open ThreeStateThirdOrderGeneral (ip iq iy swapPQ rs star_rs solve_eq star_Am a1_eq b1_eq
  c1_neg_one c1_one c1_three cj_c1_neg_one cj_c1_one cj_c1_three a2_poly b2_poly c2_neg_three
  c2_neg_one c2_one c2_three a3_poly b3_poly)
open ThreeStateFourthOrder (c2_p5 cj_c2_m3 cj_c2_m1 cj_c2_p1 cj_c2_p3 c3_m3 c3_m1 c3_p1 c3_p3)
open ThreeStateThirdOrder (mulVec3)

set_option linter.unusedSimpArgs false

/-! ## The third-order harmonics at `m = ±5` and the fourth-order harmonics -/

section Recursion

variable {D : HData (Fin 1)} {l : ℝ}

set_option maxHeartbeats 16000000 in
@[tmio T, powerlib_foundation] private theorem c3_m5 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c3 (-5) = Sum.elim ![-(ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) * D.Am ip iy * D.Am iy ip *
      D.Am iy iy / 6) + ci D.ν * rs D.ν l (-3) ^ 2 * D.Am ip iy * D.Am iq ip * D.Am iy iq / 6 +
      ci D.ν ^ 2 * rs D.ν l (-1) * (D.Am ip ip * D.Am ip iy * D.Am iy ip + 2 * D.Am ip iq *
      D.Am iq iy * D.Am iy ip) / 24 + ci D.ν ^ 2 * rs D.ν l (-3) * (3 * D.Am ip ip * D.Am ip iy *
      D.Am iy ip - D.Am ip iy * D.Am iq ip * D.Am iy iq) / 36 + ci D.ν ^ 3 * (16 * D.Am ip iq *
      D.Am iq ip * D.Am iq iq - 7 * D.Am ip ip * D.Am ip iq * D.Am iq ip - 6 *
      D.Am ip ip ^ 3) / 288, -(ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) * D.Am iq iy * D.Am iy ip *
      D.Am iy iy / 4) + ci D.ν * rs D.ν l (-3) ^ 2 * D.Am iq ip * D.Am iq iy * D.Am iy iq / 4 +
      ci D.ν ^ 2 * rs D.ν l (-1) * (D.Am ip iy * D.Am iq ip * D.Am iy ip + 2 * D.Am iq iq *
      D.Am iq iy * D.Am iy ip) / 16 + ci D.ν ^ 2 * rs D.ν l (-3) * (2 * D.Am ip ip * D.Am iq iy *
      D.Am iy ip - D.Am iq ip * D.Am iq iy * D.Am iy iq) / 16 + ci D.ν ^ 3 * (D.Am ip iq *
      D.Am iq ip ^ 2 + 3 * D.Am iq ip * D.Am iq iq ^ 2 - 2 * D.Am ip ip * D.Am iq ip * D.Am iq iq -
      D.Am ip ip ^ 2 * D.Am iq ip) / 32] ![-(ci D.ν * rs D.ν l (-5) * rs D.ν l (-1) * (D.Am ip iy *
      D.Am iy ip ^ 2 + 2 * D.Am iq iy * D.Am iy ip * D.Am iy iq) / 4) - ci D.ν * rs D.ν l (-5) *
      rs D.ν l (-3) * D.Am ip ip * D.Am iy ip * D.Am iy iy / 2 + ci D.ν * rs D.ν l (-5) ^ 2 *
      (D.Am ip iq * D.Am iq ip * D.Am iy ip + 2 * D.Am iq ip * D.Am iq iq * D.Am iy iq) / 4 +
      ci D.ν ^ 2 * rs D.ν l (-5) * (4 * D.Am ip ip * D.Am iq ip * D.Am iy iq + 2 * D.Am ip ip ^ 2 *
      D.Am iy ip - D.Am ip iq * D.Am iq ip * D.Am iy ip - 4 * D.Am iq ip * D.Am iq iq *
      D.Am iy iq) / 16 + rs D.ν l (-5) * rs D.ν l (-3) * rs D.ν l (-1) * D.Am iy ip *
      D.Am iy iy ^ 2 - rs D.ν l (-5) * rs D.ν l (-3) ^ 2 * D.Am iq ip * D.Am iy iq * D.Am iy iy -
      rs D.ν l (-5) ^ 2 * rs D.ν l (-3) * D.Am iq ip * D.Am iy iq * D.Am iy iy] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y5' : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7' : D.c2 (-7) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  rw [HData.c3, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, cj_c2_m1 hAs hν hC hP, cj_c2_p1 hAs hν hC hP,
    cj_c2_p3 hAs hν hC hP, cj_c1_neg_one hAs hν hP, cj_c1_one hAs hν hC, cj_c1_three hAs hν hP,
    z3, z5, z5', y7, y5', y7']
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν,
    c2_p5 hAs hν, c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z3, z5, z5', y7, y5', y7']
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  have hC' : ∀ i j, (starRingEnd ℂ) (D.C i j) = D.C (swapPQ i) (swapPQ j) := hC
  have hP' : ∀ i j, (starRingEnd ℂ) (D.Ap i j) = D.Am (swapPQ i) (swapPQ j) := hP
  have hM' : ∀ i j, (starRingEnd ℂ) (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := star_Am hP
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]; ring

set_option maxHeartbeats 16000000 in
@[tmio T, powerlib_foundation] private theorem c3_p5 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c3 5 = Sum.elim ![ci D.ν * rs D.ν l 1 * rs D.ν l 3 * D.C iy ip * D.Ap ip iy * D.Ap iy iy / 4 +
      ci D.ν * rs D.ν l 3 * rs D.ν l 5 * D.C ip iy * D.Ap iy ip * D.Ap iy iy / 4 + ci D.ν *
      rs D.ν l 3 ^ 2 * (D.C iy iy * D.Ap ip iy * D.Ap iy ip - D.C ip ip * D.Ap ip iy *
      D.Ap iy ip) / 4 + ci D.ν ^ 2 * rs D.ν l 1 * (2 * D.C iy ip * D.Ap ip ip * D.Ap ip iy +
      D.C iy ip * D.Ap ip iq * D.Ap iq iy) / 16 + ci D.ν ^ 2 * rs D.ν l 3 * (2 * D.C ip iq *
      D.Ap iq iy * D.Ap iy ip + 6 * D.C ip iy * D.Ap ip ip * D.Ap iy ip + 6 * D.C iq ip *
      D.Ap ip iy * D.Ap iy iq + 3 * D.C iq iy * D.Ap ip iq * D.Ap iy ip + 6 * D.C iy ip *
      D.Ap ip ip * D.Ap ip iy + 3 * D.C iy iq * D.Ap ip iy * D.Ap iq ip) / 48 + ci D.ν ^ 2 *
      rs D.ν l 5 * (2 * D.C ip iy * D.Ap ip ip * D.Ap iy ip + D.C ip iy * D.Ap iq ip *
      D.Ap iy iq) / 16 + ci D.ν ^ 3 * (10 * D.C ip iq * D.Ap ip ip * D.Ap iq ip + 2 * D.C ip iq *
      D.Ap iq ip * D.Ap iq iq + 18 * D.C iq ip * D.Ap ip ip * D.Ap ip iq + 6 * D.C iq ip *
      D.Ap ip iq * D.Ap iq iq + 3 * D.C iq iq * D.Ap ip iq * D.Ap iq ip - 3 * D.C ip ip *
      D.Ap ip iq * D.Ap iq ip) / 192, ci D.ν * rs D.ν l 1 * rs D.ν l 3 * D.C iy ip * D.Ap iq iy *
      D.Ap iy iy / 6 + ci D.ν * rs D.ν l 3 * rs D.ν l 5 * D.C iq iy * D.Ap iy ip * D.Ap iy iy / 6 +
      ci D.ν * rs D.ν l 3 ^ 2 * (D.C iy iy * D.Ap iq iy * D.Ap iy ip - D.C ip ip * D.Ap iq iy *
      D.Ap iy ip) / 6 + ci D.ν ^ 2 * rs D.ν l 1 * (2 * D.C iy ip * D.Ap ip iy * D.Ap iq ip +
      D.C iy ip * D.Ap iq iq * D.Ap iq iy) / 24 + ci D.ν ^ 2 * rs D.ν l 3 * (6 * D.C ip iy *
      D.Ap iq ip * D.Ap iy ip + 3 * D.C iq ip * D.Ap ip iy * D.Ap iy ip + 6 * D.C iq ip *
      D.Ap iq iy * D.Ap iy iq + 2 * D.C iq iq * D.Ap iq iy * D.Ap iy ip + 3 * D.C iq iy *
      D.Ap iq iq * D.Ap iy ip + 6 * D.C iy ip * D.Ap ip ip * D.Ap iq iy + 3 * D.C iy iq *
      D.Ap iq ip * D.Ap iq iy - 2 * D.C ip ip * D.Ap iq iy * D.Ap iy ip) / 72 + ci D.ν ^ 2 *
      rs D.ν l 5 * (2 * D.C iq iy * D.Ap ip ip * D.Ap iy ip + D.C iq iy * D.Ap iq ip *
      D.Ap iy iq) / 24 + ci D.ν ^ 3 * (6 * D.C ip iq * D.Ap iq ip ^ 2 + 6 * D.C iq ip * D.Ap ip ip *
      D.Ap iq iq + 6 * D.C iq ip * D.Ap ip ip ^ 2 + 15 * D.C iq ip * D.Ap ip iq * D.Ap iq ip + 6 *
      D.C iq ip * D.Ap iq iq ^ 2 + 4 * D.C iq iq * D.Ap ip ip * D.Ap iq ip + 5 * D.C iq iq *
      D.Ap iq ip * D.Ap iq iq - 4 * D.C ip ip * D.Ap ip ip * D.Ap iq ip - 5 * D.C ip ip *
      D.Ap iq ip * D.Ap iq iq) / 288] ![ci D.ν * rs D.ν l 1 * rs D.ν l 5 * (2 * D.C iy ip *
      D.Ap ip iy * D.Ap iy ip + D.C iy ip * D.Ap iq iy * D.Ap iy iq) / 4 + ci D.ν * rs D.ν l 3 *
      rs D.ν l 5 * (6 * D.C ip iy * D.Ap iy ip ^ 2 + 6 * D.C iq ip * D.Ap iy iq * D.Ap iy iy + 3 *
      D.C iq iy * D.Ap iy ip * D.Ap iy iq + 6 * D.C iy ip * D.Ap ip ip * D.Ap iy iy + 3 *
      D.C iy ip * D.Ap ip iy * D.Ap iy ip + 3 * D.C iy iq * D.Ap iq ip * D.Ap iy iy + 2 *
      D.C iy iq * D.Ap iq iy * D.Ap iy ip) / 12 + ci D.ν * rs D.ν l 5 ^ 2 * (2 * D.C iy iy *
      D.Ap ip ip * D.Ap iy ip + D.C iy iy * D.Ap iq ip * D.Ap iy iq - 2 * D.C ip ip * D.Ap ip ip *
      D.Ap iy ip - D.C ip ip * D.Ap iq ip * D.Ap iy iq) / 4 + ci D.ν ^ 2 * rs D.ν l 5 * (6 *
      D.C ip iq * D.Ap iq ip * D.Ap iy ip + 6 * D.C iq ip * D.Ap ip ip * D.Ap iy iq + 12 *
      D.C iq ip * D.Ap ip iq * D.Ap iy ip + 6 * D.C iq ip * D.Ap iq iq * D.Ap iy iq + 3 *
      D.C iq iq * D.Ap iq ip * D.Ap iy iq + 6 * D.C iy ip * D.Ap ip ip ^ 2 + 3 * D.C iy ip *
      D.Ap ip iq * D.Ap iq ip + 4 * D.C iy iq * D.Ap ip ip * D.Ap iq ip + 2 * D.C iy iq *
      D.Ap iq ip * D.Ap iq iq - 3 * D.C ip ip * D.Ap iq ip * D.Ap iy iq) / 48 + rs D.ν l 1 *
      rs D.ν l 3 * rs D.ν l 5 * D.C iy ip * D.Ap iy iy ^ 2 + rs D.ν l 3 * rs D.ν l 5 ^ 2 *
      (D.C iy iy * D.Ap iy ip * D.Ap iy iy - D.C ip ip * D.Ap iy ip * D.Ap iy iy) + rs D.ν l 3 ^ 2 *
      rs D.ν l 5 * (D.C iy iy * D.Ap iy ip * D.Ap iy iy - D.C ip ip * D.Ap iy ip *
      D.Ap iy iy)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y5' : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7' : D.c2 (-7) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  rw [HData.c3, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, cj_c2_m1 hAs hν hC hP, cj_c2_p1 hAs hν hC hP,
    cj_c2_p3 hAs hν hC hP, cj_c1_neg_one hAs hν hP, cj_c1_one hAs hν hC, cj_c1_three hAs hν hP,
    z3, z5, z5', y7, y5', y7']
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν,
    c2_p5 hAs hν, c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z3, z5, z5', y7, y5', y7']
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  have hC' : ∀ i j, (starRingEnd ℂ) (D.C i j) = D.C (swapPQ i) (swapPQ j) := hC
  have hP' : ∀ i j, (starRingEnd ℂ) (D.Ap i j) = D.Am (swapPQ i) (swapPQ j) := hP
  have hM' : ∀ i j, (starRingEnd ℂ) (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := star_Am hP
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]; ring

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic coefficient `c₄(−3)` in closed form** for one real stable
mode and real modal data, grouped by the products of the inverse frequencies `(jν)⁻¹`,
`rs ν l k = (jkν − l)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem c4_m3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    c4 D (-3) = Sum.elim ![-(ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * D.Am ip iy *
      D.Am iy iy ^ 2 * D.Ap iy ip / 4) + ci D.ν * rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (D.Am ip iy *
      D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C ip ip * D.C iy ip * D.Am ip iy * D.Am iy iy -
      D.C iy ip * D.C iy iy * D.Am ip iy * D.Am iy iy) / 4 + ci D.ν * rs D.ν l (-1) ^ 2 *
      rs D.ν l 1 * (D.Am ip iy * D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C ip ip * D.C iy ip *
      D.Am ip iy * D.Am iy iy + D.C ip iy * D.C iy ip * D.Am ip iy * D.Am iy ip + D.C iy ip *
      D.C iy iq * D.Am ip iy * D.Am iq iy - D.Am ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy iy -
      D.C iy ip * D.C iy iy * D.Am ip iy * D.Am iy iy) / 4 + ci D.ν * rs D.ν l (-1) ^ 2 *
      rs D.ν l 3 * D.Am ip iy ^ 2 * D.Am iy ip * D.Ap iy ip / 4 + ci D.ν * rs D.ν l (-1) ^ 3 *
      (D.Am ip iy * D.Am iy ip ^ 2 * D.Ap ip iy + 2 * D.C ip ip * D.C iy iy * D.Am ip iy *
      D.Am iy ip + D.C iq iy * D.C iy iq * D.Am ip iy * D.Am iy ip + 2 * D.C iy iq * D.C iy iy *
      D.Am ip iy * D.Am iq ip - D.Am ip iy * D.Am iq ip * D.Am iy ip * D.Ap ip iq - D.C ip ip *
      D.C iy iq * D.Am ip iy * D.Am iq ip - D.C ip ip ^ 2 * D.Am ip iy * D.Am iy ip - D.C iq iq *
      D.C iy iq * D.Am ip iy * D.Am iq ip - D.C iy iy ^ 2 * D.Am ip iy * D.Am iy ip) / 4 - ci D.ν *
      rs D.ν l (-3) * rs D.ν l (-1) * rs D.ν l 1 * D.C ip iy * D.C iy ip * D.Am iy iy ^ 2 / 4 +
      ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) ^ 2 * (D.Am ip iy * D.Am iq ip * D.Am iy iq *
      D.Ap iy iy + D.C ip ip * D.C ip iy * D.Am iy ip * D.Am iy iy + D.C ip iy * D.C iy iq *
      D.Am iq ip * D.Am iy iy - D.Am ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy iy - D.C ip iy *
      D.C iy iy * D.Am iy ip * D.Am iy iy) / 4 + ci D.ν * rs D.ν l (-3) ^ 2 * rs D.ν l (-1) *
      (D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy iy + D.C ip ip * D.C ip iy * D.Am iy ip *
      D.Am iy iy + D.C ip iy * D.C iq iy * D.Am iy ip * D.Am iy iq + D.C ip iy * D.C iy iq *
      D.Am iq ip * D.Am iy iy - D.C ip iy * D.C iy iy * D.Am iy ip * D.Am iy iy) / 4 + ci D.ν *
      rs D.ν l (-3) ^ 2 * rs D.ν l 1 * D.C ip iy * D.C iy ip * D.Am iq iy * D.Am iy iq / 4 +
      ci D.ν * rs D.ν l (-3) ^ 3 * (2 * D.C ip iy * D.C iy iy * D.Am iq ip * D.Am iy iq -
      D.C ip ip * D.C ip iy * D.Am iq ip * D.Am iy iq - D.C ip iy * D.C iq iq * D.Am iq ip *
      D.Am iy iq) / 4 - ci D.ν * rs D.ν l (-5) * rs D.ν l (-3) * rs D.ν l (-1) * D.Am iy ip *
      D.Am iy iy ^ 2 * D.Ap ip iy / 4 + ci D.ν * rs D.ν l (-5) * rs D.ν l (-3) ^ 2 * D.Am iq ip *
      D.Am iy iq * D.Am iy iy * D.Ap ip iy / 4 + ci D.ν * rs D.ν l (-5) ^ 2 * rs D.ν l (-3) *
      D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap ip iy / 4 + ci D.ν ^ 2 * rs D.ν l (-1) *
      rs D.ν l 1 * (2 * D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy iy + 2 * D.Am ip ip *
      D.Am ip iy * D.Am iy iy * D.Ap iy ip + 2 * D.C ip iq * D.C iy ip * D.Am iq iy * D.Am iy iy +
      2 * D.C ip iy * D.C iy ip * D.Am ip ip * D.Am iy iy + 2 * D.C iy ip ^ 2 * D.Am ip iy ^ 2 -
      D.Am ip iq * D.Am iq iy * D.Am iy ip * D.Ap iy iy - D.Am ip iy * D.Am iq ip * D.Am iy iy *
      D.Ap iy iq - 2 * D.Am ip iy * D.Am iy ip * D.Am iy iy * D.Ap ip ip - D.Am ip iy * D.Am iy iq *
      D.Am iy iy * D.Ap iq ip - D.C ip iy * D.C iy ip * D.Am ip iy * D.Am iy ip - 2 * D.C iq ip *
      D.C iy iq * D.Am ip iy * D.Am iy iy - D.C iq iy * D.C iy ip * D.Am ip iq * D.Am iy iy - 2 *
      D.C iq iy * D.C iy ip * D.Am ip iy * D.Am iy iq - D.C iy ip * D.C iy iq * D.Am ip iy *
      D.Am iq iy) / 16 - ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 3 * (2 * D.Am ip iy * D.Am iq iy *
      D.Am iy iq * D.Ap iy ip + D.Am ip iy ^ 2 * D.Am iy ip * D.Ap iy ip) / 16 + ci D.ν ^ 2 *
      rs D.ν l (-1) ^ 2 * (D.Am ip iq * D.Am ip iy * D.Am iy ip * D.Ap iq ip + D.Am ip iy *
      D.Am iq ip * D.Am iy ip * D.Ap ip iq + 2 * D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap iq iq +
      2 * D.Am ip iy * D.Am iq iy * D.Am iy ip * D.Ap iy iq + D.Am ip iy ^ 2 * D.Am iy ip *
      D.Ap iy ip + 2 * D.C ip ip * D.C iq ip * D.Am ip iy * D.Am iy iq + D.C ip ip * D.C iq iy *
      D.Am ip iq * D.Am iy ip + 2 * D.C ip iq * D.C iq ip * D.Am ip iy * D.Am iy ip + 2 *
      D.C ip iq * D.C iy iy * D.Am iq iy * D.Am iy ip + 2 * D.C ip iy * D.C iy ip * D.Am ip iy *
      D.Am iy ip + 2 * D.C ip iy * D.C iy iy * D.Am ip ip * D.Am iy ip + 2 * D.C iq ip * D.C iy iq *
      D.Am ip iy * D.Am iq iq + D.C iq iq * D.C iy iq * D.Am ip iy * D.Am iq ip + D.C iq iy *
      D.C iy iq * D.Am ip iq * D.Am iq ip + 2 * D.C iy ip * D.C iy iy * D.Am ip ip * D.Am ip iy -
      D.Am ip iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip - 2 * D.Am ip iy * D.Am iq ip * D.Am iq iq *
      D.Ap iy iq - 2 * D.Am ip iy * D.Am iy ip * D.Am iy iq * D.Ap iq iy - D.Am ip iy *
      D.Am iy ip ^ 2 * D.Ap ip iy - 2 * D.C ip ip * D.C ip iq * D.Am iq iy * D.Am iy ip - 2 *
      D.C ip ip * D.C ip iy * D.Am ip ip * D.Am iy ip - 2 * D.C ip ip * D.C iy ip * D.Am ip ip *
      D.Am ip iy - 2 * D.C ip iq * D.C iy ip * D.Am ip iy * D.Am iq ip - 2 * D.C ip iq * D.C iy iq *
      D.Am iq ip * D.Am iq iy - 2 * D.C ip iy * D.C iy iq * D.Am ip ip * D.Am iq ip - 2 *
      D.C iq ip * D.C iy iq * D.Am ip ip * D.Am ip iy - 2 * D.C iq ip * D.C iy iy * D.Am ip iy *
      D.Am iy iq - D.C iq iy * D.C iy iq * D.Am ip iy * D.Am iy ip - D.C iq iy * D.C iy iy *
      D.Am ip iq * D.Am iy ip - D.C iy iq * D.C iy iy * D.Am ip iy * D.Am iq ip) / 16 + ci D.ν ^ 2 *
      rs D.ν l (-3) * rs D.ν l (-1) * (6 * D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy iy + 6 *
      D.Am ip ip * D.Am iy ip * D.Am iy iy * D.Ap ip iy + 2 * D.Am ip iy * D.Am iy ip * D.Am iy iy *
      D.Ap ip ip + 3 * D.Am iq iy * D.Am iy ip * D.Am iy iy * D.Ap ip iq + 6 * D.C ip iq *
      D.C iq iy * D.Am iy ip * D.Am iy iy + 6 * D.C ip iy * D.C iy ip * D.Am ip ip * D.Am iy iy +
      3 * D.C ip iy * D.C iy ip * D.Am ip iy * D.Am iy ip + 6 * D.C ip iy * D.C iy iq * D.Am iq iy *
      D.Am iy ip + 6 * D.C ip iy ^ 2 * D.Am iy ip ^ 2 - 3 * D.Am ip iq * D.Am iy ip * D.Am iy iy *
      D.Ap iq iy - 3 * D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy iy - 6 * D.C ip iy *
      D.C iq ip * D.Am iy iq * D.Am iy iy - 3 * D.C ip iy * D.C iq iy * D.Am iy ip * D.Am iy iq -
      3 * D.C ip iy * D.C iy iq * D.Am iq ip * D.Am iy iy) / 48 + ci D.ν ^ 2 * rs D.ν l (-3) *
      rs D.ν l 1 * (2 * D.C ip iy * D.C iy ip * D.Am ip iy * D.Am iy ip - D.C ip iy * D.C iy ip *
      D.Am iq iy * D.Am iy iq) / 16 + ci D.ν ^ 2 * rs D.ν l (-3) ^ 2 * (3 * D.Am ip iq *
      D.Am iq ip * D.Am iy iq * D.Ap iq iy + 6 * D.C ip iy * D.C iq ip * D.Am iq iq * D.Am iy iq +
      3 * D.C ip iy * D.C iq iq * D.Am iq ip * D.Am iy iq + 6 * D.C ip iy * D.C iy iy * D.Am ip ip *
      D.Am iy ip - 6 * D.Am ip ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy - 2 * D.Am ip iy *
      D.Am iq ip * D.Am iy iq * D.Ap ip ip - 3 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap ip iq -
      6 * D.C ip ip * D.C ip iy * D.Am ip ip * D.Am iy ip - 6 * D.C ip iq * D.C ip iy * D.Am iq ip *
      D.Am iy ip - 6 * D.C ip iq * D.C iq iy * D.Am iq ip * D.Am iy iq - 6 * D.C ip iy * D.C iq ip *
      D.Am ip ip * D.Am iy iq - 3 * D.C ip iy * D.C iy ip * D.Am ip iq * D.Am iq ip - 6 *
      D.C ip iy * D.C iy iq * D.Am iq ip * D.Am iq iq - 3 * D.C ip iy * D.C iy iy * D.Am iq ip *
      D.Am iy iq) / 48 + ci D.ν ^ 2 * rs D.ν l (-5) * rs D.ν l (-1) * (D.Am ip iy * D.Am iy ip ^ 2 *
      D.Ap ip iy + 2 * D.Am iq iy * D.Am iy ip * D.Am iy iq * D.Ap ip iy) / 16 + ci D.ν ^ 2 *
      rs D.ν l (-5) * rs D.ν l (-3) * (2 * D.Am ip ip * D.Am iy ip * D.Am iy iy * D.Ap ip iy -
      D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap ip iy) / 16 - ci D.ν ^ 2 * rs D.ν l (-5) ^ 2 *
      (D.Am ip iq * D.Am iq ip * D.Am iy ip * D.Ap ip iy + 2 * D.Am iq ip * D.Am iq iq *
      D.Am iy iq * D.Ap ip iy) / 16 + ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 3 * (2 * D.Am ip ip *
      D.Am ip iy * D.Am iy iy * D.Ap iy ip - D.Am ip iq * D.Am iq iy * D.Am iy iy *
      D.Ap iy ip) / 16 + ci D.ν ^ 2 * rs D.ν l 1 ^ 2 * (D.Am ip iq * D.Am iq ip * D.Am iq iy *
      D.Ap iy iq + D.C ip ip * D.C iy ip * D.Am ip iq * D.Am iq iy + 2 * D.C iy ip * D.C iy iy *
      D.Am ip ip * D.Am ip iy - 2 * D.Am ip ip * D.Am ip iy * D.Am iq ip * D.Ap iy iq - 2 *
      D.C ip ip * D.C iy ip * D.Am ip ip * D.Am ip iy - D.C iy ip * D.C iy iy * D.Am ip iq *
      D.Am iq iy) / 16 + ci D.ν ^ 3 * rs D.ν l (-1) * (12 * D.Am ip ip * D.Am ip iq * D.Am iy ip *
      D.Ap iq iy + 12 * D.Am ip ip * D.Am ip iy * D.Am iy iq * D.Ap iq ip + 18 * D.Am ip ip ^ 2 *
      D.Am iy ip * D.Ap ip iy + 6 * D.Am ip iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip + 6 *
      D.Am ip iq * D.Am iq iy * D.Am iy ip * D.Ap iq iq + 18 * D.Am ip iy * D.Am iq ip *
      D.Am iq iq * D.Ap iy iq + 6 * D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap iq iq + 12 *
      D.C ip ip * D.C ip iq * D.Am iq iy * D.Am iy ip + 12 * D.C ip ip * D.C iq ip * D.Am ip iy *
      D.Am iy iq + 3 * D.C ip ip * D.C iq iy * D.Am ip iq * D.Am iy ip + 3 * D.C ip ip * D.C iy iq *
      D.Am ip iy * D.Am iq ip + 12 * D.C ip iq * D.C iq ip * D.Am iq iy * D.Am iy iq + 18 *
      D.C ip iq * D.C iq iy * D.Am ip ip * D.Am iy ip + 18 * D.C ip iq * D.C iq iy * D.Am iq iq *
      D.Am iy ip + 18 * D.C ip iq * D.C iy ip * D.Am ip iy * D.Am iq ip + 18 * D.C ip iq *
      D.C iy iq * D.Am iq ip * D.Am iq iy + 12 * D.C ip iy * D.C iq ip * D.Am ip ip * D.Am iy iq +
      6 * D.C ip iy * D.C iq ip * D.Am ip iq * D.Am iy ip + 18 * D.C ip iy * D.C iy iq *
      D.Am ip ip * D.Am iq ip + 12 * D.C iq ip * D.C iy ip * D.Am ip iq * D.Am ip iy + 6 *
      D.C iq ip * D.C iy iq * D.Am ip ip * D.Am ip iy + 6 * D.C iq iy * D.C iy ip * D.Am ip ip *
      D.Am ip iq - 12 * D.Am ip ip * D.Am ip iy * D.Am iq ip * D.Ap iy iq - 8 * D.Am ip ip *
      D.Am ip iy * D.Am iy ip * D.Ap ip ip - 12 * D.Am ip ip * D.Am iq iy * D.Am iy ip *
      D.Ap ip iq - 6 * D.Am ip ip ^ 2 * D.Am ip iy * D.Ap iy ip - 3 * D.Am ip iq * D.Am iq ip *
      D.Am iy ip * D.Ap ip iy - 6 * D.Am ip iq * D.Am iq iq * D.Am iy ip * D.Ap iq iy - 4 *
      D.Am ip iq * D.Am iq iy * D.Am iy ip * D.Ap ip ip - 6 * D.Am ip iy * D.Am iq ip * D.Am iy ip *
      D.Ap ip iq - 12 * D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap ip ip - 6 * D.Am ip iy *
      D.Am iq iq * D.Am iy iq * D.Ap iq ip - 6 * D.Am iq iq * D.Am iq iy * D.Am iy ip * D.Ap ip iq -
      12 * D.C ip iq * D.C ip iy * D.Am iq ip * D.Am iy ip - 12 * D.C ip iq * D.C iq ip *
      D.Am ip iy * D.Am iy ip - 12 * D.C ip iq * D.C iq iq * D.Am iq iy * D.Am iy ip - 12 *
      D.C ip iq * D.C iy ip * D.Am ip ip * D.Am iq iy - 12 * D.C ip iy * D.C iy ip *
      D.Am ip ip ^ 2 - 12 * D.C iq ip * D.C iq iq * D.Am ip iy * D.Am iy iq - 6 * D.C iq ip *
      D.C iq iy * D.Am ip iq * D.Am iy iq - 6 * D.C iq ip * D.C iy iq * D.Am ip iy * D.Am iq iq -
      3 * D.C iq iq * D.C iq iy * D.Am ip iq * D.Am iy ip - 3 * D.C iq iq * D.C iy iq * D.Am ip iy *
      D.Am iq ip - 3 * D.C iq iy * D.C iy iq * D.Am ip iq * D.Am iq ip) / 192 + ci D.ν ^ 3 *
      rs D.ν l (-3) * (18 * D.Am ip ip * D.Am ip iq * D.Am iy ip * D.Ap iq iy + 54 * D.Am ip ip *
      D.Am iq ip * D.Am iy iq * D.Ap ip iy + 10 * D.Am ip iy * D.Am iq ip * D.Am iy iq *
      D.Ap ip ip + 18 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap ip iq + 9 * D.C ip ip *
      D.C ip iy * D.Am iq ip * D.Am iy iq + 54 * D.C ip iq * D.C ip iy * D.Am iq ip * D.Am iy ip +
      54 * D.C ip iq * D.C iq iy * D.Am iq ip * D.Am iy iq + 18 * D.C ip iy * D.C iq ip *
      D.Am ip ip * D.Am iy iq + 36 * D.C ip iy * D.C iq ip * D.Am ip iq * D.Am iy ip + 18 *
      D.C ip iy * D.C iy ip * D.Am ip iq * D.Am iq ip + 54 * D.C ip iy * D.C iy iq * D.Am iq ip *
      D.Am iq iq - 12 * D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap ip ip - 18 * D.Am ip ip *
      D.Am iq iy * D.Am iy ip * D.Ap ip iq - 36 * D.Am ip ip ^ 2 * D.Am iy ip * D.Ap ip iy - 9 *
      D.Am ip iq * D.Am iq ip * D.Am iy iq * D.Ap iq iy - 36 * D.C ip iq * D.C iq iy * D.Am ip ip *
      D.Am iy ip - 18 * D.C ip iy * D.C iq ip * D.Am iq iq * D.Am iy iq - 9 * D.C ip iy *
      D.C iq iq * D.Am iq ip * D.Am iy iq - 18 * D.C ip iy * D.C iy ip * D.Am ip ip ^ 2 - 36 *
      D.C ip iy * D.C iy iq * D.Am ip ip * D.Am iq ip) / 576 + ci D.ν ^ 3 * rs D.ν l (-5) *
      (D.Am ip iq * D.Am iq ip * D.Am iy ip * D.Ap ip iy + 3 * D.Am iq ip * D.Am iq iq *
      D.Am iy iq * D.Ap ip iy - 2 * D.Am ip ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy -
      D.Am ip ip ^ 2 * D.Am iy ip * D.Ap ip iy) / 32 + ci D.ν ^ 3 * rs D.ν l 1 * (2 * D.Am ip ip *
      D.Am ip iq * D.Am iq iy * D.Ap iy ip + 6 * D.Am ip ip * D.Am ip iy * D.Am iq ip * D.Ap iy iq +
      4 * D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap ip ip + 2 * D.Am ip ip * D.Am ip iy *
      D.Am iy iq * D.Ap iq ip + D.C ip ip * D.C iy ip * D.Am ip iq * D.Am iq iy + 6 * D.C ip iq *
      D.C iy ip * D.Am ip ip * D.Am iq iy + 6 * D.C ip iq * D.C iy ip * D.Am iq iq * D.Am iq iy +
      6 * D.C ip iy * D.C iy ip * D.Am ip ip ^ 2 + 2 * D.C iq ip * D.C iy ip * D.Am ip iq *
      D.Am ip iy + 4 * D.C iq ip * D.C iy iq * D.Am ip ip * D.Am ip iy + 4 * D.C iq iy * D.C iy ip *
      D.Am ip ip * D.Am ip iq - 4 * D.Am ip ip ^ 2 * D.Am ip iy * D.Ap iy ip - D.Am ip iq *
      D.Am iq ip * D.Am iq iy * D.Ap iy iq - 2 * D.Am ip iq * D.Am iq iy * D.Am iy ip * D.Ap ip ip -
      D.Am ip iq * D.Am iq iy * D.Am iy iq * D.Ap iq ip - 4 * D.C ip iq * D.C iy ip * D.Am ip iy *
      D.Am iq ip - D.C ip iy * D.C iy ip * D.Am ip iq * D.Am iq ip - 2 * D.C iq ip * D.C iy iq *
      D.Am ip iq * D.Am iq iy - D.C iq iq * D.C iy ip * D.Am ip iq * D.Am iq iy - 2 * D.C iq iy *
      D.C iy ip * D.Am ip iq * D.Am iq iq) / 64 + ci D.ν ^ 3 * rs D.ν l 3 * (4 * D.Am ip ip *
      D.Am ip iq * D.Am iq iy * D.Ap iy ip + 6 * D.Am ip ip ^ 2 * D.Am ip iy * D.Ap iy ip -
      D.Am ip iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip - 2 * D.Am ip iq * D.Am iq iq * D.Am iq iy *
      D.Ap iy ip) / 64 + ci D.ν ^ 4 * (8 * D.Am ip ip * D.Am ip iq * D.Am iq ip * D.Ap ip ip + 72 *
      D.Am ip ip * D.Am ip iq * D.Am iq iq * D.Ap iq ip + 216 * D.Am ip ip ^ 2 * D.Am iq ip *
      D.Ap ip iq + 48 * D.Am ip ip ^ 3 * D.Ap ip ip + 72 * D.Am ip iq * D.Am iq ip * D.Am iq iq *
      D.Ap iq iq + 9 * D.Am ip iq ^ 2 * D.Am iq ip * D.Ap iq ip + 54 * D.C ip ip * D.C ip iq *
      D.Am iq ip * D.Am iq iq + 54 * D.C ip ip * D.C iq ip * D.Am ip iq * D.Am iq iq + 18 *
      D.C ip ip * D.C iq iq * D.Am ip iq * D.Am iq ip + 36 * D.C ip iq * D.C iq ip *
      D.Am ip ip ^ 2 + 108 * D.C ip iq * D.C iq ip * D.Am iq iq ^ 2 + 198 * D.C ip iq * D.C iq iq *
      D.Am ip ip * D.Am iq ip + 90 * D.C iq ip * D.C iq iq * D.Am ip ip * D.Am ip iq + 36 *
      D.C iq ip ^ 2 * D.Am ip iq ^ 2 - 144 * D.Am ip ip * D.Am iq ip * D.Am iq iq * D.Ap ip iq -
      36 * D.Am ip ip ^ 2 * D.Am ip iq * D.Ap iq ip - 80 * D.Am ip iq * D.Am iq ip * D.Am iq iq *
      D.Ap ip ip - 36 * D.Am ip iq * D.Am iq ip ^ 2 * D.Ap ip iq - 18 * D.Am ip iq *
      D.Am iq iq ^ 2 * D.Ap iq ip - 72 * D.Am iq ip * D.Am iq iq ^ 2 * D.Ap ip iq - 198 *
      D.C ip ip * D.C ip iq * D.Am ip ip * D.Am iq ip - 90 * D.C ip ip * D.C iq ip * D.Am ip ip *
      D.Am ip iq - 9 * D.C ip ip ^ 2 * D.Am ip iq * D.Am iq ip - 108 * D.C ip iq * D.C iq ip *
      D.Am ip iq * D.Am iq ip - 54 * D.C ip iq * D.C iq iq * D.Am iq ip * D.Am iq iq - 180 *
      D.C ip iq ^ 2 * D.Am iq ip ^ 2 - 54 * D.C iq ip * D.C iq iq * D.Am ip iq * D.Am iq iq - 9 *
      D.C iq iq ^ 2 * D.Am ip iq * D.Am iq ip) / 2304, -(ci D.ν * rs D.ν l (-1) * rs D.ν l 1 *
      rs D.ν l 3 * D.Am iq iy * D.Am iy iy ^ 2 * D.Ap iy ip / 2) + ci D.ν * rs D.ν l (-1) *
      rs D.ν l 1 ^ 2 * (D.Am iq ip * D.Am iq iy * D.Am iy iy * D.Ap iy iq + D.C ip ip * D.C iy ip *
      D.Am iq iy * D.Am iy iy - D.C iy ip * D.C iy iy * D.Am iq iy * D.Am iy iy) / 2 + ci D.ν *
      rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.Am iq ip * D.Am iq iy * D.Am iy iy * D.Ap iy iq +
      D.C ip ip * D.C iy ip * D.Am iq iy * D.Am iy iy + D.C ip iy * D.C iy ip * D.Am iq iy *
      D.Am iy ip + D.C iy ip * D.C iy iq * D.Am iq iy ^ 2 - D.Am iq iy * D.Am iy ip * D.Am iy iy *
      D.Ap iy iy - D.C iy ip * D.C iy iy * D.Am iq iy * D.Am iy iy) / 2 + ci D.ν *
      rs D.ν l (-1) ^ 2 * rs D.ν l 3 * D.Am ip iy * D.Am iq iy * D.Am iy ip * D.Ap iy ip / 2 +
      ci D.ν * rs D.ν l (-1) ^ 3 * (D.Am iq iy * D.Am iy ip ^ 2 * D.Ap ip iy + 2 * D.C ip ip *
      D.C iy iy * D.Am iq iy * D.Am iy ip + D.C iq iy * D.C iy iq * D.Am iq iy * D.Am iy ip + 2 *
      D.C iy iq * D.C iy iy * D.Am iq ip * D.Am iq iy - D.Am iq ip * D.Am iq iy * D.Am iy ip *
      D.Ap ip iq - D.C ip ip * D.C iy iq * D.Am iq ip * D.Am iq iy - D.C ip ip ^ 2 * D.Am iq iy *
      D.Am iy ip - D.C iq iq * D.C iy iq * D.Am iq ip * D.Am iq iy - D.C iy iy ^ 2 * D.Am iq iy *
      D.Am iy ip) / 2 - ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) * rs D.ν l 1 * D.C iq iy *
      D.C iy ip * D.Am iy iy ^ 2 / 2 + ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) ^ 2 * (D.Am iq ip *
      D.Am iq iy * D.Am iy iq * D.Ap iy iy + D.C ip ip * D.C iq iy * D.Am iy ip * D.Am iy iy +
      D.C iq iy * D.C iy iq * D.Am iq ip * D.Am iy iy - D.Am iq iy * D.Am iy ip * D.Am iy iy *
      D.Ap iy iy - D.C iq iy * D.C iy iy * D.Am iy ip * D.Am iy iy) / 2 + ci D.ν *
      rs D.ν l (-3) ^ 2 * rs D.ν l (-1) * (D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap iy iy +
      D.C ip ip * D.C iq iy * D.Am iy ip * D.Am iy iy + D.C iq iy * D.C iy iq * D.Am iq ip *
      D.Am iy iy + D.C iq iy ^ 2 * D.Am iy ip * D.Am iy iq - D.C iq iy * D.C iy iy * D.Am iy ip *
      D.Am iy iy) / 2 + ci D.ν * rs D.ν l (-3) ^ 2 * rs D.ν l 1 * D.C iq iy * D.C iy ip *
      D.Am iq iy * D.Am iy iq / 2 + ci D.ν * rs D.ν l (-3) ^ 3 * (2 * D.C iq iy * D.C iy iy *
      D.Am iq ip * D.Am iy iq - D.C ip ip * D.C iq iy * D.Am iq ip * D.Am iy iq - D.C iq iq *
      D.C iq iy * D.Am iq ip * D.Am iy iq) / 2 - ci D.ν * rs D.ν l (-5) * rs D.ν l (-3) *
      rs D.ν l (-1) * D.Am iy ip * D.Am iy iy ^ 2 * D.Ap iq iy / 2 + ci D.ν * rs D.ν l (-5) *
      rs D.ν l (-3) ^ 2 * D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap iq iy / 2 + ci D.ν *
      rs D.ν l (-5) ^ 2 * rs D.ν l (-3) * D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap iq iy / 2 +
      ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 1 * (2 * D.Am ip ip * D.Am iq iy * D.Am iy iy *
      D.Ap iy ip + 2 * D.Am ip iy * D.Am iq ip * D.Am iy ip * D.Ap iy iy + 2 * D.C ip iy *
      D.C iy ip * D.Am iq ip * D.Am iy iy + D.C iq ip * D.C iy ip * D.Am ip iy * D.Am iy iy + 2 *
      D.C iq iq * D.C iy ip * D.Am iq iy * D.Am iy iy + 2 * D.C iy ip ^ 2 * D.Am ip iy *
      D.Am iq iy - 2 * D.Am iq ip * D.Am iq iy * D.Am iy iy * D.Ap iy iq - 2 * D.Am iq iq *
      D.Am iq iy * D.Am iy ip * D.Ap iy iy - 2 * D.Am iq iy * D.Am iy ip * D.Am iy iy * D.Ap ip ip -
      D.Am iq iy * D.Am iy iq * D.Am iy iy * D.Ap iq ip - 2 * D.C ip ip * D.C iy ip * D.Am iq iy *
      D.Am iy iy - 2 * D.C ip iy * D.C iy ip * D.Am iq iy * D.Am iy ip - 2 * D.C iq ip * D.C iy iq *
      D.Am iq iy * D.Am iy iy - 2 * D.C iq iy * D.C iy ip * D.Am iq iq * D.Am iy iy - 2 *
      D.C iq iy * D.C iy ip * D.Am iq iy * D.Am iy iq - 2 * D.C iy ip * D.C iy iq *
      D.Am iq iy ^ 2) / 8 - ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 3 * (D.Am ip iy * D.Am iq iy *
      D.Am iy ip * D.Ap iy ip + D.Am iq iy ^ 2 * D.Am iy iq * D.Ap iy ip) / 4 + ci D.ν ^ 2 *
      rs D.ν l (-1) ^ 2 * (D.Am ip iq * D.Am iq iy * D.Am iy ip * D.Ap iq ip + D.Am ip iy *
      D.Am iq iy * D.Am iy ip * D.Ap iy ip + 2 * D.Am iq ip * D.Am iq iy * D.Am iy ip * D.Ap ip iq +
      2 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap iq iq + 2 * D.Am iq iy ^ 2 * D.Am iy ip *
      D.Ap iy iq + 2 * D.C ip ip * D.C iq ip * D.Am iq iy * D.Am iy iq + 2 * D.C ip ip * D.C iq iy *
      D.Am iq iq * D.Am iy ip + 2 * D.C ip ip * D.C iy iq * D.Am iq ip * D.Am iq iy + 2 *
      D.C ip ip ^ 2 * D.Am iq iy * D.Am iy ip + 2 * D.C ip iq * D.C iq ip * D.Am iq iy *
      D.Am iy ip + 2 * D.C ip iy * D.C iy ip * D.Am iq iy * D.Am iy ip + 2 * D.C ip iy * D.C iy iy *
      D.Am iq ip * D.Am iy ip + 2 * D.C iq ip * D.C iy iq * D.Am iq iq * D.Am iq iy + D.C iq ip *
      D.C iy iy * D.Am ip iy * D.Am iy ip + 2 * D.C iq iq * D.C iy iy * D.Am iq iy * D.Am iy ip +
      2 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Am iq iq + 2 * D.C iy ip * D.C iy iy * D.Am ip ip *
      D.Am iq iy - D.Am ip iq * D.Am iq ip * D.Am iq iy * D.Ap iy ip - 2 * D.Am iq ip * D.Am iq iq *
      D.Am iq iy * D.Ap iy iq - 2 * D.Am iq iy * D.Am iy ip * D.Am iy iq * D.Ap iq iy - 2 *
      D.Am iq iy * D.Am iy ip ^ 2 * D.Ap ip iy - 2 * D.C ip ip * D.C ip iy * D.Am iq ip *
      D.Am iy ip - D.C ip ip * D.C iq ip * D.Am ip iy * D.Am iy ip - 2 * D.C ip ip * D.C iq iq *
      D.Am iq iy * D.Am iy ip - 2 * D.C ip ip * D.C iy ip * D.Am ip ip * D.Am iq iy - 2 *
      D.C ip ip * D.C iy iy * D.Am iq iy * D.Am iy ip - 2 * D.C ip iq * D.C iy ip * D.Am iq ip *
      D.Am iq iy - 2 * D.C ip iy * D.C iy iq * D.Am iq ip ^ 2 - 2 * D.C iq ip * D.C iy iq *
      D.Am ip ip * D.Am iq iy - D.C iq ip * D.C iy iq * D.Am ip iy * D.Am iq ip - 2 * D.C iq ip *
      D.C iy iy * D.Am iq iy * D.Am iy iq - 2 * D.C iq iy * D.C iy iq * D.Am iq iy * D.Am iy ip -
      2 * D.C iq iy * D.C iy iy * D.Am iq iq * D.Am iy ip - 2 * D.C iy iq * D.C iy iy * D.Am iq ip *
      D.Am iq iy) / 8 + ci D.ν ^ 2 * rs D.ν l (-3) * rs D.ν l (-1) * (6 * D.Am ip ip * D.Am iq iy *
      D.Am iy ip * D.Ap iy iy + 2 * D.Am ip iy * D.Am iy ip * D.Am iy iy * D.Ap iq ip + 6 *
      D.Am iq ip * D.Am iy ip * D.Am iy iy * D.Ap ip iy + 3 * D.Am iq iy * D.Am iy ip * D.Am iy iy *
      D.Ap iq iq + 3 * D.C ip iy * D.C iq ip * D.Am iy ip * D.Am iy iy + 6 * D.C ip iy * D.C iq iy *
      D.Am iy ip ^ 2 + 6 * D.C iq iq * D.C iq iy * D.Am iy ip * D.Am iy iy + 6 * D.C iq iy *
      D.C iy ip * D.Am ip ip * D.Am iy iy + 3 * D.C iq iy * D.C iy ip * D.Am ip iy * D.Am iy ip +
      6 * D.C iq iy * D.C iy iq * D.Am iq iy * D.Am iy ip - 6 * D.Am iq ip * D.Am iq iy *
      D.Am iy iq * D.Ap iy iy - 6 * D.Am iq iq * D.Am iy ip * D.Am iy iy * D.Ap iq iy - 6 *
      D.C ip ip * D.C iq iy * D.Am iy ip * D.Am iy iy - 6 * D.C iq ip * D.C iq iy * D.Am iy iq *
      D.Am iy iy - 6 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Am iy iy - 6 * D.C iq iy ^ 2 *
      D.Am iy ip * D.Am iy iq) / 24 + ci D.ν ^ 2 * rs D.ν l (-3) * rs D.ν l 1 * (D.C iq iy *
      D.C iy ip * D.Am ip iy * D.Am iy ip - D.C iq iy * D.C iy ip * D.Am iq iy * D.Am iy iq) / 4 +
      ci D.ν ^ 2 * rs D.ν l (-3) ^ 2 * (6 * D.Am iq ip * D.Am iq iq * D.Am iy iq * D.Ap iq iy + 6 *
      D.C ip ip * D.C iq iy * D.Am iq ip * D.Am iy iq + 6 * D.C iq ip * D.C iq iy * D.Am iq iq *
      D.Am iy iq + 6 * D.C iq iy * D.C iy iy * D.Am ip ip * D.Am iy ip - 2 * D.Am ip iy *
      D.Am iq ip * D.Am iy iq * D.Ap iq ip - 3 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap iq iq -
      6 * D.Am iq ip ^ 2 * D.Am iy iq * D.Ap ip iy - 6 * D.C ip ip * D.C iq iy * D.Am ip ip *
      D.Am iy ip - 6 * D.C ip iq * D.C iq iy * D.Am iq ip * D.Am iy ip - 3 * D.C ip iy * D.C iq ip *
      D.Am iq ip * D.Am iy iq - 6 * D.C iq ip * D.C iq iy * D.Am ip ip * D.Am iy iq - 3 *
      D.C iq iy * D.C iy ip * D.Am ip iq * D.Am iq ip - 6 * D.C iq iy * D.C iy iq * D.Am iq ip *
      D.Am iq iq - 6 * D.C iq iy * D.C iy iy * D.Am iq ip * D.Am iy iq) / 24 + ci D.ν ^ 2 *
      rs D.ν l (-5) * rs D.ν l (-1) * (D.Am ip iy * D.Am iy ip ^ 2 * D.Ap iq iy + 2 * D.Am iq iy *
      D.Am iy ip * D.Am iy iq * D.Ap iq iy) / 8 + ci D.ν ^ 2 * rs D.ν l (-5) * rs D.ν l (-3) *
      (D.Am ip ip * D.Am iy ip * D.Am iy iy * D.Ap iq iy - D.Am iq ip * D.Am iy iq * D.Am iy iy *
      D.Ap iq iy) / 4 - ci D.ν ^ 2 * rs D.ν l (-5) ^ 2 * (D.Am ip iq * D.Am iq ip * D.Am iy ip *
      D.Ap iq iy + 2 * D.Am iq ip * D.Am iq iq * D.Am iy iq * D.Ap iq iy) / 8 + ci D.ν ^ 2 *
      rs D.ν l 1 * rs D.ν l 3 * (D.Am ip iy * D.Am iq ip * D.Am iy iy * D.Ap iy ip - D.Am iq iq *
      D.Am iq iy * D.Am iy iy * D.Ap iy ip) / 4 + ci D.ν ^ 2 * rs D.ν l 1 ^ 2 * (D.Am iq ip *
      D.Am iq iq * D.Am iq iy * D.Ap iy iq + D.C ip ip * D.C iy ip * D.Am iq iq * D.Am iq iy +
      D.C iy ip * D.C iy iy * D.Am ip iy * D.Am iq ip - D.Am ip iy * D.Am iq ip ^ 2 * D.Ap iy iq -
      D.C ip ip * D.C iy ip * D.Am ip iy * D.Am iq ip - D.C iy ip * D.C iy iy * D.Am iq iq *
      D.Am iq iy) / 4 + ci D.ν ^ 3 * rs D.ν l (-1) * (24 * D.Am ip ip * D.Am iq ip * D.Am iy ip *
      D.Ap ip iy + 12 * D.Am ip ip * D.Am iq iy * D.Am iy iq * D.Ap iq ip + 9 * D.Am ip iq *
      D.Am iq ip * D.Am iq iy * D.Ap iy ip + 12 * D.Am ip iq * D.Am iq ip * D.Am iy ip *
      D.Ap iq iy + 6 * D.Am ip iy * D.Am iq iq * D.Am iy ip * D.Ap iq ip + 24 * D.Am iq ip *
      D.Am iq iq * D.Am iq iy * D.Ap iy iq + 6 * D.Am iq iq * D.Am iq iy * D.Am iy ip * D.Ap iq iq +
      12 * D.C ip ip * D.C ip iy * D.Am iq ip * D.Am iy ip + 6 * D.C ip ip * D.C iq ip *
      D.Am ip iy * D.Am iy ip + 24 * D.C ip ip * D.C iq iq * D.Am iq iy * D.Am iy ip + 12 *
      D.C ip ip * D.C iy ip * D.Am ip ip * D.Am iq iy + 24 * D.C ip iq * D.C iq iy * D.Am iq ip *
      D.Am iy ip + 24 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Am iq iy + 12 * D.C ip iy *
      D.C iq ip * D.Am iq ip * D.Am iy iq + 12 * D.C ip iy * D.C iq ip * D.Am iq iq * D.Am iy ip +
      24 * D.C ip iy * D.C iy iq * D.Am iq ip ^ 2 + 9 * D.C iq ip * D.C iq iy * D.Am ip iq *
      D.Am iy ip + 12 * D.C iq ip * D.C iy ip * D.Am ip iq * D.Am iq iy + 12 * D.C iq ip *
      D.C iy iq * D.Am ip ip * D.Am iq iy + 9 * D.C iq ip * D.C iy iq * D.Am ip iy * D.Am iq ip +
      6 * D.C iq ip ^ 2 * D.Am ip iy * D.Am iy iq + 12 * D.C iq iq * D.C iq iy * D.Am iq iq *
      D.Am iy ip + 12 * D.C iq iq * D.C iy iq * D.Am iq ip * D.Am iq iy + 12 * D.C iq iy *
      D.C iy ip * D.Am ip ip * D.Am iq iq - 2 * D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap iq ip -
      12 * D.Am ip ip * D.Am iq ip * D.Am iq iy * D.Ap iy iq - 6 * D.Am ip ip ^ 2 * D.Am iq iy *
      D.Ap iy ip - 10 * D.Am ip iq * D.Am iq iy * D.Am iy ip * D.Ap iq ip - 6 * D.Am ip iy *
      D.Am iq ip * D.Am iy ip * D.Ap ip ip - 3 * D.Am ip iy * D.Am iq ip * D.Am iy ip * D.Ap iq iq -
      12 * D.Am iq ip * D.Am iq iq * D.Am iy ip * D.Ap ip iy - 24 * D.Am iq ip * D.Am iq iy *
      D.Am iy ip * D.Ap ip iq - 12 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap ip ip - 6 *
      D.Am iq iq * D.Am iq iy * D.Am iy iq * D.Ap iq ip - 12 * D.Am iq iq ^ 2 * D.Am iy ip *
      D.Ap iq iy - 12 * D.C ip ip * D.C iq iy * D.Am iq iq * D.Am iy ip - 12 * D.C ip ip *
      D.C iy iq * D.Am iq ip * D.Am iq iy - 12 * D.C ip ip ^ 2 * D.Am iq iy * D.Am iy ip - 18 *
      D.C ip iq * D.C iq ip * D.Am iq iy * D.Am iy ip - 6 * D.C ip iy * D.C iq ip * D.Am ip ip *
      D.Am iy ip - 12 * D.C ip iy * D.C iq iq * D.Am iq ip * D.Am iy ip - 12 * D.C ip iy *
      D.C iy ip * D.Am ip ip * D.Am iq ip - 6 * D.C iq ip * D.C iq iq * D.Am ip iy * D.Am iy ip -
      12 * D.C iq ip * D.C iq iy * D.Am iq iq * D.Am iy iq - 6 * D.C iq ip * D.C iy ip *
      D.Am ip ip * D.Am ip iy - 12 * D.C iq ip * D.C iy iq * D.Am iq iq * D.Am iq iy - 12 *
      D.C iq iq * D.C iy ip * D.Am ip ip * D.Am iq iy - 12 * D.C iq iq ^ 2 * D.Am iq iy *
      D.Am iy ip - 12 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Am iq iq) / 96 + ci D.ν ^ 3 *
      rs D.ν l (-3) * (36 * D.Am ip ip * D.Am iq iq * D.Am iy ip * D.Ap iq iy + 16 * D.Am ip iy *
      D.Am iq ip * D.Am iy iq * D.Ap iq ip + 27 * D.Am iq ip * D.Am iq iy * D.Am iy iq *
      D.Ap iq iq + 72 * D.Am iq ip ^ 2 * D.Am iy iq * D.Ap ip iy + 36 * D.C ip ip * D.C iq iy *
      D.Am ip ip * D.Am iy ip + 72 * D.C ip iq * D.C iq iy * D.Am iq ip * D.Am iy ip + 27 *
      D.C ip iy * D.C iq ip * D.Am iq ip * D.Am iy iq + 36 * D.C iq ip * D.C iq iy * D.Am ip ip *
      D.Am iy iq + 36 * D.C iq ip * D.C iq iy * D.Am ip iq * D.Am iy ip + 36 * D.C iq iq *
      D.C iq iy * D.Am iq ip * D.Am iy iq + 27 * D.C iq iy * D.C iy ip * D.Am ip iq * D.Am iq ip +
      72 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Am iq iq - 12 * D.Am ip ip * D.Am ip iy *
      D.Am iy ip * D.Ap iq ip - 36 * D.Am ip ip * D.Am iq ip * D.Am iy ip * D.Ap ip iy - 18 *
      D.Am ip ip * D.Am iq iy * D.Am iy ip * D.Ap iq iq - 36 * D.Am iq ip * D.Am iq iq *
      D.Am iy iq * D.Ap iq iy - 36 * D.C ip ip * D.C iq iy * D.Am iq ip * D.Am iy iq - 18 *
      D.C ip iy * D.C iq ip * D.Am ip ip * D.Am iy ip - 36 * D.C iq ip * D.C iq iy * D.Am iq iq *
      D.Am iy iq - 36 * D.C iq iq * D.C iq iy * D.Am ip ip * D.Am iy ip - 18 * D.C iq iy *
      D.C iy ip * D.Am ip ip ^ 2 - 36 * D.C iq iy * D.C iy iq * D.Am ip ip * D.Am iq ip) / 288 +
      ci D.ν ^ 3 * rs D.ν l (-5) * (3 * D.Am ip iq * D.Am iq ip * D.Am iy ip * D.Ap iq iy + 8 *
      D.Am iq ip * D.Am iq iq * D.Am iy iq * D.Ap iq iy - 4 * D.Am ip ip * D.Am iq ip * D.Am iy iq *
      D.Ap iq iy - 2 * D.Am ip ip ^ 2 * D.Am iy ip * D.Ap iq iy) / 32 + ci D.ν ^ 3 * rs D.ν l 1 *
      (4 * D.Am ip ip * D.Am iq iq * D.Am iq iy * D.Ap iy ip + 4 * D.Am ip iy * D.Am iq ip *
      D.Am iy ip * D.Ap ip ip + 2 * D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap iq ip + 8 *
      D.Am ip iy * D.Am iq ip ^ 2 * D.Ap iy iq + 4 * D.C ip ip * D.C iy ip * D.Am ip iy *
      D.Am iq ip + 8 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Am iq iy + 8 * D.C ip iy * D.C iy ip *
      D.Am ip ip * D.Am iq ip + 3 * D.C iq ip * D.C iy ip * D.Am ip iq * D.Am iq iy + 4 *
      D.C iq ip * D.C iy ip * D.Am ip iy * D.Am iq iq + 4 * D.C iq ip * D.C iy iq * D.Am ip iy *
      D.Am iq ip + 4 * D.C iq iq * D.C iy ip * D.Am iq iq * D.Am iq iy + 4 * D.C iq iy * D.C iy ip *
      D.Am ip iq * D.Am iq ip - 4 * D.Am ip ip * D.Am ip iy * D.Am iq ip * D.Ap iy ip - 4 *
      D.Am iq ip * D.Am iq iq * D.Am iq iy * D.Ap iy iq - 4 * D.Am iq iq * D.Am iq iy * D.Am iy ip *
      D.Ap ip ip - 2 * D.Am iq iq * D.Am iq iy * D.Am iy iq * D.Ap iq ip - 4 * D.C ip ip *
      D.C iy ip * D.Am iq iq * D.Am iq iy - 4 * D.C ip iy * D.C iy ip * D.Am iq ip * D.Am iq iq -
      2 * D.C iq ip * D.C iy ip * D.Am ip ip * D.Am ip iy - 4 * D.C iq ip * D.C iy iq * D.Am iq iq *
      D.Am iq iy - 4 * D.C iq iq * D.C iy ip * D.Am ip iy * D.Am iq ip - 4 * D.C iq iy * D.C iy ip *
      D.Am iq iq ^ 2) / 32 + ci D.ν ^ 3 * rs D.ν l 3 * (2 * D.Am ip ip * D.Am ip iy * D.Am iq ip *
      D.Ap iy ip + D.Am ip iq * D.Am iq ip * D.Am iq iy * D.Ap iy ip - D.Am ip iy * D.Am iq ip *
      D.Am iq iq * D.Ap iy ip - D.Am iq iq ^ 2 * D.Am iq iy * D.Ap iy ip) / 8 + ci D.ν ^ 4 * (2 *
      D.Am ip ip * D.Am ip iq * D.Am iq ip * D.Ap iq ip + 288 * D.Am ip ip * D.Am iq ip ^ 2 *
      D.Ap ip iq + 72 * D.Am ip ip * D.Am iq iq ^ 2 * D.Ap iq ip + 36 * D.Am ip ip ^ 2 *
      D.Am iq ip * D.Ap ip ip + 18 * D.Am ip ip ^ 2 * D.Am iq ip * D.Ap iq iq + 12 *
      D.Am ip ip ^ 3 * D.Ap iq ip + 36 * D.Am ip iq * D.Am iq ip ^ 2 * D.Ap iq iq + 54 *
      D.Am iq ip * D.Am iq iq ^ 2 * D.Ap iq iq + 72 * D.C ip ip * D.C iq ip * D.Am ip ip *
      D.Am iq iq + 27 * D.C ip ip * D.C iq ip * D.Am ip iq * D.Am iq ip + 144 * D.C ip ip *
      D.C iq iq * D.Am iq ip * D.Am iq iq + 72 * D.C ip ip ^ 2 * D.Am ip ip * D.Am iq ip + 126 *
      D.C ip iq * D.C iq ip * D.Am iq ip * D.Am iq iq + 36 * D.C iq ip * D.C iq iq *
      D.Am ip ip ^ 2 + 126 * D.C iq ip ^ 2 * D.Am ip iq * D.Am iq iq + 72 * D.C iq iq ^ 2 *
      D.Am ip ip * D.Am iq ip - 36 * D.Am ip ip * D.Am iq ip * D.Am iq iq * D.Ap iq iq - 36 *
      D.Am ip ip ^ 2 * D.Am iq iq * D.Ap iq ip - 2 * D.Am ip iq * D.Am iq ip * D.Am iq iq *
      D.Ap iq ip - 18 * D.Am ip iq * D.Am iq ip ^ 2 * D.Ap ip ip - 72 * D.Am iq ip *
      D.Am iq iq ^ 2 * D.Ap ip ip - 288 * D.Am iq ip ^ 2 * D.Am iq iq * D.Ap ip iq - 36 *
      D.Am iq iq ^ 3 * D.Ap iq ip - 36 * D.C ip ip * D.C iq ip * D.Am ip ip ^ 2 - 144 * D.C ip ip *
      D.C iq iq * D.Am ip ip * D.Am iq ip - 72 * D.C ip ip ^ 2 * D.Am iq ip * D.Am iq iq - 54 *
      D.C ip iq * D.C iq ip * D.Am ip ip * D.Am iq ip - 72 * D.C iq ip * D.C iq iq * D.Am ip ip *
      D.Am iq iq - 27 * D.C iq ip * D.C iq iq * D.Am ip iq * D.Am iq ip - 90 * D.C iq ip ^ 2 *
      D.Am ip ip * D.Am ip iq - 72 * D.C iq iq ^ 2 * D.Am iq ip * D.Am iq iq) / 1152] ![ci D.ν *
      rs D.ν l (-3) * rs D.ν l (-1) * rs D.ν l 1 * (2 * D.Am iy ip * D.Am iy iy ^ 2 * D.Ap ip ip +
      D.Am iy iq * D.Am iy iy ^ 2 * D.Ap iq ip + 2 * D.C iq ip * D.C iy iq * D.Am iy iy ^ 2 + 2 *
      D.C iq iy * D.C iy ip * D.Am iy iq * D.Am iy iy - 2 * D.Am ip ip * D.Am iy iy ^ 2 *
      D.Ap iy ip - 2 * D.Am ip iy * D.Am iy ip ^ 2 * D.Ap iy iy - 2 * D.C ip iy * D.C iy ip *
      D.Am iy ip * D.Am iy iy - 2 * D.C iy ip * D.C iy iq * D.Am iq iy * D.Am iy iy - 3 *
      D.C iy ip ^ 2 * D.Am ip iy * D.Am iy iy) / 4 + ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) *
      rs D.ν l 3 * D.Am iq iy * D.Am iy iq * D.Am iy iy * D.Ap iy ip / 2 + ci D.ν * rs D.ν l (-3) *
      rs D.ν l (-1) ^ 2 * (D.Am ip iq * D.Am iq ip * D.Am iy iy * D.Ap iy ip + 2 * D.Am iq ip *
      D.Am iq iq * D.Am iy iy * D.Ap iy iq + 2 * D.Am iy ip * D.Am iy iq * D.Am iy iy * D.Ap iq iy +
      2 * D.C ip ip * D.C ip iy * D.Am iy ip ^ 2 + 2 * D.C ip ip * D.C iy ip * D.Am ip ip *
      D.Am iy iy + D.C ip ip * D.C iy ip * D.Am ip iy * D.Am iy ip + 2 * D.C ip ip * D.C iy iq *
      D.Am iq iy * D.Am iy ip + 2 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Am iy iy + 2 *
      D.C ip iy * D.C iy iq * D.Am iq ip * D.Am iy ip + 2 * D.C iq ip * D.C iy iq * D.Am ip ip *
      D.Am iy iy + 2 * D.C iq ip * D.C iy iy * D.Am iy iq * D.Am iy iy + D.C iy ip * D.C iy iq *
      D.Am ip iy * D.Am iq ip + 2 * D.C iy iq ^ 2 * D.Am iq ip * D.Am iq iy - D.Am ip iq *
      D.Am iy ip * D.Am iy iy * D.Ap iq ip - D.Am ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy ip - 2 *
      D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap iq iq - 2 * D.Am iq iy * D.Am iy ip * D.Am iy iy *
      D.Ap iy iq - 2 * D.C ip ip * D.C iq ip * D.Am iy iq * D.Am iy iy - 2 * D.C ip iq * D.C iq ip *
      D.Am iy ip * D.Am iy iy - 2 * D.C ip iy * D.C iy ip * D.Am iy ip * D.Am iy iy - 2 *
      D.C ip iy * D.C iy iy * D.Am iy ip ^ 2 - 2 * D.C iq ip * D.C iy iq * D.Am iq iq * D.Am iy iy -
      2 * D.C iy ip * D.C iy iy * D.Am ip ip * D.Am iy iy - D.C iy ip * D.C iy iy * D.Am ip iy *
      D.Am iy ip - 2 * D.C iy iq * D.C iy iy * D.Am iq iy * D.Am iy ip) / 4 - ci D.ν *
      rs D.ν l (-3) * rs D.ν l 1 * rs D.ν l 3 * D.Am ip iy * D.Am iy ip * D.Am iy iy *
      D.Ap iy ip / 2 + ci D.ν * rs D.ν l (-3) * rs D.ν l 1 ^ 2 * (D.Am ip iy * D.Am iq ip *
      D.Am iy ip * D.Ap iy iq + D.C ip ip * D.C iy ip * D.Am ip iy * D.Am iy ip - D.C iy ip *
      D.C iy iy * D.Am ip iy * D.Am iy ip) / 2 + ci D.ν * rs D.ν l (-3) ^ 2 * rs D.ν l (-1) * (6 *
      D.Am ip ip * D.Am iy ip ^ 2 * D.Ap ip iy + 3 * D.Am ip iq * D.Am iq ip * D.Am iy iy *
      D.Ap iy ip + 3 * D.Am ip iy * D.Am iy ip * D.Am iy iq * D.Ap iq ip + 6 * D.Am iq ip *
      D.Am iq iq * D.Am iy iy * D.Ap iy iq + 6 * D.Am iq iy * D.Am iy ip * D.Am iy iq * D.Ap iq iq +
      6 * D.C ip ip * D.C ip iy * D.Am iy ip ^ 2 + 6 * D.C ip ip * D.C iy ip * D.Am ip ip *
      D.Am iy iy + 3 * D.C ip ip * D.C iy ip * D.Am ip iy * D.Am iy ip + 6 * D.C ip ip * D.C iy iq *
      D.Am iq iy * D.Am iy ip + 6 * D.C ip iq * D.C iq iy * D.Am iy ip ^ 2 + 6 * D.C ip iq *
      D.C iy ip * D.Am iq ip * D.Am iy iy + 6 * D.C ip iy * D.C iq ip * D.Am iy ip * D.Am iy iq +
      6 * D.C ip iy * D.C iy iq * D.Am iq ip * D.Am iy ip + 6 * D.C iq ip * D.C iy iq * D.Am ip ip *
      D.Am iy iy + 6 * D.C iq ip * D.C iy iy * D.Am iy iq * D.Am iy iy + 6 * D.C iq iy * D.C iy ip *
      D.Am ip ip * D.Am iy iq + 3 * D.C iq iy * D.C iy ip * D.Am ip iq * D.Am iy ip + 6 *
      D.C iq iy * D.C iy iq * D.Am iq iq * D.Am iy ip + 3 * D.C iy ip * D.C iy iq * D.Am ip iy *
      D.Am iq ip + 6 * D.C iy iq ^ 2 * D.Am iq ip * D.Am iq iy - 6 * D.Am ip ip * D.Am iy ip *
      D.Am iy iy * D.Ap iy iy - 3 * D.Am ip iq * D.Am iy ip * D.Am iy iy * D.Ap iq ip - 2 *
      D.Am ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy ip - 6 * D.Am iq ip * D.Am iy iq * D.Am iy iy *
      D.Ap iq iq - 6 * D.Am iq iq * D.Am iy ip * D.Am iy iq * D.Ap iq iy - 3 * D.Am iq iy *
      D.Am iy ip * D.Am iy iy * D.Ap iy iq - 6 * D.Am iy ip ^ 2 * D.Am iy iy * D.Ap ip iy - 6 *
      D.C ip ip * D.C iq ip * D.Am iy iq * D.Am iy iy - 6 * D.C ip iq * D.C iq ip * D.Am iy ip *
      D.Am iy iy - 3 * D.C ip iy * D.C iy ip * D.Am iy ip * D.Am iy iy - 6 * D.C ip iy * D.C iy iy *
      D.Am iy ip ^ 2 - 6 * D.C iq ip * D.C iq iy * D.Am iy iq ^ 2 - 6 * D.C iq ip * D.C iy iq *
      D.Am iq iq * D.Am iy iy - 6 * D.C iq iy * D.C iy iq * D.Am iy ip * D.Am iy iy - 6 *
      D.C iy ip * D.C iy iy * D.Am ip ip * D.Am iy iy - 3 * D.C iy ip * D.C iy iy * D.Am ip iy *
      D.Am iy ip - 6 * D.C iy iq * D.C iy iy * D.Am iq iy * D.Am iy ip) / 12 + ci D.ν *
      rs D.ν l (-3) ^ 2 * rs D.ν l 1 * (2 * D.Am ip ip * D.Am iq iy * D.Am iy iq * D.Ap iy ip + 2 *
      D.Am ip iy * D.Am iq ip * D.Am iy ip * D.Ap iy iq + 2 * D.C ip ip * D.C iy ip * D.Am ip iy *
      D.Am iy ip + 2 * D.C ip iq * D.C iy ip * D.Am iq iy * D.Am iy ip + 2 * D.C ip iy * D.C iy ip *
      D.Am ip ip * D.Am iy ip + 2 * D.C iq ip * D.C iy ip * D.Am ip iy * D.Am iy iq + 2 *
      D.C iy ip * D.C iy iq * D.Am iq iq * D.Am iq iy + D.C iy ip ^ 2 * D.Am ip iq * D.Am iq iy -
      2 * D.Am iq iy * D.Am iy ip * D.Am iy iq * D.Ap ip ip - D.Am iq iy * D.Am iy iq ^ 2 *
      D.Ap iq ip - 2 * D.C iq ip * D.C iy iq * D.Am iq iy * D.Am iy iq - 2 * D.C iq iy * D.C iy ip *
      D.Am iq iq * D.Am iy iq - 2 * D.C iy ip * D.C iy iy * D.Am ip iy * D.Am iy ip) / 4 + ci D.ν *
      rs D.ν l (-3) ^ 2 * rs D.ν l 3 * (D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy ip -
      D.Am iq iq * D.Am iq iy * D.Am iy iq * D.Ap iy ip) / 2 + ci D.ν * rs D.ν l (-3) ^ 3 * (6 *
      D.Am ip ip * D.Am iy ip * D.Am iy iq * D.Ap iq iy + 4 * D.Am ip iy * D.Am iq ip * D.Am iy iq *
      D.Ap iy ip + 6 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap iy iq + 12 * D.Am iq ip *
      D.Am iy ip * D.Am iy iq * D.Ap ip iy + 6 * D.C ip ip * D.C iq ip * D.Am iq iq * D.Am iy iq +
      12 * D.C ip ip * D.C iy iy * D.Am ip ip * D.Am iy ip + 12 * D.C ip iq * D.C iy iy *
      D.Am iq ip * D.Am iy ip + 6 * D.C ip iy * D.C iy ip * D.Am iq ip * D.Am iy iq + 6 *
      D.C iq ip * D.C iq iq * D.Am iq iq * D.Am iy iq + 12 * D.C iq ip * D.C iy iy * D.Am ip ip *
      D.Am iy iq + 12 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Am iy iq + 6 * D.C iy ip *
      D.C iy iy * D.Am ip iq * D.Am iq ip + 12 * D.C iy iq * D.C iy iy * D.Am iq ip * D.Am iq iq -
      6 * D.Am ip ip * D.Am iq ip * D.Am iy ip * D.Ap ip iq - 6 * D.C ip ip * D.C ip iq *
      D.Am iq ip * D.Am iy ip - 6 * D.C ip ip * D.C iq ip * D.Am ip ip * D.Am iy iq - 3 *
      D.C ip ip * D.C iy ip * D.Am ip iq * D.Am iq ip - 6 * D.C ip ip * D.C iy iq * D.Am iq ip *
      D.Am iq iq - 6 * D.C ip ip ^ 2 * D.Am ip ip * D.Am iy ip - 6 * D.C ip iq * D.C iq iq *
      D.Am iq ip * D.Am iy ip - 6 * D.C iq ip * D.C iq iq * D.Am ip ip * D.Am iy iq - 12 *
      D.C iq ip * D.C iy iy * D.Am iq iq * D.Am iy iq - 3 * D.C iq iq * D.C iy ip * D.Am ip iq *
      D.Am iq ip - 6 * D.C iq iq * D.C iy iq * D.Am iq ip * D.Am iq iq - 6 * D.C iy iy ^ 2 *
      D.Am ip ip * D.Am iy ip) / 12 - ci D.ν * rs D.ν l (-5) * rs D.ν l (-3) * rs D.ν l (-1) *
      (D.Am ip iy * D.Am iy ip ^ 2 * D.Ap iy iy + 2 * D.Am iq iy * D.Am iy ip * D.Am iy iq *
      D.Ap iy iy) / 4 + ci D.ν * rs D.ν l (-5) * rs D.ν l (-3) ^ 2 * (D.Am ip iq * D.Am iq ip *
      D.Am iy ip * D.Ap iy iy + 2 * D.Am iq ip * D.Am iq iq * D.Am iy iq * D.Ap iy iy - 2 *
      D.Am ip ip * D.Am iy ip * D.Am iy iy * D.Ap iy iy) / 4 + ci D.ν * rs D.ν l (-5) ^ 2 *
      rs D.ν l (-3) * (D.Am ip iq * D.Am iq ip * D.Am iy ip * D.Ap iy iy + 2 * D.Am iq ip *
      D.Am iq iq * D.Am iy iq * D.Ap iy iy) / 4 + ci D.ν ^ 2 * rs D.ν l (-3) * rs D.ν l (-1) * (2 *
      D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy ip + 12 * D.Am ip ip * D.Am iq ip *
      D.Am iy iy * D.Ap iy iq + 6 * D.Am ip ip ^ 2 * D.Am iy iy * D.Ap iy ip + 4 * D.Am ip iq *
      D.Am iq iy * D.Am iy ip * D.Ap iy ip + 3 * D.Am ip iy * D.Am iq ip * D.Am iy ip * D.Ap iy iq +
      6 * D.Am ip iy * D.Am iy ip ^ 2 * D.Ap ip ip + 12 * D.Am iq ip * D.Am iy iq * D.Am iy iy *
      D.Ap ip ip + 6 * D.Am iq iq * D.Am iq iy * D.Am iy ip * D.Ap iy iq + 6 * D.Am iq iq *
      D.Am iy iq * D.Am iy iy * D.Ap iq ip + 12 * D.Am iq iy * D.Am iy ip ^ 2 * D.Ap ip iq + 6 *
      D.C ip iq * D.C iy ip * D.Am iq iy * D.Am iy ip + 18 * D.C ip iy * D.C iy ip * D.Am ip ip *
      D.Am iy ip + 12 * D.C iq ip * D.C iq iq * D.Am iy iq * D.Am iy iy + 6 * D.C iq ip *
      D.C iy iq * D.Am ip iy * D.Am iy ip + 12 * D.C iq iq * D.C iy iq * D.Am iq iy * D.Am iy ip +
      12 * D.C iy ip * D.C iy iq * D.Am ip ip * D.Am iq iy + 6 * D.C iy ip ^ 2 * D.Am ip ip *
      D.Am ip iy - 12 * D.Am ip ip * D.Am iy ip ^ 2 * D.Ap ip iy - 12 * D.Am ip ip * D.Am iy iq *
      D.Am iy iy * D.Ap iq ip - 3 * D.Am ip iq * D.Am iq ip * D.Am iy iy * D.Ap iy ip - 12 *
      D.Am ip iq * D.Am iy ip ^ 2 * D.Ap iq iy - 12 * D.Am iq ip * D.Am iq iq * D.Am iy iy *
      D.Ap iy iq - 12 * D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap iq iq - 12 * D.C ip ip *
      D.C iq ip * D.Am iy iq * D.Am iy iy - 12 * D.C ip ip * D.C iy iq * D.Am iq iy * D.Am iy ip -
      12 * D.C ip iq * D.C iq iy * D.Am iy ip ^ 2 - 12 * D.C ip iq * D.C iy ip * D.Am iq ip *
      D.Am iy iy - 12 * D.C ip iy * D.C iq ip * D.Am iy ip * D.Am iy iq - 12 * D.C iq ip *
      D.C iy ip * D.Am ip iq * D.Am iy iy - 6 * D.C iq ip * D.C iy ip * D.Am ip iy * D.Am iy iq -
      12 * D.C iq ip * D.C iy iq * D.Am iq iy * D.Am iy iq - 3 * D.C iq iy * D.C iy ip *
      D.Am ip iq * D.Am iy ip - 12 * D.C iq iy * D.C iy iq * D.Am iq iq * D.Am iy ip - 3 *
      D.C iy ip * D.C iy iq * D.Am ip iy * D.Am iq ip - 12 * D.C iy iq ^ 2 * D.Am iq ip *
      D.Am iq iy) / 48 + ci D.ν ^ 2 * rs D.ν l (-3) * rs D.ν l 1 * (4 * D.Am ip ip * D.Am ip iy *
      D.Am iy ip * D.Ap iy ip + 4 * D.C iy ip * D.C iy iq * D.Am ip iy * D.Am iq ip + 2 *
      D.C iy ip ^ 2 * D.Am ip ip * D.Am ip iy - 4 * D.Am ip iy * D.Am iq ip * D.Am iy ip *
      D.Ap iy iq - 2 * D.Am ip iy * D.Am iy ip * D.Am iy iq * D.Ap iq ip - 4 * D.Am ip iy *
      D.Am iy ip ^ 2 * D.Ap ip ip - 4 * D.C ip iq * D.C iy ip * D.Am iq iy * D.Am iy ip - 4 *
      D.C ip iy * D.C iy ip * D.Am ip ip * D.Am iy ip - 4 * D.C iq ip * D.C iy iq * D.Am ip iy *
      D.Am iy ip - 4 * D.C iq iy * D.C iy ip * D.Am ip iq * D.Am iy ip - 4 * D.C iy ip * D.C iy iq *
      D.Am iq iq * D.Am iq iy - D.C iy ip ^ 2 * D.Am ip iq * D.Am iq iy) / 16 - ci D.ν ^ 2 *
      rs D.ν l (-3) * rs D.ν l 3 * (D.Am ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy ip + D.Am ip iq *
      D.Am iq iy * D.Am iy ip * D.Ap iy ip) / 4 + ci D.ν ^ 2 * rs D.ν l (-3) ^ 2 * (18 *
      D.Am ip ip * D.Am ip iq * D.Am iy ip * D.Ap iq ip + 12 * D.Am ip ip * D.Am ip iy *
      D.Am iy ip * D.Ap iy ip + 36 * D.Am ip ip * D.Am iq ip * D.Am iy ip * D.Ap ip iq + 36 *
      D.Am ip ip * D.Am iq iq * D.Am iy iq * D.Ap iq ip + 18 * D.Am ip ip * D.Am iq iy *
      D.Am iy ip * D.Ap iy iq + 36 * D.Am ip ip * D.Am iy ip ^ 2 * D.Ap ip iy + 36 * D.Am ip iq *
      D.Am iq ip * D.Am iy ip * D.Ap iq iq + 9 * D.Am ip iq * D.Am iq ip * D.Am iy iq * D.Ap iq ip +
      72 * D.Am iq ip * D.Am iq iq * D.Am iy iq * D.Ap iq iq + 36 * D.C ip ip * D.C iq ip *
      D.Am ip iq * D.Am iy ip + 36 * D.C ip ip * D.C iq ip * D.Am iq iq * D.Am iy iq + 36 *
      D.C ip ip * D.C iy iq * D.Am iq ip * D.Am iq iq + 36 * D.C ip iq * D.C iq ip * D.Am iq ip *
      D.Am iy iq + 36 * D.C ip iq * D.C iq ip * D.Am iq iq * D.Am iy ip + 36 * D.C ip iq *
      D.C iq iq * D.Am iq ip * D.Am iy ip + 18 * D.C ip iy * D.C iy ip * D.Am ip ip * D.Am iy ip +
      18 * D.C iq ip * D.C iy ip * D.Am ip iq * D.Am iq iq + 36 * D.C iq ip * D.C iy iq *
      D.Am iq iq ^ 2 + 36 * D.C iq ip ^ 2 * D.Am ip iq * D.Am iy iq + 9 * D.C iq iq * D.C iy ip *
      D.Am ip iq * D.Am iq ip + 36 * D.C iq iy * D.C iy iq * D.Am ip ip * D.Am iy ip + 18 *
      D.C iy ip * D.C iy iy * D.Am ip ip ^ 2 + 36 * D.C iy iq * D.C iy iy * D.Am ip ip *
      D.Am iq ip - 6 * D.Am ip ip * D.Am ip iq * D.Am iq ip * D.Ap iy ip - 36 * D.Am ip ip *
      D.Am iq ip * D.Am iy iq * D.Ap iq iq - 18 * D.Am ip ip ^ 2 * D.Am iy iq * D.Ap iq ip - 12 *
      D.Am ip iq * D.Am iq ip * D.Am iq iq * D.Ap iy ip - 18 * D.Am ip iq * D.Am iq ip *
      D.Am iy ip * D.Ap ip ip - 9 * D.Am ip iq * D.Am iq ip ^ 2 * D.Ap iy iq - 4 * D.Am ip iy *
      D.Am iq ip * D.Am iy iq * D.Ap iy ip - 36 * D.Am iq ip * D.Am iq iq * D.Am iy ip *
      D.Ap ip iq - 36 * D.Am iq ip * D.Am iq iq * D.Am iy iq * D.Ap ip ip - 18 * D.Am iq ip *
      D.Am iq iq ^ 2 * D.Ap iy iq - 9 * D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap iy iq - 36 *
      D.Am iq ip * D.Am iy ip * D.Am iy iq * D.Ap ip iy - 18 * D.Am iq iq ^ 2 * D.Am iy iq *
      D.Ap iq ip - 18 * D.C ip ip * D.C iy ip * D.Am ip ip ^ 2 - 36 * D.C ip ip * D.C iy iq *
      D.Am ip ip * D.Am iq ip - 18 * D.C ip iq * D.C iy ip * D.Am ip ip * D.Am iq ip - 18 *
      D.C ip iq * D.C iy ip * D.Am iq ip * D.Am iq iq - 36 * D.C ip iq * D.C iy iq *
      D.Am iq ip ^ 2 - 36 * D.C ip iq * D.C iy iy * D.Am iq ip * D.Am iy ip - 9 * D.C ip iy *
      D.C iy ip * D.Am iq ip * D.Am iy iq - 36 * D.C iq ip * D.C iq iq * D.Am iq iq * D.Am iy iq -
      18 * D.C iq ip * D.C iy ip * D.Am ip ip * D.Am ip iq - 36 * D.C iq ip * D.C iy iq *
      D.Am ip ip * D.Am iq iq - 18 * D.C iq ip * D.C iy iq * D.Am ip iq * D.Am iq ip - 36 *
      D.C iq ip * D.C iy iy * D.Am ip iq * D.Am iy ip - 36 * D.C iq iy * D.C iy iq * D.Am iq ip *
      D.Am iy iq - 9 * D.C iy ip * D.C iy iy * D.Am ip iq * D.Am iq ip - 36 * D.C iy iq *
      D.C iy iy * D.Am iq ip * D.Am iq iq) / 144 + ci D.ν ^ 2 * rs D.ν l (-5) * rs D.ν l (-3) * (4 *
      D.Am ip ip * D.Am iq ip * D.Am iy iq * D.Ap iy iy + 2 * D.Am ip ip ^ 2 * D.Am iy ip *
      D.Ap iy iy - D.Am ip iq * D.Am iq ip * D.Am iy ip * D.Ap iy iy - 4 * D.Am iq ip * D.Am iq iq *
      D.Am iy iq * D.Ap iy iy) / 16 + ci D.ν ^ 3 * rs D.ν l (-3) * (36 * D.Am ip ip * D.Am ip iq *
      D.Am iy ip * D.Ap iq ip + 32 * D.Am ip iq * D.Am iq ip * D.Am iq iq * D.Ap iy ip + 18 *
      D.Am ip iq * D.Am iq ip ^ 2 * D.Ap iy iq + 144 * D.Am iq ip * D.Am iq iq * D.Am iy ip *
      D.Ap ip iq + 54 * D.Am iq ip * D.Am iq iq ^ 2 * D.Ap iy iq + 72 * D.C ip ip * D.C ip iq *
      D.Am iq ip * D.Am iy ip + 72 * D.C ip ip * D.C iq ip * D.Am ip iq * D.Am iy ip + 9 *
      D.C ip ip * D.C iy ip * D.Am ip iq * D.Am iq ip + 72 * D.C ip ip * D.C iy iq * D.Am ip ip *
      D.Am iq ip + 18 * D.C ip iq * D.C iy ip * D.Am ip ip * D.Am iq ip + 54 * D.C ip iq *
      D.C iy ip * D.Am iq ip * D.Am iq iq + 144 * D.C ip iq * D.C iy iq * D.Am iq ip ^ 2 + 54 *
      D.C iq ip * D.C iy ip * D.Am ip ip * D.Am ip iq + 72 * D.C iq ip * D.C iy iq * D.Am ip ip *
      D.Am iq iq + 126 * D.C iq ip * D.C iy iq * D.Am ip iq * D.Am iq ip + 72 * D.C iq iq *
      D.C iy iq * D.Am iq ip * D.Am iq iq - 14 * D.Am ip ip * D.Am ip iq * D.Am iq ip * D.Ap iy ip -
      36 * D.Am ip ip * D.Am iq ip * D.Am iq iq * D.Ap iy iq - 144 * D.Am ip ip * D.Am iq ip *
      D.Am iy ip * D.Ap ip iq - 18 * D.Am ip ip ^ 2 * D.Am iq ip * D.Ap iy iq - 36 *
      D.Am ip ip ^ 2 * D.Am iy ip * D.Ap ip ip - 12 * D.Am ip ip ^ 3 * D.Ap iy ip - 18 *
      D.Am ip iq * D.Am iq ip * D.Am iy ip * D.Ap ip ip - 36 * D.Am ip iq * D.Am iq iq *
      D.Am iy ip * D.Ap iq ip - 72 * D.C ip ip * D.C iy iq * D.Am iq ip * D.Am iq iq - 72 *
      D.C ip iq * D.C iq ip * D.Am iq iq * D.Am iy ip - 72 * D.C ip iq * D.C iq iq * D.Am iq ip *
      D.Am iy ip - 72 * D.C iq ip * D.C iq iq * D.Am ip iq * D.Am iy ip - 18 * D.C iq ip *
      D.C iy ip * D.Am ip iq * D.Am iq iq - 36 * D.C iq ip * D.C iy iq * D.Am ip ip ^ 2 - 72 *
      D.C iq ip * D.C iy iq * D.Am iq iq ^ 2 - 9 * D.C iq iq * D.C iy ip * D.Am ip iq * D.Am iq ip -
      72 * D.C iq iq * D.C iy iq * D.Am ip ip * D.Am iq ip) / 576 + rs D.ν l (-3) * rs D.ν l (-1) *
      rs D.ν l 1 * rs D.ν l 3 * D.Am iy iy ^ 3 * D.Ap iy ip + rs D.ν l (-3) * rs D.ν l (-1) *
      rs D.ν l 1 ^ 2 * (D.C iy ip * D.C iy iy * D.Am iy iy ^ 2 - D.Am iq ip * D.Am iy iy ^ 2 *
      D.Ap iy iq - D.C ip ip * D.C iy ip * D.Am iy iy ^ 2) + rs D.ν l (-3) * rs D.ν l (-1) ^ 2 *
      rs D.ν l 1 * (D.Am iy ip * D.Am iy iy ^ 2 * D.Ap iy iy + D.C iy ip * D.C iy iy *
      D.Am iy iy ^ 2 - D.Am iq ip * D.Am iy iy ^ 2 * D.Ap iy iq - D.C ip ip * D.C iy ip *
      D.Am iy iy ^ 2 - D.C ip iy * D.C iy ip * D.Am iy ip * D.Am iy iy - D.C iy ip * D.C iy iq *
      D.Am iq iy * D.Am iy iy) - rs D.ν l (-3) * rs D.ν l (-1) ^ 2 * rs D.ν l 3 * D.Am ip iy *
      D.Am iy ip * D.Am iy iy * D.Ap iy ip + rs D.ν l (-3) * rs D.ν l (-1) ^ 3 * (D.Am iq ip *
      D.Am iy ip * D.Am iy iy * D.Ap ip iq + D.C ip ip * D.C iy iq * D.Am iq ip * D.Am iy iy +
      D.C ip ip ^ 2 * D.Am iy ip * D.Am iy iy + D.C iq iq * D.C iy iq * D.Am iq ip * D.Am iy iy +
      D.C iy iy ^ 2 * D.Am iy ip * D.Am iy iy - D.Am iy ip ^ 2 * D.Am iy iy * D.Ap ip iy - 2 *
      D.C ip ip * D.C iy iy * D.Am iy ip * D.Am iy iy - D.C iq iy * D.C iy iq * D.Am iy ip *
      D.Am iy iy - 2 * D.C iy iq * D.C iy iy * D.Am iq ip * D.Am iy iy) + rs D.ν l (-3) ^ 2 *
      rs D.ν l (-1) * rs D.ν l 1 * (D.C iy ip * D.C iy iy * D.Am iy iy ^ 2 - D.Am iq ip *
      D.Am iy iy ^ 2 * D.Ap iy iq - D.Am iq iy * D.Am iy ip * D.Am iy iq * D.Ap iy iy - D.C ip ip *
      D.C iy ip * D.Am iy iy ^ 2 - D.C ip iy * D.C iy ip * D.Am iy ip * D.Am iy iy - D.C iq iy *
      D.C iy ip * D.Am iy iq * D.Am iy iy - D.C iy ip * D.C iy iq * D.Am iq iy * D.Am iy iy) -
      rs D.ν l (-3) ^ 2 * rs D.ν l (-1) * rs D.ν l 3 * D.Am ip iy * D.Am iy ip * D.Am iy iy *
      D.Ap iy ip + rs D.ν l (-3) ^ 2 * rs D.ν l (-1) ^ 2 * (D.Am iq ip * D.Am iy ip * D.Am iy iy *
      D.Ap ip iq + D.Am iy ip * D.Am iy iy ^ 2 * D.Ap iy iy + D.C ip ip * D.C iq iy * D.Am iy ip *
      D.Am iy iq + D.C ip ip * D.C iy iq * D.Am iq ip * D.Am iy iy + D.C ip ip ^ 2 * D.Am iy ip *
      D.Am iy iy + D.C iq iq * D.C iy iq * D.Am iq ip * D.Am iy iy + D.C iq iy * D.C iy iq *
      D.Am iq ip * D.Am iy iq + D.C iy iy ^ 2 * D.Am iy ip * D.Am iy iy - D.Am iq ip * D.Am iy iq *
      D.Am iy iy * D.Ap iy iy - D.Am iy ip ^ 2 * D.Am iy iy * D.Ap ip iy - 2 * D.C ip ip *
      D.C iy iy * D.Am iy ip * D.Am iy iy - D.C iq iy * D.C iy iq * D.Am iy ip * D.Am iy iy -
      D.C iq iy * D.C iy iy * D.Am iy ip * D.Am iy iq - 2 * D.C iy iq * D.C iy iy * D.Am iq ip *
      D.Am iy iy) - rs D.ν l (-3) ^ 2 * rs D.ν l 1 * rs D.ν l 3 * D.Am iq iy * D.Am iy iq *
      D.Am iy iy * D.Ap iy ip + rs D.ν l (-3) ^ 2 * rs D.ν l 1 ^ 2 * (D.Am iq ip * D.Am iq iy *
      D.Am iy iq * D.Ap iy iq + D.C ip ip * D.C iy ip * D.Am iq iy * D.Am iy iq - D.C iy ip *
      D.C iy iy * D.Am iq iy * D.Am iy iq) + rs D.ν l (-3) ^ 3 * rs D.ν l (-1) * (D.Am iq ip *
      D.Am iy ip * D.Am iy iq * D.Ap ip iy + D.Am iq ip * D.Am iy ip * D.Am iy iy * D.Ap ip iq +
      D.C ip ip * D.C iq iy * D.Am iy ip * D.Am iy iq + D.C ip ip * D.C iy iq * D.Am iq ip *
      D.Am iy iy + D.C ip ip ^ 2 * D.Am iy ip * D.Am iy iy + D.C iq iq * D.C iq iy * D.Am iy ip *
      D.Am iy iq + D.C iq iq * D.C iy iq * D.Am iq ip * D.Am iy iy + D.C iq iy * D.C iy iq *
      D.Am iq ip * D.Am iy iq + D.C iy iy ^ 2 * D.Am iy ip * D.Am iy iy - 2 * D.Am iq ip *
      D.Am iy iq * D.Am iy iy * D.Ap iy iy - D.Am iy ip * D.Am iy iq * D.Am iy iy * D.Ap iq iy - 2 *
      D.C ip ip * D.C iy iy * D.Am iy ip * D.Am iy iy - 2 * D.C iq iy * D.C iy iy * D.Am iy ip *
      D.Am iy iq - 2 * D.C iy iq * D.C iy iy * D.Am iq ip * D.Am iy iy) + rs D.ν l (-3) ^ 3 *
      rs D.ν l 1 * (D.Am iq ip * D.Am iq iy * D.Am iy iq * D.Ap iy iq + D.C ip ip * D.C iy ip *
      D.Am iq iy * D.Am iy iq + D.C ip iy * D.C iy ip * D.Am iq ip * D.Am iy iq + D.C iq iq *
      D.C iy ip * D.Am iq iy * D.Am iy iq - 2 * D.C iy ip * D.C iy iy * D.Am iq iy * D.Am iy iq) +
      rs D.ν l (-3) ^ 3 * rs D.ν l 3 * D.Am ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy ip +
      rs D.ν l (-3) ^ 4 * (2 * D.Am iq ip * D.Am iy iq ^ 2 * D.Ap iq iy + 3 * D.C ip ip *
      D.C iy iy * D.Am iq ip * D.Am iy iq + 3 * D.C iq iq * D.C iy iy * D.Am iq ip * D.Am iy iq -
      D.Am iq ip ^ 2 * D.Am iy iq * D.Ap ip iq - D.C ip ip * D.C iq iq * D.Am iq ip * D.Am iy iq -
      D.C ip ip ^ 2 * D.Am iq ip * D.Am iy iq - D.C iq iq ^ 2 * D.Am iq ip * D.Am iy iq - 3 *
      D.C iy iy ^ 2 * D.Am iq ip * D.Am iy iq) + rs D.ν l (-5) * rs D.ν l (-3) ^ 2 * rs D.ν l (-1) *
      D.Am iy ip * D.Am iy iy ^ 2 * D.Ap iy iy - rs D.ν l (-5) * rs D.ν l (-3) ^ 3 * 2 *
      D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap iy iy - rs D.ν l (-5) ^ 2 * rs D.ν l (-3) ^ 2 *
      D.Am iq ip * D.Am iy iq * D.Am iy iy * D.Ap iy iy] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y5' : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7' : D.c2 (-7) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  rw [c4, solve_eq D hAs hν (by decide)]
  simp only [rhs4, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, cj_c2_m1 hAs hν hC hP, cj_c2_p1 hAs hν hC hP,
    cj_c2_p3 hAs hν hC hP, cj_c1_neg_one hAs hν hP, cj_c1_one hAs hν hC, cj_c1_three hAs hν hP,
    z3, z5, z5', y7, y5', y7']
  simp only [c3_m5 hAs hν hC hP, c3_m3 hAs hν hC hP, c3_m1 hAs hν hC hP, c3_p1 hAs hν hC hP,
    c3_p3 hAs hν hC hP, c3_p5 hAs hν hC hP]
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν,
    c2_p5 hAs hν, c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z3, z5, z5', y7, y5', y7']
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  have hC' : ∀ i j, (starRingEnd ℂ) (D.C i j) = D.C (swapPQ i) (swapPQ j) := hC
  have hP' : ∀ i j, (starRingEnd ℂ) (D.Ap i j) = D.Am (swapPQ i) (swapPQ j) := hP
  have hM' : ∀ i j, (starRingEnd ℂ) (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := star_Am hP
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]; ring

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic coefficient `c₄(−1)` in closed form** for one real stable
mode and real modal data, grouped by the products of the inverse frequencies `(jν)⁻¹`,
`rs ν l k = (jkν − l)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem c4_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    c4 D (-1) = Sum.elim ![-(ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * D.C ip iy *
      D.Am iy iy ^ 2 * D.Ap iy ip / 2) + ci D.ν * rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (D.C ip ip *
      D.Am ip iy * D.Am iy ip * D.Ap iy iy + D.C ip ip * D.C ip iy * D.C iy ip * D.Am iy iy +
      D.C ip iy * D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C iq iy * D.Am ip iy * D.Am iy ip *
      D.Ap iy iq + D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap ip iy + D.C iy iq * D.Am ip iy *
      D.Am iq ip * D.Ap iy iy - D.C ip iy * D.C iy ip * D.C iy iy * D.Am iy iy - D.C iy ip *
      D.Am ip iy * D.Am iy iy * D.Ap iy iy - D.C iy iy * D.Am ip iy * D.Am iy ip * D.Ap iy iy) / 2 +
      ci D.ν * rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.C ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy iy +
      D.C ip ip * D.C ip iy * D.C iy ip * D.Am iy iy + D.C ip iy * D.Am iq ip * D.Am iy iy *
      D.Ap iy iq + D.C ip iy * D.C iy ip * D.C iy iq * D.Am iq iy + D.C ip iy ^ 2 * D.C iy ip *
      D.Am iy ip + D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap iy iy - D.C ip iy * D.Am iy ip *
      D.Am iy iy * D.Ap iy iy - D.C ip iy * D.C iy ip * D.C iy iy * D.Am iy iy - D.C iy iy *
      D.Am ip iy * D.Am iy ip * D.Ap iy iy) / 2 + ci D.ν * rs D.ν l (-1) ^ 2 * rs D.ν l 3 *
      D.C ip iy * D.Am ip iy * D.Am iy ip * D.Ap iy ip / 2 + ci D.ν * rs D.ν l (-1) ^ 3 * (2 *
      D.C ip ip * D.C ip iy * D.C iy iy * D.Am iy ip + D.C ip iy * D.Am iy ip ^ 2 * D.Ap ip iy +
      D.C ip iy * D.C iq iy * D.C iy iq * D.Am iy ip + 2 * D.C ip iy * D.C iy iq * D.C iy iy *
      D.Am iq ip - D.C ip ip * D.C ip iy * D.C iy iq * D.Am iq ip - D.C ip ip ^ 2 * D.C ip iy *
      D.Am iy ip - D.C ip iy * D.Am iq ip * D.Am iy ip * D.Ap ip iq - D.C ip iy * D.C iq iq *
      D.C iy iq * D.Am iq ip - D.C ip iy * D.C iy iy ^ 2 * D.Am iy ip) / 2 - ci D.ν *
      rs D.ν l (-3) * rs D.ν l (-1) * rs D.ν l 1 * D.C iy ip * D.Am iy iy ^ 2 * D.Ap ip iy / 2 +
      ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) ^ 2 * (D.C ip ip * D.Am iy ip * D.Am iy iy *
      D.Ap ip iy + D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy iy + D.C iy iq * D.Am iq ip *
      D.Am iy iy * D.Ap ip iy - D.C ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy iy - D.C iy iy *
      D.Am iy ip * D.Am iy iy * D.Ap ip iy) / 2 + ci D.ν * rs D.ν l (-3) ^ 2 * rs D.ν l (-1) *
      (D.C ip ip * D.Am iy ip * D.Am iy iy * D.Ap ip iy + D.C ip iy * D.Am iq ip * D.Am iy iq *
      D.Ap iy iy + D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap ip iy + D.C iy iq * D.Am iq ip *
      D.Am iy iy * D.Ap ip iy - D.C iy iy * D.Am iy ip * D.Am iy iy * D.Ap ip iy) / 2 + ci D.ν *
      rs D.ν l (-3) ^ 2 * rs D.ν l 1 * D.C iy ip * D.Am iq iy * D.Am iy iq * D.Ap ip iy / 2 +
      ci D.ν * rs D.ν l (-3) ^ 3 * (2 * D.C iy iy * D.Am iq ip * D.Am iy iq * D.Ap ip iy -
      D.C ip ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy - D.C iq iq * D.Am iq ip * D.Am iy iq *
      D.Ap ip iy) / 2 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 ^ 2 * (D.C ip ip * D.Am ip iy *
      D.Am iy iy * D.Ap iy ip - D.C iy iy * D.Am ip iy * D.Am iy iy * D.Ap iy ip) / 2 + ci D.ν *
      rs D.ν l 1 ^ 2 * rs D.ν l 3 * (D.C ip ip * D.Am ip iy * D.Am iy iy * D.Ap iy ip + D.C iy ip *
      D.Am ip iy ^ 2 * D.Ap iy ip - D.C iy ip * D.Am ip iy * D.Am iy iy * D.Ap iy iy - D.C iy iy *
      D.Am ip iy * D.Am iy iy * D.Ap iy ip) / 2 + ci D.ν * rs D.ν l 1 ^ 3 * (2 * D.C ip ip *
      D.C iy ip * D.C iy iy * D.Am ip iy + D.C ip iy * D.C iy ip ^ 2 * D.Am ip iy + D.C iy ip *
      D.Am ip iy * D.Am iq iy * D.Ap iy iq + 2 * D.C iy iy * D.Am ip iy * D.Am iq ip * D.Ap iy iq -
      D.C ip ip * D.Am ip iy * D.Am iq ip * D.Ap iy iq - D.C ip ip ^ 2 * D.C iy ip * D.Am ip iy -
      D.C iq iq * D.Am ip iy * D.Am iq ip * D.Ap iy iq - D.C iy ip * D.Am ip iy * D.Am iq ip *
      D.Ap ip iq - D.C iy ip * D.C iy iy ^ 2 * D.Am ip iy) / 2 + ci D.ν ^ 2 * rs D.ν l (-1) *
      rs D.ν l 1 * (2 * D.C ip iy * D.Am ip ip * D.Am iy iy * D.Ap iy ip + 2 * D.C ip iy *
      D.Am ip iy * D.Am iy ip * D.Ap iy ip + 2 * D.C ip iy * D.C iy ip ^ 2 * D.Am ip iy + 2 *
      D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap iy iy + D.C iy ip * D.Am ip iy * D.Am iy iy *
      D.Ap ip ip + 2 * D.C iy ip * D.Am iq iy * D.Am iy iy * D.Ap ip iq - 2 * D.C ip iq *
      D.Am iq iy * D.Am iy ip * D.Ap iy iy - 2 * D.C ip iq * D.C iq iy * D.C iy ip * D.Am iy iy -
      2 * D.C ip iy * D.Am ip ip * D.Am iy ip * D.Ap iy iy - 2 * D.C ip iy * D.Am iq ip *
      D.Am iy iy * D.Ap iy iq - 2 * D.C ip iy * D.Am iy ip * D.Am iy iy * D.Ap ip ip - D.C ip iy *
      D.Am iy iq * D.Am iy iy * D.Ap iq ip - 2 * D.C ip iy * D.C iq ip * D.C iy iq * D.Am iy iy -
      2 * D.C ip iy * D.C iq iy * D.C iy ip * D.Am iy iq - 2 * D.C ip iy * D.C iy ip * D.C iy iq *
      D.Am iq iy - 2 * D.C ip iy ^ 2 * D.C iy ip * D.Am iy ip - 2 * D.C iq ip * D.Am ip iy *
      D.Am iy iq * D.Ap iy iy - 2 * D.C iq iy * D.Am ip iq * D.Am iy ip * D.Ap iy iy - 2 *
      D.C iq iy * D.Am ip iy * D.Am iy ip * D.Ap iy iq - 2 * D.C iy ip * D.Am ip ip * D.Am iy iy *
      D.Ap ip iy - 2 * D.C iy ip * D.Am ip iq * D.Am iy iy * D.Ap iq iy - 2 * D.C iy ip *
      D.Am ip iy * D.Am iy ip * D.Ap ip iy - 2 * D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap iy iy -
      2 * D.C iy iq * D.Am ip iy * D.Am iy ip * D.Ap iq iy) / 8 - ci D.ν ^ 2 * rs D.ν l (-1) *
      rs D.ν l 3 * (D.C ip iy * D.Am ip iy * D.Am iy ip * D.Ap iy ip + D.C ip iy * D.Am iq iy *
      D.Am iy iq * D.Ap iy ip) / 4 + ci D.ν ^ 2 * rs D.ν l (-1) ^ 2 * (2 * D.C ip ip * D.Am ip ip *
      D.Am iy ip * D.Ap ip iy + 2 * D.C ip ip * D.Am ip iq * D.Am iy ip * D.Ap iq iy + 2 *
      D.C ip ip * D.C ip iq * D.C iq iy * D.Am iy ip + 2 * D.C ip ip * D.C ip iy * D.C iq ip *
      D.Am iy iq + 2 * D.C ip iq * D.C ip iy * D.C iq ip * D.Am iy ip + 2 * D.C ip iq * D.C iq iy *
      D.C iy iq * D.Am iq ip + D.C ip iy * D.Am ip iq * D.Am iy ip * D.Ap iq ip + D.C ip iy *
      D.Am ip iy * D.Am iy ip * D.Ap iy ip + 2 * D.C ip iy * D.Am iq ip * D.Am iy ip * D.Ap ip iq +
      2 * D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap iq iq + 2 * D.C ip iy * D.Am iq iy *
      D.Am iy ip * D.Ap iy iq + 2 * D.C ip iy * D.C iq ip * D.C iy iq * D.Am iq iq + 2 * D.C ip iy *
      D.C iq iq * D.C iy iq * D.Am iq ip + 2 * D.C ip iy * D.C iy ip * D.C iy iy * D.Am ip ip + 2 *
      D.C ip iy ^ 2 * D.C iy ip * D.Am iy ip + 2 * D.C iy iq * D.Am ip ip * D.Am iq ip *
      D.Ap ip iy + 2 * D.C iy iq * D.Am ip iq * D.Am iq ip * D.Ap iq iy + D.C iy iy * D.Am ip iy *
      D.Am iy ip * D.Ap ip ip + 2 * D.C iy iy * D.Am iq iy * D.Am iy ip * D.Ap ip iq - D.C ip ip *
      D.Am ip iy * D.Am iy ip * D.Ap ip ip - 2 * D.C ip ip * D.Am iq iy * D.Am iy ip * D.Ap ip iq -
      2 * D.C ip ip * D.C ip iy * D.C iy ip * D.Am ip ip - 2 * D.C ip iq * D.C ip iy * D.C iy ip *
      D.Am iq ip - 2 * D.C ip iq * D.C iq iy * D.C iy iy * D.Am iy ip - D.C ip iy * D.Am ip iq *
      D.Am iq ip * D.Ap iy ip - 2 * D.C ip iy * D.Am iq ip * D.Am iq iq * D.Ap iy iq - 2 *
      D.C ip iy * D.Am iy ip * D.Am iy iq * D.Ap iq iy - 2 * D.C ip iy * D.Am iy ip ^ 2 *
      D.Ap ip iy - 2 * D.C ip iy * D.C iq ip * D.C iy iq * D.Am ip ip - 2 * D.C ip iy * D.C iq ip *
      D.C iy iy * D.Am iy iq - 2 * D.C ip iy * D.C iq iy * D.C iy iq * D.Am iy ip - 2 * D.C ip iy *
      D.C iy iq * D.C iy iy * D.Am iq ip - D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap ip ip - 2 *
      D.C iy iq * D.Am iq ip * D.Am iq iy * D.Ap ip iq - 2 * D.C iy iy * D.Am ip ip * D.Am iy ip *
      D.Ap ip iy - 2 * D.C iy iy * D.Am ip iq * D.Am iy ip * D.Ap iq iy) / 8 + ci D.ν ^ 2 *
      rs D.ν l (-3) * rs D.ν l (-1) * (2 * D.C ip iy * D.Am ip ip * D.Am iy ip * D.Ap iy iy +
      D.C ip iy * D.Am iy ip * D.Am iy iy * D.Ap ip ip + 2 * D.C ip iy * D.Am iy ip ^ 2 *
      D.Ap ip iy + 2 * D.C iq iy * D.Am iy ip * D.Am iy iy * D.Ap ip iq + 2 * D.C iy ip *
      D.Am ip ip * D.Am iy iy * D.Ap ip iy + D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap ip iy + 2 *
      D.C iy iq * D.Am iq iy * D.Am iy ip * D.Ap ip iy - 2 * D.C ip iq * D.Am iy ip * D.Am iy iy *
      D.Ap iq iy - 2 * D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy iy - 2 * D.C iq ip *
      D.Am iy iq * D.Am iy iy * D.Ap ip iy - 2 * D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap ip iy -
      2 * D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap ip iy) / 8 + ci D.ν ^ 2 * rs D.ν l (-3) *
      rs D.ν l 1 * (D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap ip iy - D.C iy ip * D.Am iq iy *
      D.Am iy iq * D.Ap ip iy) / 4 + ci D.ν ^ 2 * rs D.ν l (-3) ^ 2 * (2 * D.C ip iq * D.Am iq ip *
      D.Am iy iq * D.Ap iq iy + 2 * D.C iq ip * D.Am iq iq * D.Am iy iq * D.Ap ip iy + 2 *
      D.C iq iq * D.Am iq ip * D.Am iy iq * D.Ap ip iy + 2 * D.C iy iy * D.Am ip ip * D.Am iy ip *
      D.Ap ip iy - 2 * D.C ip ip * D.Am ip ip * D.Am iy ip * D.Ap ip iy - 2 * D.C ip iq *
      D.Am iq ip * D.Am iy ip * D.Ap ip iy - D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap ip ip - 2 *
      D.C iq ip * D.Am ip ip * D.Am iy iq * D.Ap ip iy - 2 * D.C iq iy * D.Am iq ip * D.Am iy iq *
      D.Ap ip iq - D.C iy ip * D.Am ip iq * D.Am iq ip * D.Ap ip iy - 2 * D.C iy iq * D.Am iq ip *
      D.Am iq iq * D.Ap ip iy - 2 * D.C iy iy * D.Am iq ip * D.Am iy iq * D.Ap ip iy) / 8 -
      ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 3 * (2 * D.C ip iq * D.Am iq iy * D.Am iy iy * D.Ap iy ip +
      2 * D.C ip iy * D.Am ip ip * D.Am iy iy * D.Ap iy ip + 2 * D.C ip iy * D.Am ip iy *
      D.Am iy ip * D.Ap iy ip + 2 * D.C iq ip * D.Am ip iy * D.Am iy iy * D.Ap iy iq + 2 *
      D.C iq iy * D.Am ip iq * D.Am iy iy * D.Ap iy ip + D.C iq iy * D.Am ip iy * D.Am iy iq *
      D.Ap iy ip + 2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap iy iy + 2 * D.C iy ip *
      D.Am ip iq * D.Am iq iy * D.Ap iy iy + 2 * D.C iy ip * D.Am ip iy * D.Am iy iy * D.Ap ip ip +
      2 * D.C iy ip * D.Am ip iy ^ 2 * D.Ap iy ip + 2 * D.C iy iq * D.Am ip iy * D.Am iq iy *
      D.Ap iy ip + D.C iy iq * D.Am ip iy * D.Am iy iy * D.Ap iq ip) / 8 + ci D.ν ^ 2 *
      rs D.ν l 1 ^ 2 * (2 * D.C ip ip * D.Am ip iy * D.Am iy ip * D.Ap ip ip + D.C ip ip *
      D.Am ip iy * D.Am iy iq * D.Ap iq ip + 2 * D.C ip ip * D.C ip iq * D.C iy ip * D.Am iq iy +
      2 * D.C ip ip * D.C ip iy * D.C iy ip * D.Am ip ip + 2 * D.C ip ip * D.C iq ip * D.C iy iq *
      D.Am ip iy + 2 * D.C ip ip * D.C iq iy * D.C iy ip * D.Am ip iq + 2 * D.C ip iq * D.Am iq ip *
      D.Am iq iy * D.Ap iy iq + 2 * D.C ip iq * D.C iq ip * D.C iy ip * D.Am ip iy + 2 * D.C ip iy *
      D.Am ip ip * D.Am iq ip * D.Ap iy iq + 2 * D.C iq ip * D.Am ip iy * D.Am iq iq * D.Ap iy iq +
      2 * D.C iq iq * D.Am ip iy * D.Am iq ip * D.Ap iy iq + 2 * D.C iq iy * D.Am ip iq *
      D.Am iq ip * D.Ap iy iq + D.C iy ip * D.Am ip iq * D.Am ip iy * D.Ap iq ip + 2 * D.C iy ip *
      D.Am ip iy * D.Am iq ip * D.Ap ip iq + 2 * D.C iy ip * D.Am ip iy ^ 2 * D.Ap iy ip + 2 *
      D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap iq iq + 2 * D.C iy iy * D.Am ip ip * D.Am ip iy *
      D.Ap iy ip - 2 * D.C ip ip * D.Am ip ip * D.Am ip iy * D.Ap iy ip - 2 * D.C ip iq *
      D.Am ip iy * D.Am iq ip * D.Ap iy ip - 2 * D.C ip iq * D.C iy ip * D.C iy iy * D.Am iq iy -
      2 * D.C ip iy * D.C iy ip * D.C iy iy * D.Am ip ip - 2 * D.C ip iy * D.C iy ip ^ 2 *
      D.Am ip iy - 2 * D.C iq ip * D.Am ip ip * D.Am ip iy * D.Ap iy iq - 2 * D.C iq ip *
      D.C iy iq * D.C iy iy * D.Am ip iy - 2 * D.C iq iy * D.C iy ip * D.C iy iq * D.Am ip iy - 2 *
      D.C iq iy * D.C iy ip * D.C iy iy * D.Am ip iq - 2 * D.C iy ip * D.Am ip iy * D.Am iq iy *
      D.Ap iy iq - 2 * D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap ip iy - D.C iy ip * D.Am ip iy *
      D.Am iy iq * D.Ap iq iy - 2 * D.C iy iy * D.Am ip iy * D.Am iq ip * D.Ap iy iq - 2 *
      D.C iy iy * D.Am ip iy * D.Am iy ip * D.Ap ip ip - D.C iy iy * D.Am ip iy * D.Am iy iq *
      D.Ap iq ip) / 8 + ci D.ν ^ 2 * rs D.ν l 3 ^ 2 * (D.C ip ip * D.Am ip ip * D.Am ip iy *
      D.Ap iy ip + D.C ip ip * D.Am ip iq * D.Am iq iy * D.Ap iy ip - D.C iy iy * D.Am ip ip *
      D.Am ip iy * D.Ap iy ip - D.C iy iy * D.Am ip iq * D.Am iq iy * D.Ap iy ip) / 4 + ci D.ν ^ 3 *
      rs D.ν l (-1) * (4 * D.C ip ip * D.Am ip iq * D.Am iy ip * D.Ap iq iy + 4 * D.C ip ip *
      D.Am iq iy * D.Am iy ip * D.Ap ip iq + 4 * D.C ip ip * D.C ip iq * D.C iq iy * D.Am iy ip +
      4 * D.C ip ip * D.C ip iy * D.C iq ip * D.Am iy iq + 4 * D.C ip ip * D.C ip iy * D.C iy iq *
      D.Am iq ip + 2 * D.C ip iq * D.Am ip iy * D.Am iy ip * D.Ap iq ip + 4 * D.C ip iq *
      D.Am iq iy * D.Am iy ip * D.Ap iq iq + 8 * D.C ip iq * D.C ip iy * D.C iy ip * D.Am iq ip +
      4 * D.C ip iq * D.C iq iy * D.C iy ip * D.Am ip ip + 2 * D.C ip iy * D.Am ip ip * D.Am iy ip *
      D.Ap ip ip + 4 * D.C ip iy * D.Am ip ip * D.Am iy iq * D.Ap iq ip + 3 * D.C ip iy *
      D.Am ip iq * D.Am iq ip * D.Ap iy ip + 2 * D.C ip iy * D.Am ip iq * D.Am iy ip * D.Ap iq ip +
      8 * D.C ip iy * D.Am iq ip * D.Am iq iq * D.Ap iy iq + 4 * D.C ip iy * D.C iq ip * D.C iy ip *
      D.Am ip iq + 4 * D.C ip iy * D.C iq ip * D.C iy iq * D.Am ip ip + 2 * D.C iq ip * D.Am ip iy *
      D.Am iy iq * D.Ap ip ip + 4 * D.C iq ip * D.Am iq iy * D.Am iy iq * D.Ap ip iq + 3 *
      D.C iq iy * D.Am ip iq * D.Am iy ip * D.Ap ip ip + 8 * D.C iq iy * D.Am iq iq * D.Am iy ip *
      D.Ap ip iq + 4 * D.C iy ip * D.Am ip ip * D.Am ip iq * D.Ap iq iy + 4 * D.C iy ip *
      D.Am ip ip ^ 2 * D.Ap ip iy + 3 * D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap ip ip + 8 *
      D.C iy iq * D.Am iq ip * D.Am iq iy * D.Ap ip iq - 4 * D.C ip iq * D.Am ip ip * D.Am iy ip *
      D.Ap iq iy - 4 * D.C ip iq * D.Am iq ip * D.Am iy ip * D.Ap ip iy - 4 * D.C ip iq *
      D.Am iq iq * D.Am iy ip * D.Ap iq iy - 2 * D.C ip iq * D.Am iq iy * D.Am iy ip * D.Ap ip ip -
      4 * D.C ip iq * D.C iq ip * D.C iq iy * D.Am iy iq - 4 * D.C ip iq * D.C iq iq * D.C iq iy *
      D.Am iy ip - 4 * D.C ip iq * D.C iq iy * D.C iy iq * D.Am iq ip - 4 * D.C ip iy * D.Am ip ip *
      D.Am iq ip * D.Ap iy iq - 2 * D.C ip iy * D.Am ip ip ^ 2 * D.Ap iy ip - 8 * D.C ip iy *
      D.Am iq ip * D.Am iy ip * D.Ap ip iq - 4 * D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap ip ip -
      2 * D.C ip iy * D.Am iq iq * D.Am iy iq * D.Ap iq ip - 4 * D.C ip iy * D.C iq ip * D.C iq iq *
      D.Am iy iq - 4 * D.C ip iy * D.C iq ip * D.C iy iq * D.Am iq iq - 4 * D.C ip iy * D.C iq iq *
      D.C iy iq * D.Am iq ip - 4 * D.C iq ip * D.Am ip ip * D.Am iy iq * D.Ap ip iy - 4 *
      D.C iq ip * D.Am ip iq * D.Am iy iq * D.Ap iq iy - 2 * D.C iq ip * D.Am ip iy * D.Am iy ip *
      D.Ap ip iq - 4 * D.C iq iq * D.Am ip iq * D.Am iy ip * D.Ap iq iy - 4 * D.C iq iq *
      D.Am iq iy * D.Am iy ip * D.Ap ip iq - 4 * D.C iq iy * D.Am ip ip * D.Am iy ip * D.Ap ip iq -
      2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap ip ip - 4 * D.C iy ip * D.Am ip ip *
      D.Am iq iy * D.Ap ip iq - 4 * D.C iy iq * D.Am ip ip * D.Am iq ip * D.Ap ip iy) / 32 +
      ci D.ν ^ 3 * rs D.ν l (-3) * (4 * D.C ip ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy + 4 *
      D.C ip iq * D.Am ip ip * D.Am iy ip * D.Ap iq iy + 8 * D.C ip iq * D.Am iq ip * D.Am iy ip *
      D.Ap ip iy + 3 * D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap ip ip + 4 * D.C iq ip *
      D.Am ip ip * D.Am iy iq * D.Ap ip iy + 4 * D.C iq ip * D.Am ip iq * D.Am iy ip * D.Ap ip iy +
      8 * D.C iq iy * D.Am iq ip * D.Am iy iq * D.Ap ip iq + 3 * D.C iy ip * D.Am ip iq *
      D.Am iq ip * D.Ap ip iy + 8 * D.C iy iq * D.Am iq ip * D.Am iq iq * D.Ap ip iy - 4 *
      D.C ip iq * D.Am iq ip * D.Am iy iq * D.Ap iq iy - 2 * D.C ip iy * D.Am ip ip * D.Am iy ip *
      D.Ap ip ip - 4 * D.C iq ip * D.Am iq iq * D.Am iy iq * D.Ap ip iy - 4 * D.C iq iq *
      D.Am iq ip * D.Am iy iq * D.Ap ip iy - 4 * D.C iq iy * D.Am ip ip * D.Am iy ip * D.Ap ip iq -
      2 * D.C iy ip * D.Am ip ip ^ 2 * D.Ap ip iy - 4 * D.C iy iq * D.Am ip ip * D.Am iq ip *
      D.Ap ip iy) / 32 + ci D.ν ^ 3 * rs D.ν l 1 * (4 * D.C ip ip * D.Am ip iy * D.Am iq ip *
      D.Ap iy iq + D.C ip ip * D.Am ip iy * D.Am iy iq * D.Ap iq ip + 4 * D.C ip ip * D.C ip iq *
      D.C iy ip * D.Am iq iy + 4 * D.C ip ip * D.C iq ip * D.C iy iq * D.Am ip iy + 4 * D.C ip ip *
      D.C iq iy * D.C iy ip * D.Am ip iq + 4 * D.C ip iq * D.Am ip ip * D.Am iq iy * D.Ap iy ip +
      8 * D.C ip iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip + 4 * D.C ip iy * D.Am ip ip ^ 2 *
      D.Ap iy ip + 4 * D.C iq ip * D.Am ip ip * D.Am ip iy * D.Ap iy iq + 4 * D.C iq ip *
      D.Am ip iq * D.Am ip iy * D.Ap iy ip + 4 * D.C iq iy * D.Am ip ip * D.Am ip iq * D.Ap iy ip +
      2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap ip ip + 2 * D.C iy ip * D.Am ip iq *
      D.Am ip iy * D.Ap iq ip + 3 * D.C iy ip * D.Am ip iq * D.Am iq iy * D.Ap ip ip + 8 *
      D.C iy ip * D.Am iq iq * D.Am iq iy * D.Ap ip iq + 4 * D.C iy iq * D.Am ip ip * D.Am ip iy *
      D.Ap iq ip - 2 * D.C ip iq * D.Am ip iy * D.Am iy ip * D.Ap iq ip - 4 * D.C ip iq *
      D.Am iq ip * D.Am iq iy * D.Ap iy iq - 4 * D.C ip iq * D.Am iq iy * D.Am iy ip * D.Ap ip ip -
      2 * D.C ip iq * D.Am iq iy * D.Am iy iq * D.Ap iq ip - 4 * D.C ip iq * D.C ip iy * D.C iy ip *
      D.Am iq ip - 4 * D.C ip iq * D.C iq ip * D.C iy iq * D.Am iq iy - 4 * D.C ip iq * D.C iq iq *
      D.C iy ip * D.Am iq iy - 4 * D.C ip iq * D.C iq iy * D.C iy ip * D.Am ip ip - 4 * D.C ip iq *
      D.C iq iy * D.C iy ip * D.Am iq iq - 4 * D.C ip iy * D.Am ip ip * D.Am iq ip * D.Ap iy iq -
      4 * D.C ip iy * D.Am ip ip * D.Am iy ip * D.Ap ip ip - 2 * D.C ip iy * D.Am ip ip *
      D.Am iy iq * D.Ap iq ip - 4 * D.C ip iy * D.C iq ip * D.C iy iq * D.Am ip ip - 4 * D.C iq ip *
      D.Am ip iy * D.Am iq iq * D.Ap iy iq - 4 * D.C iq ip * D.Am ip iy * D.Am iy ip * D.Ap ip iq -
      2 * D.C iq ip * D.Am ip iy * D.Am iy iq * D.Ap ip ip - 2 * D.C iq ip * D.Am ip iy *
      D.Am iy iq * D.Ap iq iq - 4 * D.C iq ip * D.C iq iq * D.C iy iq * D.Am ip iy - 4 * D.C iq ip *
      D.C iq iy * D.C iy iq * D.Am ip iq - 4 * D.C iq iq * D.Am ip iy * D.Am iq ip * D.Ap iy iq -
      D.C iq iq * D.Am ip iy * D.Am iy iq * D.Ap iq ip - 4 * D.C iq iq * D.C iq iy * D.C iy ip *
      D.Am ip iq - 4 * D.C iq iy * D.Am ip iq * D.Am iy ip * D.Ap ip ip - 2 * D.C iq iy *
      D.Am ip iq * D.Am iy iq * D.Ap iq ip - 2 * D.C iy ip * D.Am ip ip * D.Am ip iq * D.Ap iq iy -
      4 * D.C iy ip * D.Am ip ip * D.Am iq iy * D.Ap ip iq - 4 * D.C iy ip * D.Am ip ip ^ 2 *
      D.Ap ip iy - 4 * D.C iy ip * D.Am ip iq * D.Am iq ip * D.Ap ip iy - 2 * D.C iy ip *
      D.Am ip iq * D.Am iq iq * D.Ap iq iy - 8 * D.C iy ip * D.Am ip iy * D.Am iq ip * D.Ap ip iq -
      4 * D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap ip ip - 2 * D.C iy iq * D.Am ip iy *
      D.Am iq iq * D.Ap iq ip) / 32 + ci D.ν ^ 3 * rs D.ν l 3 * (2 * D.C ip ip * D.Am ip iq *
      D.Am iq iy * D.Ap iy ip - 2 * D.C ip iq * D.Am ip ip * D.Am iq iy * D.Ap iy ip - 2 *
      D.C ip iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip - 2 * D.C ip iq * D.Am iq iq * D.Am iq iy *
      D.Ap iy ip - 2 * D.C ip iy * D.Am ip ip ^ 2 * D.Ap iy ip - 2 * D.C ip iy * D.Am ip iq *
      D.Am iq ip * D.Ap iy ip - 2 * D.C iq ip * D.Am ip ip * D.Am ip iy * D.Ap iy iq - 2 *
      D.C iq ip * D.Am ip iq * D.Am iq iy * D.Ap iy iq - 2 * D.C iq iq * D.Am ip iq * D.Am iq iy *
      D.Ap iy ip - D.C iq iy * D.Am ip ip * D.Am ip iq * D.Ap iy ip - D.C iq iy * D.Am ip iq *
      D.Am iq iq * D.Ap iy ip - 2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap ip ip - 2 *
      D.C iy ip * D.Am ip iq * D.Am iq iy * D.Ap ip ip - D.C iy iq * D.Am ip ip * D.Am ip iy *
      D.Ap iq ip - D.C iy iq * D.Am ip iq * D.Am iq iy * D.Ap iq ip) / 16 + ci D.ν ^ 4 *
      (D.C ip ip * D.Am ip iq * D.Am iq ip * D.Ap ip ip + 6 * D.C ip ip * D.Am ip iq * D.Am iq iq *
      D.Ap iq ip + 16 * D.C ip ip * D.C ip iq * D.C iq ip * D.Am iq iq + 16 * D.C ip ip *
      D.C ip iq * D.C iq iq * D.Am iq ip + 16 * D.C ip ip * D.C iq ip * D.C iq iq * D.Am ip iq + 2 *
      D.C ip iq * D.Am ip ip * D.Am iq ip * D.Ap ip ip + 4 * D.C ip iq * D.Am ip ip * D.Am iq iq *
      D.Ap iq ip + 6 * D.C ip iq * D.Am ip iq * D.Am iq ip * D.Ap iq ip + 16 * D.C ip iq *
      D.Am iq ip * D.Am iq iq * D.Ap iq iq + 8 * D.C ip iq * D.C iq ip ^ 2 * D.Am ip iq + 8 *
      D.C ip iq ^ 2 * D.C iq ip * D.Am iq ip + 4 * D.C iq ip * D.Am ip ip ^ 2 * D.Ap ip iq + 2 *
      D.C iq ip * D.Am ip iq * D.Am iq iq * D.Ap ip ip + 8 * D.C iq ip * D.Am ip iq ^ 2 *
      D.Ap iq ip + 16 * D.C iq ip * D.Am iq iq ^ 2 * D.Ap ip iq + 6 * D.C iq iq * D.Am ip ip *
      D.Am ip iq * D.Ap iq ip - 6 * D.C ip ip * D.Am ip ip * D.Am ip iq * D.Ap iq ip - 8 *
      D.C ip ip ^ 2 * D.C ip iq * D.Am iq ip - 8 * D.C ip ip ^ 2 * D.C iq ip * D.Am ip iq - 8 *
      D.C ip iq * D.Am ip ip * D.Am iq ip * D.Ap iq iq - 18 * D.C ip iq * D.Am iq ip * D.Am iq iq *
      D.Ap ip ip - 32 * D.C ip iq * D.Am iq ip ^ 2 * D.Ap ip iq - 4 * D.C ip iq * D.Am iq iq ^ 2 *
      D.Ap iq ip - 16 * D.C ip iq * D.C iq ip * D.C iq iq * D.Am iq iq - 8 * D.C ip iq *
      D.C iq iq ^ 2 * D.Am iq ip - 6 * D.C iq ip * D.Am ip ip * D.Am ip iq * D.Ap ip ip - 4 *
      D.C iq ip * D.Am ip ip * D.Am ip iq * D.Ap iq iq - 24 * D.C iq ip * D.Am ip ip * D.Am iq iq *
      D.Ap ip iq - 34 * D.C iq ip * D.Am ip iq * D.Am iq ip * D.Ap ip iq - 4 * D.C iq ip *
      D.Am ip iq * D.Am iq iq * D.Ap iq iq - 8 * D.C iq ip * D.C iq iq ^ 2 * D.Am ip iq -
      D.C iq iq * D.Am ip iq * D.Am iq ip * D.Ap ip ip - 6 * D.C iq iq * D.Am ip iq * D.Am iq iq *
      D.Ap iq ip) / 128, 0] ![ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * (2 * D.C ip iy *
      D.Am iy ip * D.Am iy iy * D.Ap iy ip + 2 * D.C iq ip * D.Am iy iy ^ 2 * D.Ap iy iq + 3 *
      D.C iq iy * D.Am iy iq * D.Am iy iy * D.Ap iy ip + 2 * D.C iy ip * D.Am iq iy * D.Am iy iq *
      D.Ap iy iy + 2 * D.C iy ip * D.Am iy iy ^ 2 * D.Ap ip ip + 2 * D.C iy iq * D.Am iq iy *
      D.Am iy iy * D.Ap iy ip + D.C iy iq * D.Am iy iy ^ 2 * D.Ap iq ip - 2 * D.C iy ip *
      D.Am ip iy * D.Am iy iy * D.Ap iy ip) / 4 + ci D.ν * rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (2 *
      D.C ip ip * D.Am ip ip * D.Am iy iy * D.Ap iy ip + 2 * D.C ip ip * D.C iy ip ^ 2 *
      D.Am ip iy + 2 * D.C ip iq * D.Am iq ip * D.Am iy iy * D.Ap iy ip + 2 * D.C iq ip *
      D.Am ip ip * D.Am iy iy * D.Ap iy iq + 2 * D.C iq ip * D.C iy iq * D.C iy iy * D.Am iy iy +
      2 * D.C iq iy * D.C iy ip * D.C iy iq * D.Am iy iy + 2 * D.C iq iy * D.C iy ip * D.C iy iy *
      D.Am iy iq + 2 * D.C iy ip * D.Am ip iy * D.Am iq ip * D.Ap iy iq + 2 * D.C iy ip *
      D.Am iy ip * D.Am iy iy * D.Ap ip iy + D.C iy ip * D.Am iy iq * D.Am iy iy * D.Ap iq iy + 2 *
      D.C iy iy * D.Am iy ip * D.Am iy iy * D.Ap ip ip + D.C iy iy * D.Am iy iq * D.Am iy iy *
      D.Ap iq ip - 2 * D.C ip ip * D.Am iy ip * D.Am iy iy * D.Ap ip ip - D.C ip ip * D.Am iy iq *
      D.Am iy iy * D.Ap iq ip - 2 * D.C ip ip * D.C iq ip * D.C iy iq * D.Am iy iy - 2 * D.C ip ip *
      D.C iq iy * D.C iy ip * D.Am iy iq - 2 * D.C ip iq * D.C iq ip * D.C iy ip * D.Am iy iy - 2 *
      D.C iq ip * D.Am iq iq * D.Am iy iy * D.Ap iy iq - 2 * D.C iq iy * D.Am iq ip * D.Am iy iq *
      D.Ap iy iq - D.C iy ip * D.Am ip iq * D.Am iy iy * D.Ap iq ip - 2 * D.C iy ip * D.Am ip iy *
      D.Am iy iy * D.Ap iy ip - 2 * D.C iy ip ^ 2 * D.C iy iy * D.Am ip iy - 2 * D.C iy iq *
      D.Am iq ip * D.Am iy iy * D.Ap iq iq - 2 * D.C iy iy * D.Am ip ip * D.Am iy iy *
      D.Ap iy ip) / 4 + ci D.ν * rs D.ν l (-1) * rs D.ν l 3 ^ 2 * (D.C iy iy * D.Am iq iy *
      D.Am iy iq * D.Ap iy ip - D.C ip ip * D.Am iq iy * D.Am iy iq * D.Ap iy ip) / 2 + ci D.ν *
      rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (2 * D.C ip ip * D.Am ip ip * D.Am iy iy * D.Ap iy ip + 2 *
      D.C ip ip * D.C iy ip ^ 2 * D.Am ip iy + 2 * D.C ip iq * D.Am iq ip * D.Am iy iy *
      D.Ap iy ip + 2 * D.C ip iq * D.C iy ip ^ 2 * D.Am iq iy + 2 * D.C ip iy * D.Am ip ip *
      D.Am iy ip * D.Ap iy ip + 2 * D.C ip iy * D.C iy ip ^ 2 * D.Am ip ip + 2 * D.C iq ip *
      D.Am ip ip * D.Am iy iy * D.Ap iy iq + 2 * D.C iq ip * D.Am iy iq * D.Am iy iy * D.Ap iy iy +
      2 * D.C iq ip * D.C iy ip * D.C iy iq * D.Am ip iy + 2 * D.C iq ip * D.C iy iq * D.C iy iy *
      D.Am iy iy + 2 * D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap iy iy + 2 * D.C iq iy *
      D.C iy ip * D.C iy iy * D.Am iy iq + D.C iy ip * D.Am ip iq * D.Am iq iy * D.Ap iy ip + 2 *
      D.C iy ip * D.Am ip iy * D.Am iq ip * D.Ap iy iq + 2 * D.C iy ip * D.Am ip iy * D.Am iy ip *
      D.Ap ip ip + 2 * D.C iy ip * D.Am iq iq * D.Am iq iy * D.Ap iy iq + 2 * D.C iy ip *
      D.Am iy iq * D.Am iy iy * D.Ap iq iy + 2 * D.C iy iq * D.Am ip ip * D.Am iq iy * D.Ap iy ip +
      2 * D.C iy iq * D.Am iy ip * D.Am iy iy * D.Ap iq iy + 2 * D.C iy iy * D.Am iy ip *
      D.Am iy iy * D.Ap ip ip + D.C iy iy * D.Am iy iq * D.Am iy iy * D.Ap iq ip - 2 * D.C ip ip *
      D.Am iy ip * D.Am iy iy * D.Ap ip ip - D.C ip ip * D.Am iy iq * D.Am iy iy * D.Ap iq ip - 2 *
      D.C ip ip * D.C iq ip * D.C iy iq * D.Am iy iy - 2 * D.C ip ip * D.C iq iy * D.C iy ip *
      D.Am iy iq - 2 * D.C ip iq * D.C iq ip * D.C iy ip * D.Am iy iy - 2 * D.C ip iq * D.C iq iy *
      D.C iy ip * D.Am iy ip - D.C ip iy * D.Am iy ip * D.Am iy iq * D.Ap iq ip - 2 * D.C ip iy *
      D.Am iy ip * D.Am iy iy * D.Ap iy ip - 2 * D.C ip iy * D.Am iy ip ^ 2 * D.Ap ip ip - 2 *
      D.C ip iy * D.C iq ip * D.C iy ip * D.Am iy iq - 2 * D.C ip iy * D.C iq ip * D.C iy iq *
      D.Am iy ip - 2 * D.C ip iy * D.C iy ip ^ 2 * D.Am iy iy - 2 * D.C iq ip * D.Am iq iq *
      D.Am iy iy * D.Ap iy iq - 2 * D.C iq ip * D.C iy iq ^ 2 * D.Am iq iy - 2 * D.C iq iy *
      D.Am iq ip * D.Am iy iq * D.Ap iy iq - 2 * D.C iq iy * D.C iy ip * D.C iy iq * D.Am iq iq -
      2 * D.C iy ip * D.Am ip ip * D.Am iy ip * D.Ap ip iy - 2 * D.C iy ip * D.Am ip ip *
      D.Am iy iy * D.Ap iy iy - D.C iy ip * D.Am ip iq * D.Am iy ip * D.Ap iq iy - D.C iy ip *
      D.Am ip iq * D.Am iy iy * D.Ap iq ip - 2 * D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap iy iy -
      D.C iy ip * D.Am ip iy * D.Am iy iy * D.Ap iy ip - 2 * D.C iy ip * D.Am iq iy * D.Am iy iq *
      D.Ap iq iq - 2 * D.C iy ip * D.Am iq iy * D.Am iy iy * D.Ap iy iq - 2 * D.C iy ip ^ 2 *
      D.C iy iy * D.Am ip iy - 2 * D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap iq iq - 2 *
      D.C iy iq * D.Am iq iy * D.Am iy ip * D.Ap ip ip - D.C iy iq * D.Am iq iy * D.Am iy iq *
      D.Ap iq ip - 2 * D.C iy iy * D.Am ip ip * D.Am iy iy * D.Ap iy ip) / 4 + ci D.ν *
      rs D.ν l (-1) ^ 2 * rs D.ν l 3 * (2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap iy ip + 2 *
      D.C iy iy * D.Am iq iy * D.Am iy iq * D.Ap iy ip - 2 * D.C ip ip * D.Am iq iy * D.Am iy iq *
      D.Ap iy ip - 2 * D.C ip iq * D.Am iq iy * D.Am iy ip * D.Ap iy ip - 2 * D.C ip iy *
      D.Am ip ip * D.Am iy ip * D.Ap iy ip - 2 * D.C iq ip * D.Am ip iy * D.Am iy ip * D.Ap iy iq -
      2 * D.C iq ip * D.Am ip iy * D.Am iy iq * D.Ap iy ip - D.C iq iy * D.Am ip iq * D.Am iy ip *
      D.Ap iy ip - 2 * D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap ip ip - D.C iy iq * D.Am ip iy *
      D.Am iy ip * D.Ap iq ip - 2 * D.C iy iq * D.Am iq iq * D.Am iq iy * D.Ap iy ip) / 4 + ci D.ν *
      rs D.ν l (-1) ^ 3 * (2 * D.C ip ip * D.Am ip iq * D.Am iy ip * D.Ap iq ip + 2 * D.C ip ip *
      D.Am ip iy * D.Am iy ip * D.Ap iy ip + 2 * D.C ip ip * D.Am iq ip * D.Am iy iq * D.Ap iq iq +
      4 * D.C ip ip * D.Am iq iy * D.Am iy ip * D.Ap iy iq + 4 * D.C ip ip * D.C ip iq * D.C iq ip *
      D.Am iy ip + 4 * D.C ip ip * D.C ip iy * D.C iy ip * D.Am iy ip + 2 * D.C ip ip * D.C iq ip *
      D.C iy iq * D.Am iq iq + 4 * D.C ip ip * D.C iy ip * D.C iy iy * D.Am ip ip + 2 *
      D.C ip ip ^ 2 * D.C iq ip * D.Am iy iq + 2 * D.C ip iq * D.Am iq ip * D.Am iy ip *
      D.Ap iq iq + 2 * D.C ip iq * D.C iq iy * D.C iy ip * D.Am iy ip + 4 * D.C ip iq * D.C iy ip *
      D.C iy iy * D.Am iq ip + 2 * D.C ip iy * D.Am iy ip ^ 2 * D.Ap ip ip + 2 * D.C ip iy *
      D.C iq ip * D.C iy iq * D.Am iy ip + 4 * D.C ip iy * D.C iy ip * D.C iy iq * D.Am iq ip + 2 *
      D.C iq ip * D.Am iq ip * D.Am iy iq * D.Ap ip iq + 2 * D.C iq ip * D.Am iq iq * D.Am iy ip *
      D.Ap ip iq + 2 * D.C iq ip * D.C iq iq * D.C iy iq * D.Am iq iq + 4 * D.C iq ip * D.C iy iq *
      D.C iy iy * D.Am ip ip + 2 * D.C iq ip * D.C iy iy ^ 2 * D.Am iy iq + 2 * D.C iq iq *
      D.Am iq ip * D.Am iy iq * D.Ap iq iq + D.C iq iy * D.Am ip iq * D.Am iy ip * D.Ap iy ip + 2 *
      D.C iq iy * D.Am iq iq * D.Am iy ip * D.Ap iy iq + 2 * D.C iq iy * D.C iy ip * D.C iy iq *
      D.Am ip ip + 4 * D.C iy ip * D.Am ip ip * D.Am iy ip * D.Ap ip iy + 2 * D.C iy iq *
      D.Am ip iy * D.Am iq ip * D.Ap iy ip + D.C iy iq * D.Am ip iy * D.Am iy ip * D.Ap iq ip + 4 *
      D.C iy iq * D.Am iq ip * D.Am iq iy * D.Ap iy iq + 2 * D.C iy iq * D.Am iq iy * D.Am iy ip *
      D.Ap iq iq + 2 * D.C iy iy * D.Am ip iq * D.Am iq ip * D.Ap iy ip + 4 * D.C iy iy *
      D.Am iq ip * D.Am iq iq * D.Ap iy iq + 4 * D.C iy iy * D.Am iy ip * D.Am iy iq * D.Ap iq iy -
      D.C ip ip * D.Am ip iq * D.Am iq ip * D.Ap iy ip - 2 * D.C ip ip * D.Am iq ip * D.Am iq iq *
      D.Ap iy iq - 4 * D.C ip ip * D.Am iy ip * D.Am iy iq * D.Ap iq iy - 2 * D.C ip ip *
      D.C ip iq * D.C iy ip * D.Am iq ip - 2 * D.C ip ip * D.C iq ip * D.C iy iq * D.Am ip ip - 4 *
      D.C ip ip * D.C iq ip * D.C iy iy * D.Am iy iq - 2 * D.C ip ip ^ 2 * D.C iy ip * D.Am ip ip -
      2 * D.C ip iq * D.Am iq ip * D.Am iy ip * D.Ap ip ip - 2 * D.C ip iq * D.Am iy ip ^ 2 *
      D.Ap iq iy - 4 * D.C ip iq * D.C iq ip * D.C iy iy * D.Am iy ip - 2 * D.C ip iq * D.C iq iq *
      D.C iy ip * D.Am iq ip - 4 * D.C ip iy * D.C iy ip * D.C iy iy * D.Am iy ip - 2 * D.C iq ip *
      D.Am ip ip * D.Am iy ip * D.Ap ip iq - 4 * D.C iq ip * D.Am iy ip * D.Am iy iq * D.Ap ip iy -
      2 * D.C iq ip * D.C iq iq * D.C iy iq * D.Am ip ip - 2 * D.C iq ip * D.C iq iy * D.C iy iq *
      D.Am iy iq - 4 * D.C iq ip * D.C iy iq * D.C iy iy * D.Am iq iq - D.C iq iq * D.Am ip iq *
      D.Am iq ip * D.Ap iy ip - 2 * D.C iq iq * D.Am iq ip * D.Am iq iq * D.Ap iy iq - 2 *
      D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap iq iq - 2 * D.C iy ip * D.Am ip ip * D.Am iq ip *
      D.Ap ip iq - 2 * D.C iy ip * D.C iy iy ^ 2 * D.Am ip ip - 4 * D.C iy iq * D.Am iq ip *
      D.Am iy iq * D.Ap iq iy - 2 * D.C iy iq * D.Am iq iq * D.Am iy ip * D.Ap iq iy - 2 *
      D.C iy iy * D.Am ip iq * D.Am iy ip * D.Ap iq ip - 2 * D.C iy iy * D.Am ip iy * D.Am iy ip *
      D.Ap iy ip - 4 * D.C iy iy * D.Am iq ip * D.Am iy iq * D.Ap iq iq - 4 * D.C iy iy *
      D.Am iq iy * D.Am iy ip * D.Ap iy iq) / 4 - ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) *
      rs D.ν l 1 * D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap iy iy / 2 + ci D.ν * rs D.ν l (-3) *
      rs D.ν l (-1) ^ 2 * (2 * D.C ip ip * D.Am ip ip * D.Am iy ip * D.Ap iy iy + 2 * D.C ip iq *
      D.Am iq ip * D.Am iy ip * D.Ap iy iy + D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy ip + 2 *
      D.C iq ip * D.Am ip ip * D.Am iy iq * D.Ap iy iy + 2 * D.C iq ip * D.Am iy iq * D.Am iy iy *
      D.Ap iy iy + 2 * D.C iq iy * D.Am iq ip * D.Am iy iq * D.Ap iy iq + D.C iy ip * D.Am ip iq *
      D.Am iq ip * D.Ap iy iy + 2 * D.C iy ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy + 2 *
      D.C iy iq * D.Am ip ip * D.Am iy ip * D.Ap iq iy + 2 * D.C iy iq * D.Am iq ip * D.Am iq iq *
      D.Ap iy iy - D.C ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy ip - 2 * D.C ip iy *
      D.Am iy ip ^ 2 * D.Ap iy iy - 2 * D.C iq ip * D.Am iq iq * D.Am iy iq * D.Ap iy iy - 2 *
      D.C iq iy * D.Am iy ip * D.Am iy iy * D.Ap iy iq - 2 * D.C iy ip * D.Am ip ip * D.Am iy iy *
      D.Ap iy iy - D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap iy iy - 2 * D.C iy ip * D.Am iy ip *
      D.Am iy iy * D.Ap ip iy - 2 * D.C iy iq * D.Am iq iy * D.Am iy ip * D.Ap iy iy - 2 *
      D.C iy iy * D.Am ip ip * D.Am iy ip * D.Ap iy iy) / 4 + ci D.ν * rs D.ν l (-3) ^ 2 *
      rs D.ν l (-1) * (2 * D.C ip ip * D.Am ip ip * D.Am iy ip * D.Ap iy iy + 2 * D.C ip iq *
      D.Am iq ip * D.Am iy ip * D.Ap iy iy + D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy ip + 2 *
      D.C iq ip * D.Am ip ip * D.Am iy iq * D.Ap iy iy + 2 * D.C iq iy * D.Am iq ip * D.Am iy iq *
      D.Ap iy iq + D.C iy ip * D.Am ip iq * D.Am iq ip * D.Ap iy iy + 2 * D.C iy ip * D.Am iq ip *
      D.Am iy iq * D.Ap ip iy + 2 * D.C iy iq * D.Am iq ip * D.Am iq iq * D.Ap iy iy - 2 *
      D.C iq ip * D.Am iq iq * D.Am iy iq * D.Ap iy iy - 2 * D.C iy iy * D.Am ip ip * D.Am iy ip *
      D.Ap iy iy) / 4 + ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 1 * (2 * D.C ip iq * D.Am iy ip *
      D.Am iy iy * D.Ap iq ip + 4 * D.C iq ip * D.Am iy ip * D.Am iy iy * D.Ap ip iq + 2 *
      D.C iq ip * D.Am iy iq * D.Am iy iy * D.Ap ip ip + 2 * D.C iq ip * D.Am iy iq * D.Am iy iy *
      D.Ap iq iq + 4 * D.C iq ip * D.C iq iq * D.C iy iq * D.Am iy iy + 4 * D.C iq ip * D.C iq iy *
      D.C iy iq * D.Am iy iq + D.C iq iq * D.Am iy iq * D.Am iy iy * D.Ap iq ip + 4 * D.C iq iq *
      D.C iq iy * D.C iy ip * D.Am iy iq + 4 * D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap ip ip +
      2 * D.C iq iy * D.Am iy iq ^ 2 * D.Ap iq ip + 6 * D.C iy ip * D.Am ip ip * D.Am ip iy *
      D.Ap iy ip + 4 * D.C iy ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy + 2 * D.C iy ip *
      D.Am iq iq * D.Am iy iq * D.Ap iq iy + 4 * D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap ip ip +
      2 * D.C iy iq * D.Am iq iq * D.Am iy iy * D.Ap iq ip - D.C ip ip * D.Am iy iq * D.Am iy iy *
      D.Ap iq ip - 4 * D.C ip ip * D.C iq ip * D.C iy iq * D.Am iy iy - 4 * D.C ip ip * D.C iq iy *
      D.C iy ip * D.Am iy iq - 4 * D.C ip iq * D.Am iq ip * D.Am iy iy * D.Ap iy ip - 4 *
      D.C ip iq * D.C iy ip ^ 2 * D.Am iq iy - 4 * D.C ip iy * D.C iq ip * D.C iy ip * D.Am iy iq -
      4 * D.C ip iy * D.C iy ip ^ 2 * D.Am ip ip - 4 * D.C iq ip * D.Am ip iq * D.Am iy iy *
      D.Ap iy ip - 4 * D.C iq ip * D.C iy ip * D.C iy iq * D.Am ip iy - 4 * D.C iq iy * D.Am ip ip *
      D.Am iy iq * D.Ap iy ip - 4 * D.C iq iy * D.Am iq ip * D.Am iy iq * D.Ap iy iq - 4 *
      D.C iq iy * D.C iy ip ^ 2 * D.Am ip iq - D.C iy ip * D.Am ip iq * D.Am iq iy * D.Ap iy ip -
      4 * D.C iy ip * D.Am ip iy * D.Am iy ip * D.Ap ip ip - 6 * D.C iy ip * D.Am ip iy *
      D.Am iy iq * D.Ap iq ip - 4 * D.C iy ip * D.Am iq iq * D.Am iq iy * D.Ap iy iq - 4 *
      D.C iy ip * D.Am iq iy * D.Am iy iq * D.Ap iq iq - 4 * D.C iy iq * D.Am ip ip * D.Am iy iy *
      D.Ap iq ip - 4 * D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap iq iq) / 16 + ci D.ν ^ 2 *
      rs D.ν l (-1) * rs D.ν l 3 * (2 * D.C ip iy * D.Am iq ip * D.Am iy iq * D.Ap iy ip + 2 *
      D.C iq ip * D.Am iq iy * D.Am iy iq * D.Ap iy iq + 2 * D.C iq iq * D.Am iq iy * D.Am iy iq *
      D.Ap iy ip + D.C iq iy * D.Am iq iq * D.Am iy iq * D.Ap iy ip + 2 * D.C iy ip * D.Am iq iy *
      D.Am iy iq * D.Ap ip ip + D.C iy iq * D.Am iq iy * D.Am iy iq * D.Ap iq ip - 2 * D.C ip ip *
      D.Am iq iy * D.Am iy iq * D.Ap iy ip - 2 * D.C iq ip * D.Am ip iy * D.Am iy iq * D.Ap iy ip -
      2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap iy ip - 2 * D.C iy ip * D.Am ip iq *
      D.Am iq iy * D.Ap iy ip) / 8 + ci D.ν ^ 2 * rs D.ν l (-1) ^ 2 * (4 * D.C ip ip * D.Am ip ip *
      D.Am iy iq * D.Ap iq ip + D.C ip ip * D.Am ip iq * D.Am iy ip * D.Ap iq ip + 4 * D.C ip ip *
      D.Am iq ip * D.Am iq iq * D.Ap iy iq + 4 * D.C ip ip * D.Am iq ip * D.Am iy iq * D.Ap iq iq +
      4 * D.C ip ip * D.C ip iq * D.C iq ip * D.Am iy ip + 4 * D.C ip ip * D.C iq ip * D.C iy ip *
      D.Am ip iq + 4 * D.C ip ip * D.C iq ip * D.C iy iq * D.Am iq iq + 4 * D.C ip ip ^ 2 *
      D.C iq ip * D.Am iy iq + 2 * D.C ip iq * D.Am ip ip * D.Am iy ip * D.Ap iq ip + 4 *
      D.C ip iq * D.Am iq ip * D.Am iy ip * D.Ap iq iq + 4 * D.C ip iq * D.Am iq ip * D.Am iy iq *
      D.Ap iq ip + 2 * D.C ip iq * D.Am iq iy * D.Am iy ip * D.Ap iy ip + 4 * D.C ip iq *
      D.C iq ip * D.C iy ip * D.Am iq iq + 4 * D.C ip iq * D.C iq ip * D.C iy iq * D.Am iq ip + 4 *
      D.C ip iq * D.C iq iq * D.C iy ip * D.Am iq ip + 2 * D.C ip iy * D.Am ip ip * D.Am iy ip *
      D.Ap iy ip + 4 * D.C ip iy * D.Am iq ip * D.Am iy ip * D.Ap iy iq + 4 * D.C ip iy *
      D.C iy ip ^ 2 * D.Am ip ip + 4 * D.C iq ip * D.Am ip ip * D.Am iy iq * D.Ap iq iq + 2 *
      D.C iq ip * D.Am ip iq * D.Am iq iq * D.Ap iy ip + 2 * D.C iq ip * D.Am ip iq * D.Am iy ip *
      D.Ap ip ip + 2 * D.C iq ip * D.Am ip iy * D.Am iy ip * D.Ap iy iq + 4 * D.C iq ip *
      D.Am iq ip * D.Am iy iq * D.Ap ip iq + 4 * D.C iq ip * D.Am iq iq ^ 2 * D.Ap iy iq + 4 *
      D.C iq ip * D.Am iy iq ^ 2 * D.Ap iq iy + 4 * D.C iq ip * D.C iq iq * D.C iy iy * D.Am iy iq +
      4 * D.C iq ip ^ 2 * D.C iy iq * D.Am ip iq + D.C iq iq * D.Am ip iq * D.Am iq ip *
      D.Ap iy ip + 4 * D.C iq iq * D.Am iq iy * D.Am iy ip * D.Ap iy iq + 4 * D.C iq iq *
      D.Am iy ip * D.Am iy iq * D.Ap iq iy + 2 * D.C iy ip * D.Am ip ip * D.Am ip iq * D.Ap iq ip +
      2 * D.C iy ip * D.Am ip ip * D.Am ip iy * D.Ap iy ip + 4 * D.C iy ip * D.Am ip ip *
      D.Am iq ip * D.Ap ip iq + 4 * D.C iy ip * D.Am ip ip * D.Am iq iy * D.Ap iy iq + 4 *
      D.C iy ip * D.Am ip iq * D.Am iq ip * D.Ap iq iq + 2 * D.C iy ip * D.Am ip iy * D.Am iy ip *
      D.Ap ip ip + 4 * D.C iy ip * D.Am iq iy * D.Am iy ip * D.Ap ip iq + 4 * D.C iy iq *
      D.Am ip ip * D.Am iq iq * D.Ap iq ip + D.C iy iq * D.Am ip iq * D.Am iq ip * D.Ap iq ip + 8 *
      D.C iy iq * D.Am iq ip * D.Am iq iq * D.Ap iq iq + 4 * D.C iy iy * D.Am ip ip * D.Am iq ip *
      D.Ap iy iq + 2 * D.C iy iy * D.Am ip ip ^ 2 * D.Ap iy ip + 4 * D.C iy iy * D.Am iq ip *
      D.Am iy iq * D.Ap ip ip + 2 * D.C iy iy * D.Am iq iq * D.Am iy iq * D.Ap iq ip - 4 *
      D.C ip ip * D.Am ip ip * D.Am iq ip * D.Ap iy iq - 2 * D.C ip ip * D.Am ip ip ^ 2 *
      D.Ap iy ip - 4 * D.C ip ip * D.Am iq ip * D.Am iy iq * D.Ap ip ip - 2 * D.C ip ip *
      D.Am iq iq * D.Am iy iq * D.Ap iq ip - 4 * D.C ip ip * D.Am iq iy * D.Am iy ip * D.Ap iy iq -
      4 * D.C ip ip * D.Am iy ip * D.Am iy iq * D.Ap iq iy - 4 * D.C ip ip * D.C iq ip * D.C iq iq *
      D.Am iy iq - 4 * D.C ip ip * D.C iq ip * D.C iy iy * D.Am iy iq - 2 * D.C ip iq * D.Am ip ip *
      D.Am iq ip * D.Ap iy ip - 2 * D.C ip iq * D.Am iq ip * D.Am iq iq * D.Ap iy ip - 4 *
      D.C ip iq * D.Am iq ip ^ 2 * D.Ap iy iq - 2 * D.C ip iq * D.Am iq iq * D.Am iy ip *
      D.Ap iq ip - 4 * D.C ip iq * D.C iq ip * D.C iq iq * D.Am iy ip - 4 * D.C ip iq *
      D.C iq ip ^ 2 * D.Am iy iq - 4 * D.C ip iq * D.C iq iy * D.C iy ip * D.Am iy ip - 4 *
      D.C ip iq * D.C iy ip * D.C iy iy * D.Am iq ip - 4 * D.C ip iy * D.Am iy ip * D.Am iy iq *
      D.Ap iq ip - 4 * D.C ip iy * D.C iq ip * D.C iy ip * D.Am iy iq - 4 * D.C ip iy * D.C iy ip *
      D.C iy iq * D.Am iq ip - 2 * D.C iq ip * D.Am ip ip * D.Am ip iq * D.Ap iy ip - 4 *
      D.C iq ip * D.Am ip ip * D.Am iq iq * D.Ap iy iq - 4 * D.C iq ip * D.Am ip ip * D.Am iy ip *
      D.Ap ip iq - 2 * D.C iq ip * D.Am ip iq * D.Am iq ip * D.Ap iy iq - 2 * D.C iq ip *
      D.Am ip iq * D.Am iy ip * D.Ap iq iq - 2 * D.C iq ip * D.Am ip iq * D.Am iy iq * D.Ap iq ip -
      2 * D.C iq ip * D.Am ip iy * D.Am iy iq * D.Ap iy ip - 4 * D.C iq ip * D.Am iq iq *
      D.Am iy iq * D.Ap iq iq - 4 * D.C iq ip * D.Am iq iy * D.Am iy iq * D.Ap iy iq - 4 *
      D.C iq ip * D.Am iy ip * D.Am iy iq * D.Ap ip iy - 4 * D.C iq ip * D.C iq iq * D.C iy iq *
      D.Am iq iq - 4 * D.C iq ip * D.C iy ip * D.C iy iy * D.Am ip iq - D.C iq iq * D.Am ip iq *
      D.Am iy ip * D.Ap iq ip - D.C iq iy * D.Am ip iq * D.Am iy ip * D.Ap iy ip - 4 * D.C iq iy *
      D.Am iq iq * D.Am iy ip * D.Ap iy iq - 4 * D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap iq iq -
      4 * D.C iy ip * D.Am ip ip * D.Am iy ip * D.Ap ip iy - 4 * D.C iy ip * D.Am ip ip *
      D.Am iy iq * D.Ap iq iy - 2 * D.C iy ip * D.Am ip iq * D.Am iq ip * D.Ap ip ip - 4 *
      D.C iy ip * D.Am ip iq * D.Am iy ip * D.Ap iq iy - 4 * D.C iy ip * D.Am iq ip * D.Am iq iq *
      D.Ap ip iq - 4 * D.C iy iq * D.Am ip ip * D.Am iq ip * D.Ap iq iq - 2 * D.C iy iq *
      D.Am ip ip ^ 2 * D.Ap iq ip - D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip - 4 *
      D.C iy iq * D.Am iq ip * D.Am iq iq * D.Ap ip ip - 4 * D.C iy iq * D.Am iq ip * D.Am iq iy *
      D.Ap iy iq - 4 * D.C iy iq * D.Am iq ip * D.Am iy iq * D.Ap iq iy - 2 * D.C iy iq *
      D.Am iq iq ^ 2 * D.Ap iq ip - 4 * D.C iy iy * D.Am ip ip * D.Am iy iq * D.Ap iq ip -
      D.C iy iy * D.Am ip iq * D.Am iq ip * D.Ap iy ip - 4 * D.C iy iy * D.Am iq ip * D.Am iq iq *
      D.Ap iy iq - 4 * D.C iy iy * D.Am iq ip * D.Am iy iq * D.Ap iq iq) / 16 + ci D.ν ^ 2 *
      rs D.ν l (-3) * rs D.ν l (-1) * (2 * D.C ip iy * D.Am ip ip * D.Am iy ip * D.Ap iy ip + 4 *
      D.C iq iy * D.Am ip ip * D.Am iy ip * D.Ap iy iq + 4 * D.C iy ip * D.Am ip ip * D.Am iy ip *
      D.Ap ip iy + 2 * D.C iy ip * D.Am ip ip ^ 2 * D.Ap iy iy + 4 * D.C iy iq * D.Am ip ip *
      D.Am iq ip * D.Ap iy iy - 4 * D.C ip iq * D.Am iq ip * D.Am iy ip * D.Ap iy iy - D.C ip iy *
      D.Am iq ip * D.Am iy iq * D.Ap iy ip - 4 * D.C iq ip * D.Am ip iq * D.Am iy ip * D.Ap iy iy -
      4 * D.C iq iy * D.Am iq ip * D.Am iy iq * D.Ap iy iq - D.C iy ip * D.Am ip iq * D.Am iq ip *
      D.Ap iy iy - 4 * D.C iy ip * D.Am iq ip * D.Am iy iq * D.Ap ip iy - 4 * D.C iy iq *
      D.Am iq ip * D.Am iq iq * D.Ap iy iy) / 16 + ci D.ν ^ 3 * rs D.ν l (-1) * (8 * D.C ip ip *
      D.Am ip ip * D.Am iq ip * D.Ap iy iq + 8 * D.C ip ip * D.Am ip ip * D.Am iy iq * D.Ap iq ip +
      D.C ip ip * D.Am ip iq * D.Am iq ip * D.Ap iy ip + 8 * D.C ip ip * D.Am iq ip * D.Am iy iq *
      D.Ap iq iq + 8 * D.C ip ip * D.C ip iq * D.C iy ip * D.Am iq ip + 8 * D.C ip ip * D.C iq ip *
      D.C iy ip * D.Am ip iq + 8 * D.C ip ip ^ 2 * D.C iq ip * D.Am iy iq + 2 * D.C ip iq *
      D.Am ip ip * D.Am iq ip * D.Ap iy ip + 6 * D.C ip iq * D.Am iq ip * D.Am iq iq * D.Ap iy ip +
      4 * D.C ip iq * D.Am iq ip * D.Am iy iq * D.Ap iq ip + 16 * D.C ip iq * D.Am iq ip ^ 2 *
      D.Ap iy iq + 6 * D.C iq ip * D.Am ip ip * D.Am ip iq * D.Ap iy ip + 8 * D.C iq ip *
      D.Am ip ip * D.Am iq iq * D.Ap iy iq + 8 * D.C iq ip * D.Am ip ip * D.Am iy iq * D.Ap iq iq +
      14 * D.C iq ip * D.Am ip iq * D.Am iq ip * D.Ap iy iq + 16 * D.C iq ip * D.Am iq ip *
      D.Am iy iq * D.Ap ip iq + 4 * D.C iq ip * D.Am iq iq * D.Am iy iq * D.Ap ip ip + 8 *
      D.C iq ip * D.C iq iq ^ 2 * D.Am iy iq + 8 * D.C iq iq * D.Am iq ip * D.Am iq iq *
      D.Ap iy iq + 8 * D.C iq iq * D.Am iq ip * D.Am iy iq * D.Ap ip ip + 6 * D.C iq iq *
      D.Am iq iq * D.Am iy iq * D.Ap iq ip + 4 * D.C iy ip * D.Am ip ip * D.Am ip iq * D.Ap iq ip +
      16 * D.C iy ip * D.Am iq ip * D.Am iq iq * D.Ap ip iq - 8 * D.C ip ip * D.Am iq ip *
      D.Am iq iq * D.Ap iy iq - 8 * D.C ip ip * D.Am iq ip * D.Am iy iq * D.Ap ip ip - 6 *
      D.C ip ip * D.Am iq iq * D.Am iy iq * D.Ap iq ip - 16 * D.C ip ip * D.C iq ip * D.C iq iq *
      D.Am iy iq - 8 * D.C ip iq * D.C iq ip * D.C iy ip * D.Am iq iq - 8 * D.C ip iq *
      D.C iq ip ^ 2 * D.Am iy iq - 8 * D.C ip iq * D.C iq iq * D.C iy ip * D.Am iq ip - 4 *
      D.C iq ip * D.Am ip ip ^ 2 * D.Ap iy iq - 2 * D.C iq ip * D.Am ip iq * D.Am iq iq *
      D.Ap iy ip - 12 * D.C iq ip * D.Am ip iq * D.Am iy iq * D.Ap iq ip - 4 * D.C iq ip *
      D.Am iq iq * D.Am iy iq * D.Ap iq iq - 8 * D.C iq ip * D.Am iq iq ^ 2 * D.Ap iy iq - 8 *
      D.C iq ip * D.C iq iq * D.C iy ip * D.Am ip iq - 8 * D.C iq iq * D.Am ip ip * D.Am iq ip *
      D.Ap iy iq - 8 * D.C iq iq * D.Am ip ip * D.Am iy iq * D.Ap iq ip - D.C iq iq * D.Am ip iq *
      D.Am iq ip * D.Ap iy ip - 8 * D.C iq iq * D.Am iq ip * D.Am iy iq * D.Ap iq iq - 16 *
      D.C iy ip * D.Am ip ip * D.Am iq ip * D.Ap ip iq - 4 * D.C iy ip * D.Am ip ip ^ 2 *
      D.Ap ip ip - 2 * D.C iy ip * D.Am ip iq * D.Am iq ip * D.Ap ip ip - 4 * D.C iy ip *
      D.Am ip iq * D.Am iq iq * D.Ap iq ip) / 64 + rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 ^ 2 *
      (D.C iy iy * D.Am iy iy ^ 2 * D.Ap iy ip - D.C ip ip * D.Am iy iy ^ 2 * D.Ap iy ip) +
      rs D.ν l (-1) * rs D.ν l 1 ^ 2 * rs D.ν l 3 * (D.C iy ip * D.Am iy iy ^ 2 * D.Ap iy iy +
      D.C iy iy * D.Am iy iy ^ 2 * D.Ap iy ip - D.C ip ip * D.Am iy iy ^ 2 * D.Ap iy ip -
      D.C iy ip * D.Am ip iy * D.Am iy iy * D.Ap iy ip) + rs D.ν l (-1) * rs D.ν l 1 ^ 3 *
      (D.C ip ip * D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C ip ip ^ 2 * D.C iy ip * D.Am iy iy +
      D.C iq iq * D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C iy ip * D.Am iq ip * D.Am iy iy *
      D.Ap ip iq + D.C iy ip * D.C iy iy ^ 2 * D.Am iy iy - 2 * D.C ip ip * D.C iy ip * D.C iy iy *
      D.Am iy iy - D.C ip iy * D.C iy ip ^ 2 * D.Am iy iy - D.C iy ip * D.Am iq iy * D.Am iy iy *
      D.Ap iy iq - 2 * D.C iy iy * D.Am iq ip * D.Am iy iy * D.Ap iy iq) + rs D.ν l (-1) ^ 2 *
      rs D.ν l 1 * rs D.ν l 3 * (D.C iy iy * D.Am iy iy ^ 2 * D.Ap iy ip - D.C ip ip *
      D.Am iy iy ^ 2 * D.Ap iy ip - D.C ip iy * D.Am iy ip * D.Am iy iy * D.Ap iy ip - D.C iy ip *
      D.Am ip iy * D.Am iy ip * D.Ap iy iy - D.C iy ip * D.Am ip iy * D.Am iy iy * D.Ap iy ip -
      D.C iy iq * D.Am iq iy * D.Am iy iy * D.Ap iy ip) + rs D.ν l (-1) ^ 2 * rs D.ν l 1 ^ 2 *
      (D.C ip ip * D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C ip ip * D.C ip iy * D.C iy ip *
      D.Am iy ip + D.C ip ip * D.C iy ip * D.C iy iq * D.Am iq iy + D.C ip ip ^ 2 * D.C iy ip *
      D.Am iy iy + D.C ip iy * D.Am iq ip * D.Am iy ip * D.Ap iy iq + D.C iq iq * D.Am iq ip *
      D.Am iy iy * D.Ap iy iq + D.C iy ip * D.Am iq ip * D.Am iy iy * D.Ap ip iq + D.C iy ip *
      D.Am iy iy ^ 2 * D.Ap iy iy + D.C iy ip * D.C iy iy ^ 2 * D.Am iy iy + D.C iy iq *
      D.Am iq ip * D.Am iq iy * D.Ap iy iq + D.C iy iy * D.Am iy ip * D.Am iy iy * D.Ap iy iy -
      D.C ip ip * D.Am iy ip * D.Am iy iy * D.Ap iy iy - 2 * D.C ip ip * D.C iy ip * D.C iy iy *
      D.Am iy iy - D.C ip iy * D.C iy ip * D.C iy iy * D.Am iy ip - D.C ip iy * D.C iy ip ^ 2 *
      D.Am iy iy - D.C iq iy * D.Am iy ip * D.Am iy iy * D.Ap iy iq - D.C iy ip * D.Am iq iy *
      D.Am iy iy * D.Ap iy iq - D.C iy ip * D.Am iy ip * D.Am iy iy * D.Ap ip iy - D.C iy ip *
      D.C iy iq * D.C iy iy * D.Am iq iy - D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap iy iy - 2 *
      D.C iy iy * D.Am iq ip * D.Am iy iy * D.Ap iy iq) + rs D.ν l (-1) ^ 2 * rs D.ν l 3 ^ 2 *
      (D.C ip ip * D.Am ip iy * D.Am iy ip * D.Ap iy ip - D.C iy iy * D.Am ip iy * D.Am iy ip *
      D.Ap iy ip) + rs D.ν l (-1) ^ 3 * rs D.ν l 1 * (D.C ip ip * D.Am iq ip * D.Am iy iy *
      D.Ap iy iq + 2 * D.C ip ip * D.C ip iy * D.C iy ip * D.Am iy ip + D.C ip ip * D.C iy ip *
      D.C iy iq * D.Am iq iy + D.C ip ip ^ 2 * D.C iy ip * D.Am iy iy + D.C ip iy * D.Am iq ip *
      D.Am iy ip * D.Ap iy iq + D.C ip iy * D.C iy ip * D.C iy iq * D.Am iq ip + D.C iq iq *
      D.Am iq ip * D.Am iy iy * D.Ap iy iq + D.C iq iq * D.C iy ip * D.C iy iq * D.Am iq iy +
      D.C iy ip * D.Am iq ip * D.Am iy iy * D.Ap ip iq + D.C iy ip * D.Am iq iy * D.Am iy ip *
      D.Ap ip iq + D.C iy ip * D.C iy iy ^ 2 * D.Am iy iy + D.C iy iq * D.Am iq ip * D.Am iq iy *
      D.Ap iy iq + 2 * D.C iy iy * D.Am iy ip * D.Am iy iy * D.Ap iy iy - 2 * D.C ip ip *
      D.Am iy ip * D.Am iy iy * D.Ap iy iy - 2 * D.C ip ip * D.C iy ip * D.C iy iy * D.Am iy iy -
      D.C ip iy * D.Am iy ip ^ 2 * D.Ap iy iy - 2 * D.C ip iy * D.C iy ip * D.C iy iy * D.Am iy ip -
      D.C iq iy * D.Am iy ip * D.Am iy iy * D.Ap iy iq - D.C iq iy * D.C iy ip * D.C iy iq *
      D.Am iy iy - 2 * D.C iy ip * D.Am iy ip * D.Am iy iy * D.Ap ip iy - 2 * D.C iy ip *
      D.C iy iq * D.C iy iy * D.Am iq iy - 2 * D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap iy iy -
      D.C iy iq * D.Am iq iy * D.Am iy ip * D.Ap iy iy - 2 * D.C iy iy * D.Am iq ip * D.Am iy iy *
      D.Ap iy iq) + rs D.ν l (-1) ^ 3 * rs D.ν l 3 * (2 * D.C ip ip * D.Am ip iy * D.Am iy ip *
      D.Ap iy ip + D.C iy iq * D.Am ip iy * D.Am iq ip * D.Ap iy ip - 2 * D.C iy iy * D.Am ip iy *
      D.Am iy ip * D.Ap iy ip) + rs D.ν l (-1) ^ 4 * (3 * D.C ip ip * D.Am iy ip ^ 2 * D.Ap ip iy +
      2 * D.C ip ip * D.C iq iy * D.C iy iq * D.Am iy ip + 3 * D.C ip ip * D.C iy iq * D.C iy iy *
      D.Am iq ip + 3 * D.C ip ip ^ 2 * D.C iy iy * D.Am iy ip + D.C iq iq * D.C iq iy * D.C iy iq *
      D.Am iy ip + 3 * D.C iq iq * D.C iy iq * D.C iy iy * D.Am iq ip + D.C iq iy * D.Am iy ip ^ 2 *
      D.Ap ip iq + 2 * D.C iq iy * D.C iy iq ^ 2 * D.Am iq ip + 3 * D.C iy iq * D.Am iq ip *
      D.Am iy ip * D.Ap ip iy + 3 * D.C iy iy * D.Am iq ip * D.Am iy ip * D.Ap ip iq +
      D.C iy iy ^ 3 * D.Am iy ip - 2 * D.C ip ip * D.Am iq ip * D.Am iy ip * D.Ap ip iq -
      D.C ip ip * D.C iq iq * D.C iy iq * D.Am iq ip - 3 * D.C ip ip * D.C iy iy ^ 2 * D.Am iy ip -
      D.C ip ip ^ 2 * D.C iy iq * D.Am iq ip - D.C ip ip ^ 3 * D.Am iy ip - D.C iq iq * D.Am iq ip *
      D.Am iy ip * D.Ap ip iq - D.C iq iq ^ 2 * D.C iy iq * D.Am iq ip - 3 * D.C iq iy * D.C iy iq *
      D.C iy iy * D.Am iy ip - D.C iy iq * D.Am iq ip ^ 2 * D.Ap ip iq - 3 * D.C iy iq *
      D.C iy iy ^ 2 * D.Am iq ip - 3 * D.C iy iy * D.Am iy ip ^ 2 * D.Ap ip iy) + rs D.ν l (-3) *
      rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.C iy ip * D.Am iy iy ^ 2 * D.Ap iy iy - D.C iy ip *
      D.Am iq iy * D.Am iy iq * D.Ap iy iy) + rs D.ν l (-3) * rs D.ν l (-1) ^ 3 * (D.C ip ip *
      D.Am iq ip * D.Am iy iq * D.Ap iy iy + D.C iq iq * D.Am iq ip * D.Am iy iq * D.Ap iy iy +
      D.C iy iq * D.Am iq ip * D.Am iy iq * D.Ap iq iy + 2 * D.C iy iy * D.Am iy ip * D.Am iy iy *
      D.Ap iy iy - 2 * D.C ip ip * D.Am iy ip * D.Am iy iy * D.Ap iy iy - D.C iq iy * D.Am iy ip *
      D.Am iy iq * D.Ap iy iy - 2 * D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap iy iy - D.C iy iq *
      D.Am iy ip * D.Am iy iy * D.Ap iq iy - 2 * D.C iy iy * D.Am iq ip * D.Am iy iq * D.Ap iy iy) -
      rs D.ν l (-3) ^ 2 * rs D.ν l (-1) * rs D.ν l 1 * D.C iy ip * D.Am iq iy * D.Am iy iq *
      D.Ap iy iy + rs D.ν l (-3) ^ 2 * rs D.ν l (-1) ^ 2 * (D.C ip ip * D.Am iq ip * D.Am iy iq *
      D.Ap iy iy + D.C iq iq * D.Am iq ip * D.Am iy iq * D.Ap iy iy + D.C iy iq * D.Am iq ip *
      D.Am iy iq * D.Ap iq iy + D.C iy iy * D.Am iy ip * D.Am iy iy * D.Ap iy iy - D.C ip ip *
      D.Am iy ip * D.Am iy iy * D.Ap iy iy - D.C iq iy * D.Am iy ip * D.Am iy iq * D.Ap iy iy -
      D.C iy iq * D.Am iq ip * D.Am iy iy * D.Ap iy iy - 2 * D.C iy iy * D.Am iq ip * D.Am iy iq *
      D.Ap iy iy) + rs D.ν l (-3) ^ 3 * rs D.ν l (-1) * (D.C ip ip * D.Am iq ip * D.Am iy iq *
      D.Ap iy iy + D.C iq iq * D.Am iq ip * D.Am iy iq * D.Ap iy iy - 2 * D.C iy iy * D.Am iq ip *
      D.Am iy iq * D.Ap iy iy)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y5' : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7' : D.c2 (-7) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  rw [c4, solve_eq D hAs hν (by decide)]
  simp only [rhs4, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, cj_c2_m1 hAs hν hC hP, cj_c2_p1 hAs hν hC hP,
    cj_c2_p3 hAs hν hC hP, cj_c1_neg_one hAs hν hP, cj_c1_one hAs hν hC, cj_c1_three hAs hν hP,
    z3, z5, z5', y7, y5', y7']
  simp only [c3_m5 hAs hν hC hP, c3_m3 hAs hν hC hP, c3_m1 hAs hν hC hP, c3_p1 hAs hν hC hP,
    c3_p3 hAs hν hC hP, c3_p5 hAs hν hC hP]
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν,
    c2_p5 hAs hν, c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z3, z5, z5', y7, y5', y7']
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  have hC' : ∀ i j, (starRingEnd ℂ) (D.C i j) = D.C (swapPQ i) (swapPQ j) := hC
  have hP' : ∀ i j, (starRingEnd ℂ) (D.Ap i j) = D.Am (swapPQ i) (swapPQ j) := hP
  have hM' : ∀ i j, (starRingEnd ℂ) (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := star_Am hP
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]
    ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]; ring

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic coefficient `c₄(1)` in closed form** for one real stable
mode and real modal data, grouped by the products of the inverse frequencies `(jν)⁻¹`,
`rs ν l k = (jkν − l)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem c4_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    c4 D 1 = Sum.elim ![0, ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * (D.Am iq iy *
      D.Am iy ip * D.Ap iy iy ^ 2 + D.Am iy iy ^ 2 * D.Ap iq iy * D.Ap iy ip) / 2 + ci D.ν *
      rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (D.C iq iy * D.C iy ip * D.Am iy iy * D.Ap iy iy +
      D.C iq iy * D.C iy iy * D.Am iy ip * D.Ap iy iy + D.C iy ip * D.C iy iy * D.Am iy iy *
      D.Ap iq iy - D.Am iq ip * D.Am iy iy * D.Ap iq iy * D.Ap iy iq - D.C ip ip * D.C iq iy *
      D.Am iy ip * D.Ap iy iy - D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap iq iy - D.C iq iy *
      D.C iy ip * D.Am iy ip * D.Ap ip iy - D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iy iy -
      D.C iq iy ^ 2 * D.Am iy ip * D.Ap iy iq) / 2 - ci D.ν * rs D.ν l (-1) * rs D.ν l 3 ^ 2 *
      D.Am iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip / 2 + ci D.ν * rs D.ν l (-1) ^ 2 *
      rs D.ν l 1 * (D.Am iy ip * D.Am iy iy * D.Ap iq iy * D.Ap iy iy + D.C iq iy * D.C iy iy *
      D.Am iy ip * D.Ap iy iy + D.C iy ip * D.C iy iy * D.Am iy iy * D.Ap iq iy - D.Am iq ip *
      D.Am iy iy * D.Ap iq iy * D.Ap iy iq - D.C ip ip * D.C iq iy * D.Am iy ip * D.Ap iy iy -
      D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap iq iy - D.C ip iy * D.C iy ip * D.Am iy ip *
      D.Ap iq iy - D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iy iy - D.C iy ip * D.C iy iq *
      D.Am iq iy * D.Ap iq iy) / 2 - ci D.ν * rs D.ν l (-1) ^ 2 * rs D.ν l 3 * D.Am ip iy *
      D.Am iy ip * D.Ap iq iy * D.Ap iy ip / 2 + ci D.ν * rs D.ν l (-1) ^ 3 * (D.Am iq ip *
      D.Am iy ip * D.Ap ip iq * D.Ap iq iy + D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap iq iy +
      D.C ip ip ^ 2 * D.Am iy ip * D.Ap iq iy + D.C iq iq * D.C iy iq * D.Am iq ip * D.Ap iq iy +
      D.C iy iy ^ 2 * D.Am iy ip * D.Ap iq iy - D.Am iy ip ^ 2 * D.Ap ip iy * D.Ap iq iy - 2 *
      D.C ip ip * D.C iy iy * D.Am iy ip * D.Ap iq iy - D.C iq iy * D.C iy iq * D.Am iy ip *
      D.Ap iq iy - 2 * D.C iy iq * D.C iy iy * D.Am iq ip * D.Ap iq iy) / 2 + ci D.ν *
      rs D.ν l (-3) * rs D.ν l (-1) ^ 2 * (D.Am iy ip * D.Am iy iy * D.Ap iq iy * D.Ap iy iy -
      D.Am iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iy) / 2 - ci D.ν * rs D.ν l (-3) ^ 2 *
      rs D.ν l (-1) * D.Am iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iy / 2 + ci D.ν * rs D.ν l 1 *
      rs D.ν l 3 ^ 2 * (D.Am iq iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy + D.C iq iy * D.C iy iy *
      D.Am iy iy * D.Ap iy ip + D.C iy ip * D.C iy iy * D.Am iq iy * D.Ap iy iy - D.Am iq ip *
      D.Am iq iy * D.Ap iy iq * D.Ap iy iy - D.C ip ip * D.C iq iy * D.Am iy iy * D.Ap iy ip -
      D.C ip ip * D.C iy ip * D.Am iq iy * D.Ap iy iy - D.C ip iy * D.C iy ip * D.Am iq iy *
      D.Ap iy ip) / 2 + ci D.ν * rs D.ν l 1 ^ 2 * rs D.ν l 3 * (D.C iq iy * D.C iy ip * D.Am iy iy *
      D.Ap iy iy + D.C iq iy * D.C iy iy * D.Am iy iy * D.Ap iy ip + D.C iy ip * D.C iy iy *
      D.Am iq iy * D.Ap iy iy - D.Am iq ip * D.Am iq iy * D.Ap iy iq * D.Ap iy iy - D.C ip ip *
      D.C iq iy * D.Am iy iy * D.Ap iy ip - D.C ip ip * D.C iy ip * D.Am iq iy * D.Ap iy iy -
      D.C iq iy * D.C iy ip * D.Am ip iy * D.Ap iy ip) / 2 + ci D.ν * rs D.ν l 1 ^ 3 * (D.C ip ip *
      D.C iq iy * D.Am iq ip * D.Ap iy iq + D.C ip ip ^ 2 * D.C iq iy * D.C iy ip + D.C iq iq *
      D.C iq iy * D.Am iq ip * D.Ap iy iq + D.C iq iy * D.C iy ip * D.Am iq ip * D.Ap ip iq +
      D.C iq iy * D.C iy ip * D.C iy iy ^ 2 - 2 * D.C ip ip * D.C iq iy * D.C iy ip * D.C iy iy -
      D.C ip iy * D.C iq iy * D.C iy ip ^ 2 - D.C iq iy * D.C iy ip * D.Am iq iy * D.Ap iy iq - 2 *
      D.C iq iy * D.C iy iy * D.Am iq ip * D.Ap iy iq) / 2 + ci D.ν * rs D.ν l 3 ^ 2 * rs D.ν l 5 *
      D.Am iq iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy / 2 + ci D.ν * rs D.ν l 3 ^ 3 *
      (D.Am iq ip * D.Am iq iy * D.Ap ip iq * D.Ap iy ip + D.C ip ip ^ 2 * D.Am iq iy * D.Ap iy ip +
      D.C iy iy ^ 2 * D.Am iq iy * D.Ap iy ip - D.Am ip iy * D.Am iq iy * D.Ap iy ip ^ 2 - 2 *
      D.C ip ip * D.C iy iy * D.Am iq iy * D.Ap iy ip) / 2 + ci D.ν ^ 2 * rs D.ν l (-1) *
      rs D.ν l 1 * (2 * D.Am iq ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iy + D.Am iq iq *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iy + 2 * D.Am iy ip * D.Am iy iy * D.Ap ip ip * D.Ap iq iy +
      D.Am iy iq * D.Am iy iy * D.Ap iq ip * D.Ap iq iy + 2 * D.C iq ip * D.C iq iy * D.Am iy iq *
      D.Ap iy iy + 2 * D.C iq ip * D.C iy iq * D.Am iy iy * D.Ap iq iy + 2 * D.C iq iq * D.C iq iy *
      D.Am iy ip * D.Ap iy iy + 2 * D.C iq iq * D.C iy ip * D.Am iy iy * D.Ap iq iy + 2 *
      D.C iq iy * D.C iy ip * D.Am iy iq * D.Ap iq iy + 2 * D.C iq iy * D.C iy iq * D.Am iy ip *
      D.Ap iq iy - 2 * D.Am ip ip * D.Am iy iy * D.Ap iq iy * D.Ap iy ip - 2 * D.Am ip iy *
      D.Am iy ip * D.Ap iq ip * D.Ap iy iy - 2 * D.Am iq ip * D.Am iy iy * D.Ap iq iy * D.Ap iy iq -
      2 * D.Am iq iy * D.Am iy ip * D.Ap iq iq * D.Ap iy iy - 2 * D.C ip ip * D.C iq iy *
      D.Am iy ip * D.Ap iy iy - 2 * D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap iq iy - 2 *
      D.C ip iy * D.C iq ip * D.Am iy ip * D.Ap iy iy - 2 * D.C ip iy * D.C iq iy * D.Am iy ip *
      D.Ap iy ip - 2 * D.C ip iy * D.C iy ip * D.Am iy ip * D.Ap iq iy - 2 * D.C ip iy * D.C iy ip *
      D.Am iy iy * D.Ap iq ip - 2 * D.C iq ip * D.C iy ip * D.Am iy iy * D.Ap ip iy - 2 *
      D.C iq iy * D.C iy ip * D.Am ip ip * D.Ap iy iy - 2 * D.C iq iy * D.C iy ip * D.Am iy ip *
      D.Ap ip iy - 2 * D.C iq iy * D.C iy ip * D.Am iy iy * D.Ap iq iq - 2 * D.C iq iy * D.C iy iq *
      D.Am iq ip * D.Ap iy iy - 2 * D.C iq iy ^ 2 * D.Am iy ip * D.Ap iy iq - 2 * D.C iy ip *
      D.C iy iq * D.Am iq iy * D.Ap iq iy - 2 * D.C iy ip ^ 2 * D.Am ip iy * D.Ap iq iy) / 8 +
      ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 3 * (D.Am iq iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iq +
      D.Am iq iy * D.Am iy iq * D.Ap iq iy * D.Ap iy ip - D.Am ip iy * D.Am iy ip * D.Ap iq iy *
      D.Ap iy ip - D.Am iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip) / 4 + ci D.ν ^ 2 *
      rs D.ν l (-1) ^ 2 * (D.Am ip iq * D.Am iq ip * D.Ap iq iy * D.Ap iy ip + 2 * D.Am iq ip *
      D.Am iq iq * D.Ap iq iy * D.Ap iy iq + 2 * D.Am iq ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iy +
      2 * D.Am iy ip * D.Am iy iq * D.Ap iq iy ^ 2 + 2 * D.C ip ip * D.C ip iy * D.Am iy ip *
      D.Ap iq ip + 2 * D.C ip ip * D.C iq ip * D.Am iy ip * D.Ap ip iy + 2 * D.C ip ip * D.C iq iy *
      D.Am iy ip * D.Ap iq iq + 2 * D.C ip ip * D.C iy ip * D.Am ip ip * D.Ap iq iy + 2 *
      D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap iq iy + 2 * D.C ip ip ^ 2 * D.Am iy ip *
      D.Ap iq iy + 2 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Ap iq iy + 2 * D.C ip iy * D.C iy iq *
      D.Am iq ip * D.Ap iq ip + 2 * D.C iq ip * D.C iy iq * D.Am ip ip * D.Ap iq iy + 2 *
      D.C iq ip * D.C iy iq * D.Am iq ip * D.Ap ip iy + 2 * D.C iq ip * D.C iy iy * D.Am iy iq *
      D.Ap iq iy + 2 * D.C iq iq * D.C iy iy * D.Am iy ip * D.Ap iq iy + 2 * D.C iq iy * D.C iy iq *
      D.Am iq ip * D.Ap iq iq - D.Am ip iq * D.Am iy ip * D.Ap iq ip * D.Ap iq iy - D.Am ip iy *
      D.Am iy ip * D.Ap iq iy * D.Ap iy ip - 2 * D.Am iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy -
      2 * D.Am iq iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iq - 2 * D.Am iy ip ^ 2 * D.Ap ip iy *
      D.Ap iq iy - 2 * D.C ip ip * D.C iq ip * D.Am iy iq * D.Ap iq iy - 2 * D.C ip ip * D.C iq iq *
      D.Am iy ip * D.Ap iq iy - 2 * D.C ip ip * D.C iy iy * D.Am iy ip * D.Ap iq iy - 2 *
      D.C ip iq * D.C iq ip * D.Am iy ip * D.Ap iq iy - 2 * D.C ip iy * D.C iy ip * D.Am iy ip *
      D.Ap iq iy - 2 * D.C ip iy * D.C iy iy * D.Am iy ip * D.Ap iq ip - 2 * D.C iq ip * D.C iy iq *
      D.Am iq iq * D.Ap iq iy - 2 * D.C iq ip * D.C iy iy * D.Am iy ip * D.Ap ip iy - 2 *
      D.C iq iy * D.C iy iq * D.Am iy ip * D.Ap iq iy - 2 * D.C iq iy * D.C iy iy * D.Am iy ip *
      D.Ap iq iq - 2 * D.C iy ip * D.C iy iy * D.Am ip ip * D.Ap iq iy - 2 * D.C iy iq * D.C iy iy *
      D.Am iq ip * D.Ap iq iy) / 8 - ci D.ν ^ 2 * rs D.ν l (-3) * rs D.ν l (-1) * (D.Am ip ip *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iy + D.Am iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iy +
      D.Am iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iq ip + D.Am iy ip * D.Am iy iy * D.Ap iq iq *
      D.Ap iq iy) / 4 + ci D.ν ^ 2 * rs D.ν l (-3) ^ 2 * (D.Am iq ip * D.Am iy iq * D.Ap ip iy *
      D.Ap iq ip + D.Am iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy) / 4 + ci D.ν ^ 2 *
      rs D.ν l 1 * rs D.ν l 3 * (2 * D.Am iq ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip +
      D.Am iq iq * D.Am iy iy * D.Ap iq iy * D.Ap iy ip + 2 * D.Am iq iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy iy + D.Am iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iy + 2 * D.C ip iy * D.C iq iy *
      D.Am iy ip * D.Ap iy ip + 2 * D.C ip iy * D.C iy ip * D.Am iq ip * D.Ap iy iy + 2 *
      D.C iq ip * D.C iq iy * D.Am iy iy * D.Ap iy iq + 2 * D.C iq ip * D.C iy iq * D.Am iq iy *
      D.Ap iy iy + 2 * D.C iq iq * D.C iq iy * D.Am iy iy * D.Ap iy ip + 2 * D.C iq iq * D.C iy ip *
      D.Am iq iy * D.Ap iy iy + D.C iq iy * D.C iy ip * D.Am iq iq * D.Ap iy iy + 2 * D.C iq iy *
      D.C iy ip * D.Am iq iy * D.Ap iy iq + 2 * D.C iq iy * D.C iy ip * D.Am iy iy * D.Ap ip ip +
      2 * D.C iq iy * D.C iy iq * D.Am iq iy * D.Ap iy ip + D.C iq iy * D.C iy iq * D.Am iy iy *
      D.Ap iq ip + D.C iq iy ^ 2 * D.Am iy iq * D.Ap iy ip + D.C iy ip * D.C iy iq * D.Am iq iy *
      D.Ap iq iy + 2 * D.C iy ip ^ 2 * D.Am iq iy * D.Ap ip iy - 2 * D.Am ip ip * D.Am iq iy *
      D.Ap iy ip * D.Ap iy iy - 2 * D.Am ip iy * D.Am iy iy * D.Ap iq ip * D.Ap iy ip - 2 *
      D.Am iq ip * D.Am iq iy * D.Ap iy iq * D.Ap iy iy - 2 * D.Am iq iy * D.Am iy iy * D.Ap iq iq *
      D.Ap iy ip - 2 * D.C ip ip * D.C iq iy * D.Am iy iy * D.Ap iy ip - 2 * D.C ip ip * D.C iy ip *
      D.Am iq iy * D.Ap iy iy - 2 * D.C ip iy * D.C iq ip * D.Am iy iy * D.Ap iy ip - 2 *
      D.C ip iy * D.C iy ip * D.Am iq iy * D.Ap iy ip - 2 * D.C iq ip * D.C iy ip * D.Am ip iy *
      D.Ap iy iy - 2 * D.C iq iy * D.C iy ip * D.Am ip iy * D.Ap iy ip) / 8 + ci D.ν ^ 2 *
      rs D.ν l 1 ^ 2 * (2 * D.Am ip iy * D.Am iq ip * D.Ap iq ip * D.Ap iy iq + 2 * D.Am iq ip *
      D.Am iq iy * D.Ap iq iq * D.Ap iy iq + 2 * D.C ip ip * D.C ip iy * D.C iq ip * D.C iy ip + 2 *
      D.C ip ip * D.C iq iy * D.Am ip ip * D.Ap iy ip + 2 * D.C ip ip * D.C iq iy * D.Am iq ip *
      D.Ap iy iq + 2 * D.C ip ip * D.C iy ip * D.Am ip iy * D.Ap iq ip + 2 * D.C ip ip * D.C iy ip *
      D.Am iq iy * D.Ap iq iq + 2 * D.C ip ip ^ 2 * D.C iq iy * D.C iy ip + 2 * D.C ip iq *
      D.C iq iy * D.Am iq ip * D.Ap iy ip + 2 * D.C ip iy * D.C iq ip * D.Am iq ip * D.Ap iy iq +
      2 * D.C iq ip * D.C iq iy * D.Am ip ip * D.Ap iy iq + 2 * D.C iq ip * D.C iq iy * D.C iy iq *
      D.C iy iy + 2 * D.C iq iq * D.C iq iy * D.C iy ip * D.C iy iy + 2 * D.C iq iy * D.C iy ip *
      D.Am iq ip * D.Ap ip iq + 2 * D.C iq iy * D.C iy ip * D.Am iy ip * D.Ap ip iy + D.C iq iy *
      D.C iy ip * D.Am iy iq * D.Ap iq iy + 2 * D.C iq iy * D.C iy iy * D.Am iy ip * D.Ap ip ip +
      D.C iq iy * D.C iy iy * D.Am iy iq * D.Ap iq ip + 2 * D.C iq iy ^ 2 * D.C iy ip * D.C iy iq +
      2 * D.C iy ip * D.C iy iy * D.Am iq ip * D.Ap ip iy + D.C iy ip * D.C iy iy * D.Am iq iq *
      D.Ap iq iy - D.Am iq ip * D.Am iq iq * D.Ap iq iy * D.Ap iy iq - 2 * D.Am iq ip ^ 2 *
      D.Ap ip iy * D.Ap iy iq - 2 * D.C ip ip * D.C iq ip * D.C iq iy * D.C iy iq - 2 * D.C ip ip *
      D.C iq iq * D.C iq iy * D.C iy ip - 2 * D.C ip ip * D.C iq iy * D.Am iy ip * D.Ap ip ip -
      D.C ip ip * D.C iq iy * D.Am iy iq * D.Ap iq ip - 2 * D.C ip ip * D.C iq iy * D.C iy ip *
      D.C iy iy - 2 * D.C ip ip * D.C iy ip * D.Am iq ip * D.Ap ip iy - D.C ip ip * D.C iy ip *
      D.Am iq iq * D.Ap iq iy - 2 * D.C ip iq * D.C iq ip * D.C iq iy * D.C iy ip - 2 * D.C ip iy *
      D.C iq ip * D.C iy ip * D.C iy iy - 2 * D.C ip iy * D.C iq iy * D.C iy ip ^ 2 - 2 *
      D.C iq ip * D.C iq iy * D.Am iq iq * D.Ap iy iq - D.C iq iy * D.C iy ip * D.Am ip iq *
      D.Ap iq ip - 2 * D.C iq iy * D.C iy ip * D.Am ip iy * D.Ap iy ip - 2 * D.C iq iy * D.C iy ip *
      D.Am iq iy * D.Ap iy iq - 2 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iq iq - 2 *
      D.C iq iy * D.C iy iy * D.Am ip ip * D.Ap iy ip - 2 * D.C iq iy * D.C iy iy * D.Am iq ip *
      D.Ap iy iq - 2 * D.C iy ip * D.C iy iy * D.Am ip iy * D.Ap iq ip - 2 * D.C iy ip * D.C iy iy *
      D.Am iq iy * D.Ap iq iq) / 8 + ci D.ν ^ 2 * rs D.ν l 3 * rs D.ν l 5 * (2 * D.Am ip iy *
      D.Am iq ip * D.Ap iy ip * D.Ap iy iy + D.Am iq iq * D.Am iq iy * D.Ap iy ip * D.Ap iy iy + 2 *
      D.Am iq iy * D.Am iy iy * D.Ap ip ip * D.Ap iy ip + D.Am iq iy * D.Am iy iy * D.Ap iq ip *
      D.Ap iy iq) / 8 + ci D.ν ^ 2 * rs D.ν l 3 ^ 2 * (6 * D.Am iq ip * D.Am iq iy * D.Ap ip iq *
      D.Ap iy ip + 3 * D.Am iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip + 2 * D.Am iq iy *
      D.Am iy iq * D.Ap iq iy * D.Ap iy ip + 6 * D.Am iq iy ^ 2 * D.Ap iy ip * D.Ap iy iq + 6 *
      D.C ip ip * D.C iq ip * D.Am ip iy * D.Ap iy ip + 6 * D.C ip ip ^ 2 * D.Am iq iy *
      D.Ap iy ip + 6 * D.C ip iy * D.C iy ip * D.Am iq iy * D.Ap iy ip + 6 * D.C ip iy * D.C iy iy *
      D.Am iq ip * D.Ap iy ip + 6 * D.C iq ip * D.C iy iy * D.Am iq iy * D.Ap iy iq + 6 *
      D.C iq iq * D.C iy iy * D.Am iq iy * D.Ap iy ip + 3 * D.C iq iy * D.C iy iq * D.Am iq iy *
      D.Ap iy ip + 3 * D.C iq iy * D.C iy iy * D.Am iq iq * D.Ap iy ip + 6 * D.C iy ip * D.C iy iy *
      D.Am iq iy * D.Ap ip ip + 3 * D.C iy iq * D.C iy iy * D.Am iq iy * D.Ap iq ip - 3 *
      D.Am ip iq * D.Am iq iy * D.Ap iq ip * D.Ap iy ip - 6 * D.Am ip iy * D.Am iq iy *
      D.Ap iy ip ^ 2 - 6 * D.Am iq ip * D.Am iq iy * D.Ap iq iq * D.Ap iy iq - 6 * D.C ip ip *
      D.C ip iy * D.Am iq ip * D.Ap iy ip - 6 * D.C ip ip * D.C iq ip * D.Am iq iy * D.Ap iy iq -
      6 * D.C ip ip * D.C iq iq * D.Am iq iy * D.Ap iy ip - 3 * D.C ip ip * D.C iq iy * D.Am iq iq *
      D.Ap iy ip - 6 * D.C ip ip * D.C iy ip * D.Am iq iy * D.Ap ip ip - 3 * D.C ip ip * D.C iy iq *
      D.Am iq iy * D.Ap iq ip - 6 * D.C ip ip * D.C iy iy * D.Am iq iy * D.Ap iy ip - 6 *
      D.C ip iq * D.C iq ip * D.Am iq iy * D.Ap iy ip - 6 * D.C iq ip * D.C iy iy * D.Am ip iy *
      D.Ap iy ip) / 24 + ci D.ν ^ 3 * rs D.ν l (-1) * (4 * D.Am ip ip * D.Am iq ip * D.Ap iq iy *
      D.Ap iy iq + 2 * D.Am ip ip ^ 2 * D.Ap iq iy * D.Ap iy ip + D.Am ip iq * D.Am iq ip *
      D.Ap iq iy * D.Ap iy ip + 2 * D.Am ip iy * D.Am iy ip * D.Ap ip ip * D.Ap iq ip + 2 *
      D.Am ip iy * D.Am iy ip * D.Ap iq ip * D.Ap iq iq + 8 * D.Am iq ip * D.Am iy ip * D.Ap ip iq *
      D.Ap iq iy + 4 * D.Am iq ip * D.Am iy ip * D.Ap ip iy * D.Ap iq iq + 4 * D.Am iq ip *
      D.Am iy iq * D.Ap ip ip * D.Ap iq iy + 2 * D.Am iq iq * D.Am iy iq * D.Ap iq ip * D.Ap iq iy +
      4 * D.Am iq iy * D.Am iy ip * D.Ap ip iq * D.Ap iq ip + 4 * D.Am iq iy * D.Am iy ip *
      D.Ap iq iq ^ 2 + 4 * D.C ip ip * D.C ip iy * D.Am iy ip * D.Ap iq ip + 8 * D.C ip ip *
      D.C iq ip * D.Am iy ip * D.Ap ip iy + 4 * D.C ip ip * D.C iq iy * D.Am iy ip * D.Ap iq iq +
      4 * D.C ip ip * D.C iy ip * D.Am ip ip * D.Ap iq iy + 4 * D.C ip ip * D.C iy iq * D.Am iq ip *
      D.Ap iq iy + 4 * D.C ip ip ^ 2 * D.Am iy ip * D.Ap iq iy + 4 * D.C ip iy * D.C iq ip *
      D.Am iy ip * D.Ap ip ip + 4 * D.C ip iy * D.C iq ip * D.Am iy ip * D.Ap iq iq + 4 *
      D.C ip iy * D.C iy ip * D.Am ip ip * D.Ap iq ip + 8 * D.C iq ip * D.C iq iq * D.Am iy iq *
      D.Ap iq iy + 4 * D.C iq ip * D.C iq iy * D.Am iy ip * D.Ap ip iq + 4 * D.C iq ip * D.C iy ip *
      D.Am ip ip * D.Ap ip iy + 4 * D.C iq ip * D.C iy iq * D.Am ip ip * D.Ap iq iy + 4 *
      D.C iq ip * D.C iy iq * D.Am iq ip * D.Ap ip iy + 4 * D.C iq iq ^ 2 * D.Am iy ip *
      D.Ap iq iy + 4 * D.C iq iy * D.C iy ip * D.Am ip ip * D.Ap iq iq + 4 * D.C iq iy * D.C iy iq *
      D.Am iq ip * D.Ap iq iq - 4 * D.Am ip ip * D.Am iy iq * D.Ap iq ip * D.Ap iq iy - 6 *
      D.Am ip iq * D.Am iy ip * D.Ap iq ip * D.Ap iq iy - 8 * D.Am iq ip * D.Am iy ip * D.Ap ip ip *
      D.Ap ip iy - 8 * D.Am iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy - 3 * D.Am iq iq *
      D.Am iy ip * D.Ap ip iy * D.Ap iq ip - 2 * D.Am iq iq * D.Am iy ip * D.Ap iq iq * D.Ap iq iy -
      8 * D.C ip ip * D.C iq ip * D.Am iy iq * D.Ap iq iy - 8 * D.C ip ip * D.C iq iq * D.Am iy ip *
      D.Ap iq iy - 8 * D.C ip iq * D.C iq ip * D.Am iy ip * D.Ap iq iy - 4 * D.C ip iy * D.C iq ip *
      D.Am iy iq * D.Ap iq ip - 4 * D.C ip iy * D.C iq iq * D.Am iy ip * D.Ap iq ip - 8 *
      D.C iq ip * D.C iq iq * D.Am iy ip * D.Ap ip iy - 4 * D.C iq ip * D.C iq iy * D.Am iy iq *
      D.Ap iq iq - 4 * D.C iq ip * D.C iy ip * D.Am ip iq * D.Ap iq iy - 4 * D.C iq ip * D.C iy iq *
      D.Am iq iq * D.Ap iq iy - 4 * D.C iq ip ^ 2 * D.Am iy iq * D.Ap ip iy - 4 * D.C iq iq *
      D.C iq iy * D.Am iy ip * D.Ap iq iq - 4 * D.C iq iq * D.C iy ip * D.Am ip ip * D.Ap iq iy -
      4 * D.C iq iq * D.C iy iq * D.Am iq ip * D.Ap iq iy) / 32 + ci D.ν ^ 3 * rs D.ν l (-3) *
      (D.Am ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iq ip + D.Am ip ip * D.Am iy ip * D.Ap iq iq *
      D.Ap iq iy + D.Am iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy) / 8 + ci D.ν ^ 3 *
      rs D.ν l 1 * (4 * D.Am ip ip * D.Am ip iy * D.Ap iq ip * D.Ap iy ip + 4 * D.Am ip ip *
      D.Am iq iy * D.Ap iq iq * D.Ap iy ip + 4 * D.Am iq ip * D.Am iq iy * D.Ap iq iq * D.Ap iy iq +
      4 * D.Am iq ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iy + 2 * D.Am iq ip * D.Am iy iq *
      D.Ap ip iy * D.Ap iq ip + 2 * D.Am iq iq * D.Am iy ip * D.Ap ip ip * D.Ap iq iy + D.Am iq iq *
      D.Am iy iq * D.Ap iq ip * D.Ap iq iy + 8 * D.C ip ip * D.C ip iy * D.C iq ip * D.C iy ip + 4 *
      D.C ip ip * D.C iq iy * D.Am ip ip * D.Ap iy ip + 4 * D.C ip ip * D.C iq iy * D.Am iq ip *
      D.Ap iy iq + 4 * D.C ip ip * D.C iy ip * D.Am ip iy * D.Ap iq ip + 4 * D.C ip ip * D.C iy ip *
      D.Am iq iy * D.Ap iq iq + 4 * D.C ip ip ^ 2 * D.C iq iy * D.C iy ip + 2 * D.C ip iq *
      D.C iq iy * D.Am iy ip * D.Ap iq ip + 2 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Ap iq iy +
      4 * D.C ip iy * D.C iq ip * D.Am ip ip * D.Ap iy ip + 4 * D.C ip iy * D.C iq ip * D.Am iq ip *
      D.Ap iy iq + 4 * D.C ip iy * D.C iy ip * D.Am iq ip * D.Ap iq iq + 8 * D.C iq ip * D.C iq iq *
      D.C iq iy * D.C iy iq + 4 * D.C iq ip * D.C iq iy * D.Am ip ip * D.Ap iy iq + 4 * D.C iq ip *
      D.C iq iy * D.Am iy ip * D.Ap ip iq + 2 * D.C iq ip * D.C iq iy * D.Am iy iq * D.Ap ip ip +
      2 * D.C iq ip * D.C iq iy * D.Am iy iq * D.Ap iq iq + 4 * D.C iq ip * D.C iy ip * D.Am ip iy *
      D.Ap ip ip + 4 * D.C iq ip * D.C iy ip * D.Am ip iy * D.Ap iq iq + 2 * D.C iq ip * D.C iy ip *
      D.Am iq iq * D.Ap ip iy + 4 * D.C iq ip * D.C iy ip * D.Am iq iy * D.Ap ip iq + 4 *
      D.C iq ip * D.C iy iq * D.Am iq ip * D.Ap ip iy + 2 * D.C iq ip * D.C iy iq * D.Am iq iq *
      D.Ap iq iy + 4 * D.C iq iq * D.C iq iy * D.Am iy ip * D.Ap ip ip + 3 * D.C iq iq * D.C iq iy *
      D.Am iy iq * D.Ap iq ip + 4 * D.C iq iq * D.C iy ip * D.Am iq ip * D.Ap ip iy + 3 *
      D.C iq iq * D.C iy ip * D.Am iq iq * D.Ap iq iy + 4 * D.C iq iq ^ 2 * D.C iq iy * D.C iy ip +
      8 * D.C iq iy * D.C iy ip * D.Am iq ip * D.Ap ip iq + 4 * D.C iq iy * D.C iy iq * D.Am iq ip *
      D.Ap ip ip + 2 * D.C iq iy * D.C iy iq * D.Am iq iq * D.Ap iq ip - 4 * D.Am ip ip *
      D.Am iq ip * D.Ap ip iy * D.Ap iy ip - 2 * D.Am ip ip * D.Am iq iq * D.Ap iq iy * D.Ap iy ip -
      4 * D.Am ip iy * D.Am iy ip * D.Ap ip ip * D.Ap iq ip - 2 * D.Am ip iy * D.Am iy iq *
      D.Ap iq ip ^ 2 - 3 * D.Am iq ip * D.Am iq iq * D.Ap iq iy * D.Ap iy iq - 8 * D.Am iq ip ^ 2 *
      D.Ap ip iy * D.Ap iy iq - 4 * D.Am iq iy * D.Am iy ip * D.Ap ip ip * D.Ap iq iq - 2 *
      D.Am iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iq iq - 8 * D.C ip ip * D.C iq ip * D.C iq iy *
      D.C iy iq - 8 * D.C ip ip * D.C iq iq * D.C iq iy * D.C iy ip - 4 * D.C ip ip * D.C iq iy *
      D.Am iy ip * D.Ap ip ip - 3 * D.C ip ip * D.C iq iy * D.Am iy iq * D.Ap iq ip - 4 *
      D.C ip ip * D.C iy ip * D.Am iq ip * D.Ap ip iy - 3 * D.C ip ip * D.C iy ip * D.Am iq iq *
      D.Ap iq iy - 8 * D.C ip iq * D.C iq ip * D.C iq iy * D.C iy ip - 4 * D.C ip iy * D.C iq ip *
      D.Am iy ip * D.Ap ip ip - 2 * D.C ip iy * D.C iq ip * D.Am iy iq * D.Ap iq ip - 8 *
      D.C ip iy * D.C iq ip * D.C iq iq * D.C iy ip - 4 * D.C ip iy * D.C iq ip ^ 2 * D.C iy iq -
      8 * D.C ip iy * D.C iy ip * D.Am iq ip * D.Ap ip ip - 3 * D.C ip iy * D.C iy ip * D.Am iq iq *
      D.Ap iq ip - 4 * D.C iq ip * D.C iq iy * D.Am ip iq * D.Ap iy ip - 4 * D.C iq ip * D.C iq iy *
      D.Am iq iq * D.Ap iy iq - 4 * D.C iq ip * D.C iy ip * D.Am ip ip * D.Ap ip iy - 2 *
      D.C iq ip * D.C iy ip * D.Am ip iq * D.Ap iq iy - 4 * D.C iq ip * D.C iy iq * D.Am ip iy *
      D.Ap iq ip - 4 * D.C iq ip * D.C iy iq * D.Am iq iy * D.Ap iq iq - 4 * D.C iq iq * D.C iq iy *
      D.Am ip ip * D.Ap iy ip - 4 * D.C iq iq * D.C iq iy * D.Am iq ip * D.Ap iy iq - 4 *
      D.C iq iq * D.C iy ip * D.Am ip iy * D.Ap iq ip - 4 * D.C iq iq * D.C iy ip * D.Am iq iy *
      D.Ap iq iq - 6 * D.C iq iy * D.C iy ip * D.Am ip iq * D.Ap iq ip - 2 * D.C iq iy * D.C iy ip *
      D.Am iq iq * D.Ap iq iq - 4 * D.C iq iy * D.C iy iq * D.Am ip ip * D.Ap iq ip - 8 *
      D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iq iq) / 32 + ci D.ν ^ 3 * rs D.ν l 3 * (6 *
      D.Am ip ip * D.Am iq ip * D.Ap ip iy * D.Ap iy ip + 4 * D.Am ip iq * D.Am iq ip * D.Ap iq iy *
      D.Ap iy ip + 12 * D.Am ip iy * D.Am iq ip * D.Ap iq iq * D.Ap iy ip + 3 * D.Am iq ip *
      D.Am iq iq * D.Ap ip iy * D.Ap iy ip + 12 * D.Am iq ip * D.Am iq iy * D.Ap ip ip *
      D.Ap iy iq + 24 * D.Am iq ip * D.Am iq iy * D.Ap ip iq * D.Ap iy ip + 6 * D.Am iq iq *
      D.Am iq iy * D.Ap iq ip * D.Ap iy iq + 2 * D.Am iq iq ^ 2 * D.Ap iq iy * D.Ap iy ip + 6 *
      D.Am iq iy * D.Am iy ip * D.Ap ip ip ^ 2 + 3 * D.Am iq iy * D.Am iy ip * D.Ap ip iq *
      D.Ap iq ip + 4 * D.Am iq iy * D.Am iy iq * D.Ap ip ip * D.Ap iq ip + 2 * D.Am iq iy *
      D.Am iy iq * D.Ap iq ip * D.Ap iq iq + 24 * D.C ip ip * D.C iq ip * D.Am ip iy * D.Ap iy ip +
      12 * D.C ip ip ^ 2 * D.Am iq iy * D.Ap iy ip + 6 * D.C ip iq * D.C iq iy * D.Am iq ip *
      D.Ap iy ip + 6 * D.C ip iq * D.C iy ip * D.Am iq iy * D.Ap iq ip + 12 * D.C ip iy *
      D.C iq ip * D.Am iq ip * D.Ap iy iq + 6 * D.C ip iy * D.C iq ip * D.Am iq iq * D.Ap iy ip +
      12 * D.C ip iy * D.C iq iq * D.Am iq ip * D.Ap iy ip + 12 * D.C ip iy * D.C iy ip *
      D.Am iq ip * D.Ap ip ip + 6 * D.C ip iy * D.C iy iq * D.Am iq ip * D.Ap iq ip + 24 *
      D.C iq ip * D.C iq iq * D.Am iq iy * D.Ap iy iq + 6 * D.C iq ip * D.C iq iy * D.Am iq iq *
      D.Ap iy iq + 12 * D.C iq ip * D.C iy ip * D.Am iq iy * D.Ap ip iq + 6 * D.C iq ip *
      D.C iy iq * D.Am iq iy * D.Ap ip ip + 6 * D.C iq ip * D.C iy iq * D.Am iq iy * D.Ap iq iq +
      9 * D.C iq iq * D.C iq iy * D.Am iq iq * D.Ap iy ip + 12 * D.C iq iq * D.C iy ip *
      D.Am iq iy * D.Ap ip ip + 9 * D.C iq iq * D.C iy iq * D.Am iq iy * D.Ap iq ip + 12 *
      D.C iq iq ^ 2 * D.Am iq iy * D.Ap iy ip + 6 * D.C iq iy * D.C iy ip * D.Am iq iq *
      D.Ap ip ip + 3 * D.C iq iy * D.C iy iq * D.Am iq iq * D.Ap iq ip - 12 * D.Am ip ip *
      D.Am iq iy * D.Ap iq ip * D.Ap iy iq - 18 * D.Am ip iq * D.Am iq iy * D.Ap iq ip *
      D.Ap iy ip - 24 * D.Am ip iy * D.Am iq ip * D.Ap ip ip * D.Ap iy ip - 9 * D.Am ip iy *
      D.Am iq iq * D.Ap iq ip * D.Ap iy ip - 24 * D.Am iq ip * D.Am iq iy * D.Ap iq iq *
      D.Ap iy iq - 6 * D.Am iq iq * D.Am iq iy * D.Ap iq iq * D.Ap iy ip - 12 * D.C ip ip *
      D.C ip iy * D.Am iq ip * D.Ap iy ip - 24 * D.C ip ip * D.C iq ip * D.Am iq iy * D.Ap iy iq -
      24 * D.C ip ip * D.C iq iq * D.Am iq iy * D.Ap iy ip - 9 * D.C ip ip * D.C iq iy *
      D.Am iq iq * D.Ap iy ip - 12 * D.C ip ip * D.C iy ip * D.Am iq iy * D.Ap ip ip - 9 *
      D.C ip ip * D.C iy iq * D.Am iq iy * D.Ap iq ip - 24 * D.C ip iq * D.C iq ip * D.Am iq iy *
      D.Ap iy ip - 12 * D.C ip iy * D.C iq ip * D.Am ip ip * D.Ap iy ip - 24 * D.C iq ip *
      D.C iq iq * D.Am ip iy * D.Ap iy ip - 6 * D.C iq ip * D.C iq iy * D.Am ip iq * D.Ap iy ip -
      12 * D.C iq ip * D.C iy ip * D.Am ip iy * D.Ap ip ip - 6 * D.C iq ip * D.C iy iq *
      D.Am ip iy * D.Ap iq ip - 12 * D.C iq ip ^ 2 * D.Am ip iy * D.Ap iy iq) / 96 + ci D.ν ^ 3 *
      rs D.ν l 5 * (4 * D.Am ip iy * D.Am iq ip * D.Ap ip ip * D.Ap iy ip + 2 * D.Am ip iy *
      D.Am iq ip * D.Ap iq ip * D.Ap iy iq + 2 * D.Am iq iq * D.Am iq iy * D.Ap ip ip * D.Ap iy ip +
      D.Am iq iq * D.Am iq iy * D.Ap iq ip * D.Ap iy iq) / 32 + ci D.ν ^ 4 * (24 * D.Am ip ip *
      D.Am ip iq * D.Ap iq ip ^ 2 + 12 * D.Am ip ip * D.Am iq ip * D.Ap ip ip ^ 2 + 12 *
      D.Am ip ip * D.Am iq iq * D.Ap iq ip * D.Ap iq iq + 34 * D.Am ip iq * D.Am iq ip *
      D.Ap iq ip * D.Ap iq iq + 6 * D.Am iq ip * D.Am iq iq * D.Ap ip ip ^ 2 + 60 * D.Am iq ip *
      D.Am iq iq * D.Ap ip iq * D.Ap iq ip + 18 * D.Am iq ip * D.Am iq iq * D.Ap iq iq ^ 2 + 96 *
      D.Am iq ip ^ 2 * D.Ap ip ip * D.Ap ip iq + 4 * D.Am iq iq ^ 2 * D.Ap ip ip * D.Ap iq ip + 72 *
      D.C ip ip * D.C ip iq * D.C iq ip ^ 2 + 78 * D.C ip ip * D.C iq ip * D.Am ip iq * D.Ap iq ip +
      18 * D.C ip ip * D.C iq ip * D.Am iq iq * D.Ap iq iq + 48 * D.C ip ip * D.C iq iq *
      D.Am ip ip * D.Ap iq ip + 48 * D.C ip ip * D.C iq iq * D.Am iq ip * D.Ap iq iq + 24 *
      D.C ip ip ^ 2 * D.Am iq ip * D.Ap ip ip + 21 * D.C ip ip ^ 2 * D.Am iq iq * D.Ap iq ip + 72 *
      D.C ip ip ^ 2 * D.C iq ip * D.C iq iq + 12 * D.C ip iq * D.C iq ip * D.Am ip ip * D.Ap iq ip +
      84 * D.C ip iq * D.C iq ip * D.Am iq ip * D.Ap iq iq + 18 * D.C ip iq * D.C iq iq *
      D.Am iq ip * D.Ap iq ip + 24 * D.C iq ip * D.C iq iq * D.Am ip ip * D.Ap iq iq + 96 *
      D.C iq ip * D.C iq iq * D.Am iq ip * D.Ap ip iq + 18 * D.C iq ip * D.C iq iq * D.Am iq iq *
      D.Ap ip ip + 24 * D.C iq ip * D.C iq iq ^ 3 + 12 * D.C iq ip ^ 2 * D.Am ip iq * D.Ap ip ip +
      12 * D.C iq ip ^ 2 * D.Am ip iq * D.Ap iq iq + 36 * D.C iq ip ^ 2 * D.Am iq iq * D.Ap ip iq +
      24 * D.C iq iq ^ 2 * D.Am iq ip * D.Ap ip ip + 21 * D.C iq iq ^ 2 * D.Am iq iq * D.Ap iq ip -
      66 * D.Am ip ip * D.Am iq ip * D.Ap ip iq * D.Ap iq ip - 24 * D.Am ip ip * D.Am iq ip *
      D.Ap iq iq ^ 2 - 12 * D.Am ip ip ^ 2 * D.Ap ip ip * D.Ap iq ip - 12 * D.Am ip ip ^ 2 *
      D.Ap iq ip * D.Ap iq iq - 34 * D.Am ip iq * D.Am iq ip * D.Ap ip ip * D.Ap iq ip - 21 *
      D.Am ip iq * D.Am iq iq * D.Ap iq ip ^ 2 - 12 * D.Am iq ip * D.Am iq iq * D.Ap ip ip *
      D.Ap iq iq - 96 * D.Am iq ip ^ 2 * D.Ap ip iq * D.Ap iq iq - 4 * D.Am iq iq ^ 2 * D.Ap iq ip *
      D.Ap iq iq - 18 * D.C ip ip * D.C ip iq * D.Am iq ip * D.Ap iq ip - 24 * D.C ip ip *
      D.C iq ip * D.Am ip ip * D.Ap iq iq - 96 * D.C ip ip * D.C iq ip * D.Am iq ip * D.Ap ip iq -
      18 * D.C ip ip * D.C iq ip * D.Am iq iq * D.Ap ip ip - 72 * D.C ip ip * D.C iq ip *
      D.C iq iq ^ 2 - 48 * D.C ip ip * D.C iq iq * D.Am iq ip * D.Ap ip ip - 42 * D.C ip ip *
      D.C iq iq * D.Am iq iq * D.Ap iq ip - 24 * D.C ip ip ^ 2 * D.Am ip ip * D.Ap iq ip - 24 *
      D.C ip ip ^ 2 * D.Am iq ip * D.Ap iq iq - 24 * D.C ip ip ^ 3 * D.C iq ip - 60 * D.C ip iq *
      D.C iq ip * D.Am iq ip * D.Ap ip ip - 24 * D.C ip iq * D.C iq ip * D.Am iq iq * D.Ap iq ip -
      72 * D.C ip iq * D.C iq ip ^ 2 * D.C iq iq - 78 * D.C iq ip * D.C iq iq * D.Am ip iq *
      D.Ap iq ip - 18 * D.C iq ip * D.C iq iq * D.Am iq iq * D.Ap iq iq - 48 * D.C iq ip ^ 2 *
      D.Am ip ip * D.Ap ip iq - 24 * D.C iq iq ^ 2 * D.Am ip ip * D.Ap iq ip - 24 * D.C iq iq ^ 2 *
      D.Am iq ip * D.Ap iq iq) / 384] ![ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 *
      (D.Am iq iy * D.Am iy iq * D.Ap iy ip * D.Ap iy iy + D.Am iy ip * D.Am iy iy * D.Ap iq iy *
      D.Ap iy iq) / 2 + ci D.ν * rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (2 * D.Am ip ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy ip + D.Am ip iq * D.Am iq ip * D.Ap iy ip * D.Ap iy iy + D.Am ip iy *
      D.Am iy ip * D.Ap iq ip * D.Ap iy iq + 2 * D.Am iq ip * D.Am iq iq * D.Ap iy iq * D.Ap iy iy +
      2 * D.Am iq iy * D.Am iy ip * D.Ap iq iq * D.Ap iy iq + D.Am iy ip * D.Am iy iq * D.Ap iq iy *
      D.Ap iy iy + 2 * D.Am iy ip * D.Am iy iy * D.Ap ip ip * D.Ap iy iy + 2 * D.Am iy ip ^ 2 *
      D.Ap ip iy * D.Ap iy iy + D.Am iy iq * D.Am iy iy * D.Ap iq ip * D.Ap iy iy + 2 * D.C ip ip *
      D.C ip iy * D.Am iy ip * D.Ap iy ip + 2 * D.C ip ip * D.C iy ip * D.Am ip ip * D.Ap iy iy +
      2 * D.C ip iq * D.C iq iy * D.Am iy ip * D.Ap iy ip + 2 * D.C ip iq * D.C iy ip * D.Am iq ip *
      D.Ap iy iy + 2 * D.C ip iy * D.C iq ip * D.Am iy ip * D.Ap iy iq + 2 * D.C ip iy * D.C iy ip *
      D.Am iy ip * D.Ap ip ip + 2 * D.C ip iy * D.C iy iq * D.Am iq ip * D.Ap iy ip + 2 *
      D.C iq ip * D.C iy iq * D.Am ip ip * D.Ap iy iy + 2 * D.C iq ip * D.C iy iq * D.Am iy iy *
      D.Ap iy iy + 2 * D.C iq ip * D.C iy iy * D.Am iy iq * D.Ap iy iy + 2 * D.C iq iy * D.C iy ip *
      D.Am ip ip * D.Ap iy iq + 2 * D.C iq iy * D.C iy ip * D.Am iy iq * D.Ap iy iy + 2 *
      D.C iq iy * D.C iy iq * D.Am iy ip * D.Ap iy iy + 2 * D.C iy ip * D.C iy iq * D.Am iy iy *
      D.Ap iq iy + 2 * D.C iy ip ^ 2 * D.Am ip ip * D.Ap ip iy + 2 * D.C iy iq * D.C iy iy *
      D.Am iy ip * D.Ap iq iy - 2 * D.Am ip ip * D.Am iy iy * D.Ap iy ip * D.Ap iy iy - D.Am ip iq *
      D.Am iy ip * D.Ap iq ip * D.Ap iy iy - 2 * D.Am ip iy * D.Am iy ip * D.Ap iy ip * D.Ap iy iy -
      2 * D.Am iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iy iy - 2 * D.Am iq iq * D.Am iy ip *
      D.Ap iq iy * D.Ap iy iq - D.Am iy ip * D.Am iy iq * D.Ap ip iy * D.Ap iq ip - 2 *
      D.Am iy ip ^ 2 * D.Ap ip ip * D.Ap ip iy - 2 * D.C ip ip * D.C iq ip * D.Am iy iq *
      D.Ap iy iy - 2 * D.C ip ip * D.C iy iq * D.Am iy ip * D.Ap iq iy - 2 * D.C ip iq * D.C iq ip *
      D.Am iy ip * D.Ap iy iy - 2 * D.C ip iq * D.C iy ip * D.Am iy ip * D.Ap iq iy - 2 *
      D.C ip iy * D.C iy ip * D.Am iy iy * D.Ap iy ip - 2 * D.C ip iy * D.C iy iy * D.Am iy ip *
      D.Ap iy ip - 2 * D.C iq ip * D.C iq iy * D.Am iy iq * D.Ap iy iq - 2 * D.C iq ip * D.C iy ip *
      D.Am iy iq * D.Ap ip iy - 2 * D.C iq ip * D.C iy iq * D.Am iq iq * D.Ap iy iy - 2 *
      D.C iq ip * D.C iy iq * D.Am iy ip * D.Ap ip iy - 2 * D.C iq iy * D.C iy iq * D.Am iy ip *
      D.Ap iq iq - 2 * D.C iy ip * D.C iy iy * D.Am ip ip * D.Ap iy iy - 2 * D.C iy ip ^ 2 *
      D.Am ip iy * D.Ap iy iy - 2 * D.C iy iq ^ 2 * D.Am iq ip * D.Ap iq iy) / 4 + ci D.ν *
      rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.Am ip iq * D.Am iq ip * D.Ap iy ip * D.Ap iy iy + 2 *
      D.Am iq ip * D.Am iq iq * D.Ap iy iq * D.Ap iy iy + 2 * D.Am iy ip * D.Am iy iq * D.Ap iq iy *
      D.Ap iy iy + 2 * D.C ip ip * D.C ip iy * D.Am iy ip * D.Ap iy ip + 2 * D.C ip ip * D.C iy ip *
      D.Am ip ip * D.Ap iy iy + 2 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Ap iy iy + 2 *
      D.C ip iy * D.C iy iq * D.Am iq ip * D.Ap iy ip + 2 * D.C iq ip * D.C iy iq * D.Am ip ip *
      D.Ap iy iy + 2 * D.C iq ip * D.C iy iy * D.Am iy iq * D.Ap iy iy + 2 * D.C iy iq * D.C iy iy *
      D.Am iy ip * D.Ap iq iy - D.Am ip iq * D.Am iy ip * D.Ap iq ip * D.Ap iy iy - D.Am ip iy *
      D.Am iy ip * D.Ap iy ip * D.Ap iy iy - 2 * D.Am iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iy iy -
      2 * D.Am iq iy * D.Am iy ip * D.Ap iy iq * D.Ap iy iy - 2 * D.C ip ip * D.C iq ip *
      D.Am iy iq * D.Ap iy iy - 2 * D.C ip ip * D.C iy iq * D.Am iy ip * D.Ap iq iy - 2 *
      D.C ip iq * D.C iq ip * D.Am iy ip * D.Ap iy iy - 2 * D.C ip iy * D.C iy ip * D.Am iy ip *
      D.Ap iy iy - 2 * D.C ip iy * D.C iy iy * D.Am iy ip * D.Ap iy ip - 2 * D.C iq ip * D.C iy iq *
      D.Am iq iq * D.Ap iy iy - 2 * D.C iy ip * D.C iy iy * D.Am ip ip * D.Ap iy iy - 2 *
      D.C iy iq ^ 2 * D.Am iq ip * D.Ap iq iy) / 4 - ci D.ν * rs D.ν l (-3) * rs D.ν l (-1) *
      rs D.ν l 1 * (D.Am ip ip * D.Am iy ip * D.Ap iy iy ^ 2 + D.Am iy ip * D.Am iy iy *
      D.Ap ip iy * D.Ap iy ip) / 2 + ci D.ν * rs D.ν l (-3) * rs D.ν l 1 ^ 2 * (D.Am ip ip *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iq + D.Am iq ip * D.Am iy iq * D.Ap ip iy *
      D.Ap iy ip) / 2 + ci D.ν * rs D.ν l (-3) ^ 2 * rs D.ν l 1 * D.Am iq ip * D.Am iy iq *
      D.Ap ip iy * D.Ap iy ip / 2 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 * rs D.ν l 5 * (2 *
      D.Am ip iy * D.Am iy ip * D.Ap iy ip * D.Ap iy iy + D.Am iq iy * D.Am iy iq * D.Ap iy ip *
      D.Ap iy iy + 2 * D.Am iy iy ^ 2 * D.Ap ip ip * D.Ap iy ip + D.Am iy iy ^ 2 * D.Ap iq ip *
      D.Ap iy iq) / 4 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 ^ 2 * (6 * D.Am iq iy * D.Am iy iy *
      D.Ap iy ip * D.Ap iy iq + 3 * D.Am iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip + 2 *
      D.Am iy iq * D.Am iy iy * D.Ap iq iy * D.Ap iy ip + 6 * D.C ip iy * D.C iy ip * D.Am iy iy *
      D.Ap iy ip + 6 * D.C ip iy * D.C iy iy * D.Am iy ip * D.Ap iy ip + 6 * D.C iq ip * D.C iy iy *
      D.Am iy iy * D.Ap iy iq + 3 * D.C iq iy * D.C iy iq * D.Am iy iy * D.Ap iy ip + 3 *
      D.C iq iy * D.C iy iy * D.Am iy iq * D.Ap iy ip + 6 * D.C iy ip * D.C iy iy * D.Am iy iy *
      D.Ap ip ip + 6 * D.C iy iq * D.C iy iy * D.Am iq iy * D.Ap iy ip + 3 * D.C iy iq * D.C iy iy *
      D.Am iy iy * D.Ap iq ip - 3 * D.Am ip iq * D.Am iy iy * D.Ap iq ip * D.Ap iy ip - 6 *
      D.Am iq ip * D.Am iy iy * D.Ap iq iq * D.Ap iy iq - 6 * D.C ip ip * D.C ip iy * D.Am iy ip *
      D.Ap iy ip - 6 * D.C ip ip * D.C iq ip * D.Am iy iy * D.Ap iy iq - 3 * D.C ip ip * D.C iq iy *
      D.Am iy iq * D.Ap iy ip - 6 * D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap ip ip - 6 *
      D.C ip ip * D.C iy iq * D.Am iq iy * D.Ap iy ip - 3 * D.C ip ip * D.C iy iq * D.Am iy iy *
      D.Ap iq ip - 6 * D.C ip iq * D.C iq ip * D.Am iy iy * D.Ap iy ip) / 12 + ci D.ν *
      rs D.ν l 1 ^ 2 * rs D.ν l 3 * (2 * D.Am ip ip * D.Am ip iy * D.Ap iy ip ^ 2 + 2 * D.Am iy ip *
      D.Am iy iy * D.Ap ip ip * D.Ap iy iy + 2 * D.Am iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip +
      D.Am iy iq * D.Am iy iy * D.Ap iq ip * D.Ap iy iy + D.Am iy iq * D.Am iy iy * D.Ap iq iy *
      D.Ap iy ip + 2 * D.C ip iy * D.C iy ip * D.Am iy ip * D.Ap iy iy + 2 * D.C ip iy * D.C iy iy *
      D.Am iy ip * D.Ap iy ip + 2 * D.C iq ip * D.C iy iq * D.Am iy iy * D.Ap iy iy + 2 *
      D.C iq ip * D.C iy iy * D.Am iy iy * D.Ap iy iq + D.C iq iy * D.C iy ip * D.Am iy iq *
      D.Ap iy iy + 2 * D.C iq iy * D.C iy ip * D.Am iy iy * D.Ap iy iq + 2 * D.C iq iy * D.C iy iq *
      D.Am iy iy * D.Ap iy ip + D.C iq iy * D.C iy iy * D.Am iy iq * D.Ap iy ip + 2 * D.C iy ip *
      D.C iy iq * D.Am iq iy * D.Ap iy iy + D.C iy ip * D.C iy iq * D.Am iy iy * D.Ap iq iy + 2 *
      D.C iy ip * D.C iy iy * D.Am iy iy * D.Ap ip ip + 2 * D.C iy ip ^ 2 * D.Am iy iy *
      D.Ap ip iy + 2 * D.C iy iq * D.C iy iy * D.Am iq iy * D.Ap iy ip + D.C iy iq * D.C iy iy *
      D.Am iy iy * D.Ap iq ip - 2 * D.Am ip ip * D.Am iy iy * D.Ap iy ip * D.Ap iy iy - D.Am ip iq *
      D.Am iy iy * D.Ap iq ip * D.Ap iy ip - 2 * D.Am ip iy * D.Am iy ip * D.Ap ip ip * D.Ap iy ip -
      D.Am ip iy * D.Am iy iq * D.Ap iq ip * D.Ap iy ip - 2 * D.Am ip iy * D.Am iy iy *
      D.Ap iy ip ^ 2 - 2 * D.Am iq ip * D.Am iy iy * D.Ap iq iq * D.Ap iy iq - 2 * D.Am iq iq *
      D.Am iq iy * D.Ap iy ip * D.Ap iy iq - 2 * D.C ip ip * D.C ip iy * D.Am iy ip * D.Ap iy ip -
      2 * D.C ip ip * D.C iq ip * D.Am iy iy * D.Ap iy iq - D.C ip ip * D.C iq iy * D.Am iy iq *
      D.Ap iy ip - 2 * D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap ip ip - 2 * D.C ip ip * D.C iy iq *
      D.Am iq iy * D.Ap iy ip - D.C ip ip * D.C iy iq * D.Am iy iy * D.Ap iq ip - 2 * D.C ip iq *
      D.C iq ip * D.Am iy iy * D.Ap iy ip - 2 * D.C ip iq * D.C iy ip * D.Am iq iy * D.Ap iy ip -
      2 * D.C ip iy * D.C iy ip * D.Am ip ip * D.Ap iy ip - 2 * D.C iq ip * D.C iy ip * D.Am ip iy *
      D.Ap iy iq - 2 * D.C iq ip * D.C iy iq * D.Am ip iy * D.Ap iy ip - D.C iq iy * D.C iy ip *
      D.Am ip iq * D.Ap iy ip - D.C iy ip * D.C iy iq * D.Am ip iy * D.Ap iq ip - 2 *
      D.C iy ip ^ 2 * D.Am ip iy * D.Ap ip ip) / 4 + ci D.ν * rs D.ν l 1 ^ 3 * (2 * D.Am ip ip *
      D.Am iq iy * D.Ap iy ip * D.Ap iy iq + 4 * D.Am ip iy * D.Am iq ip * D.Ap iy ip * D.Ap iy iq +
      2 * D.Am iq ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iq + D.Am iq ip * D.Am iy iq * D.Ap ip iq *
      D.Ap iq ip + 4 * D.C ip ip * D.C ip iq * D.C iq ip * D.C iy ip + 2 * D.C ip ip * D.C iq ip *
      D.Am iq iq * D.Ap iy iq + 2 * D.C ip ip * D.C iy ip * D.Am ip iq * D.Ap iq ip + 4 *
      D.C ip ip * D.C iy ip * D.Am ip iy * D.Ap iy ip + 2 * D.C ip ip * D.C iy iq * D.Am iq ip *
      D.Ap iq iq + 4 * D.C ip ip * D.C iy iy * D.Am ip ip * D.Ap iy ip + 2 * D.C ip ip ^ 2 *
      D.Am iy ip * D.Ap ip ip + D.C ip ip ^ 2 * D.Am iy iq * D.Ap iq ip + 2 * D.C ip ip ^ 2 *
      D.C iq ip * D.C iy iq + 2 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Ap iq iq + 2 * D.C ip iq *
      D.C iy ip * D.Am iq iy * D.Ap iy ip + 4 * D.C ip iq * D.C iy iy * D.Am iq ip * D.Ap iy ip +
      4 * D.C ip iy * D.C iy ip * D.Am ip ip * D.Ap iy ip + 2 * D.C iq ip * D.C iq iq * D.Am iq iq *
      D.Ap iy iq + 2 * D.C iq ip * D.C iy ip * D.Am ip iy * D.Ap iy iq + 2 * D.C iq ip * D.C iy ip *
      D.Am iq iq * D.Ap ip iq + 2 * D.C iq ip * D.C iy iq * D.Am iq ip * D.Ap ip iq + 2 *
      D.C iq ip * D.C iy iq * D.C iy iy ^ 2 + 4 * D.C iq ip * D.C iy iy * D.Am ip ip * D.Ap iy iq +
      2 * D.C iq iq * D.C iy iq * D.Am iq ip * D.Ap iq iq + 4 * D.C iq iy * D.C iy ip * D.C iy iq *
      D.C iy iy + 4 * D.C iy ip * D.C iy iy * D.Am iy ip * D.Ap ip iy + 2 * D.C iy ip * D.C iy iy *
      D.Am iy iq * D.Ap iq iy + 2 * D.C iy ip ^ 2 * D.Am ip iy * D.Ap ip ip + 2 * D.C iy iy ^ 2 *
      D.Am iy ip * D.Ap ip ip + D.C iy iy ^ 2 * D.Am iy iq * D.Ap iq ip - 2 * D.Am ip ip *
      D.Am iq ip * D.Ap ip iq * D.Ap iy ip - 4 * D.Am iq ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iq -
      2 * D.Am iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iq - 2 * D.Am iq iy * D.Am iy ip *
      D.Ap ip ip * D.Ap iy iq - D.Am iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iq - 2 * D.C ip ip *
      D.C ip iq * D.Am iq ip * D.Ap iy ip - 2 * D.C ip ip * D.C iq ip * D.Am ip ip * D.Ap iy iq -
      4 * D.C ip ip * D.C iq ip * D.C iy iq * D.C iy iy - 4 * D.C ip ip * D.C iq iy * D.C iy ip *
      D.C iy iq - 4 * D.C ip ip * D.C iy ip * D.Am iy ip * D.Ap ip iy - 2 * D.C ip ip * D.C iy ip *
      D.Am iy iq * D.Ap iq iy - 4 * D.C ip ip * D.C iy iy * D.Am iy ip * D.Ap ip ip - 2 *
      D.C ip ip * D.C iy iy * D.Am iy iq * D.Ap iq ip - 2 * D.C ip ip ^ 2 * D.Am ip ip *
      D.Ap iy ip - 4 * D.C ip iq * D.C iq ip * D.C iy ip * D.C iy iy - 2 * D.C ip iq * D.C iq iq *
      D.Am iq ip * D.Ap iy ip - 2 * D.C ip iq * D.C iq iy * D.C iy ip ^ 2 - 2 * D.C ip iq *
      D.C iy ip * D.Am iq ip * D.Ap ip ip - 4 * D.C ip iy * D.C iq ip * D.C iy ip * D.C iy iq - 4 *
      D.C ip iy * D.C iy ip * D.Am iy ip * D.Ap ip ip - 2 * D.C ip iy * D.C iy ip * D.Am iy iq *
      D.Ap iq ip - 2 * D.C iq ip * D.C iq iq * D.Am ip ip * D.Ap iy iq - 2 * D.C iq ip * D.C iy ip *
      D.Am ip ip * D.Ap ip iq - 2 * D.C iq ip * D.C iy iq * D.Am iq iy * D.Ap iy iq - 4 *
      D.C iq ip * D.C iy iy * D.Am iq iq * D.Ap iy iq - 2 * D.C iq iy * D.C iy ip * D.Am iq iq *
      D.Ap iy iq - 4 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iy iq - 2 * D.C iy ip * D.C iy iq *
      D.Am iq iy * D.Ap iq iq - 2 * D.C iy ip * D.C iy iy * D.Am ip iq * D.Ap iq ip - 4 *
      D.C iy ip * D.C iy iy * D.Am ip iy * D.Ap iy ip - 2 * D.C iy ip ^ 2 * D.Am ip ip *
      D.Ap ip iy - D.C iy ip ^ 2 * D.Am ip iq * D.Ap iq iy - 4 * D.C iy iq * D.C iy iy *
      D.Am iq ip * D.Ap iq iq - 2 * D.C iy iy ^ 2 * D.Am ip ip * D.Ap iy ip) / 4 + ci D.ν ^ 2 *
      rs D.ν l (-1) * rs D.ν l 1 * (4 * D.Am ip ip * D.Am iq ip * D.Ap iy iq * D.Ap iy iy + 2 *
      D.Am ip ip ^ 2 * D.Ap iy ip * D.Ap iy iy + 2 * D.Am ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy ip + 4 * D.Am iq ip * D.Am iy iq * D.Ap ip ip * D.Ap iy iy + 2 * D.Am iq iq *
      D.Am iy iq * D.Ap iq ip * D.Ap iy iy + 4 * D.Am iq iy * D.Am iy ip * D.Ap ip iq * D.Ap iy ip +
      2 * D.Am iy ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy + 4 * D.Am iy ip ^ 2 * D.Ap ip iq *
      D.Ap iq iy + 4 * D.C ip iy * D.C iy ip * D.Am ip ip * D.Ap iy ip + 4 * D.C iq ip * D.C iq iq *
      D.Am iy iq * D.Ap iy iy + 4 * D.C iq ip * D.C iy iq * D.Am iy iq * D.Ap iq iy + 4 *
      D.C iq iq * D.C iy iq * D.Am iy ip * D.Ap iq iy - 4 * D.Am ip ip * D.Am iy ip * D.Ap ip iy *
      D.Ap iy ip - 4 * D.Am ip ip * D.Am iy iq * D.Ap iq ip * D.Ap iy iy - D.Am ip iq * D.Am iq ip *
      D.Ap iy ip * D.Ap iy iy - 4 * D.Am ip iq * D.Am iy ip * D.Ap iq iy * D.Ap iy ip - 4 *
      D.Am iq ip * D.Am iq iq * D.Ap iy iq * D.Ap iy iy - 4 * D.Am iq ip * D.Am iy iq * D.Ap iq iq *
      D.Ap iy iy - D.Am iy ip * D.Am iy iq * D.Ap ip iy * D.Ap iq ip - 4 * D.Am iy ip ^ 2 *
      D.Ap ip ip * D.Ap ip iy - 4 * D.C ip ip * D.C iq ip * D.Am iy iq * D.Ap iy iy - 4 *
      D.C ip ip * D.C iy iq * D.Am iy ip * D.Ap iq iy - 4 * D.C ip iq * D.C iq iy * D.Am iy ip *
      D.Ap iy ip - 4 * D.C ip iq * D.C iy ip * D.Am iq ip * D.Ap iy iy - 4 * D.C ip iy * D.C iq ip *
      D.Am iy iq * D.Ap iy ip - 4 * D.C ip iy * D.C iy iq * D.Am iq ip * D.Ap iy ip - 4 *
      D.C ip iy * D.C iy iq * D.Am iy ip * D.Ap iq ip - 4 * D.C iq ip * D.C iy ip * D.Am ip iq *
      D.Ap iy iy - 4 * D.C iq ip * D.C iy iq * D.Am iy ip * D.Ap ip iy - 4 * D.C iq iy * D.C iy iq *
      D.Am iy ip * D.Ap iq iq - 4 * D.C iy ip * D.C iy iq * D.Am ip ip * D.Ap iq iy - 4 *
      D.C iy iq ^ 2 * D.Am iq ip * D.Ap iq iy) / 16 + ci D.ν ^ 2 * rs D.ν l (-3) * rs D.ν l 1 *
      (D.Am ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iy ip - D.Am iq ip * D.Am iy iq * D.Ap ip iy *
      D.Ap iy ip) / 4 + ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 3 * (6 * D.Am ip ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy ip + 4 * D.Am ip iq * D.Am iy ip * D.Ap iq iy * D.Ap iy ip + 3 *
      D.Am iq ip * D.Am iy iq * D.Ap ip iy * D.Ap iy ip + 12 * D.Am iq ip * D.Am iy iy *
      D.Ap ip ip * D.Ap iy iq + 2 * D.Am iq iq * D.Am iy iq * D.Ap iq iy * D.Ap iy ip + 6 *
      D.Am iq iq * D.Am iy iy * D.Ap iq ip * D.Ap iy iq + 12 * D.Am iq iy * D.Am iy ip *
      D.Ap ip iq * D.Ap iy ip + 6 * D.Am iq iy * D.Am iy iq * D.Ap iq iq * D.Ap iy ip + 6 *
      D.Am iy ip * D.Am iy iy * D.Ap ip ip ^ 2 + 3 * D.Am iy ip * D.Am iy iy * D.Ap ip iq *
      D.Ap iq ip + 4 * D.Am iy iq * D.Am iy iy * D.Ap ip ip * D.Ap iq ip + 2 * D.Am iy iq *
      D.Am iy iy * D.Ap iq ip * D.Ap iq iq + 6 * D.C ip iq * D.C iq iy * D.Am iy ip * D.Ap iy ip +
      6 * D.C ip iq * D.C iy ip * D.Am iy iy * D.Ap iq ip + 12 * D.C ip iy * D.C iq ip *
      D.Am iy ip * D.Ap iy iq + 6 * D.C ip iy * D.C iq ip * D.Am iy iq * D.Ap iy ip + 12 *
      D.C ip iy * D.C iy ip * D.Am iy ip * D.Ap ip ip + 12 * D.C ip iy * D.C iy iq * D.Am iq ip *
      D.Ap iy ip + 6 * D.C ip iy * D.C iy iq * D.Am iy ip * D.Ap iq ip + 12 * D.C iq ip *
      D.C iq iq * D.Am iy iy * D.Ap iy iq + 6 * D.C iq ip * D.C iq iy * D.Am iy iq * D.Ap iy iq +
      12 * D.C iq ip * D.C iy ip * D.Am iy iy * D.Ap ip iq + 12 * D.C iq ip * D.C iy iq *
      D.Am iq iy * D.Ap iy iq + 6 * D.C iq ip * D.C iy iq * D.Am iy iy * D.Ap ip ip + 6 *
      D.C iq ip * D.C iy iq * D.Am iy iy * D.Ap iq iq + 3 * D.C iq iq * D.C iq iy * D.Am iy iq *
      D.Ap iy ip + 12 * D.C iq iq * D.C iy iq * D.Am iq iy * D.Ap iy ip + 3 * D.C iq iq *
      D.C iy iq * D.Am iy iy * D.Ap iq ip + 6 * D.C iq iy * D.C iy ip * D.Am iy iq * D.Ap ip ip +
      6 * D.C iq iy * D.C iy iq * D.Am iq iq * D.Ap iy ip + 3 * D.C iq iy * D.C iy iq * D.Am iy iq *
      D.Ap iq ip + 12 * D.C iy ip * D.C iy iq * D.Am iq iy * D.Ap ip ip + 6 * D.C iy iq ^ 2 *
      D.Am iq iy * D.Ap iq ip - 12 * D.Am ip ip * D.Am ip iy * D.Ap iy ip ^ 2 - 12 * D.Am ip ip *
      D.Am iy iy * D.Ap iq ip * D.Ap iy iq - 12 * D.Am ip iq * D.Am iq iy * D.Ap iy ip ^ 2 - 12 *
      D.Am ip iy * D.Am iy ip * D.Ap ip ip * D.Ap iy ip - 3 * D.Am ip iy * D.Am iy iq * D.Ap iq ip *
      D.Ap iy ip - 12 * D.Am iq ip * D.Am iy iy * D.Ap iq iq * D.Ap iy iq - 12 * D.C ip ip *
      D.C iq ip * D.Am iy iy * D.Ap iy iq - 3 * D.C ip ip * D.C iq iy * D.Am iy iq * D.Ap iy ip -
      12 * D.C ip ip * D.C iy iq * D.Am iq iy * D.Ap iy ip - 3 * D.C ip ip * D.C iy iq *
      D.Am iy iy * D.Ap iq ip - 12 * D.C iq ip * D.C iy iq * D.Am ip iy * D.Ap iy ip) / 48 +
      ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 5 * (4 * D.Am ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy ip + 2 * D.Am ip iy * D.Am iy ip * D.Ap iq ip * D.Ap iy iq + 2 * D.Am iq iy *
      D.Am iy iq * D.Ap ip ip * D.Ap iy ip + D.Am iq iy * D.Am iy iq * D.Ap iq ip *
      D.Ap iy iq) / 16 + ci D.ν ^ 2 * rs D.ν l 1 ^ 2 * (2 * D.Am ip ip * D.Am ip iq * D.Ap iq ip *
      D.Ap iy ip + 4 * D.Am ip ip * D.Am ip iy * D.Ap iy ip ^ 2 + 4 * D.Am ip ip * D.Am iq ip *
      D.Ap ip iq * D.Ap iy ip + 4 * D.Am ip ip * D.Am iq iq * D.Ap iq ip * D.Ap iy iq + D.Am ip iq *
      D.Am iq ip * D.Ap iq ip * D.Ap iy iq + 4 * D.Am ip iq * D.Am iq ip * D.Ap iq iq * D.Ap iy ip +
      8 * D.Am iq ip * D.Am iq iq * D.Ap iq iq * D.Ap iy iq + 4 * D.Am iq ip * D.Am iy ip *
      D.Ap ip ip * D.Ap ip iq + D.Am iq ip * D.Am iy iq * D.Ap ip iq * D.Ap iq ip + 2 * D.Am iy ip *
      D.Am iy iq * D.Ap ip ip * D.Ap iq iy + 2 * D.Am iy ip * D.Am iy iq * D.Ap ip iy * D.Ap iq ip +
      4 * D.Am iy ip ^ 2 * D.Ap ip ip * D.Ap ip iy + D.Am iy iq ^ 2 * D.Ap iq ip * D.Ap iq iy + 4 *
      D.C ip ip * D.C ip iq * D.C iq ip * D.C iy ip + 4 * D.C ip ip * D.C iq ip * D.Am ip iq *
      D.Ap iy ip + 4 * D.C ip ip * D.C iq ip * D.Am iq iq * D.Ap iy iq + D.C ip ip * D.C iy ip *
      D.Am ip iq * D.Ap iq ip + 4 * D.C ip ip * D.C iy iq * D.Am ip ip * D.Ap iq ip + 4 *
      D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap iq iq + D.C ip ip ^ 2 * D.Am iy iq * D.Ap iq ip +
      4 * D.C ip ip ^ 2 * D.C iq ip * D.C iy iq + 4 * D.C ip iq * D.C iq ip * D.Am iq ip *
      D.Ap iy iq + 4 * D.C ip iq * D.C iq ip * D.Am iq iq * D.Ap iy ip + 4 * D.C ip iq * D.C iq iq *
      D.Am iq ip * D.Ap iy ip + 2 * D.C ip iq * D.C iy ip * D.Am ip ip * D.Ap iq ip + 4 *
      D.C ip iq * D.C iy ip * D.Am iq ip * D.Ap iq iq + 2 * D.C ip iq * D.C iy ip * D.Am iy ip *
      D.Ap iq iy + 4 * D.C ip iq * D.C iy iq * D.Am iq ip * D.Ap iq ip + 2 * D.C ip iq * D.C iy iy *
      D.Am iy ip * D.Ap iq ip + 4 * D.C iq ip * D.C iq iq * D.C iy iq * D.C iy iy + 4 * D.C iq ip *
      D.C iq iy * D.C iy iq ^ 2 + 2 * D.C iq ip * D.C iy ip * D.Am ip iq * D.Ap ip ip + 2 *
      D.C iq ip * D.C iy ip * D.Am iy iq * D.Ap ip iy + 4 * D.C iq ip * D.C iy iq * D.Am ip ip *
      D.Ap iq iq + 4 * D.C iq ip * D.C iy iq * D.Am iq ip * D.Ap ip iq + 4 * D.C iq ip * D.C iy iq *
      D.Am iy ip * D.Ap ip iy + 2 * D.C iq ip * D.C iy iq * D.Am iy iq * D.Ap iq iy + 4 *
      D.C iq ip * D.C iy iy * D.Am iy ip * D.Ap ip iq + 2 * D.C iq ip * D.C iy iy * D.Am iy iq *
      D.Ap ip ip + 2 * D.C iq ip * D.C iy iy * D.Am iy iq * D.Ap iq iq + 4 * D.C iq ip ^ 2 *
      D.Am ip iq * D.Ap iy iq + 4 * D.C iq iq * D.C iq iy * D.C iy ip * D.C iy iq + D.C iq iq *
      D.C iy ip * D.Am iy iq * D.Ap iq iy + D.C iq iq * D.C iy iy * D.Am iy iq * D.Ap iq ip + 4 *
      D.C iq iy * D.C iy ip * D.Am iy ip * D.Ap ip iq + 2 * D.C iq iy * D.C iy ip * D.Am iy iq *
      D.Ap iq iq + 4 * D.C iq iy * D.C iy iq * D.Am iy ip * D.Ap ip ip + 2 * D.C iq iy * D.C iy iq *
      D.Am iy iq * D.Ap iq ip + 4 * D.C iy ip * D.C iy iq * D.Am iq ip * D.Ap ip iy + 2 *
      D.C iy ip * D.C iy iq * D.Am iq iq * D.Ap iq iy + 4 * D.C iy iq * D.C iy iy * D.Am iq ip *
      D.Ap ip ip + 2 * D.C iy iq * D.C iy iy * D.Am iq iq * D.Ap iq ip - 4 * D.Am ip ip *
      D.Am iq ip * D.Ap iq iq * D.Ap iy iq - 4 * D.Am ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iy ip -
      2 * D.Am ip ip * D.Am iy iq * D.Ap iq iy * D.Ap iy ip - 2 * D.Am ip ip ^ 2 * D.Ap iq ip *
      D.Ap iy iq - 2 * D.Am ip iq * D.Am iq ip * D.Ap ip ip * D.Ap iy ip - 2 * D.Am ip iq *
      D.Am iy ip * D.Ap ip ip * D.Ap iq ip - D.Am ip iq * D.Am iy iq * D.Ap iq ip ^ 2 - 4 *
      D.Am ip iy * D.Am iq ip * D.Ap iy ip * D.Ap iy iq - 4 * D.Am ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy ip - 2 * D.Am ip iy * D.Am iy iq * D.Ap iq ip * D.Ap iy ip - 4 * D.Am iq ip *
      D.Am iq iq * D.Ap ip ip * D.Ap iy iq - 4 * D.Am iq ip * D.Am iq iq * D.Ap ip iq * D.Ap iy ip -
      4 * D.Am iq ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iq - 4 * D.Am iq ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy iq - 2 * D.Am iq ip * D.Am iy iq * D.Ap iq iq ^ 2 - D.Am iq ip *
      D.Am iy iq * D.Ap iq iy * D.Ap iy iq - 2 * D.Am iq iq ^ 2 * D.Ap iq ip * D.Ap iy iq - 2 *
      D.C ip ip * D.C ip iq * D.Am iy ip * D.Ap iq ip - 4 * D.C ip ip * D.C iq ip * D.Am iy ip *
      D.Ap ip iq - 2 * D.C ip ip * D.C iq ip * D.Am iy iq * D.Ap ip ip - 2 * D.C ip ip * D.C iq ip *
      D.Am iy iq * D.Ap iq iq - 4 * D.C ip ip * D.C iq ip * D.C iq iq * D.C iy iq - 4 * D.C ip ip *
      D.C iq ip * D.C iy iq * D.C iy iy - D.C ip ip * D.C iq iq * D.Am iy iq * D.Ap iq ip - 4 *
      D.C ip ip * D.C iq iy * D.C iy ip * D.C iy iq - D.C ip ip * D.C iy ip * D.Am iy iq *
      D.Ap iq iy - 4 * D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap ip ip - 2 * D.C ip ip * D.C iy iq *
      D.Am iq iq * D.Ap iq ip - D.C ip ip * D.C iy iy * D.Am iy iq * D.Ap iq ip - 4 * D.C ip iq *
      D.C iq ip * D.Am iy ip * D.Ap ip ip - 2 * D.C ip iq * D.C iq ip * D.Am iy iq * D.Ap iq ip -
      4 * D.C ip iq * D.C iq ip * D.C iq iq * D.C iy ip - 4 * D.C ip iq * D.C iq ip ^ 2 *
      D.C iy iq - 2 * D.C ip iq * D.C iy ip * D.Am iq iq * D.Ap iq ip - 4 * D.C ip iq * D.C iy ip *
      D.Am iq iy * D.Ap iy ip - 4 * D.C ip iq * D.C iy iy * D.Am iq ip * D.Ap iy ip - 4 *
      D.C ip iy * D.C iq ip * D.C iy ip * D.C iy iq - 4 * D.C ip iy * D.C iy ip * D.Am ip ip *
      D.Ap iy ip - 4 * D.C ip iy * D.C iy ip * D.Am iy ip * D.Ap ip ip - D.C ip iy * D.C iy ip *
      D.Am iy iq * D.Ap iq ip - 4 * D.C iq ip * D.C iq iq * D.Am iq iq * D.Ap iy iq - 4 *
      D.C iq ip * D.C iy ip * D.Am ip ip * D.Ap ip iq - 2 * D.C iq ip * D.C iy ip * D.Am ip iq *
      D.Ap iq iq - 2 * D.C iq ip * D.C iy iq * D.Am ip iq * D.Ap iq ip - 4 * D.C iq ip * D.C iy iq *
      D.Am ip iy * D.Ap iy ip - 4 * D.C iq ip * D.C iy iq * D.Am iq iq * D.Ap iq iq - 4 *
      D.C iq ip * D.C iy iy * D.Am ip iq * D.Ap iy ip - D.C iq iq * D.C iy ip * D.Am ip iq *
      D.Ap iq ip - 4 * D.C iq iy * D.C iy ip * D.Am ip iq * D.Ap iy ip - 4 * D.C iq iy * D.C iy iq *
      D.Am ip ip * D.Ap iy ip - 4 * D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iy iq - 4 *
      D.C iy ip * D.C iy iq * D.Am ip iy * D.Ap iq ip - 4 * D.C iy ip * D.C iy iq * D.Am iq iy *
      D.Ap iq iq - 4 * D.C iy iq * D.C iy iy * D.Am ip ip * D.Ap iq ip - 4 * D.C iy iq * D.C iy iy *
      D.Am iq ip * D.Ap iq iq) / 16 + ci D.ν ^ 3 * rs D.ν l 1 * (12 * D.Am ip ip * D.Am ip iq *
      D.Ap iq ip * D.Ap iy ip + 12 * D.Am ip ip * D.Am iy ip * D.Ap ip ip ^ 2 + 4 * D.Am ip iq *
      D.Am iy ip * D.Ap iq ip * D.Ap iq iq + 48 * D.Am iq ip * D.Am iq iq * D.Ap ip iq *
      D.Ap iy ip + 48 * D.Am iq ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iq + 12 * D.Am iq ip *
      D.Am iy iq * D.Ap ip ip * D.Ap iq iq + 6 * D.Am iq ip * D.Am iy iq * D.Ap ip ip ^ 2 + 6 *
      D.Am iq ip * D.Am iy iq * D.Ap ip iq * D.Ap iq ip + 12 * D.Am iq iq * D.Am iy ip *
      D.Ap ip iq * D.Ap iq ip + 4 * D.Am iq iq * D.Am iy iq * D.Ap ip ip * D.Ap iq ip + 8 *
      D.Am iq iq * D.Am iy iq * D.Ap iq ip * D.Ap iq iq + 24 * D.C ip ip * D.C ip iq * D.Am iq ip *
      D.Ap iy ip + 24 * D.C ip ip * D.C iq ip * D.Am ip iq * D.Ap iy ip + 24 * D.C ip ip *
      D.C iy iq * D.Am ip ip * D.Ap iq ip + 24 * D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap iq iq +
      3 * D.C ip ip ^ 2 * D.Am iy iq * D.Ap iq ip + 24 * D.C ip ip ^ 2 * D.C iq ip * D.C iy iq +
      12 * D.C ip iq * D.C iq ip * D.Am iy ip * D.Ap iq iq + 6 * D.C ip iq * D.C iq iq *
      D.Am iy ip * D.Ap iq ip + 12 * D.C ip iq * D.C iy iq * D.Am iq ip * D.Ap iq ip + 24 *
      D.C iq ip * D.C iq iq * D.Am iy ip * D.Ap ip iq + 6 * D.C iq ip * D.C iq iq * D.Am iy iq *
      D.Ap ip ip + 18 * D.C iq ip * D.C iq iq * D.Am iy iq * D.Ap iq iq + 24 * D.C iq ip *
      D.C iq iq ^ 2 * D.C iy iq + 24 * D.C iq ip * D.C iy iq * D.Am ip ip * D.Ap iq iq + 48 *
      D.C iq ip * D.C iy iq * D.Am iq ip * D.Ap ip iq + 12 * D.C iq ip * D.C iy iq * D.Am iq iq *
      D.Ap ip ip + 12 * D.C iq ip ^ 2 * D.Am iy iq * D.Ap ip iq + 24 * D.C iq iq * D.C iy iq *
      D.Am iq ip * D.Ap ip ip + 18 * D.C iq iq * D.C iy iq * D.Am iq iq * D.Ap iq ip + 3 *
      D.C iq iq ^ 2 * D.Am iy iq * D.Ap iq ip - 48 * D.Am ip ip * D.Am iq ip * D.Ap ip iq *
      D.Ap iy ip - 18 * D.Am ip ip * D.Am iy ip * D.Ap ip iq * D.Ap iq ip - 12 * D.Am ip ip *
      D.Am iy iq * D.Ap iq ip * D.Ap iq iq - 12 * D.Am ip ip ^ 2 * D.Ap ip ip * D.Ap iy ip - 6 *
      D.Am ip iq * D.Am iq ip * D.Ap ip ip * D.Ap iy ip - 12 * D.Am ip iq * D.Am iq iq *
      D.Ap iq ip * D.Ap iy ip - 4 * D.Am ip iq * D.Am iy ip * D.Ap ip ip * D.Ap iq ip - 3 *
      D.Am ip iq * D.Am iy iq * D.Ap iq ip ^ 2 - 48 * D.Am iq ip * D.Am iy ip * D.Ap ip iq *
      D.Ap iq iq - 18 * D.Am iq ip * D.Am iy iq * D.Ap iq iq ^ 2 - 6 * D.C ip ip * D.C ip iq *
      D.Am iy ip * D.Ap iq ip - 24 * D.C ip ip * D.C iq ip * D.Am iy ip * D.Ap ip iq - 6 *
      D.C ip ip * D.C iq ip * D.Am iy iq * D.Ap ip ip - 18 * D.C ip ip * D.C iq ip * D.Am iy iq *
      D.Ap iq iq - 48 * D.C ip ip * D.C iq ip * D.C iq iq * D.C iy iq - 6 * D.C ip ip * D.C iq iq *
      D.Am iy iq * D.Ap iq ip - 24 * D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap ip ip - 18 *
      D.C ip ip * D.C iy iq * D.Am iq iq * D.Ap iq ip - 24 * D.C ip iq * D.C iq ip * D.Am iq iq *
      D.Ap iy ip - 12 * D.C ip iq * D.C iq ip * D.Am iy ip * D.Ap ip ip - 24 * D.C ip iq *
      D.C iq ip ^ 2 * D.C iy iq - 24 * D.C ip iq * D.C iq iq * D.Am iq ip * D.Ap iy ip - 24 *
      D.C iq ip * D.C iq iq * D.Am ip iq * D.Ap iy ip - 36 * D.C iq ip * D.C iy iq * D.Am ip iq *
      D.Ap iq ip - 12 * D.C iq ip * D.C iy iq * D.Am iq iq * D.Ap iq iq - 24 * D.C iq iq *
      D.C iy iq * D.Am ip ip * D.Ap iq ip - 24 * D.C iq iq * D.C iy iq * D.Am iq ip *
      D.Ap iq iq) / 192 - rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 ^ 2 * D.Am iy ip * D.Am iy iy *
      D.Ap ip iy * D.Ap iy ip + rs D.ν l (-1) * rs D.ν l 1 ^ 2 * rs D.ν l 3 * (D.Am iy ip *
      D.Am iy iy * D.Ap iy iy ^ 2 + D.Am iy iy ^ 2 * D.Ap iy ip * D.Ap iy iy - D.Am ip iy *
      D.Am iy ip * D.Ap iy ip * D.Ap iy iy - D.Am iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip) +
      rs D.ν l (-1) * rs D.ν l 1 ^ 3 * (D.Am iq ip * D.Am iy ip * D.Ap ip iq * D.Ap iy iy +
      D.Am iq ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iq + D.C ip ip * D.C iq iy * D.Am iy ip *
      D.Ap iy iq + 2 * D.C ip ip * D.C iy ip * D.Am iy ip * D.Ap ip iy + D.C ip ip * D.C iy iq *
      D.Am iq ip * D.Ap iy iy + D.C ip ip ^ 2 * D.Am iy ip * D.Ap iy iy + D.C iq iq * D.C iq iy *
      D.Am iy ip * D.Ap iy iq + D.C iq iq * D.C iy iq * D.Am iq ip * D.Ap iy iy + D.C iq iy *
      D.C iy ip * D.Am iy ip * D.Ap ip iq + D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iy iq +
      D.C iy ip * D.C iy iq * D.Am iq ip * D.Ap ip iy + 2 * D.C iy ip * D.C iy iy * D.Am iy iy *
      D.Ap iy iy + D.C iy iy ^ 2 * D.Am iy ip * D.Ap iy iy - 2 * D.Am iq ip * D.Am iy iy *
      D.Ap iy iq * D.Ap iy iy - D.Am iq iy * D.Am iy ip * D.Ap iy iq * D.Ap iy iy - 2 * D.C ip ip *
      D.C iy ip * D.Am iy iy * D.Ap iy iy - 2 * D.C ip ip * D.C iy iy * D.Am iy ip * D.Ap iy iy -
      2 * D.C ip iy * D.C iy ip * D.Am iy ip * D.Ap iy iy - D.C iq iy * D.C iy ip * D.Am iy iy *
      D.Ap iy iq - 2 * D.C iq iy * D.C iy iy * D.Am iy ip * D.Ap iy iq - D.C iy ip * D.C iy iq *
      D.Am iq iy * D.Ap iy iy - 2 * D.C iy ip * D.C iy iy * D.Am iy ip * D.Ap ip iy -
      D.C iy ip ^ 2 * D.Am iy iy * D.Ap ip iy - 2 * D.C iy iq * D.C iy iy * D.Am iq ip *
      D.Ap iy iy) - rs D.ν l (-1) ^ 2 * rs D.ν l 1 * rs D.ν l 3 * D.Am ip iy * D.Am iy ip *
      D.Ap iy ip * D.Ap iy iy + rs D.ν l (-1) ^ 2 * rs D.ν l 1 ^ 2 * (D.Am iq ip * D.Am iy ip *
      D.Ap ip iq * D.Ap iy iy + D.Am iy ip * D.Am iy iy * D.Ap iy iy ^ 2 + D.C ip ip * D.C iq iy *
      D.Am iy ip * D.Ap iy iq + D.C ip ip * D.C iy ip * D.Am iy ip * D.Ap ip iy + D.C ip ip *
      D.C iy iq * D.Am iq ip * D.Ap iy iy + D.C ip ip ^ 2 * D.Am iy ip * D.Ap iy iy + D.C iq iq *
      D.C iy iq * D.Am iq ip * D.Ap iy iy + D.C iq iy * D.C iy iq * D.Am iq ip * D.Ap iy iq +
      D.C iy ip * D.C iy iq * D.Am iq ip * D.Ap ip iy + D.C iy ip * D.C iy iy * D.Am iy iy *
      D.Ap iy iy + D.C iy iy ^ 2 * D.Am iy ip * D.Ap iy iy - D.Am iq ip * D.Am iy iy * D.Ap iy iq *
      D.Ap iy iy - D.Am iy ip ^ 2 * D.Ap ip iy * D.Ap iy iy - D.C ip ip * D.C iy ip * D.Am iy iy *
      D.Ap iy iy - 2 * D.C ip ip * D.C iy iy * D.Am iy ip * D.Ap iy iy - D.C ip iy * D.C iy ip *
      D.Am iy ip * D.Ap iy iy - D.C iq iy * D.C iy iq * D.Am iy ip * D.Ap iy iy - D.C iq iy *
      D.C iy iy * D.Am iy ip * D.Ap iy iq - D.C iy ip * D.C iy iq * D.Am iq iy * D.Ap iy iy -
      D.C iy ip * D.C iy iy * D.Am iy ip * D.Ap ip iy - 2 * D.C iy iq * D.C iy iy * D.Am iq ip *
      D.Ap iy iy) + rs D.ν l (-1) ^ 3 * rs D.ν l 1 * (D.Am iq ip * D.Am iy ip * D.Ap ip iq *
      D.Ap iy iy + D.C ip ip * D.C iy iq * D.Am iq ip * D.Ap iy iy + D.C ip ip ^ 2 * D.Am iy ip *
      D.Ap iy iy + D.C iq iq * D.C iy iq * D.Am iq ip * D.Ap iy iy + D.C iy iy ^ 2 * D.Am iy ip *
      D.Ap iy iy - D.Am iy ip ^ 2 * D.Ap ip iy * D.Ap iy iy - 2 * D.C ip ip * D.C iy iy *
      D.Am iy ip * D.Ap iy iy - D.C iq iy * D.C iy iq * D.Am iy ip * D.Ap iy iy - 2 * D.C iy iq *
      D.C iy iy * D.Am iq ip * D.Ap iy iy) - rs D.ν l (-3) * rs D.ν l (-1) * rs D.ν l 1 ^ 2 *
      (D.Am iq ip * D.Am iy iq * D.Ap iy iy ^ 2 + D.Am iy ip * D.Am iy iy * D.Ap iq iy *
      D.Ap iy iq) + rs D.ν l (-3) * rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.Am iy ip * D.Am iy iy *
      D.Ap iy iy ^ 2 - D.Am iq ip * D.Am iy iq * D.Ap iy iy ^ 2) + rs D.ν l (-3) * rs D.ν l 1 ^ 3 *
      D.Am iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iq - rs D.ν l (-3) ^ 2 * rs D.ν l (-1) *
      rs D.ν l 1 * D.Am iq ip * D.Am iy iq * D.Ap iy iy ^ 2 + rs D.ν l (-3) ^ 2 * rs D.ν l 1 ^ 2 *
      D.Am iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iq + rs D.ν l 1 * rs D.ν l 3 ^ 2 * rs D.ν l 5 *
      D.Am iy iy ^ 2 * D.Ap iy ip * D.Ap iy iy + rs D.ν l 1 * rs D.ν l 3 ^ 3 * (D.Am iq ip *
      D.Am iy iy * D.Ap ip iq * D.Ap iy ip + D.C ip ip ^ 2 * D.Am iy iy * D.Ap iy ip +
      D.C iy iy ^ 2 * D.Am iy iy * D.Ap iy ip - D.Am ip iy * D.Am iy iy * D.Ap iy ip ^ 2 - 2 *
      D.C ip ip * D.C iy iy * D.Am iy iy * D.Ap iy ip) + rs D.ν l 1 ^ 2 * rs D.ν l 3 ^ 2 *
      (D.Am iq ip * D.Am iy iy * D.Ap ip iq * D.Ap iy ip + D.Am iy iy ^ 2 * D.Ap iy ip *
      D.Ap iy iy + D.C ip ip * D.C iy ip * D.Am ip iy * D.Ap iy ip + D.C ip ip ^ 2 * D.Am iy iy *
      D.Ap iy ip + D.C iy ip * D.C iy iy * D.Am iy iy * D.Ap iy iy + D.C iy iy ^ 2 * D.Am iy iy *
      D.Ap iy ip - D.Am ip iy * D.Am iy iy * D.Ap iy ip ^ 2 - D.Am iq ip * D.Am iy iy * D.Ap iy iq *
      D.Ap iy iy - D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap iy iy - 2 * D.C ip ip * D.C iy iy *
      D.Am iy iy * D.Ap iy ip - D.C ip iy * D.C iy ip * D.Am iy iy * D.Ap iy ip - D.C iy ip *
      D.C iy iy * D.Am ip iy * D.Ap iy ip) + rs D.ν l 1 ^ 3 * rs D.ν l 3 * (D.Am ip iy *
      D.Am iq ip * D.Ap iy ip * D.Ap iy iq + D.Am iq ip * D.Am iy iy * D.Ap ip iq * D.Ap iy ip + 2 *
      D.C ip ip * D.C iy ip * D.Am ip iy * D.Ap iy ip + D.C ip ip ^ 2 * D.Am iy iy * D.Ap iy ip +
      2 * D.C iy ip * D.C iy iy * D.Am iy iy * D.Ap iy iy + D.C iy iy ^ 2 * D.Am iy iy *
      D.Ap iy ip - 2 * D.Am iq ip * D.Am iy iy * D.Ap iy iq * D.Ap iy iy - D.Am iq iy * D.Am iy iy *
      D.Ap iy ip * D.Ap iy iq - 2 * D.C ip ip * D.C iy ip * D.Am iy iy * D.Ap iy iy - 2 *
      D.C ip ip * D.C iy iy * D.Am iy iy * D.Ap iy ip - 2 * D.C ip iy * D.C iy ip * D.Am iy iy *
      D.Ap iy ip - 2 * D.C iy ip * D.C iy iy * D.Am ip iy * D.Ap iy ip - D.C iy ip ^ 2 *
      D.Am ip iy * D.Ap iy iy) + rs D.ν l 1 ^ 4 * (2 * D.Am iq ip * D.Am iq iy * D.Ap iy iq ^ 2 +
      3 * D.C ip ip * D.C ip iy * D.C iy ip ^ 2 + 2 * D.C ip ip * D.C iy ip * D.Am iq iy *
      D.Ap iy iq + 3 * D.C ip ip * D.C iy iy * D.Am iq ip * D.Ap iy iq + 3 * D.C ip ip ^ 2 *
      D.C iy ip * D.C iy iy + 3 * D.C ip iy * D.C iy ip * D.Am iq ip * D.Ap iy iq + D.C iq iq *
      D.C iy ip * D.Am iq iy * D.Ap iy iq + 3 * D.C iq iq * D.C iy iy * D.Am iq ip * D.Ap iy iq +
      3 * D.C iy ip * D.C iy iy * D.Am iq ip * D.Ap ip iq + D.C iy ip * D.C iy iy ^ 3 +
      D.C iy ip ^ 2 * D.Am iq iy * D.Ap ip iq - D.Am iq ip ^ 2 * D.Ap ip iq * D.Ap iy iq -
      D.C ip ip * D.C iq iq * D.Am iq ip * D.Ap iy iq - 2 * D.C ip ip * D.C iy ip * D.Am iq ip *
      D.Ap ip iq - 3 * D.C ip ip * D.C iy ip * D.C iy iy ^ 2 - D.C ip ip ^ 2 * D.Am iq ip *
      D.Ap iy iq - D.C ip ip ^ 3 * D.C iy ip - 3 * D.C ip iy * D.C iy ip ^ 2 * D.C iy iy -
      D.C iq iq * D.C iy ip * D.Am iq ip * D.Ap ip iq - D.C iq iq ^ 2 * D.Am iq ip * D.Ap iy iq -
      3 * D.C iy ip * D.C iy iy * D.Am iq iy * D.Ap iy iq - 3 * D.C iy iy ^ 2 * D.Am iq ip *
      D.Ap iy iq)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y5' : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7' : D.c2 (-7) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  rw [c4, solve_eq D hAs hν (by decide)]
  simp only [rhs4, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, cj_c2_m1 hAs hν hC hP, cj_c2_p1 hAs hν hC hP,
    cj_c2_p3 hAs hν hC hP, cj_c1_neg_one hAs hν hP, cj_c1_one hAs hν hC, cj_c1_three hAs hν hP,
    z3, z5, z5', y7, y5', y7']
  simp only [c3_m5 hAs hν hC hP, c3_m3 hAs hν hC hP, c3_m1 hAs hν hC hP, c3_p1 hAs hν hC hP,
    c3_p3 hAs hν hC hP, c3_p5 hAs hν hC hP]
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν,
    c2_p5 hAs hν, c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z3, z5, z5', y7, y5', y7']
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  have hC' : ∀ i j, (starRingEnd ℂ) (D.C i j) = D.C (swapPQ i) (swapPQ j) := hC
  have hP' : ∀ i j, (starRingEnd ℂ) (D.Ap i j) = D.Am (swapPQ i) (swapPQ j) := hP
  have hM' : ∀ i j, (starRingEnd ℂ) (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := star_Am hP
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]
    ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]; ring

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic coefficient `c₄(3)` in closed form** for one real stable
mode and real modal data, grouped by the products of the inverse frequencies `(jν)⁻¹`,
`rs ν l k = (jkν − l)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem c4_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    c4 D 3 = Sum.elim ![ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * D.C ip iy * D.Am iy ip *
      D.Ap iy iy ^ 2 / 2 + ci D.ν * rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (D.C iy ip * D.Am iy iy *
      D.Ap ip iy * D.Ap iy iy + D.C iy iy * D.Am iy ip * D.Ap ip iy * D.Ap iy iy - D.C ip ip *
      D.Am iy ip * D.Ap ip iy * D.Ap iy iy - D.C iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy iq -
      D.C iy ip * D.Am iy ip * D.Ap ip iy ^ 2 - D.C iy iq * D.Am iq ip * D.Ap ip iy *
      D.Ap iy iy) / 2 - ci D.ν * rs D.ν l (-1) * rs D.ν l 3 ^ 2 * D.C ip iy * D.Am iy ip *
      D.Ap ip iy * D.Ap iy ip / 2 + ci D.ν * rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.C iy iy *
      D.Am iy ip * D.Ap ip iy * D.Ap iy iy - D.C ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iy -
      D.C iy iq * D.Am iq ip * D.Ap ip iy * D.Ap iy iy) / 2 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 *
      rs D.ν l 5 * D.C iy ip * D.Am ip iy * D.Ap iy iy ^ 2 / 2 + ci D.ν * rs D.ν l 1 *
      rs D.ν l 3 ^ 2 * (D.C ip iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy + D.C ip iy * D.C iy ip *
      D.C iy iy * D.Ap iy iy + D.C iy iy * D.Am iy iy * D.Ap ip iy * D.Ap iy ip - D.C ip ip *
      D.Am iy iy * D.Ap ip iy * D.Ap iy ip - D.C ip ip * D.C ip iy * D.C iy ip * D.Ap iy iy -
      D.C ip iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy - D.C ip iy ^ 2 * D.C iy ip *
      D.Ap iy ip) / 2 + ci D.ν * rs D.ν l 1 ^ 2 * rs D.ν l 3 * (D.C ip iy * D.C iy ip * D.C iy iy *
      D.Ap iy iy + D.C iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy iy + D.C iy iy * D.Am iy iy *
      D.Ap ip iy * D.Ap iy ip - D.C ip ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip - D.C ip ip *
      D.C ip iy * D.C iy ip * D.Ap iy iy - D.C ip iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy -
      D.C iy ip * D.Am ip iy * D.Ap ip iy * D.Ap iy ip) / 2 + ci D.ν * rs D.ν l 1 ^ 3 * (D.C ip ip *
      D.Am iq ip * D.Ap ip iy * D.Ap iy iq + D.C ip ip ^ 2 * D.C iy ip * D.Ap ip iy + D.C iq iq *
      D.Am iq ip * D.Ap ip iy * D.Ap iy iq + D.C iy ip * D.Am iq ip * D.Ap ip iq * D.Ap ip iy +
      D.C iy ip * D.C iy iy ^ 2 * D.Ap ip iy - 2 * D.C ip ip * D.C iy ip * D.C iy iy * D.Ap ip iy -
      D.C ip iy * D.C iy ip ^ 2 * D.Ap ip iy - D.C iy ip * D.Am iq iy * D.Ap ip iy * D.Ap iy iq -
      2 * D.C iy iy * D.Am iq ip * D.Ap ip iy * D.Ap iy iq) / 2 + ci D.ν * rs D.ν l 3 *
      rs D.ν l 5 ^ 2 * (D.C iy iy * D.Am ip iy * D.Ap iy ip * D.Ap iy iy - D.C ip ip * D.Am ip iy *
      D.Ap iy ip * D.Ap iy iy) / 2 + ci D.ν * rs D.ν l 3 ^ 2 * rs D.ν l 5 * (D.C ip iy *
      D.Am iy iy * D.Ap iy ip * D.Ap iy iy + D.C iy iy * D.Am ip iy * D.Ap iy ip * D.Ap iy iy -
      D.C ip ip * D.Am ip iy * D.Ap iy ip * D.Ap iy iy) / 2 + ci D.ν * rs D.ν l 3 ^ 3 *
      (D.C ip ip ^ 2 * D.C ip iy * D.Ap iy ip + D.C ip iy * D.Am iq ip * D.Ap ip iq * D.Ap iy ip +
      D.C ip iy * D.C iy iy ^ 2 * D.Ap iy ip - 2 * D.C ip ip * D.C ip iy * D.C iy iy * D.Ap iy ip -
      D.C ip iy * D.Am ip iy * D.Ap iy ip ^ 2) / 2 + ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 1 *
      (D.C ip iq * D.Am iy ip * D.Ap iq iy * D.Ap iy iy + 2 * D.C iq ip * D.Am iy iq * D.Ap ip iy *
      D.Ap iy iy + 2 * D.C iq iy * D.Am iy ip * D.Ap ip iq * D.Ap iy iy + 2 * D.C iy ip *
      D.Am iy iy * D.Ap ip iq * D.Ap iq iy + 2 * D.C iy iq * D.Am iy ip * D.Ap ip iy * D.Ap iq iy -
      2 * D.C ip iy * D.Am iy ip * D.Ap ip ip * D.Ap iy iy - 2 * D.C ip iy * D.Am iy ip *
      D.Ap ip iy * D.Ap iy ip - 2 * D.C iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy iq - 2 *
      D.C iy ip * D.Am ip ip * D.Ap ip iy * D.Ap iy iy - 2 * D.C iy ip * D.Am iy ip *
      D.Ap ip iy ^ 2 - 2 * D.C iy ip * D.Am iy iy * D.Ap ip ip * D.Ap ip iy - 2 * D.C iy iq *
      D.Am iq ip * D.Ap ip iy * D.Ap iy iy) / 8 + ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 3 *
      (D.C ip iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iq - D.C ip iy * D.Am iy ip * D.Ap ip iy *
      D.Ap iy ip) / 4 + ci D.ν ^ 2 * rs D.ν l (-1) ^ 2 * (D.C ip ip * D.Am iy ip * D.Ap ip ip *
      D.Ap ip iy + D.C iy iq * D.Am iq ip * D.Ap ip ip * D.Ap ip iy + D.C iy iy * D.Am iy ip *
      D.Ap ip iq * D.Ap iq iy - D.C ip ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iy - D.C iy iq *
      D.Am iq ip * D.Ap ip iq * D.Ap iq iy - D.C iy iy * D.Am iy ip * D.Ap ip ip * D.Ap ip iy) / 4 +
      ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 3 * (3 * D.C ip iq * D.Am iy iy * D.Ap iq iy * D.Ap iy ip +
      3 * D.C ip iq * D.C iq iy * D.C iy ip * D.Ap iy iy + 6 * D.C ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy iy + 6 * D.C ip iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip + 3 * D.C ip iy *
      D.Am iy iq * D.Ap iq ip * D.Ap iy iy + 6 * D.C ip iy * D.C iq ip * D.C iy iq * D.Ap iy iy +
      6 * D.C ip iy * D.C iq iy * D.C iy ip * D.Ap iy iq + 3 * D.C ip iy * D.C iy ip * D.C iy iq *
      D.Ap iq iy + 6 * D.C ip iy * D.C iy ip ^ 2 * D.Ap ip iy + 6 * D.C iq ip * D.Am iy iy *
      D.Ap ip iy * D.Ap iy iq + 3 * D.C iq iy * D.Am iy iq * D.Ap ip iy * D.Ap iy ip + 6 *
      D.C iq iy * D.Am iy iy * D.Ap ip iq * D.Ap iy ip + 3 * D.C iy ip * D.Am ip ip * D.Ap ip iy *
      D.Ap iy iy + 2 * D.C iy ip * D.Am ip iq * D.Ap iq iy * D.Ap iy iy + 6 * D.C iy ip *
      D.Am iq iy * D.Ap ip iq * D.Ap iy iy + 6 * D.C iy ip * D.Am iy iy * D.Ap ip ip * D.Ap ip iy +
      6 * D.C iy iq * D.Am iq iy * D.Ap ip iy * D.Ap iy ip + 3 * D.C iy iq * D.Am iy iy *
      D.Ap ip iy * D.Ap iq ip - 6 * D.C ip iy * D.Am ip ip * D.Ap iy ip * D.Ap iy iy - 6 *
      D.C ip iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy - 6 * D.C ip iy * D.Am iy iy * D.Ap ip ip *
      D.Ap iy ip - 6 * D.C ip iy ^ 2 * D.C iy ip * D.Ap iy ip - 6 * D.C iy ip * D.Am ip iy *
      D.Ap ip ip * D.Ap iy iy - 6 * D.C iy ip * D.Am ip iy * D.Ap ip iy * D.Ap iy ip) / 24 +
      ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 5 * (2 * D.C iy ip * D.Am ip iy * D.Ap ip iy * D.Ap iy ip +
      D.C iy ip * D.Am ip iy * D.Ap iq iy * D.Ap iy iq) / 8 + ci D.ν ^ 2 * rs D.ν l 1 ^ 2 * (2 *
      D.C ip ip * D.Am ip ip * D.Ap ip iy * D.Ap iy ip + 2 * D.C ip ip * D.C ip iy * D.C iy ip *
      D.Ap ip ip + 2 * D.C ip iq * D.Am iq ip * D.Ap ip iy * D.Ap iy ip + D.C ip iq * D.C iy ip *
      D.C iy iy * D.Ap iq iy + 2 * D.C ip iy * D.Am iq ip * D.Ap ip ip * D.Ap iy iq + 2 *
      D.C iq ip * D.Am ip ip * D.Ap ip iy * D.Ap iy iq + 2 * D.C iq ip * D.C iy iq * D.C iy iy *
      D.Ap ip iy + 2 * D.C iq iq * D.Am iq ip * D.Ap ip iy * D.Ap iy iq + 2 * D.C iq iy *
      D.C iy ip * D.C iy iq * D.Ap ip iy + 2 * D.C iq iy * D.C iy ip * D.C iy iy * D.Ap ip iq + 2 *
      D.C iy ip * D.Am iq ip * D.Ap ip iq * D.Ap ip iy + 2 * D.C iy ip * D.Am iy ip *
      D.Ap ip iy ^ 2 + D.C iy ip * D.Am iy iq * D.Ap ip iy * D.Ap iq iy + 2 * D.C iy iy *
      D.Am iy ip * D.Ap ip ip * D.Ap ip iy + D.C iy iy * D.Am iy iq * D.Ap ip iy * D.Ap iq ip - 2 *
      D.C ip ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iy - D.C ip ip * D.Am iy iq * D.Ap ip iy *
      D.Ap iq ip - D.C ip ip * D.C ip iq * D.C iy ip * D.Ap iq iy - 2 * D.C ip ip * D.C iq ip *
      D.C iy iq * D.Ap ip iy - 2 * D.C ip ip * D.C iq iy * D.C iy ip * D.Ap ip iq - D.C ip iq *
      D.Am iq ip * D.Ap iq iy * D.Ap iy iq - 2 * D.C ip iq * D.C iq ip * D.C iy ip * D.Ap ip iy -
      2 * D.C ip iy * D.C iy ip * D.C iy iy * D.Ap ip ip - 2 * D.C ip iy * D.C iy ip ^ 2 *
      D.Ap ip iy - 2 * D.C iq ip * D.Am iq iq * D.Ap ip iy * D.Ap iy iq - 2 * D.C iq iy *
      D.Am iq ip * D.Ap ip iq * D.Ap iy iq - D.C iy ip * D.Am ip iq * D.Ap ip iy * D.Ap iq ip - 2 *
      D.C iy ip * D.Am ip iy * D.Ap ip iy * D.Ap iy ip - 2 * D.C iy ip * D.Am iq iy * D.Ap ip iy *
      D.Ap iy iq - 2 * D.C iy iq * D.Am iq ip * D.Ap ip iy * D.Ap iq iq - 2 * D.C iy iy *
      D.Am ip ip * D.Ap ip iy * D.Ap iy ip - 2 * D.C iy iy * D.Am iq ip * D.Ap ip iy *
      D.Ap iy iq) / 8 + ci D.ν ^ 2 * rs D.ν l 3 * rs D.ν l 5 * (3 * D.C ip iq * D.Am iq iy *
      D.Ap iy ip * D.Ap iy iy + 3 * D.C ip iy * D.Am ip ip * D.Ap iy ip * D.Ap iy iy + 6 *
      D.C ip iy * D.Am ip iy * D.Ap iy ip ^ 2 + 6 * D.C ip iy * D.Am iy iy * D.Ap ip ip *
      D.Ap iy ip + 3 * D.C ip iy * D.Am iy iy * D.Ap iq ip * D.Ap iy iq + 6 * D.C iq ip *
      D.Am ip iy * D.Ap iy iq * D.Ap iy iy + 2 * D.C iq iy * D.Am ip iq * D.Ap iy ip * D.Ap iy iy +
      3 * D.C iq iy * D.Am ip iy * D.Ap iy ip * D.Ap iy iq + 6 * D.C iy ip * D.Am ip iy *
      D.Ap ip ip * D.Ap iy iy + 3 * D.C iy ip * D.Am ip iy * D.Ap ip iy * D.Ap iy ip + 3 *
      D.C iy iq * D.Am ip iy * D.Ap iq ip * D.Ap iy iy + 2 * D.C iy iq * D.Am ip iy * D.Ap iq iy *
      D.Ap iy ip) / 24 + ci D.ν ^ 2 * rs D.ν l 3 ^ 2 * (6 * D.C ip ip * D.Am ip iy * D.Ap ip ip *
      D.Ap iy ip + 3 * D.C ip iq * D.C iq iy * D.C iy iy * D.Ap iy ip + 6 * D.C ip iy * D.Am iq ip *
      D.Ap ip iq * D.Ap iy ip + 6 * D.C ip iy * D.Am iq iy * D.Ap iy ip * D.Ap iy iq + 3 *
      D.C ip iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip + 2 * D.C ip iy * D.Am iy iq * D.Ap iq iy *
      D.Ap iy ip + 6 * D.C ip iy * D.C iq ip * D.C iy iy * D.Ap iy iq + 3 * D.C ip iy * D.C iq iy *
      D.C iy iq * D.Ap iy ip + 6 * D.C ip iy * D.C iy ip * D.C iy iy * D.Ap ip ip + 3 * D.C ip iy *
      D.C iy iq * D.C iy iy * D.Ap iq ip + 6 * D.C ip iy ^ 2 * D.C iy ip * D.Ap iy ip + 3 *
      D.C iy iy * D.Am ip ip * D.Ap ip iy * D.Ap iy ip + 2 * D.C iy iy * D.Am ip iq * D.Ap iq iy *
      D.Ap iy ip + 6 * D.C iy iy * D.Am iq iy * D.Ap ip iq * D.Ap iy ip - 3 * D.C ip ip *
      D.Am ip ip * D.Ap ip iy * D.Ap iy ip - 2 * D.C ip ip * D.Am ip iq * D.Ap iq iy * D.Ap iy ip -
      6 * D.C ip ip * D.Am iq iy * D.Ap ip iq * D.Ap iy ip - 3 * D.C ip ip * D.C ip iq * D.C iq iy *
      D.Ap iy ip - 6 * D.C ip ip * D.C ip iy * D.C iq ip * D.Ap iy iq - 6 * D.C ip ip * D.C ip iy *
      D.C iy ip * D.Ap ip ip - 3 * D.C ip ip * D.C ip iy * D.C iy iq * D.Ap iq ip - 6 * D.C ip iq *
      D.C ip iy * D.C iq ip * D.Ap iy ip - 3 * D.C ip iy * D.Am ip iq * D.Ap iq ip * D.Ap iy ip -
      6 * D.C ip iy * D.Am ip iy * D.Ap iy ip ^ 2 - 6 * D.C ip iy * D.Am iq ip * D.Ap iq iq *
      D.Ap iy iq - 6 * D.C iy iy * D.Am ip iy * D.Ap ip ip * D.Ap iy ip) / 24 + ci D.ν ^ 2 *
      rs D.ν l 5 ^ 2 * (2 * D.C iy iy * D.Am ip iy * D.Ap ip ip * D.Ap iy ip + D.C iy iy *
      D.Am ip iy * D.Ap iq ip * D.Ap iy iq - 2 * D.C ip ip * D.Am ip iy * D.Ap ip ip * D.Ap iy ip -
      D.C ip ip * D.Am ip iy * D.Ap iq ip * D.Ap iy iq) / 8 + ci D.ν ^ 3 * rs D.ν l (-1) * (2 *
      D.C ip iq * D.Am iy ip * D.Ap iq iq * D.Ap iq iy + 4 * D.C ip iy * D.Am iy ip *
      D.Ap ip ip ^ 2 + 4 * D.C iq ip * D.Am iy iq * D.Ap ip iq * D.Ap iq iy + 4 * D.C iq iq *
      D.Am iy ip * D.Ap ip iq * D.Ap iq iy + 4 * D.C iq iy * D.Am iy ip * D.Ap ip ip * D.Ap ip iq +
      4 * D.C iy ip * D.Am ip ip * D.Ap ip ip * D.Ap ip iy + 4 * D.C iy iq * D.Am iq ip *
      D.Ap ip ip * D.Ap ip iy - 4 * D.C ip ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iy - 4 *
      D.C ip iq * D.Am iy ip * D.Ap ip ip * D.Ap iq iy - 3 * D.C ip iq * D.Am iy ip * D.Ap ip iy *
      D.Ap iq ip - 4 * D.C ip iy * D.Am iy ip * D.Ap ip iq * D.Ap iq ip - 8 * D.C iq ip *
      D.Am iy ip * D.Ap ip iq * D.Ap ip iy - 4 * D.C iq ip * D.Am iy iq * D.Ap ip ip * D.Ap ip iy -
      8 * D.C iq iy * D.Am iy ip * D.Ap ip iq * D.Ap iq iq - 4 * D.C iy ip * D.Am ip ip *
      D.Ap ip iq * D.Ap iq iy - 8 * D.C iy iq * D.Am iq ip * D.Ap ip iq * D.Ap iq iy) / 32 +
      ci D.ν ^ 3 * rs D.ν l 1 * (6 * D.C ip iq * D.Am iy ip * D.Ap ip ip * D.Ap iq iy + 6 *
      D.C ip iq * D.Am iy ip * D.Ap ip iy * D.Ap iq ip + 3 * D.C ip iq * D.Am iy iq * D.Ap iq ip *
      D.Ap iq iy + 6 * D.C ip iq * D.C iq ip * D.C iy iq * D.Ap iq iy + 3 * D.C ip iq * D.C iq iq *
      D.C iy ip * D.Ap iq iy + 6 * D.C ip iq * D.C iq iy * D.C iy ip * D.Ap iq iq + 12 * D.C ip iy *
      D.Am ip ip * D.Ap ip ip * D.Ap iy ip + 12 * D.C ip iy * D.Am iq ip * D.Ap ip ip * D.Ap iy iq +
      12 * D.C iq ip * D.Am ip ip * D.Ap ip iy * D.Ap iy iq + 12 * D.C iq ip * D.Am iy ip *
      D.Ap ip iq * D.Ap ip iy + 6 * D.C iq ip * D.Am iy iq * D.Ap ip ip * D.Ap ip iy + 6 *
      D.C iq ip * D.Am iy iq * D.Ap ip iy * D.Ap iq iq + 12 * D.C iq ip * D.C iq iq * D.C iy iq *
      D.Ap ip iy + 12 * D.C iq ip * D.C iq iy * D.C iy iq * D.Ap ip iq + 12 * D.C iq iq *
      D.Am iq ip * D.Ap ip iy * D.Ap iy iq + 3 * D.C iq iq * D.Am iy iq * D.Ap ip iy * D.Ap iq ip +
      12 * D.C iq iq * D.C iq iy * D.C iy ip * D.Ap ip iq + 12 * D.C iq iy * D.Am iy ip *
      D.Ap ip ip * D.Ap ip iq + 6 * D.C iq iy * D.Am iy iq * D.Ap ip iq * D.Ap iq ip + 3 *
      D.C iy ip * D.Am ip ip * D.Ap ip iq * D.Ap iq iy + 2 * D.C iy ip * D.Am ip iq * D.Ap iq iq *
      D.Ap iq iy + 12 * D.C iy ip * D.Am ip iy * D.Ap ip ip ^ 2 + 24 * D.C iy ip * D.Am iq ip *
      D.Ap ip iq * D.Ap ip iy + 6 * D.C iy ip * D.Am iq iq * D.Ap ip iq * D.Ap iq iy + 12 *
      D.C iy ip * D.Am iq iy * D.Ap ip ip * D.Ap ip iq + 12 * D.C iy iq * D.Am iq ip * D.Ap ip ip *
      D.Ap ip iy + 6 * D.C iy iq * D.Am iq iq * D.Ap ip iy * D.Ap iq ip - 12 * D.C ip ip *
      D.Am iq ip * D.Ap ip iy * D.Ap iy iq - 3 * D.C ip ip * D.Am iy iq * D.Ap ip iy * D.Ap iq ip -
      3 * D.C ip ip * D.C ip iq * D.C iy ip * D.Ap iq iy - 12 * D.C ip ip * D.C iq ip * D.C iy iq *
      D.Ap ip iy - 12 * D.C ip ip * D.C iq iy * D.C iy ip * D.Ap ip iq - 6 * D.C ip iq *
      D.Am ip ip * D.Ap iq iy * D.Ap iy ip - 9 * D.C ip iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq -
      9 * D.C ip iq * D.C ip iy * D.C iy ip * D.Ap iq ip - 6 * D.C ip iq * D.C iq ip * D.C iy ip *
      D.Ap ip iy - 12 * D.C ip iq * D.C iq iy * D.C iy ip * D.Ap ip ip - 12 * D.C ip iy *
      D.Am iy ip * D.Ap ip ip ^ 2 - 6 * D.C ip iy * D.Am iy iq * D.Ap ip ip * D.Ap iq ip - 24 *
      D.C ip iy * D.C iq ip * D.C iy ip * D.Ap ip iq - 12 * D.C ip iy * D.C iq ip * D.C iy iq *
      D.Ap ip ip - 12 * D.C iq ip * D.Am ip iq * D.Ap ip iy * D.Ap iy ip - 12 * D.C iq ip *
      D.Am iq iq * D.Ap ip iy * D.Ap iy iq - 12 * D.C iq iy * D.Am ip ip * D.Ap ip iq * D.Ap iy ip -
      24 * D.C iq iy * D.Am iq ip * D.Ap ip iq * D.Ap iy iq - 6 * D.C iy ip * D.Am ip ip *
      D.Ap ip ip * D.Ap ip iy - 6 * D.C iy ip * D.Am ip iq * D.Ap ip ip * D.Ap iq iy - 2 *
      D.C iy ip * D.Am ip iq * D.Ap ip iy * D.Ap iq ip - 12 * D.C iy ip * D.Am ip iy * D.Ap ip iq *
      D.Ap iq ip - 24 * D.C iy ip * D.Am iq iy * D.Ap ip iq * D.Ap iq iq - 12 * D.C iy iq *
      D.Am ip ip * D.Ap ip iy * D.Ap iq ip - 24 * D.C iy iq * D.Am iq ip * D.Ap ip iy *
      D.Ap iq iq) / 96 + ci D.ν ^ 3 * rs D.ν l 3 * (6 * D.C ip iq * D.Am ip ip * D.Ap iq iy *
      D.Ap iy ip + 9 * D.C ip iq * D.Am iq ip * D.Ap ip iy * D.Ap iy ip + 6 * D.C ip iq *
      D.Am iq iq * D.Ap iq iy * D.Ap iy ip + 18 * D.C ip iq * D.Am iq iy * D.Ap iq iq * D.Ap iy ip +
      18 * D.C ip iq * D.C ip iy * D.C iy ip * D.Ap iq ip + 18 * D.C ip iq * D.C iq ip * D.C iq iy *
      D.Ap iy iq + 9 * D.C ip iq * D.C iq iq * D.C iq iy * D.Ap iy ip + 18 * D.C ip iq * D.C iq iy *
      D.C iy ip * D.Ap ip ip + 9 * D.C ip iq * D.C iq iy * D.C iy iq * D.Ap iq ip + 36 * D.C ip iy *
      D.Am iq ip * D.Ap ip ip * D.Ap iy iq + 72 * D.C ip iy * D.Am iq ip * D.Ap ip iq * D.Ap iy ip +
      18 * D.C ip iy * D.Am iq iq * D.Ap iq ip * D.Ap iy iq + 18 * D.C ip iy * D.Am iy ip *
      D.Ap ip ip ^ 2 + 9 * D.C ip iy * D.Am iy ip * D.Ap ip iq * D.Ap iq ip + 12 * D.C ip iy *
      D.Am iy iq * D.Ap ip ip * D.Ap iq ip + 6 * D.C ip iy * D.Am iy iq * D.Ap iq ip * D.Ap iq iq +
      36 * D.C ip iy * D.C iq ip * D.C iq iq * D.Ap iy iq + 36 * D.C ip iy * D.C iq ip * D.C iy ip *
      D.Ap ip iq + 18 * D.C ip iy * D.C iq ip * D.C iy iq * D.Ap ip ip + 18 * D.C ip iy *
      D.C iq ip * D.C iy iq * D.Ap iq iq + 9 * D.C ip iy * D.C iq iq * D.C iy iq * D.Ap iq ip + 18 *
      D.C iq ip * D.Am ip ip * D.Ap ip iy * D.Ap iy iq + 6 * D.C iq ip * D.Am ip iq * D.Ap ip iy *
      D.Ap iy ip + 12 * D.C iq ip * D.Am ip iq * D.Ap iq iy * D.Ap iy iq + 36 * D.C iq ip *
      D.Am iq iy * D.Ap ip iq * D.Ap iy iq + 4 * D.C iq iq * D.Am ip iq * D.Ap iq iy * D.Ap iy ip +
      36 * D.C iq iq * D.Am iq iy * D.Ap ip iq * D.Ap iy ip + 9 * D.C iq iy * D.Am ip ip *
      D.Ap ip iq * D.Ap iy ip + 6 * D.C iq iy * D.Am ip iq * D.Ap iq iq * D.Ap iy ip + 18 *
      D.C iq iy * D.Am iq iq * D.Ap ip iq * D.Ap iy ip + 18 * D.C iy ip * D.Am ip ip * D.Ap ip ip *
      D.Ap ip iy + 12 * D.C iy ip * D.Am ip iq * D.Ap ip ip * D.Ap iq iy + 36 * D.C iy ip *
      D.Am iq iy * D.Ap ip ip * D.Ap ip iq + 9 * D.C iy iq * D.Am ip ip * D.Ap ip iy * D.Ap iq ip +
      6 * D.C iy iq * D.Am ip iq * D.Ap iq ip * D.Ap iq iy + 18 * D.C iy iq * D.Am iq iy *
      D.Ap ip iq * D.Ap iq ip - 4 * D.C ip ip * D.Am ip iq * D.Ap iq iy * D.Ap iy ip - 36 *
      D.C ip ip * D.Am iq iy * D.Ap ip iq * D.Ap iy ip - 9 * D.C ip ip * D.C ip iq * D.C iq iy *
      D.Ap iy ip - 36 * D.C ip ip * D.C ip iy * D.C iq ip * D.Ap iy iq - 9 * D.C ip ip * D.C ip iy *
      D.C iy iq * D.Ap iq ip - 27 * D.C ip iq * D.Am ip iy * D.Ap iq ip * D.Ap iy ip - 36 *
      D.C ip iq * D.Am iq iy * D.Ap ip ip * D.Ap iy ip - 18 * D.C ip iq * D.C ip iy * D.C iq ip *
      D.Ap iy ip - 18 * D.C ip iy * D.Am ip ip * D.Ap ip ip * D.Ap iy ip - 36 * D.C ip iy *
      D.Am ip ip * D.Ap iq ip * D.Ap iy iq - 6 * D.C ip iy * D.Am ip iq * D.Ap iq ip * D.Ap iy ip -
      72 * D.C ip iy * D.Am iq ip * D.Ap iq iq * D.Ap iy iq - 36 * D.C iq ip * D.Am ip iy *
      D.Ap ip ip * D.Ap iy iq - 72 * D.C iq ip * D.Am ip iy * D.Ap ip iq * D.Ap iy ip - 18 *
      D.C iq iy * D.Am ip iq * D.Ap ip ip * D.Ap iy ip - 36 * D.C iy ip * D.Am ip iy *
      D.Ap ip ip ^ 2 - 18 * D.C iy iq * D.Am ip iy * D.Ap ip ip * D.Ap iq ip) / 288 + ci D.ν ^ 3 *
      rs D.ν l 5 * (6 * D.C ip iq * D.Am ip iy * D.Ap iq ip * D.Ap iy ip + 6 * D.C ip iq *
      D.Am iq iy * D.Ap ip ip * D.Ap iy ip + 3 * D.C ip iq * D.Am iq iy * D.Ap iq ip * D.Ap iy iq +
      6 * D.C ip iy * D.Am ip ip * D.Ap ip ip * D.Ap iy ip + 3 * D.C ip iy * D.Am ip ip *
      D.Ap iq ip * D.Ap iy iq + 6 * D.C iq ip * D.Am ip iy * D.Ap ip ip * D.Ap iy iq + 12 *
      D.C iq ip * D.Am ip iy * D.Ap ip iq * D.Ap iy ip + 6 * D.C iq ip * D.Am ip iy * D.Ap iq iq *
      D.Ap iy iq + 3 * D.C iq iq * D.Am ip iy * D.Ap iq ip * D.Ap iy iq + 4 * D.C iq iy *
      D.Am ip iq * D.Ap ip ip * D.Ap iy ip + 2 * D.C iq iy * D.Am ip iq * D.Ap iq ip * D.Ap iy iq +
      6 * D.C iy ip * D.Am ip iy * D.Ap ip ip ^ 2 + 3 * D.C iy ip * D.Am ip iy * D.Ap ip iq *
      D.Ap iq ip + 4 * D.C iy iq * D.Am ip iy * D.Ap ip ip * D.Ap iq ip + 2 * D.C iy iq *
      D.Am ip iy * D.Ap iq ip * D.Ap iq iq - 3 * D.C ip ip * D.Am ip iy * D.Ap iq ip *
      D.Ap iy iq) / 96 + ci D.ν ^ 4 * (63 * D.C ip ip * D.Am ip ip * D.Ap ip iq * D.Ap iq ip + 10 *
      D.C ip ip * D.Am ip iq * D.Ap ip ip * D.Ap iq ip + 54 * D.C ip ip * D.C ip iq * D.C iq ip *
      D.Ap ip ip + 9 * D.C ip ip ^ 2 * D.C ip iq * D.Ap iq ip + 72 * D.C ip ip ^ 2 * D.C iq ip *
      D.Ap ip iq + 66 * D.C ip iq * D.Am ip ip * D.Ap ip ip * D.Ap iq ip + 180 * D.C ip iq *
      D.Am iq ip * D.Ap ip ip * D.Ap iq iq + 180 * D.C ip iq * D.Am iq ip * D.Ap ip iq *
      D.Ap iq ip + 24 * D.C ip iq * D.Am iq iq * D.Ap iq ip * D.Ap iq iq + 54 * D.C ip iq *
      D.C iq ip * D.C iq iq * D.Ap iq iq + 9 * D.C ip iq * D.C iq iq ^ 2 * D.Ap iq ip + 162 *
      D.C iq ip * D.Am ip ip * D.Ap ip iq * D.Ap iq iq + 48 * D.C iq ip * D.Am ip iq *
      D.Ap ip ip ^ 2 + 12 * D.C iq ip * D.Am ip iq * D.Ap iq iq ^ 2 + 288 * D.C iq ip * D.Am iq ip *
      D.Ap ip iq ^ 2 + 108 * D.C iq ip * D.Am iq iq * D.Ap ip ip * D.Ap ip iq + 72 * D.C iq ip *
      D.C iq iq ^ 2 * D.Ap ip iq + 10 * D.C iq iq * D.Am ip iq * D.Ap iq ip * D.Ap iq iq + 54 *
      D.C iq iq * D.Am iq iq * D.Ap ip iq * D.Ap iq ip - 10 * D.C ip ip * D.Am ip iq * D.Ap iq ip *
      D.Ap iq iq - 54 * D.C ip ip * D.Am iq iq * D.Ap ip iq * D.Ap iq ip - 54 * D.C ip ip *
      D.C ip iq * D.C iq ip * D.Ap iq iq - 18 * D.C ip ip * D.C ip iq * D.C iq iq * D.Ap iq ip -
      144 * D.C ip ip * D.C iq ip * D.C iq iq * D.Ap ip iq - 30 * D.C ip iq * D.Am ip ip *
      D.Ap iq ip * D.Ap iq iq - 15 * D.C ip iq * D.Am ip iq * D.Ap iq ip ^ 2 - 54 * D.C ip iq *
      D.Am iq ip * D.Ap ip ip ^ 2 - 90 * D.C ip iq * D.Am iq ip * D.Ap iq iq ^ 2 - 24 * D.C ip iq *
      D.Am iq iq * D.Ap ip ip * D.Ap iq ip - 54 * D.C ip iq * D.C iq ip * D.C iq iq * D.Ap ip ip -
      108 * D.C ip iq * D.C iq ip ^ 2 * D.Ap ip iq - 36 * D.C ip iq ^ 2 * D.C iq ip * D.Ap iq ip -
      90 * D.C iq ip * D.Am ip ip * D.Ap ip ip * D.Ap ip iq - 24 * D.C iq ip * D.Am ip iq *
      D.Ap ip ip * D.Ap iq iq - 114 * D.C iq ip * D.Am ip iq * D.Ap ip iq * D.Ap iq ip - 108 *
      D.C iq ip * D.Am iq iq * D.Ap ip iq * D.Ap iq iq - 63 * D.C iq iq * D.Am ip ip * D.Ap ip iq *
      D.Ap iq ip - 10 * D.C iq iq * D.Am ip iq * D.Ap ip ip * D.Ap iq ip) / 1152, ci D.ν *
      rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * D.C iq iy * D.Am iy ip * D.Ap iy iy ^ 2 / 4 +
      ci D.ν * rs D.ν l (-1) * rs D.ν l 1 ^ 2 * (D.C iy ip * D.Am iy iy * D.Ap iq iy * D.Ap iy iy +
      D.C iy iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iy - D.C ip ip * D.Am iy ip * D.Ap iq iy *
      D.Ap iy iy - D.C iq iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iq - D.C iy ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iq iy - D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iy) / 4 - ci D.ν *
      rs D.ν l (-1) * rs D.ν l 3 ^ 2 * D.C iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip / 4 +
      ci D.ν * rs D.ν l (-1) ^ 2 * rs D.ν l 1 * (D.C iy iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iy -
      D.C ip ip * D.Am iy ip * D.Ap iq iy * D.Ap iy iy - D.C iy iq * D.Am iq ip * D.Ap iq iy *
      D.Ap iy iy) / 4 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 * rs D.ν l 5 * D.C iy ip * D.Am iq iy *
      D.Ap iy iy ^ 2 / 4 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 ^ 2 * (D.C iq iy * D.Am iy iy *
      D.Ap iy ip * D.Ap iy iy + D.C iq iy * D.C iy ip * D.C iy iy * D.Ap iy iy + D.C iy iy *
      D.Am iy iy * D.Ap iq iy * D.Ap iy ip - D.C ip ip * D.Am iy iy * D.Ap iq iy * D.Ap iy ip -
      D.C ip ip * D.C iq iy * D.C iy ip * D.Ap iy iy - D.C ip iy * D.C iq iy * D.C iy ip *
      D.Ap iy ip - D.C iq iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy) / 4 + ci D.ν * rs D.ν l 1 ^ 2 *
      rs D.ν l 3 * (D.C iq iy * D.C iy ip * D.C iy iy * D.Ap iy iy + D.C iy ip * D.Am iy iy *
      D.Ap iq iy * D.Ap iy iy + D.C iy iy * D.Am iy iy * D.Ap iq iy * D.Ap iy ip - D.C ip ip *
      D.Am iy iy * D.Ap iq iy * D.Ap iy ip - D.C ip ip * D.C iq iy * D.C iy ip * D.Ap iy iy -
      D.C iq iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy - D.C iy ip * D.Am ip iy * D.Ap iq iy *
      D.Ap iy ip) / 4 + ci D.ν * rs D.ν l 1 ^ 3 * (D.C ip ip * D.Am iq ip * D.Ap iq iy *
      D.Ap iy iq + D.C ip ip ^ 2 * D.C iy ip * D.Ap iq iy + D.C iq iq * D.Am iq ip * D.Ap iq iy *
      D.Ap iy iq + D.C iy ip * D.Am iq ip * D.Ap ip iq * D.Ap iq iy + D.C iy ip * D.C iy iy ^ 2 *
      D.Ap iq iy - 2 * D.C ip ip * D.C iy ip * D.C iy iy * D.Ap iq iy - D.C ip iy * D.C iy ip ^ 2 *
      D.Ap iq iy - D.C iy ip * D.Am iq iy * D.Ap iq iy * D.Ap iy iq - 2 * D.C iy iy * D.Am iq ip *
      D.Ap iq iy * D.Ap iy iq) / 4 + ci D.ν * rs D.ν l 3 * rs D.ν l 5 ^ 2 * (D.C iy iy *
      D.Am iq iy * D.Ap iy ip * D.Ap iy iy - D.C ip ip * D.Am iq iy * D.Ap iy ip * D.Ap iy iy) / 4 +
      ci D.ν * rs D.ν l 3 ^ 2 * rs D.ν l 5 * (D.C iq iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy +
      D.C iy iy * D.Am iq iy * D.Ap iy ip * D.Ap iy iy - D.C ip ip * D.Am iq iy * D.Ap iy ip *
      D.Ap iy iy) / 4 + ci D.ν * rs D.ν l 3 ^ 3 * (D.C ip ip ^ 2 * D.C iq iy * D.Ap iy ip +
      D.C iq iy * D.Am iq ip * D.Ap ip iq * D.Ap iy ip + D.C iq iy * D.C iy iy ^ 2 * D.Ap iy ip -
      2 * D.C ip ip * D.C iq iy * D.C iy iy * D.Ap iy ip - D.C iq iy * D.Am ip iy *
      D.Ap iy ip ^ 2) / 4 + ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 1 * (2 * D.C iq ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy iy + 2 * D.C iq ip * D.Am iy iq * D.Ap iq iy * D.Ap iy iy + D.C iq iq *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iy + 2 * D.C iq iy * D.Am iy ip * D.Ap iq iq * D.Ap iy iy +
      2 * D.C iy ip * D.Am iy iy * D.Ap iq iq * D.Ap iq iy + 2 * D.C iy iq * D.Am iy ip *
      D.Ap iq iy ^ 2 - D.C ip ip * D.Am iy ip * D.Ap iq iy * D.Ap iy iy - D.C ip iy * D.Am iy ip *
      D.Ap iq ip * D.Ap iy iy - 2 * D.C ip iy * D.Am iy ip * D.Ap iq iy * D.Ap iy ip - D.C iq iy *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iq - 2 * D.C iy ip * D.Am ip ip * D.Ap iq iy * D.Ap iy iy -
      D.C iy ip * D.Am iy ip * D.Ap ip iy * D.Ap iq iy - D.C iy ip * D.Am iy iy * D.Ap ip iy *
      D.Ap iq ip - D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iy) / 16 + ci D.ν ^ 2 *
      rs D.ν l (-1) * rs D.ν l 3 * (2 * D.C iq iy * D.Am iy ip * D.Ap iq iy * D.Ap iy iq -
      D.C iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip) / 16 + ci D.ν ^ 2 * rs D.ν l (-1) ^ 2 *
      (D.C ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iq ip + D.C iy iq * D.Am iq ip * D.Ap ip iy *
      D.Ap iq ip + 2 * D.C iy iy * D.Am iy ip * D.Ap iq iq * D.Ap iq iy - 2 * D.C ip ip *
      D.Am iy ip * D.Ap iq iq * D.Ap iq iy - 2 * D.C iy iq * D.Am iq ip * D.Ap iq iq * D.Ap iq iy -
      D.C iy iy * D.Am iy ip * D.Ap ip iy * D.Ap iq ip) / 16 + ci D.ν ^ 2 * rs D.ν l 1 *
      rs D.ν l 3 * (6 * D.C ip iy * D.Am iy ip * D.Ap iq iy * D.Ap iy ip + 6 * D.C ip iy *
      D.C iq ip * D.C iy ip * D.Ap iy iy + 6 * D.C iq ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip +
      6 * D.C iq ip * D.Am iy iy * D.Ap iq iy * D.Ap iy iq + 6 * D.C iq ip * D.C iq iy * D.C iy iq *
      D.Ap iy iy + 3 * D.C iq iq * D.Am iy iy * D.Ap iq iy * D.Ap iy ip + 3 * D.C iq iq *
      D.C iq iy * D.C iy ip * D.Ap iy iy + 6 * D.C iq iy * D.Am iy ip * D.Ap ip ip * D.Ap iy iy +
      3 * D.C iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iy + 3 * D.C iq iy * D.Am iy iq *
      D.Ap iq iy * D.Ap iy ip + 6 * D.C iq iy * D.Am iy iy * D.Ap iq iq * D.Ap iy ip + 3 *
      D.C iq iy * D.C iy ip * D.C iy iq * D.Ap iq iy + 6 * D.C iq iy * D.C iy ip ^ 2 * D.Ap ip iy +
      6 * D.C iq iy ^ 2 * D.C iy ip * D.Ap iy iq + 3 * D.C iy ip * D.Am iq ip * D.Ap ip iy *
      D.Ap iy iy + 2 * D.C iy ip * D.Am iq iq * D.Ap iq iy * D.Ap iy iy + 6 * D.C iy ip *
      D.Am iq iy * D.Ap iq iq * D.Ap iy iy + 6 * D.C iy ip * D.Am iy iy * D.Ap ip ip * D.Ap iq iy +
      6 * D.C iy iq * D.Am iq iy * D.Ap iq iy * D.Ap iy ip + 3 * D.C iy iq * D.Am iy iy *
      D.Ap iq ip * D.Ap iq iy - 3 * D.C ip ip * D.Am iy iy * D.Ap iq iy * D.Ap iy ip - 3 *
      D.C ip ip * D.C iq iy * D.C iy ip * D.Ap iy iy - 3 * D.C ip iy * D.Am iy iy * D.Ap iq ip *
      D.Ap iy ip - 3 * D.C ip iy * D.C iq iy * D.C iy ip * D.Ap iy ip - 6 * D.C iq iy * D.Am ip ip *
      D.Ap iy ip * D.Ap iy iy - 3 * D.C iq iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy - 3 *
      D.C iy ip * D.Am ip iy * D.Ap iq ip * D.Ap iy iy - 3 * D.C iy ip * D.Am ip iy * D.Ap iq iy *
      D.Ap iy ip) / 48 + ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 5 * (2 * D.C iy ip * D.Am iq iy *
      D.Ap ip iy * D.Ap iy ip + D.C iy ip * D.Am iq iy * D.Ap iq iy * D.Ap iy iq) / 16 +
      ci D.ν ^ 2 * rs D.ν l 1 ^ 2 * (2 * D.C ip ip * D.Am ip ip * D.Ap iq iy * D.Ap iy ip +
      D.C ip ip * D.Am iq ip * D.Ap iq iy * D.Ap iy iq + D.C ip ip * D.C ip iy * D.C iy ip *
      D.Ap iq ip + D.C ip ip ^ 2 * D.C iy ip * D.Ap iq iy + 2 * D.C ip iq * D.Am iq ip *
      D.Ap iq iy * D.Ap iy ip + D.C ip iy * D.Am iq ip * D.Ap iq ip * D.Ap iy iq + 2 * D.C iq ip *
      D.Am ip ip * D.Ap iq iy * D.Ap iy iq + 2 * D.C iq ip * D.C iy ip * D.C iy iy * D.Ap ip iy +
      2 * D.C iq ip * D.C iy iq * D.C iy iy * D.Ap iq iy + D.C iq iq * D.C iy ip * D.C iy iy *
      D.Ap iq iy + 2 * D.C iq iy * D.C iy ip * D.C iy iq * D.Ap iq iy + 2 * D.C iq iy * D.C iy ip *
      D.C iy iy * D.Ap iq iq + D.C iy ip * D.Am iq ip * D.Ap ip iq * D.Ap iq iy + 2 * D.C iy ip *
      D.Am iy ip * D.Ap ip iy * D.Ap iq iy + D.C iy ip * D.Am iy iq * D.Ap iq iy ^ 2 + 2 *
      D.C iy iy * D.Am iy ip * D.Ap ip ip * D.Ap iq iy + D.C iy iy * D.Am iy iq * D.Ap iq ip *
      D.Ap iq iy - 2 * D.C ip ip * D.Am iy ip * D.Ap ip ip * D.Ap iq iy - D.C ip ip * D.Am iy iq *
      D.Ap iq ip * D.Ap iq iy - 2 * D.C ip ip * D.C iq ip * D.C iy ip * D.Ap ip iy - 2 * D.C ip ip *
      D.C iq ip * D.C iy iq * D.Ap iq iy - D.C ip ip * D.C iq iq * D.C iy ip * D.Ap iq iy - 2 *
      D.C ip ip * D.C iq iy * D.C iy ip * D.Ap iq iq - D.C ip ip * D.C iy ip * D.C iy iy *
      D.Ap iq iy - 2 * D.C ip iq * D.C iq ip * D.C iy ip * D.Ap iq iy - D.C ip iy * D.C iy ip *
      D.C iy iy * D.Ap iq ip - D.C ip iy * D.C iy ip ^ 2 * D.Ap iq iy - 2 * D.C iq ip * D.Am iq ip *
      D.Ap ip iy * D.Ap iy iq - 2 * D.C iq ip * D.Am iq iq * D.Ap iq iy * D.Ap iy iq - 2 *
      D.C iq iy * D.Am iq ip * D.Ap iq iq * D.Ap iy iq - D.C iy ip * D.Am ip iq * D.Ap iq ip *
      D.Ap iq iy - 2 * D.C iy ip * D.Am ip iy * D.Ap iq iy * D.Ap iy ip - D.C iy ip * D.Am iq iy *
      D.Ap iq iy * D.Ap iy iq - 2 * D.C iy iq * D.Am iq ip * D.Ap iq iq * D.Ap iq iy - 2 *
      D.C iy iy * D.Am ip ip * D.Ap iq iy * D.Ap iy ip - D.C iy iy * D.Am iq ip * D.Ap iq iy *
      D.Ap iy iq) / 16 + ci D.ν ^ 2 * rs D.ν l 3 * rs D.ν l 5 * (3 * D.C ip iy * D.Am iq ip *
      D.Ap iy ip * D.Ap iy iy + 6 * D.C ip iy * D.Am iq iy * D.Ap iy ip ^ 2 + 6 * D.C iq ip *
      D.Am ip iy * D.Ap iy ip * D.Ap iy iy + 6 * D.C iq ip * D.Am iq iy * D.Ap iy iq * D.Ap iy iy +
      3 * D.C iq iq * D.Am iq iy * D.Ap iy ip * D.Ap iy iy + 2 * D.C iq iy * D.Am iq iq *
      D.Ap iy ip * D.Ap iy iy + 3 * D.C iq iy * D.Am iq iy * D.Ap iy ip * D.Ap iy iq + 6 *
      D.C iq iy * D.Am iy iy * D.Ap ip ip * D.Ap iy ip + 3 * D.C iq iy * D.Am iy iy * D.Ap iq ip *
      D.Ap iy iq + 6 * D.C iy ip * D.Am iq iy * D.Ap ip ip * D.Ap iy iy + 3 * D.C iy ip *
      D.Am iq iy * D.Ap ip iy * D.Ap iy ip + 3 * D.C iy iq * D.Am iq iy * D.Ap iq ip * D.Ap iy iy +
      2 * D.C iy iq * D.Am iq iy * D.Ap iq iy * D.Ap iy ip - 3 * D.C ip ip * D.Am iq iy *
      D.Ap iy ip * D.Ap iy iy) / 48 + ci D.ν ^ 2 * rs D.ν l 3 ^ 2 * (3 * D.C ip ip * D.Am ip iy *
      D.Ap iq ip * D.Ap iy ip + 3 * D.C ip ip ^ 2 * D.C iq iy * D.Ap iy ip + 6 * D.C ip iy *
      D.C iq ip * D.C iy iy * D.Ap iy ip + 6 * D.C ip iy * D.C iq iy * D.C iy ip * D.Ap iy ip + 6 *
      D.C iq ip * D.C iq iy * D.C iy iy * D.Ap iy iq + 3 * D.C iq iq * D.C iq iy * D.C iy iy *
      D.Ap iy ip + 3 * D.C iq iy * D.Am iq ip * D.Ap ip iq * D.Ap iy ip + 6 * D.C iq iy *
      D.Am iq iy * D.Ap iy ip * D.Ap iy iq + 3 * D.C iq iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip +
      2 * D.C iq iy * D.Am iy iq * D.Ap iq iy * D.Ap iy ip + 6 * D.C iq iy * D.C iy ip * D.C iy iy *
      D.Ap ip ip + 3 * D.C iq iy * D.C iy iq * D.C iy iy * D.Ap iq ip + 3 * D.C iq iy ^ 2 *
      D.C iy iq * D.Ap iy ip + 3 * D.C iy iy * D.Am iq ip * D.Ap ip iy * D.Ap iy ip + 2 *
      D.C iy iy * D.Am iq iq * D.Ap iq iy * D.Ap iy ip + 6 * D.C iy iy * D.Am iq iy * D.Ap iq iq *
      D.Ap iy ip - 3 * D.C ip ip * D.Am iq ip * D.Ap ip iy * D.Ap iy ip - 2 * D.C ip ip *
      D.Am iq iq * D.Ap iq iy * D.Ap iy ip - 6 * D.C ip ip * D.Am iq iy * D.Ap iq iq * D.Ap iy ip -
      6 * D.C ip ip * D.C ip iy * D.C iq ip * D.Ap iy ip - 6 * D.C ip ip * D.C iq ip * D.C iq iy *
      D.Ap iy iq - 3 * D.C ip ip * D.C iq iq * D.C iq iy * D.Ap iy ip - 6 * D.C ip ip * D.C iq iy *
      D.C iy ip * D.Ap ip ip - 3 * D.C ip ip * D.C iq iy * D.C iy iq * D.Ap iq ip - 3 * D.C ip ip *
      D.C iq iy * D.C iy iy * D.Ap iy ip - 6 * D.C ip iq * D.C iq ip * D.C iq iy * D.Ap iy ip - 3 *
      D.C iq iy * D.Am ip iq * D.Ap iq ip * D.Ap iy ip - 3 * D.C iq iy * D.Am ip iy *
      D.Ap iy ip ^ 2 - 6 * D.C iq iy * D.Am iq ip * D.Ap iq iq * D.Ap iy iq - 3 * D.C iy iy *
      D.Am ip iy * D.Ap iq ip * D.Ap iy ip) / 48 + ci D.ν ^ 2 * rs D.ν l 5 ^ 2 * (2 * D.C iy iy *
      D.Am iq iy * D.Ap ip ip * D.Ap iy ip + D.C iy iy * D.Am iq iy * D.Ap iq ip * D.Ap iy iq - 2 *
      D.C ip ip * D.Am iq iy * D.Ap ip ip * D.Ap iy ip - D.C ip ip * D.Am iq iy * D.Ap iq ip *
      D.Ap iy iq) / 16 + ci D.ν ^ 3 * rs D.ν l (-1) * (2 * D.C ip ip * D.Am iy ip * D.Ap ip iy *
      D.Ap iq ip + 2 * D.C ip iy * D.Am iy ip * D.Ap ip ip * D.Ap iq ip + 4 * D.C iq ip *
      D.Am iy ip * D.Ap ip iq * D.Ap iq iy + 4 * D.C iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy +
      6 * D.C iq iq * D.Am iy ip * D.Ap iq iq * D.Ap iq iy + D.C iq iy * D.Am iy ip * D.Ap ip iq *
      D.Ap iq ip + 2 * D.C iy ip * D.Am ip ip * D.Ap ip iy * D.Ap iq ip + D.C iy iq * D.Am iq ip *
      D.Ap ip iy * D.Ap iq ip - 6 * D.C ip ip * D.Am iy ip * D.Ap iq iq * D.Ap iq iy - 2 *
      D.C ip iq * D.Am iy ip * D.Ap iq ip * D.Ap iq iy - 4 * D.C ip iy * D.Am iy ip * D.Ap iq ip *
      D.Ap iq iq - 6 * D.C iq ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iy - 6 * D.C iq ip *
      D.Am iy ip * D.Ap ip iy * D.Ap iq iq - 2 * D.C iq ip * D.Am iy iq * D.Ap ip iy * D.Ap iq ip -
      2 * D.C iq iq * D.Am iy ip * D.Ap ip iy * D.Ap iq ip - 6 * D.C iq iy * D.Am iy ip *
      D.Ap iq iq ^ 2 - 4 * D.C iy ip * D.Am ip ip * D.Ap iq iq * D.Ap iq iy - 6 * D.C iy iq *
      D.Am iq ip * D.Ap iq iq * D.Ap iq iy) / 64 + ci D.ν ^ 3 * rs D.ν l 1 * (6 * D.C ip ip *
      D.Am ip ip * D.Ap iq iy * D.Ap iy ip + 3 * D.C ip ip * D.Am iq ip * D.Ap iq iy * D.Ap iy iq +
      6 * D.C ip ip * D.C ip iy * D.C iy ip * D.Ap iq ip + 3 * D.C ip ip ^ 2 * D.C iy ip *
      D.Ap iq iy + 6 * D.C ip iq * D.Am iy ip * D.Ap iq ip * D.Ap iq iy + 6 * D.C ip iy *
      D.Am ip ip * D.Ap iq ip * D.Ap iy ip + 3 * D.C ip iy * D.Am iq ip * D.Ap iq ip * D.Ap iy iq +
      6 * D.C iq ip * D.Am ip ip * D.Ap iq iy * D.Ap iy iq + 12 * D.C iq ip * D.Am iy ip *
      D.Ap ip ip * D.Ap ip iy + 12 * D.C iq ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iy + 6 *
      D.C iq ip * D.Am iy iq * D.Ap ip ip * D.Ap iq iy + 6 * D.C iq ip * D.Am iy iq * D.Ap ip iy *
      D.Ap iq ip + 6 * D.C iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iq iy + 6 * D.C iq ip *
      D.C iq iq * D.C iy ip * D.Ap ip iy + 18 * D.C iq ip * D.C iq iq * D.C iy iq * D.Ap iq iy +
      12 * D.C iq ip * D.C iq iy * D.C iy ip * D.Ap ip iq + 12 * D.C iq ip * D.C iq iy * D.C iy iq *
      D.Ap iq iq + 12 * D.C iq ip ^ 2 * D.C iy iq * D.Ap ip iy + 6 * D.C iq iq * D.Am iy ip *
      D.Ap ip ip * D.Ap iq iy + 6 * D.C iq iq * D.Am iy iq * D.Ap iq ip * D.Ap iq iy + 18 *
      D.C iq iq * D.C iq iy * D.C iy ip * D.Ap iq iq + 3 * D.C iq iq ^ 2 * D.C iy ip * D.Ap iq iy +
      12 * D.C iq iy * D.Am iy ip * D.Ap ip ip * D.Ap iq iq + 6 * D.C iq iy * D.Am iy iq *
      D.Ap iq ip * D.Ap iq iq + 6 * D.C iy ip * D.Am ip iy * D.Ap ip ip * D.Ap iq ip + 6 *
      D.C iy ip * D.Am iq ip * D.Ap ip ip * D.Ap ip iy + 6 * D.C iy ip * D.Am iq ip * D.Ap ip iq *
      D.Ap iq iy + 12 * D.C iy ip * D.Am iq ip * D.Ap ip iy * D.Ap iq iq + 4 * D.C iy ip *
      D.Am iq iq * D.Ap ip iy * D.Ap iq ip + 8 * D.C iy ip * D.Am iq iq * D.Ap iq iq * D.Ap iq iy +
      3 * D.C iy ip * D.Am iq iy * D.Ap ip iq * D.Ap iq ip + 12 * D.C iy iq * D.Am iq ip *
      D.Ap ip ip * D.Ap iq iy + 6 * D.C iy iq * D.Am iq iq * D.Ap iq ip * D.Ap iq iy - 6 *
      D.C ip ip * D.Am iy ip * D.Ap ip ip * D.Ap iq iy - 6 * D.C ip ip * D.Am iy iq * D.Ap iq ip *
      D.Ap iq iy - 6 * D.C ip ip * D.C iq ip * D.C iy ip * D.Ap ip iy - 18 * D.C ip ip * D.C iq ip *
      D.C iy iq * D.Ap iq iy - 6 * D.C ip ip * D.C iq iq * D.C iy ip * D.Ap iq iy - 18 * D.C ip ip *
      D.C iq iy * D.C iy ip * D.Ap iq iq - 6 * D.C ip iq * D.Am iq ip * D.Ap iq iy * D.Ap iy ip -
      6 * D.C ip iq * D.C iq iy * D.C iy ip * D.Ap iq ip - 6 * D.C ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iq ip - 3 * D.C ip iy * D.Am iy iq * D.Ap iq ip ^ 2 - 18 * D.C ip iy * D.C iq ip *
      D.C iy ip * D.Ap ip ip - 18 * D.C ip iy * D.C iq ip * D.C iy ip * D.Ap iq iq - 6 * D.C ip iy *
      D.C iq ip * D.C iy iq * D.Ap iq ip - 6 * D.C ip iy * D.C iq iq * D.C iy ip * D.Ap iq ip - 12 *
      D.C iq ip * D.Am ip ip * D.Ap ip iy * D.Ap iy ip - 12 * D.C iq ip * D.Am ip iq * D.Ap iq iy *
      D.Ap iy ip - 18 * D.C iq ip * D.Am iq ip * D.Ap ip iy * D.Ap iy iq - 6 * D.C iq ip *
      D.Am iq iq * D.Ap iq iy * D.Ap iy iq - 6 * D.C iq iq * D.Am ip ip * D.Ap iq iy * D.Ap iy ip -
      3 * D.C iq iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq - 12 * D.C iq iy * D.Am ip ip *
      D.Ap iq iq * D.Ap iy ip - 18 * D.C iq iy * D.Am iq ip * D.Ap iq iq * D.Ap iy iq - 6 *
      D.C iy ip * D.Am ip ip * D.Ap ip iy * D.Ap iq ip - 6 * D.C iy ip * D.Am ip iq * D.Ap iq ip *
      D.Ap iq iy - 12 * D.C iy ip * D.Am ip iy * D.Ap iq ip * D.Ap iq iq - 18 * D.C iy ip *
      D.Am iq iy * D.Ap iq iq ^ 2 - 12 * D.C iy iq * D.Am ip ip * D.Ap iq ip * D.Ap iq iy - 18 *
      D.C iy iq * D.Am iq ip * D.Ap iq iq * D.Ap iq iy) / 192 + ci D.ν ^ 3 * rs D.ν l 3 * (18 *
      D.C ip ip * D.Am ip iy * D.Ap iq ip * D.Ap iy ip + 9 * D.C ip ip ^ 2 * D.C iq iy *
      D.Ap iy ip + 6 * D.C ip iq * D.Am iq ip * D.Ap iq iy * D.Ap iy ip + 18 * D.C ip iq *
      D.C iq iy * D.C iy ip * D.Ap iq ip + 18 * D.C ip iy * D.Am iq ip * D.Ap ip ip * D.Ap iy ip +
      36 * D.C ip iy * D.Am iq ip * D.Ap iq iq * D.Ap iy ip + 12 * D.C ip iy * D.Am iq iq *
      D.Ap iq ip * D.Ap iy ip + 18 * D.C ip iy * D.C iq ip * D.C iq iq * D.Ap iy ip + 36 *
      D.C ip iy * D.C iq ip * D.C iy ip * D.Ap ip ip + 18 * D.C ip iy * D.C iq ip * D.C iy iq *
      D.Ap iq ip + 36 * D.C ip iy * D.C iq ip ^ 2 * D.Ap iy iq + 18 * D.C iq ip * D.Am ip ip *
      D.Ap ip iy * D.Ap iy ip + 12 * D.C iq ip * D.Am ip iq * D.Ap iq iy * D.Ap iy ip + 18 *
      D.C iq ip * D.Am iq ip * D.Ap ip iy * D.Ap iy iq + 6 * D.C iq ip * D.Am iq iq * D.Ap ip iy *
      D.Ap iy ip + 12 * D.C iq ip * D.Am iq iq * D.Ap iq iy * D.Ap iy iq + 36 * D.C iq ip *
      D.Am iq iy * D.Ap ip iq * D.Ap iy ip + 36 * D.C iq ip * D.Am iq iy * D.Ap iq iq * D.Ap iy iq +
      54 * D.C iq ip * D.C iq iq * D.C iq iy * D.Ap iy iq + 36 * D.C iq ip * D.C iq iy * D.C iy ip *
      D.Ap ip iq + 18 * D.C iq ip * D.C iq iy * D.C iy iq * D.Ap ip ip + 18 * D.C iq ip *
      D.C iq iy * D.C iy iq * D.Ap iq iq + 9 * D.C iq iq * D.Am iq ip * D.Ap ip iy * D.Ap iy ip +
      10 * D.C iq iq * D.Am iq iq * D.Ap iq iy * D.Ap iy ip + 54 * D.C iq iq * D.Am iq iy *
      D.Ap iq iq * D.Ap iy ip + 18 * D.C iq iq * D.C iq iy * D.C iy ip * D.Ap ip ip + 18 *
      D.C iq iq * D.C iq iy * D.C iy iq * D.Ap iq ip + 9 * D.C iq iq ^ 2 * D.C iq iy * D.Ap iy ip +
      36 * D.C iq iy * D.Am iq ip * D.Ap ip ip * D.Ap iy iq + 18 * D.C iq iy * D.Am iq ip *
      D.Ap ip iq * D.Ap iy ip + 18 * D.C iq iy * D.Am iq iq * D.Ap iq ip * D.Ap iy iq + 24 *
      D.C iq iy * D.Am iq iq * D.Ap iq iq * D.Ap iy ip + 18 * D.C iq iy * D.Am iy ip *
      D.Ap ip ip ^ 2 + 9 * D.C iq iy * D.Am iy ip * D.Ap ip iq * D.Ap iq ip + 12 * D.C iq iy *
      D.Am iy iq * D.Ap ip ip * D.Ap iq ip + 6 * D.C iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iq iq +
      18 * D.C iy ip * D.Am iq ip * D.Ap ip ip * D.Ap ip iy + 12 * D.C iy ip * D.Am iq iq *
      D.Ap ip ip * D.Ap iq iy + 36 * D.C iy ip * D.Am iq iy * D.Ap ip ip * D.Ap iq iq + 9 *
      D.C iy iq * D.Am iq ip * D.Ap ip iy * D.Ap iq ip + 6 * D.C iy iq * D.Am iq iq * D.Ap iq ip *
      D.Ap iq iy + 18 * D.C iy iq * D.Am iq iy * D.Ap iq ip * D.Ap iq iq - 9 * D.C ip ip *
      D.Am iq ip * D.Ap ip iy * D.Ap iy ip - 10 * D.C ip ip * D.Am iq iq * D.Ap iq iy * D.Ap iy ip -
      54 * D.C ip ip * D.Am iq iy * D.Ap iq iq * D.Ap iy ip - 18 * D.C ip ip * D.C ip iy *
      D.C iq ip * D.Ap iy ip - 54 * D.C ip ip * D.C iq ip * D.C iq iy * D.Ap iy iq - 18 *
      D.C ip ip * D.C iq iq * D.C iq iy * D.Ap iy ip - 18 * D.C ip ip * D.C iq iy * D.C iy ip *
      D.Ap ip ip - 18 * D.C ip ip * D.C iq iy * D.C iy iq * D.Ap iq ip - 18 * D.C ip iq *
      D.Am iq iy * D.Ap iq ip * D.Ap iy ip - 18 * D.C ip iy * D.Am ip ip * D.Ap iq ip * D.Ap iy ip -
      54 * D.C iq ip * D.Am ip iy * D.Ap ip ip * D.Ap iy ip - 18 * D.C iq ip * D.Am ip iy *
      D.Ap iq ip * D.Ap iy iq - 54 * D.C iq ip * D.Am ip iy * D.Ap iq iq * D.Ap iy ip - 18 *
      D.C iq iq * D.Am ip iy * D.Ap iq ip * D.Ap iy ip - 36 * D.C iq iy * D.Am ip ip * D.Ap iq ip *
      D.Ap iy iq - 18 * D.C iq iy * D.Am ip iq * D.Ap iq ip * D.Ap iy ip - 54 * D.C iq iy *
      D.Am iq ip * D.Ap iq iq * D.Ap iy iq - 18 * D.C iy ip * D.Am ip iy * D.Ap ip ip * D.Ap iq ip -
      9 * D.C iy iq * D.Am ip iy * D.Ap iq ip ^ 2) / 576 + ci D.ν ^ 3 * rs D.ν l 5 * (6 *
      D.C ip iq * D.Am iq iy * D.Ap iq ip * D.Ap iy ip + 6 * D.C ip iy * D.Am iq ip * D.Ap ip ip *
      D.Ap iy ip + 3 * D.C ip iy * D.Am iq ip * D.Ap iq ip * D.Ap iy iq + 12 * D.C iq ip *
      D.Am ip iy * D.Ap ip ip * D.Ap iy ip + 6 * D.C iq ip * D.Am ip iy * D.Ap iq ip * D.Ap iy iq +
      6 * D.C iq ip * D.Am iq iy * D.Ap ip ip * D.Ap iy iq + 12 * D.C iq ip * D.Am iq iy *
      D.Ap ip iq * D.Ap iy ip + 6 * D.C iq ip * D.Am iq iy * D.Ap iq iq * D.Ap iy iq + 6 *
      D.C iq iq * D.Am iq iy * D.Ap ip ip * D.Ap iy ip + 6 * D.C iq iq * D.Am iq iy * D.Ap iq ip *
      D.Ap iy iq + 4 * D.C iq iy * D.Am iq iq * D.Ap ip ip * D.Ap iy ip + 2 * D.C iq iy *
      D.Am iq iq * D.Ap iq ip * D.Ap iy iq + 6 * D.C iy ip * D.Am iq iy * D.Ap ip ip ^ 2 + 3 *
      D.C iy ip * D.Am iq iy * D.Ap ip iq * D.Ap iq ip + 4 * D.C iy iq * D.Am iq iy * D.Ap ip ip *
      D.Ap iq ip + 2 * D.C iy iq * D.Am iq iy * D.Ap iq ip * D.Ap iq iq - 6 * D.C ip ip *
      D.Am iq iy * D.Ap ip ip * D.Ap iy ip - 6 * D.C ip ip * D.Am iq iy * D.Ap iq ip *
      D.Ap iy iq) / 192 + ci D.ν ^ 4 * (108 * D.C ip ip * D.Am ip ip * D.Ap iq ip * D.Ap iq iq +
      27 * D.C ip ip * D.Am ip iq * D.Ap iq ip ^ 2 + 126 * D.C ip ip * D.Am iq ip * D.Ap iq iq ^ 2 +
      36 * D.C ip ip * D.C ip iq * D.C iq ip * D.Ap iq ip + 18 * D.C ip ip ^ 2 * D.C iq ip *
      D.Ap ip ip + 126 * D.C ip ip ^ 2 * D.C iq ip * D.Ap iq iq + 27 * D.C ip ip ^ 2 * D.C iq iq *
      D.Ap iq ip + 18 * D.C ip iq * D.Am ip ip * D.Ap iq ip ^ 2 + 12 * D.C ip iq * D.Am iq ip *
      D.Ap ip ip * D.Ap iq ip + 132 * D.C ip iq * D.Am iq ip * D.Ap iq ip * D.Ap iq iq + 36 *
      D.C iq ip * D.Am ip ip * D.Ap ip ip ^ 2 + 108 * D.C iq ip * D.Am ip ip * D.Ap iq iq ^ 2 +
      252 * D.C iq ip * D.Am iq ip * D.Ap ip ip * D.Ap ip iq + 36 * D.C iq ip * D.Am iq ip *
      D.Ap ip iq * D.Ap iq iq + 48 * D.C iq ip * D.Am iq iq * D.Ap ip ip * D.Ap iq iq + 12 *
      D.C iq ip * D.Am iq iq * D.Ap ip ip ^ 2 + 84 * D.C iq ip * D.Am iq iq * D.Ap ip iq *
      D.Ap iq ip + 18 * D.C iq ip * D.C iq iq ^ 2 * D.Ap ip ip + 126 * D.C iq ip * D.C iq iq ^ 2 *
      D.Ap iq iq + 108 * D.C iq ip ^ 2 * D.C iq iq * D.Ap ip iq + 108 * D.C iq iq * D.Am iq ip *
      D.Ap ip ip * D.Ap iq iq + 18 * D.C iq iq * D.Am iq ip * D.Ap ip ip ^ 2 + 36 * D.C iq iq *
      D.Am iq ip * D.Ap ip iq * D.Ap iq ip + 20 * D.C iq iq * D.Am iq iq * D.Ap ip ip * D.Ap iq ip +
      88 * D.C iq iq * D.Am iq iq * D.Ap iq ip * D.Ap iq iq + 9 * D.C iq iq ^ 3 * D.Ap iq ip - 108 *
      D.C ip ip * D.Am iq ip * D.Ap ip ip * D.Ap iq iq - 18 * D.C ip ip * D.Am iq ip *
      D.Ap ip ip ^ 2 - 36 * D.C ip ip * D.Am iq ip * D.Ap ip iq * D.Ap iq ip - 20 * D.C ip ip *
      D.Am iq iq * D.Ap ip ip * D.Ap iq ip - 88 * D.C ip ip * D.Am iq iq * D.Ap iq ip * D.Ap iq iq -
      36 * D.C ip ip * D.C iq ip * D.C iq iq * D.Ap ip ip - 252 * D.C ip ip * D.C iq ip *
      D.C iq iq * D.Ap iq iq - 108 * D.C ip ip * D.C iq ip ^ 2 * D.Ap ip iq - 27 * D.C ip ip *
      D.C iq iq ^ 2 * D.Ap iq ip - 9 * D.C ip ip ^ 3 * D.Ap iq ip - 6 * D.C ip iq * D.Am iq iq *
      D.Ap iq ip ^ 2 - 36 * D.C ip iq * D.C iq ip * D.C iq iq * D.Ap iq ip - 72 * D.C ip iq *
      D.C iq ip ^ 2 * D.Ap ip ip - 72 * D.C ip iq * D.C iq ip ^ 2 * D.Ap iq iq - 108 * D.C iq ip *
      D.Am ip ip * D.Ap ip iq * D.Ap iq ip - 12 * D.C iq ip * D.Am ip iq * D.Ap ip ip * D.Ap iq ip -
      132 * D.C iq ip * D.Am ip iq * D.Ap iq ip * D.Ap iq iq - 60 * D.C iq ip * D.Am iq iq *
      D.Ap iq iq ^ 2 - 108 * D.C iq iq * D.Am ip ip * D.Ap iq ip * D.Ap iq iq - 27 * D.C iq iq *
      D.Am ip iq * D.Ap iq ip ^ 2 - 126 * D.C iq iq * D.Am iq ip *
      D.Ap iq iq ^ 2) / 2304] ![ci D.ν * rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 * (2 * D.C iq ip *
      D.Am iy iq * D.Ap iy iy ^ 2 + 2 * D.C iq iy * D.Am iy ip * D.Ap iy iq * D.Ap iy iy + 2 *
      D.C iy ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iy + 2 * D.C iy ip * D.Am iy iy * D.Ap iq iy *
      D.Ap iy iq + 3 * D.C iy iq * D.Am iy ip * D.Ap iq iy * D.Ap iy iy - 2 * D.C ip iy *
      D.Am iy ip * D.Ap iy ip * D.Ap iy iy - 2 * D.C iy ip * D.Am ip ip * D.Ap iy iy ^ 2) / 4 +
      ci D.ν * rs D.ν l (-1) * rs D.ν l 3 ^ 2 * (2 * D.C ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy ip + 2 * D.C iy ip * D.Am ip ip * D.Ap ip iy * D.Ap iy ip + 2 * D.C iy iy *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iq - 2 * D.C ip ip * D.Am iy ip * D.Ap iq iy * D.Ap iy iq -
      2 * D.C ip iq * D.Am iy ip * D.Ap iq iy * D.Ap iy ip - 2 * D.C iq ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy iq - 2 * D.C iq ip * D.Am iy iq * D.Ap ip iy * D.Ap iy ip - 2 *
      D.C iq iy * D.Am iy ip * D.Ap iq iq * D.Ap iy iq - 2 * D.C iy ip * D.Am iy ip * D.Ap ip ip *
      D.Ap ip iy - 2 * D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq - D.C iy iq * D.Am iy ip *
      D.Ap ip iy * D.Ap iq ip) / 4 + ci D.ν * rs D.ν l (-1) ^ 2 * rs D.ν l 3 * (D.C iy iy *
      D.Am iy ip * D.Ap iq iy * D.Ap iy iq - D.C ip ip * D.Am iy ip * D.Ap iq iy * D.Ap iy iq -
      D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq) / 2 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 *
      rs D.ν l 5 * (2 * D.C iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip + D.C iy ip * D.Am iy iy *
      D.Ap iq iy * D.Ap iy iq) / 4 + ci D.ν * rs D.ν l 1 * rs D.ν l 3 ^ 2 * (6 * D.C ip ip *
      D.Am ip ip * D.Ap iy ip * D.Ap iy iy + 6 * D.C ip iq * D.Am iq ip * D.Ap iy ip * D.Ap iy iy +
      6 * D.C ip iy * D.Am ip ip * D.Ap iy ip ^ 2 + 6 * D.C ip iy * D.Am iy ip * D.Ap iy ip *
      D.Ap iy iy + 6 * D.C ip iy * D.C iy ip ^ 2 * D.Ap iy iy + 6 * D.C iq ip * D.Am ip ip *
      D.Ap iy iq * D.Ap iy iy + 6 * D.C iq ip * D.Am iy iy * D.Ap iy iq * D.Ap iy iy + 6 *
      D.C iq ip * D.C iy iq * D.C iy iy * D.Ap iy iy + 3 * D.C iq iy * D.Am iy iq * D.Ap iy ip *
      D.Ap iy iy + 6 * D.C iq iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iq + 3 * D.C iq iy *
      D.C iy ip * D.C iy iq * D.Ap iy iy + 6 * D.C iq iy * D.C iy ip * D.C iy iy * D.Ap iy iq + 6 *
      D.C iy ip * D.Am ip iy * D.Ap ip ip * D.Ap iy ip + 6 * D.C iy ip * D.Am iq iy * D.Ap iy iq *
      D.Ap iy iy + 3 * D.C iy ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iy + 2 * D.C iy ip *
      D.Am iy iq * D.Ap iq iy * D.Ap iy iy + 6 * D.C iy ip * D.Am iy iy * D.Ap ip ip * D.Ap iy iy +
      6 * D.C iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip + 3 * D.C iy ip * D.C iy iq * D.C iy iy *
      D.Ap iq iy + 6 * D.C iy ip ^ 2 * D.C iy iy * D.Ap ip iy + 6 * D.C iy iq * D.Am iq iy *
      D.Ap iy ip * D.Ap iy iy + 3 * D.C iy iq * D.Am iy iy * D.Ap iq ip * D.Ap iy iy + 3 *
      D.C iy iq * D.Am iy iy * D.Ap iq iy * D.Ap iy ip + 6 * D.C iy iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy iy + 3 * D.C iy iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iy - 6 * D.C ip ip *
      D.Am iy ip * D.Ap ip ip * D.Ap iy iy - 3 * D.C ip ip * D.Am iy iq * D.Ap iq ip * D.Ap iy iy -
      6 * D.C ip ip * D.C iq ip * D.C iy iq * D.Ap iy iy - 6 * D.C ip ip * D.C iq iy * D.C iy ip *
      D.Ap iy iq - 3 * D.C ip ip * D.C iy ip * D.C iy iq * D.Ap iq iy - 6 * D.C ip ip *
      D.C iy ip ^ 2 * D.Ap ip iy - 6 * D.C ip iq * D.C iq ip * D.C iy ip * D.Ap iy iy - 6 *
      D.C ip iq * D.C iq iy * D.C iy ip * D.Ap iy ip - 6 * D.C ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy ip - 3 * D.C ip iy * D.Am iy iq * D.Ap iq ip * D.Ap iy ip - 6 * D.C ip iy *
      D.C iq ip * D.C iy ip * D.Ap iy iq - 6 * D.C ip iy * D.C iq ip * D.C iy iq * D.Ap iy ip - 3 *
      D.C ip iy * D.C iy ip * D.C iy iq * D.Ap iq ip - 6 * D.C ip iy * D.C iy ip ^ 2 * D.Ap ip ip -
      6 * D.C iq ip * D.Am iq iq * D.Ap iy iq * D.Ap iy iy - 6 * D.C iq iy * D.Am iq ip *
      D.Ap iy iq ^ 2 - 6 * D.C iy ip * D.Am ip ip * D.Ap ip iy * D.Ap iy ip - 3 * D.C iy ip *
      D.Am ip iq * D.Ap iq ip * D.Ap iy iy - 3 * D.C iy ip * D.Am ip iq * D.Ap iq iy * D.Ap iy ip -
      6 * D.C iy ip * D.Am iq ip * D.Ap ip iy * D.Ap iy iq - 6 * D.C iy ip * D.Am iq iy *
      D.Ap iq iq * D.Ap iy iq - 6 * D.C iy iq * D.Am iq ip * D.Ap iq iq * D.Ap iy iy - 3 *
      D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq - 6 * D.C iy iy * D.Am ip ip * D.Ap iy ip *
      D.Ap iy iy) / 12 + ci D.ν * rs D.ν l 1 ^ 2 * rs D.ν l 3 * (2 * D.C ip ip * D.Am ip ip *
      D.Ap iy ip * D.Ap iy iy + 2 * D.C ip iq * D.Am iq ip * D.Ap iy ip * D.Ap iy iy + 2 *
      D.C iq ip * D.Am ip ip * D.Ap iy iq * D.Ap iy iy + 2 * D.C iq ip * D.C iy iq * D.C iy iy *
      D.Ap iy iy + 2 * D.C iq iy * D.C iy ip * D.C iy iq * D.Ap iy iy + 2 * D.C iq iy * D.C iy ip *
      D.C iy iy * D.Ap iy iq + 2 * D.C iy ip * D.Am iy ip * D.Ap ip iy * D.Ap iy iy + D.C iy ip *
      D.Am iy iq * D.Ap iq iy * D.Ap iy iy + D.C iy ip * D.C iy iq * D.C iy iy * D.Ap iq iy + 2 *
      D.C iy ip ^ 2 * D.C iy iy * D.Ap ip iy + 2 * D.C iy iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy iy + D.C iy iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iy - 2 * D.C ip ip * D.Am iy ip *
      D.Ap ip ip * D.Ap iy iy - D.C ip ip * D.Am iy iq * D.Ap iq ip * D.Ap iy iy - 2 * D.C ip ip *
      D.C iq ip * D.C iy iq * D.Ap iy iy - 2 * D.C ip ip * D.C iq iy * D.C iy ip * D.Ap iy iq -
      D.C ip ip * D.C iy ip * D.C iy iq * D.Ap iq iy - 2 * D.C ip ip * D.C iy ip ^ 2 * D.Ap ip iy -
      2 * D.C ip iq * D.C iq ip * D.C iy ip * D.Ap iy iy - 2 * D.C iq ip * D.Am iq iq * D.Ap iy iq *
      D.Ap iy iy - 2 * D.C iq iy * D.Am iq ip * D.Ap iy iq ^ 2 - D.C iy ip * D.Am ip iq *
      D.Ap iq ip * D.Ap iy iy - 2 * D.C iy ip * D.Am ip iy * D.Ap iy ip * D.Ap iy iy - 2 *
      D.C iy ip * D.Am iq ip * D.Ap ip iy * D.Ap iy iq - 2 * D.C iy iq * D.Am iq ip * D.Ap iq iq *
      D.Ap iy iy - D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq - 2 * D.C iy iy * D.Am ip ip *
      D.Ap iy ip * D.Ap iy iy) / 4 + ci D.ν * rs D.ν l 3 * rs D.ν l 5 ^ 2 * (2 * D.C iy iy *
      D.Am iy iy * D.Ap ip ip * D.Ap iy ip + D.C iy iy * D.Am iy iy * D.Ap iq ip * D.Ap iy iq - 2 *
      D.C ip ip * D.Am iy iy * D.Ap ip ip * D.Ap iy ip - D.C ip ip * D.Am iy iy * D.Ap iq ip *
      D.Ap iy iq) / 4 + ci D.ν * rs D.ν l 3 ^ 2 * rs D.ν l 5 * (3 * D.C ip iy * D.Am iy ip *
      D.Ap iy ip * D.Ap iy iy + 6 * D.C ip iy * D.Am iy iy * D.Ap iy ip ^ 2 + 6 * D.C iq ip *
      D.Am iy iy * D.Ap iy iq * D.Ap iy iy + 2 * D.C iq iy * D.Am iy iq * D.Ap iy ip * D.Ap iy iy +
      3 * D.C iq iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iq + 6 * D.C iy ip * D.Am ip iy *
      D.Ap iy ip * D.Ap iy iy + 6 * D.C iy ip * D.Am iy iy * D.Ap ip ip * D.Ap iy iy + 3 *
      D.C iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip + 3 * D.C iy iq * D.Am iq iy * D.Ap iy ip *
      D.Ap iy iy + 3 * D.C iy iq * D.Am iy iy * D.Ap iq ip * D.Ap iy iy + 2 * D.C iy iq *
      D.Am iy iy * D.Ap iq iy * D.Ap iy ip + 6 * D.C iy iy * D.Am iy iy * D.Ap ip ip * D.Ap iy ip +
      3 * D.C iy iy * D.Am iy iy * D.Ap iq ip * D.Ap iy iq - 6 * D.C ip ip * D.Am iy iy *
      D.Ap ip ip * D.Ap iy ip - 3 * D.C ip ip * D.Am iy iy * D.Ap iq ip * D.Ap iy iq) / 12 +
      ci D.ν * rs D.ν l 3 ^ 3 * (6 * D.C ip ip * D.Am ip iq * D.Ap iq ip * D.Ap iy ip + 6 *
      D.C ip ip * D.Am iq ip * D.Ap iq iq * D.Ap iy iq + 12 * D.C ip ip * D.C ip iq * D.C iq ip *
      D.Ap iy ip + 6 * D.C ip ip ^ 2 * D.C iq ip * D.Ap iy iq + 6 * D.C ip ip ^ 2 * D.C iy ip *
      D.Ap ip ip + 3 * D.C ip ip ^ 2 * D.C iy iq * D.Ap iq ip + 6 * D.C ip iq * D.Am iq ip *
      D.Ap iq iq * D.Ap iy ip + 12 * D.C ip iy * D.C iy ip * D.C iy iy * D.Ap iy ip + 6 *
      D.C iq ip * D.Am iq ip * D.Ap ip iq * D.Ap iy iq + 6 * D.C iq ip * D.Am iq iq * D.Ap ip iq *
      D.Ap iy ip + 6 * D.C iq ip * D.C iy iy ^ 2 * D.Ap iy iq + 6 * D.C iq iq * D.Am iq ip *
      D.Ap iq iq * D.Ap iy iq + 6 * D.C iq iy * D.C iy iq * D.C iy iy * D.Ap iy ip + 6 * D.C iy ip *
      D.Am iq ip * D.Ap ip ip * D.Ap ip iq + 6 * D.C iy ip * D.C iy iy ^ 2 * D.Ap ip ip + 3 *
      D.C iy iq * D.Am iq ip * D.Ap ip iq * D.Ap iq ip + 3 * D.C iy iq * D.C iy iy ^ 2 *
      D.Ap iq ip + 12 * D.C iy iy * D.Am iq iy * D.Ap iy ip * D.Ap iy iq + 6 * D.C iy iy *
      D.Am iy ip * D.Ap ip iy * D.Ap iy ip + 4 * D.C iy iy * D.Am iy iq * D.Ap iq iy * D.Ap iy ip -
      12 * D.C ip ip * D.Am iq iy * D.Ap iy ip * D.Ap iy iq - 6 * D.C ip ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy ip - 4 * D.C ip ip * D.Am iy iq * D.Ap iq iy * D.Ap iy ip - 12 *
      D.C ip ip * D.C ip iy * D.C iy ip * D.Ap iy ip - 12 * D.C ip ip * D.C iq ip * D.C iy iy *
      D.Ap iy iq - 6 * D.C ip ip * D.C iq iy * D.C iy iq * D.Ap iy ip - 12 * D.C ip ip * D.C iy ip *
      D.C iy iy * D.Ap ip ip - 6 * D.C ip ip * D.C iy iq * D.C iy iy * D.Ap iq ip - 6 * D.C ip iq *
      D.Am iq ip * D.Ap ip ip * D.Ap iy ip - 6 * D.C ip iq * D.Am iq iy * D.Ap iy ip ^ 2 - 12 *
      D.C ip iq * D.C iq ip * D.C iy iy * D.Ap iy ip - 6 * D.C ip iy * D.Am ip ip * D.Ap iy ip ^ 2 -
      6 * D.C iq ip * D.Am ip ip * D.Ap ip iq * D.Ap iy ip - 12 * D.C iq ip * D.Am ip iy *
      D.Ap iy ip * D.Ap iy iq - 3 * D.C iq iy * D.Am ip iq * D.Ap iy ip ^ 2 - 12 * D.C iy ip *
      D.Am ip iy * D.Ap ip ip * D.Ap iy ip - 6 * D.C iy iq * D.Am ip iy * D.Ap iq ip * D.Ap iy ip -
      6 * D.C iy iy * D.Am ip iq * D.Ap iq ip * D.Ap iy ip - 12 * D.C iy iy * D.Am iq ip *
      D.Ap iq iq * D.Ap iy iq) / 12 + ci D.ν ^ 2 * rs D.ν l (-1) * rs D.ν l 3 * (4 * D.C iq ip *
      D.Am iy iq * D.Ap iq iy * D.Ap iy iq + 4 * D.C iq iq * D.Am iy ip * D.Ap iq iy * D.Ap iy iq +
      4 * D.C iy ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iy + 2 * D.C iy iq * D.Am iy ip *
      D.Ap iq iq * D.Ap iq iy - 4 * D.C ip ip * D.Am iy ip * D.Ap iq iy * D.Ap iy iq - 4 *
      D.C ip iy * D.Am iy ip * D.Ap iq ip * D.Ap iy iq - 4 * D.C iq ip * D.Am iy ip * D.Ap ip iy *
      D.Ap iy iq - 4 * D.C iq iy * D.Am iy ip * D.Ap iq iq * D.Ap iy iq - 4 * D.C iy ip *
      D.Am ip ip * D.Ap iq iy * D.Ap iy iq - 4 * D.C iy ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iy -
      4 * D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq - D.C iy iq * D.Am iy ip * D.Ap ip iy *
      D.Ap iq ip) / 16 + ci D.ν ^ 2 * rs D.ν l 1 * rs D.ν l 3 * (6 * D.C ip iq * D.Am iy ip *
      D.Ap iq ip * D.Ap iy iy + 6 * D.C ip iq * D.C iy ip ^ 2 * D.Ap iq iy + 12 * D.C iq ip *
      D.Am iy ip * D.Ap ip iq * D.Ap iy iy + 6 * D.C iq ip * D.Am iy iq * D.Ap ip ip * D.Ap iy iy +
      6 * D.C iq ip * D.Am iy iq * D.Ap iq iq * D.Ap iy iy + 12 * D.C iq ip * D.C iq iq *
      D.C iy iq * D.Ap iy iy + 12 * D.C iq ip * D.C iq iy * D.C iy iq * D.Ap iy iq + 18 *
      D.C iq ip * D.C iy ip * D.C iy iq * D.Ap ip iy + 6 * D.C iq ip * D.C iy iq ^ 2 * D.Ap iq iy +
      3 * D.C iq iq * D.Am iy iq * D.Ap iq ip * D.Ap iy iy + 12 * D.C iq iq * D.C iq iy *
      D.C iy ip * D.Ap iy iq + 3 * D.C iq iq * D.C iy ip * D.C iy iq * D.Ap iq iy + 12 * D.C iq iy *
      D.Am iy ip * D.Ap ip ip * D.Ap iy iq + 6 * D.C iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iq +
      6 * D.C iq iy * D.C iy ip * D.C iy iq * D.Ap iq iq + 12 * D.C iq iy * D.C iy ip ^ 2 *
      D.Ap ip iq + 6 * D.C iy ip * D.Am iq iq * D.Ap iq iy * D.Ap iy iq + 18 * D.C iy ip *
      D.Am iy ip * D.Ap ip ip * D.Ap ip iy + 3 * D.C iy ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iy +
      10 * D.C iy ip * D.Am iy iq * D.Ap ip iy * D.Ap iq ip + 2 * D.C iy ip * D.Am iy iq *
      D.Ap iq iq * D.Ap iq iy + 12 * D.C iy iq * D.Am iq ip * D.Ap ip ip * D.Ap iy iy + 6 *
      D.C iy iq * D.Am iq iq * D.Ap iq ip * D.Ap iy iy + 6 * D.C iy iq * D.Am iy ip * D.Ap ip ip *
      D.Ap iq iy + 3 * D.C iy iq * D.Am iy iq * D.Ap iq ip * D.Ap iq iy - 3 * D.C ip ip *
      D.Am iy iq * D.Ap iq ip * D.Ap iy iy - 12 * D.C ip ip * D.C iq ip * D.C iy iq * D.Ap iy iy -
      12 * D.C ip ip * D.C iq iy * D.C iy ip * D.Ap iy iq - 3 * D.C ip ip * D.C iy ip * D.C iy iq *
      D.Ap iq iy - 12 * D.C ip iq * D.Am iq ip * D.Ap iy ip * D.Ap iy iy - 12 * D.C ip iy *
      D.C iq ip * D.C iy ip * D.Ap iy iq - 3 * D.C ip iy * D.C iy ip * D.C iy iq * D.Ap iq ip - 12 *
      D.C ip iy * D.C iy ip ^ 2 * D.Ap ip ip - 12 * D.C iq ip * D.Am ip iq * D.Ap iy ip *
      D.Ap iy iy - 12 * D.C iq iy * D.Am ip ip * D.Ap iy ip * D.Ap iy iq - 12 * D.C iq iy *
      D.Am iq ip * D.Ap iy iq ^ 2 - 12 * D.C iy ip * D.Am ip ip * D.Ap ip iy * D.Ap iy ip - 12 *
      D.C iy ip * D.Am ip iy * D.Ap iq ip * D.Ap iy iq - 12 * D.C iy ip * D.Am iq iy * D.Ap iq iq *
      D.Ap iy iq - 12 * D.C iy iq * D.Am ip ip * D.Ap iq ip * D.Ap iy iy - 6 * D.C iy iq *
      D.Am ip ip * D.Ap iq iy * D.Ap iy ip - 12 * D.C iy iq * D.Am iq ip * D.Ap iq iq * D.Ap iy iy -
      3 * D.C iy iq * D.Am iq ip * D.Ap iq iy * D.Ap iy iq) / 48 + ci D.ν ^ 2 * rs D.ν l 3 *
      rs D.ν l 5 * (6 * D.C ip iq * D.Am iy iy * D.Ap iq ip * D.Ap iy ip + 6 * D.C ip iy *
      D.Am iy ip * D.Ap ip ip * D.Ap iy ip + 3 * D.C ip iy * D.Am iy ip * D.Ap iq ip * D.Ap iy iq +
      6 * D.C iq ip * D.Am iy iy * D.Ap ip ip * D.Ap iy iq + 12 * D.C iq ip * D.Am iy iy *
      D.Ap ip iq * D.Ap iy ip + 6 * D.C iq ip * D.Am iy iy * D.Ap iq iq * D.Ap iy iq + 3 *
      D.C iq iq * D.Am iy iy * D.Ap iq ip * D.Ap iy iq + 4 * D.C iq iy * D.Am iy iq * D.Ap ip ip *
      D.Ap iy ip + 2 * D.C iq iy * D.Am iy iq * D.Ap iq ip * D.Ap iy iq + 12 * D.C iy ip *
      D.Am ip iy * D.Ap ip ip * D.Ap iy ip + 6 * D.C iy ip * D.Am ip iy * D.Ap iq ip * D.Ap iy iq +
      6 * D.C iy ip * D.Am iy iy * D.Ap ip ip ^ 2 + 3 * D.C iy ip * D.Am iy iy * D.Ap ip iq *
      D.Ap iq ip + 6 * D.C iy iq * D.Am iq iy * D.Ap ip ip * D.Ap iy ip + 3 * D.C iy iq *
      D.Am iq iy * D.Ap iq ip * D.Ap iy iq + 4 * D.C iy iq * D.Am iy iy * D.Ap ip ip * D.Ap iq ip +
      2 * D.C iy iq * D.Am iy iy * D.Ap iq ip * D.Ap iq iq - 3 * D.C ip ip * D.Am iy iy *
      D.Ap iq ip * D.Ap iy iq) / 48 + ci D.ν ^ 2 * rs D.ν l 3 ^ 2 * (36 * D.C ip ip * D.Am ip ip *
      D.Ap iq ip * D.Ap iy iq + 9 * D.C ip ip * D.Am ip iq * D.Ap iq ip * D.Ap iy ip + 36 *
      D.C ip ip * D.Am iq ip * D.Ap iq iq * D.Ap iy iq + 36 * D.C ip ip * D.C ip iq * D.C iq ip *
      D.Ap iy ip + 36 * D.C ip ip ^ 2 * D.C iq ip * D.Ap iy iq + 9 * D.C ip ip ^ 2 * D.C iy iq *
      D.Ap iq ip + 18 * D.C ip iq * D.Am ip ip * D.Ap iq ip * D.Ap iy ip + 36 * D.C ip iq *
      D.Am iq ip * D.Ap iq ip * D.Ap iy iq + 36 * D.C ip iq * D.Am iq ip * D.Ap iq iq * D.Ap iy ip +
      6 * D.C ip iq * D.Am iy ip * D.Ap iq iy * D.Ap iy ip + 18 * D.C ip iq * D.C iq iy *
      D.C iy ip * D.Ap iy ip + 18 * D.C ip iq * D.C iy ip * D.C iy iy * D.Ap iq ip + 36 *
      D.C ip iy * D.Am iq ip * D.Ap iy ip * D.Ap iy iq + 18 * D.C ip iy * D.Am iy ip * D.Ap ip ip *
      D.Ap iy ip + 12 * D.C ip iy * D.Am iy iq * D.Ap iq ip * D.Ap iy ip + 36 * D.C ip iy *
      D.C iq ip * D.C iy ip * D.Ap iy iq + 18 * D.C ip iy * D.C iq ip * D.C iy iq * D.Ap iy ip +
      18 * D.C ip iy * D.C iy ip * D.C iy iq * D.Ap iq ip + 36 * D.C ip iy * D.C iy ip ^ 2 *
      D.Ap ip ip + 36 * D.C iq ip * D.Am ip ip * D.Ap iq iq * D.Ap iy iq + 18 * D.C iq ip *
      D.Am ip iq * D.Ap ip ip * D.Ap iy ip + 36 * D.C iq ip * D.Am iq ip * D.Ap ip iq * D.Ap iy iq +
      36 * D.C iq ip * D.Am iq iy * D.Ap iy iq ^ 2 + 18 * D.C iq ip * D.Am iy ip * D.Ap ip iy *
      D.Ap iy iq + 6 * D.C iq ip * D.Am iy iq * D.Ap ip iy * D.Ap iy ip + 12 * D.C iq ip *
      D.Am iy iq * D.Ap iq iy * D.Ap iy iq + 36 * D.C iq ip * D.C iq iq * D.C iy iy * D.Ap iy iq +
      18 * D.C iq ip * D.C iq iy * D.C iy iq * D.Ap iy iq + 36 * D.C iq ip * D.C iy ip * D.C iy iy *
      D.Ap ip iq + 18 * D.C iq ip * D.C iy iq * D.C iy iy * D.Ap ip ip + 18 * D.C iq ip *
      D.C iy iq * D.C iy iy * D.Ap iq iq + 36 * D.C iq iq * D.Am iq iy * D.Ap iy ip * D.Ap iy iq +
      4 * D.C iq iq * D.Am iy iq * D.Ap iq iy * D.Ap iy ip + 9 * D.C iq iq * D.C iq iy * D.C iy iq *
      D.Ap iy ip + 9 * D.C iq iq * D.C iy iq * D.C iy iy * D.Ap iq ip + 18 * D.C iq iy *
      D.Am iq iq * D.Ap iy ip * D.Ap iy iq + 9 * D.C iq iy * D.Am iy ip * D.Ap ip iq * D.Ap iy ip +
      6 * D.C iq iy * D.Am iy iq * D.Ap iq iq * D.Ap iy ip + 18 * D.C iq iy * D.C iy ip *
      D.C iy iq * D.Ap ip ip + 9 * D.C iq iy * D.C iy iq ^ 2 * D.Ap iq ip + 18 * D.C iy ip *
      D.Am ip ip * D.Ap ip iy * D.Ap iy ip + 12 * D.C iy ip * D.Am ip iq * D.Ap iq iy * D.Ap iy ip +
      36 * D.C iy ip * D.Am iq ip * D.Ap ip ip * D.Ap ip iq + 36 * D.C iy ip * D.Am iq iy *
      D.Ap ip ip * D.Ap iy iq + 36 * D.C iy ip * D.Am iq iy * D.Ap ip iq * D.Ap iy ip + 18 *
      D.C iy ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iy + 12 * D.C iy ip * D.Am iy iq * D.Ap ip ip *
      D.Ap iq iy + 9 * D.C iy iq * D.Am iq ip * D.Ap ip iq * D.Ap iq ip + 9 * D.C iy iq *
      D.Am iq ip * D.Ap ip iy * D.Ap iy ip + 6 * D.C iy iq * D.Am iq iq * D.Ap iq iy * D.Ap iy ip +
      18 * D.C iy iq * D.Am iq iy * D.Ap iq ip * D.Ap iy iq + 18 * D.C iy iq * D.Am iq iy *
      D.Ap iq iq * D.Ap iy ip + 9 * D.C iy iq * D.Am iy ip * D.Ap ip iy * D.Ap iq ip + 6 *
      D.C iy iq * D.Am iy iq * D.Ap iq ip * D.Ap iq iy + 36 * D.C iy iy * D.Am iq ip * D.Ap ip ip *
      D.Ap iy iq + 18 * D.C iy iy * D.Am iq iq * D.Ap iq ip * D.Ap iy iq + 18 * D.C iy iy *
      D.Am iy ip * D.Ap ip ip ^ 2 + 9 * D.C iy iy * D.Am iy ip * D.Ap ip iq * D.Ap iq ip + 12 *
      D.C iy iy * D.Am iy iq * D.Ap ip ip * D.Ap iq ip + 6 * D.C iy iy * D.Am iy iq * D.Ap iq ip *
      D.Ap iq iq - 36 * D.C ip ip * D.Am iq ip * D.Ap ip ip * D.Ap iy iq - 18 * D.C ip ip *
      D.Am iq iq * D.Ap iq ip * D.Ap iy iq - 36 * D.C ip ip * D.Am iq iy * D.Ap iy ip * D.Ap iy iq -
      18 * D.C ip ip * D.Am iy ip * D.Ap ip ip ^ 2 - 9 * D.C ip ip * D.Am iy ip * D.Ap ip iq *
      D.Ap iq ip - 12 * D.C ip ip * D.Am iy iq * D.Ap ip ip * D.Ap iq ip - 6 * D.C ip ip *
      D.Am iy iq * D.Ap iq ip * D.Ap iq iq - 4 * D.C ip ip * D.Am iy iq * D.Ap iq iy * D.Ap iy ip -
      18 * D.C ip ip * D.C ip iq * D.C iy ip * D.Ap iq ip - 36 * D.C ip ip * D.C iq ip * D.C iq iq *
      D.Ap iy iq - 36 * D.C ip ip * D.C iq ip * D.C iy ip * D.Ap ip iq - 18 * D.C ip ip *
      D.C iq ip * D.C iy iq * D.Ap ip ip - 18 * D.C ip ip * D.C iq ip * D.C iy iq * D.Ap iq iq -
      36 * D.C ip ip * D.C iq ip * D.C iy iy * D.Ap iy iq - 9 * D.C ip ip * D.C iq iq * D.C iy iq *
      D.Ap iq ip - 9 * D.C ip ip * D.C iq iy * D.C iy iq * D.Ap iy ip - 9 * D.C ip ip * D.C iy iq *
      D.C iy iy * D.Ap iq ip - 18 * D.C ip iq * D.Am iq iq * D.Ap iq ip * D.Ap iy ip - 36 *
      D.C ip iq * D.C iq ip * D.C iq iq * D.Ap iy ip - 36 * D.C ip iq * D.C iq ip * D.C iy ip *
      D.Ap ip ip - 18 * D.C ip iq * D.C iq ip * D.C iy iq * D.Ap iq ip - 36 * D.C ip iq *
      D.C iq ip ^ 2 * D.Ap iy iq - 36 * D.C iq ip * D.Am ip ip * D.Ap ip iq * D.Ap iy ip - 18 *
      D.C iq ip * D.Am ip iq * D.Ap iq ip * D.Ap iy iq - 18 * D.C iq ip * D.Am ip iq * D.Ap iq iq *
      D.Ap iy ip - 36 * D.C iq ip * D.Am ip iy * D.Ap iy ip * D.Ap iy iq - 36 * D.C iq ip *
      D.Am iq iq * D.Ap iq iq * D.Ap iy iq - 9 * D.C iq iq * D.Am ip iq * D.Ap iq ip * D.Ap iy ip -
      18 * D.C iy ip * D.Am ip iq * D.Ap ip ip * D.Ap iq ip - 36 * D.C iy ip * D.Am ip iy *
      D.Ap ip ip * D.Ap iy ip - 36 * D.C iy ip * D.Am iq ip * D.Ap ip iq * D.Ap iq iq - 9 *
      D.C iy iq * D.Am ip iq * D.Ap iq ip ^ 2 - 9 * D.C iy iq * D.Am ip iy * D.Ap iq ip *
      D.Ap iy ip - 18 * D.C iy iq * D.Am iq ip * D.Ap iq iq ^ 2 - 36 * D.C iy iy * D.Am ip ip *
      D.Ap iq ip * D.Ap iy iq - 36 * D.C iy iy * D.Am iq ip * D.Ap iq iq * D.Ap iy iq) / 144 +
      ci D.ν ^ 3 * rs D.ν l 3 * (72 * D.C ip ip * D.Am ip ip * D.Ap iq ip * D.Ap iy iq + 72 *
      D.C ip ip * D.Am iq ip * D.Ap iq iq * D.Ap iy iq + 72 * D.C ip ip ^ 2 * D.C iq ip *
      D.Ap iy iq + 9 * D.C ip ip ^ 2 * D.C iy iq * D.Ap iq ip + 36 * D.C ip iq * D.Am iq ip *
      D.Ap iq ip * D.Ap iy iq + 30 * D.C ip iq * D.Am iy ip * D.Ap ip ip * D.Ap iq ip + 6 *
      D.C ip iq * D.Am iy ip * D.Ap iq ip * D.Ap iq iq + 12 * D.C ip iq * D.Am iy iq *
      D.Ap iq ip ^ 2 + 36 * D.C ip iq * D.C iq ip * D.C iy ip * D.Ap iq iq + 18 * D.C ip iq *
      D.C iq iq * D.C iy ip * D.Ap iq ip + 72 * D.C iq ip * D.Am ip ip * D.Ap iq iq * D.Ap iy iq +
      144 * D.C iq ip * D.Am iq ip * D.Ap ip iq * D.Ap iy iq + 36 * D.C iq ip * D.Am iq iq *
      D.Ap ip ip * D.Ap iy iq + 54 * D.C iq ip * D.Am iy ip * D.Ap ip ip * D.Ap ip iq + 18 *
      D.C iq ip * D.Am iy ip * D.Ap ip iq * D.Ap iq iq + 12 * D.C iq ip * D.Am iy iq * D.Ap ip ip *
      D.Ap iq iq + 12 * D.C iq ip * D.Am iy iq * D.Ap ip ip ^ 2 + 30 * D.C iq ip * D.Am iy iq *
      D.Ap ip iq * D.Ap iq ip + 12 * D.C iq ip * D.Am iy iq * D.Ap iq iq ^ 2 + 72 * D.C iq ip *
      D.C iq iq * D.C iy ip * D.Ap ip iq + 18 * D.C iq ip * D.C iq iq * D.C iy iq * D.Ap ip ip +
      54 * D.C iq ip * D.C iq iq * D.C iy iq * D.Ap iq iq + 72 * D.C iq ip * D.C iq iq ^ 2 *
      D.Ap iy iq + 36 * D.C iq ip ^ 2 * D.C iy iq * D.Ap ip iq + 72 * D.C iq iq * D.Am iq ip *
      D.Ap ip ip * D.Ap iy iq + 54 * D.C iq iq * D.Am iq iq * D.Ap iq ip * D.Ap iy iq + 9 *
      D.C iq iq * D.Am iy ip * D.Ap ip iq * D.Ap iq ip + 8 * D.C iq iq * D.Am iy iq * D.Ap ip ip *
      D.Ap iq ip + 10 * D.C iq iq * D.Am iy iq * D.Ap iq ip * D.Ap iq iq + 9 * D.C iq iq ^ 2 *
      D.C iy iq * D.Ap iq ip + 36 * D.C iy ip * D.Am ip ip * D.Ap ip ip ^ 2 + 12 * D.C iy ip *
      D.Am ip iq * D.Ap iq ip * D.Ap iq iq + 144 * D.C iy ip * D.Am iq ip * D.Ap ip ip *
      D.Ap ip iq + 36 * D.C iy ip * D.Am iq iq * D.Ap ip iq * D.Ap iq ip + 36 * D.C iy iq *
      D.Am iq ip * D.Ap ip ip * D.Ap iq iq + 18 * D.C iy iq * D.Am iq ip * D.Ap ip ip ^ 2 + 18 *
      D.C iy iq * D.Am iq ip * D.Ap ip iq * D.Ap iq ip + 12 * D.C iy iq * D.Am iq iq * D.Ap ip ip *
      D.Ap iq ip + 24 * D.C iy iq * D.Am iq iq * D.Ap iq ip * D.Ap iq iq - 72 * D.C ip ip *
      D.Am iq ip * D.Ap ip ip * D.Ap iy iq - 54 * D.C ip ip * D.Am iq iq * D.Ap iq ip * D.Ap iy iq -
      9 * D.C ip ip * D.Am iy ip * D.Ap ip iq * D.Ap iq ip - 8 * D.C ip ip * D.Am iy iq *
      D.Ap ip ip * D.Ap iq ip - 10 * D.C ip ip * D.Am iy iq * D.Ap iq ip * D.Ap iq iq - 18 *
      D.C ip ip * D.C ip iq * D.C iy ip * D.Ap iq ip - 144 * D.C ip ip * D.C iq ip * D.C iq iq *
      D.Ap iy iq - 72 * D.C ip ip * D.C iq ip * D.C iy ip * D.Ap ip iq - 18 * D.C ip ip *
      D.C iq ip * D.C iy iq * D.Ap ip ip - 54 * D.C ip ip * D.C iq ip * D.C iy iq * D.Ap iq iq -
      18 * D.C ip ip * D.C iq iq * D.C iy iq * D.Ap iq ip - 36 * D.C ip iq * D.C iq ip * D.C iy ip *
      D.Ap ip ip - 72 * D.C ip iq * D.C iq ip ^ 2 * D.Ap iy iq - 108 * D.C iq ip * D.Am ip iq *
      D.Ap iq ip * D.Ap iy iq - 36 * D.C iq ip * D.Am iq iq * D.Ap iq iq * D.Ap iy iq - 72 *
      D.C iq iq * D.Am ip ip * D.Ap iq ip * D.Ap iy iq - 72 * D.C iq iq * D.Am iq ip * D.Ap iq iq *
      D.Ap iy iq - 54 * D.C iy ip * D.Am ip ip * D.Ap ip iq * D.Ap iq ip - 12 * D.C iy ip *
      D.Am ip iq * D.Ap ip ip * D.Ap iq ip - 144 * D.C iy ip * D.Am iq ip * D.Ap ip iq *
      D.Ap iq iq - 36 * D.C iy iq * D.Am ip ip * D.Ap iq ip * D.Ap iq iq - 9 * D.C iy iq *
      D.Am ip iq * D.Ap iq ip ^ 2 - 54 * D.C iy iq * D.Am iq ip * D.Ap iq iq ^ 2) / 576 +
      rs D.ν l (-1) * rs D.ν l 1 * rs D.ν l 3 ^ 2 * (D.C iy iy * D.Am iy ip * D.Ap iy iy ^ 2 -
      D.C ip ip * D.Am iy ip * D.Ap iy iy ^ 2 - D.C ip iy * D.Am iy ip * D.Ap iy ip * D.Ap iy iy -
      D.C iq iy * D.Am iy ip * D.Ap iy iq * D.Ap iy iy - D.C iy ip * D.Am iy ip * D.Ap ip iy *
      D.Ap iy iy - D.C iy ip * D.Am iy iy * D.Ap ip iy * D.Ap iy ip - D.C iy iq * D.Am iq ip *
      D.Ap iy iy ^ 2) + rs D.ν l (-1) * rs D.ν l 1 ^ 2 * rs D.ν l 3 * (D.C iy ip * D.Am iy iy *
      D.Ap iy iy ^ 2 + D.C iy iy * D.Am iy ip * D.Ap iy iy ^ 2 - D.C ip ip * D.Am iy ip *
      D.Ap iy iy ^ 2 - D.C iq iy * D.Am iy ip * D.Ap iy iq * D.Ap iy iy - D.C iy ip * D.Am iy ip *
      D.Ap ip iy * D.Ap iy iy - D.C iy iq * D.Am iq ip * D.Ap iy iy ^ 2) + rs D.ν l (-1) *
      rs D.ν l 3 ^ 3 * (2 * D.C ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iy ip + D.C iq iy *
      D.Am iy ip * D.Ap ip iq * D.Ap iy ip + D.C iy iq * D.Am iq ip * D.Ap ip iy * D.Ap iy ip - 2 *
      D.C iy iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip) + rs D.ν l (-1) ^ 2 * rs D.ν l 1 *
      rs D.ν l 3 * (D.C iy iy * D.Am iy ip * D.Ap iy iy ^ 2 - D.C ip ip * D.Am iy ip *
      D.Ap iy iy ^ 2 - D.C iy iq * D.Am iq ip * D.Ap iy iy ^ 2) + rs D.ν l (-1) ^ 2 *
      rs D.ν l 3 ^ 2 * (D.C ip ip * D.Am iy ip * D.Ap ip iy * D.Ap iy ip + D.C iy iq * D.Am iq ip *
      D.Ap ip iy * D.Ap iy ip - D.C iy iy * D.Am iy ip * D.Ap ip iy * D.Ap iy ip) + rs D.ν l 1 *
      rs D.ν l 3 ^ 2 * rs D.ν l 5 * D.C iy ip * D.Am iy iy * D.Ap iy iy ^ 2 + rs D.ν l 1 *
      rs D.ν l 3 ^ 3 * (D.C ip ip * D.Am iq ip * D.Ap iy iq * D.Ap iy iy + 2 * D.C ip ip *
      D.C ip iy * D.C iy ip * D.Ap iy ip + D.C ip ip ^ 2 * D.C iy ip * D.Ap iy iy + D.C ip iy *
      D.Am iq ip * D.Ap iy ip * D.Ap iy iq + D.C iq iq * D.Am iq ip * D.Ap iy iq * D.Ap iy iy +
      D.C iy ip * D.Am iq ip * D.Ap ip iq * D.Ap iy iy + D.C iy ip * D.Am iq iy * D.Ap ip iq *
      D.Ap iy ip + D.C iy ip * D.C iy iy ^ 2 * D.Ap iy iy + 2 * D.C iy iy * D.Am iy iy *
      D.Ap iy ip * D.Ap iy iy - 2 * D.C ip ip * D.Am iy iy * D.Ap iy ip * D.Ap iy iy - 2 *
      D.C ip ip * D.C iy ip * D.C iy iy * D.Ap iy iy - D.C ip iy * D.Am iy iy * D.Ap iy ip ^ 2 - 2 *
      D.C ip iy * D.C iy ip * D.C iy iy * D.Ap iy ip - 2 * D.C iy ip * D.Am ip iy * D.Ap iy ip *
      D.Ap iy iy - 2 * D.C iy iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy) + rs D.ν l 1 ^ 2 *
      rs D.ν l 3 ^ 2 * (D.C ip ip * D.Am iq ip * D.Ap iy iq * D.Ap iy iy + D.C ip ip * D.C ip iy *
      D.C iy ip * D.Ap iy ip + D.C ip ip ^ 2 * D.C iy ip * D.Ap iy iy + D.C ip iy * D.Am iq ip *
      D.Ap iy ip * D.Ap iy iq + D.C iq iq * D.Am iq ip * D.Ap iy iq * D.Ap iy iy + D.C iy ip *
      D.Am iq ip * D.Ap ip iq * D.Ap iy iy + D.C iy ip * D.Am iy iy * D.Ap iy iy ^ 2 + D.C iy ip *
      D.C iy iy ^ 2 * D.Ap iy iy + D.C iy iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy - D.C ip ip *
      D.Am iy iy * D.Ap iy ip * D.Ap iy iy - 2 * D.C ip ip * D.C iy ip * D.C iy iy * D.Ap iy iy -
      D.C ip iy * D.C iy ip * D.C iy iy * D.Ap iy ip - D.C ip iy * D.C iy ip ^ 2 * D.Ap iy iy -
      D.C iy ip * D.Am ip iy * D.Ap iy ip * D.Ap iy iy - D.C iy ip * D.Am iq iy * D.Ap iy iq *
      D.Ap iy iy - 2 * D.C iy iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy) + rs D.ν l 1 ^ 3 *
      rs D.ν l 3 * (D.C ip ip * D.Am iq ip * D.Ap iy iq * D.Ap iy iy + D.C ip ip ^ 2 * D.C iy ip *
      D.Ap iy iy + D.C iq iq * D.Am iq ip * D.Ap iy iq * D.Ap iy iy + D.C iy ip * D.Am iq ip *
      D.Ap ip iq * D.Ap iy iy + D.C iy ip * D.C iy iy ^ 2 * D.Ap iy iy - 2 * D.C ip ip * D.C iy ip *
      D.C iy iy * D.Ap iy iy - D.C ip iy * D.C iy ip ^ 2 * D.Ap iy iy - D.C iy ip * D.Am iq iy *
      D.Ap iy iq * D.Ap iy iy - 2 * D.C iy iy * D.Am iq ip * D.Ap iy iq * D.Ap iy iy) +
      rs D.ν l 3 ^ 2 * rs D.ν l 5 ^ 2 * (D.C iy iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy -
      D.C ip ip * D.Am iy iy * D.Ap iy ip * D.Ap iy iy) + rs D.ν l 3 ^ 3 * rs D.ν l 5 * (2 *
      D.C iy iy * D.Am iy iy * D.Ap iy ip * D.Ap iy iy - 2 * D.C ip ip * D.Am iy iy * D.Ap iy ip *
      D.Ap iy iy) + rs D.ν l 3 ^ 4 * (3 * D.C ip ip * D.Am ip iy * D.Ap iy ip ^ 2 + 3 *
      D.C ip ip ^ 2 * D.C iy iy * D.Ap iy ip + 3 * D.C iy iy * D.Am iq ip * D.Ap ip iq *
      D.Ap iy ip + D.C iy iy ^ 3 * D.Ap iy ip - 2 * D.C ip ip * D.Am iq ip * D.Ap ip iq *
      D.Ap iy ip - 3 * D.C ip ip * D.C iy iy ^ 2 * D.Ap iy ip - D.C ip ip ^ 3 * D.Ap iy ip -
      D.C iq iq * D.Am iq ip * D.Ap ip iq * D.Ap iy ip - 3 * D.C iy iy * D.Am ip iy *
      D.Ap iy ip ^ 2)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y5' : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7' : D.c2 (-7) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  rw [c4, solve_eq D hAs hν (by decide)]
  simp only [rhs4, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, cj_c2_m1 hAs hν hC hP, cj_c2_p1 hAs hν hC hP,
    cj_c2_p3 hAs hν hC hP, cj_c1_neg_one hAs hν hP, cj_c1_one hAs hν hC, cj_c1_three hAs hν hP,
    z3, z5, z5', y7, y5', y7']
  simp only [c3_m5 hAs hν hC hP, c3_m3 hAs hν hC hP, c3_m1 hAs hν hC hP, c3_p1 hAs hν hC hP,
    c3_p3 hAs hν hC hP, c3_p5 hAs hν hC hP]
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν,
    c2_p5 hAs hν, c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z3, z5, z5', y7, y5', y7']
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  have hC' : ∀ i j, (starRingEnd ℂ) (D.C i j) = D.C (swapPQ i) (swapPQ j) := hC
  have hP' : ∀ i j, (starRingEnd ℂ) (D.Ap i j) = D.Am (swapPQ i) (swapPQ j) := hP
  have hM' : ∀ i j, (starRingEnd ℂ) (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := star_Am hP
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq, star_mul', star_div₀, star_ci, star_rs,
      star_ofNat, star_neg, star_pow, swapPQ, hC, hP, star_Am hP, hC', hP', hM', Sum.map_inl,
      Sum.map_inr, id_eq, r0, r1]; ring

end Recursion

end powerlib.ParametricResonance.ThreeStateFifthHarmonics
