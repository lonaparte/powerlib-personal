import theorem.ParametricResonance.ThreeStateThirdOrderGeneral
import theorem.ParametricResonance.AllOrdersIdentification

/-! # The general three-state core at fourth order: the coefficients in closed form

`AllOrdersIdentification.core_all_orders_harmonic` at order `k = 3` decides a block core on its
fourth-order boundary (`|a₁| = |b₁|`, `Re a₁ < 0`, `secondM = thirdK = 0`) by the sign of
`fourthK = 2 Re(a₂ā₃ − b₂b̄₃) + 2 Re(a₁ā₄ − b₁b̄₄)`, through the coefficients `a₄`, `b₄` of the
harmonic recursion (`BlockFourthOrderClosedForm.a4`, `b4`). This file evaluates them for the
general three-state core `BlockAveraging.fullN s d ω [l] A B 0 ε` of
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean` (one real stable mode `l`, an
arbitrary complex modulation `A`, an arbitrary real constant part `B`, damping `s` and detuning
`d` of the pair).

* The recursion in closed form (`coeffs4_closed_form`). For harmonic data with `A_s = [l]`,
  `ν ≠ 0` and real modal matrices (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`), `a₄` and
  `b₄` are polynomials (`closedA4`, `closedB4`, 350 and 291 monomials) in the modal entries, the
  critical unit `(jν)⁻¹` and the resolvents `rs ν l m = (jmν − l)⁻¹`; every monomial is a product
  of three of these inverse frequencies (`a₄`: `m = −3, −1, 1, 3, 5`; `b₄`: `m = −3, −1, 1, 3`).
  The harmonic coefficients `c₂(5)`, `c₃(m)` (`m = −3, −1, 1, 3`) are intermediate (used again
  at fifth order by `theorem/ParametricResonance/ThreeStateFifthHarmonics.lean`).
  Hence `fourthK` in closed form (`closedFourthK`, `fourthK_closed_form`), and for the general
  core (`core_fourthK`) an explicit rational expression in the entries of `A`, `B`, `l`,
  `ν = ω/2`, `s`, `d`.
* Verdict (`three_state_fourth_order`): on the first-order boundary of
  `BlockCoreClosedForm.block_boundary` with `blockMixed = 0` and `closedThirdK = 0`,
  `closedFourthK > 0` gives every Floquet multiplier inside the unit circle and
  `closedFourthK < 0` Floquet instability, for all small `ε > 0`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Fin 1` with one real stable mode, `ν ≠ 0`; the
  verdict for `l < 0`, `ω > 0`, `T = 2π/ω`, and all sufficiently small `ε > 0`.
* Larger stable blocks (matrix resolvents `BlockThirdOrderClosedForm.HData.res`) in resolvent
  form: `theorem/ParametricResonance/ModalFourthOrder.lean`
  (`ModalFourthOrder.coeffs4_resolvent_form`, `ModalFourthOrder.resolvent_fourth_order`).
* The fifth order in closed form for one stable mode: `c₄` in
  `theorem/ParametricResonance/ThreeStateFifthHarmonics.lean`, `a₅` in
  `theorem/ParametricResonance/ThreeStateFifthShift.lean`, `b₅`, `harmK 4` and the verdict
  `ThreeStateFifthOrderGeneral.three_state_fifth_order` in
  `theorem/ParametricResonance/ThreeStateFifthOrderGeneral.lean` (the same-row core at fifth
  order: `ThreeStateFifthOrder.sr_harmK4`). Not covered: sixth and higher orders in closed form
  (every order is decided through `AllOrdersIdentification.harmK` and
  `AllOrdersIdentification.core_all_orders_harmonic`, with `a_k`, `b_k` given by the recursion
  `BlockAllOrdersHarmonic.cS`).
* Generic mathematics; no model family.

Source: the wave-11 question of this library (the fourth order of the general three-state core,
the item "fourth and higher orders" of
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`); symbolic evaluation of the
harmonic recursion (checked by computer algebra outside the library, proved here by `ring`);
`AllOrdersIdentification.core_all_orders_harmonic`, `AllOrdersIdentification.harmK_low`,
`ThreeStateThirdOrderGeneral.coeffs_closed_form`, `ThreeStateThirdOrderGeneral.coreData_modal`,
`ThreeStateThirdOrderGeneral.core_thirdK`, `ThreeStateThirdOrderGeneral.blockMixed_eq_secondM`
(`theorem/ParametricResonance/AllOrdersIdentification.lean`,
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`).

Results.
* `c2_p5`, `cj_c2_m3`, `cj_c2_m1`, `cj_c2_p1`, `cj_c2_p3`, `c3_m3`, `c3_m1`, `c3_p1`, `c3_p3` —
  the harmonic coefficients `c₂(5)`, `cj c₂(m)`, `c₃(m)` for one real stable mode.
* `closedA4`, `closedB4`, `closedFourthK`, `coeffs4_closed_form`, `fourthK_closed_form` — the
  recursion in closed form.
* `core_fourthK` — the general three-state core.
* `three_state_fourth_order` — the verdict.

Corrections.
None: an extension (the fourth order of `ThreeStateThirdOrderGeneral`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateFourthOrder

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm
open ThreeStateThirdOrderGeneral (ip iq iy swapPQ rs star_rs closedA2 closedB2 closedA3 closedB3
  closedThirdK coeffs_closed_form modalC modalP coreData_modal modalC_star modalP_star core_thirdK
  blockMixed_eq_secondM solve_eq star_Am a1_eq b1_eq c1_neg_one c1_one c1_three cj_c1_neg_one
  cj_c1_one cj_c1_three a2_poly b2_poly c2_neg_three c2_neg_one c2_one c2_three a3_poly b3_poly
  modalP_pump coreData_boundary)
open ThreeStateThirdOrder (mulVec3 res_one)
open BlockFourthOrderClosedForm (a4 b4 fourthK)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

/-! ## The harmonic recursion for one real stable mode -/

section Recursion

variable {D : HData (Fin 1)} {l : ℝ}

/-- The second-order harmonic coefficient at `m = 5` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c2_p5 (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c2 5 = Sum.elim ![D.Ap ip ip ^ 2 * ci D.ν ^ 2 / 8 +
      D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16 + D.Ap ip iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 / 4,
      D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 2 / 12 + D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 2 / 24 +
      D.Ap iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 / 6] ![
      D.Ap iy ip * D.Ap iy iy * rs D.ν l 3 * rs D.ν l 5 +
      D.Ap ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 5 / 2 +
      D.Ap iq ip * D.Ap iy iq * ci D.ν * rs D.ν l 5 / 4] := by
  have z5 : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z7 : D.c1 7 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [z5, z7, z5']
  simp only [c1_three hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

/-- The conjugate `cj c₂(−3)` for one real stable mode and real modal data. -/
@[tmio T, powerlib_foundation] theorem cj_c2_m3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (_hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c2 (-3)) = Sum.elim ![-(D.Ap ip ip * D.Ap ip iq * ci D.ν ^ 2 / 4) +
      D.Ap ip iq * D.Ap iq iq * ci D.ν ^ 2 / 4 + D.Ap ip iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 / 2,
      D.Ap iq iq ^ 2 * ci D.ν ^ 2 / 8 - D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16 +
      D.Ap iq iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 / 4] ![
      -(D.Ap ip iq * D.Ap iy ip * rs D.ν l 3 ^ 2) +
      D.Ap iy iq * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 +
      D.Ap iq iq * D.Ap iy iq * ci D.ν * rs D.ν l 3 / 2] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c2_neg_three hAs hν hP]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

/-- The conjugate `cj c₂(−1)` for one real stable mode and real modal data. -/
@[tmio T, powerlib_foundation] theorem cj_c2_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c2 (-1)) = Sum.elim ![0, -(D.C ip iq * D.Ap iq ip * ci D.ν ^ 2 / 4) -
      D.C iq ip * D.Ap ip iq * ci D.ν ^ 2 / 4 + D.C iq iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 / 2 +
      D.C iy iq * D.Ap iq iy * ci D.ν * rs D.ν l (-1) / 2] ![
      D.C iy iy * D.Ap iy iq * rs D.ν l 1 ^ 2 - D.C iq iq * D.Ap iy iq * rs D.ν l 1 ^ 2 -
      D.C iy ip * D.Ap ip iq * rs D.ν l 1 ^ 2 +
      D.C iy iq * D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) +
      D.C iy iq * D.Ap iq iq * ci D.ν * rs D.ν l 1 / 2 -
      D.C ip iq * D.Ap iy ip * ci D.ν * rs D.ν l 1 / 2] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c2_neg_one hAs hν hC]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

/-- The conjugate `cj c₂(1)` for one real stable mode and real modal data. -/
@[tmio T, powerlib_foundation] theorem cj_c2_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c2 (1)) = Sum.elim ![-(D.C ip iq * D.C iq iq * ci D.ν ^ 2 / 4) -
      D.Am ip ip * D.Ap ip iq * ci D.ν ^ 2 / 4 - D.Am ip iq * D.Ap iq iq * ci D.ν ^ 2 / 4 +
      D.C ip ip * D.C ip iq * ci D.ν ^ 2 / 4 + D.Am iq iq * D.Ap ip iq * ci D.ν ^ 2 / 4 +
      D.Am ip iq * D.Ap ip ip * ci D.ν ^ 2 / 8 -
      D.C ip iy * D.C iy iq * ci D.ν * rs D.ν l (-1) / 2 -
      D.Am ip iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 / 2 -
      D.Am iy iq * D.Ap ip iy * ci D.ν * rs D.ν l (-3) / 2, 0] ![
      D.C iy iq * D.C iy iy * rs D.ν l (-1) ^ 2 - D.C iq iq * D.C iy iq * rs D.ν l (-1) ^ 2 -
      D.Am iy ip * D.Ap ip iq * rs D.ν l (-1) ^ 2 +
      D.Am iy iq * D.Ap iy iy * rs D.ν l (-1) * rs D.ν l (-3) +
      D.Am iy iy * D.Ap iy iq * rs D.ν l 1 * rs D.ν l (-1) +
      D.Am iy iq * D.Ap iq iq * ci D.ν * rs D.ν l (-1) / 2 -
      D.C ip iq * D.C iy ip * ci D.ν * rs D.ν l (-1) / 2 -
      D.Am iq iq * D.Ap iy iq * ci D.ν * rs D.ν l (-1) / 2 -
      D.Am ip iq * D.Ap iy ip * ci D.ν * rs D.ν l (-1) / 4] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c2_one hAs hν hP]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

/-- The conjugate `cj c₂(3)` for one real stable mode and real modal data. -/
@[tmio T, powerlib_foundation] theorem cj_c2_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c2 (3)) = Sum.elim ![-(D.C iq iq * D.Am ip iq * ci D.ν ^ 2 / 16) +
      D.C ip iq * D.Am ip ip * ci D.ν ^ 2 / 8 + D.C ip iq * D.Am iq iq * ci D.ν ^ 2 / 8 +
      D.C ip ip * D.Am ip iq * ci D.ν ^ 2 / 16 -
      D.C ip iy * D.Am iy iq * ci D.ν * rs D.ν l (-3) / 4 -
      D.C iy iq * D.Am ip iy * ci D.ν * rs D.ν l (-1) / 4, D.C ip iq * D.Am iq ip * ci D.ν ^ 2 / 4 +
      D.C iq ip * D.Am ip iq * ci D.ν ^ 2 / 8 -
      D.C iq iy * D.Am iy iq * ci D.ν * rs D.ν l (-3) / 2 -
      D.C iy iq * D.Am iq iy * ci D.ν * rs D.ν l (-1) / 2] ![
      D.C iy iy * D.Am iy iq * rs D.ν l (-3) ^ 2 - D.C iq iq * D.Am iy iq * rs D.ν l (-3) ^ 2 +
      D.C iy iq * D.Am iy iy * rs D.ν l (-1) * rs D.ν l (-3) -
      D.C ip iq * D.Am iy ip * ci D.ν * rs D.ν l (-3) / 2 -
      D.C iy iq * D.Am iq iq * ci D.ν * rs D.ν l (-3) / 2 -
      D.C iy ip * D.Am ip iq * ci D.ν * rs D.ν l (-3) / 4] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c2_three hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

set_option maxHeartbeats 4000000 in
/-- The third-order harmonic coefficient at `m = −3` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c3_m3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c3 (-3) = Sum.elim ![-(D.C iq ip * D.Am ip iq * D.Am iq iq * ci D.ν ^ 3 / 32) -
      D.C iq iq * D.Am ip iq * D.Am iq ip * ci D.ν ^ 3 / 64 +
      D.C ip iq * D.Am ip ip * D.Am iq ip * ci D.ν ^ 3 / 32 +
      D.C ip ip * D.Am ip iq * D.Am iq ip * ci D.ν ^ 3 / 64 +
      3 * D.C ip iq * D.Am iq ip * D.Am iq iq * ci D.ν ^ 3 / 32 +
      3 * D.C iq ip * D.Am ip ip * D.Am ip iq * ci D.ν ^ 3 / 32 -
      D.C iy iy * D.Am ip iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 4 -
      D.C iq ip * D.Am ip iy * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 8 -
      D.C ip iy * D.Am iq ip * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-3) / 16 -
      D.C iq iy * D.Am ip iq * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 16 -
      D.C iy ip * D.Am ip iq * D.Am iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 16 -
      D.C iy iq * D.Am ip iy * D.Am iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 16 +
      D.C ip ip * D.Am ip iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 4 +
      D.C ip iy * D.Am iq ip * D.Am iy iq * ci D.ν * rs D.ν l (-3) ^ 2 / 4 +
      D.C iy iq * D.Am ip iy * D.Am iq ip * ci D.ν * rs D.ν l (-1) ^ 2 / 4 +
      D.C ip iq * D.Am iq iy * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 8 +
      D.C ip iy * D.Am ip ip * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 8 +
      D.C ip iy * D.Am ip ip * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-3) / 8 +
      D.C iy ip * D.Am ip ip * D.Am ip iy * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iy ip * D.Am ip ip * D.Am ip iy * ci D.ν ^ 2 * rs D.ν l (-1) / 8 -
      D.C ip iy * D.Am iy ip * D.Am iy iy * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 4 -
      D.C iy ip * D.Am ip iy * D.Am iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 4,
      -(D.C iq ip * D.Am iq iq ^ 2 * ci D.ν ^ 3 / 8) -
      D.C iq ip * D.Am ip ip ^ 2 * ci D.ν ^ 3 / 16 + D.C ip iq * D.Am iq ip ^ 2 * ci D.ν ^ 3 / 4 -
      D.C ip ip * D.Am iq ip * D.Am iq iq * ci D.ν ^ 3 / 8 -
      D.C iq iq * D.Am ip ip * D.Am iq ip * ci D.ν ^ 3 / 8 +
      D.C ip ip * D.Am ip ip * D.Am iq ip * ci D.ν ^ 3 / 8 +
      D.C iq ip * D.Am ip ip * D.Am iq iq * ci D.ν ^ 3 / 8 +
      D.C iq iq * D.Am iq ip * D.Am iq iq * ci D.ν ^ 3 / 8 +
      7 * D.C iq ip * D.Am ip iq * D.Am iq ip * ci D.ν ^ 3 / 32 +
      D.C ip ip * D.Am iq iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.C iq iy * D.Am iq ip * D.Am iy iq * ci D.ν * rs D.ν l (-3) ^ 2 / 2 +
      D.C iy iq * D.Am iq ip * D.Am iq iy * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C iy iy * D.Am iq iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip ip * D.Am iq iy * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iq ip * D.Am iq iy * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iq iy * D.Am iq ip * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-3) / 4 -
      D.C iq iy * D.Am iq iq * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iy ip * D.Am iq iq * D.Am iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iy iq * D.Am iq ip * D.Am iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C ip iy * D.Am iq ip * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C iq iq * D.Am iq iy * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C iq iy * D.Am ip ip * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-3) / 4 +
      D.C iy ip * D.Am ip ip * D.Am iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C iy ip * D.Am ip iy * D.Am iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iq ip * D.Am ip iy * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 8 -
      D.C iq iy * D.Am iy ip * D.Am iy iy * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2 -
      D.C iy ip * D.Am iq iy * D.Am iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2] ![
      D.C ip ip * D.Am iq ip * D.Am iy iq * rs D.ν l (-3) ^ 3 +
      D.C iq iq * D.Am iq ip * D.Am iy iq * rs D.ν l (-3) ^ 3 -
      2 * D.C iy iy * D.Am iq ip * D.Am iy iq * rs D.ν l (-3) ^ 3 +
      D.C iy ip * D.Am ip ip ^ 2 * ci D.ν ^ 2 * rs D.ν l (-3) / 8 +
      D.C iy ip * D.Am iy iy ^ 2 * rs D.ν l 1 * rs D.ν l (-1) * rs D.ν l (-3) +
      D.C iy iy * D.Am iy ip * D.Am iy iy * rs D.ν l (-1) * rs D.ν l (-3) ^ 2 +
      D.C iy iy * D.Am iy ip * D.Am iy iy * rs D.ν l (-1) ^ 2 * rs D.ν l (-3) +
      D.C ip ip * D.Am ip ip * D.Am iy ip * ci D.ν * rs D.ν l (-3) ^ 2 / 2 +
      D.C ip iq * D.Am iq ip * D.Am iy ip * ci D.ν * rs D.ν l (-3) ^ 2 / 2 +
      D.C iq ip * D.Am ip ip * D.Am iy iq * ci D.ν * rs D.ν l (-3) ^ 2 / 2 +
      D.C iy iq * D.Am iq ip * D.Am iq iq * ci D.ν * rs D.ν l (-3) ^ 2 / 2 -
      D.C ip ip * D.Am iy ip * D.Am iy iy * rs D.ν l (-1) * rs D.ν l (-3) ^ 2 -
      D.C ip ip * D.Am iy ip * D.Am iy iy * rs D.ν l (-1) ^ 2 * rs D.ν l (-3) -
      D.C iq iy * D.Am iy ip * D.Am iy iq * rs D.ν l (-1) * rs D.ν l (-3) ^ 2 -
      D.C iy ip * D.Am iq iy * D.Am iy iq * rs D.ν l 1 * rs D.ν l (-3) ^ 2 -
      D.C iy iq * D.Am iq ip * D.Am iy iy * rs D.ν l (-1) * rs D.ν l (-3) ^ 2 -
      D.C iy iq * D.Am iq ip * D.Am iy iy * rs D.ν l (-1) ^ 2 * rs D.ν l (-3) -
      D.C ip iy * D.Am iy ip ^ 2 * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2 -
      D.C iq ip * D.Am iq iq * D.Am iy iq * ci D.ν * rs D.ν l (-3) ^ 2 / 2 -
      D.C iy iy * D.Am ip ip * D.Am iy ip * ci D.ν * rs D.ν l (-3) ^ 2 / 2 -
      D.C ip iq * D.Am iq ip * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-3) / 4 -
      D.C iq ip * D.Am ip iq * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-3) / 4 -
      D.C iy iq * D.Am iq ip * D.Am iq iq * ci D.ν ^ 2 * rs D.ν l (-3) / 4 -
      D.C iy ip * D.Am ip iq * D.Am iq ip * ci D.ν ^ 2 * rs D.ν l (-3) / 16 +
      D.C iy ip * D.Am ip iq * D.Am iq ip * ci D.ν * rs D.ν l (-3) ^ 2 / 4 +
      D.C iy iq * D.Am ip ip * D.Am iq ip * ci D.ν ^ 2 * rs D.ν l (-3) / 4 +
      D.C iq ip * D.Am iy iq * D.Am iy iy * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2 -
      D.C iy ip * D.Am ip ip * D.Am iy iy * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2 -
      D.C iy ip * D.Am ip iy * D.Am iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l (-3) / 2 -
      D.C iy iq * D.Am iq iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2 -
      D.C iy ip * D.Am ip iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 4] := by
  have y5 : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c3, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_p3 hAs hν hC hP, cj_c1_three hAs hν hP, y5, y7, z3]
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, y5, y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

set_option maxHeartbeats 4000000 in
/-- The third-order harmonic coefficient at `m = −1` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c3_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c3 (-1) = Sum.elim ![-(D.Am ip ip ^ 2 * D.Ap ip ip * ci D.ν ^ 3 / 16) -
      D.Am ip ip * D.Am iq ip * D.Ap ip iq * ci D.ν ^ 3 / 4 -
      D.C ip iq * D.C iq ip * D.Am iq iq * ci D.ν ^ 3 / 8 -
      D.C ip iq * D.C iq iq * D.Am iq ip * ci D.ν ^ 3 / 8 -
      D.C iq ip * D.C iq iq * D.Am ip iq * ci D.ν ^ 3 / 8 -
      D.Am ip iq * D.Am iq iq * D.Ap iq ip * ci D.ν ^ 3 / 16 -
      D.Am ip iq * D.Am iq ip * D.Ap ip ip * ci D.ν ^ 3 / 32 +
      D.Am iq ip * D.Am iq iq * D.Ap ip iq * ci D.ν ^ 3 / 4 +
      D.C ip ip * D.C ip iq * D.Am iq ip * ci D.ν ^ 3 / 8 +
      D.C ip ip * D.C iq ip * D.Am ip iq * ci D.ν ^ 3 / 8 +
      D.Am ip ip * D.Am ip iq * D.Ap iq ip * ci D.ν ^ 3 / 16 +
      D.C ip ip * D.C ip iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.C ip ip * D.C iy ip * D.Am ip iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C ip iy * D.C iy iq * D.Am iq ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.Am ip iy * D.Am iq ip * D.Ap iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.Am iq ip * D.Am iy iq * D.Ap ip iy * ci D.ν * rs D.ν l (-3) ^ 2 / 2 -
      D.C ip iy * D.C iy iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C iy ip * D.C iy iy * D.Am ip iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip iq * D.C iq iy * D.Am iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C ip iq * D.C iy ip * D.Am iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C ip iy * D.C iq ip * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C ip iy * D.C iy ip * D.Am ip ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C ip iy * D.C iy iq * D.Am iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iq ip * D.C iy iq * D.Am ip iy * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iq iy * D.C iy ip * D.Am ip iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.Am ip ip * D.Am ip iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.Am ip ip * D.Am iy ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.Am ip iq * D.Am iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.Am ip iq * D.Am iy ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.Am ip iy * D.Am iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.Am ip iy * D.Am iy ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.Am iq ip * D.Am iy iq * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l (-3) / 4 -
      D.Am ip iy * D.Am iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C ip iy * D.C iy ip * D.Am ip ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.Am ip ip * D.Am ip iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.Am ip ip * D.Am iy ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l (-3) / 4 +
      D.Am iq iy * D.Am iy ip * D.Ap ip iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.Am ip iy * D.Am iy ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l (-1) / 8 -
      D.C ip iy * D.C iy ip * D.Am iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 -
      D.Am ip iy * D.Am iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 -
      D.Am ip iy * D.Am iy iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 -
      D.Am iy ip * D.Am iy iy * D.Ap ip iy * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2, 0] ![
      D.C ip ip ^ 2 * D.Am iy ip * rs D.ν l (-1) ^ 3 +
      D.C iy iy ^ 2 * D.Am iy ip * rs D.ν l (-1) ^ 3 -
      D.Am iy ip ^ 2 * D.Ap ip iy * rs D.ν l (-1) ^ 3 +
      D.C ip ip * D.C iy iq * D.Am iq ip * rs D.ν l (-1) ^ 3 +
      D.C iq iq * D.C iy iq * D.Am iq ip * rs D.ν l (-1) ^ 3 +
      D.Am iq ip * D.Am iy ip * D.Ap ip iq * rs D.ν l (-1) ^ 3 -
      D.C iq iy * D.C iy iq * D.Am iy ip * rs D.ν l (-1) ^ 3 -
      2 * D.C ip ip * D.C iy iy * D.Am iy ip * rs D.ν l (-1) ^ 3 -
      2 * D.C iy iq * D.C iy iy * D.Am iq ip * rs D.ν l (-1) ^ 3 +
      D.Am ip ip ^ 2 * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 8 +
      D.C iy ip * D.C iy iy * D.Am iy iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 +
      D.C iy ip * D.C iy iy * D.Am iy iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) +
      D.Am iy ip * D.Am iy iy * D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 +
      D.Am iy ip * D.Am iy iy * D.Ap iy iy * rs D.ν l (-1) ^ 2 * rs D.ν l (-3) +
      D.Am iy iy ^ 2 * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3 * rs D.ν l (-1) +
      D.C ip ip * D.C iy ip * D.Am ip ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.C ip iq * D.C iy ip * D.Am iq ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.C iq ip * D.C iy iq * D.Am ip ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.C iq ip * D.C iy iy * D.Am iy iq * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.Am iq ip * D.Am iq iq * D.Ap iy iq * ci D.ν * rs D.ν l (-1) ^ 2 / 2 +
      D.Am iy ip * D.Am iy iq * D.Ap iq iy * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip ip * D.C iy ip * D.Am iy iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 -
      D.C ip ip * D.C iy ip * D.Am iy iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) -
      D.C ip iy * D.C iy ip * D.Am iy ip * rs D.ν l 1 * rs D.ν l (-1) ^ 2 -
      D.C iy ip * D.C iy iq * D.Am iq iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 -
      D.Am ip iy * D.Am iy ip * D.Ap iy ip * rs D.ν l 3 * rs D.ν l (-1) ^ 2 -
      D.Am iq ip * D.Am iy iq * D.Ap iy iy * rs D.ν l (-1) * rs D.ν l (-3) ^ 2 -
      D.Am iq ip * D.Am iy iq * D.Ap iy iy * rs D.ν l (-1) ^ 2 * rs D.ν l (-3) -
      D.Am iq ip * D.Am iy iy * D.Ap iy iq * rs D.ν l 1 * rs D.ν l (-1) ^ 2 -
      D.Am iq ip * D.Am iy iy * D.Ap iy iq * rs D.ν l 1 ^ 2 * rs D.ν l (-1) -
      D.C ip ip * D.C iq ip * D.Am iy iq * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip iq * D.C iq ip * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip iy * D.C iy ip * D.Am iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C iq ip * D.C iy iq * D.Am iq iq * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C iy ip * D.C iy iy * D.Am ip ip * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C iy ip ^ 2 * D.Am ip iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 -
      D.Am iq ip * D.Am iy iq * D.Ap iq iq * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.Am iq iy * D.Am iy ip * D.Ap iy iq * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip ip * D.C iq ip * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C ip iq * D.C iy ip * D.Am iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iq ip * D.C iy ip * D.Am ip iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.Am ip ip * D.Am iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.Am ip iq * D.Am iy ip * D.Ap iq ip * ci D.ν * rs D.ν l (-1) ^ 2 / 4 -
      D.Am ip iy * D.Am iy ip * D.Ap iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 4 -
      D.Am iq ip * D.Am iq iq * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.Am iq ip * D.Am iy iq * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.Am ip iq * D.Am iq ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l (-1) / 16 +
      D.C iq ip * D.C iq iq * D.Am iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.Am ip ip * D.Am iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.Am ip iq * D.Am iq ip * D.Ap iy ip * ci D.ν * rs D.ν l (-1) ^ 2 / 4 +
      D.Am iq ip * D.Am iy iq * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.Am iq iq * D.Am iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 8 +
      D.C iq ip * D.C iy iq * D.Am iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.C iq iy * D.C iy ip * D.Am iy iq * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.Am iq iy * D.Am iy iq * D.Ap iy ip * ci D.ν * rs D.ν l 3 * rs D.ν l (-1) / 2 +
      D.Am iy ip * D.Am iy iy * D.Ap ip ip * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 -
      D.Am ip ip * D.Am iy ip * D.Ap iy iy * ci D.ν * rs D.ν l (-1) * rs D.ν l (-3) / 2 -
      D.Am ip ip * D.Am iy iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.Am iy iq * D.Am iy iy * D.Ap iq ip * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 4] := by
  have y5 : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c3, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_p1 hAs hν hC hP, cj_c1_one hAs hν hC, y5, y7, z3]
  simp only [c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP, c1_neg_one hAs hν, y5,
    y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

set_option maxHeartbeats 4000000 in
/-- The third-order harmonic coefficient at `m = 1` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c3_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c3 (1) = Sum.elim ![0, -(D.C ip iq * D.C iq ip ^ 2 * ci D.ν ^ 3 / 8) +
      D.C ip ip ^ 2 * D.C iq ip * ci D.ν ^ 3 / 8 + D.C iq ip * D.C iq iq ^ 2 * ci D.ν ^ 3 / 8 -
      3 * D.C iq ip * D.Am ip iq * D.Ap iq ip * ci D.ν ^ 3 / 16 -
      3 * D.C ip ip * D.Am iq iq * D.Ap iq ip * ci D.ν ^ 3 / 32 -
      D.C ip ip * D.C iq ip * D.C iq iq * ci D.ν ^ 3 / 4 -
      D.C ip ip * D.Am iq ip * D.Ap ip ip * ci D.ν ^ 3 / 8 -
      D.C iq iq * D.Am ip ip * D.Ap iq ip * ci D.ν ^ 3 / 8 -
      D.C iq iq * D.Am iq ip * D.Ap iq iq * ci D.ν ^ 3 / 8 -
      D.C iq ip * D.Am iq iq * D.Ap iq iq * ci D.ν ^ 3 / 16 +
      D.C iq ip * D.Am iq ip * D.Ap ip iq * ci D.ν ^ 3 / 4 +
      D.C ip ip * D.Am ip ip * D.Ap iq ip * ci D.ν ^ 3 / 8 +
      D.C ip ip * D.Am iq ip * D.Ap iq iq * ci D.ν ^ 3 / 8 +
      D.C iq ip * D.Am ip ip * D.Ap iq iq * ci D.ν ^ 3 / 8 +
      D.C iq iq * D.Am iq ip * D.Ap ip ip * ci D.ν ^ 3 / 8 +
      D.C ip iq * D.Am iq ip * D.Ap iq ip * ci D.ν ^ 3 / 16 +
      D.C iq ip * D.Am iq iq * D.Ap ip ip * ci D.ν ^ 3 / 16 +
      3 * D.C iq iq * D.Am iq iq * D.Ap iq ip * ci D.ν ^ 3 / 32 +
      D.C iq iy * D.C iy ip * D.C iy iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C iy iy * D.Am iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 +
      D.C iy iy * D.Am iy ip * D.Ap iq iy * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip ip * D.C iq iy * D.C iy ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip ip * D.Am iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 -
      D.C ip ip * D.Am iy ip * D.Ap iq iy * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C iq iy * D.Am iq ip * D.Ap iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C iy iq * D.Am iq ip * D.Ap iq iy * ci D.ν * rs D.ν l (-1) ^ 2 / 2 -
      D.C ip ip * D.C iq iy * D.C iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C ip ip * D.Am iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.C ip ip * D.Am iy ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C ip iy * D.C iq ip * D.C iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C ip iy * D.Am iy ip * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iq ip * D.Am ip iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.C iq ip * D.Am iy ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iq iy * D.Am ip ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iq iy * D.Am iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iq iy * D.Am iy ip * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iy ip * D.Am ip ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 -
      D.C iy ip * D.Am ip iy * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iy ip * D.Am iq iy * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iy iq * D.Am iq ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C ip iy * D.Am iq ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq ip * D.C iq iy * D.C iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iq ip * D.Am iq iy * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq ip * D.Am iy iq * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C iq iq * D.C iq iy * D.C iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iq iq * D.Am iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq iq * D.Am iy ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C iq iy * D.Am iy ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iy ip * D.Am iq ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iy ip * D.Am iq iy * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq iy * D.Am iq iq * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq iy * D.Am iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iy ip * D.Am iq iq * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iy iq * D.Am iq iy * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq iy * D.Am iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.C iq iy * D.Am iy iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iy ip * D.Am iq iy * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iy ip * D.Am iy iy * D.Ap iq iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2] ![
      D.C ip ip ^ 2 * D.C iy ip * rs D.ν l 1 ^ 3 + D.C iy ip * D.C iy iy ^ 2 * rs D.ν l 1 ^ 3 -
      D.C ip iy * D.C iy ip ^ 2 * rs D.ν l 1 ^ 3 +
      D.C ip ip * D.Am iq ip * D.Ap iy iq * rs D.ν l 1 ^ 3 +
      D.C iq iq * D.Am iq ip * D.Ap iy iq * rs D.ν l 1 ^ 3 +
      D.C iy ip * D.Am iq ip * D.Ap ip iq * rs D.ν l 1 ^ 3 -
      D.C iy ip * D.Am iq iy * D.Ap iy iq * rs D.ν l 1 ^ 3 -
      2 * D.C ip ip * D.C iy ip * D.C iy iy * rs D.ν l 1 ^ 3 -
      2 * D.C iy iy * D.Am iq ip * D.Ap iy iq * rs D.ν l 1 ^ 3 +
      D.C iy ip * D.Am iy iy * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l 3 +
      D.C iy ip * D.Am iy iy * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) +
      D.C iy iy * D.Am iy ip * D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 +
      D.C iy iy * D.Am iy ip * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) +
      D.C iy iy * D.Am iy iy * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3 ^ 2 +
      D.C iy iy * D.Am iy iy * D.Ap iy ip * rs D.ν l 1 ^ 2 * rs D.ν l 3 +
      D.C ip ip * D.Am ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C ip iq * D.Am iq ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C iq ip * D.C iy iq * D.C iy iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C iq ip * D.Am ip ip * D.Ap iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C iq iy * D.C iy ip * D.C iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C iy ip * D.Am iy ip * D.Ap ip iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 +
      D.C iy iy * D.Am iy ip * D.Ap ip ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip ip * D.Am iy ip * D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 -
      D.C ip ip * D.Am iy ip * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) -
      D.C ip ip * D.Am iy iy * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3 ^ 2 -
      D.C ip ip * D.Am iy iy * D.Ap iy ip * rs D.ν l 1 ^ 2 * rs D.ν l 3 -
      D.C iq iy * D.Am iy ip * D.Ap iy iq * rs D.ν l 1 ^ 2 * rs D.ν l (-1) -
      D.C iy ip * D.Am ip iy * D.Ap iy ip * rs D.ν l 1 ^ 2 * rs D.ν l 3 -
      D.C iy ip * D.Am iy ip * D.Ap ip iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) -
      D.C iy iq * D.Am iq ip * D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) ^ 2 -
      D.C iy iq * D.Am iq ip * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l (-1) -
      D.C ip ip * D.C iq ip * D.C iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip ip * D.Am iy ip * D.Ap ip ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip iq * D.C iq ip * D.C iy ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C iq ip * D.Am iq iq * D.Ap iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C iy ip * D.Am ip iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C iy iq * D.Am iq ip * D.Ap iq iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C iy iy * D.Am ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip ip * D.C iq ip * D.C iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C ip ip * D.Am iy iq * D.Ap iq ip * ci D.ν * rs D.ν l 1 ^ 2 / 4 -
      D.C ip iq * D.Am iq ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iq ip * D.Am ip iq * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iy ip * D.Am ip iq * D.Ap iq ip * ci D.ν * rs D.ν l 1 ^ 2 / 4 -
      D.C iy iq * D.Am ip ip * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C iy iq * D.Am iq ip * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.C ip ip * D.Am iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 16 +
      D.C iq ip * D.C iq iq * D.C iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iq ip * D.Am iy ip * D.Ap ip iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iy ip * D.Am iy iq * D.Ap iq iy * ci D.ν * rs D.ν l 1 ^ 2 / 4 +
      D.C iy iq * D.Am iq ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iy iy * D.Am iy iq * D.Ap iq ip * ci D.ν * rs D.ν l 1 ^ 2 / 4 +
      D.C ip iq * D.Am iy ip * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iq ip * D.Am iy iq * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iq ip * D.Am iy iq * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iy iq * D.Am iq iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iq iq * D.Am iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 16 +
      D.C ip iy * D.Am iy ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iq ip * D.Am iy iq * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.C iq ip * D.Am iy iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iy ip * D.Am iy iy * D.Ap ip ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iy iq * D.Am iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iy iq * D.Am iy ip * D.Ap iq iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 -
      D.C ip iy * D.Am iy ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 -
      D.C iy ip * D.Am ip ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.C iq iy * D.Am iy iq * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 4 +
      D.C iy iq * D.Am iy iy * D.Ap iq ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 4] := by
  have y5 : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c3, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m1 hAs hν hC hP, cj_c1_neg_one hAs hν hP, y5, y7, z3]
  simp only [c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν, c1_one hAs hν, y5, y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

set_option maxHeartbeats 4000000 in
/-- The third-order harmonic coefficient at `m = 3` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c3_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c3 (3) = Sum.elim ![D.Am ip ip * D.Ap ip ip ^ 2 * ci D.ν ^ 3 / 16 -
      3 * D.Am ip ip * D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 3 / 32 -
      D.Am iq ip * D.Ap ip iq * D.Ap iq iq * ci D.ν ^ 3 / 4 -
      D.C ip ip * D.C iq ip * D.Ap ip iq * ci D.ν ^ 3 / 8 -
      D.C ip iq * D.C iq ip * D.Ap ip ip * ci D.ν ^ 3 / 16 -
      D.C ip ip * D.C ip iq * D.Ap iq ip * ci D.ν ^ 3 / 32 -
      D.Am ip iq * D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 3 / 48 +
      D.Am iq ip * D.Ap ip ip * D.Ap ip iq * ci D.ν ^ 3 / 4 +
      D.C iq ip * D.C iq iq * D.Ap ip iq * ci D.ν ^ 3 / 8 +
      D.C ip iq * D.C iq ip * D.Ap iq iq * ci D.ν ^ 3 / 16 +
      D.Am iq iq * D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 3 / 16 +
      D.C ip iq * D.C iq iq * D.Ap iq ip * ci D.ν ^ 3 / 32 +
      D.Am ip iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 48 +
      D.C ip iy * D.C iy iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 +
      D.C iy ip * D.C iy iy * D.Ap ip iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip ip * D.C ip iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 -
      D.C ip ip * D.C iy ip * D.Ap ip iy * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.Am iq ip * D.Ap ip iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 2 -
      D.C ip iy * D.C iy ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.Am ip ip * D.Ap ip iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.Am ip iy * D.Ap ip ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.Am iq ip * D.Ap ip iy * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 -
      D.Am iy ip * D.Ap ip ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C ip iy * D.C iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C ip iy * D.C iy ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq ip * D.C iy iq * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.C iq iy * D.C iy ip * D.Ap ip iq * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.Am ip iy * D.Ap ip ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 5 / 4 +
      D.Am iq iy * D.Ap ip iq * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.Am iy ip * D.Ap ip ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l 1 / 4 +
      D.Am iy ip * D.Ap ip iq * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 4 +
      D.C ip iq * D.C iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C ip iq * D.C iy ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C ip iy * D.C iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.Am ip ip * D.Ap ip iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.Am ip iy * D.Ap iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 5 / 8 +
      D.Am iy iq * D.Ap ip iy * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.Am ip iq * D.Ap iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 12 +
      D.C ip iy * D.C iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.Am ip iy * D.Ap iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 3 * rs D.ν l 5 / 2 +
      D.Am iy ip * D.Ap ip iy * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 2 +
      D.Am iy iy * D.Ap ip iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2,
      -(3 * D.Am iq ip * D.Ap iq iq ^ 2 * ci D.ν ^ 3 / 32) -
      D.Am ip iq * D.Ap iq ip ^ 2 * ci D.ν ^ 3 / 64 + D.C iq ip ^ 2 * D.Ap ip iq * ci D.ν ^ 3 / 16 +
      D.Am iq ip * D.Ap ip ip ^ 2 * ci D.ν ^ 3 / 32 + D.C ip ip ^ 2 * D.Ap iq ip * ci D.ν ^ 3 / 64 +
      D.C iq iq ^ 2 * D.Ap iq ip * ci D.ν ^ 3 / 64 -
      3 * D.C ip ip * D.C iq ip * D.Ap iq iq * ci D.ν ^ 3 / 32 -
      D.Am ip ip * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 16 -
      D.C ip ip * D.C iq ip * D.Ap ip ip * ci D.ν ^ 3 / 32 -
      D.C ip ip * D.C iq iq * D.Ap iq ip * ci D.ν ^ 3 / 32 +
      D.Am iq ip * D.Ap ip ip * D.Ap iq iq * ci D.ν ^ 3 / 16 +
      D.Am iq iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 24 +
      D.C iq ip * D.C iq iq * D.Ap ip ip * ci D.ν ^ 3 / 32 +
      D.Am iq ip * D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 3 / 32 +
      D.Am iq iq * D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 3 / 48 +
      3 * D.C iq ip * D.C iq iq * D.Ap iq iq * ci D.ν ^ 3 / 32 -
      D.C ip ip * D.C iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 -
      D.C ip ip * D.C iy ip * D.Ap iq iy * ci D.ν * rs D.ν l 1 ^ 2 / 4 -
      D.Am iq ip * D.Ap iq iy * D.Ap iy iq * ci D.ν * rs D.ν l 1 ^ 2 / 4 -
      D.Am ip ip * D.Ap iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 1 / 8 -
      D.C ip ip * D.C iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 -
      D.C ip ip * D.C iy ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 16 -
      D.C ip iy * D.C iy ip * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 1 / 16 -
      D.Am ip iy * D.Ap iq ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 -
      D.Am iq ip * D.Ap iq iy * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 1 / 16 -
      D.Am iy ip * D.Ap ip iy * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l (-1) / 16 +
      D.C iq iy * D.C iy iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 +
      D.C iy ip * D.C iy iy * D.Ap iq iy * ci D.ν * rs D.ν l 1 ^ 2 / 4 +
      D.C ip iy * D.C iq ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq ip * D.C iq iy * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq ip * D.C iy ip * D.Ap ip iy * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iq ip * D.C iy iq * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.C iq iy * D.C iy ip * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq iy * D.C iy ip * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.Am iq iy * D.Ap ip ip * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 5 / 8 +
      D.Am iq iy * D.Ap iq iq * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.Am iy ip * D.Ap ip ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 8 +
      D.Am iy ip * D.Ap iq iq * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l (-1) / 8 +
      D.C iq iq * D.C iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 +
      D.C iq iq * D.C iy ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 16 +
      D.C iq iy * D.C iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 +
      D.Am iq ip * D.Ap ip iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 +
      D.Am iq iy * D.Ap iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 5 / 16 +
      D.Am iy iq * D.Ap iq ip * D.Ap iq iy * ci D.ν ^ 2 * rs D.ν l 1 / 16 +
      D.Am iq iq * D.Ap iq iy * D.Ap iy ip * ci D.ν ^ 2 * rs D.ν l 3 / 24 +
      D.C iq iy * D.C iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 4 +
      D.Am iq iy * D.Ap iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 3 * rs D.ν l 5 / 4 +
      D.Am iy ip * D.Ap iq iy * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l (-1) / 4 +
      D.Am iy iy * D.Ap iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 4] ![
      D.C ip ip ^ 2 * D.Ap iy ip * rs D.ν l 3 ^ 3 + D.C iy iy ^ 2 * D.Ap iy ip * rs D.ν l 3 ^ 3 -
      D.Am ip iy * D.Ap iy ip ^ 2 * rs D.ν l 3 ^ 3 +
      D.Am iq ip * D.Ap ip iq * D.Ap iy ip * rs D.ν l 3 ^ 3 -
      2 * D.C ip ip * D.C iy iy * D.Ap iy ip * rs D.ν l 3 ^ 3 +
      D.Am iy ip * D.Ap ip ip ^ 2 * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iy ip * D.C iy iy * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 ^ 2 +
      D.C iy ip * D.C iy iy * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l 3 +
      D.Am iy ip * D.Ap iy iy ^ 2 * rs D.ν l 1 * rs D.ν l 3 * rs D.ν l (-1) +
      D.Am iy iy * D.Ap iy ip * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 ^ 2 +
      D.Am iy iy * D.Ap iy ip * D.Ap iy iy * rs D.ν l 3 ^ 2 * rs D.ν l 5 +
      D.C ip iy * D.C iy ip * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 +
      D.C iq ip * D.C iy iy * D.Ap iy iq * ci D.ν * rs D.ν l 3 ^ 2 / 2 +
      D.C iy ip * D.C iy iy * D.Ap ip ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 +
      D.Am iq iy * D.Ap iy ip * D.Ap iy iq * ci D.ν * rs D.ν l 3 ^ 2 / 2 +
      D.C iy ip ^ 2 * D.Ap ip iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 -
      D.C ip ip * D.C iy ip * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 ^ 2 -
      D.C ip ip * D.C iy ip * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l 3 -
      D.C ip iy * D.C iy ip * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3 ^ 2 -
      D.Am iq ip * D.Ap iy iq * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 ^ 2 -
      D.Am iq ip * D.Ap iy iq * D.Ap iy iy * rs D.ν l 1 ^ 2 * rs D.ν l 3 -
      D.Am iy ip * D.Ap ip iy * D.Ap iy ip * rs D.ν l 3 ^ 2 * rs D.ν l (-1) -
      D.C ip ip * D.C iq ip * D.Ap iy iq * ci D.ν * rs D.ν l 3 ^ 2 / 2 -
      D.C ip ip * D.C iy ip * D.Ap ip ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 -
      D.C ip iq * D.C iq ip * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 2 -
      D.Am iq ip * D.Ap iq iq * D.Ap iy iq * ci D.ν * rs D.ν l 3 ^ 2 / 2 -
      D.C ip ip * D.C iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.C ip ip * D.C iy iq * D.Ap iq ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 -
      D.Am ip ip * D.Ap iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.Am ip iq * D.Ap iq ip * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 -
      D.Am iq ip * D.Ap iq iq * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 -
      D.C ip ip * D.C iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 +
      D.C iq ip * D.C iq iq * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq ip * D.C iy ip * D.Ap ip iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.C iq iy * D.C iy iq * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 +
      D.C iy iq * D.C iy iy * D.Ap iq ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 +
      D.Am iq ip * D.Ap ip ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 4 +
      D.Am iy ip * D.Ap ip iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 4 +
      D.Am iy iq * D.Ap iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 ^ 2 / 6 +
      D.C ip iq * D.C iy ip * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq ip * D.C iy iq * D.Ap ip ip * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.C iq ip * D.C iy iq * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.Am iq iq * D.Ap iq ip * D.Ap iy iq * ci D.ν ^ 2 * rs D.ν l 3 / 8 +
      D.Am iy iq * D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 12 +
      D.C iq iq * D.C iy iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 +
      D.Am iy ip * D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 2 * rs D.ν l 3 / 16 +
      D.Am iy iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 2 * rs D.ν l 3 / 24 +
      D.C iq ip * D.C iy iq * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iq iy * D.C iy ip * D.Ap iy iq * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.Am iy ip * D.Ap ip ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.Am iy ip * D.Ap iq iy * D.Ap iy iq * ci D.ν * rs D.ν l 3 * rs D.ν l (-1) / 2 +
      D.Am iy iy * D.Ap ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 3 * rs D.ν l 5 / 2 -
      D.Am ip ip * D.Ap iy ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 2 +
      D.C iy ip * D.C iy iq * D.Ap iq iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 4 +
      D.Am iy iq * D.Ap iq ip * D.Ap iy iy * ci D.ν * rs D.ν l 1 * rs D.ν l 3 / 4 +
      D.Am iy iy * D.Ap iq ip * D.Ap iy iq * ci D.ν * rs D.ν l 3 * rs D.ν l 5 / 4] := by
  have y5 : D.c2 (-5) = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have y7 : D.c2 7 = 0 := HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide,
    by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c3, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c2_m3 hAs hν hC hP, y5, y7, z3]
  simp only [c2_one hAs hν hP, c2_three hAs hν, c2_p5 hAs hν, c1_three hAs hν, y5, y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

end Recursion

/-! ## The fourth-order coefficients in closed form -/

section ClosedForm

/-- **The fourth-order shift `a₄` in closed form** (notation of
`ThreeStateThirdOrderGeneral.closedA2`): products of three of the resolvents `rs ν l m`
(`m = −3, −1, 1, 3, 5`) and the critical unit `(jν)⁻¹`, grouped by these products. -/
def closedA4 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  rs ν l 1 ^ 2 * rs ν l 3 * (C ip iy * C iy ip * M iy iy * P iy iy +
      C ip iy * C iy iy * M iy iy * P iy ip + C iy ip * C iy iy * M ip iy * P iy iy -
      C ip ip * C ip iy * M iy iy * P iy ip - C ip ip * C iy ip * M ip iy * P iy iy -
      C ip iy * C iy ip * M ip iy * P iy ip - M ip iy * M iq ip * P iy iq * P iy iy) +
  rs ν l 1 ^ 2 * rs ν l (-1) * (C ip iy * C iy ip * M iy iy * P iy iy +
      C ip iy * C iy iy * M iy ip * P iy iy + C iy ip * C iy iy * M iy iy * P ip iy -
      C ip ip * C ip iy * M iy ip * P iy iy - C ip ip * C iy ip * M iy iy * P ip iy -
      C ip iy * C iq iy * M iy ip * P iy iq - C ip iy * C iy ip * M iy ip * P ip iy -
      C ip iy * C iy iq * M iq ip * P iy iy - M iq ip * M iy iy * P ip iy * P iy iq) +
  rs ν l 1 ^ 3 * (-(C ip iy ^ 2 * C iy ip ^ 2) + C ip ip ^ 2 * C ip iy * C iy ip +
      C ip iy * C iy ip * C iy iy ^ 2 + C ip ip * C ip iy * M iq ip * P iy iq +
      C ip iy * C iq iq * M iq ip * P iy iq + C ip iy * C iy ip * M iq ip * P ip iq -
      C ip iy * C iy ip * M iq iy * P iy iq - 2 * C ip ip * C ip iy * C iy ip * C iy iy -
      2 * C ip iy * C iy iy * M iq ip * P iy iq) +
  rs ν l 1 * rs ν l 3 ^ 2 * (C ip iy * C iy iy * M iy iy * P iy ip +
      C iy ip * C iy iy * M ip iy * P iy iy + M ip iy * M iy iy * P iy ip * P iy iy -
      C ip ip * C ip iy * M iy iy * P iy ip - C ip ip * C iy ip * M ip iy * P iy iy -
      C ip iy * C iy ip * M ip iy * P iy ip - M ip iy * M iq ip * P iy iq * P iy iy) +
  rs ν l 1 * rs ν l 3 * rs ν l (-1) * (M ip iy * M iy ip * P iy iy ^ 2 +
      M iy iy ^ 2 * P ip iy * P iy ip) +
  rs ν l 1 * rs ν l (-1) ^ 2 * (C ip iy * C iy iy * M iy ip * P iy iy +
      C iy ip * C iy iy * M iy iy * P ip iy + M iy ip * M iy iy * P ip iy * P iy iy -
      C ip ip * C ip iy * M iy ip * P iy iy - C ip ip * C iy ip * M iy iy * P ip iy -
      C ip iy * C iy ip * M iy ip * P ip iy - C ip iy * C iy iq * M iq ip * P iy iy -
      C iy ip * C iy iq * M iq iy * P ip iy - M iq ip * M iy iy * P ip iy * P iy iq) +
  rs ν l 3 ^ 2 * rs ν l 5 * (M ip iy * M iy iy * P iy ip * P iy iy) +
  rs ν l 3 ^ 2 * rs ν l (-1) * (-(M ip iy * M iy ip * P ip iy * P iy ip)) +
  rs ν l 3 ^ 3 * (-(M ip iy ^ 2 * P iy ip ^ 2) + C ip ip ^ 2 * M ip iy * P iy ip +
      C iy iy ^ 2 * M ip iy * P iy ip + M ip iy * M iq ip * P ip iq * P iy ip -
      2 * C ip ip * C iy iy * M ip iy * P iy ip) +
  rs ν l 3 * rs ν l (-1) ^ 2 * (-(M ip iy * M iy ip * P ip iy * P iy ip)) +
  rs ν l (-1) ^ 2 * rs ν l (-3) * (M iy ip * M iy iy * P ip iy * P iy iy -
      M iq ip * M iy iq * P ip iy * P iy iy) +
  rs ν l (-1) ^ 3 * (-(M iy ip ^ 2 * P ip iy ^ 2) + C ip ip ^ 2 * M iy ip * P ip iy +
      C iy iy ^ 2 * M iy ip * P ip iy + C ip ip * C iy iq * M iq ip * P ip iy +
      C iq iq * C iy iq * M iq ip * P ip iy + M iq ip * M iy ip * P ip iq * P ip iy -
      C iq iy * C iy iq * M iy ip * P ip iy - 2 * C ip ip * C iy iy * M iy ip * P ip iy -
      2 * C iy iq * C iy iy * M iq ip * P ip iy) +
  rs ν l (-1) * rs ν l (-3) ^ 2 * (-(M iq ip * M iy iq * P ip iy * P iy iy)) +
  rs ν l 1 ^ 2 * (C ip iy * C iy ip * M iy iq * P iq iy + C ip iy * C iy iy * M iy iq * P iq ip +
      C iy ip * C iy iy * M ip iq * P iq iy - C ip ip * C ip iy * M iy iq * P iq ip -
      C ip ip * C iy ip * M ip iq * P iq iy - C ip iy * C iy ip * M ip iq * P iq ip -
      M ip iq * M iq ip * P iq iy * P iy iq - 2 * C ip ip * C ip iq * C iq iy * C iy ip -
      2 * C ip ip * C ip iy * C iq ip * C iy iq - 2 * C ip ip * C ip iy * M iy ip * P ip ip -
      2 * C ip ip * C iy ip * M ip ip * P ip iy - 2 * C ip iq * C ip iy * C iq ip * C iy ip -
      2 * C ip iq * C iq iy * M iq ip * P iy iq - 2 * C ip iy * C iq ip * M iq iq * P iy iq -
      2 * C ip iy * C iy ip * M ip iy * P iy ip - 2 * C ip iy * C iy iq * M iq ip * P iq iq -
      2 * C ip iy * C iy iy * M ip ip * P iy ip - 2 * C iy ip * C iy iy * M ip iy * P ip ip -
      2 * M ip ip * M iq ip * P ip iy * P iy iq + 2 * C ip ip * C ip iy * M ip ip * P iy ip +
      2 * C ip ip * C iy ip * M ip iy * P ip ip + 2 * C ip iq * C ip iy * M iq ip * P iy ip +
      2 * C ip iq * C iq iy * C iy ip * C iy iy + 2 * C ip iy * C iq ip * C iy iq * C iy iy +
      2 * C ip iy * C iq ip * M ip ip * P iy iq + 2 * C ip iy * C iq iy * C iy ip * C iy iq +
      2 * C ip iy * C iy ip * M iy ip * P ip iy + 2 * C ip iy * C iy iy * M iy ip * P ip ip +
      2 * C iy ip * C iy iy * M ip ip * P ip iy +
      2 * M ip iy * M iq ip * P ip ip * P iy iq) / (4 * (I * ν)) +
  rs ν l 1 * rs ν l 3 * (2 * C iy ip ^ 2 * M ip iy * P ip iy + 2 * C ip iy ^ 2 * M iy ip * P iy ip +
      C ip iy * C iq iy * M iy iq * P iy ip + C ip iy * C iy iq * M iy iy * P iq ip +
      C iq iy * C iy ip * M ip iq * P iy iy + C iy ip * C iy iq * M ip iy * P iq iy +
      M ip iq * M iy iy * P iq iy * P iy ip + M ip iy * M iy iq * P iq ip * P iy iy -
      2 * M ip ip * M ip iy * P iy ip * P iy iy - 2 * M ip iy * M iy iy * P ip ip * P iy ip +
      2 * C ip iq * C iq iy * M iy iy * P iy ip + 2 * C ip iq * C iy ip * M iq iy * P iy iy +
      2 * C ip iy * C iq ip * M iy iy * P iy iq + 2 * C ip iy * C iy ip * M ip ip * P iy iy +
      2 * C ip iy * C iy ip * M iy iy * P ip ip + 2 * C ip iy * C iy iq * M iq iy * P iy ip +
      2 * C iq ip * C iy iq * M ip iy * P iy iy + 2 * C iq iy * C iy ip * M ip iy * P iy iq +
      2 * M ip ip * M iy iy * P ip iy * P iy ip +
      2 * M ip iy * M iy ip * P ip ip * P iy iy) / (4 * (I * ν)) +
  rs ν l 1 * rs ν l (-1) * (-(2 * C iy ip ^ 2 * M ip iy * P ip iy) -
      2 * C ip iy ^ 2 * M iy ip * P iy ip + M ip iq * M iy ip * P iq iy * P iy iy +
      M iy iq * M iy iy * P ip iy * P iq ip - 2 * C ip iy * C iy ip * M ip ip * P iy iy -
      2 * C ip iy * C iy ip * M iy iy * P ip ip - 2 * M ip ip * M iy iy * P ip iy * P iy ip -
      2 * M ip iy * M iy ip * P ip ip * P iy iy + 2 * C ip iq * C iq iy * M iy ip * P iy iy +
      2 * C ip iq * C iy ip * M iy iy * P iq iy + 2 * C ip iy * C iq ip * M iy iq * P iy iy +
      2 * C ip iy * C iy iq * M iy ip * P iq iy + 2 * C iq ip * C iy iq * M iy iy * P ip iy +
      2 * C iq iy * C iy ip * M iy iq * P ip iy + 2 * M ip ip * M iy ip * P ip iy * P iy iy +
      2 * M iy ip * M iy iy * P ip ip * P ip iy) / (4 * (I * ν)) +
  rs ν l 3 ^ 2 * (-(6 * C ip ip * C ip iq * M iq iy * P iy ip) -
      6 * C ip ip * C ip iy * M ip ip * P iy ip - 6 * C ip ip * C iq ip * M ip iy * P iy iq -
      6 * C ip ip * C iy ip * M ip iy * P ip ip - 6 * C ip iq * C iq ip * M ip iy * P iy ip -
      6 * M ip iy * M iq ip * P iq iq * P iy iq - 3 * C ip ip * C iq iy * M ip iq * P iy ip -
      3 * C ip ip * C iy iq * M ip iy * P iq ip - 3 * M ip iq * M ip iy * P iq ip * P iy ip +
      2 * M ip iy * M iy iq * P iq iy * P iy ip + 3 * C iq iy * C iy iq * M ip iy * P iy ip +
      3 * C iq iy * C iy iy * M ip iq * P iy ip + 3 * C iy iq * C iy iy * M ip iy * P iq ip +
      3 * M ip iy * M iy ip * P ip iy * P iy ip + 6 * C ip iq * C iy iy * M iq iy * P iy ip +
      6 * C ip iy * C iy ip * M ip iy * P iy ip + 6 * C ip iy * C iy iy * M ip ip * P iy ip +
      6 * C iq ip * C iy iy * M ip iy * P iy iq + 6 * C iy ip * C iy iy * M ip iy * P ip ip +
      6 * M ip iy * M iq iy * P iy ip * P iy iq) / (12 * (I * ν)) +
  rs ν l 3 * rs ν l 5 * (M ip iq * M iq iy * P iy ip * P iy iy +
      M ip iy * M iy iy * P iq ip * P iy iq + 2 * M ip ip * M ip iy * P iy ip * P iy iy +
      2 * M ip iy * M iy iy * P ip ip * P iy ip) / (4 * (I * ν)) +
  rs ν l 3 * rs ν l (-1) * (M ip iy * M iy ip * P iq iy * P iy iq +
      M iq iy * M iy iq * P ip iy * P iy ip) / (2 * (I * ν)) +
  rs ν l (-1) ^ 2 * (M ip iq * M iq ip * P ip iy * P iy ip - M ip iq * M iy ip * P ip iy * P iq ip -
      M ip iy * M iy ip * P ip iy * P iy ip - 2 * C ip ip * C ip iq * M iy ip * P iq iy -
      2 * C ip ip * C iq ip * M iy iq * P ip iy - 2 * C ip iq * C iq ip * M iy ip * P ip iy -
      2 * C ip iq * C iy iq * M iq ip * P iq iy - 2 * C ip iy * C iy ip * M iy ip * P ip iy -
      2 * C ip iy * C iy iy * M iy ip * P ip ip - 2 * C iq ip * C iy iq * M iq iq * P ip iy -
      2 * C iy ip * C iy iy * M ip ip * P ip iy - 2 * M iq ip * M iy iq * P ip iy * P iq iq -
      2 * M iq iy * M iy ip * P ip iy * P iy iq + 2 * C ip ip * C ip iy * M iy ip * P ip ip +
      2 * C ip ip * C iy ip * M ip ip * P ip iy + 2 * C ip iq * C iy ip * M iq ip * P ip iy +
      2 * C ip iq * C iy iy * M iy ip * P iq iy + 2 * C ip iy * C iy iq * M iq ip * P ip ip +
      2 * C iq ip * C iy iq * M ip ip * P ip iy + 2 * C iq ip * C iy iy * M iy iq * P ip iy +
      2 * M iq ip * M iq iq * P ip iy * P iy iq +
      2 * M iy ip * M iy iq * P ip iy * P iq iy) / (4 * (I * ν)) +
  rs ν l (-1) * rs ν l (-3) * (-(M ip ip * M iy ip * P ip iy * P iy iy) -
      M iy ip * M iy iy * P ip ip * P ip iy) / (2 * (I * ν)) +
  rs ν l (-3) ^ 2 * (M iq ip * M iy iq * P ip ip * P ip iy) / (2 * (I * ν)) +
  rs ν l 1 * (-(4 * M ip iy * M iy ip * P ip ip ^ 2) - 4 * M ip ip ^ 2 * P ip iy * P iy ip +
      C ip iy * C iq iq * M iy iq * P iq ip + C iq iq * C iy ip * M ip iq * P iq iy +
      M ip iq * M iy iq * P iq ip * P iq iy - C ip ip * C ip iy * M iy iq * P iq ip -
      C ip ip * C iy ip * M ip iq * P iq iy - C ip iy * C iy ip * M ip iq * P iq ip -
      M ip iq * M iq ip * P iq iy * P iy iq - 8 * C ip iy * C iy ip * M ip ip * P ip ip -
      4 * C ip ip * C ip iq * C iq iy * C iy ip - 4 * C ip ip * C ip iy * C iq ip * C iy iq -
      4 * C ip iq * C ip iy * C iq ip * C iy ip - 4 * C ip iq * C ip iy * M iq ip * P iy ip -
      4 * C ip iq * C iq iy * M ip ip * P iy ip - 4 * C ip iq * C iq iy * M iq ip * P iy iq -
      4 * C ip iq * C iy ip * M ip iy * P iq ip - 4 * C ip iq * C iy ip * M iq iy * P ip ip -
      4 * C ip iq * C iy ip * M iq iy * P iq iq - 4 * C ip iy * C iq ip * M ip iq * P iy ip -
      4 * C ip iy * C iy iq * M ip ip * P iq ip - 4 * C ip iy * C iy iq * M iq ip * P iq iq -
      4 * C iq ip * C iy iq * M ip iy * P ip ip - 4 * C iq iy * C iy ip * M ip iq * P ip ip -
      4 * M ip ip * M iq ip * P ip iy * P iy iq - 4 * M ip iy * M iq ip * P ip ip * P iy iq -
      2 * M ip ip * M ip iq * P iq iy * P iy ip - 2 * M ip iy * M iy iq * P ip ip * P iq ip +
      2 * C ip iq * C ip iy * M iy ip * P iq ip + 2 * C ip iq * C iq iy * M iy iq * P iq ip +
      2 * C ip iq * C iy ip * M ip ip * P iq iy + 2 * C ip iq * C iy ip * M iq iq * P iq iy +
      2 * C ip iy * C iq ip * M iy iq * P ip ip + 2 * C ip iy * C iq ip * M iy iq * P iq iq +
      2 * C ip iy * C iy iq * M iq iq * P iq ip + 2 * C iq ip * C iy ip * M ip iq * P ip iy +
      2 * C iq ip * C iy iq * M ip iq * P iq iy + 2 * C iq iy * C iy ip * M ip iq * P iq iq +
      2 * M ip ip * M iy iq * P ip iy * P iq ip + 2 * M ip iq * M iy ip * P ip ip * P iq iy +
      4 * C ip iq * C iq ip * C iq iy * C iy iq + 4 * C ip iq * C iq iq * C iq iy * C iy ip +
      4 * C ip iq * C iq iy * M iy ip * P ip ip + 4 * C ip iq * C iy ip * M iq ip * P ip iy +
      4 * C ip iy * C iq ip * C iq iq * C iy iq + 4 * C ip iy * C iq ip * M iy ip * P ip iq +
      4 * C ip iy * C iy iq * M iq ip * P ip ip + 4 * C iq ip * C iy iq * M ip ip * P ip iy +
      4 * C iq iy * C iy ip * M ip ip * P ip iq + 4 * M ip ip * M ip iy * P ip ip * P iy ip +
      4 * M ip ip * M iy ip * P ip ip * P ip iy) / (16 * (I * ν) ^ 2) +
  rs ν l 3 * (6 * M ip iy * M iy ip * P ip ip ^ 2 + 6 * M ip ip ^ 2 * P ip iy * P iy ip -
      24 * M ip ip * M ip iy * P ip ip * P iy ip - 12 * C ip ip * C ip iq * M iq iy * P iy ip -
      12 * C ip ip * C iq ip * M ip iy * P iy iq - 12 * C ip iq * C iq ip * M ip iy * P iy ip -
      12 * M ip ip * M ip iy * P iq ip * P iy iq - 12 * M ip iq * M iq iy * P ip ip * P iy ip -
      12 * M ip iy * M iq ip * P iq iq * P iy iq - 3 * C ip ip * C iq iy * M ip iq * P iy ip -
      3 * C ip ip * C iy iq * M ip iy * P iq ip - 3 * M ip iq * M ip iy * P iq ip * P iy ip +
      2 * M ip iq * M iq iq * P iq iy * P iy ip + 2 * M ip iy * M iy iq * P iq ip * P iq iq +
      3 * C iq iq * C iq iy * M ip iq * P iy ip + 3 * C iq iq * C iy iq * M ip iy * P iq ip +
      3 * C iq iy * C iy iq * M ip iq * P iq ip + 3 * M ip iq * M iq ip * P ip iy * P iy ip +
      3 * M ip iy * M iy ip * P ip iq * P iq ip + 4 * M ip ip * M ip iq * P iq iy * P iy ip +
      4 * M ip iy * M iy iq * P ip ip * P iq ip + 6 * C ip iq * C iq iy * M ip ip * P iy ip +
      6 * C ip iq * C iq iy * M iq iq * P iy ip + 6 * C ip iq * C iy ip * M ip iy * P iq ip +
      6 * C ip iq * C iy iq * M iq iy * P iq ip + 6 * C ip iy * C iq ip * M ip iq * P iy ip +
      6 * C ip iy * C iy iq * M ip ip * P iq ip + 6 * C iq ip * C iq iy * M ip iq * P iy iq +
      6 * C iq ip * C iy iq * M ip iy * P ip ip + 6 * C iq ip * C iy iq * M ip iy * P iq iq +
      6 * C iq iy * C iy ip * M ip iq * P ip ip + 6 * M ip iq * M iq iy * P iq iq * P iy ip +
      6 * M ip iy * M iq iq * P iq ip * P iy iq + 12 * C ip iq * C ip iy * M iq ip * P iy ip +
      12 * C ip iq * C iq ip * M iq iy * P iy iq + 12 * C ip iq * C iq iq * M iq iy * P iy ip +
      12 * C ip iq * C iy ip * M iq iy * P ip ip + 12 * C ip iy * C iq ip * M ip ip * P iy iq +
      12 * C ip iy * C iy ip * M ip ip * P ip ip + 12 * C iq ip * C iq iq * M ip iy * P iy iq +
      12 * C iq ip * C iy ip * M ip iy * P ip iq + 12 * M ip ip * M iq iy * P ip iq * P iy ip +
      12 * M ip iy * M iq ip * P ip ip * P iy iq) / (48 * (I * ν) ^ 2) +
  rs ν l 5 * (M ip iq * M iq iy * P iq ip * P iy iq + 2 * M ip ip * M ip iy * P iq ip * P iy iq +
      2 * M ip iq * M iq iy * P ip ip * P iy ip +
      4 * M ip ip * M ip iy * P ip ip * P iy ip) / (16 * (I * ν) ^ 2) +
  rs ν l (-1) * (2 * M ip iy * M iy ip * P ip ip ^ 2 + 2 * M ip ip ^ 2 * P ip iy * P iy ip -
      M ip iq * M iq ip * P ip iy * P iy ip - M ip iq * M iy ip * P ip iy * P iq ip -
      8 * M ip ip * M iy ip * P ip ip * P ip iy - 4 * C ip ip * C ip iq * M iy ip * P iq iy -
      4 * C ip ip * C iq ip * M iy iq * P ip iy - 4 * C ip iq * C ip iy * M iy ip * P iq ip -
      4 * C ip iq * C iq ip * M iy ip * P ip iy - 4 * C ip iq * C iq iy * M iy ip * P ip ip -
      4 * C ip iq * C iq iy * M iy ip * P iq iq - 4 * C ip iq * C iy ip * M ip ip * P iq iy -
      4 * C ip iq * C iy ip * M iq ip * P ip iy - 4 * C ip iq * C iy iq * M iq ip * P iq iy -
      4 * C ip iy * C iq ip * M iy iq * P ip ip - 4 * C ip iy * C iy iq * M iq ip * P ip ip -
      4 * C iq ip * C iy ip * M ip iq * P ip iy - 4 * M ip ip * M iy iq * P ip iy * P iq ip -
      4 * M ip iq * M iy ip * P ip ip * P iq iy - 4 * M iq ip * M iq iq * P ip iy * P iy iq -
      4 * M iq ip * M iy iq * P ip iy * P iq iq + 2 * M ip iq * M iy ip * P iq iq * P iq iy +
      2 * M iq iq * M iy iq * P ip iy * P iq ip + 4 * C ip iq * C iq ip * M iy iq * P iq iy +
      4 * C ip iq * C iq iq * M iy ip * P iq iy + 4 * C ip iy * C iy ip * M ip ip * P ip ip +
      4 * C iq ip * C iq iq * M iy iq * P ip iy + 4 * M ip ip * M iq ip * P ip iy * P iy iq +
      4 * M ip ip * M iy ip * P ip iq * P iq iy + 4 * M iq ip * M iy iq * P ip ip * P ip iy +
      4 * M iq iy * M iy ip * P ip ip * P ip iq) / (16 * (I * ν) ^ 2) +
  rs ν l (-3) * (M ip ip * M iy ip * P ip ip * P ip iy -
      M iq ip * M iy iq * P ip ip * P ip iy) / (4 * (I * ν) ^ 2) +
  (-(24 * C ip iq ^ 2 * C iq ip ^ 2) - 3 * M ip iq ^ 2 * P iq ip ^ 2 -
      18 * M ip iq * M iq ip * P iq iq ^ 2 - 18 * M ip ip ^ 2 * P ip iq * P iq ip +
      3 * C ip ip ^ 2 * M ip iq * P iq ip + 3 * C iq iq ^ 2 * M ip iq * P iq ip +
      12 * C iq ip ^ 2 * M ip iq * P ip iq + 12 * C ip iq ^ 2 * M iq ip * P iq ip +
      24 * C ip ip ^ 2 * C ip iq * C iq ip + 24 * C ip iq * C iq ip * C iq iq ^ 2 -
      48 * C ip ip * C ip iq * C iq ip * C iq iq - 48 * M ip ip * M iq ip * P ip iq * P iq iq -
      36 * C ip iq * C iq ip * M ip iq * P iq ip - 24 * C ip ip * C iq ip * M ip ip * P ip iq -
      24 * C ip iq * C iq iq * M iq ip * P iq iq - 18 * C ip ip * C ip iq * M iq iq * P iq ip -
      18 * C ip ip * C iq ip * M ip iq * P iq iq - 18 * C ip iq * C iq iq * M ip ip * P iq ip -
      18 * C iq ip * C iq iq * M ip iq * P ip ip - 12 * C ip iq * C iq ip * M ip ip * P ip ip -
      12 * C ip iq * C iq ip * M iq iq * P ip ip - 12 * C ip iq * C iq ip * M iq iq * P iq iq -
      8 * M ip ip * M ip iq * P iq ip * P iq iq - 8 * M ip iq * M iq iq * P ip ip * P iq ip -
      6 * C ip ip * C iq iq * M ip iq * P iq ip + 6 * M ip iq * M iq ip * P ip iq * P iq ip +
      8 * M ip ip * M ip iq * P ip ip * P iq ip + 8 * M ip iq * M iq iq * P iq ip * P iq iq +
      12 * M ip ip * M iq iq * P ip iq * P iq ip + 12 * M ip iq * M iq ip * P ip ip * P iq iq +
      18 * C ip ip * C ip iq * M ip ip * P iq ip + 18 * C ip ip * C iq ip * M ip iq * P ip ip +
      18 * C ip iq * C iq iq * M iq iq * P iq ip + 18 * C iq ip * C iq iq * M ip iq * P iq iq +
      24 * C ip ip * C ip iq * M iq ip * P iq iq + 24 * C iq ip * C iq iq * M ip ip * P ip iq +
      36 * C ip iq * C iq ip * M ip ip * P iq iq + 48 * C ip iq * C iq ip * M iq ip * P ip iq +
      48 * M iq ip * M iq iq * P ip ip * P ip iq) / (192 * (I * ν) ^ 3)

/-- **The fourth-order pump `b₄` in closed form** (notation of
`ThreeStateThirdOrderGeneral.closedA2`; the resolvents `rs ν l m`, `m = −3, −1, 1, 3`). -/
def closedB4 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  rs ν l 1 ^ 2 * rs ν l 3 * (C iy ip * M iq iy * M iy iy * P iy iy +
      C iy iy * M iq iy * M iy iy * P iy ip - C ip ip * M iq iy * M iy iy * P iy ip -
      C iy ip * M ip iy * M iq iy * P iy ip) +
  rs ν l 1 ^ 2 * rs ν l (-1) * (C iq iy * C iy ip * C iy iy * M iy iy +
      C iy ip * M iq iy * M iy iy * P iy iy + C iy iy * M iq iy * M iy ip * P iy iy -
      C ip ip * C iq iy * C iy ip * M iy iy - C ip ip * M iq iy * M iy ip * P iy iy -
      C iq iy * M iq ip * M iy iy * P iy iq - C iq iy * M iq iy * M iy ip * P iy iq -
      C iy ip * M iq iy * M iy ip * P ip iy - C iy iq * M iq ip * M iq iy * P iy iy) +
  rs ν l 1 ^ 3 * (C ip ip ^ 2 * C iy ip * M iq iy + C iy ip * C iy iy ^ 2 * M iq iy -
      C ip iy * C iy ip ^ 2 * M iq iy - C iy ip * M iq iy ^ 2 * P iy iq +
      C ip ip * M iq ip * M iq iy * P iy iq + C iq iq * M iq ip * M iq iy * P iy iq +
      C iy ip * M iq ip * M iq iy * P ip iq - 2 * C ip ip * C iy ip * C iy iy * M iq iy -
      2 * C iy iy * M iq ip * M iq iy * P iy iq) +
  rs ν l 1 * rs ν l 3 ^ 2 * (C iy iy * M iq iy * M iy iy * P iy ip -
      C ip ip * M iq iy * M iy iy * P iy ip) +
  rs ν l 1 * rs ν l 3 * rs ν l (-1) * (C iq iy * M iy iy ^ 2 * P iy ip) +
  rs ν l 1 * rs ν l (-1) ^ 2 * (C iq iy * C iy ip * C iy iy * M iy iy +
      C iq iy * M iy ip * M iy iy * P iy iy + C iy iy * M iq iy * M iy ip * P iy iy -
      C ip ip * C iq iy * C iy ip * M iy iy - C ip ip * M iq iy * M iy ip * P iy iy -
      C ip iy * C iq iy * C iy ip * M iy ip - C iq iy * C iy ip * C iy iq * M iq iy -
      C iq iy * M iq ip * M iy iy * P iy iq - C iy iq * M iq ip * M iq iy * P iy iy) +
  rs ν l 1 * rs ν l (-1) * rs ν l (-3) * (C iy ip * M iy iy ^ 2 * P iq iy) +
  rs ν l 1 * rs ν l (-3) ^ 2 * (-(C iy ip * M iq iy * M iy iq * P iq iy)) +
  rs ν l 3 * rs ν l (-1) ^ 2 * (-(C iq iy * M ip iy * M iy ip * P iy ip)) +
  rs ν l (-1) ^ 2 * rs ν l (-3) * (C iq iy * M iy ip * M iy iy * P iy iy +
      C iy iy * M iy ip * M iy iy * P iq iy - C ip ip * M iy ip * M iy iy * P iq iy -
      C iq iy * M iq ip * M iy iq * P iy iy - C iy iq * M iq ip * M iy iy * P iq iy) +
  rs ν l (-1) ^ 3 * (C ip ip ^ 2 * C iq iy * M iy ip + C iq iy * C iy iy ^ 2 * M iy ip -
      C iq iy * M iy ip ^ 2 * P ip iy - C iq iy ^ 2 * C iy iq * M iy ip +
      C ip ip * C iq iy * C iy iq * M iq ip + C iq iq * C iq iy * C iy iq * M iq ip +
      C iq iy * M iq ip * M iy ip * P ip iq - 2 * C ip ip * C iq iy * C iy iy * M iy ip -
      2 * C iq iy * C iy iq * C iy iy * M iq ip) +
  rs ν l (-1) * rs ν l (-3) ^ 2 * (C iy iy * M iy ip * M iy iy * P iq iy -
      C ip ip * M iy ip * M iy iy * P iq iy - C iq iy * M iq ip * M iy iq * P iy iy -
      C iq iy * M iy ip * M iy iq * P iq iy - C iy iq * M iq ip * M iy iy * P iq iy) +
  rs ν l (-3) ^ 3 * (C ip ip * M iq ip * M iy iq * P iq iy + C iq iq * M iq ip * M iy iq * P iq iy -
      2 * C iy iy * M iq ip * M iy iq * P iq iy) +
  rs ν l 1 ^ 2 * (C iy ip * M iq iy * M iy iq * P iq iy + C iy iy * M iq iy * M iy iq * P iq ip -
      C ip ip * M iq iy * M iy iq * P iq ip - C iy ip * M ip iq * M iq iy * P iq ip -
      2 * C ip ip * C iq ip * C iy iq * M iq iy - 2 * C ip ip * C iq iy * C iy ip * M iq iq -
      2 * C ip ip * M iq iy * M iy ip * P ip ip - 2 * C ip iq * C iq ip * C iy ip * M iq iy -
      2 * C iq ip * C iy ip * C iy iy * M ip iy - 2 * C iq ip * M iq iq * M iq iy * P iy iq -
      2 * C iq iy * M iq ip * M iq iq * P iy iq - 2 * C iy ip * M ip iy * M iq iy * P iy ip -
      2 * C iy iq * M iq ip * M iq iy * P iq iq - 2 * C iy iy * M ip ip * M iq iy * P iy ip +
      2 * C ip ip * C iq ip * C iy ip * M ip iy + 2 * C ip ip * M ip ip * M iq iy * P iy ip +
      2 * C ip iq * M iq ip * M iq iy * P iy ip + 2 * C iq ip * C iy iq * C iy iy * M iq iy +
      2 * C iq ip * M ip ip * M iq iy * P iy iq + 2 * C iq ip * M ip iy * M iq ip * P iy iq +
      2 * C iq iy * C iy ip * C iy iq * M iq iy + 2 * C iq iy * C iy ip * C iy iy * M iq iq +
      2 * C iy ip * M iq iy * M iy ip * P ip iy +
      2 * C iy iy * M iq iy * M iy ip * P ip ip) / (4 * (I * ν)) +
  rs ν l 1 * rs ν l 3 * (2 * C iy iq * M iq iy ^ 2 * P iy ip +
      C iq iy * M iq iy * M iy iq * P iy ip + C iy iq * M iq iy * M iy iy * P iq ip -
      2 * C iq ip * M ip iy * M iy iy * P iy ip + 2 * C ip iy * M iq iy * M iy ip * P iy ip +
      2 * C iq ip * M iq iy * M iy iy * P iy iq + 2 * C iq iy * M iq iq * M iy iy * P iy ip +
      2 * C iy ip * M iq iq * M iq iy * P iy iy +
      2 * C iy ip * M iq iy * M iy iy * P ip ip) / (4 * (I * ν)) +
  rs ν l 1 * rs ν l (-1) * (-(2 * C iq iy * C iy ip ^ 2 * M ip iy) +
      2 * C iq iy ^ 2 * C iy ip * M iy iq + C iq iy * M iy iq * M iy iy * P iq ip -
      C iy ip * M ip iy * M iy iy * P iq ip - 2 * C ip iy * C iq ip * C iy ip * M iy iy -
      2 * C ip iy * M iq iy * M iy ip * P iy ip - 2 * C iq ip * M ip iy * M iy ip * P iy iy -
      2 * C iq iy * M ip ip * M iy iy * P iy ip - 2 * C iy ip * M ip ip * M iq iy * P iy iy -
      2 * C iy ip * M iq iy * M iy iy * P iq iq + 2 * C iq ip * C iq iy * C iy iq * M iy iy +
      2 * C iq ip * M iq iy * M iy iq * P iy iy + 2 * C iq iy * M iq iq * M iy ip * P iy iy +
      2 * C iq iy * M iy ip * M iy iy * P ip ip + 2 * C iy ip * M iq iq * M iy iy * P iq iy +
      2 * C iy iq * M iq iy * M iy ip * P iq iy) / (4 * (I * ν)) +
  rs ν l 1 * rs ν l (-3) * (-(C iy ip * M ip iy * M iy ip * P iq iy)) / (2 * (I * ν)) +
  rs ν l 3 ^ 2 * (C iy iy * M iq iq * M iq iy * P iy ip -
      C ip ip * M iq iq * M iq iy * P iy ip) / (2 * (I * ν)) +
  rs ν l 3 * rs ν l (-1) * (C iq iy * M iq iy * M iy iq * P iy ip) / (2 * (I * ν)) +
  rs ν l (-1) ^ 2 * (C ip ip * M ip iy * M iy ip * P iq ip + C iq iy * M ip iq * M iq ip * P iy ip +
      C iy iq * M ip iy * M iq ip * P iq ip - C iq iy * M ip iq * M iy ip * P iq ip -
      C iq iy * M ip iy * M iy ip * P iy ip - C iy iy * M ip iy * M iy ip * P iq ip -
      2 * C ip ip * C iq ip * C iq iy * M iy iq - 2 * C ip ip * M iq iq * M iy ip * P iq iy -
      2 * C ip iq * C iq ip * C iq iy * M iy ip - 2 * C ip iy * C iq ip * C iy iy * M iy ip -
      2 * C ip iy * C iq iy * C iy ip * M iy ip - 2 * C iq ip * C iq iy * C iy iq * M iq iq -
      2 * C iq iy * C iy ip * C iy iy * M ip ip - 2 * C iq iy * M iq ip * M iy iq * P iq iq -
      2 * C iq iy * M iq iy * M iy ip * P iy iq - 2 * C iy iq * M iq ip * M iq iq * P iq iy -
      2 * C iy iy * M iq iy * M iy ip * P iq iq + 2 * C ip ip * C ip iy * C iq ip * M iy ip +
      2 * C ip ip * C iq iy * C iy ip * M ip ip + 2 * C ip ip * M iq iy * M iy ip * P iq iq +
      2 * C ip iq * C iq iy * C iy ip * M iq ip + 2 * C ip iy * C iq ip * C iy iq * M iq ip +
      2 * C iq ip * C iq iy * C iy iq * M ip ip + 2 * C iq ip * C iq iy * C iy iy * M iy iq +
      2 * C iq iy * M iq ip * M iq iq * P iy iq + 2 * C iq iy * M iy ip * M iy iq * P iq iy +
      2 * C iy iq * M iq ip * M iq iy * P iq iq +
      2 * C iy iy * M iq iq * M iy ip * P iq iy) / (4 * (I * ν)) +
  rs ν l (-1) * rs ν l (-3) * (-(2 * C ip iy * M iy ip ^ 2 * P iq iy) -
      C ip iy * M iy ip * M iy iy * P iq ip - C iy ip * M ip iy * M iy ip * P iq iy -
      2 * C iq ip * M iy ip * M iy iy * P ip iy - 2 * C iq iy * M ip ip * M iy ip * P iy iy -
      2 * C iq iy * M iy ip * M iy iy * P iq iq - 2 * C iy ip * M ip ip * M iy iy * P iq iy -
      2 * C iy iq * M iq iy * M iy ip * P iq iy +
      2 * C iq ip * M iy iq * M iy iy * P iq iy) / (4 * (I * ν)) +
  rs ν l (-3) ^ 2 * (C ip iy * M iq ip * M iy iq * P iq ip + C iy ip * M ip iq * M iq ip * P iq iy -
      2 * C iq ip * M iq iq * M iy iq * P iq iy - 2 * C iy iy * M ip ip * M iy ip * P iq iy +
      2 * C ip ip * M ip ip * M iy ip * P iq iy + 2 * C ip iq * M iq ip * M iy ip * P iq iy +
      2 * C iq ip * M ip ip * M iy iq * P iq iy + 2 * C iq ip * M iq ip * M iy iq * P ip iy +
      2 * C iq iy * M iq ip * M iy iq * P iq iq +
      2 * C iy iq * M iq ip * M iq iq * P iq iy) / (4 * (I * ν)) +
  rs ν l 1 * (-(4 * C iq ip ^ 2 * C iy iq * M ip iy) + 2 * C iy ip * M iq iq ^ 2 * P iq iy +
      C iq iq * M iq iy * M iy iq * P iq ip - C ip ip * M iq iy * M iy iq * P iq ip -
      C iy ip * M ip iq * M iq iy * P iq ip - 8 * C iy ip * M iq iq * M iq iy * P iq iq -
      4 * C ip ip * C iq ip * C iy iq * M iq iy - 4 * C ip ip * C iq iy * C iy ip * M iq iq -
      4 * C ip iq * C iq ip * C iy ip * M iq iy - 4 * C ip iq * M iq ip * M iq iy * P iy ip -
      4 * C ip iy * C iq ip * C iy ip * M ip ip - 4 * C ip iy * C iq ip * C iy ip * M iq iq -
      4 * C iq ip * C iq iy * C iy ip * M ip iq - 4 * C iq ip * M ip iq * M iq iy * P iy ip -
      4 * C iq ip * M ip iy * M iq ip * P iy iq - 4 * C iq ip * M ip iy * M iy ip * P ip ip -
      4 * C iq iy * M ip ip * M iq iq * P iy ip - 4 * C iq iy * M iq ip * M iq iq * P iy iq -
      4 * C iy ip * M ip iy * M iq iq * P iq ip - 4 * C iy iq * M ip ip * M iq iy * P iq ip -
      4 * C iy iq * M iq ip * M iq iy * P iq iq - 2 * C iq ip * M ip iy * M iy iq * P iq ip +
      2 * C ip iq * M iq iy * M iy ip * P iq ip + 2 * C iq ip * M iq iy * M iy iq * P ip ip +
      2 * C iq ip * M iq iy * M iy iq * P iq iq + 2 * C iq iy * M iq iq * M iy iq * P iq ip +
      2 * C iy ip * M ip ip * M ip iy * P iq ip + 2 * C iy iq * M iq iq * M iq iy * P iq ip +
      4 * C iq ip * C iq iq * C iy iq * M iq iy + 4 * C iq ip * C iq iy * C iy iq * M iq iq +
      4 * C iq ip * M ip ip * M ip iy * P iy ip + 4 * C iq ip * M iq iy * M iy ip * P ip iq +
      4 * C iq iq * C iq iy * C iy ip * M iq iq + 4 * C iq iy * M iq iq * M iy ip * P ip ip +
      4 * C iy ip * M ip iy * M iq ip * P iq iq + 4 * C iy ip * M iq ip * M iq iq * P ip iy +
      4 * C iy iq * M iq ip * M iq iy * P ip ip) / (16 * (I * ν) ^ 2) +
  rs ν l 3 * (C iq iy * M iq iq ^ 2 * P iy ip + C iy iq * M iq iq * M iq iy * P iq ip -
      2 * C ip ip * M iq iq * M iq iy * P iy ip - 2 * C iq ip * M ip ip * M ip iy * P iy ip -
      2 * C iq ip * M ip iq * M iq iy * P iy ip - 2 * C iq ip * M ip iy * M iq iq * P iy ip +
      2 * C ip iy * M iq ip * M iq iq * P iy ip + 2 * C iq ip * M iq iq * M iq iy * P iy iq +
      2 * C iq iq * M iq iq * M iq iy * P iy ip +
      2 * C iy ip * M iq iq * M iq iy * P ip ip) / (8 * (I * ν) ^ 2) +
  rs ν l (-1) * (-(4 * C ip iy * C iq ip ^ 2 * M iy iq) + 2 * C iq iy * M ip ip ^ 2 * P iy ip -
      C iq iy * M ip iq * M iq ip * P iy ip - C iq iy * M ip iq * M iy ip * P iq ip -
      C iy iq * M ip iy * M iq ip * P iq ip - 8 * C iq iy * M iq iq * M iy ip * P iq iq -
      4 * C ip ip * C iq ip * C iq iy * M iy iq - 4 * C ip ip * M iq iq * M iy ip * P iq iy -
      4 * C ip ip * M iq iy * M iy ip * P iq iq - 4 * C ip iq * C iq ip * C iq iy * M iy ip -
      4 * C ip iq * C iq iy * C iy ip * M iq ip - 4 * C ip iy * C iq ip * C iy iq * M iq ip -
      4 * C ip iy * M iq iq * M iy ip * P iq ip - 4 * C iq ip * C iq iy * C iy ip * M ip iq -
      4 * C iq ip * M ip ip * M iy ip * P ip iy - 4 * C iq ip * M ip iq * M iy ip * P iq iy -
      4 * C iq ip * M iq iq * M iy ip * P ip iy - 4 * C iq ip * M iq iy * M iy iq * P iq iq -
      4 * C iq iy * M ip ip * M iy iq * P iq ip - 4 * C iq iy * M iq ip * M iq iq * P iy iq -
      4 * C iq iy * M iq ip * M iy iq * P iq iq - 4 * C iy ip * M ip ip * M iq iq * P iq iy -
      4 * C iy iq * M iq ip * M iq iq * P iq iy - 4 * C iy iq * M iq ip * M iq iy * P iq iq -
      2 * C iq ip * M ip iy * M iy iq * P iq ip + 2 * C ip iq * M iq iy * M iy ip * P iq ip +
      2 * C ip iy * M ip ip * M iy ip * P iq ip + 2 * C iq ip * M ip iy * M iy ip * P ip ip +
      2 * C iq ip * M ip iy * M iy ip * P iq iq + 2 * C iq iy * M iq iq * M iy iq * P iq ip +
      2 * C iy ip * M ip ip * M ip iy * P iq ip + 4 * C ip iy * C iq ip * C iy ip * M ip ip +
      4 * C ip iy * M iq ip * M iy ip * P iq iq + 4 * C iq ip * C iq iq * C iq iy * M iy iq +
      4 * C iq ip * M iq iq * M iy iq * P iq iy + 4 * C iq ip * M iq iy * M iy ip * P ip iq +
      4 * C iq iq * M iq iq * M iy ip * P iq iy + 4 * C iq iq * M iq iy * M iy ip * P iq iq +
      4 * C iq iy * M ip ip * M iq ip * P iy iq + 4 * C iq iy * M iq ip * M iy iq * P ip ip +
      4 * C iy ip * M ip ip * M iq iy * P iq iq) / (16 * (I * ν) ^ 2) +
  rs ν l (-3) * (2 * C iy ip * M ip ip ^ 2 * P iq iy - C ip iy * M iq ip * M iy iq * P iq ip -
      C iy ip * M ip iq * M iq ip * P iq iy - 4 * C ip iq * M iq ip * M iy ip * P iq iy -
      4 * C iq ip * M ip iq * M iy ip * P iq iy - 4 * C iq ip * M iq ip * M iy iq * P ip iy -
      4 * C iq iy * M iq ip * M iy iq * P iq iq - 4 * C iy iq * M iq ip * M iq iq * P iq iy +
      2 * C ip iy * M ip ip * M iy ip * P iq ip + 4 * C iq ip * M ip ip * M iy ip * P ip iy +
      4 * C iq iy * M ip ip * M iy ip * P iq iq +
      4 * C iy iq * M ip ip * M iq ip * P iq iy) / (16 * (I * ν) ^ 2) +
  (-(16 * C ip iq * C iq ip ^ 2 * M iq iq) - 12 * C iq ip * M iq iq ^ 2 * P iq iq -
      8 * C iq ip ^ 2 * C iq iq * M ip iq - 6 * C ip ip * M iq iq ^ 2 * P iq ip -
      4 * C iq ip * M ip ip ^ 2 * P ip ip - 4 * C iq ip * M ip ip ^ 2 * P iq iq +
      4 * C iq ip * M iq iq ^ 2 * P ip ip + 6 * C iq iq * M iq iq ^ 2 * P iq ip +
      8 * C ip ip * C iq ip ^ 2 * M ip iq + 8 * C ip ip ^ 2 * C iq ip * M iq iq +
      8 * C iq ip * C iq iq ^ 2 * M iq iq + 16 * C ip iq * M iq ip ^ 2 * P iq iq +
      C ip ip * M ip iq * M iq ip * P iq ip - C iq iq * M ip iq * M iq ip * P iq ip -
      18 * C iq ip * M ip iq * M iq iq * P iq ip - 16 * C ip ip * C iq ip * C iq iq * M iq iq -
      16 * C iq ip * M ip ip * M iq ip * P ip iq - 8 * C ip ip * M iq ip * M iq iq * P ip ip -
      8 * C ip iq * C iq ip * C iq iq * M iq ip - 8 * C iq iq * M ip ip * M iq ip * P iq iq -
      8 * C iq iq * M ip ip * M iq iq * P iq ip - 2 * C iq ip * M ip iq * M iq ip * P ip ip +
      2 * C ip iq * M ip ip * M iq ip * P iq ip + 8 * C ip ip * C ip iq * C iq ip * M iq ip +
      8 * C ip ip * M ip ip * M iq ip * P iq iq + 8 * C ip ip * M ip ip * M iq iq * P iq ip +
      8 * C iq iq * M iq ip * M iq iq * P ip ip + 10 * C ip iq * M iq ip * M iq iq * P iq ip +
      10 * C iq ip * M ip ip * M ip iq * P iq ip + 14 * C iq ip * M ip iq * M iq ip * P iq iq +
      16 * C iq ip * M ip ip * M iq iq * P iq iq +
      32 * C iq ip * M iq ip * M iq iq * P ip iq) / (64 * (I * ν) ^ 3)

/-- **The fourth-order quantity in closed form**: `2 Re(ā₂a₃ − b̄₂b₃) + 2 Re(ā₁a₄ − b̄₁b₄)` with
`a₁ = C_pp`, `b₁ = M_qp` and `ThreeStateThirdOrderGeneral.closedA2` … `closedB4`. -/
def closedFourthK (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℝ :=
  2 * (star (closedA2 ν l C P M) * closedA3 ν l C P M -
      star (closedB2 ν l C P M) * closedB3 ν l C P M).re +
    2 * (star (C ip ip) * closedA4 ν l C P M - star (M iq ip) * closedB4 ν l C P M).re

variable {D : HData (Fin 1)} {l : ℝ}

set_option maxHeartbeats 8000000 in
/-- **The fourth-order coefficients of a real three-state core in closed form.** For harmonic
data `D` with one real stable mode (`D.As = [l]`, `ν = D.ν ≠ 0`) whose modal matrices come from a
real system (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ`): `a₄`, `b₄` are
`closedA4`, `closedB4` of `(D.ν, l, D.C, D.Ap, D.Am)`. -/
@[tmio T, powerlib_foundation] theorem coeffs4_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    a4 D = closedA4 D.ν l D.C D.Ap D.Am ∧ b4 D = closedB4 D.ν l D.C D.Ap D.Am := by
  constructor
  · simp only [a4, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c3_p1 hAs hν hC hP,
      c3_m1 hAs hν hC hP, c3_p3 hAs hν hC hP]
    simp [mulVec3]
    simp only [closedA4, ci]
    ring
  · simp only [b4, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c3_m1 hAs hν hC hP,
      c3_m3 hAs hν hC hP, c3_p1 hAs hν hC hP]
    simp [mulVec3]
    simp only [closedB4, ci]
    ring

/-- **The fourth-order quantity of a real three-state core in closed form**:
`fourthK D = closedFourthK D.ν l D.C D.Ap D.Am` (hypotheses of `coeffs4_closed_form`). -/
@[tmio T, powerlib_foundation] theorem fourthK_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    fourthK D = closedFourthK D.ν l D.C D.Ap D.Am := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coeffs_closed_form hAs hν hC hP
  obtain ⟨h7, h8⟩ := coeffs4_closed_form hAs hν hC hP
  rw [fourthK, closedFourthK, h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

end ClosedForm

/-! ## The general three-state core -/

/-- **The fourth-order quantity of the general three-state core in closed form.** -/
@[tmio T, powerlib_foundation] theorem core_fourthK {ω : ℝ} (hω : 0 < ω) (s d l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    fourthK (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
      closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) := by
  rw [coreData_modal]
  exact fourthK_closed_form rfl (show ω / 2 ≠ 0 by positivity) (modalC_star s d B)
    (modalP_star A)

/-! ## The verdict on the fourth-order boundary -/

section Verdict

/-- **The general three-state core on its fourth-order boundary, decided in closed form.** For
`BlockAveraging.fullN s d ω [l] A B 0 ε` (the critical pair `−εs ± j(ω/2 − εd)`, one real stable
mode `l < 0`, an arbitrary complex modulation `ε Re{A e^{jωt}}` and an arbitrary real constant
part `εB`) on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
`s > shiftRe B` (`g = u A₁₁ r̄`), where the second-order quantity
`BlockCoreClosedForm.blockMixed s d ω [l] A B` and the third-order quantity
`ThreeStateThirdOrderGeneral.closedThirdK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)` vanish:
the sign of `closedFourthK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)` decides — positive puts
every Floquet multiplier inside the unit circle, negative gives Floquet instability, for all small
`ε > 0` (`AllOrdersIdentification.core_all_orders_harmonic` at `k = 3`,
`AllOrdersIdentification.harmK_low`, `core_fourthK`). -/
@[tmio T, powerlib_foundation] theorem three_state_fourth_order {s d ω l : ℝ} (hω : 0 < ω)
    (hl : l < 0) (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0) :
    (0 < closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω)) :=
              by
  obtain ⟨ha, hb'⟩ := coreData_boundary (ω := ω) (l := l) A B hs hb
  obtain ⟨h0, h1, h2, h3⟩ := AllOrdersIdentification.harmK_low
    (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))
  have hK : ∀ i < 3, AllOrdersIdentification.harmK
      (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
    intro i hi
    interval_cases i
    · rw [h0, hb', sub_self]
    · rw [h1]; have := blockMixed_eq_secondM hω s d l A B; linarith
    · rw [h2, core_thirdK hω]; exact hk
  have h := AllOrdersIdentification.core_all_orders_harmonic hω !![l] A B
    (BlockAveraging.spectralRadius_expS_fin_one_lt_one hl (by positivity)) ha (by norm_num : 1 ≤ 3)
    hK
  rwa [h3, core_fourthK hω] at h

end Verdict

end powerlib.ParametricResonance.ThreeStateFourthOrder
