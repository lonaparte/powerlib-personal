import theorem.ParametricResonance.ThreeStateThirdOrderGeneral
import theorem.ParametricResonance.FourthOrderIdentification

/-! # The general three-state core at fourth order: the coefficients in closed form

`FourthOrderIdentification.core_fourth_order_sd` decides a block core on its fourth-order
boundary (`|a₁| = |b₁|`, `Re a₁ < 0`, `secondM = thirdK = 0`) by the sign of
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
  The harmonic coefficients `c₂(5)`, `c₃(m)` (`m = −3, −1, 1, 3`) are intermediate (private).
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
* Not covered: larger stable blocks in closed form (the resolvents are matrices,
  `BlockThirdOrderClosedForm.HData.res`; `FourthOrderIdentification.core_fourth_order_sd` decides
  them through `a₄`, `b₄` as defined); fifth and higher orders in closed form for one stable
  mode (the same-row core at fifth order: `ThreeStateFifthOrder.sr_harmK4`; every order is
  decided through `AllOrdersIdentification.harmK` and
  `AllOrdersIdentification.core_all_orders_harmonic`, with `a_k`, `b_k` given by the recursion
  `BlockAllOrdersHarmonic.cS`).
* Generic mathematics; no model family.

Source: the wave-11 question of this library (the fourth order of the general three-state core,
the item "fourth and higher orders" of
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`); symbolic evaluation of the
harmonic recursion (checked by computer algebra outside the library, proved here by `ring`);
`FourthOrderIdentification.core_fourth_order_sd`,
`ThreeStateThirdOrderGeneral.coeffs_closed_form`, `ThreeStateThirdOrderGeneral.coreData_modal`,
`ThreeStateThirdOrderGeneral.core_thirdK`, `ThreeStateThirdOrderGeneral.blockMixed_eq_secondM`
(`theorem/ParametricResonance/FourthOrderIdentification.lean`,
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`).

Results.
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
  blockMixed_eq_secondM)
open ThreeStateThirdOrder (mulVec3 res_one)
open BlockFourthOrderClosedForm (a4 b4 fourthK)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

/-- The critical resolvent unit `(jν)⁻¹`. -/
private def ci (ν : ℝ) : ℂ := (I * (ν : ℂ))⁻¹

@[tmio T, powerlib_foundation] private theorem star_ci (ν : ℝ) : star (ci ν) = -ci ν := by
  simp only [ci, star_inv₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [neg_mul, inv_neg]

/-! ## The harmonic recursion for one real stable mode -/

section Recursion

@[tmio T, powerlib_foundation] private theorem solve_eq (D : HData (Fin 1)) {l : ℝ}
    (hAs : D.As = !![l]) (hν : D.ν ≠ 0) {m : ℤ} (hm : m ≠ 0) (v : Fin 2 ⊕ Fin 1 → ℂ) :
    D.solve m v = Sum.elim ![v ip * ((m : ℂ) - 1)⁻¹ * ci D.ν,
      v iq * ((m : ℂ) + 1)⁻¹ * ci D.ν] ![v iy * rs D.ν l m] := by
  have hz : I * (m : ℂ) * (D.ν : ℂ) - l ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
    rcases this with h1 | h1
    · exact hm h1
    · exact hν h1
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.solve, ci, div_eq_mul_inv] <;> ring
  · fin_cases k
    simp [HData.solve, res_one D hAs hz, rs, dotProduct, mul_comm]

variable {D : HData (Fin 1)} {l : ℝ}

@[tmio T, powerlib_foundation] private theorem star_Am
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) (i j : Fin 2 ⊕ Fin 1) :
    star (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := by
  have hs : ∀ k : Fin 2 ⊕ Fin 1, swapPQ (swapPQ k) = k := by
    intro k; rcases k with k | k
    · fin_cases k <;> rfl
    · rfl
  have h := hP (swapPQ i) (swapPQ j)
  rw [hs, hs] at h
  rw [← h, star_star]

@[tmio T, powerlib_foundation] private theorem a1_eq : D.a1 = D.C ip ip := by
  simp [HData.a1, HData.lin, c0]

@[tmio T, powerlib_foundation] private theorem b1_eq : D.b1 = D.Am iq ip := by
  simp [HData.b1, HData.lin, c0]

@[tmio T, powerlib_foundation] private theorem c1_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c1 (-1) = Sum.elim ![-(D.Am ip ip * ci D.ν / 2), 0] ![D.Am iy ip * rs D.ν l (-1)] := by
  rw [HData.c1, solve_eq D hAs hν (by decide)]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq]

@[tmio T, powerlib_foundation] private theorem c1_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c1 (1) = Sum.elim ![0, D.C iq ip * ci D.ν / 2] ![D.C iy ip * rs D.ν l 1] := by
  rw [HData.c1, solve_eq D hAs hν (by decide)]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq]

@[tmio T, powerlib_foundation] private theorem c1_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c1 (3) = Sum.elim ![D.Ap ip ip * ci D.ν / 2, D.Ap iq ip * ci D.ν / 4] ![D.Ap iy ip *
      rs D.ν l 3] := by
  rw [HData.c1, solve_eq D hAs hν (by decide)]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq]

@[tmio T, powerlib_foundation] private theorem cj_c1_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c1 (-1)) = Sum.elim ![0, D.Ap iq iq * ci D.ν / 2] ![D.Ap iy iq * rs D.ν l 1] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c1_m1 hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
        swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
      swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

@[tmio T, powerlib_foundation] private theorem cj_c1_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j)) :
    cj (D.c1 (1)) = Sum.elim ![-(D.C ip iq * ci D.ν / 2), 0] ![D.C iy iq * rs D.ν l (-1)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c1_p1 hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
        swapPQ, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
      swapPQ, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

@[tmio T, powerlib_foundation] private theorem cj_c1_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c1 (3)) = Sum.elim ![-(D.Am ip iq * ci D.ν / 4), -(D.Am iq iq * ci D.ν /
      2)] ![D.Am iy iq * rs D.ν l (-3)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c1_p3 hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
        swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
      swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

@[tmio T, powerlib_foundation] private theorem a2_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.a2 = D.C ip iq * D.C iq ip * ci D.ν / 2 + D.C ip iy * D.C iy ip * rs D.ν l 1 + D.Am ip iq *
      D.Ap iq ip * ci D.ν / 4 + D.Am ip iy * D.Ap iy ip * rs D.ν l 3 + D.Am iy ip * D.Ap ip iy *
      rs D.ν l (-1) := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  simp only [HData.a2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub,
    c1_m1 hAs hν, c1_p1 hAs hν, c1_p3 hAs hν, z5, z3, z5']
  simp [mulVec3]
  ring

@[tmio T, powerlib_foundation] private theorem b2_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.b2 = -(D.C iq ip * D.Am ip ip * ci D.ν / 2) + D.C iq ip * D.Am iq iq * ci D.ν / 2 +
      D.C iq iy * D.Am iy ip * rs D.ν l (-1) + D.C iy ip * D.Am iq iy * rs D.ν l 1 := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  simp only [HData.b2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub,
    c1_m1 hAs hν, c1_p1 hAs hν, c1_p3 hAs hν, z5, z3, z5']
  simp [mulVec3]
  ring

@[tmio T, powerlib_foundation] private theorem c2_m3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c2 (-3) = Sum.elim ![D.Am ip ip ^ 2 * ci D.ν ^ 2 / 8 - D.Am ip iq * D.Am iq ip * ci D.ν ^ 2 /
      16 - D.Am ip iy * D.Am iy ip * ci D.ν * rs D.ν l (-1) / 4, D.Am ip ip * D.Am iq ip *
      ci D.ν ^ 2 / 4 - D.Am iq ip * D.Am iq iq * ci D.ν ^ 2 / 4 - D.Am iq iy * D.Am iy ip * ci D.ν *
      rs D.ν l (-1) / 2] ![-(D.Am ip ip * D.Am iy ip * ci D.ν * rs D.ν l (-3) / 2) - D.Am iq ip *
      D.Am iy iq * rs D.ν l (-3) ^ 2 + D.Am iy ip * D.Am iy iy * rs D.ν l (-1) *
      rs D.ν l (-3)] := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c1_p3 hAs hν hP, z5, z3, z5']
  simp only [c1_m1 hAs hν, c1_p1 hAs hν, c1_p3 hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

@[tmio T, powerlib_foundation] private theorem c2_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j)) :
    D.c2 (-1) = Sum.elim ![-(D.C ip iq * D.Am iq ip * ci D.ν ^ 2 / 4) - D.C ip iy * D.Am iy ip *
      ci D.ν * rs D.ν l (-1) / 2 - D.C iq ip * D.Am ip iq * ci D.ν ^ 2 / 4 - D.C iy ip *
      D.Am ip iy * ci D.ν * rs D.ν l 1 / 2, 0] ![-(D.C ip ip * D.Am iy ip * rs D.ν l (-1) ^ 2) +
      D.C iq ip * D.Am iy iq * ci D.ν * rs D.ν l (-1) / 2 - D.C iy ip * D.Am ip ip * ci D.ν *
      rs D.ν l (-1) / 2 + D.C iy ip * D.Am iy iy * rs D.ν l 1 * rs D.ν l (-1) - D.C iy iq *
      D.Am iq ip * rs D.ν l (-1) ^ 2 + D.C iy iy * D.Am iy ip * rs D.ν l (-1) ^ 2] := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c1_p1 hAs hν hC, z5, z3, z5']
  simp only [c1_m1 hAs hν, c1_p1 hAs hν, c1_p3 hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

@[tmio T, powerlib_foundation] private theorem c2_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.c2 (1) = Sum.elim ![0, -(D.C ip ip * D.C iq ip * ci D.ν ^ 2 / 4) + D.C iq ip * D.C iq iq *
      ci D.ν ^ 2 / 4 + D.C iq iy * D.C iy ip * ci D.ν * rs D.ν l 1 / 2 - D.Am ip ip * D.Ap iq ip *
      ci D.ν ^ 2 / 4 + D.Am iq ip * D.Ap ip ip * ci D.ν ^ 2 / 4 - D.Am iq ip * D.Ap iq iq *
      ci D.ν ^ 2 / 4 + D.Am iq iq * D.Ap iq ip * ci D.ν ^ 2 / 8 + D.Am iq iy * D.Ap iy ip * ci D.ν *
      rs D.ν l 3 / 2 + D.Am iy ip * D.Ap iq iy * ci D.ν * rs D.ν l (-1) / 2] ![-(D.C ip ip *
      D.C iy ip * rs D.ν l 1 ^ 2) + D.C iq ip * D.C iy iq * ci D.ν * rs D.ν l 1 / 2 + D.C iy ip *
      D.C iy iy * rs D.ν l 1 ^ 2 - D.Am ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 / 2 - D.Am iq ip *
      D.Ap iy iq * rs D.ν l 1 ^ 2 + D.Am iy ip * D.Ap ip ip * ci D.ν * rs D.ν l 1 / 2 + D.Am iy ip *
      D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) + D.Am iy iq * D.Ap iq ip * ci D.ν * rs D.ν l 1 / 4 +
      D.Am iy iy * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3] := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [cj_c1_m1 hAs hν hP, z5, z3, z5']
  simp only [c1_m1 hAs hν, c1_p1 hAs hν, c1_p3 hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

@[tmio T, powerlib_foundation] private theorem c2_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c2 (3) = Sum.elim ![D.C ip iq * D.Ap iq ip * ci D.ν ^ 2 / 8 + D.C ip iy * D.Ap iy ip *
      ci D.ν * rs D.ν l 3 / 2 + D.C iq ip * D.Ap ip iq * ci D.ν ^ 2 / 4 + D.C iy ip * D.Ap ip iy *
      ci D.ν * rs D.ν l 1 / 2, -(D.C ip ip * D.Ap iq ip * ci D.ν ^ 2 / 16) + D.C iq ip *
      D.Ap ip ip * ci D.ν ^ 2 / 8 + D.C iq ip * D.Ap iq iq * ci D.ν ^ 2 / 8 + D.C iq iq *
      D.Ap iq ip * ci D.ν ^ 2 / 16 + D.C iq iy * D.Ap iy ip * ci D.ν * rs D.ν l 3 / 4 + D.C iy ip *
      D.Ap iq iy * ci D.ν * rs D.ν l 1 / 4] ![-(D.C ip ip * D.Ap iy ip * rs D.ν l 3 ^ 2) +
      D.C iq ip * D.Ap iy iq * ci D.ν * rs D.ν l 3 / 2 + D.C iy ip * D.Ap ip ip * ci D.ν *
      rs D.ν l 3 / 2 + D.C iy ip * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 + D.C iy iq * D.Ap iq ip *
      ci D.ν * rs D.ν l 3 / 4 + D.C iy iy * D.Ap iy ip * rs D.ν l 3 ^ 2] := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, solve_eq D hAs hν (by decide)]
  simp only [HData.rhs2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  simp only [z5, z3, z5']
  simp only [c1_m1 hAs hν, c1_p1 hAs hν, c1_p3 hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

@[tmio T, powerlib_foundation] private theorem a3_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.a3 = -(D.C ip ip * D.C ip iq * D.C iq ip * ci D.ν ^ 2 / 4) - D.C ip ip * D.C ip iy *
      D.C iy ip * rs D.ν l 1 ^ 2 - D.C ip ip * D.Am ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16 -
      D.C ip ip * D.Am ip iy * D.Ap iy ip * rs D.ν l 3 ^ 2 - D.C ip ip * D.Am iy ip * D.Ap ip iy *
      rs D.ν l (-1) ^ 2 + D.C ip iq * D.C iq ip * D.C iq iq * ci D.ν ^ 2 / 4 + D.C ip iq *
      D.C iq iy * D.C iy ip * ci D.ν * rs D.ν l 1 / 2 - D.C ip iq * D.Am ip ip * D.Ap iq ip *
      ci D.ν ^ 2 / 8 - D.C ip iq * D.Am iq ip * D.Ap iq iq * ci D.ν ^ 2 / 4 + D.C ip iq *
      D.Am iq iq * D.Ap iq ip * ci D.ν ^ 2 / 8 + D.C ip iq * D.Am iq iy * D.Ap iy ip * ci D.ν *
      rs D.ν l 3 / 2 + D.C ip iq * D.Am iy ip * D.Ap iq iy * ci D.ν * rs D.ν l (-1) / 2 +
      D.C ip iy * D.C iq ip * D.C iy iq * ci D.ν * rs D.ν l 1 / 2 + D.C ip iy * D.C iy ip *
      D.C iy iy * rs D.ν l 1 ^ 2 - D.C ip iy * D.Am ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 1 / 2 +
      D.C ip iy * D.Am ip ip * D.Ap iy ip * ci D.ν * rs D.ν l 3 / 2 - D.C ip iy * D.Am iq ip *
      D.Ap iy iq * rs D.ν l 1 ^ 2 + D.C ip iy * D.Am iy ip * D.Ap ip ip * ci D.ν * rs D.ν l 1 / 2 -
      D.C ip iy * D.Am iy ip * D.Ap ip ip * ci D.ν * rs D.ν l (-1) / 2 + D.C ip iy * D.Am iy ip *
      D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) + D.C ip iy * D.Am iy iq * D.Ap iq ip * ci D.ν *
      rs D.ν l 1 / 4 + D.C ip iy * D.Am iy iy * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3 + D.C iq ip *
      D.Am ip ip * D.Ap ip iq * ci D.ν ^ 2 / 4 - D.C iq ip * D.Am ip iq * D.Ap ip ip * ci D.ν ^ 2 /
      8 + D.C iq ip * D.Am ip iq * D.Ap iq iq * ci D.ν ^ 2 / 8 + D.C iq ip * D.Am ip iy *
      D.Ap iy iq * ci D.ν * rs D.ν l 3 / 2 + D.C iq ip * D.Am iy iq * D.Ap ip iy * ci D.ν *
      rs D.ν l (-1) / 2 + D.C iq iq * D.Am ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16 + D.C iq iy *
      D.Am ip iq * D.Ap iy ip * ci D.ν * rs D.ν l 3 / 4 + D.C iy ip * D.Am ip ip * D.Ap ip iy *
      ci D.ν * rs D.ν l 1 / 2 - D.C iy ip * D.Am ip ip * D.Ap ip iy * ci D.ν * rs D.ν l (-1) / 2 +
      D.C iy ip * D.Am ip iq * D.Ap iq iy * ci D.ν * rs D.ν l 1 / 4 - D.C iy ip * D.Am ip iy *
      D.Ap ip ip * ci D.ν * rs D.ν l 1 / 2 + D.C iy ip * D.Am ip iy * D.Ap ip ip * ci D.ν *
      rs D.ν l 3 / 2 + D.C iy ip * D.Am ip iy * D.Ap iy iy * rs D.ν l 1 * rs D.ν l 3 + D.C iy ip *
      D.Am iy iy * D.Ap ip iy * rs D.ν l 1 * rs D.ν l (-1) + D.C iy iq * D.Am ip iy * D.Ap iq ip *
      ci D.ν * rs D.ν l 3 / 4 - D.C iy iq * D.Am iq ip * D.Ap ip iy * rs D.ν l (-1) ^ 2 +
      D.C iy iy * D.Am ip iy * D.Ap iy ip * rs D.ν l 3 ^ 2 + D.C iy iy * D.Am iy ip * D.Ap ip iy *
      rs D.ν l (-1) ^ 2 := by
  simp only [HData.a3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub,
    c2_m1 hAs hν hC, c2_p1 hAs hν hP, c2_p3 hAs hν]
  simp [mulVec3]
  ring

@[tmio T, powerlib_foundation] private theorem b3_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.b3 = -(D.C ip ip * D.C iq ip * D.Am iq iq * ci D.ν ^ 2 / 4) - D.C ip ip * D.C iq iy *
      D.Am iy ip * rs D.ν l (-1) ^ 2 - D.C ip ip * D.C iy ip * D.Am iq iy * rs D.ν l 1 ^ 2 -
      D.C ip iq * D.C iq ip * D.Am iq ip * ci D.ν ^ 2 / 4 - D.C ip iy * D.C iq ip * D.Am iy ip *
      ci D.ν * rs D.ν l (-1) / 2 - D.Am ip iq * D.C iq ip ^ 2 * ci D.ν ^ 2 / 4 + D.C iq ip *
      D.C iq iq * D.Am iq iq * ci D.ν ^ 2 / 4 + D.C iq ip * D.C iq iy * D.Am iy iq * ci D.ν *
      rs D.ν l (-1) / 2 - D.C iq ip * D.C iy ip * D.Am ip iy * ci D.ν * rs D.ν l 1 / 2 +
      D.C iq ip * D.C iy iq * D.Am iq iy * ci D.ν * rs D.ν l 1 / 2 - D.C iq iy * D.C iy ip *
      D.Am ip ip * ci D.ν * rs D.ν l (-1) / 2 + D.C iq iy * D.C iy ip * D.Am iq iq * ci D.ν *
      rs D.ν l 1 / 2 + D.C iq iy * D.C iy ip * D.Am iy iy * rs D.ν l 1 * rs D.ν l (-1) -
      D.C iq iy * D.C iy iq * D.Am iq ip * rs D.ν l (-1) ^ 2 + D.C iq iy * D.C iy iy * D.Am iy ip *
      rs D.ν l (-1) ^ 2 + D.C iy ip * D.C iy iy * D.Am iq iy * rs D.ν l 1 ^ 2 + D.Ap iq ip *
      D.Am ip ip ^ 2 * ci D.ν ^ 2 / 8 + D.Am ip ip * D.Am iq ip * D.Ap iq iq * ci D.ν ^ 2 / 4 -
      D.Am ip ip * D.Am iq iq * D.Ap iq ip * ci D.ν ^ 2 / 4 - D.Am ip ip * D.Am iq iy *
      D.Ap iy ip * ci D.ν * rs D.ν l 1 / 2 - D.Am ip ip * D.Am iy ip * D.Ap iq iy * ci D.ν *
      rs D.ν l (-3) / 2 - D.Am ip iq * D.Am iq ip * D.Ap iq ip * ci D.ν ^ 2 / 16 - D.Am ip iy *
      D.Am iy ip * D.Ap iq ip * ci D.ν * rs D.ν l (-1) / 4 + D.Am iq ip * D.Am iq iq * D.Ap ip ip *
      ci D.ν ^ 2 / 4 - D.Am iq ip * D.Am iq iq * D.Ap iq iq * ci D.ν ^ 2 / 2 - D.Am iq ip *
      D.Am iq iy * D.Ap iy iq * rs D.ν l 1 ^ 2 - D.Am iq ip * D.Am iy iq * D.Ap iq iy *
      rs D.ν l (-3) ^ 2 + D.Ap iq ip * D.Am iq iq ^ 2 * ci D.ν ^ 2 / 8 + D.Am iq iq * D.Am iq iy *
      D.Ap iy ip * ci D.ν * rs D.ν l 3 / 2 + D.Am iq iq * D.Am iy ip * D.Ap iq iy * ci D.ν *
      rs D.ν l (-1) / 2 + D.Am iq iy * D.Am iy ip * D.Ap ip ip * ci D.ν * rs D.ν l 1 / 2 -
      D.Am iq iy * D.Am iy ip * D.Ap iq iq * ci D.ν * rs D.ν l (-1) / 2 + D.Am iq iy * D.Am iy ip *
      D.Ap iy iy * rs D.ν l 1 * rs D.ν l (-1) + D.Am iq iy * D.Am iy iq * D.Ap iq ip * ci D.ν *
      rs D.ν l 1 / 4 + D.Am iq iy * D.Am iy iy * D.Ap iy ip * rs D.ν l 1 * rs D.ν l 3 +
      D.Am iy ip * D.Am iy iy * D.Ap iq iy * rs D.ν l (-1) * rs D.ν l (-3) := by
  simp only [HData.b3, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub,
    c2_m3 hAs hν hP, c2_m1 hAs hν hC, c2_p1 hAs hν hP]
  simp [mulVec3]
  ring


@[tmio T, powerlib_foundation] private theorem c2_p5 (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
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
  simp only [c1_p3 hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

@[tmio T, powerlib_foundation] private theorem cj_c2_m3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  rw [c2_m3 hAs hν hP]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

@[tmio T, powerlib_foundation] private theorem cj_c2_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  rw [c2_m1 hAs hν hC]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

@[tmio T, powerlib_foundation] private theorem cj_c2_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  rw [c2_p1 hAs hν hP]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

@[tmio T, powerlib_foundation] private theorem cj_c2_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  rw [c2_p3 hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
        swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg, star_pow,
      swapPQ, hP, star_Am hP, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem c3_m3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [cj_c2_p3 hAs hν hC hP, cj_c1_p3 hAs hν hP, y5, y7, z3]
  simp only [c2_m3 hAs hν hP, c2_m1 hAs hν hC, y5, y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem c3_m1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [cj_c2_p1 hAs hν hC hP, cj_c1_p1 hAs hν hC, y5, y7, z3]
  simp only [c2_m3 hAs hν hP, c2_m1 hAs hν hC, c2_p1 hAs hν hP, c1_m1 hAs hν, y5, y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem c3_p1 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [cj_c2_m1 hAs hν hC hP, cj_c1_m1 hAs hν hP, y5, y7, z3]
  simp only [c2_m1 hAs hν hC, c2_p1 hAs hν hP, c2_p3 hAs hν, c1_p1 hAs hν, y5, y7, z3]
  simp only [a2_poly hAs hν, b2_poly hAs hν, a3_poly hAs hν hC hP, b3_poly hAs hν hC hP]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem c3_p3 (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [c2_p1 hAs hν hP, c2_p3 hAs hν, c2_p5 hAs hν, c1_p3 hAs hν, y5, y7, z3]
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

@[tmio T, powerlib_foundation] private theorem rho_l {ω l : ℝ} (hω : 0 < ω) (hl : l < 0) :
    spectralRadius ℂ ((BlockAveraging.expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hq : ‖BlockAveraging.expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / ω)‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hT hl
  exact BlockAveraging.spectralRadius_lt_one_of_norm _ hq

/-- The first-order pump of the core: `b₁ = M_qp = conj(g/2)`, `g = u A₁₁ r̄`. -/
@[tmio T, powerlib_foundation] private theorem modalP_pump
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) :
    modalP (A.map star) iq ip = star (Element.pump A.toBlocks₁₁ left right / 2) := by
  simp [modalP, Element.pump, left, right, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.toBlocks₁₁, star_div₀, star_mul', star_ofNat]
  ring_nf
  simp [Complex.I_sq]
  ring_nf

@[tmio T, powerlib_foundation] private theorem core_hyps {s d ω l : ℝ}
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2) :
    (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ‖(coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
        ‖(coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ := by
  rw [coreData_modal, a1_eq, b1_eq]
  show (modalC s d B ip ip).re < 0 ∧ ‖modalC s d B ip ip‖ = ‖modalP (A.map star) iq ip‖
  rw [modalP_pump, norm_star]
  refine ⟨?_, ?_⟩
  · simp [modalC, shiftRe, Matrix.toBlocks₁₁] at hs ⊢
    linarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hb, Complex.sq_norm]
    simp [modalC, shiftRe, shiftIm, Matrix.toBlocks₁₁, Complex.normSq_apply]
    ring

/-- **The general three-state core on its fourth-order boundary, decided in closed form.** For
`BlockAveraging.fullN s d ω [l] A B 0 ε` (the critical pair `−εs ± j(ω/2 − εd)`, one real stable
mode `l < 0`, an arbitrary complex modulation `ε Re{A e^{jωt}}` and an arbitrary real constant
part `εB`) on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
`s > shiftRe B` (`g = u A₁₁ r̄`), where the second-order quantity
`BlockCoreClosedForm.blockMixed s d ω [l] A B` and the third-order quantity
`ThreeStateThirdOrderGeneral.closedThirdK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)` vanish:
the sign of `closedFourthK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)` decides — positive puts
every Floquet multiplier inside the unit circle, negative gives Floquet instability, for all small
`ε > 0` (`FourthOrderIdentification.core_fourth_order_sd`, `core_fourthK`). -/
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
  obtain ⟨ha, hb'⟩ := core_hyps (ω := ω) (l := l) A B hs hb
  have h := FourthOrderIdentification.core_fourth_order_sd hω !![l] A B (rho_l hω hl) ha hb'
    (by have := blockMixed_eq_secondM hω s d l A B; linarith)
    (by rw [core_thirdK hω]; exact hk)
  rwa [core_fourthK hω] at h

end Verdict

end powerlib.ParametricResonance.ThreeStateFourthOrder
