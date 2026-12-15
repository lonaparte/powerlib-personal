import theorem.ParametricResonance.ThreeStateThirdOrder

/-! # The general three-state core at third order: the coefficients in closed form

`BlockThirdOrderClosedForm.core_third_order_sd` decides a block core on its degenerate
first-order boundary (`|a₁| = |b₁|`, `Re a₁ < 0`, `secondM = 0`) by the sign of
`thirdK = |a₂|² − |b₂|² + 2 Re(ā₁a₃ − b̄₁b₃)`, through the coefficients `a_k`, `b_k` of the
harmonic recursion (`BlockThirdOrderClosedForm.HData`); `ThreeStateThirdOrder` evaluates them for
three cores that carry the pump in one equation. This file evaluates them for the general
three-state core `BlockAveraging.fullN s d ω [l] A B 0 ε`: one real stable mode `l`, an arbitrary
complex modulation `A` on all four blocks (pump `A₁₁`, modulated couplings `A₁₂`, `A₂₁`, stable
modulation `A₂₂`), an arbitrary real constant part `B`, damping `s` and detuning `d` of the pair.

* The recursion in closed form (`coeffs_closed_form`). For harmonic data with `A_s = [l]`,
  `ν ≠ 0` and real modal matrices (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ`
  exchanging the critical indices `p`, `q`), `a₁ = C_pp`, `b₁ = M_qp` and `a₂`, `b₂`, `a₃`, `b₃`
  are polynomials in the modal entries (`C` the constant part, `P`, `M` the harmonics `e^{±jωt}`),
  the critical resolvents `(jkν)⁻¹` and the resolvents `rs ν l m = (jmν − l)⁻¹`,
  `m = ±1, ±3`, of the stable mode:
  `a₂ = (C_pq C_qp/2 + M_pq P_qp/4)/(jν) + ρ₁ C_py C_yp + ρ₋₁ P_py M_yp + ρ₃ M_py P_yp`,
  `b₂ = C_qp (M_qq − M_pp)/(2jν) + ρ₋₁ C_qy M_yp + ρ₁ M_qy C_yp` (`ρ_m = rs ν l m`;
  `closedA2`, `closedB2`), and `closedA3`, `closedB3`: squares and products of the `ρ_m`, the
  pair–pair terms through `(jν)⁻²` and mixed terms `ρ_m (jν)⁻¹`. The harmonic coefficients
  `c₁(m)`, `c₂(m)` are intermediate (private). Hence `secondM = Re(ā₁a₂ − b̄₁b₂)` and `thirdK` in
  closed form (`closedSecondM`, `closedThirdK`, `secondM_closed_form`, `thirdK_closed_form`).
* The core in modal coordinates (`modalC`, `modalP`, `coreData_modal`): `C = U B' V`
  (`B' = B + diag(slowFlowMatrix s d 0, 0)`) entry by entry in real and imaginary parts, e.g.
  `C_pp = ((B₀₀ + B₁₁)/2 − s) + j((B₁₀ − B₀₁)/2 − d)`, `C_py = (B₀₂ + jB₁₂)/2`,
  `C_yp = B₂₀ − jB₂₁`, `C_yy = B₂₂`; `P = U (A/2) V = modalP A`, `M = modalP Ā`
  (`modalC_star`, `modalP_star`: the data are real). So `core_secondM`, `core_thirdK` give
  `secondM`, `thirdK` of the general core as explicit rational expressions in the entries,
  `l`, `ν = ω/2`, `s`, `d`.
* The two second-order quantities agree (`blockMixed_closed_form`, `blockMixed_eq_secondM`):
  `BlockCoreClosedForm.blockMixed s d ω [l] A B = 2 secondM`, so the degenerate boundary of
  `BlockCoreClosedForm.block_boundary` is the case `secondM = 0` of the harmonic recursion; on
  the cores of `ThreeStateCore` (`coreA`, `coreB`) `blockMixed = coreMixed` (`blockMixed_coreAB`).
* Verdict (`three_state_third_order`): on the first-order boundary of `block_boundary` with
  `blockMixed = 0`, `closedThirdK > 0` gives every Floquet multiplier inside the unit circle and
  `closedThirdK < 0` Floquet instability, for all small `ε > 0`; in physical coordinates
  `physical_three_state_third_order` (through `BlockThirdOrderClosedForm.physical_third_order`);
  the degenerate boundary `coreMixed = 0` of `ThreeStateCore.three_state_boundary`:
  `three_state_core_third_order`.

The three closed forms of `ThreeStateThirdOrder` (`wk_thirdK`, `sr_thirdK`, `cv_thirdK`) are the
values of `closedThirdK` at their data (both sides equal `thirdK` of the same data by
`core_thirdK` and the subfamily theorem); they are not restated here.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Fin 1` with one real stable mode, `ν ≠ 0`
  (the closed forms need no sign of `l`: `jmν − l ≠ 0` for odd `m`); the verdicts for `l < 0`,
  `ω > 0`, `T = 2π/ω`, and all sufficiently small `ε > 0`.
* `A₂₂`, `B₂₂` (`P_yy`, `M_yy`, `C_yy`) do not enter `secondM` but enter `thirdK`, through
  `C_yy − C_pp` and products of two stable resolvents.
* Larger stable blocks: every coefficient through the matrix resolvents `(jmν − A_s)⁻¹` for every
  stable block, and as sums over the modes for a diagonalizable one, in
  `theorem/ParametricResonance/ModalThirdOrder.lean` (`ModalThirdOrder.coeffs_resolvent_form`,
  `ModalThirdOrder.coeffs_modal`); two stable modes in
  `theorem/ParametricResonance/FourStateThirdOrder.lean`. The identification of `thirdK` with
  `BlockThirdOrder.frameThird`: `ThirdOrderIdentification.frameThird_eq_thirdK`. The fourth order
  in closed form: `theorem/ParametricResonance/ThreeStateFourthOrder.lean`; every order is decided
  by `AllOrdersIdentification.core_all_orders_harmonic`; the fifth order in closed form:
  `theorem/ParametricResonance/ThreeStateFifthOrderGeneral.lean`. Not covered: sixth and higher
  orders as explicit polynomials in the model parameters.
* Generic mathematics; no model family.

Source: the wave-10 question of this library (the third order of the general three-state core,
left as named quantities in `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` and
evaluated only for three subfamilies in `theorem/ParametricResonance/ThreeStateThirdOrder.lean`);
`BlockThirdOrderClosedForm.core_third_order_sd`, `BlockThirdOrderClosedForm.physical_third_order`,
`BlockThirdOrderClosedForm.HData`, `BlockCoreClosedForm.blockMixed`,
`BlockCoreClosedForm.block_boundary` (`theorem/ParametricResonance/BlockCoreClosedForm.lean`);
normal forms of linear periodic systems by harmonic balance (Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients*; Nayfeh–Mook, *Nonlinear Oscillations*,
Ch. 5).

Results.
* `ip`, `iq`, `iy`, `swapPQ`, `rs`, `star_rs` — modal indices and resolvents.
* `solve_eq`, `star_Am`, `a1_eq`, `b1_eq`, `c1_neg_one`, `c1_one`, `c1_three`, `cj_c1_neg_one`,
  `cj_c1_one`, `cj_c1_three`, `a2_poly`, `b2_poly`, `c2_neg_three`, `c2_neg_one`, `c2_one`,
  `c2_three`, `a3_poly`, `b3_poly` — the harmonic recursion for one real stable mode.
* `closedA2`, `closedB2`, `closedA3`, `closedB3`, `closedSecondM`, `closedThirdK`,
  `coeffs_closed_form`, `secondM_closed_form`, `thirdK_closed_form` — the recursion in closed form.
* `modalC`, `modalP`, `coreData_modal`, `modalC_star`, `modalP_star`, `core_secondM`,
  `core_thirdK` — the general three-state core; `pair_core_third` — the decoupled pumped pair
  with a complex pump at zero detuning; `spectralRadius_expS_lt_one`, `modalP_pump`,
  `coreData_boundary` — its first-order boundary data.
* `blockMixed_closed_form`, `blockMixed_eq_secondM` — the second-order quantity of
  `BlockCoreClosedForm` for one real stable mode.
* `three_state_third_order`, `physical_three_state_third_order` — the verdicts.
* `blockMixed_coreAB`, `three_state_core_third_order` — the cores of `ThreeStateCore`.

Corrections.
* `BlockThirdOrderClosedForm.core_third_order_sd` is said to decide the degenerate boundary
  `blockMixed = 0` of `BlockCoreClosedForm.block_boundary`; that needs `blockMixed = 0` to be
  equivalent to `secondM = 0`, which is proved here in closed form for one real stable mode
  (`blockMixed = 2 secondM` identically, on and off the first-order boundary) and for every
  stable block by `ThirdOrderIdentification.blockMixed_eq_secondM` (in closed form:
  `ModalThirdOrder.resolvent_blockMixed`, `ModalThirdOrder.modal_blockMixed`).
* `b₂` contains no entry of the harmonic `e^{jωt}` (`P`), and `a₂` contains `P` only through
  `M_pq P_qp`, `P_py M_yp`, `M_py P_yp`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateThirdOrderGeneral

open Matrix Complex Filter Topology
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm
open ThreeStateThirdOrder (mulVec3 res_one)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

/-! ## Modal indices and resolvents -/

/-- The modal index `p`: the amplitude of the critical eigenvector `r = (1, −j)`. -/
abbrev ip : Fin 2 ⊕ Fin 1 := Sum.inl 0

/-- The modal index `q`: the amplitude of the conjugate eigenvector `r̄`. -/
abbrev iq : Fin 2 ⊕ Fin 1 := Sum.inl 1

/-- The modal index `y` of the stable mode. -/
abbrev iy : Fin 2 ⊕ Fin 1 := Sum.inr 0

/-- Complex conjugation of the modal indices, `p ↔ q`, `y ↦ y` (the index map of
`BlockThirdOrderClosedForm.cj`). -/
abbrev swapPQ : Fin 2 ⊕ Fin 1 → Fin 2 ⊕ Fin 1 := Sum.map Fin.rev id

/-- The resolvent `(jmν − l)⁻¹` of the stable mode `l` at the harmonic `m` of `ν`. -/
def rs (ν l : ℝ) (m : ℤ) : ℂ := (I * (m : ℂ) * (ν : ℂ) - l)⁻¹

/-- The conjugate resolvent: `conj (jmν − l)⁻¹ = (j(−m)ν − l)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem star_rs (ν l : ℝ) (m : ℤ) :
    star (rs ν l m) = rs ν l (-m) := by
  simp only [rs, star_inv₀, star_sub, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring_nf

/-! ## The harmonic recursion for one real stable mode -/

section Recursion

/-- For one real stable mode `A_s = [l]`, `solve m v` in components:
`(v_p/(m − 1), v_q/(m + 1))·(jν)⁻¹` on the critical pair and `v_y (jmν − l)⁻¹` on the stable
mode (`m ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem solve_eq (D : HData (Fin 1)) {l : ℝ}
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

/-- Conjugation symmetry of the modulation passes from `A_p` to `A_m`. -/
@[tmio T, powerlib_foundation] theorem star_Am
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) (i j : Fin 2 ⊕ Fin 1) :
    star (D.Am i j) = D.Ap (swapPQ i) (swapPQ j) := by
  have hs : ∀ k : Fin 2 ⊕ Fin 1, swapPQ (swapPQ k) = k := by
    intro k; rcases k with k | k
    · fin_cases k <;> rfl
    · rfl
  have h := hP (swapPQ i) (swapPQ j)
  rw [hs, hs] at h
  rw [← h, star_star]

/-- The first-order coefficient `a₁ = C_pp`. -/
@[tmio T, powerlib_foundation] theorem a1_eq : D.a1 = D.C ip ip := by
  simp [HData.a1, HData.lin, c0]

/-- The first-order coefficient `b₁ = (A_m)_qp`. -/
@[tmio T, powerlib_foundation] theorem b1_eq : D.b1 = D.Am iq ip := by
  simp [HData.b1, HData.lin, c0]

/-- The first-order harmonic coefficient at `m = −1` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c1_neg_one (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c1 (-1) = Sum.elim ![-(D.Am ip ip * ci D.ν / 2), 0] ![D.Am iy ip * rs D.ν l (-1)] := by
  rw [HData.c1, solve_eq D hAs hν (by decide)]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq]

/-- The first-order harmonic coefficient at `m = 1` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c1_one (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c1 (1) = Sum.elim ![0, D.C iq ip * ci D.ν / 2] ![D.C iy ip * rs D.ν l 1] := by
  rw [HData.c1, solve_eq D hAs hν (by decide)]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq]

/-- The first-order harmonic coefficient at `m = 3` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c1_three (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.c1 (3) = Sum.elim ![D.Ap ip ip * ci D.ν / 2, D.Ap iq ip * ci D.ν / 4] ![D.Ap iy ip *
      rs D.ν l 3] := by
  rw [HData.c1, solve_eq D hAs hν (by decide)]
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [HData.rhs1, HData.lin, c0, cj, a1_eq, b1_eq]

/-- The conjugate of `c₁(−1)` under the symmetry of the modulation. -/
@[tmio T, powerlib_foundation] theorem cj_c1_neg_one (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c1 (-1)) = Sum.elim ![0, D.Ap iq iq * ci D.ν / 2] ![D.Ap iy iq * rs D.ν l 1] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c1_neg_one hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
        swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
      swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

/-- The conjugate of `c₁(1)` under the symmetry of `C`. -/
@[tmio T, powerlib_foundation] theorem cj_c1_one (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j)) :
    cj (D.c1 (1)) = Sum.elim ![-(D.C ip iq * ci D.ν / 2), 0] ![D.C iy iq * rs D.ν l (-1)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c1_one hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
        swapPQ, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
      swapPQ, hC, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

/-- The conjugate of `c₁(3)` under the symmetry of the modulation. -/
@[tmio T, powerlib_foundation] theorem cj_c1_three (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    cj (D.c1 (3)) = Sum.elim ![-(D.Am ip iq * ci D.ν / 4), -(D.Am iq iq * ci D.ν /
      2)] ![D.Am iy iq * rs D.ν l (-3)] := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [c1_three hAs hν]
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
        swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1] <;> try ring
  · fin_cases k
    simp [cj, star_mul', star_div₀, star_ci, star_rs, star_ofNat, star_neg,
      swapPQ, hP, star_Am hP, Sum.map_inl, Sum.map_inr, id_eq, r0, r1]; try ring

/-- The second-order coefficient `a₂` as a polynomial in the entries and resolvents. -/
@[tmio T, powerlib_foundation] theorem a2_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.a2 = D.C ip iq * D.C iq ip * ci D.ν / 2 + D.C ip iy * D.C iy ip * rs D.ν l 1 + D.Am ip iq *
      D.Ap iq ip * ci D.ν / 4 + D.Am ip iy * D.Ap iy ip * rs D.ν l 3 + D.Am iy ip * D.Ap ip iy *
      rs D.ν l (-1) := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  simp only [HData.a2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub,
    c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z5, z3, z5']
  simp [mulVec3]
  ring

/-- The second-order coefficient `b₂` as a polynomial in the entries and resolvents. -/
@[tmio T, powerlib_foundation] theorem b2_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
    D.b2 = -(D.C iq ip * D.Am ip ip * ci D.ν / 2) + D.C iq ip * D.Am iq iq * ci D.ν / 2 +
      D.C iq iy * D.Am iy ip * rs D.ν l (-1) + D.C iy ip * D.Am iq iy * rs D.ν l 1 := by
  have z5 : D.c1 (-5) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = 0 := HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  simp only [HData.b2, HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub,
    c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z5, z3, z5']
  simp [mulVec3]
  ring

/-- The second-order harmonic coefficient at `m = −3` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c2_neg_three (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [cj_c1_three hAs hν hP, z5, z3, z5']
  simp only [c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

/-- The second-order harmonic coefficient at `m = −1` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c2_neg_one (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [cj_c1_one hAs hν hC, z5, z3, z5']
  simp only [c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

/-- The second-order harmonic coefficient at `m = 1` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c2_one (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
  simp only [cj_c1_neg_one hAs hν hP, z5, z3, z5']
  simp only [c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

/-- The second-order harmonic coefficient at `m = 3` for one real stable mode. -/
@[tmio T, powerlib_foundation] theorem c2_three (hAs : D.As = !![l]) (hν : D.ν ≠ 0) :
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
  simp only [c1_neg_one hAs hν, c1_one hAs hν, c1_three hAs hν, z5, z3, z5']
  funext i; rcases i with k | k
  · fin_cases k <;> simp [mulVec3, c0, cj, a1_eq, b1_eq] <;> ring
  · fin_cases k; simp [mulVec3, c0, cj, a1_eq, b1_eq]; ring

/-- The third-order coefficient `a₃` as a polynomial in the entries and resolvents. -/
@[tmio T, powerlib_foundation] theorem a3_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
    c2_neg_one hAs hν hC, c2_one hAs hν hP, c2_three hAs hν]
  simp [mulVec3]
  ring

/-- The third-order coefficient `b₃` as a polynomial in the entries and resolvents. -/
@[tmio T, powerlib_foundation] theorem b3_poly (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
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
    c2_neg_three hAs hν hP, c2_neg_one hAs hν hC, c2_one hAs hν hP]
  simp [mulVec3]
  ring

end Recursion

/-! ## The coefficients in closed form -/

section ClosedForm

/-- **The second-order shift `a₂` in closed form**, in the modal entries `C` (constant part),
`P`, `M` (harmonics `e^{jωt}`, `e^{−jωt}` of the modulation), `ν = ω/2` and the resolvents
`rs ν l m = (jmν − l)⁻¹` of the stable mode: the pair–pair terms through `(2jν)⁻¹`, `(4jν)⁻¹`
and the excursions through the stable mode at the harmonics `ν`, `−ν`, `3ν`. -/
def closedA2 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  (C ip iq * C iq ip / 2 + M ip iq * P iq ip / 4) / (I * ν) + rs ν l 1 * C ip iy * C iy ip +
    rs ν l (-1) * P ip iy * M iy ip + rs ν l 3 * M ip iy * P iy ip

/-- **The second-order pump `b₂` in closed form** (notation of `closedA2`; `P` does not enter). -/
def closedB2 (ν l : ℝ) (C _P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  C iq ip * (M iq iq - M ip ip) / (2 * I * ν) + rs ν l (-1) * C iq iy * M iy ip +
    rs ν l 1 * M iq iy * C iy ip

/-- **The third-order shift `a₃` in closed form** (notation of `closedA2`): squares and products
of the resolvents `rs ν l m` (`m = ±1, 3`), the pair–pair terms through `(jν)⁻²` and the mixed
terms through `rs ν l m (jν)⁻¹`. The stable entries `C_yy`, `P_yy`, `M_yy` (`B₂₂`, `A₂₂`)
enter at this order, through `C_yy − C_pp` and the products of two resolvents. -/
def closedA3 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  rs ν l 1 ^ 2 * C ip iy * (C iy ip * (C iy iy - C ip ip) - M iq ip * P iy iq) +
    rs ν l 3 ^ 2 * M ip iy * P iy ip * (C iy iy - C ip ip) +
    rs ν l (-1) ^ 2 * P ip iy * (M iy ip * (C iy iy - C ip ip) - C iy iq * M iq ip) +
    rs ν l 1 * rs ν l (-1) * (C ip iy * M iy ip * P iy iy + C iy ip * M iy iy * P ip iy) +
    rs ν l 1 * rs ν l 3 * (C ip iy * M iy iy * P iy ip + C iy ip * M ip iy * P iy iy) +
    (4 * C ip iq * C iq ip * (C iq iq - C ip ip) + M ip iq * P iq ip * (C iq iq - C ip ip) +
      2 * C ip iq * P iq ip * (M iq iq - M ip ip) + 2 * C iq ip * M ip iq * (P iq iq - P ip ip) +
      4 * C iq ip * M ip ip * P ip iq - 4 * C ip iq * M iq ip * P iq iq) / (16 * (I * ν) ^ 2) +
    rs ν l 1 * (2 * C ip iq * C iq iy * C iy ip + 2 * C ip iy * C iq ip * C iy iq +
      2 * C ip iy * (M iy ip * P ip ip - M ip ip * P iy ip) +
      2 * C iy ip * (M ip ip * P ip iy - M ip iy * P ip ip) +
      C ip iy * M iy iq * P iq ip + C iy ip * M ip iq * P iq iy) / (4 * I * ν) +
    rs ν l 3 * (2 * C ip iq * M iq iy * P iy ip + 2 * C ip iy * M ip ip * P iy ip +
      2 * C iq ip * M ip iy * P iy iq + C iq iy * M ip iq * P iy ip +
      2 * C iy ip * M ip iy * P ip ip + C iy iq * M ip iy * P iq ip) / (4 * I * ν) +
    rs ν l (-1) * (C ip iq * M iy ip * P iq iy + C iq ip * M iy iq * P ip iy -
      C ip iy * M iy ip * P ip ip - C iy ip * M ip ip * P ip iy) / (2 * I * ν)

/-- **The third-order pump `b₃` in closed form** (notation of `closedA2`; the resolvents
`rs ν l m`, `m = ±1, ±3`). -/
def closedB3 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  rs ν l (-1) ^ 2 * C iq iy * (M iy ip * (C iy iy - C ip ip) - C iy iq * M iq ip) +
    rs ν l 1 ^ 2 * M iq iy * (C iy ip * (C iy iy - C ip ip) - M iq ip * P iy iq) -
    rs ν l (-3) ^ 2 * M iq ip * M iy iq * P iq iy +
    rs ν l 1 * rs ν l (-1) * (C iq iy * C iy ip * M iy iy + M iq iy * M iy ip * P iy iy) +
    rs ν l 1 * rs ν l 3 * M iq iy * M iy iy * P iy ip +
    rs ν l (-1) * rs ν l (-3) * M iy ip * M iy iy * P iq iy +
    (4 * C iq ip * M iq iq * (C iq iq - C ip ip) -
      4 * C iq ip * (C ip iq * M iq ip + C iq ip * M ip iq) +
      2 * P iq ip * (M iq iq - M ip ip) ^ 2 - M ip iq * M iq ip * P iq ip +
      4 * M iq ip * (M ip ip * P iq iq + M iq iq * P ip ip - 2 * M iq iq * P iq iq)) /
      (16 * (I * ν) ^ 2) +
    rs ν l (-1) * (2 * C iq ip * (C iq iy * M iy iq - C ip iy * M iy ip) -
      2 * C iq iy * C iy ip * M ip ip - M ip iy * M iy ip * P iq ip +
      2 * M iy ip * (M iq iq * P iq iy - M iq iy * P iq iq)) / (4 * I * ν) +
    rs ν l 1 * (2 * C iq ip * (C iy iq * M iq iy - C iy ip * M ip iy) +
      2 * C iq iy * C iy ip * M iq iq + 2 * M iq iy * (M iy ip * P ip ip - M ip ip * P iy ip) +
      M iq iy * M iy iq * P iq ip) / (4 * I * ν) +
    rs ν l 3 * M iq iq * M iq iy * P iy ip / (2 * I * ν) -
    rs ν l (-3) * M ip ip * M iy ip * P iq iy / (2 * I * ν)

/-- **The second-order quantity in closed form**: `Re(ā₁a₂ − b̄₁b₂)` with `a₁ = C_pp`,
`b₁ = M_qp` and `a₂`, `b₂` of `closedA2`, `closedB2`. -/
def closedSecondM (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℝ :=
  (star (C ip ip) * closedA2 ν l C P M - star (M iq ip) * closedB2 ν l C P M).re

/-- **The third-order quantity in closed form**:
`|a₂|² − |b₂|² + 2 Re(ā₁a₃ − b̄₁b₃)` with `a₁ = C_pp`, `b₁ = M_qp` and `closedA2` …
`closedB3`. -/
def closedThirdK (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℝ :=
  ‖closedA2 ν l C P M‖ ^ 2 - ‖closedB2 ν l C P M‖ ^ 2 +
    2 * (star (C ip ip) * closedA3 ν l C P M - star (M iq ip) * closedB3 ν l C P M).re

variable {D : HData (Fin 1)} {l : ℝ}

/-- **The harmonic coefficients of a real three-state core in closed form.** For harmonic data
`D` with one real stable mode (`D.As = [l]`, `ν = D.ν ≠ 0`) whose modal matrices come from a
real system (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ` exchanging `p`
and `q`): `a₁ = C_pp`, `b₁ = M_qp`, and `a₂`, `b₂`, `a₃`, `b₃` are `closedA2`,
`closedB2`, `closedA3`, `closedB3` of `(D.ν, l, C, P, M) = (D.ν, l, D.C, D.Ap, D.Am)`. -/
@[tmio T, powerlib_foundation] theorem coeffs_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    D.a1 = D.C ip ip ∧ D.b1 = D.Am iq ip ∧ D.a2 = closedA2 D.ν l D.C D.Ap D.Am ∧
      D.b2 = closedB2 D.ν l D.C D.Ap D.Am ∧ D.a3 = closedA3 D.ν l D.C D.Ap D.Am ∧
      D.b3 = closedB3 D.ν l D.C D.Ap D.Am := by
  refine ⟨a1_eq, b1_eq, ?_, ?_, ?_, ?_⟩
  · rw [a2_poly hAs hν]; simp only [closedA2, ci]; ring
  · rw [b2_poly hAs hν]; simp only [closedB2, ci]; ring
  · rw [a3_poly hAs hν hC hP]; simp only [closedA3, ci]; ring
  · rw [b3_poly hAs hν hC hP]; simp only [closedB3, ci]; ring

/-- **The second-order quantity of a real three-state core in closed form**:
`secondM D = closedSecondM D.ν l D.C D.Ap D.Am` (hypotheses of `coeffs_closed_form`). -/
@[tmio T, powerlib_foundation] theorem secondM_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    secondM D = closedSecondM D.ν l D.C D.Ap D.Am := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := coeffs_closed_form hAs hν hC hP
  rw [secondM, closedSecondM, h1, h2, h3, h4]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **The third-order quantity of a real three-state core in closed form**:
`thirdK D = closedThirdK D.ν l D.C D.Ap D.Am` (hypotheses of `coeffs_closed_form`). -/
@[tmio T, powerlib_foundation] theorem thirdK_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    thirdK D = closedThirdK D.ν l D.C D.Ap D.Am := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coeffs_closed_form hAs hν hC hP
  rw [thirdK, closedThirdK, h1, h2, h3, h4, h5, h6]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

end ClosedForm

/-! ## The general three-state core -/

section Core

/-- **The constant part of the general three-state core in modal coordinates**, in real and
imaginary parts: `U B' V` for `B' = B + diag(slowFlowMatrix s d 0, 0)` (the damping `s` and
detuning `d` of the pair added to an arbitrary real `B`), `U = modU`, `V = modV`. With
`u = (1, j)/2`, `r = (1, −j)`: `C_pp = u B₁₁ r − (s + jd)`, `C_pq = u B₁₁ r̄`, `C_py = u B₁₂`,
`C_yp = B₂₁ r`, `C_yy = B₂₂`, and the `q`-row and column are the conjugates. -/
def modalC (s d : ℝ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks
    !![⟨(B ip ip + B iq iq) / 2 - s, (B iq ip - B ip iq) / 2 - d⟩,
        ⟨(B ip ip - B iq iq) / 2, (B ip iq + B iq ip) / 2⟩;
      ⟨(B ip ip - B iq iq) / 2, -((B ip iq + B iq ip) / 2)⟩,
        ⟨(B ip ip + B iq iq) / 2 - s, d - (B iq ip - B ip iq) / 2⟩]
    !![⟨B ip iy / 2, B iq iy / 2⟩; ⟨B ip iy / 2, -(B iq iy / 2)⟩]
    !![⟨B iy ip, -B iy iq⟩, ⟨B iy ip, B iy iq⟩] !![(B iy iy : ℂ)]

/-- **A modulation in modal coordinates**: `U (A/2) V` entry by entry (`P = modalP A` is the
harmonic `e^{jωt}`, `M = modalP Ā` the harmonic `e^{−jωt}` of `Re{A e^{jωt}}`):
`P_pp = u (A₁₁/2) r`, `P_pq = u (A₁₁/2) r̄`, `P_py = u A₁₂/2`, `P_yp = A₂₁ r/2`, `P_yy = A₂₂/2`. -/
def modalP (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) :
    Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks
    !![(A ip ip + A iq iq + I * (A iq ip - A ip iq)) / 4,
        (A ip ip - A iq iq + I * (A ip iq + A iq ip)) / 4;
      (A ip ip - A iq iq - I * (A ip iq + A iq ip)) / 4,
        (A ip ip + A iq iq - I * (A iq ip - A ip iq)) / 4]
    !![(A ip iy + I * A iq iy) / 4; (A ip iy - I * A iq iy) / 4]
    !![(A iy ip - I * A iy iq) / 2, (A iy ip + I * A iy iq) / 2] !![A iy iy / 2]

@[tmio T, powerlib_foundation] private theorem modal_C (s d : ℝ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    modU * (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0).map (algebraMap ℝ ℂ) * modV =
      modalC s d B := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modU, modV, modalC, slowFlowMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] <;> (try refine ⟨?_, ?_⟩) <;> ring

@[tmio T, powerlib_foundation] private theorem modal_P
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) :
    modU * ((1 / 2 : ℂ) • A) * modV = modalP A := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modU, modV, modalP, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

/-- **The harmonic data of the general three-state core.** For `fullN s d ω [l] A B 0 ε`
(`BlockThirdOrderClosedForm.fullB_sd`), the data `coreData ω [l] A (B + diag(slowFlowMatrix s d 0,
0))` are `ν = ω/2`, `A_s = [l]`, `C = modalC s d B`, `P = modalP A`, `M = modalP Ā`. -/
@[tmio T, powerlib_foundation] theorem coreData_modal (s d ω l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) =
      ⟨ω / 2, !![l], modalC s d B, modalP A, modalP (A.map star)⟩ := by
  simp only [coreData, modal_C, modal_P]

/-- The modal constant part is real: `conj C_ij = C_{σi σj}`. -/
@[tmio T, powerlib_foundation] theorem modalC_star (s d : ℝ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (i j : Fin 2 ⊕ Fin 1) :
    star (modalC s d B i j) = modalC s d B (swapPQ i) (swapPQ j) := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [modalC, swapPQ, r0, r1, Complex.ext_iff]

/-- The two harmonics of a real modulation are conjugate: `conj P_ij = M_{σi σj}` for
`P = modalP A`, `M = modalP Ā`. -/
@[tmio T, powerlib_foundation] theorem modalP_star
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (i j : Fin 2 ⊕ Fin 1) :
    star (modalP A i j) = modalP (A.map star) (swapPQ i) (swapPQ j) := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [modalP, swapPQ, r0, r1, star_div₀, star_mul', star_ofNat] <;> ring

/-- **The second-order quantity of the general three-state core in closed form.** -/
@[tmio T, powerlib_foundation] theorem core_secondM {ω : ℝ} (hω : 0 < ω) (s d l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    secondM (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
      closedSecondM (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) := by
  rw [coreData_modal]
  exact secondM_closed_form rfl (show ω / 2 ≠ 0 by positivity) (modalC_star s d B) (modalP_star A)

/-- **The third-order quantity of the general three-state core in closed form.** -/
@[tmio T, powerlib_foundation] theorem core_thirdK {ω : ℝ} (hω : 0 < ω) (s d l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    thirdK (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
      closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) := by
  rw [coreData_modal]
  exact thirdK_closed_form rfl (show ω / 2 ≠ 0 by positivity) (modalC_star s d B) (modalP_star A)

/-- **The decoupled pumped pair at zero detuning.** For the core with one stable mode `l`, the
damping `s` of the pair (`B₁₁ = [[0, 0], [0, −2s]]`, no detuning, no coupling) and a complex pump
`a = x + jy` in one equation (`A₁₁ = [[0, 0], [a, 0]]`, no modulated coupling): `secondM = 0`
and, with `ν = ω/2`,
`thirdK = ((s²/2 + |a|²/64)² − s²|a|²/16 + 7|a|⁴/2048)/ν²` (`a₂ = (s²/2 + |a|²/64)/(jν)`,
`b₂ = −s ā/(4ν)`, `a₃ = 0`, `b₃ = 7j|a|²ā/(1024ν²)`); on the boundary `|a|² = 16s²` it is
`7s⁴/(16ν²) > 0`. The stable mode does not enter. -/
@[tmio T, powerlib_foundation] theorem pair_core_third {ω : ℝ} (hω : 0 < ω) (l s x y : ℝ) :
    secondM (coreData ω !![l] (fromBlocks !![0, 0; (⟨x, y⟩ : ℂ), 0] 0 0 0)
        (fromBlocks !![0, 0; 0, -(2 * s)] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)) = 0 ∧
      thirdK (coreData ω !![l] (fromBlocks !![0, 0; (⟨x, y⟩ : ℂ), 0] 0 0 0)
          (fromBlocks !![0, 0; 0, -(2 * s)] 0 0 0 + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0)) =
        ((s ^ 2 / 2 + (x ^ 2 + y ^ 2) / 64) ^ 2 - s ^ 2 * (x ^ 2 + y ^ 2) / 16 +
          7 * (x ^ 2 + y ^ 2) ^ 2 / 2048) / (ω / 2) ^ 2 := by
  rw [core_secondM hω, core_thirdK hω]
  set ν := ω / 2 with hνd
  have hν : ν ≠ 0 := by positivity
  set C := modalC 0 0 (fromBlocks !![0, 0; 0, -(2 * s)] 0 0 0) with hC
  set P := modalP (fromBlocks !![0, 0; (⟨x, y⟩ : ℂ), 0] 0 0 0) with hP
  set M := modalP ((fromBlocks !![0, 0; (⟨x, y⟩ : ℂ), 0] 0 0 0 :
    Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ).map star) with hM
  have e0 : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl
  have es : (⟨s, 0⟩ : ℂ) = (s : ℂ) := Complex.ext (by simp) (by simp)
  have h2 : closedA2 ν l C P M = ⟨0, -((s ^ 2 / 2 + (x ^ 2 + y ^ 2) / 64) / ν)⟩ := by
    simp only [closedA2, hC, hP, hM]
    simp [modalC, modalP, e0, es]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, Complex.div_re]
      left
      ring
    · simp [Complex.mul_re, Complex.mul_im, Complex.div_im]
      field_simp
      ring
  have hb2 : closedB2 ν l C P M = ⟨-(s * x / (4 * ν)), s * y / (4 * ν)⟩ := by
    simp only [closedB2, hC, hM]
    simp [modalC, modalP, e0, es]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
      field_simp <;> ring
  have h3 : closedA3 ν l C P M = 0 := by
    simp only [closedA3, hC, hP, hM]
    simp [modalC, modalP, e0, es]
    left
    ring
  have hb3 : closedB3 ν l C P M =
      ⟨7 * (x ^ 2 + y ^ 2) * y / (1024 * ν ^ 2), 7 * (x ^ 2 + y ^ 2) * x / (1024 * ν ^ 2)⟩ := by
    simp only [closedB3, hC, hP, hM]
    simp [modalC, modalP, e0, es]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, pow_two] <;>
      field_simp <;> ring
  have hc : C ip ip = ⟨-s, 0⟩ := by
    simp [hC, modalC]
    ring
  have hm : M iq ip = ⟨-(y / 4), -(x / 4)⟩ := by
    simp [hM, modalP]
    apply Complex.ext <;> simp <;> ring
  refine ⟨?_, ?_⟩
  · rw [closedSecondM, h2, hb2, hc, hm]
    simp
    ring
  · rw [closedThirdK, h2, hb2, h3, hb3, hc, hm]
    simp [Complex.sq_norm, Complex.normSq_mk]
    field_simp
    ring

end Core

/-! ## The verdict on the degenerate boundary -/

section Verdict

/-- A real stable mode `l < 0` has one-period spectral radius `e^{lT} < 1`. -/
@[tmio T, powerlib_foundation] theorem spectralRadius_expS_lt_one {ω l : ℝ} (hω : 0 < ω)
    (hl : l < 0) :
    spectralRadius ℂ ((BlockAveraging.expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have hq : ‖BlockAveraging.expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / ω)‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hT hl
  exact BlockAveraging.spectralRadius_lt_one_of_norm _ hq

/-- The first-order pump of the core: `b₁ = M_qp = conj(g/2)`, `g = u A₁₁ r̄`. -/
@[tmio T, powerlib_foundation] theorem modalP_pump
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) :
    modalP (A.map star) iq ip = star (Element.pump A.toBlocks₁₁ left right / 2) := by
  simp [modalP, Element.pump, left, right, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.toBlocks₁₁, star_div₀, star_mul', star_ofNat]
  ring_nf
  simp [Complex.I_sq]
  ring_nf

/-- On the first-order boundary of the three-state core (`s − a > 0`, `|λ₁| = |g/2|`) the
first-order coefficients satisfy `Re a₁ < 0` and `|a₁| = |b₁|`. -/
@[tmio T, powerlib_foundation] theorem coreData_boundary {s d ω l : ℝ}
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

/-! ## The second-order quantity is half of `blockMixed` -/

@[tmio T, powerlib_foundation] private theorem rs_eq (ν l : ℝ) (m : ℤ) :
    rs ν l m = ⟨-l / (l ^ 2 + (m * ν) ^ 2), -(m * ν) / (l ^ 2 + (m * ν) ^ 2)⟩ := by
  apply Complex.ext <;> simp [rs, Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> ring

@[tmio T, powerlib_foundation] private theorem div_I (x : ℂ) (ν : ℝ) :
    x / (I * ν) = x * (-I) * ((ν⁻¹ : ℝ) : ℂ) := by
  simp only [div_eq_mul_inv, mul_inv, Complex.ofReal_inv, Complex.inv_I]; ring

@[tmio T, powerlib_foundation] private theorem div_2I (x : ℂ) (ν : ℝ) :
    x / (2 * I * ν) = x * (-I) * (((2 * ν)⁻¹ : ℝ) : ℂ) := by
  simp only [div_eq_mul_inv, mul_inv, Complex.ofReal_inv, Complex.ofReal_mul, Complex.inv_I]
  push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The second-order quantity of the harmonic recursion is half the Picard quantity.** For
the general three-state core, `BlockCoreClosedForm.blockMixed s d ω [l] A B` (the decisive
quantity of `BlockCoreClosedForm.block_boundary`, from the effective second-order matrix of the
Picard expansion) equals `2 closedSecondM (ω/2) l (modalC s d B) (modalP A) (modalP Ā)`, on and
off the first-order boundary. -/
@[tmio T, powerlib_foundation] theorem blockMixed_closed_form {ω : ℝ} (hω : 0 < ω) (s d l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    BlockCoreClosedForm.blockMixed s d ω !![l] A B =
      2 * closedSecondM (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) := by
  have h1 : l ^ 2 + (ω / 2) ^ 2 ≠ 0 := by positivity
  have h1' : l ^ 2 + (-(ω / 2)) ^ 2 ≠ 0 := by rw [neg_sq]; positivity
  have h9 : l ^ 2 + (3 * ω / 2) ^ 2 ≠ 0 := by positivity
  rw [BlockCoreClosedForm.blockMixed, closedSecondM, closedA2, closedB2, div_I, div_2I,
    BlockCoreClosedForm.couplingP, BlockCoreClosedForm.couplingN,
    BlockCoreClosedForm.sylv_fin_one h1, BlockCoreClosedForm.sylv_fin_one h1',
    BlockCoreClosedForm.sylv_fin_one h9]
  simp only [rs_eq]
  simp [BlockCoreClosedForm.critMixed, BlockCoreClosedForm.projC, BlockCoreClosedForm.antiShift,
    BlockCoreClosedForm.upPlus, BlockCoreClosedForm.upMinus, BlockCoreClosedForm.lowMinus,
    BlockCoreClosedForm.lowThree, BlockCoreClosedForm.fundSkew, ThreeStateCore.lamInv,
    Transform.J, Element.pump, SecondOrder.antiPump, left, right, shiftRe, shiftIm,
    modalC, modalP, Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Complex.sq_norm,
    Complex.normSq_apply, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im, Matrix.vecMul,
    Matrix.map_apply, Matrix.of_apply]
  ring

/-- **The identification of the two second-order quantities for one real stable mode**:
`blockMixed s d ω [l] A B = 2 secondM (coreData ω [l] A (B + diag(slowFlowMatrix s d 0, 0)))`,
the Picard quantity of `BlockCoreClosedForm.block_boundary` and the harmonic-recursion quantity
of `BlockThirdOrderClosedForm.core_third_order_sd`. -/
@[tmio T, powerlib_foundation] theorem blockMixed_eq_secondM {ω : ℝ} (hω : 0 < ω) (s d l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    BlockCoreClosedForm.blockMixed s d ω !![l] A B =
      2 * secondM (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) := by
  rw [core_secondM hω, blockMixed_closed_form hω]

/-- **The general three-state core on its degenerate first-order boundary, decided at third
order in closed form.** For `BlockAveraging.fullN s d ω [l] A B 0 ε` — the critical pair
`−εs ± j(ω/2 − εd)`, one real stable mode `l < 0`, an arbitrary complex modulation
`ε Re{A e^{jωt}}` (pump `A₁₁`, modulated couplings `A₁₂`, `A₂₁`, `A₂₂`) and an arbitrary real
constant part `εB` — on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
`s > shiftRe B` (`g = u A₁₁ r̄`), where the second-order quantity of
`BlockCoreClosedForm.block_boundary` vanishes, `blockMixed s d ω [l] A B = 0`: the sign of
`closedThirdK (ω/2) l (modalC s d B) (modalP A) (modalP Ā)` decides — positive puts every
Floquet multiplier inside the unit circle, negative gives Floquet instability, for all small
`ε > 0` (`BlockThirdOrderClosedForm.core_third_order_sd`, `blockMixed_eq_secondM`,
`core_thirdK`). -/
@[tmio T, powerlib_foundation] theorem three_state_third_order {s d ω l : ℝ} (hω : 0 < ω)
    (hl : l < 0) (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0) :
    (0 < closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω)) :=
              by
  obtain ⟨ha, hb'⟩ := coreData_boundary (ω := ω) (l := l) A B hs hb
  have h := core_third_order_sd hω !![l] A B (spectralRadius_expS_lt_one hω hl) ha hb'
    (by have := blockMixed_eq_secondM hω s d l A B; linarith)
  rwa [core_thirdK hω] at h

/-- **The third-order verdict for a physical system with one real stable mode, in closed form.**
Let `Q A₀c P = diag(complexSymm(0, ω/2), [l])` (`P Q = Q P = 1`, `l < 0`), `A = Q A₁ P`, `B = Q A₀'
P`
(the modal modulation and constant part), on the first-order boundary
`shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0` (`g = u A₁₁ r̄`) with
`blockMixed 0 0 ω [l] A B = 0`. Then
`closedThirdK (ω/2) l (modalC 0 0 B) (modalP A) (modalP Ā) > 0` puts every Floquet multiplier of
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside the unit circle and `< 0` gives Floquet instability, for
all small `ε > 0` (`BlockThirdOrderClosedForm.physical_third_order`). -/
@[tmio T, powerlib_foundation] theorem physical_three_state_third_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω l : ℝ} (hω : 0 < ω) (hl : l < 0) {P : Matrix X (Fin 2 ⊕ Fin 1) ℝ}
    {Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 !![l]) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ}
    {B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω !![l] A B = 0) :
    (0 < closedThirdK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (closedThirdK (ω / 2) l (modalC 0 0 B) (modalP A) (modalP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  have h0 : B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = B := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> simp [slowFlowMatrix]
  obtain ⟨ha, hb'⟩ := coreData_boundary (s := 0) (d := 0) (ω := ω) (l := l) A B (by linarith)
    (by rw [zero_sub, zero_sub, neg_sq, neg_sq]; exact hb)
  have hm' := blockMixed_eq_secondM hω 0 0 l A B
  have hK := core_thirdK hω 0 0 l A B
  rw [h0] at ha hb' hm' hK
  subst hA hB
  have h := physical_third_order hω hPQ hQP !![l] hA0 A0' A1 (spectralRadius_expS_lt_one hω hl) ha
    hb' (by linarith)
  rwa [hK] at h

end Verdict

/-! ## The cores of `ThreeStateCore` -/

section CoreAB

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **On the cores of `ThreeStateCore` the Picard quantity is `coreMixed`**: for the pumped pair
coupled by a constant column `β` and row `γ` to one real stable mode `a` (`ThreeStateCore.coreA`,
`ThreeStateCore.coreB`),
`blockMixed s d ω [a] (coreA A₁₁ c) (coreB β γ b) = coreMixed s d ω a A₁₁ β γ`. -/
@[tmio T, powerlib_foundation] theorem blockMixed_coreAB {ω : ℝ} (hω : 0 < ω) (s d a : ℝ)
    (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (β : Matrix (Fin 2) (Fin 1) ℝ)
    (γ : Matrix (Fin 1) (Fin 2) ℝ) (b : ℝ) :
    BlockCoreClosedForm.blockMixed s d ω !![a] (ThreeStateCore.coreA A₁₁ c)
        (ThreeStateCore.coreB β γ b) = ThreeStateCore.coreMixed s d ω a A₁₁ β γ := by
  have h1 : a ^ 2 + (ω / 2) ^ 2 ≠ 0 := by positivity
  have h1' : a ^ 2 + (-(ω / 2)) ^ 2 ≠ 0 := by rw [neg_sq]; positivity
  have h9 : a ^ 2 + (3 * ω / 2) ^ 2 ≠ 0 := by positivity
  rw [BlockCoreClosedForm.blockMixed, BlockCoreClosedForm.couplingP,
    BlockCoreClosedForm.couplingN, BlockCoreClosedForm.sylv_fin_one h1,
    BlockCoreClosedForm.sylv_fin_one h1', BlockCoreClosedForm.sylv_fin_one h9,
    ThreeStateCore.coreMixed]
  simp [BlockCoreClosedForm.critMixed, BlockCoreClosedForm.projC, BlockCoreClosedForm.antiShift,
    BlockCoreClosedForm.upPlus, BlockCoreClosedForm.upMinus, BlockCoreClosedForm.lowMinus,
    BlockCoreClosedForm.lowThree, BlockCoreClosedForm.fundSkew, ThreeStateCore.lamInv,
    ThreeStateCore.coreA, ThreeStateCore.coreB, Transform.J, Element.pump,
    SecondOrder.antiPump, left, right, shiftRe, shiftIm, Matrix.mul_apply, Fin.sum_univ_two,
    dotProduct, Matrix.mulVec, Complex.sq_norm, Complex.normSq_apply, map_ofNat,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Matrix.vecMul, Matrix.map_apply, Matrix.of_apply]
  ring

/-- **The degenerate boundary `coreMixed = 0` of `ThreeStateCore.three_state_boundary`, decided
at third order in closed form.** For the core `fullN s d ω [a] (coreA A₁₁ c) (coreB β γ b) 0 ε`
(the critical pair pumped by `ε Re{A₁₁ e^{jωt}}`, one real stable mode `a < 0` with modulation
`c` and shift `b`, constant coupling `ε(β, γ)`) on the first-order boundary
`s² + d² = |g/2|²`, `s > 0`, with `coreMixed s d ω a A₁₁ β γ = 0`: the sign of `closedThirdK` of
its modal data decides, positive Schur stable and negative Floquet unstable, for all small
`ε > 0` (`three_state_third_order`, `blockMixed_coreAB`). -/
@[tmio T, powerlib_foundation] theorem three_state_core_third_order {s d ω a : ℝ} (hω : 0 < ω)
    (ha : a < 0) (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (β : Matrix (Fin 2) (Fin 1) ℝ)
    (γ : Matrix (Fin 1) (Fin 2) ℝ) (b : ℝ) (hs : 0 < s)
    (hb : s ^ 2 + d ^ 2 = ‖Element.pump A₁₁ left right / 2‖ ^ 2)
    (hm : ThreeStateCore.coreMixed s d ω a A₁₁ β γ = 0) :
    (0 < closedThirdK (ω / 2) a (modalC s d (ThreeStateCore.coreB β γ b))
        (modalP (ThreeStateCore.coreA A₁₁ c)) (modalP ((ThreeStateCore.coreA A₁₁ c).map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω !![a] (ThreeStateCore.coreA A₁₁ c)
            (ThreeStateCore.coreB β γ b) 0 ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v =
            μ • v → ‖μ‖ < 1) ∧
      (closedThirdK (ω / 2) a (modalC s d (ThreeStateCore.coreB β γ b))
          (modalP (ThreeStateCore.coreA A₁₁ c)) (modalP ((ThreeStateCore.coreA A₁₁ c).map star)) <
          0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (BlockAveraging.fullN s d ω !![a]
            (ThreeStateCore.coreA A₁₁ c) (ThreeStateCore.coreB β γ b) 0 ε) (2 * Real.pi / ω)) := by
  have hre : shiftRe (ThreeStateCore.coreB β γ b) = 0 := by
    simp [BlockAveraging.shiftRe, ThreeStateCore.coreB]
  have him : shiftIm (ThreeStateCore.coreB β γ b) = 0 := by
    simp [BlockAveraging.shiftIm, ThreeStateCore.coreB]
  have hA : (ThreeStateCore.coreA A₁₁ c).toBlocks₁₁ = A₁₁ := toBlocks_fromBlocks₁₁ _ _ _ _
  exact three_state_third_order hω ha _ _ (by rw [hre, sub_zero]; exact hs)
    (by rw [hre, him, hA, sub_zero, sub_zero]; exact hb)
    (by rw [blockMixed_coreAB hω]; exact hm)

end CoreAB

end powerlib.ParametricResonance.ThreeStateThirdOrderGeneral
