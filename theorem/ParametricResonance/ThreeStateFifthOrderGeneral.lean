import theorem.ParametricResonance.ThreeStateFifthShift
import theorem.ParametricResonance.AllOrdersIdentification

/-! # The general three-state core at fifth order: the coefficients and the verdict

`AllOrdersIdentification.core_all_orders_harmonic` decides a block core at every order by the
first nonvanishing harmonic quantity `harmK D k`; the fifth-order one is
`harmK D 4 = 2 Re(a₁ā₅ − b₁b̄₅) + 2 Re(a₂ā₄ − b₂b̄₄) + |a₃|² − |b₃|²`
(`AllOrdersIdentification.harmK_eq`). This file evaluates it for the general three-state core
`BlockAveraging.fullN s d ω [l] A B 0 ε` of
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean` (one real stable mode `l`, an
arbitrary complex modulation `A`, an arbitrary real constant part `B`, damping `s` and detuning
`d` of the pair), and decides the core on its fourth-order boundary.

* `closedB5` (2585 monomials), `b5_closed_form`: the fifth-order pump
  `b₅ = bS D 5 = (lin c₄)(−1)_q` in closed form, a polynomial in the modal entries, the critical
  unit `(jν)⁻¹` and the resolvents `rs ν l m = (jmν − l)⁻¹` (`m = −5, …, 5` odd), from
  `ThreeStateFifthHarmonics.c4_m3`, `c4_m1`, `c4_p1`; the shift `a₅` is
  `ThreeStateFifthShift.closedA5` (`ThreeStateFifthShift.a5_closed_form`).
* `closedFifthK`, `fifthK_closed_form`: `harmK D 4` in closed form, through `a₁ = C_pp`,
  `b₁ = M_qp` and `ThreeStateThirdOrderGeneral.closedA2` … `ThreeStateFourthOrder.closedB4`,
  `ThreeStateFifthShift.closedA5`, `closedB5`.
* `core_fifthK`: for the general core, `harmK 4` is `closedFifthK` at
  `(ω/2, l, modalC s d B, modalP A, modalP Ā)` — an explicit rational expression in the entries
  of `A`, `B`, `l`, `ν = ω/2`, `s`, `d`.
* Verdict (`three_state_fifth_order`): on the first-order boundary of
  `BlockCoreClosedForm.block_boundary` with `blockMixed = 0`, `closedThirdK = 0` and
  `closedFourthK = 0`, `closedFifthK > 0` gives every Floquet multiplier inside the unit circle
  and `closedFifthK < 0` Floquet instability, for all small `ε > 0`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Fin 1` with one real stable mode, `ν ≠ 0`; the
  verdict for `l < 0`, `ω > 0`, `T = 2π/ω`, and all sufficiently small `ε > 0`.
* The closed forms are the recursion evaluated symbolically (computer algebra outside the
  library); proved here by `ring`.
* The same-row core (`ThreeStateThirdOrder.srA`, `srB`) at fifth order, with its sign on the
  doubly degenerate set: `ThreeStateFifthOrder.sr_harmK4`, `ThreeStateFifthOrder.sr_fifth_order`;
  both sides of `sr_harmK4` are `harmK 4` of the same data, so it is the value of `closedFifthK`
  at those data (not restated here).
* Larger stable blocks at fifth order in resolvent form:
  `ModalFifthOrder.resolvent_fifth_order`.
* Not covered: sixth and higher orders in closed form (decided by
  `AllOrdersIdentification.core_all_orders_harmonic` through `BlockAllOrdersHarmonic.cS`).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fifth order of the general three-state core,
the item "fifth and higher orders" of `theorem/ParametricResonance/ThreeStateFourthOrder.lean`);
`AllOrdersIdentification.harmK_eq`, `AllOrdersIdentification.harmK_low`,
`AllOrdersIdentification.core_all_orders_harmonic`, `BlockAllOrdersHarmonic.cS_low`,
`ThreeStateThirdOrderGeneral.coeffs_closed_form`, `ThreeStateFourthOrder.coeffs4_closed_form`,
`ThreeStateThirdOrderGeneral.coreData_modal`, `ThreeStateThirdOrderGeneral.coreData_boundary`;
harmonic balance for linear periodic systems (Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5).

Results.
* `closedB5`, `b5_closed_form` — the fifth-order pump in closed form.
* `closedFifthK`, `fifthK_closed_form` — the fifth-order quantity in closed form.
* `core_fifthK` — the general three-state core.
* `three_state_fourth_boundary`, `three_state_fifth_order` — the fourth-order boundary in
  harmonic form and the verdict on it.

Corrections.
None: an extension (the fifth order of `ThreeStateFourthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateFifthOrderGeneral

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic (aS bS cS cS_low)
open AllOrdersIdentification (harmK harmK_eq harmK_low)
open ThreeStateThirdOrderGeneral (ip iq iy swapPQ rs closedA2 closedB2 closedA3 closedB3
  closedThirdK coeffs_closed_form modalC modalP coreData_modal modalC_star modalP_star core_thirdK
  blockMixed_eq_secondM coreData_boundary)
open ThreeStateFourthOrder (closedA4 closedB4 closedFourthK coeffs4_closed_form core_fourthK)
open ThreeStateFifthShift (closedA5 a5_closed_form)
open ThreeStateFifthHarmonics (c4_m3 c4_m1 c4_p1)
open ThreeStateThirdOrder (mulVec3)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

/-! ## The fifth-order pump in closed form -/

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order pump `b₅` in closed form** (notation of
`ThreeStateThirdOrderGeneral.closedA2`): products of four of the inverse frequencies `ci ν`,
`rs ν l m` (`m = −5, …, 5` odd), grouped by these products. -/
def closedB5 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  ci ν * rs ν l (-1) * rs ν l 1 * rs ν l 3 * (2 * C ip iy * C iq iy * M iy ip * M iy iy * P iy ip +
    2 * C iq ip * C iq iy * M iy iy ^ 2 * P iy iq + 2 * C iq iy * C iy ip * M iq iy * M iy iq *
    P iy iy + 2 * C iq iy * C iy ip * M iy iy ^ 2 * P ip ip + 2 * C iq iy * C iy iq * M iq iy *
    M iy iy * P iy ip + C iq iy * C iy iq * M iy iy ^ 2 * P iq ip + 3 * C iq iy ^ 2 * M iy iq *
    M iy iy * P iy ip + 2 * M iq iq * M iq iy * M iy ip * P iy iy ^ 2 + 2 * M iq iq * M iy iy ^ 2 *
    P iq iy * P iy ip + 2 * M iq iy * M iy ip * M iy iy * P iq iy * P iy iq + 2 * M iq iy ^ 2 *
    M iy iq * P iy ip * P iy iy - 2 * C ip iy * C iq ip * M iy iy ^ 2 * P iy ip - 2 * C iq iy *
    C iy ip * M ip iy * M iy iy * P iy ip - M ip iy * M iy iy ^ 2 * P iq ip * P iy ip - 2 *
    M iq iy * M iy iy ^ 2 * P iq iq * P iy ip) / 4 + ci ν * rs ν l (-1) * rs ν l 1 ^ 2 * (2 *
    C ip ip * C ip iy * C iq ip * C iy ip * M iy iy + 2 * C ip ip * C ip iy * M iq iy * M iy ip *
    P iy ip + 2 * C ip ip * C iq ip * M ip iy * M iy ip * P iy iy + 2 * C ip ip * C iq iy *
    C iy ip ^ 2 * M ip iy + 2 * C ip ip * C iq iy * M ip ip * M iy iy * P iy ip + 2 * C ip ip *
    C iy ip * M ip ip * M iq iy * P iy iy + C ip ip * C iy ip * M ip iy * M iy iy * P iq ip + 2 *
    C ip ip * C iy ip * M iq iy * M iy iy * P iq iq + 2 * C ip iq * C iq iy * M iq ip * M iy iy *
    P iy ip + 2 * C ip iq * C iq iy * M iq iy * M iy ip * P iy ip + 2 * C ip iq * C iy ip *
    M iq ip * M iq iy * P iy iy + 2 * C ip iy * C iq ip * M iq ip * M iy iy * P iy iq + 2 *
    C ip iy * C iq ip * M iq iy * M iy ip * P iy iq + 2 * C ip iy * C iy ip * M iq iy * M iy ip *
    P ip ip + 2 * C ip iy * C iy iq * M iq ip * M iq iy * P iy ip + 2 * C iq ip * C iq iy *
    C iy iq * C iy iy * M iy iy + 2 * C iq ip * C iq iy * M ip ip * M iy iy * P iy iq + 2 *
    C iq ip * C iq iy * M ip iy * M iy ip * P iy iq + 2 * C iq ip * C iy ip * M ip iy * M iy ip *
    P ip iy + 2 * C iq ip * C iy iq * M ip ip * M iq iy * P iy iy + 2 * C iq ip * C iy iq *
    M ip iy * M iq ip * P iy iy + 2 * C iq ip * C iy iq * M iq iy * M iy iy * P iy iy + 2 *
    C iq ip * C iy iy * M iq iy * M iy iq * P iy iy + 2 * C iq iy * C iy ip * M ip ip * M iq iy *
    P iy iq + 2 * C iq iy * C iy ip * M ip iy * M iq ip * P iy iq + 2 * C iq iy * C iy ip *
    M iq iq * M iy iy * P iy iy + 2 * C iq iy * C iy ip * M iq iy * M iy iq * P iy iy + 2 *
    C iq iy * C iy ip * M iy ip * M iy iy * P ip iy + C iq iy * C iy ip * M iy iq * M iy iy *
    P iq iy + 2 * C iq iy * C iy iq * M iq iy * M iy ip * P iy iy + 2 * C iq iy * C iy iy *
    M iq iq * M iy ip * P iy iy + 2 * C iq iy * C iy iy * M iy ip * M iy iy * P ip ip + C iq iy *
    C iy iy * M iy iq * M iy iy * P iq ip + 2 * C iq iy ^ 2 * C iy ip * C iy iq * M iy iy + 2 *
    C iq iy ^ 2 * C iy ip * C iy iy * M iy iq + 2 * C iy ip * C iy iq * M iq iy * M iy iy *
    P iq iy + 2 * C iy ip * C iy iy * M iq iq * M iy iy * P iq iy + 2 * C iy ip ^ 2 * M ip ip *
    M iq iy * P ip iy + 2 * C iy iq * C iy iy * M iq iy * M iy ip * P iq iy + 2 * M ip ip *
    M iq iy * M iy ip * P ip iy * P iy ip + M ip iq * M iq ip * M iq iy * P iy ip * P iy iy +
    M ip iy * M iq ip * M iy iy * P iq ip * P iy iq + M ip iy * M iq iy * M iy ip * P iq ip *
    P iy iq + 2 * M iq ip * M iq iq * M iq iy * P iy iq * P iy iy + 2 * M iq ip * M iq iy *
    M iy iy * P iq iq * P iy iq + M iq iy * M iy ip * M iy iq * P iq iy * P iy iy + 2 * M iq iy *
    M iy ip * M iy iy * P ip ip * P iy iy + 2 * M iq iy * M iy ip ^ 2 * P ip iy * P iy iy +
    M iq iy * M iy iq * M iy iy * P iq ip * P iy iy + 2 * M iq iy ^ 2 * M iy ip * P iq iq *
    P iy iq - 2 * C ip ip * C iq ip * C iq iy * C iy iq * M iy iy - 2 * C ip ip * C iq ip *
    M iq iy * M iy iq * P iy iy - 2 * C ip ip * C iq iy * M iq iq * M iy ip * P iy iy - 2 *
    C ip ip * C iq iy * M iy ip * M iy iy * P ip ip - C ip ip * C iq iy * M iy iq * M iy iy *
    P iq ip - 2 * C ip ip * C iq iy ^ 2 * C iy ip * M iy iq - 2 * C ip ip * C iy ip * M iq iq *
    M iy iy * P iq iy - 2 * C ip ip * C iy iq * M iq iy * M iy ip * P iq iy - 2 * C ip iq *
    C iq ip * C iq iy * C iy ip * M iy iy - 2 * C ip iq * C iq ip * M iq iy * M iy ip * P iy iy -
    2 * C ip iq * C iy ip * M iq iy * M iy ip * P iq iy - 2 * C ip iy * C iq ip * C iy ip *
    C iy iy * M iy iy - 2 * C ip iy * C iy ip * M iq iy * M iy iy * P iy ip - 2 * C ip iy *
    C iy iy * M iq iy * M iy ip * P iy ip - 2 * C iq ip * C iq iy * M iq iq * M iy iy * P iy iq -
    2 * C iq ip * C iq iy * M iq iy * M iy iq * P iy iq - 2 * C iq ip * C iy ip * M ip iy *
    M iy iy * P iy iy - 2 * C iq ip * C iy ip * M iq iy * M iy iq * P ip iy - 2 * C iq ip *
    C iy iq * M iq iq * M iq iy * P iy iy - 2 * C iq ip * C iy iq * M iq iy * M iy ip * P ip iy -
    2 * C iq ip * C iy iy * M ip iy * M iy ip * P iy iy - C iq iy * C iy ip * M ip iq * M iy iy *
    P iq ip - 2 * C iq iy * C iy ip * M ip iy * M iy iy * P iy ip - 2 * C iq iy * C iy ip *
    M iq iq * M iy ip * P ip iy - 2 * C iq iy * C iy ip ^ 2 * C iy iy * M ip iy - 2 * C iq iy *
    C iy iq * M iq ip * M iq iq * P iy iy - 2 * C iq iy * C iy iq * M iq ip * M iy iy * P iq iq -
    2 * C iq iy * C iy iq * M iq iy * M iy ip * P iq iq - 2 * C iq iy * C iy iy * M ip ip *
    M iy iy * P iy ip - 2 * C iq iy ^ 2 * M iq ip * M iy iq * P iy iq - 2 * C iq iy ^ 2 * M iq iq *
    M iy ip * P iy iq - 2 * C iy ip * C iy iy * M ip ip * M iq iy * P iy iy - C iy ip * C iy iy *
    M ip iy * M iy iy * P iq ip - 2 * C iy ip * C iy iy * M iq iy * M iy iy * P iq iq - 2 *
    C iy ip ^ 2 * M ip iy * M iq iy * P iy iy - 2 * C iy iq ^ 2 * M iq ip * M iq iy * P iq iy - 2 *
    M ip ip * M iq iy * M iy iy * P iy ip * P iy iy - M ip iq * M iq iy * M iy ip * P iq ip *
    P iy iy - 2 * M ip iy * M iq iy * M iy ip * P iy ip * P iy iy - 2 * M iq ip * M iq iq *
    M iy iy * P iq iy * P iy iq - 2 * M iq ip * M iq iy * M iy iq * P iq iq * P iy iy - 2 *
    M iq iq * M iq iy * M iy ip * P iq iy * P iy iq - M iq iy * M iy ip * M iy iq * P ip iy *
    P iq ip - 2 * M iq iy * M iy ip ^ 2 * P ip ip * P ip iy) / 4 + ci ν * rs ν l (-1) *
    rs ν l 3 ^ 2 * (C iq iy * C iy iy * M iq iy * M iy iq * P iy ip - C ip ip * C iq iy * M iq iy *
    M iy iq * P iy ip - M iq iq * M iq iy * M iy ip * P ip iy * P iy ip) / 2 + ci ν *
    rs ν l (-1) ^ 2 * rs ν l 1 * (2 * C ip ip * C ip iy * C iq ip * C iy ip * M iy iy + 2 *
    C ip ip * C ip iy * M iq iy * M iy ip * P iy ip + 2 * C ip ip * C iq ip * M ip iy * M iy ip *
    P iy iy + 2 * C ip ip * C iq iy * C iy ip ^ 2 * M ip iy + 2 * C ip ip * C iq iy * M ip ip *
    M iy iy * P iy ip + 2 * C ip ip * C iy ip * M ip ip * M iq iy * P iy iy + C ip ip * C iy ip *
    M ip iy * M iy iy * P iq ip + 2 * C ip ip * C iy ip * M iq iy * M iy iy * P iq iq + 2 *
    C ip iq * C iq iy * C iy ip ^ 2 * M iq iy + 2 * C ip iq * C iq iy * M iq ip * M iy iy *
    P iy ip + 2 * C ip iq * C iy ip * M iq ip * M iq iy * P iy iy + 2 * C ip iy * C iq ip *
    C iy ip * C iy iq * M iq iy + 2 * C ip iy * C iq ip * M iq ip * M iy iy * P iy iq + 2 *
    C ip iy * C iq iy * C iy ip ^ 2 * M ip ip + 2 * C ip iy * C iq iy * M ip ip * M iy ip *
    P iy ip + C ip iy * C iy ip * M ip iy * M iy ip * P iq ip + 2 * C ip iy * C iy ip * M iq iy *
    M iy ip * P iq iq + 2 * C ip iy * C iy iq * M iq ip * M iq iy * P iy ip + 2 * C ip iy ^ 2 *
    C iq ip * C iy ip * M iy ip + 2 * C iq ip * C iq iy * C iy ip * C iy iq * M ip iy + 2 *
    C iq ip * C iq iy * C iy iq * C iy iy * M iy iy + 2 * C iq ip * C iq iy * M ip ip * M iy iy *
    P iy iq + 2 * C iq ip * C iq iy * M iy iq * M iy iy * P iy iy + 2 * C iq ip * C iy iq *
    M ip ip * M iq iy * P iy iy + 2 * C iq ip * C iy iq * M ip iy * M iq ip * P iy iy + 2 *
    C iq ip * C iy iy * M iq iy * M iy iq * P iy iy + C iq iy * C iy ip * M ip iq * M iq iy *
    P iy ip + 2 * C iq iy * C iy ip * M ip iy * M iq ip * P iy iq + 2 * C iq iy * C iy ip *
    M ip iy * M iy ip * P ip ip + 2 * C iq iy * C iy ip * M iq iq * M iq iy * P iy iq + 2 *
    C iq iy * C iy ip * M iy iq * M iy iy * P iq iy + 2 * C iq iy * C iy iq * M ip ip * M iq iy *
    P iy ip + 2 * C iq iy * C iy iq * M iy ip * M iy iy * P iq iy + 2 * C iq iy * C iy iy *
    M iq iq * M iy ip * P iy iy + 2 * C iq iy * C iy iy * M iy ip * M iy iy * P ip ip + C iq iy *
    C iy iy * M iy iq * M iy iy * P iq ip + 2 * C iq iy ^ 2 * C iy ip * C iy iy * M iy iq + 2 *
    C iq iy ^ 2 * M iy ip * M iy iq * P iy iy + C iy ip * C iy iq * M ip iy * M iq iy * P iq ip +
    2 * C iy ip * C iy iq * M iq iy ^ 2 * P iq iq + 2 * C iy ip * C iy iy * M iq iq * M iy iy *
    P iq iy + 2 * C iy iq * C iy iy * M iq iy * M iy ip * P iq iy + M ip iq * M iq ip * M iq iy *
    P iy ip * P iy iy + M ip iy * M iq ip * M iy iy * P iq ip * P iy iq + 2 * M iq ip * M iq iq *
    M iq iy * P iy iq * P iy iy + 2 * M iq ip * M iq iy * M iy iy * P iq iq * P iy iq + 2 *
    M iq iq * M iy ip * M iy iy * P iq iy * P iy iy + 2 * M iq iy * M iy ip * M iy iq * P iq iy *
    P iy iy - 2 * C ip ip * C iq ip * C iq iy * C iy iq * M iy iy - 2 * C ip ip * C iq ip *
    M iq iy * M iy iq * P iy iy - 2 * C ip ip * C iq iy * M iq iq * M iy ip * P iy iy - 2 *
    C ip ip * C iq iy * M iy ip * M iy iy * P ip ip - C ip ip * C iq iy * M iy iq * M iy iy *
    P iq ip - 2 * C ip ip * C iq iy ^ 2 * C iy ip * M iy iq - 2 * C ip ip * C iy ip * M iq iq *
    M iy iy * P iq iy - 2 * C ip ip * C iy iq * M iq iy * M iy ip * P iq iy - 2 * C ip iq *
    C iq ip * C iq iy * C iy ip * M iy iy - 2 * C ip iq * C iq ip * M iq iy * M iy ip * P iy iy -
    2 * C ip iq * C iq iy ^ 2 * C iy ip * M iy ip - 2 * C ip iy * C iq ip * C iq iy * C iy ip *
    M iy iq - 2 * C ip iy * C iq ip * C iq iy * C iy iq * M iy ip - 2 * C ip iy * C iq ip *
    C iy ip * C iy iy * M iy iy - 2 * C ip iy * C iq ip * M iy ip * M iy iy * P iy iy - 2 *
    C ip iy * C iq iy * C iy ip ^ 2 * M iy iy - C ip iy * C iq iy * M iy ip * M iy iq * P iq ip -
    2 * C ip iy * C iq iy * M iy ip * M iy iy * P iy ip - 2 * C ip iy * C iq iy * M iy ip ^ 2 *
    P ip ip - 2 * C ip iy * C iy ip * M iq iq * M iy ip * P iq iy - 2 * C ip iy * C iy ip *
    M iq iy * M iy ip * P iy iy - 2 * C ip iy * C iy iy * M iq iy * M iy ip * P iy ip - 2 *
    C iq ip * C iq iy * C iy iq ^ 2 * M iq iy - 2 * C iq ip * C iq iy * M iq iq * M iy iy *
    P iy iq - 2 * C iq ip * C iy iq * M iq iq * M iq iy * P iy iy - 2 * C iq ip * C iy iy *
    M ip iy * M iy ip * P iy iy - 2 * C iq iy * C iy ip * M ip ip * M iy ip * P ip iy - 2 *
    C iq iy * C iy ip * M ip ip * M iy iy * P iy iy - C iq iy * C iy ip * M ip iq * M iy ip *
    P iq iy - C iq iy * C iy ip * M ip iq * M iy iy * P iq ip - 2 * C iq iy * C iy ip * M ip iy *
    M iy ip * P iy iy - C iq iy * C iy ip * M ip iy * M iy iy * P iy ip - 2 * C iq iy * C iy ip *
    M iq iy * M iy iq * P iq iq - 2 * C iq iy * C iy ip * M iq iy * M iy iy * P iy iq - 2 *
    C iq iy * C iy ip ^ 2 * C iy iy * M ip iy - 2 * C iq iy * C iy iq * M iq ip * M iq iq *
    P iy iy - 2 * C iq iy * C iy iq * M iq ip * M iy iy * P iq iq - 2 * C iq iy * C iy iq *
    M iq iy * M iy ip * P ip ip - C iq iy * C iy iq * M iq iy * M iy iq * P iq ip - 2 * C iq iy *
    C iy iy * M ip ip * M iy iy * P iy ip - 2 * C iq iy ^ 2 * C iy ip * C iy iq * M iq iq - 2 *
    C iq iy ^ 2 * M iq ip * M iy iq * P iy iq - 2 * C iy ip * C iy iq * M iq iq * M iq iy *
    P iq iy - 2 * C iy ip * C iy iy * M ip ip * M iq iy * P iy iy - C iy ip * C iy iy * M ip iy *
    M iy iy * P iq ip - 2 * C iy ip * C iy iy * M iq iy * M iy iy * P iq iq - 2 * C iy iq ^ 2 *
    M iq ip * M iq iy * P iq iy - M ip iq * M iq iy * M iy ip * P iq ip * P iy iy - M ip iy *
    M iq iy * M iy ip * P iy ip * P iy iy - M ip iy * M iy ip * M iy iy * P iq ip * P iy iy - 2 *
    M iq ip * M iq iq * M iy iy * P iq iy * P iy iq - 2 * M iq ip * M iq iy * M iy iq * P iq iq *
    P iy iy - 2 * M iq iy * M iy ip * M iy iy * P iq iq * P iy iy - 2 * M iq iy ^ 2 * M iy ip *
    P iy iq * P iy iy) / 4 + ci ν * rs ν l (-1) ^ 2 * rs ν l 3 * (2 * C ip iy * C iq ip * M ip iy *
    M iy ip * P iy ip + 2 * C iq iy * C iy ip * M ip ip * M ip iy * P iy ip + 2 * C iq iy *
    C iy iy * M iq iy * M iy iq * P iy ip + 2 * M ip iy * M iq iy * M iy ip * P iq iq * P iy ip +
    M ip iy ^ 2 * M iy ip * P iq ip * P iy ip - 2 * C ip ip * C iq iy * M iq iy * M iy iq *
    P iy ip - 2 * C ip iq * C iq iy * M iq iy * M iy ip * P iy ip - 2 * C ip iy * C iq iy *
    M ip ip * M iy ip * P iy ip - 2 * C iq ip * C iq iy * M ip iy * M iy ip * P iy iq - 2 *
    C iq ip * C iq iy * M ip iy * M iy iq * P iy ip - 2 * C iq iy * C iy ip * M ip iy * M iy ip *
    P ip ip - C iq iy * C iy iq * M ip iy * M iy ip * P iq ip - 2 * C iq iy * C iy iq * M iq iq *
    M iq iy * P iy ip - C iq iy ^ 2 * M ip iq * M iy ip * P iy ip - 2 * M ip iy * M iq iq *
    M iy ip * P iq iy * P iy ip) / 4 + ci ν * rs ν l (-1) ^ 3 * (4 * C ip ip * C ip iq * C iq ip *
    C iq iy * M iy ip + 4 * C ip ip * C ip iy * C iq ip * C iy iy * M iy ip + 4 * C ip ip *
    C ip iy * C iq iy * C iy ip * M iy ip + 2 * C ip ip * C iq ip * C iq iy * C iy iq * M iq iq +
    4 * C ip ip * C iq iy * C iy ip * C iy iy * M ip ip + 2 * C ip ip * C iq iy * M ip iq *
    M iy ip * P iq ip + 2 * C ip ip * C iq iy * M ip iy * M iy ip * P iy ip + 2 * C ip ip *
    C iq iy * M iq ip * M iy iq * P iq iq + 4 * C ip ip * C iq iy * M iq iy * M iy ip * P iy iq +
    2 * C ip ip * C iy iq * M iq ip * M iq iq * P iq iy + 2 * C ip ip * C iy iy * M ip iy *
    M iy ip * P iq ip + 4 * C ip ip * C iy iy * M iq iy * M iy ip * P iq iq + 2 * C ip ip ^ 2 *
    C iq ip * C iq iy * M iy iq + 2 * C ip ip ^ 2 * M iq iq * M iy ip * P iq iy + 4 * C ip iq *
    C iq iy * C iy ip * C iy iy * M iq ip + 2 * C ip iq * C iq iy * M iq ip * M iy ip * P iq iq +
    2 * C ip iq * C iq iy ^ 2 * C iy ip * M iy ip + 4 * C ip iy * C iq ip * C iq iy * C iy iq *
    M iy ip + 4 * C ip iy * C iq ip * C iy iq * C iy iy * M iq ip + 2 * C ip iy * C iq ip *
    M iy ip ^ 2 * P ip iy + 4 * C ip iy * C iq iy * C iy ip * C iy iq * M iq ip + 2 * C ip iy *
    C iq iy * M iy ip ^ 2 * P ip ip + 2 * C iq ip * C iq iq * C iq iy * C iy iq * M iq iq + 4 *
    C iq ip * C iq iy * C iy iq * C iy iy * M ip ip + 2 * C iq ip * C iq iy * C iy iy ^ 2 *
    M iy iq + 2 * C iq ip * C iq iy * M iq ip * M iy iq * P ip iq + 2 * C iq ip * C iq iy *
    M iq iq * M iy ip * P ip iq + 2 * C iq iq * C iq iy * M iq ip * M iy iq * P iq iq + 2 *
    C iq iq * C iy iq * M iq ip * M iq iq * P iq iy + 4 * C iq iy * C iy ip * M ip ip * M iy ip *
    P ip iy + 2 * C iq iy * C iy iq * M ip iy * M iq ip * P iy ip + 2 * C iq iy * C iy iq *
    M ip iy * M iy ip * P iq ip + 4 * C iq iy * C iy iq * M iq ip * M iq iy * P iy iq + 4 *
    C iq iy * C iy iq * M iq iy * M iy ip * P iq iq + 2 * C iq iy * C iy iy * M ip iq * M iq ip *
    P iy ip + 4 * C iq iy * C iy iy * M iq ip * M iq iq * P iy iq + 4 * C iq iy * C iy iy *
    M iy ip * M iy iq * P iq iy + 2 * C iq iy ^ 2 * C iy ip * C iy iq * M ip ip + C iq iy ^ 2 *
    M ip iq * M iy ip * P iy ip + 2 * C iq iy ^ 2 * M iq iq * M iy ip * P iy iq + 2 * C iy iq *
    C iy iy * M ip iy * M iq ip * P iq ip + 4 * C iy iq * C iy iy * M iq ip * M iq iy * P iq iq +
    2 * C iy iy ^ 2 * M iq iq * M iy ip * P iq iy + M ip iy * M iy ip ^ 2 * P ip iy * P iq ip + 2 *
    M iq ip * M iq iq * M iy ip * P ip iq * P iq iy + 2 * M iq iy * M iy ip ^ 2 * P ip iy *
    P iq iq - 2 * C ip ip * C ip iq * C iq iy * C iy ip * M iq ip - 2 * C ip ip * C ip iy *
    C iq ip * C iy iq * M iq ip - 2 * C ip ip * C iq ip * C iq iy * C iy iq * M ip ip - 4 *
    C ip ip * C iq ip * C iq iy * C iy iy * M iy iq - C ip ip * C iq iy * M ip iq * M iq ip *
    P iy ip - 2 * C ip ip * C iq iy * M iq ip * M iq iq * P iy iq - 4 * C ip ip * C iq iy *
    M iy ip * M iy iq * P iq iy - C ip ip * C iy iq * M ip iy * M iq ip * P iq ip - 2 * C ip ip *
    C iy iq * M iq ip * M iq iy * P iq iq - 4 * C ip ip * C iy iy * M iq iq * M iy ip * P iq iy -
    2 * C ip ip ^ 2 * C ip iy * C iq ip * M iy ip - 2 * C ip ip ^ 2 * C iq iy * C iy ip * M ip ip -
    C ip ip ^ 2 * M ip iy * M iy ip * P iq ip - 2 * C ip ip ^ 2 * M iq iy * M iy ip * P iq iq - 4 *
    C ip iq * C iq ip * C iq iy * C iy iy * M iy ip - 2 * C ip iq * C iq iq * C iq iy * C iy ip *
    M iq ip - 2 * C ip iq * C iq iy * M iq ip * M iy ip * P ip ip - 2 * C ip iq * C iq iy *
    M iy ip ^ 2 * P iq iy - 2 * C ip iy * C iq ip * C iq iq * C iy iq * M iq ip - 2 * C ip iy *
    C iq ip * C iy iy ^ 2 * M iy ip - 2 * C ip iy * C iq ip * M iq ip * M iy ip * P ip iq - 4 *
    C ip iy * C iq iy * C iy ip * C iy iy * M iy ip - 2 * C iq ip * C iq iq * C iq iy * C iy iq *
    M ip ip - 4 * C iq ip * C iq iy * C iy iq * C iy iy * M iq iq - 2 * C iq ip * C iq iy *
    M ip ip * M iy ip * P ip iq - 4 * C iq ip * C iq iy * M iy ip * M iy iq * P ip iy - 2 *
    C iq ip * C iq iy ^ 2 * C iy iq * M iy iq - C iq iq * C iq iy * M ip iq * M iq ip * P iy ip -
    2 * C iq iq * C iq iy * M iq ip * M iq iq * P iy iq - C iq iq * C iy iq * M ip iy * M iq ip *
    P iq ip - 2 * C iq iq * C iy iq * M iq ip * M iq iy * P iq iq - 2 * C iq iy * C iy ip *
    C iy iy ^ 2 * M ip ip - 2 * C iq iy * C iy ip * M ip ip * M iq ip * P ip iq - 4 * C iq iy *
    C iy iq * M iq ip * M iy iq * P iq iy - 4 * C iq iy * C iy iq * M iq iq * M iy ip * P iq iy -
    2 * C iq iy * C iy iy * M ip iq * M iy ip * P iq ip - 2 * C iq iy * C iy iy * M ip iy *
    M iy ip * P iy ip - 4 * C iq iy * C iy iy * M iq ip * M iy iq * P iq iq - 4 * C iq iy *
    C iy iy * M iq iy * M iy ip * P iy iq - 2 * C iq iy ^ 2 * M iy ip * M iy iq * P iq iq - 4 *
    C iy iq * C iy iy * M iq ip * M iq iq * P iq iy - C iy iy ^ 2 * M ip iy * M iy ip * P iq ip -
    2 * C iy iy ^ 2 * M iq iy * M iy ip * P iq iq - M ip iy * M iq ip * M iy ip * P ip iq *
    P iq ip - 2 * M iq ip * M iq iy * M iy ip * P ip iq * P iq iq - 2 * M iq iq * M iy ip ^ 2 *
    P ip iy * P iq iy) / 4 + ci ν * rs ν l (-3) * rs ν l (-1) * rs ν l 1 * (2 * C iq ip * C iy iq *
    M iy iy ^ 2 * P iq iy + 2 * C iq iy * C iy ip * M iy iq * M iy iy * P iq iy + 2 * M iy ip *
    M iy iy ^ 2 * P ip ip * P iq iy + M iy iq * M iy iy ^ 2 * P iq ip * P iq iy - 2 * C ip iy *
    C iy ip * M iy ip * M iy iy * P iq iy - C ip iy * C iy ip * M iy iy ^ 2 * P iq ip - 2 *
    C iq ip * C iy ip * M iy iy ^ 2 * P ip iy - 2 * C iq iy * C iy ip * M ip iy * M iy ip *
    P iy iy - 2 * C iq iy * C iy ip * M iy iy ^ 2 * P iq iq - 2 * C iy ip * C iy iq * M iq iy *
    M iy iy * P iq iy - 3 * C iy ip ^ 2 * M ip iy * M iy iy * P iq iy - 2 * M ip ip * M iq iy *
    M iy ip * P iy iy ^ 2 - 2 * M ip ip * M iy iy ^ 2 * P iq iy * P iy ip - 2 * M ip iy *
    M iy ip ^ 2 * P iq iy * P iy iy - 2 * M iq iy * M iy ip * M iy iy * P ip iy * P iy ip) / 4 +
    ci ν * rs ν l (-3) * rs ν l (-1) * rs ν l 3 * M iq iy * M iy iq * M iy iy * P iq iy *
    P iy ip / 2 + ci ν * rs ν l (-3) * rs ν l (-1) ^ 2 * (C ip ip * C ip iy * M iy ip * M iy iy *
    P iq ip + 2 * C ip ip * C ip iy * M iy ip ^ 2 * P iq iy + 2 * C ip ip * C iq ip * M iy ip *
    M iy iy * P ip iy + 2 * C ip ip * C iq iy * M ip ip * M iy ip * P iy iy + 2 * C ip ip *
    C iq iy * M iy ip * M iy iy * P iq iq + 2 * C ip ip * C iy ip * M ip ip * M iy iy * P iq iy +
    C ip ip * C iy ip * M ip iy * M iy ip * P iq iy + 2 * C ip ip * C iy iq * M iq iy * M iy ip *
    P iq iy + 2 * C ip iq * C iq iy * M iq ip * M iy ip * P iy iy + 2 * C ip iq * C iy ip *
    M iq ip * M iy iy * P iq iy + 2 * C ip iy * C iq ip * M iq ip * M iy iq * P iy iy + C ip iy *
    C iq iy * M iq ip * M iy iq * P iy ip + 2 * C ip iy * C iy iq * M iq ip * M iy ip * P iq iy +
    C ip iy * C iy iq * M iq ip * M iy iy * P iq ip + 2 * C iq ip * C iq iy * M ip ip * M iy iq *
    P iy iy + 2 * C iq ip * C iq iy * M iy iq * M iy iy * P iy iy + 2 * C iq ip * C iy iq *
    M ip ip * M iy iy * P iq iy + 2 * C iq ip * C iy iq * M iq ip * M iy iy * P ip iy + 2 *
    C iq ip * C iy iy * M iy iq * M iy iy * P iq iy + C iq iy * C iy ip * M ip iq * M iq ip *
    P iy iy + 2 * C iq iy * C iy ip * M iq ip * M iy iq * P ip iy + 2 * C iq iy * C iy iq *
    M ip ip * M iy ip * P iq iy + 2 * C iq iy * C iy iq * M iq ip * M iq iq * P iy iy + 2 *
    C iq iy * C iy iq * M iq ip * M iy iy * P iq iq + 2 * C iq iy ^ 2 * M iq ip * M iy iq *
    P iy iq + C iy ip * C iy iq * M ip iy * M iq ip * P iq iy + 2 * C iy iq ^ 2 * M iq ip *
    M iq iy * P iq iy + M ip iq * M iq ip * M iy iy * P iq iy * P iy ip + M ip iy * M iq ip *
    M iy iq * P iq ip * P iy iy + 2 * M iq ip * M iq iq * M iy iy * P iq iy * P iy iq + 2 *
    M iq ip * M iq iy * M iy iq * P iq iq * P iy iy + 2 * M iq iq * M iy ip * M iy iy * P iq iy *
    P iy iy + 2 * M iy ip * M iy iq * M iy iy * P iq iy ^ 2 - 2 * C ip ip * C iq ip * M iy iq *
    M iy iy * P iq iy - 2 * C ip iq * C iq ip * M iy ip * M iy iy * P iq iy - 2 * C ip iy *
    C iq ip * M iy ip * M iy iy * P iy iy - C ip iy * C iq iy * M iy ip * M iy iy * P iy ip - 2 *
    C ip iy * C iq iy * M iy ip ^ 2 * P iy iy - 2 * C ip iy * C iy ip * M iy ip * M iy iy *
    P iq iy - C ip iy * C iy iy * M iy ip * M iy iy * P iq ip - 2 * C ip iy * C iy iy *
    M iy ip ^ 2 * P iq iy - 2 * C iq ip * C iq iy * M iq iq * M iy iq * P iy iy - 2 * C iq ip *
    C iy iq * M iq iq * M iy iy * P iq iy - 2 * C iq ip * C iy iy * M iy ip * M iy iy * P ip iy -
    2 * C iq iy * C iy ip * M ip ip * M iy iy * P iy iy - C iq iy * C iy ip * M ip iy * M iy ip *
    P iy iy - 2 * C iq iy * C iy ip * M iy ip * M iy iy * P ip iy - 2 * C iq iy * C iy iq *
    M iq iy * M iy ip * P iy iy - 2 * C iq iy * C iy iy * M ip ip * M iy ip * P iy iy - 2 *
    C iq iy * C iy iy * M iy ip * M iy iy * P iq iq - 2 * C iq iy ^ 2 * M iy ip * M iy iy *
    P iy iq - 2 * C iy ip * C iy iy * M ip ip * M iy iy * P iq iy - C iy ip * C iy iy * M ip iy *
    M iy ip * P iq iy - 2 * C iy iq * C iy iy * M iq iy * M iy ip * P iq iy - M ip iq * M iy ip *
    M iy iy * P iq ip * P iq iy - M ip iy * M iy ip * M iy iy * P iq ip * P iy iy - M ip iy *
    M iy ip * M iy iy * P iq iy * P iy ip - 2 * M iq ip * M iq iq * M iy iq * P iq iy * P iy iy -
    2 * M iq ip * M iy iq * M iy iy * P iq iq * P iq iy - 2 * M iq iy * M iy ip * M iy iy *
    P iq iq * P iy iy - 2 * M iq iy * M iy ip * M iy iy * P iq iy * P iy iq) / 4 - ci ν *
    rs ν l (-3) * rs ν l 1 * rs ν l 3 * M ip iy * M iy ip * M iy iy * P iq iy * P iy ip / 2 + ci ν *
    rs ν l (-3) * rs ν l 1 ^ 2 * (C ip ip * C iy ip * M ip iy * M iy ip * P iq iy + M ip ip *
    M iq iy * M iy ip * P iq iy * P iy iq + M ip iy * M iq ip * M iy ip * P iq iy * P iy iq +
    M iq ip * M iq iy * M iy iq * P ip iy * P iy ip - C iy ip * C iy iy * M ip iy * M iy ip *
    P iq iy) / 2 + ci ν * rs ν l (-3) ^ 2 * rs ν l (-1) * (3 * C ip ip * C ip iy * M iy ip *
    M iy iy * P iq ip + 6 * C ip ip * C ip iy * M iy ip ^ 2 * P iq iy + 6 * C ip ip * C iq ip *
    M iy ip * M iy iy * P ip iy + 6 * C ip ip * C iq iy * M ip ip * M iy ip * P iy iy + 6 *
    C ip ip * C iq iy * M iy ip * M iy iy * P iq iq + 6 * C ip ip * C iy ip * M ip ip * M iy iy *
    P iq iy + 3 * C ip ip * C iy ip * M ip iy * M iy ip * P iq iy + 6 * C ip ip * C iy iq *
    M iq iy * M iy ip * P iq iy + 6 * C ip iq * C iq iy * M iq ip * M iy ip * P iy iy + 6 *
    C ip iq * C iq iy * M iy ip ^ 2 * P iq iy + 6 * C ip iq * C iy ip * M iq ip * M iy iy *
    P iq iy + 6 * C ip iy * C iq ip * M iq ip * M iy iq * P iy iy + 6 * C ip iy * C iq ip *
    M iy ip * M iy iq * P iq iy + 3 * C ip iy * C iq iy * M iq ip * M iy iq * P iy ip + 3 *
    C ip iy * C iq iy * M iy ip * M iy iq * P iq ip + 6 * C ip iy * C iy iq * M iq ip * M iy ip *
    P iq iy + 3 * C ip iy * C iy iq * M iq ip * M iy iy * P iq ip + 6 * C iq ip * C iq iy *
    M ip ip * M iy iq * P iy iy + 6 * C iq ip * C iq iy * M iy ip * M iy iq * P ip iy + 6 *
    C iq ip * C iy iq * M ip ip * M iy iy * P iq iy + 6 * C iq ip * C iy iq * M iq ip * M iy iy *
    P ip iy + 6 * C iq ip * C iy iy * M iy iq * M iy iy * P iq iy + 6 * C iq iy * C iy ip *
    M ip ip * M iy iq * P iq iy + 3 * C iq iy * C iy ip * M ip iq * M iq ip * P iy iy + 3 *
    C iq iy * C iy ip * M ip iq * M iy ip * P iq iy + 6 * C iq iy * C iy ip * M iq ip * M iy iq *
    P ip iy + 6 * C iq iy * C iy iq * M iq ip * M iq iq * P iy iy + 6 * C iq iy * C iy iq *
    M iq ip * M iy iy * P iq iq + 6 * C iq iy * C iy iq * M iq iq * M iy ip * P iq iy + 6 *
    C iq iy ^ 2 * M iq ip * M iy iq * P iy iq + 6 * C iq iy ^ 2 * M iy ip * M iy iq * P iq iq + 3 *
    C iy ip * C iy iq * M ip iy * M iq ip * P iq iy + 6 * C iy iq ^ 2 * M iq ip * M iq iy *
    P iq iy + 6 * M ip ip * M iy ip ^ 2 * P ip iy * P iq iy + 3 * M ip iq * M iq ip * M iy iy *
    P iq iy * P iy ip + 3 * M ip iy * M iq ip * M iy iq * P iq ip * P iy iy + 3 * M ip iy *
    M iy ip * M iy iq * P iq ip * P iq iy + 6 * M iq ip * M iq iq * M iy iy * P iq iy * P iy iq +
    6 * M iq ip * M iq iy * M iy iq * P iq iq * P iy iy + 6 * M iq iy * M iy ip * M iy iq *
    P iq iq * P iq iy - 6 * C ip ip * C iq ip * M iy iq * M iy iy * P iq iy - 6 * C ip iq *
    C iq ip * M iy ip * M iy iy * P iq iy - 3 * C ip iy * C iy ip * M iy ip * M iy iy * P iq iy -
    3 * C ip iy * C iy iy * M iy ip * M iy iy * P iq ip - 6 * C ip iy * C iy iy * M iy ip ^ 2 *
    P iq iy - 6 * C iq ip * C iq iy * M iq iq * M iy iq * P iy iy - 6 * C iq ip * C iq iy *
    M iy iq ^ 2 * P iq iy - 6 * C iq ip * C iy iq * M iq iq * M iy iy * P iq iy - 6 * C iq ip *
    C iy iy * M iy ip * M iy iy * P ip iy - 6 * C iq iy * C iy iq * M iy ip * M iy iy * P iq iy -
    6 * C iq iy * C iy iy * M ip ip * M iy ip * P iy iy - 6 * C iq iy * C iy iy * M iy ip *
    M iy iy * P iq iq - 6 * C iy ip * C iy iy * M ip ip * M iy iy * P iq iy - 3 * C iy ip *
    C iy iy * M ip iy * M iy ip * P iq iy - 6 * C iy iq * C iy iy * M iq iy * M iy ip * P iq iy -
    6 * M ip ip * M iy ip * M iy iy * P iq iy * P iy iy - 3 * M ip iq * M iy ip * M iy iy *
    P iq ip * P iq iy - 2 * M ip iy * M iy ip * M iy iy * P iq iy * P iy ip - 6 * M iq ip *
    M iq iq * M iy iq * P iq iy * P iy iy - 6 * M iq ip * M iy iq * M iy iy * P iq iq * P iq iy -
    6 * M iq iq * M iy ip * M iy iq * P iq iy ^ 2 - 3 * M iq iy * M iy ip * M iy iy * P iq iy *
    P iy iq - 6 * M iy ip ^ 2 * M iy iy * P ip iy * P iq iy) / 12 + ci ν * rs ν l (-3) ^ 2 *
    rs ν l 1 * (2 * C ip ip * C iy ip * M ip iy * M iy ip * P iq iy + 2 * C ip iq * C iy ip *
    M iq iy * M iy ip * P iq iy + 2 * C ip iy * C iy ip * M ip ip * M iy ip * P iq iy + C ip iy *
    C iy ip * M iq iy * M iy iq * P iq ip + 2 * C iq ip * C iy ip * M ip iy * M iy iq * P iq iy +
    2 * C iq ip * C iy ip * M iq iy * M iy iq * P ip iy + 2 * C iq iy * C iy ip * M iq iy *
    M iy iq * P iq iq + 2 * C iy ip * C iy iq * M iq iq * M iq iy * P iq iy + C iy ip ^ 2 *
    M ip iq * M iq iy * P iq iy + 2 * M ip ip * M iq iy * M iy iq * P iq iy * P iy ip + 2 *
    M ip iy * M iq ip * M iy ip * P iq iy * P iy iq + 2 * M iq ip * M iq iy * M iy iq * P ip iy *
    P iy ip - 2 * C iq ip * C iy iq * M iq iy * M iy iq * P iq iy - 2 * C iq iy * C iy ip *
    M iq iq * M iy iq * P iq iy - 2 * C iy ip * C iy iy * M ip iy * M iy ip * P iq iy - 2 *
    M iq iy * M iy ip * M iy iq * P ip ip * P iq iy - M iq iy * M iy iq ^ 2 * P iq ip *
    P iq iy) / 4 + ci ν * rs ν l (-3) ^ 2 * rs ν l 3 * (M ip ip * M ip iy * M iy ip * P iq iy *
    P iy ip - M iq iq * M iq iy * M iy iq * P iq iy * P iy ip) / 2 + ci ν * rs ν l (-3) ^ 3 * (6 *
    C ip ip * C iq ip * M iq iq * M iy iq * P iq iy + 12 * C ip ip * C iy iy * M ip ip * M iy ip *
    P iq iy + 12 * C ip iq * C iy iy * M iq ip * M iy ip * P iq iy + 6 * C ip iy * C iy ip *
    M iq ip * M iy iq * P iq iy + 6 * C ip iy * C iy iy * M iq ip * M iy iq * P iq ip + 6 *
    C iq ip * C iq iq * M iq iq * M iy iq * P iq iy + 12 * C iq ip * C iy iy * M ip ip * M iy iq *
    P iq iy + 12 * C iq ip * C iy iy * M iq ip * M iy iq * P ip iy + 12 * C iq iy * C iy iq *
    M iq ip * M iy iq * P iq iy + 12 * C iq iy * C iy iy * M iq ip * M iy iq * P iq iq + 6 *
    C iy ip * C iy iy * M ip iq * M iq ip * P iq iy + 12 * C iy iq * C iy iy * M iq ip * M iq iq *
    P iq iy + 6 * M ip ip * M iy ip * M iy iq * P iq iy ^ 2 + 4 * M ip iy * M iq ip * M iy iq *
    P iq iy * P iy ip + 6 * M iq ip * M iq iy * M iy iq * P iq iy * P iy iq + 12 * M iq ip *
    M iy ip * M iy iq * P ip iy * P iq iy - 6 * C ip ip * C ip iq * M iq ip * M iy ip * P iq iy -
    3 * C ip ip * C ip iy * M iq ip * M iy iq * P iq ip - 6 * C ip ip * C iq ip * M ip ip *
    M iy iq * P iq iy - 6 * C ip ip * C iq ip * M iq ip * M iy iq * P ip iy - 6 * C ip ip *
    C iq iy * M iq ip * M iy iq * P iq iq - 3 * C ip ip * C iy ip * M ip iq * M iq ip * P iq iy -
    6 * C ip ip * C iy iq * M iq ip * M iq iq * P iq iy - 6 * C ip ip ^ 2 * M ip ip * M iy ip *
    P iq iy - 6 * C ip iq * C iq iq * M iq ip * M iy ip * P iq iy - 3 * C ip iy * C iq iq *
    M iq ip * M iy iq * P iq ip - 6 * C iq ip * C iq iq * M ip ip * M iy iq * P iq iy - 6 *
    C iq ip * C iq iq * M iq ip * M iy iq * P ip iy - 12 * C iq ip * C iy iy * M iq iq * M iy iq *
    P iq iy - 6 * C iq iq * C iq iy * M iq ip * M iy iq * P iq iq - 3 * C iq iq * C iy ip *
    M ip iq * M iq ip * P iq iy - 6 * C iq iq * C iy iq * M iq ip * M iq iq * P iq iy - 6 *
    C iy iy ^ 2 * M ip ip * M iy ip * P iq iy - 6 * M ip ip * M iq ip * M iy ip * P ip iq *
    P iq iy) / 12 - ci ν * rs ν l (-5) * rs ν l (-3) * rs ν l (-1) * (M ip iy * M iy ip ^ 2 *
    P iq iy * P iy iy + 2 * M iq iy * M iy ip * M iy iq * P iq iy * P iy iy + M iy ip *
    M iy iy ^ 2 * P ip iy * P iq ip + 2 * M iy ip * M iy iy ^ 2 * P iq iq * P iq iy) / 4 + ci ν *
    rs ν l (-5) * rs ν l (-3) ^ 2 * (M ip iq * M iq ip * M iy ip * P iq iy * P iy iy + 2 * M iq ip *
    M iq iq * M iy iq * P iq iy * P iy iy + M iq ip * M iy iq * M iy iy * P ip iy * P iq ip + 2 *
    M iq ip * M iy iq * M iy iy * P iq iq * P iq iy - 2 * M ip ip * M iy ip * M iy iy * P iq iy *
    P iy iy) / 4 + ci ν * rs ν l (-5) ^ 2 * rs ν l (-3) * (M ip iq * M iq ip * M iy ip * P iq iy *
    P iy iy + 2 * M iq ip * M iq iq * M iy iq * P iq iy * P iy iy + M iq ip * M iy iq * M iy iy *
    P ip iy * P iq ip + 2 * M iq ip * M iy iq * M iy iy * P iq iq * P iq iy) / 4 + ci ν * rs ν l 1 *
    rs ν l 3 * rs ν l 5 * (2 * M ip iy * M iq iy * M iy ip * P iy ip * P iy iy + 2 * M iq iy *
    M iy iy ^ 2 * P ip ip * P iy ip + M iq iy * M iy iy ^ 2 * P iq ip * P iy iq + M iq iy ^ 2 *
    M iy iq * P iy ip * P iy iy) / 4 + ci ν * rs ν l 1 * rs ν l 3 ^ 2 * (6 * C ip ip * C iq ip *
    M ip iy * M iy iy * P iy ip + 6 * C ip iy * C iy ip * M iq iy * M iy iy * P iy ip + 6 *
    C ip iy * C iy iy * M iq iy * M iy ip * P iy ip + 6 * C iq ip * C iy iy * M iq iy * M iy iy *
    P iy iq + 3 * C iq iy * C iy iq * M iq iy * M iy iy * P iy ip + 6 * C iq iy * C iy iy *
    M iq iq * M iy iy * P iy ip + 3 * C iq iy * C iy iy * M iq iy * M iy iq * P iy ip + 6 *
    C iy ip * C iy iy * M iq iq * M iq iy * P iy iy + 6 * C iy ip * C iy iy * M iq iy * M iy iy *
    P ip ip + 3 * C iy iq * C iy iy * M iq iy * M iy iy * P iq ip + 6 * C iy iq * C iy iy *
    M iq iy ^ 2 * P iy ip + 6 * M iq iq * M iq iy * M iy iy * P iy ip * P iy iy + 3 * M iq iy *
    M iy ip * M iy iy * P ip iy * P iy ip + 2 * M iq iy * M iy iq * M iy iy * P iq iy * P iy ip +
    6 * M iq iy ^ 2 * M iy iy * P iy ip * P iy iq - 6 * C ip ip * C ip iy * M iq iy * M iy ip *
    P iy ip - 6 * C ip ip * C iq ip * M iq iy * M iy iy * P iy iq - 6 * C ip ip * C iq iy *
    M iq iq * M iy iy * P iy ip - 3 * C ip ip * C iq iy * M iq iy * M iy iq * P iy ip - 6 *
    C ip ip * C iy ip * M iq iq * M iq iy * P iy iy - 6 * C ip ip * C iy ip * M iq iy * M iy iy *
    P ip ip - 3 * C ip ip * C iy iq * M iq iy * M iy iy * P iq ip - 6 * C ip ip * C iy iq *
    M iq iy ^ 2 * P iy ip - 6 * C ip iq * C iq ip * M iq iy * M iy iy * P iy ip - 6 * C ip iy *
    C iy ip * M iq iq * M iq iy * P iy ip - 6 * C iq ip * C iy iy * M ip iy * M iy iy * P iy ip -
    3 * M ip iq * M iq iy * M iy iy * P iq ip * P iy ip - 6 * M iq ip * M iq iq * M iq iy *
    P iy iq * P iy iy - 6 * M iq ip * M iq iy * M iy iy * P iq iq * P iy iq) / 12 + ci ν *
    rs ν l 1 ^ 2 * rs ν l 3 * (2 * C ip ip * C iq ip * M ip iy * M iy iy * P iy ip + 2 * C ip iy *
    C iy ip * M iq iy * M iy ip * P iy iy + 2 * C ip iy * C iy iy * M iq iy * M iy ip * P iy ip +
    2 * C iq ip * C iy ip * M ip iy ^ 2 * P iy ip + 2 * C iq ip * C iy iq * M iq iy * M iy iy *
    P iy iy + 2 * C iq ip * C iy iy * M iq iy * M iy iy * P iy iq + 2 * C iq iy * C iy ip *
    M iq iq * M iy iy * P iy iy + C iq iy * C iy ip * M iq iy * M iy iq * P iy iy + 2 * C iq iy *
    C iy ip * M iq iy * M iy iy * P iy iq + 2 * C iq iy * C iy iq * M iq iy * M iy iy * P iy ip +
    2 * C iq iy * C iy iy * M iq iq * M iy iy * P iy ip + C iq iy * C iy iy * M iq iy * M iy iq *
    P iy ip + C iy ip * C iy iq * M iq iy * M iy iy * P iq iy + 2 * C iy ip * C iy iq *
    M iq iy ^ 2 * P iy iy + 2 * C iy ip * C iy iy * M iq iq * M iq iy * P iy iy + 2 * C iy ip *
    C iy iy * M iq iy * M iy iy * P ip ip + 2 * C iy ip ^ 2 * M iq iy * M iy iy * P ip iy +
    C iy iq * C iy iy * M iq iy * M iy iy * P iq ip + 2 * C iy iq * C iy iy * M iq iy ^ 2 *
    P iy ip + 2 * M ip ip * M ip iy * M iq iy * P iy ip ^ 2 + 2 * M iq iy * M iy ip * M iy iy *
    P ip ip * P iy iy + 2 * M iq iy * M iy ip * M iy iy * P ip iy * P iy ip + M iq iy * M iy iq *
    M iy iy * P iq ip * P iy iy + M iq iy * M iy iq * M iy iy * P iq iy * P iy ip - 2 * C ip ip *
    C ip iy * M iq iy * M iy ip * P iy ip - 2 * C ip ip * C iq ip * M iq iy * M iy iy * P iy iq -
    2 * C ip ip * C iq iy * M iq iq * M iy iy * P iy ip - C ip ip * C iq iy * M iq iy * M iy iq *
    P iy ip - 2 * C ip ip * C iy ip * M iq iq * M iq iy * P iy iy - 2 * C ip ip * C iy ip *
    M iq iy * M iy iy * P ip ip - C ip ip * C iy iq * M iq iy * M iy iy * P iq ip - 2 * C ip ip *
    C iy iq * M iq iy ^ 2 * P iy ip - 2 * C ip iq * C iq ip * M iq iy * M iy iy * P iy ip - 2 *
    C ip iq * C iy ip * M iq iy ^ 2 * P iy ip - 2 * C ip iy * C iy ip * M ip ip * M iq iy *
    P iy ip - 2 * C iq ip * C iy ip * M ip iy * M iq iy * P iy iq - 2 * C iq ip * C iy ip *
    M ip iy * M iy iy * P iy iy - 2 * C iq ip * C iy iq * M ip iy * M iq iy * P iy ip - 2 *
    C iq ip * C iy iy * M ip iy * M iy iy * P iy ip - C iq iy * C iy ip * M ip iq * M iq iy *
    P iy ip - 2 * C iq iy * C iy ip * M ip iy * M iq iq * P iy ip - C iy ip * C iy iq * M ip iy *
    M iq iy * P iq ip - 2 * C iy ip ^ 2 * M ip iy * M iq iy * P ip ip - 2 * M ip ip * M iq iy *
    M iy iy * P iy ip * P iy iy - M ip iq * M iq iy * M iy iy * P iq ip * P iy ip - 2 * M ip iy *
    M iq iy * M iy ip * P ip ip * P iy ip - M ip iy * M iq iy * M iy iq * P iq ip * P iy ip - 2 *
    M ip iy * M iq iy * M iy iy * P iy ip ^ 2 - 2 * M iq ip * M iq iq * M iq iy * P iy iq *
    P iy iy - 2 * M iq ip * M iq iy * M iy iy * P iq iq * P iy iq - 2 * M iq iq * M iq iy ^ 2 *
    P iy ip * P iy iq) / 4 + ci ν * rs ν l 1 ^ 3 * (4 * C ip ip * C ip iq * C iq ip * C iy ip *
    M iq iy + 4 * C ip ip * C iq ip * C iy ip * C iy iy * M ip iy + 2 * C ip ip * C iq ip *
    M iq iq * M iq iy * P iy iq + 2 * C ip ip * C iq iy * M iq ip * M iq iq * P iy iq + 2 *
    C ip ip * C iy ip * M ip iq * M iq iy * P iq ip + 4 * C ip ip * C iy ip * M ip iy * M iq iy *
    P iy ip + 2 * C ip ip * C iy iq * M iq ip * M iq iy * P iq iq + 4 * C ip ip * C iy iy *
    M ip ip * M iq iy * P iy ip + 2 * C ip ip ^ 2 * C iq ip * C iy iq * M iq iy + 2 * C ip ip ^ 2 *
    C iq iy * C iy ip * M iq iq + 2 * C ip ip ^ 2 * M iq iy * M iy ip * P ip ip + C ip ip ^ 2 *
    M iq iy * M iy iq * P iq ip + 2 * C ip iq * C iy ip * M iq ip * M iq iy * P iq iq + 2 *
    C ip iq * C iy ip * M iq iy ^ 2 * P iy ip + 4 * C ip iq * C iy iy * M iq ip * M iq iy *
    P iy ip + 2 * C ip iy * C iq ip * C iy ip ^ 2 * M ip iy + 4 * C ip iy * C iy ip * M ip ip *
    M iq iy * P iy ip + 2 * C iq ip * C iq iq * M iq iq * M iq iy * P iy iq + 4 * C iq ip *
    C iy ip * M ip iy * M iq iy * P iy iq + 2 * C iq ip * C iy ip * M iq iq * M iq iy * P ip iq +
    2 * C iq ip * C iy iq * C iy iy ^ 2 * M iq iy + 2 * C iq ip * C iy iq * M iq ip * M iq iy *
    P ip iq + 4 * C iq ip * C iy iy * M ip ip * M iq iy * P iy iq + 4 * C iq ip * C iy iy *
    M ip iy * M iq ip * P iy iq + 2 * C iq iq * C iq iy * M iq ip * M iq iq * P iy iq + 2 *
    C iq iq * C iy iq * M iq ip * M iq iy * P iq iq + 4 * C iq iy * C iy ip * C iy iq * C iy iy *
    M iq iy + 2 * C iq iy * C iy ip * C iy iy ^ 2 * M iq iq + 2 * C iq iy * C iy ip * M iq ip *
    M iq iq * P ip iq + 4 * C iy ip * C iy iy * M iq iy * M iy ip * P ip iy + 2 * C iy ip *
    C iy iy * M iq iy * M iy iq * P iq iy + 2 * C iy ip ^ 2 * M ip iy * M iq iy * P ip ip + 2 *
    C iy iy ^ 2 * M iq iy * M iy ip * P ip ip + C iy iy ^ 2 * M iq iy * M iy iq * P iq ip + 2 *
    M ip ip * M iq iy ^ 2 * P iy ip * P iy iq + 4 * M ip iy * M iq ip * M iq iy * P iy ip *
    P iy iq + 2 * M iq ip * M iq iy * M iy ip * P ip ip * P ip iq + M iq ip * M iq iy * M iy iq *
    P ip iq * P iq ip - 2 * C ip ip * C ip iq * M iq ip * M iq iy * P iy ip - 4 * C ip ip *
    C iq ip * C iy iq * C iy iy * M iq iy - 2 * C ip ip * C iq ip * M ip ip * M iq iy * P iy iq -
    2 * C ip ip * C iq ip * M ip iy * M iq ip * P iy iq - 4 * C ip ip * C iq iy * C iy ip *
    C iy iq * M iq iy - 4 * C ip ip * C iq iy * C iy ip * C iy iy * M iq iq - 4 * C ip ip *
    C iy ip * M iq iy * M iy ip * P ip iy - 2 * C ip ip * C iy ip * M iq iy * M iy iq * P iq iy -
    4 * C ip ip * C iy iy * M iq iy * M iy ip * P ip ip - 2 * C ip ip * C iy iy * M iq iy *
    M iy iq * P iq ip - 2 * C ip ip ^ 2 * C iq ip * C iy ip * M ip iy - 2 * C ip ip ^ 2 * M ip ip *
    M iq iy * P iy ip - 4 * C ip iq * C iq ip * C iy ip * C iy iy * M iq iy - 2 * C ip iq *
    C iq iq * M iq ip * M iq iy * P iy ip - 2 * C ip iq * C iq iy * C iy ip ^ 2 * M iq iy - 2 *
    C ip iq * C iy ip * M iq ip * M iq iy * P ip ip - 4 * C ip iy * C iq ip * C iy ip * C iy iq *
    M iq iy - 2 * C ip iy * C iq iy * C iy ip ^ 2 * M iq iq - 4 * C ip iy * C iy ip * M iq iy *
    M iy ip * P ip ip - 2 * C ip iy * C iy ip * M iq iy * M iy iq * P iq ip - 2 * C iq ip *
    C iq iq * M ip ip * M iq iy * P iy iq - 2 * C iq ip * C iq iq * M ip iy * M iq ip * P iy iq -
    2 * C iq ip * C iy ip * C iy iy ^ 2 * M ip iy - 2 * C iq ip * C iy ip * M ip ip * M iq iy *
    P ip iq - 2 * C iq ip * C iy ip * M ip iy * M iq ip * P ip iq - 2 * C iq ip * C iy iq *
    M iq iy ^ 2 * P iy iq - 4 * C iq ip * C iy iy * M iq iq * M iq iy * P iy iq - 4 * C iq iy *
    C iy ip * M iq iq * M iq iy * P iy iq - 4 * C iq iy * C iy iq * M iq ip * M iq iy * P iy iq -
    4 * C iq iy * C iy iy * M iq ip * M iq iq * P iy iq - 2 * C iy ip * C iy iq * M iq iy ^ 2 *
    P iq iq - 2 * C iy ip * C iy iy * M ip iq * M iq iy * P iq ip - 4 * C iy ip * C iy iy *
    M ip iy * M iq iy * P iy ip - 2 * C iy ip ^ 2 * M ip ip * M iq iy * P ip iy - C iy ip ^ 2 *
    M ip iq * M iq iy * P iq iy - 4 * C iy iq * C iy iy * M iq ip * M iq iy * P iq iq - 2 *
    C iy iy ^ 2 * M ip ip * M iq iy * P iy ip - 2 * M ip ip * M iq ip * M iq iy * P ip iq *
    P iy ip - 4 * M iq ip * M iq iy * M iy ip * P ip iy * P iy iq - 2 * M iq ip * M iq iy *
    M iy iq * P iq iy * P iy iq - 2 * M iq iy ^ 2 * M iy ip * P ip ip * P iy iq - M iq iy ^ 2 *
    M iy iq * P iq ip * P iy iq) / 4 + ci ν * rs ν l 3 ^ 2 * rs ν l 5 * M iq iq * M iq iy *
    M iy iy * P iy ip * P iy iy / 2 + ci ν * rs ν l 3 ^ 3 * (C ip ip ^ 2 * M iq iq * M iq iy *
    P iy ip + C iy iy ^ 2 * M iq iq * M iq iy * P iy ip + M iq ip * M iq iq * M iq iy * P ip iq *
    P iy ip - 2 * C ip ip * C iy iy * M iq iq * M iq iy * P iy ip - M ip iy * M iq iq * M iq iy *
    P iy ip ^ 2) / 2 + ci ν ^ 2 * rs ν l (-1) * rs ν l 1 * (2 * C ip iq * C iq iy * M iy ip *
    M iy iy * P iq ip + 2 * C ip iq * C iy ip * M iq iy * M iy iy * P iq ip + 4 * C ip iy *
    C iq ip * C iy ip ^ 2 * M ip iy + 4 * C ip iy * C iq ip * M ip ip * M iy iy * P iy ip + 4 *
    C ip iy * C iq ip * M ip iy * M iy ip * P iy ip + 4 * C ip iy * C iy ip * M ip ip * M iq iy *
    P iy ip + 2 * C ip iy * C iy ip * M ip ip * M iy iy * P iq ip + 4 * C ip iy * C iy ip *
    M iq ip * M iy iy * P iq iq + 4 * C iq ip * C iq iq * C iq iy * C iy iq * M iy iy + 4 *
    C iq ip * C iq iq * M iq iy * M iy iq * P iy iy + 4 * C iq ip * C iq iy * M iq iq * M iy iq *
    P iy iy + 4 * C iq ip * C iq iy * M iy ip * M iy iy * P ip iq + 2 * C iq ip * C iq iy *
    M iy iq * M iy iy * P ip ip + 2 * C iq ip * C iq iy * M iy iq * M iy iy * P iq iq + 4 *
    C iq ip * C iq iy ^ 2 * C iy iq * M iy iq + 4 * C iq ip * C iy ip * M ip ip * M ip iy *
    P iy iy + 2 * C iq ip * C iy ip * M ip iy * M iy iy * P ip ip + 2 * C iq ip * C iy ip *
    M ip iy * M iy iy * P iq iq + 4 * C iq ip * C iy ip * M iq iy * M iy iy * P ip iq + 4 *
    C iq ip * C iy iq * M iq iq * M iy iy * P iq iy + 4 * C iq ip * C iy iq * M iq iy * M iy iq *
    P iq iy + 4 * C iq iq * C iq iy * M iq iq * M iy ip * P iy iy + C iq iq * C iq iy * M iy iq *
    M iy iy * P iq ip + 4 * C iq iq * C iq iy ^ 2 * C iy ip * M iy iq + 4 * C iq iq * C iy ip *
    M iq iq * M iy iy * P iq iy + 4 * C iq iq * C iy ip * M iq iy * M iy iy * P iq iq + 4 *
    C iq iq * C iy iq * M iq iy * M iy ip * P iq iy + 6 * C iq iy * C iy ip * M ip ip * M ip iy *
    P iy ip + 4 * C iq iy * C iy ip * M iq ip * M iy iq * P ip iy + 6 * C iq iy * C iy ip *
    M iq iq * M iy iq * P iq iy + 4 * C iq iy * C iy iq * M iq ip * M iy iy * P ip ip + 4 *
    C iq iy * C iy iq * M iq iq * M iy ip * P iq iy + 2 * C iq iy * C iy iq * M iq iq * M iy iy *
    P iq ip + 4 * C iq iy ^ 2 * M iy ip * M iy iq * P ip ip + 2 * C iq iy ^ 2 * M iy iq ^ 2 *
    P iq ip + 4 * C iy ip ^ 2 * M ip iy * M iq iy * P iq iq + 2 * C iy ip ^ 2 * M ip iy ^ 2 *
    P iq ip + 2 * M ip ip * M ip iy * M iy ip * P iq ip * P iy iy + 2 * M ip ip * M ip iy *
    M iy iy * P iq ip * P iy ip + 4 * M ip ip * M iq ip * M iq iy * P iy iq * P iy iy + 4 *
    M ip ip * M iq iy * M iy iy * P iq iq * P iy ip + 2 * M ip ip ^ 2 * M iq iy * P iy ip *
    P iy iy + 4 * M ip iy * M iq ip * M iy ip * P iq iq * P iy iy + 2 * M ip iy * M iq iy *
    M iy ip * P ip ip * P iy ip + 4 * M iq ip * M iq iq * M iy ip * P ip iy * P iy iy + 4 *
    M iq ip * M iq iy * M iy iq * P ip ip * P iy iy + 2 * M iq iq * M iq iy * M iy iq * P iq ip *
    P iy iy + 4 * M iq iq * M iy ip * M iy iy * P ip ip * P iq iy + 2 * M iq iq * M iy iq *
    M iy iy * P iq ip * P iq iy + 2 * M iq iq ^ 2 * M iy ip * P iq iy * P iy iy + 2 * M iq iy *
    M iy ip * M iy iq * P iq iq * P iq iy + 4 * M iq iy * M iy ip ^ 2 * P ip iq * P iq iy + 4 *
    M iq iy ^ 2 * M iy ip * P ip iq * P iy ip - 4 * C ip ip * C iq ip * C iq iy * C iy iq *
    M iy iy - 4 * C ip ip * C iq ip * M iq iy * M iy iq * P iy iy - 4 * C ip ip * C iq iy *
    M iq iq * M iy ip * P iy iy - C ip ip * C iq iy * M iy iq * M iy iy * P iq ip - 4 * C ip ip *
    C iq iy ^ 2 * C iy ip * M iy iq - 4 * C ip ip * C iy ip * M iq iq * M iy iy * P iq iy - 4 *
    C ip ip * C iy ip * M iq iy * M iy iy * P iq iq - 4 * C ip ip * C iy iq * M iq iy * M iy ip *
    P iq iy - 4 * C ip iq * C iq ip * C iq iy * C iy ip * M iy iy - 4 * C ip iq * C iq ip *
    M iq iy * M iy ip * P iy iy - 4 * C ip iq * C iq iy * C iy ip ^ 2 * M iq iy - 4 * C ip iq *
    C iq iy * M iq ip * M iy iy * P iy ip - 4 * C ip iq * C iq iy * M iq iy * M iy ip * P iy ip -
    4 * C ip iq * C iy ip * M iq ip * M iq iy * P iy iy - 8 * C ip iy * C iq ip * C iq iy *
    C iy ip * M iy iq - 4 * C ip iy * C iq ip * C iy ip * C iy iq * M iq iy - 4 * C ip iy *
    C iq ip * M ip ip * M iy ip * P iy iy - 4 * C ip iy * C iq ip * M iq ip * M iy iy * P iy iq -
    4 * C ip iy * C iq ip * M iq iq * M iy ip * P iy iy - 4 * C ip iy * C iq ip * M iq iy *
    M iy iq * P iy ip - 4 * C ip iy * C iq ip * M iy ip * M iy iy * P ip ip - 2 * C ip iy *
    C iq ip * M iy iq * M iy iy * P iq ip - 4 * C ip iy * C iq ip ^ 2 * C iy iq * M iy iy - 4 *
    C ip iy * C iq iy * C iy ip ^ 2 * M ip ip - 4 * C ip iy * C iq iy * M iq iq * M iy ip *
    P iy ip - C ip iy * C iy ip * M ip iy * M iy ip * P iq ip - 4 * C ip iy * C iy ip * M iq iq *
    M iy ip * P iq iy - 4 * C ip iy * C iy ip * M iq iq * M iy iy * P iq ip - 4 * C ip iy *
    C iy ip * M iq iy * M iy ip * P iq iq - 4 * C ip iy * C iy iq * M iq ip * M iq iy * P iy ip -
    4 * C ip iy * C iy iq * M iq iy * M iy ip * P iq ip - 4 * C ip iy ^ 2 * C iq ip * C iy ip *
    M iy ip - 4 * C iq ip * C iq iy * C iy ip * C iy iq * M ip iy - 4 * C iq ip * C iq iy *
    M ip iq * M iy ip * P iy iy - 4 * C iq ip * C iq iy * M ip iq * M iy iy * P iy ip - 4 *
    C iq ip * C iq iy * M ip iy * M iy ip * P iy iq - 4 * C iq ip * C iy ip * M ip ip * M iy iy *
    P ip iy - 4 * C iq ip * C iy ip * M ip iq * M iq iy * P iy iy - 4 * C iq ip * C iy ip *
    M ip iq * M iy iy * P iq iy - 4 * C iq ip * C iy ip * M ip iy * M iy ip * P ip iy - 4 *
    C iq ip * C iy ip * M iq iq * M iy iy * P ip iy - 4 * C iq ip * C iy iq * M ip iy * M iq ip *
    P iy iy - 4 * C iq ip * C iy iq * M ip iy * M iy ip * P iq iy - 2 * C iq ip * C iy iq *
    M ip iy * M iy iy * P iq ip - 4 * C iq ip * C iy iq * M iq iy * M iy ip * P ip iy - 4 *
    C iq ip * C iy iq * M iq iy * M iy iy * P iq iq - 4 * C iq ip ^ 2 * M ip iy * M iy iq *
    P iy iy - 4 * C iq iy * C iy ip * M ip ip * M iq iq * P iy iy - C iq iy * C iy ip * M ip iq *
    M iq iy * P iy ip - C iq iy * C iy ip * M ip iq * M iy iy * P iq ip - 4 * C iq iy * C iy ip *
    M ip iy * M iy ip * P ip ip - 8 * C iq iy * C iy ip * M ip iy * M iy iq * P iq ip - 4 *
    C iq iy * C iy ip * M iq iq * M iq iy * P iy iq - 4 * C iq iy * C iy ip * M iq iq * M iy ip *
    P ip iy - 8 * C iq iy * C iy ip * M iq iq * M iy iy * P iq iq - 8 * C iq iy * C iy ip *
    M iq iy * M iy iq * P iq iq - 4 * C iq iy * C iy iq * M ip ip * M iy iy * P iq ip - 4 *
    C iq iy * C iy iq * M iq ip * M iq iq * P iy iy - 4 * C iq iy * C iy iq * M iq ip * M iy iy *
    P iq iq - 4 * C iq iy * C iy iq * M iq iy * M iy ip * P iq iq - 4 * C iq iy ^ 2 * C iy ip ^ 2 *
    M ip iq - 4 * C iq iy ^ 2 * M ip ip * M iy iq * P iy ip - 4 * C iq iy ^ 2 * M iq ip * M iy iq *
    P iy iq - 4 * C iq iy ^ 2 * M iq iq * M iy ip * P iy iq - 4 * C iy ip * C iy iq * M ip ip *
    M iq iy * P iq iy - C iy ip * C iy iq * M ip iy * M iq iy * P iq ip - 4 * C iy ip * C iy iq *
    M iq iq * M iq iy * P iq iy - 4 * C iy ip * C iy iq * M iq iy ^ 2 * P iq iq - 4 * C iy ip ^ 2 *
    M ip iy * M iq iq * P iq iy - 4 * C iy iq ^ 2 * M iq ip * M iq iy * P iq iy - 4 * M ip ip *
    M iq iq * M iy iy * P iq iy * P iy ip - 4 * M ip ip * M iq iy * M iy ip * P ip iy * P iy ip -
    4 * M ip ip * M iq iy * M iy iq * P iq ip * P iy iy - M ip iq * M iq ip * M iq iy * P iy ip *
    P iy iy - M ip iq * M iq iy * M iy ip * P iq ip * P iy iy - 4 * M ip iq * M iq iy * M iy ip *
    P iq iy * P iy ip - M ip iy * M iq ip * M iy iy * P iq ip * P iy iq - 4 * M ip iy * M iq iq *
    M iy ip * P iq ip * P iy iy - 2 * M ip iy * M iy ip * M iy iy * P ip ip * P iq ip - M ip iy *
    M iy iq * M iy iy * P iq ip ^ 2 - 4 * M iq ip * M iq iq * M iq iy * P iy iq * P iy iy - 4 *
    M iq ip * M iq iq * M iy iy * P iq iy * P iy iq - 4 * M iq ip * M iq iy * M iy iq * P iq iq *
    P iy iy - 4 * M iq ip * M iq iy * M iy iy * P iq iq * P iy iq - 8 * M iq iq * M iq iy *
    M iy ip * P iq iq * P iy iy - M iq iy * M iy ip * M iy iq * P ip iy * P iq ip - 4 * M iq iy *
    M iy ip * M iy iy * P ip ip * P iq iq - 4 * M iq iy * M iy ip ^ 2 * P ip ip * P ip iy - 2 *
    M iq iy * M iy iq * M iy iy * P iq ip * P iq iq) / 16 + ci ν ^ 2 * rs ν l (-1) * rs ν l 3 * (4 *
    C ip iy * C iq iy * M iq ip * M iy iq * P iy ip + 4 * C iq ip * C iq iy * M iq iy * M iy iq *
    P iy iq + 4 * C iq iq * C iq iy * M iq iy * M iy iq * P iy ip + 4 * C iq iy * C iy ip *
    M iq iy * M iy iq * P ip ip + 2 * C iq iy * C iy iq * M iq iy * M iy iq * P iq ip + 2 *
    C iq iy ^ 2 * M iq iq * M iy iq * P iy ip + 4 * M iq iq * M iq iy * M iy ip * P iq iy *
    P iy iq + 4 * M iq iq * M iq iy * M iy iq * P iq iy * P iy ip - 4 * C ip ip * C iq iy *
    M iq iy * M iy iq * P iy ip - 4 * C ip iy * C iq ip * M ip iy * M iy ip * P iy ip - 4 *
    C ip iy * C iq ip * M iq iy * M iy iq * P iy ip - 4 * C iq ip * C iq iy * M ip iy * M iy iq *
    P iy ip - 4 * C iq iy * C iy ip * M ip ip * M ip iy * P iy ip - 4 * C iq iy * C iy ip *
    M ip iq * M iq iy * P iy ip - 4 * M ip iy * M iq iq * M iy ip * P iq iy * P iy ip - 4 *
    M ip iy * M iq iy * M iy ip * P iq iq * P iy ip - 2 * M ip iy * M iq iy * M iy iq * P iq ip *
    P iy ip - M ip iy ^ 2 * M iy ip * P iq ip * P iy ip - 4 * M iq iq * M iq iy * M iy ip *
    P ip iy * P iy ip - 4 * M iq iy ^ 2 * M iy iq * P iq iq * P iy ip) / 16 + ci ν ^ 2 *
    rs ν l (-1) ^ 2 * (8 * C ip ip * C ip iq * C iq ip * C iq iy * M iy ip + 4 * C ip ip * C ip iy *
    C iq ip ^ 2 * M iy iq + 4 * C ip ip * C ip iy * M iq iq * M iy ip * P iq ip + 4 * C ip ip *
    C iq ip * C iq iy * C iy ip * M ip iq + 4 * C ip ip * C iq ip * C iq iy * C iy iq * M iq iq +
    4 * C ip ip * C iq ip * M ip ip * M iy ip * P ip iy + 4 * C ip ip * C iq ip * M ip iq *
    M iy ip * P iq iy + 2 * C ip ip * C iq ip * M ip iy * M iy iq * P iq ip + 4 * C ip ip *
    C iq ip * M iq iq * M iy ip * P ip iy + 4 * C ip ip * C iq ip * M iq iy * M iy iq * P iq iq +
    4 * C ip ip * C iq iy * M ip ip * M iy iq * P iq ip + 2 * C ip ip * C iq iy * M ip iq *
    M iy ip * P iq ip + 4 * C ip ip * C iq iy * M iq ip * M iq iq * P iy iq + 4 * C ip ip *
    C iq iy * M iq ip * M iy iq * P iq iq + 8 * C ip ip * C iq iy * M iq iq * M iy ip * P iq iq +
    4 * C ip ip * C iy ip * M ip ip * M iq iq * P iq iy + 4 * C ip ip * C iy iq * M iq ip *
    M iq iq * P iq iy + 4 * C ip ip * C iy iq * M iq ip * M iq iy * P iq iq + 4 * C ip ip ^ 2 *
    C iq ip * C iq iy * M iy iq + 4 * C ip ip ^ 2 * M iq iq * M iy ip * P iq iy + 4 * C ip ip ^ 2 *
    M iq iy * M iy ip * P iq iq + 4 * C ip iq * C ip iy * C iq ip ^ 2 * M iy ip + 4 * C ip iq *
    C iq ip * C iq iy * C iy ip * M iq iq + 8 * C ip iq * C iq ip * C iq iy * C iy iq * M iq ip +
    2 * C ip iq * C iq ip * M ip iy * M iy ip * P iq ip + 4 * C ip iq * C iq ip * M iq iy *
    M iy ip * P iq iq + 4 * C ip iq * C iq iq * C iq iy * C iy ip * M iq ip + 2 * C ip iq *
    C iq iy * M ip ip * M iy ip * P iq ip + 4 * C ip iq * C iq iy * M iq ip * M iy ip * P iq iq +
    4 * C ip iq * C iq iy * M iq ip * M iy iq * P iq ip + 2 * C ip iq * C iq iy * M iq iy *
    M iy ip * P iy ip + 4 * C ip iq * C iy ip * M iq ip * M iq iq * P iq iy + 2 * C ip iq *
    C iy iy * M iq iy * M iy ip * P iq ip + 4 * C ip iy * C iq ip * C iq iq * C iy iq * M iq ip +
    4 * C ip iy * C iq ip * C iy ip * C iy iy * M ip ip + 2 * C ip iy * C iq ip * M ip iq *
    M iy ip * P iq ip + 2 * C ip iy * C iq ip * M ip iy * M iy ip * P iy ip + 4 * C ip iy *
    C iq ip * M iq ip * M iy ip * P ip iq + 4 * C ip iy * C iq ip * M iq ip * M iy iq * P iq iq +
    4 * C ip iy * C iq ip * M iq iy * M iy ip * P iy iq + 4 * C ip iy * C iq ip ^ 2 * C iy iq *
    M iq iq + 4 * C ip iy * C iq iy * C iy ip ^ 2 * M ip ip + 2 * C ip iy * C iq iy * M ip ip *
    M iy ip * P iy ip + 4 * C ip iy * C iq iy * M iq ip * M iy ip * P iy iq + 2 * C ip iy *
    C iy ip * M ip iy * M iy ip * P iq ip + 4 * C ip iy * C iy ip * M iq iy * M iy ip * P iq iq +
    4 * C ip iy * C iy iq * M iq ip * M iq iq * P iq ip + 2 * C ip iy * C iy iy * M ip ip *
    M iy ip * P iq ip + 4 * C ip iy * C iy iy * M iq ip * M iy ip * P iq iq + 4 * C ip iy ^ 2 *
    C iq ip * C iy ip * M iy ip + 4 * C iq ip * C iq iq * C iq iy * C iy iy * M iy iq + 4 *
    C iq ip * C iq iy * M ip ip * M iy iq * P iq iq + 2 * C iq ip * C iq iy * M ip iq * M iq iq *
    P iy ip + 2 * C iq ip * C iq iy * M ip iq * M iy ip * P ip ip + 2 * C iq ip * C iq iy *
    M ip iy * M iy ip * P iy iq + 4 * C iq ip * C iq iy * M iq ip * M iy iq * P ip iq + 4 *
    C iq ip * C iq iy * M iq iq ^ 2 * P iy iq + 4 * C iq ip * C iq iy * M iy iq ^ 2 * P iq iy + 4 *
    C iq ip * C iy iq * M ip ip * M iq ip * P ip iy + 4 * C iq ip * C iy iq * M ip ip * M iq iq *
    P iq iy + 4 * C iq ip * C iy iq * M ip iq * M iq ip * P iq iy + 2 * C iq ip * C iy iq *
    M ip iy * M iq iq * P iq ip + 4 * C iq ip * C iy iq * M iq ip * M iq iq * P ip iy + 4 *
    C iq ip * C iy iq * M iq iq * M iq iy * P iq iq + 2 * C iq ip * C iy iy * M ip iy * M iy ip *
    P ip ip + 2 * C iq ip * C iy iy * M ip iy * M iy ip * P iq iq + 4 * C iq ip * C iy iy *
    M iq iq * M iy iq * P iq iy + 4 * C iq ip * C iy iy * M iq iy * M iy ip * P ip iq + 4 *
    C iq ip ^ 2 * C iq iy * C iy iq * M ip iq + C iq iq * C iq iy * M ip iq * M iq ip * P iy ip +
    4 * C iq iq * C iq iy * M iq iy * M iy ip * P iy iq + 4 * C iq iq * C iq iy * M iy ip *
    M iy iq * P iq iy + C iq iq * C iy iq * M ip iy * M iq ip * P iq ip + 4 * C iq iq * C iy iy *
    M iq iq * M iy ip * P iq iy + 4 * C iq iq * C iy iy * M iq iy * M iy ip * P iq iq + 2 *
    C iq iy * C iy ip * M ip ip * M ip iq * P iq ip + 2 * C iq iy * C iy ip * M ip ip * M ip iy *
    P iy ip + 4 * C iq iy * C iy ip * M ip ip * M iq ip * P ip iq + 4 * C iq iy * C iy ip *
    M ip ip * M iq iy * P iy iq + 4 * C iq iy * C iy ip * M ip iq * M iq ip * P iq iq + 2 *
    C iq iy * C iy ip * M ip iy * M iy ip * P ip ip + 4 * C iq iy * C iy ip * M iq iy * M iy ip *
    P ip iq + 4 * C iq iy * C iy iq * M ip ip * M iq iq * P iq ip + 2 * C iq iy * C iy iq *
    M ip iq * M iq ip * P iq ip + 16 * C iq iy * C iy iq * M iq ip * M iq iq * P iq iq + 4 *
    C iq iy * C iy iy * M ip ip * M iq ip * P iy iq + 2 * C iq iy * C iy iy * M ip ip ^ 2 *
    P iy ip + 4 * C iq iy * C iy iy * M iq ip * M iy iq * P ip ip + 2 * C iq iy * C iy iy *
    M iq iq * M iy iq * P iq ip + 2 * C iy ip * C iy iy * M ip ip * M ip iy * P iq ip + 4 *
    C iy ip * C iy iy * M ip ip * M iq iy * P iq iq + M ip iq * M ip iy * M iy ip * P iq ip ^ 2 +
    2 * M ip iq * M iq ip * M iq iq * P iq iy * P iy ip + 2 * M ip iq * M iq iy * M iy ip *
    P iq ip * P iq iq + M ip iy * M iq ip * M iy ip * P ip iq * P iq ip + 2 * M ip iy * M iq ip *
    M iy iq * P iq ip * P iq iq + 2 * M ip iy * M iq iy * M iy ip * P iq ip * P iy iq + 2 *
    M ip iy * M iq iy * M iy ip * P iq iq * P iy ip + M ip iy ^ 2 * M iy ip * P iq ip * P iy ip +
    4 * M iq ip * M iq iq * M iy ip * P ip iq * P iq iy + 4 * M iq ip * M iq iq ^ 2 * P iq iy *
    P iy iq + 4 * M iq ip * M iq iy * M iy ip * P ip iq * P iq iq + 4 * M iq ip * M iq iy *
    M iy iq * P iq iq ^ 2 + 4 * M iq iq * M iy ip * M iy iq * P iq iy ^ 2 + 4 * M iq iy ^ 2 *
    M iy ip * P iq iq * P iy iq - 2 * C ip ip * C ip iq * M iq iy * M iy ip * P iq ip - 4 *
    C ip ip * C ip iy * C iq ip * C iy ip * M ip ip - 2 * C ip ip * C ip iy * M ip ip * M iy ip *
    P iq ip - 4 * C ip ip * C ip iy * M iq ip * M iy ip * P iq iq - 4 * C ip ip * C iq ip *
    C iq iq * C iq iy * M iy iq - 4 * C ip ip * C iq ip * C iq iy * C iy iy * M iy iq - 2 *
    C ip ip * C iq ip * M ip iy * M iy ip * P ip ip - 2 * C ip ip * C iq ip * M ip iy * M iy ip *
    P iq iq - 4 * C ip ip * C iq ip * M iq iq * M iy iq * P iq iy - 4 * C ip ip * C iq ip *
    M iq iy * M iy ip * P ip iq - 4 * C ip ip * C iq iq * M iq iq * M iy ip * P iq iy - 4 *
    C ip ip * C iq iq * M iq iy * M iy ip * P iq iq - 4 * C ip ip * C iq iy * M ip ip * M iq ip *
    P iy iq - 2 * C ip ip * C iq iy * M ip ip ^ 2 * P iy ip - 4 * C ip ip * C iq iy * M iq ip *
    M iy iq * P ip ip - 2 * C ip ip * C iq iy * M iq iq * M iy iq * P iq ip - 4 * C ip ip *
    C iq iy * M iq iy * M iy ip * P iy iq - 4 * C ip ip * C iq iy * M iy ip * M iy iq * P iq iy -
    2 * C ip ip * C iy ip * M ip ip * M ip iy * P iq ip - 4 * C ip ip * C iy ip * M ip ip *
    M iq iy * P iq iq - 4 * C ip ip * C iy iy * M iq iq * M iy ip * P iq iy - 4 * C ip ip *
    C iy iy * M iq iy * M iy ip * P iq iq - 4 * C ip iq * C ip iy * C iq ip * C iy ip * M iq ip -
    4 * C ip iq * C iq ip * C iq iq * C iq iy * M iy ip - 4 * C ip iq * C iq ip * C iq iy *
    C iy iy * M iy ip - 4 * C ip iq * C iq ip * M iq iq * M iy ip * P iq iy - 4 * C ip iq *
    C iq ip ^ 2 * C iq iy * M iy iq - 4 * C ip iq * C iq iy * C iy ip * C iy iy * M iq ip - 2 *
    C ip iq * C iq iy * M ip ip * M iq ip * P iy ip - 2 * C ip iq * C iq iy * M iq ip * M iq iq *
    P iy ip - 4 * C ip iq * C iq iy * M iq ip ^ 2 * P iy iq - 2 * C ip iq * C iq iy * M iq iq *
    M iy ip * P iq ip - 4 * C ip iq * C iq iy ^ 2 * C iy ip * M iy ip - 2 * C ip iq * C iy ip *
    M ip iy * M iq ip * P iq ip - 4 * C ip iq * C iy ip * M iq ip * M iq iy * P iq iq - 2 *
    C ip iq * C iy iq * M iq ip * M iq iy * P iq ip - 4 * C ip iy * C iq ip * C iq iy * C iy ip *
    M iy iq - 4 * C ip iy * C iq ip * C iq iy * C iy iq * M iy ip - 4 * C ip iy * C iq ip *
    C iy iq * C iy iy * M iq ip - 2 * C ip iy * C iq ip * M ip iq * M iq ip * P iy ip - 4 *
    C ip iy * C iq ip * M iq ip * M iq iq * P iy iq - 4 * C ip iy * C iq ip * M iy ip * M iy iq *
    P iq iy - 4 * C ip iy * C iq ip * M iy ip ^ 2 * P ip iy - 4 * C ip iy * C iq ip ^ 2 * C iy iq *
    M ip ip - 4 * C ip iy * C iq ip ^ 2 * C iy iy * M iy iq - 4 * C ip iy * C iq iy * C iy ip *
    C iy iq * M iq ip - 4 * C ip iy * C iq iy * M iy ip * M iy iq * P iq ip - 4 * C ip iy *
    C iy ip * M iq iq * M iy ip * P iq iy - 2 * C ip iy * C iy iq * M ip ip * M iq ip * P iq ip -
    4 * C ip iy * C iy iq * M iq ip ^ 2 * P iq iq - 4 * C ip iy * C iy iy * M iq iq * M iy ip *
    P iq ip - 4 * C iq ip * C iq iq * C iq iy * C iy iq * M iq iq - 4 * C iq ip * C iq iy *
    C iy ip * C iy iy * M ip iq - 2 * C iq ip * C iq iy * M ip ip * M ip iq * P iy ip - 4 *
    C iq ip * C iq iy * M ip ip * M iq iq * P iy iq - 4 * C iq ip * C iq iy * M ip ip * M iy ip *
    P ip iq - 2 * C iq ip * C iq iy * M ip iq * M iq ip * P iy iq - 2 * C iq ip * C iq iy *
    M ip iq * M iy ip * P iq iq - 2 * C iq ip * C iq iy * M ip iq * M iy iq * P iq ip - 2 *
    C iq ip * C iq iy * M ip iy * M iy iq * P iy ip - 4 * C iq ip * C iq iy * M iq iq * M iy iq *
    P iq iq - 4 * C iq ip * C iq iy * M iq iy * M iy iq * P iy iq - 4 * C iq ip * C iq iy *
    M iy ip * M iy iq * P ip iy - 2 * C iq ip * C iy iq * M ip ip * M ip iy * P iq ip - 4 *
    C iq ip * C iy iq * M ip ip * M iq iy * P iq iq - 2 * C iq ip * C iy iq * M ip iy * M iq ip *
    P ip ip - 2 * C iq ip * C iy iq * M ip iy * M iq ip * P iq iq - 4 * C iq ip * C iy iq *
    M iq ip * M iq iy * P ip iq - 4 * C iq ip * C iy iq * M iq iq ^ 2 * P iq iy - 4 * C iq ip *
    C iy iy * M ip ip * M iy ip * P ip iy - 4 * C iq ip * C iy iy * M ip iq * M iy ip * P iq iy -
    2 * C iq ip * C iy iy * M ip iy * M iy iq * P iq ip - 4 * C iq ip * C iy iy * M iq iq *
    M iy ip * P ip iy - 4 * C iq ip * C iy iy * M iq iy * M iy iq * P iq iq - C iq iq * C iq iy *
    M ip iq * M iy ip * P iq ip - 4 * C iq iy * C iy ip * M ip ip * M iy ip * P ip iy - 4 *
    C iq iy * C iy ip * M ip ip * M iy iq * P iq iy - 2 * C iq iy * C iy ip * M ip iq * M iq ip *
    P ip ip - 4 * C iq iy * C iy ip * M ip iq * M iy ip * P iq iy - 4 * C iq iy * C iy ip *
    M iq ip * M iq iq * P ip iq - 4 * C iq iy * C iy iq * M ip ip * M iq ip * P iq iq - 2 *
    C iq iy * C iy iq * M ip ip ^ 2 * P iq ip - C iq iy * C iy iq * M ip iy * M iq ip * P iy ip -
    C iq iy * C iy iq * M ip iy * M iy ip * P iq ip - 4 * C iq iy * C iy iq * M iq ip * M iq iq *
    P ip ip - 4 * C iq iy * C iy iq * M iq ip * M iq iy * P iy iq - 4 * C iq iy * C iy iq *
    M iq ip * M iy iq * P iq iy - 4 * C iq iy * C iy iq * M iq iq * M iy ip * P iq iy - 2 *
    C iq iy * C iy iq * M iq iq ^ 2 * P iq ip - 4 * C iq iy * C iy iq * M iq iy * M iy ip *
    P iq iq - 4 * C iq iy * C iy iy * M ip ip * M iy iq * P iq ip - C iq iy * C iy iy * M ip iq *
    M iq ip * P iy ip - C iq iy * C iy iy * M ip iq * M iy ip * P iq ip - 4 * C iq iy * C iy iy *
    M iq ip * M iq iq * P iy iq - 4 * C iq iy * C iy iy * M iq ip * M iy iq * P iq iq - 8 *
    C iq iy * C iy iy * M iq iq * M iy ip * P iq iq - C iq iy ^ 2 * M ip iq * M iy ip * P iy ip -
    4 * C iq iy ^ 2 * M iq iq * M iy ip * P iy iq - 4 * C iq iy ^ 2 * M iy ip * M iy iq * P iq iq -
    4 * C iy ip * C iy iy * M ip ip * M iq iq * P iq iy - C iy iq * C iy iy * M ip iy * M iq ip *
    P iq ip - 4 * C iy iq * C iy iy * M iq ip * M iq iq * P iq iy - 4 * C iy iq * C iy iy *
    M iq ip * M iq iy * P iq iq - M ip iq * M ip iy * M iq ip * P iq ip * P iy ip - 2 * M ip iq *
    M iq ip * M iq iy * P iq iq * P iy ip - 2 * M ip iq * M iq iq * M iy ip * P iq ip * P iq iy -
    2 * M ip iy * M iq ip * M iq iq * P iq ip * P iy iq - 2 * M ip iy * M iq iq * M iy ip *
    P iq iy * P iy ip - 2 * M ip iy * M iy ip * M iy iq * P iq ip * P iq iy - M ip iy *
    M iy ip ^ 2 * P ip iy * P iq ip - 4 * M iq ip * M iq iq * M iq iy * P iq iq * P iy iq - 4 *
    M iq ip * M iq iq * M iy iq * P iq iq * P iq iy - 4 * M iq iq * M iq iy * M iy ip * P iq iy *
    P iy iq - 4 * M iq iq * M iy ip ^ 2 * P ip iy * P iq iy - 4 * M iq iy * M iy ip * M iy iq *
    P iq iq * P iq iy - 4 * M iq iy * M iy ip ^ 2 * P ip iy * P iq iq) / 16 + ci ν ^ 2 *
    rs ν l (-3) * rs ν l (-1) * (6 * C ip iq * C iq iy * M iy ip * M iy iy * P iq ip + 6 * C ip iq *
    C iy ip * M iq iy * M iy ip * P iq iy + 12 * C ip iy * C iq ip * M ip ip * M iy ip * P iy iy +
    6 * C ip iy * C iq ip * M iy ip * M iy iy * P ip ip + 6 * C ip iy * C iq ip * M iy ip *
    M iy iy * P iq iq + 12 * C ip iy * C iq ip * M iy ip ^ 2 * P ip iy + 6 * C ip iy * C iq iy *
    M ip ip * M iy ip * P iy ip + 12 * C ip iy * C iq iy * M iy ip ^ 2 * P iq iq + 18 * C ip iy *
    C iy ip * M ip ip * M iy ip * P iq iy + 6 * C ip iy * C iy ip * M ip ip * M iy iy * P iq ip +
    3 * C ip iy * C iy ip * M ip iy * M iy ip * P iq ip + 6 * C ip iy * C iy iq * M iq iy *
    M iy ip * P iq ip + 6 * C ip iy ^ 2 * M iy ip ^ 2 * P iq ip + 12 * C iq ip * C iq iq * M iy iq *
    M iy iy * P iq iy + 12 * C iq ip * C iq iy * M iy ip * M iy iy * P ip iq + 12 * C iq ip *
    C iy ip * M ip ip * M iy iy * P ip iy + 6 * C iq ip * C iy ip * M ip iy * M iy ip * P ip iy +
    6 * C iq ip * C iy iq * M ip iy * M iy ip * P iq iy + 12 * C iq ip * C iy iq * M iq iy *
    M iy ip * P ip iy + 12 * C iq iq * C iq iy * M iy ip * M iy iy * P iq iq + 12 * C iq iq *
    C iy iq * M iq iy * M iy ip * P iq iy + 12 * C iq iy * C iy ip * M ip ip * M iy ip * P ip iy +
    12 * C iq iy * C iy ip * M ip ip * M iy iy * P iq iq + 6 * C iq iy * C iy ip * M ip ip ^ 2 *
    P iy iy + 6 * C iq iy * C iy ip * M ip iy * M iy ip * P iq iq + 12 * C iq iy * C iy iq *
    M ip ip * M iq ip * P iy iy + 12 * C iq iy * C iy iq * M iq iy * M iy ip * P iq iq + 12 *
    C iq iy ^ 2 * M ip ip * M iy ip * P iy iq + 12 * C iy ip * C iy iq * M ip ip * M iq iy *
    P iq iy + 6 * C iy ip ^ 2 * M ip ip * M ip iy * P iq iy + 6 * M ip ip * M ip iy * M iy ip *
    P iq ip * P iy iy + 2 * M ip ip * M ip iy * M iy ip * P iq iy * P iy ip + 12 * M ip ip *
    M iq ip * M iy iy * P iq iy * P iy iq + 12 * M ip ip * M iq iy * M iy ip * P iq iq * P iy iy +
    6 * M ip ip * M iy ip * M iy iy * P ip iy * P iq ip + 6 * M ip ip ^ 2 * M iy iy * P iq iy *
    P iy ip + 4 * M ip iq * M iq iy * M iy ip * P iq iy * P iy ip + 3 * M ip iy * M iq ip *
    M iy ip * P iq iy * P iy iq + 2 * M ip iy * M iy ip * M iy iy * P ip ip * P iq ip + 4 *
    M ip iy * M iy ip * M iy iy * P iq ip * P iq iq + 6 * M ip iy * M iy ip ^ 2 * P ip ip *
    P iq iy + 12 * M iq ip * M iy ip * M iy iy * P ip iy * P iq iq + 12 * M iq ip * M iy iq *
    M iy iy * P ip ip * P iq iy + 6 * M iq iq * M iq iy * M iy ip * P iq iy * P iy iq + 6 *
    M iq iq * M iy iq * M iy iy * P iq ip * P iq iy + 3 * M iq iy * M iy ip * M iy iy * P ip iq *
    P iq ip + 6 * M iq iy * M iy ip * M iy iy * P iq iq ^ 2 + 12 * M iq iy * M iy ip ^ 2 * P ip iq *
    P iq iy - 12 * C ip ip * C iq ip * M iy iq * M iy iy * P iq iy - 12 * C ip ip * C iq iy *
    M iy ip * M iy iy * P iq iq - 12 * C ip ip * C iy iq * M iq iy * M iy ip * P iq iy - 12 *
    C ip iq * C iq ip * M iy ip * M iy iy * P iq iy - 12 * C ip iq * C iq iy * M iq ip * M iy ip *
    P iy iy - 12 * C ip iq * C iq iy * M iy ip ^ 2 * P iq iy - 12 * C ip iq * C iy ip * M iq ip *
    M iy iy * P iq iy - 12 * C ip iy * C iq ip * M iq ip * M iy iq * P iy iy - 12 * C ip iy *
    C iq ip * M iy ip * M iy iq * P iq iy - 6 * C ip iy * C iq ip * M iy iq * M iy iy * P iq ip -
    3 * C ip iy * C iq iy * M iq ip * M iy iq * P iy ip - 3 * C ip iy * C iq iy * M iy ip *
    M iy iq * P iq ip - 3 * C ip iy * C iy iq * M iq ip * M iy iy * P iq ip - 12 * C iq ip *
    C iq iy * M ip iq * M iy ip * P iy iy - 12 * C iq ip * C iq iy * M iy ip * M iy iq * P ip iy -
    12 * C iq ip * C iq iy * M iy iq * M iy iy * P iq iq - 12 * C iq ip * C iy ip * M ip iq *
    M iy iy * P iq iy - 6 * C iq ip * C iy ip * M ip iy * M iy iq * P iq iy - 12 * C iq ip *
    C iy iq * M iq ip * M iy iy * P ip iy - 12 * C iq ip * C iy iq * M iq iy * M iy iq * P iq iy -
    12 * C iq ip ^ 2 * M iy iq * M iy iy * P ip iy - 3 * C iq iy * C iy ip * M ip iq * M iq ip *
    P iy iy - 3 * C iq iy * C iy ip * M ip iq * M iy ip * P iq iy - 12 * C iq iy * C iy ip *
    M iq ip * M iy iq * P ip iy - 12 * C iq iy * C iy iq * M iq ip * M iq iq * P iy iy - 12 *
    C iq iy * C iy iq * M iq ip * M iy iy * P iq iq - 12 * C iq iy * C iy iq * M iq iq * M iy ip *
    P iq iy - 12 * C iq iy ^ 2 * M iq ip * M iy iq * P iy iq - 12 * C iq iy ^ 2 * M iy ip *
    M iy iq * P iq iq - 3 * C iy ip * C iy iq * M ip iy * M iq ip * P iq iy - 12 * C iy iq ^ 2 *
    M iq ip * M iq iy * P iq iy - 12 * M ip ip * M iq iq * M iy ip * P iq iy * P iy iy - 12 *
    M ip ip * M iy ip ^ 2 * P ip iy * P iq iy - 12 * M ip ip * M iy iq * M iy iy * P iq ip *
    P iq iy - 3 * M ip iq * M iq ip * M iy iy * P iq iy * P iy ip - 3 * M ip iq * M iy ip *
    M iy iy * P iq ip * P iq iy - 12 * M ip iq * M iy ip ^ 2 * P iq iy ^ 2 - 3 * M ip iy * M iq ip *
    M iy iq * P iq ip * P iy iy - 12 * M iq ip * M iq iq * M iy iq * P iq iy * P iy iy - 12 *
    M iq ip * M iq iq * M iy iy * P iq iy * P iy iq - 12 * M iq ip * M iq iy * M iy iq * P iq iq *
    P iy iy - 12 * M iq ip * M iy iq * M iy iy * P iq iq * P iq iy - 12 * M iq iq * M iy ip *
    M iy iy * P ip iy * P iq ip - 24 * M iq iq * M iy ip * M iy iy * P iq iq * P iq iy) / 48 +
    ci ν ^ 2 * rs ν l (-3) * rs ν l 1 * (2 * C ip iy * C iy ip * M ip iy * M iy ip * P iq ip + 4 *
    C iq ip * C iy ip * M ip iy * M iy ip * P ip iy + 4 * C iq iy * C iy ip * M ip iy * M iy ip *
    P iq iq + 4 * C iy ip * C iy iq * M ip iy * M iq ip * P iq iy + 2 * C iy ip ^ 2 * M ip ip *
    M ip iy * P iq iy + 4 * M ip ip * M ip iy * M iy ip * P iq iy * P iy ip + 4 * M ip ip *
    M iq iy * M iy ip * P ip iy * P iy ip - 4 * C ip iq * C iy ip * M iq iy * M iy ip * P iq iy -
    4 * C ip iy * C iy ip * M ip ip * M iy ip * P iq iy - C ip iy * C iy ip * M iq iy * M iy iq *
    P iq ip - 4 * C iq ip * C iy ip * M iq iy * M iy iq * P ip iy - 4 * C iq ip * C iy iq *
    M ip iy * M iy ip * P iq iy - 4 * C iq iy * C iy ip * M ip iq * M iy ip * P iq iy - 4 *
    C iq iy * C iy ip * M iq iy * M iy iq * P iq iq - 4 * C iy ip * C iy iq * M iq iq * M iq iy *
    P iq iy - C iy ip ^ 2 * M ip iq * M iq iy * P iq iy - 4 * M ip iy * M iq ip * M iy ip *
    P iq iy * P iy iq - 2 * M ip iy * M iy ip * M iy iq * P iq ip * P iq iy - 4 * M ip iy *
    M iy ip ^ 2 * P ip ip * P iq iy - 4 * M iq ip * M iq iy * M iy iq * P ip iy * P iy ip) / 16 -
    ci ν ^ 2 * rs ν l (-3) * rs ν l 3 * (M ip ip * M ip iy * M iy ip * P iq iy * P iy ip + M ip iq *
    M iq iy * M iy ip * P iq iy * P iy ip) / 4 + ci ν ^ 2 * rs ν l (-3) ^ 2 * (36 * C ip ip *
    C iq ip * M ip iq * M iy ip * P iq iy + 36 * C ip ip * C iq ip * M iq iq * M iy iq * P iq iy +
    36 * C ip ip * C iq iy * M iq ip * M iy iq * P iq iq + 36 * C ip ip * C iy iq * M iq ip *
    M iq iq * P iq iy + 72 * C ip iq * C iq ip * M iq ip * M iy iq * P iq iy + 36 * C ip iq *
    C iq ip * M iq iq * M iy ip * P iq iy + 36 * C ip iq * C iq iq * M iq ip * M iy ip * P iq iy +
    18 * C ip iy * C iq ip * M iq iq * M iy iq * P iq ip + 9 * C ip iy * C iq iq * M iq ip *
    M iy iq * P iq ip + 18 * C ip iy * C iy ip * M ip ip * M iy ip * P iq iy + 18 * C ip iy *
    C iy iy * M ip ip * M iy ip * P iq ip + 36 * C iq ip * C iq iq * M iq ip * M iy iq * P ip iy +
    36 * C iq ip * C iq iy * M iq iq * M iy iq * P iq iq + 18 * C iq ip * C iy ip * M ip iq *
    M iq iq * P iq iy + 36 * C iq ip * C iy iq * M iq iq ^ 2 * P iq iy + 36 * C iq ip * C iy iy *
    M ip ip * M iy ip * P ip iy + 36 * C iq ip ^ 2 * M ip iq * M iy iq * P iq iy + 36 *
    C iq ip ^ 2 * M iq iq * M iy iq * P ip iy + 9 * C iq iq * C iy ip * M ip iq * M iq ip *
    P iq iy + 36 * C iq iy * C iy iq * M ip ip * M iy ip * P iq iy + 36 * C iq iy * C iy iy *
    M ip ip * M iy ip * P iq iq + 18 * C iy ip * C iy iy * M ip ip ^ 2 * P iq iy + 36 * C iy iq *
    C iy iy * M ip ip * M iq ip * P iq iy + 18 * M ip ip * M ip iq * M iy ip * P iq ip * P iq iy +
    12 * M ip ip * M ip iy * M iy ip * P iq iy * P iy ip + 36 * M ip ip * M iq ip * M iy ip *
    P ip iq * P iq iy + 36 * M ip ip * M iq iq * M iy iq * P iq ip * P iq iy + 18 * M ip ip *
    M iq iy * M iy ip * P iq iy * P iy iq + 36 * M ip ip * M iy ip ^ 2 * P ip iy * P iq iy + 36 *
    M ip iq * M iq ip * M iy ip * P iq iq * P iq iy + 18 * M ip iq * M iq ip * M iy iq * P iq ip *
    P iq iy + 36 * M iq ip * M iq iq * M iy iq * P ip iy * P iq ip + 144 * M iq ip * M iq iq *
    M iy iq * P iq iq * P iq iy - 18 * C ip ip * C ip iy * M ip ip * M iy ip * P iq ip - 36 *
    C ip ip * C iq ip * M ip ip * M iy ip * P ip iy - 36 * C ip ip * C iq iy * M ip ip * M iy ip *
    P iq iq - 18 * C ip ip * C iy ip * M ip ip ^ 2 * P iq iy - 36 * C ip ip * C iy iq * M ip ip *
    M iq ip * P iq iy - 18 * C ip iq * C ip iy * M iq ip * M iy ip * P iq ip - 36 * C ip iq *
    C iq ip * M iq ip * M iy ip * P ip iy - 36 * C ip iq * C iq iy * M iq ip * M iy ip * P iq iq -
    18 * C ip iq * C iq iy * M iq ip * M iy iq * P iq ip - 18 * C ip iq * C iy ip * M ip ip *
    M iq ip * P iq iy - 18 * C ip iq * C iy ip * M iq ip * M iq iq * P iq iy - 36 * C ip iq *
    C iy iq * M iq ip ^ 2 * P iq iy - 36 * C ip iq * C iy iy * M iq ip * M iy ip * P iq iy - 18 *
    C ip iy * C iq ip * M ip ip * M iy iq * P iq ip - 18 * C ip iy * C iq ip * M iq ip * M iy iq *
    P ip ip - 18 * C ip iy * C iq ip * M iq ip * M iy iq * P iq iq - 9 * C ip iy * C iy ip *
    M ip iq * M iq ip * P iq ip - 9 * C ip iy * C iy ip * M iq ip * M iy iq * P iq iy - 18 *
    C ip iy * C iy iq * M iq ip * M iq iq * P iq ip - 9 * C ip iy * C iy iy * M iq ip * M iy iq *
    P iq ip - 36 * C iq ip * C iq iq * M iq iq * M iy iq * P iq iy - 36 * C iq ip * C iq iy *
    M ip ip * M iy iq * P iq iq - 36 * C iq ip * C iq iy * M iq ip * M iy iq * P ip iq - 18 *
    C iq ip * C iy ip * M ip ip * M ip iq * P iq iy - 18 * C iq ip * C iy ip * M ip iq * M iq ip *
    P ip iy - 36 * C iq ip * C iy iq * M ip ip * M iq iq * P iq iy - 18 * C iq ip * C iy iq *
    M ip iq * M iq ip * P iq iy - 36 * C iq ip * C iy iq * M iq ip * M iq iq * P ip iy - 36 *
    C iq ip * C iy iy * M ip iq * M iy ip * P iq iy - 36 * C iq ip * C iy iy * M iq ip * M iy iq *
    P ip iy - 36 * C iq ip ^ 2 * M ip ip * M iy iq * P ip iy - 18 * C iq iy * C iy ip * M ip iq *
    M iq ip * P iq iq - 36 * C iq iy * C iy iq * M iq ip * M iq iq * P iq iq - 36 * C iq iy *
    C iy iq * M iq ip * M iy iq * P iq iy - 36 * C iq iy * C iy iy * M iq ip * M iy iq * P iq iq -
    9 * C iy ip * C iy iy * M ip iq * M iq ip * P iq iy - 36 * C iy iq * C iy iy * M iq ip *
    M iq iq * P iq iy - 6 * M ip ip * M ip iq * M iq ip * P iq iy * P iy ip - 18 * M ip ip *
    M iq ip * M iy iq * P ip iy * P iq ip - 36 * M ip ip * M iq ip * M iy iq * P iq iq * P iq iy -
    18 * M ip ip ^ 2 * M iy iq * P iq ip * P iq iy - 12 * M ip iq * M iq ip * M iq iq * P iq iy *
    P iy ip - 18 * M ip iq * M iq ip * M iy ip * P ip ip * P iq iy - 9 * M ip iq * M iq ip ^ 2 *
    P iq iy * P iy iq - 6 * M ip iy * M iq ip * M iy iq * P ip ip * P iq ip - 12 * M ip iy *
    M iq ip * M iy iq * P iq ip * P iq iq - 4 * M ip iy * M iq ip * M iy iq * P iq iy * P iy ip -
    36 * M iq ip * M iq iq * M iy ip * P ip iq * P iq iy - 36 * M iq ip * M iq iq * M iy iq *
    P ip ip * P iq iy - 18 * M iq ip * M iq iq ^ 2 * P iq iy * P iy iq - 9 * M iq ip * M iq iy *
    M iy iq * P ip iq * P iq ip - 18 * M iq ip * M iq iy * M iy iq * P iq iq ^ 2 - 9 * M iq ip *
    M iq iy * M iy iq * P iq iy * P iy iq - 36 * M iq ip * M iy ip * M iy iq * P ip iy * P iq iy -
    36 * M iq ip ^ 2 * M iy iq * P ip iy * P iq iq - 18 * M iq iq ^ 2 * M iy iq * P iq ip *
    P iq iy) / 144 + ci ν ^ 2 * rs ν l (-5) * rs ν l (-1) * (M ip iy * M iy ip ^ 2 * P ip iy *
    P iq ip + 2 * M ip iy * M iy ip ^ 2 * P iq iq * P iq iy + 2 * M iq iy * M iy ip * M iy iq *
    P ip iy * P iq ip + 4 * M iq iy * M iy ip * M iy iq * P iq iq * P iq iy) / 16 + ci ν ^ 2 *
    rs ν l (-5) * rs ν l (-3) * (4 * M ip ip * M iq ip * M iy iq * P iq iy * P iy iy + 2 * M ip ip *
    M iy ip * M iy iy * P ip iy * P iq ip + 4 * M ip ip * M iy ip * M iy iy * P iq iq * P iq iy +
    2 * M ip ip ^ 2 * M iy ip * P iq iy * P iy iy - M ip iq * M iq ip * M iy ip * P iq iy *
    P iy iy - 4 * M iq ip * M iq iq * M iy iq * P iq iy * P iy iy - M iq ip * M iy iq * M iy iy *
    P ip iy * P iq ip - 4 * M iq ip * M iy iq * M iy iy * P iq iq * P iq iy) / 16 - ci ν ^ 2 *
    rs ν l (-5) ^ 2 * (M ip iq * M iq ip * M iy ip * P ip iy * P iq ip + 2 * M ip iq * M iq ip *
    M iy ip * P iq iq * P iq iy + 2 * M iq ip * M iq iq * M iy iq * P ip iy * P iq ip + 4 *
    M iq ip * M iq iq * M iy iq * P iq iq * P iq iy) / 16 + ci ν ^ 2 * rs ν l 1 * rs ν l 3 * (6 *
    C ip iq * C iq iy * M iq iy * M iy ip * P iy ip + 6 * C ip iq * C iy ip * M iq iy * M iy iy *
    P iq ip + 12 * C ip iy * C iq ip * M iq iy * M iy ip * P iy iq + 6 * C ip iy * C iq ip *
    M iq iy * M iy iq * P iy ip + 12 * C ip iy * C iq iy * M iq iq * M iy ip * P iy ip + 12 *
    C ip iy * C iy ip * M iq ip * M iq iq * P iy iy + 12 * C ip iy * C iy ip * M iq iy * M iy ip *
    P ip ip + 12 * C ip iy * C iy iq * M iq ip * M iq iy * P iy ip + 6 * C ip iy * C iy iq *
    M iq iy * M iy ip * P iq ip + 12 * C iq ip * C iq iq * M iq iy * M iy iy * P iy iq + 12 *
    C iq ip * C iq iy * M iq iq * M iy iy * P iy iq + 6 * C iq ip * C iq iy * M iq iy * M iy iq *
    P iy iq + 12 * C iq ip * C iy ip * M iq iy * M iy iy * P ip iq + 12 * C iq ip * C iy iq *
    M iq iq * M iq iy * P iy iy + 6 * C iq ip * C iy iq * M iq iy * M iy iy * P ip ip + 6 *
    C iq ip * C iy iq * M iq iy * M iy iy * P iq iq + 12 * C iq ip * C iy iq * M iq iy ^ 2 *
    P iy iq + 12 * C iq iq * C iq iy * M iq iq * M iy iy * P iy ip + 3 * C iq iq * C iq iy *
    M iq iy * M iy iq * P iy ip + 12 * C iq iq * C iy ip * M iq iq * M iq iy * P iy iy + 3 *
    C iq iq * C iy iq * M iq iy * M iy iy * P iq ip + 12 * C iq iq * C iy iq * M iq iy ^ 2 *
    P iy ip + 12 * C iq iy * C iy ip * M iq iq * M iq iy * P iy iq + 12 * C iq iy * C iy ip *
    M iq iq * M iy iy * P ip ip + 6 * C iq iy * C iy ip * M iq iq ^ 2 * P iy iy + 6 * C iq iy *
    C iy ip * M iq iy * M iy iq * P ip ip + 18 * C iq iy * C iy iq * M iq iq * M iq iy * P iy ip +
    6 * C iq iy * C iy iq * M iq iq * M iy iy * P iq ip + 3 * C iq iy * C iy iq * M iq iy *
    M iy iq * P iq ip + 6 * C iq iy ^ 2 * M iq iq * M iy iq * P iy ip + 6 * C iy ip * C iy iq *
    M iq iq * M iq iy * P iq iy + 12 * C iy ip * C iy iq * M iq iy ^ 2 * P ip ip + 12 *
    C iy ip ^ 2 * M iq iq * M iq iy * P ip iy + 6 * C iy iq ^ 2 * M iq iy ^ 2 * P iq ip + 6 *
    M ip ip * M ip iy * M iy iy * P iq ip * P iy ip + 6 * M ip ip * M iq iy * M iy ip * P ip iy *
    P iy ip + 4 * M ip iq * M iq iy * M iy ip * P iq iy * P iy ip + 12 * M ip iy * M iq ip *
    M iy iy * P iq iq * P iy ip + 12 * M iq ip * M iq iq * M iy iy * P ip iy * P iy ip + 3 *
    M iq ip * M iq iy * M iy iq * P ip iy * P iy ip + 12 * M iq ip * M iq iy * M iy iy * P ip ip *
    P iy iq + 12 * M iq iq * M iq iy * M iy ip * P ip ip * P iy iy + 6 * M iq iq * M iq iy *
    M iy iq * P iq ip * P iy iy + 2 * M iq iq * M iq iy * M iy iq * P iq iy * P iy ip + 6 *
    M iq iq * M iq iy * M iy iy * P iq ip * P iy iq + 6 * M iq iq ^ 2 * M iy iy * P iq iy *
    P iy ip + 6 * M iq iy * M iy ip * M iy iy * P ip ip ^ 2 + 3 * M iq iy * M iy ip * M iy iy *
    P ip iq * P iq ip + 4 * M iq iy * M iy iq * M iy iy * P ip ip * P iq ip + 2 * M iq iy *
    M iy iq * M iy iy * P iq ip * P iq iq + 12 * M iq iy ^ 2 * M iy ip * P ip iq * P iy ip + 6 *
    M iq iy ^ 2 * M iy iq * P iq iq * P iy ip - 12 * C ip ip * C iq ip * M iq iy * M iy iy *
    P iy iq - 12 * C ip ip * C iq iy * M iq iq * M iy iy * P iy ip - 3 * C ip ip * C iq iy *
    M iq iy * M iy iq * P iy ip - 12 * C ip ip * C iy ip * M iq iq * M iq iy * P iy iy - 3 *
    C ip ip * C iy iq * M iq iy * M iy iy * P iq ip - 12 * C ip ip * C iy iq * M iq iy ^ 2 *
    P iy ip - 12 * C ip iq * C iq ip * M iq iy * M iy iy * P iy ip - 12 * C ip iy * C iq ip *
    M ip ip * M iy iy * P iy ip - 12 * C ip iy * C iq ip * M ip iy * M iy ip * P iy ip - 12 *
    C ip iy * C iq ip * M iq iq * M iy iy * P iy ip - 12 * C ip iy * C iy ip * M iq iq * M iq iy *
    P iy ip - 12 * C iq ip * C iq iy * M ip iq * M iy iy * P iy ip - 6 * C iq ip * C iq iy *
    M ip iy * M iy iq * P iy ip - 12 * C iq ip * C iy ip * M ip ip * M ip iy * P iy iy - 12 *
    C iq ip * C iy ip * M ip iq * M iq iy * P iy iy - 12 * C iq ip * C iy ip * M ip iy * M iq iq *
    P iy iy - 12 * C iq ip * C iy ip * M ip iy * M iy iy * P ip ip - 12 * C iq ip * C iy ip *
    M ip iy ^ 2 * P iy ip - 24 * C iq ip * C iy iq * M ip iy * M iq iy * P iy ip - 6 * C iq ip *
    C iy iq * M ip iy * M iy iy * P iq ip - 12 * C iq ip ^ 2 * M ip iy * M iy iy * P iy iq - 12 *
    C iq iy * C iy ip * M ip iy * M iq iq * P iy ip - 12 * M ip ip * M ip iy * M iq iy *
    P iy ip ^ 2 - 12 * M ip ip * M iq iq * M iq iy * P iy ip * P iy iy - 12 * M ip ip * M iq iy *
    M iy iy * P iq ip * P iy iq - 3 * M ip iq * M iq iy * M iy iy * P iq ip * P iy ip - 12 *
    M ip iq * M iq iy ^ 2 * P iy ip ^ 2 - 12 * M ip iy * M iq iq * M iy iy * P iq ip * P iy ip -
    12 * M ip iy * M iq iy * M iy ip * P ip ip * P iy ip - 3 * M ip iy * M iq iy * M iy iq *
    P iq ip * P iy ip - 12 * M iq ip * M iq iq * M iq iy * P iy iq * P iy iy - 12 * M iq ip *
    M iq iy * M iy iy * P iq iq * P iy iq - 24 * M iq iq * M iq iy * M iy iy * P iq iq *
    P iy ip) / 48 + ci ν ^ 2 * rs ν l 1 * rs ν l 5 * (4 * M ip iy * M iq iy * M iy ip * P ip ip *
    P iy ip + 2 * M ip iy * M iq iy * M iy ip * P iq ip * P iy iq + 2 * M iq iy ^ 2 * M iy iq *
    P ip ip * P iy ip + M iq iy ^ 2 * M iy iq * P iq ip * P iy iq) / 16 + ci ν ^ 2 * rs ν l 1 ^ 2 *
    (8 * C ip ip * C ip iq * C iq ip * C iy ip * M iq iy + 4 * C ip ip * C ip iy * C iq ip *
    C iy ip * M ip ip + 4 * C ip ip * C ip iy * C iq ip * C iy ip * M iq iq + 4 * C ip ip *
    C iq ip * C iq iy * C iy ip * M ip iq + 4 * C ip ip * C iq ip * M ip iq * M iq iy * P iy ip +
    4 * C ip ip * C iq ip * M ip iy * M iy ip * P ip ip + 2 * C ip ip * C iq ip * M ip iy *
    M iy iq * P iq ip + 4 * C ip ip * C iq ip * M iq iq * M iq iy * P iy iq + 4 * C ip ip *
    C iq ip ^ 2 * C iy iq * M ip iy + 4 * C ip ip * C iq iy * M ip ip * M iq iq * P iy ip + 4 *
    C ip ip * C iq iy * M iq ip * M iq iq * P iy iq + 2 * C ip ip * C iy ip * M ip iq * M iq iy *
    P iq ip + 4 * C ip ip * C iy ip * M ip iy * M iq iq * P iq ip + 8 * C ip ip * C iy ip *
    M iq iq * M iq iy * P iq iq + 4 * C ip ip * C iy iq * M ip ip * M iq iy * P iq ip + 4 *
    C ip ip * C iy iq * M iq ip * M iq iy * P iq iq + 4 * C ip ip ^ 2 * C iq ip * C iy iq *
    M iq iy + 4 * C ip ip ^ 2 * C iq iy * C iy ip * M iq iq + C ip ip ^ 2 * M iq iy * M iy iq *
    P iq ip + 8 * C ip iq * C iq ip * M iq ip * M iq iy * P iy iq + 4 * C ip iq * C iq ip *
    M iq iq * M iq iy * P iy ip + 4 * C ip iq * C iq ip ^ 2 * C iy ip * M ip iy + 4 * C ip iq *
    C iq iq * M iq ip * M iq iy * P iy ip + 4 * C ip iq * C iq iy * M iq ip * M iq iq * P iy ip +
    2 * C ip iq * C iy ip * M ip ip * M iq iy * P iq ip + 4 * C ip iq * C iy ip * M iq ip *
    M iq iy * P iq iq + 2 * C ip iq * C iy ip * M iq iy * M iy ip * P iq iy + 4 * C ip iq *
    C iy iq * M iq ip * M iq iy * P iq ip + 2 * C ip iq * C iy iy * M iq iy * M iy ip * P iq ip +
    4 * C ip iy * C iq ip * M ip ip * M iq ip * P iy iq + 4 * C ip iy * C iq ip * M iq ip *
    M iq iq * P iy iq + 4 * C iq ip * C iq iq * C iy iq * C iy iy * M iq iy + 4 * C iq ip *
    C iq iq * M ip iy * M iq ip * P iy iq + 4 * C iq ip * C iq iy * C iy iq * C iy iy * M iq iq +
    4 * C iq ip * C iq iy * C iy iq ^ 2 * M iq iy + 4 * C iq ip * C iq iy * M ip ip * M iq iq *
    P iy iq + 4 * C iq ip * C iq iy * M ip iq * M iq ip * P iy iq + 2 * C iq ip * C iy ip *
    M ip iq * M ip iy * P iq ip + 2 * C iq ip * C iy ip * M ip iq * M iq iy * P ip ip + 4 *
    C iq ip * C iy ip * M ip iy * M iq ip * P ip iq + 4 * C iq ip * C iy ip * M ip iy ^ 2 *
    P iy ip + 2 * C iq ip * C iy ip * M iq iy * M iy iq * P ip iy + 4 * C iq ip * C iy iq *
    M ip ip * M iq iy * P iq iq + 4 * C iq ip * C iy iq * M ip iy * M iq ip * P iq iq + 4 *
    C iq ip * C iy iq * M iq ip * M iq iy * P ip iq + 4 * C iq ip * C iy iq * M iq iy * M iy ip *
    P ip iy + 2 * C iq ip * C iy iq * M iq iy * M iy iq * P iq iy + 4 * C iq ip * C iy iy *
    M ip ip * M ip iy * P iy ip + 4 * C iq ip * C iy iy * M iq iy * M iy ip * P ip iq + 2 *
    C iq ip * C iy iy * M iq iy * M iy iq * P ip ip + 2 * C iq ip * C iy iy * M iq iy * M iy iq *
    P iq iq + 4 * C iq ip ^ 2 * M ip iq * M iq iy * P iy iq + 4 * C iq ip ^ 2 * M ip iy * M iq iq *
    P iy iq + 4 * C iq iq * C iq iy * C iy ip * C iy iq * M iq iy + 4 * C iq iq * C iq iy *
    C iy ip * C iy iy * M iq iq + C iq iq * C iy ip * M iq iy * M iy iq * P iq iy + C iq iq *
    C iy iy * M iq iy * M iy iq * P iq ip + 4 * C iq iy * C iy ip * M iq ip * M iq iq * P ip iq +
    4 * C iq iy * C iy ip * M iq iq * M iy ip * P ip iy + 2 * C iq iy * C iy ip * M iq iq *
    M iy iq * P iq iy + 4 * C iq iy * C iy ip * M iq iy * M iy ip * P ip iq + 2 * C iq iy *
    C iy ip * M iq iy * M iy iq * P iq iq + 4 * C iq iy * C iy iq * M iq iy * M iy ip * P ip ip +
    2 * C iq iy * C iy iq * M iq iy * M iy iq * P iq ip + 4 * C iq iy * C iy iy * M iq iq *
    M iy ip * P ip ip + 2 * C iq iy * C iy iy * M iq iq * M iy iq * P iq ip + 4 * C iq iy ^ 2 *
    C iy ip * C iy iq * M iq iq + 4 * C iy ip * C iy iq * M iq ip * M iq iy * P ip iy + 2 *
    C iy ip * C iy iq * M iq iq * M iq iy * P iq iy + 2 * C iy ip * C iy iy * M ip ip * M ip iy *
    P iq ip + 4 * C iy ip * C iy iy * M ip iy * M iq ip * P iq iq + 4 * C iy ip * C iy iy *
    M iq ip * M iq iq * P ip iy + 2 * C iy ip * C iy iy * M iq iq ^ 2 * P iq iy + 4 * C iy iq *
    C iy iy * M iq ip * M iq iy * P ip ip + 2 * C iy iq * C iy iy * M iq iq * M iq iy * P iq ip +
    2 * M ip ip * M ip iq * M iq iy * P iq ip * P iy ip + 4 * M ip ip * M ip iy * M iq iy *
    P iy ip ^ 2 + 4 * M ip ip * M iq ip * M iq iy * P ip iq * P iy ip + 4 * M ip ip * M iq iq *
    M iq iy * P iq ip * P iy iq + 2 * M ip iq * M iq ip * M iq iy * P iq ip * P iy iq + 4 *
    M ip iq * M iq ip * M iq iy * P iq iq * P iy ip + 4 * M ip iy * M iq ip * M iq iq * P iq ip *
    P iy iq + 16 * M iq ip * M iq iq * M iq iy * P iq iq * P iy iq + 4 * M iq ip * M iq iy *
    M iy ip * P ip ip * P ip iq + M iq ip * M iq iy * M iy iq * P ip iq * P iq ip + 2 * M iq iy *
    M iy ip * M iy iq * P ip ip * P iq iy + 2 * M iq iy * M iy ip * M iy iq * P ip iy * P iq ip +
    4 * M iq iy * M iy ip ^ 2 * P ip ip * P ip iy + M iq iy * M iy iq ^ 2 * P iq ip * P iq iy - 2 *
    C ip ip * C ip iq * M iq iy * M iy ip * P iq ip - 4 * C ip ip * C iq ip * C iq iq * C iy iq *
    M iq iy - 4 * C ip ip * C iq ip * C iq iy * C iy iq * M iq iq - 4 * C ip ip * C iq ip *
    C iy iq * C iy iy * M iq iy - 4 * C ip ip * C iq ip * M ip ip * M ip iy * P iy ip - 4 *
    C ip ip * C iq ip * M iq iy * M iy ip * P ip iq - 2 * C ip ip * C iq ip * M iq iy * M iy iq *
    P ip ip - 2 * C ip ip * C iq ip * M iq iy * M iy iq * P iq iq - 4 * C ip ip * C iq iq *
    C iq iy * C iy ip * M iq iq - C ip ip * C iq iq * M iq iy * M iy iq * P iq ip - 4 * C ip ip *
    C iq iy * C iy ip * C iy iq * M iq iy - 4 * C ip ip * C iq iy * C iy ip * C iy iy * M iq iq -
    4 * C ip ip * C iq iy * M iq iq * M iy ip * P ip ip - 2 * C ip ip * C iq iy * M iq iq *
    M iy iq * P iq ip - 2 * C ip ip * C iy ip * M ip ip * M ip iy * P iq ip - 4 * C ip ip *
    C iy ip * M ip iy * M iq ip * P iq iq - 4 * C ip ip * C iy ip * M iq ip * M iq iq * P ip iy -
    2 * C ip ip * C iy ip * M iq iq ^ 2 * P iq iy - C ip ip * C iy ip * M iq iy * M iy iq *
    P iq iy - 4 * C ip ip * C iy iq * M iq ip * M iq iy * P ip ip - 2 * C ip ip * C iy iq *
    M iq iq * M iq iy * P iq ip - C ip ip * C iy iy * M iq iy * M iy iq * P iq ip - 4 * C ip iq *
    C iq ip * C iq iq * C iy ip * M iq iy - 4 * C ip iq * C iq ip * C iq iy * C iy ip * M iq iq -
    4 * C ip iq * C iq ip * C iy ip * C iy iy * M iq iy - 4 * C ip iq * C iq ip * M ip iy *
    M iq ip * P iy ip - 4 * C ip iq * C iq ip * M iq iy * M iy ip * P ip ip - 2 * C ip iq *
    C iq ip * M iq iy * M iy iq * P iq ip - 4 * C ip iq * C iq ip ^ 2 * C iy iq * M iq iy - 2 *
    C ip iq * C iy ip * M iq iq * M iq iy * P iq ip - 4 * C ip iq * C iy ip * M iq iy ^ 2 *
    P iy ip - 4 * C ip iq * C iy iy * M iq ip * M iq iy * P iy ip - 4 * C ip iy * C iq ip *
    C iy ip * C iy iq * M iq iy - 4 * C ip iy * C iq ip * C iy ip * C iy iy * M ip ip - 4 *
    C ip iy * C iq ip * C iy ip * C iy iy * M iq iq - 4 * C ip iy * C iq ip * C iy ip ^ 2 *
    M ip iy - 4 * C ip iy * C iq iy * C iy ip ^ 2 * M iq iq - 4 * C ip iy * C iy ip * M ip ip *
    M iq iy * P iy ip - 4 * C ip iy * C iy ip * M iq iy * M iy ip * P ip ip - C ip iy * C iy ip *
    M iq iy * M iy iq * P iq ip - 4 * C iq ip * C iq iq * M iq iq * M iq iy * P iy iq - 4 *
    C iq ip * C iq iy * C iy ip * C iy iq * M ip iy - 4 * C iq ip * C iq iy * C iy ip * C iy iy *
    M ip iq - 4 * C iq ip * C iq iy * M iq iq ^ 2 * P iy iq - 4 * C iq ip * C iy ip * M ip ip *
    M iq iy * P ip iq - 2 * C iq ip * C iy ip * M ip iq * M iq iy * P iq iq - 4 * C iq ip *
    C iy ip * M ip iy * M iq iy * P iy iq - 4 * C iq ip * C iy ip * M ip iy * M iy ip * P ip iy -
    2 * C iq ip * C iy ip * M ip iy * M iy iq * P iq iy - 2 * C iq ip * C iy iq * M ip iq *
    M iq iy * P iq ip - 4 * C iq ip * C iy iq * M ip iy * M iq iy * P iy ip - 4 * C iq ip *
    C iy iq * M iq iq * M iq iy * P iq iq - 4 * C iq ip * C iy iy * M ip iq * M iq iy * P iy ip -
    4 * C iq ip * C iy iy * M ip iy * M iq ip * P iy iq - 4 * C iq ip * C iy iy * M ip iy *
    M iy ip * P ip ip - 2 * C iq ip * C iy iy * M ip iy * M iy iq * P iq ip - 4 * C iq ip ^ 2 *
    C iy iq * C iy iy * M ip iy - 4 * C iq ip ^ 2 * M ip ip * M ip iy * P iy iq - C iq iq *
    C iy ip * M ip iq * M iq iy * P iq ip - 2 * C iq iy * C iy ip * M ip iq * M iq iq * P iq ip -
    4 * C iq iy * C iy ip * M ip iq * M iq iy * P iy ip - 4 * C iq iy * C iy ip * M ip iy *
    M iq iq * P iy ip - 4 * C iq iy * C iy ip * M iq iq * M iq iy * P iy iq - 4 * C iq iy *
    C iy iq * M ip ip * M iq iy * P iy ip - 4 * C iq iy * C iy iq * M iq ip * M iq iq * P iq iq -
    4 * C iq iy * C iy iq * M iq ip * M iq iy * P iy iq - 4 * C iq iy * C iy iy * M ip ip *
    M iq iq * P iy ip - 4 * C iq iy * C iy iy * M iq ip * M iq iq * P iy iq - 4 * C iy ip *
    C iy iq * M ip iy * M iq iy * P iq ip - 4 * C iy ip * C iy iq * M iq iy ^ 2 * P iq iq -
    C iy ip * C iy iy * M ip iq * M iq iy * P iq ip - 4 * C iy ip * C iy iy * M ip iy * M iq iq *
    P iq ip - 8 * C iy ip * C iy iy * M iq iq * M iq iy * P iq iq - 4 * C iy iq * C iy iy *
    M ip ip * M iq iy * P iq ip - 4 * C iy iq * C iy iy * M iq ip * M iq iy * P iq iq - 2 *
    M ip ip * M ip iy * M iq ip * P iq ip * P iy iq - 4 * M ip ip * M iq ip * M iq iy * P iq iq *
    P iy iq - 4 * M ip ip * M iq iy * M iy ip * P ip iy * P iy ip - 2 * M ip ip * M iq iy *
    M iy iq * P iq iy * P iy ip - 2 * M ip ip ^ 2 * M iq iy * P iq ip * P iy iq - 2 * M ip iq *
    M iq ip * M iq iy * P ip ip * P iy ip - 2 * M ip iq * M iq iy * M iy ip * P ip ip * P iq ip -
    M ip iq * M iq iy * M iy iq * P iq ip ^ 2 - 4 * M ip iy * M iq ip * M iq iy * P iy ip *
    P iy iq - 4 * M ip iy * M iq ip ^ 2 * P iq iq * P iy iq - 4 * M ip iy * M iq iy * M iy ip *
    P ip ip * P iy ip - 2 * M ip iy * M iq iy * M iy iq * P iq ip * P iy ip - 4 * M iq ip *
    M iq iq * M iq iy * P ip ip * P iy iq - 4 * M iq ip * M iq iq * M iq iy * P ip iq * P iy ip -
    2 * M iq ip * M iq iq ^ 2 * P iq iy * P iy iq - 4 * M iq ip * M iq iy * M iy ip * P ip iq *
    P iq iq - 4 * M iq ip * M iq iy * M iy ip * P ip iy * P iy iq - 2 * M iq ip * M iq iy *
    M iy iq * P iq iq ^ 2 - M iq ip * M iq iy * M iy iq * P iq iy * P iy iq - 4 * M iq ip ^ 2 *
    M iq iq * P ip iy * P iy iq - 2 * M iq iq ^ 2 * M iq iy * P iq ip * P iy iq) / 16 + ci ν ^ 2 *
    rs ν l 3 * rs ν l 5 * (2 * M ip iy * M iq ip * M iq iq * P iy ip * P iy iy + 2 * M iq iq *
    M iq iy * M iy iy * P ip ip * P iy ip + M iq iq * M iq iy * M iy iy * P iq ip * P iy iq +
    M iq iq ^ 2 * M iq iy * P iy ip * P iy iy) / 8 + ci ν ^ 2 * rs ν l 3 ^ 2 * (6 * C ip ip *
    C iq ip * M ip ip * M ip iy * P iy ip + 6 * C ip ip * C iq ip * M ip iq * M iq iy * P iy ip +
    6 * C ip ip * C iq ip * M ip iy * M iq iq * P iy ip + 6 * C ip ip ^ 2 * M iq iq * M iq iy *
    P iy ip + 6 * C ip iy * C iy ip * M iq iq * M iq iy * P iy ip + 6 * C ip iy * C iy iy *
    M iq ip * M iq iq * P iy ip + 6 * C iq ip * C iy iy * M iq iq * M iq iy * P iy iq + 6 *
    C iq iq * C iy iy * M iq iq * M iq iy * P iy ip + 3 * C iq iy * C iy iq * M iq iq * M iq iy *
    P iy ip + 3 * C iq iy * C iy iy * M iq iq ^ 2 * P iy ip + 6 * C iy ip * C iy iy * M iq iq *
    M iq iy * P ip ip + 3 * C iy iq * C iy iy * M iq iq * M iq iy * P iq ip + 6 * M iq ip *
    M iq iq * M iq iy * P ip iq * P iy ip + 3 * M iq iq * M iq iy * M iy ip * P ip iy * P iy ip +
    2 * M iq iq * M iq iy * M iy iq * P iq iy * P iy ip + 6 * M iq iq * M iq iy ^ 2 * P iy ip *
    P iy iq - 6 * C ip ip * C ip iy * M iq ip * M iq iq * P iy ip - 6 * C ip ip * C iq ip *
    M iq iq * M iq iy * P iy iq - 6 * C ip ip * C iq iq * M iq iq * M iq iy * P iy ip - 3 *
    C ip ip * C iq iy * M iq iq ^ 2 * P iy ip - 6 * C ip ip * C iy ip * M iq iq * M iq iy *
    P ip ip - 3 * C ip ip * C iy iq * M iq iq * M iq iy * P iq ip - 6 * C ip ip * C iy iy *
    M iq iq * M iq iy * P iy ip - 6 * C ip iq * C iq ip * M iq iq * M iq iy * P iy ip - 6 *
    C iq ip * C iy iy * M ip ip * M ip iy * P iy ip - 6 * C iq ip * C iy iy * M ip iq * M iq iy *
    P iy ip - 6 * C iq ip * C iy iy * M ip iy * M iq iq * P iy ip - 3 * M ip iq * M iq iq *
    M iq iy * P iq ip * P iy ip - 6 * M ip iy * M iq iq * M iq iy * P iy ip ^ 2 - 6 * M iq ip *
    M iq iq * M iq iy * P iq iq * P iy iq) / 24 + ci ν ^ 3 * rs ν l (-1) * (24 * C ip ip * C ip iq *
    C iq ip * C iq iy * M iy ip + 24 * C ip ip * C ip iq * C iq iy * C iy ip * M iq ip + 12 *
    C ip ip * C ip iq * M iq iy * M iy ip * P iq ip + 24 * C ip ip * C ip iy * C iq ip * C iy iq *
    M iq ip + 24 * C ip ip * C ip iy * C iq ip ^ 2 * M iy iq + 24 * C ip ip * C ip iy * M iq ip *
    M iy ip * P iq iq + 24 * C ip ip * C ip iy * M iq iq * M iy ip * P iq ip + 24 * C ip ip *
    C iq ip * C iq iy * C iy ip * M ip iq + 24 * C ip ip * C iq ip * M ip iq * M iy ip * P iq iy +
    12 * C ip ip * C iq ip * M ip iy * M iy ip * P iq iq + 12 * C ip ip * C iq ip * M ip iy *
    M iy iq * P iq ip + 48 * C ip ip * C iq ip * M iq iq * M iy ip * P ip iy + 24 * C ip ip *
    C iq ip * M iq iy * M iy ip * P ip iq + 48 * C ip ip * C iq iq * M iq iy * M iy ip * P iq iq +
    24 * C ip ip * C iq iy * M ip ip * M iq ip * P iy iq + 24 * C ip ip * C iq iy * M ip ip *
    M iy iq * P iq ip + 3 * C ip ip * C iq iy * M ip iq * M iq ip * P iy ip + 3 * C ip ip *
    C iq iy * M ip iq * M iy ip * P iq ip + 24 * C ip ip * C iq iy * M iq ip * M iy iq * P iq iq +
    24 * C ip ip * C iy ip * M ip ip * M iq iq * P iq iy + 24 * C ip ip * C iy ip * M ip ip *
    M iq iy * P iq iq + 3 * C ip ip * C iy iq * M ip iy * M iq ip * P iq ip + 24 * C ip ip *
    C iy iq * M iq ip * M iq iq * P iq iy + 24 * C ip ip ^ 2 * C iq ip * C iq iy * M iy iq + 24 *
    C ip ip ^ 2 * M iq iq * M iy ip * P iq iy + 48 * C ip iq * C ip iy * C iq ip * C iy ip *
    M iq ip + 24 * C ip iq * C iq ip * C iq iy * C iy ip * M ip ip + 12 * C ip iq * C iq ip *
    M iq iy * M iy iq * P iq ip + 6 * C ip iq * C iq iy * M ip ip * M iq ip * P iy ip + 18 *
    C ip iq * C iq iy * M ip ip * M iy ip * P iq ip + 18 * C ip iq * C iq iy * M iq ip * M iq iq *
    P iy ip + 48 * C ip iq * C iq iy * M iq ip * M iy ip * P iq iq + 12 * C ip iq * C iq iy *
    M iq ip * M iy iq * P iq ip + 48 * C ip iq * C iq iy * M iq ip ^ 2 * P iy iq + 18 * C ip iq *
    C iq iy * M iq iq * M iy ip * P iq ip + 18 * C ip iq * C iy ip * M ip iy * M iq ip * P iq ip +
    48 * C ip iq * C iy ip * M iq ip * M iq iy * P iq iq + 18 * C ip iq * C iy iq * M iq ip *
    M iq iy * P iq ip + 12 * C ip iy * C iq ip * M ip ip * M iy ip * P ip ip + 36 * C ip iy *
    C iq ip * M ip ip * M iy iq * P iq ip + 18 * C ip iy * C iq ip * M ip iq * M iq ip * P iy ip +
    18 * C ip iy * C iq ip * M ip iq * M iy ip * P iq ip + 48 * C ip iy * C iq ip * M iq ip *
    M iq iq * P iy iq + 24 * C ip iy * C iq ip * M iq ip * M iy iq * P iq iq + 24 * C ip iy *
    C iq ip * M iq iq * M iy ip * P ip ip + 48 * C ip iy * C iq ip * M iq iq * M iy ip * P iq iq +
    24 * C ip iy * C iq ip ^ 2 * C iy ip * M ip iq + 24 * C ip iy * C iq ip ^ 2 * C iy iq *
    M ip ip + 24 * C ip iy * C iy ip * M ip ip * M iq iq * P iq ip + 18 * C ip iy * C iy iq *
    M ip ip * M iq ip * P iq ip + 48 * C ip iy * C iy iq * M iq ip ^ 2 * P iq iq + 48 * C iq ip *
    C iq iq * M iq iq * M iy iq * P iq iy + 24 * C iq ip * C iq iq ^ 2 * C iq iy * M iy iq + 18 *
    C iq ip * C iq iy * M ip ip * M ip iq * P iy ip + 24 * C iq ip * C iq iy * M ip ip * M iq iq *
    P iy iq + 24 * C iq ip * C iq iy * M ip ip * M iy iq * P iq iq + 42 * C iq ip * C iq iy *
    M ip iq * M iq ip * P iy iq + 18 * C iq ip * C iq iy * M ip iq * M iy ip * P ip ip + 18 *
    C iq ip * C iq iy * M ip iq * M iy ip * P iq iq + 48 * C iq ip * C iq iy * M iq ip * M iy iq *
    P ip iq + 72 * C iq ip * C iq iy * M iq iq * M iy ip * P ip iq + 12 * C iq ip * C iq iy *
    M iq iq * M iy iq * P ip ip + 24 * C iq ip * C iy ip * M ip ip * M ip iq * P iq iy + 24 *
    C iq ip * C iy ip * M ip ip * M iq iq * P ip iy + 24 * C iq ip * C iy ip * M ip ip ^ 2 *
    P ip iy + 12 * C iq ip * C iy ip * M ip iq * M ip iy * P iq ip + 24 * C iq ip * C iy ip *
    M ip iq * M iq iy * P iq iq + 6 * C iq ip * C iy iq * M ip ip * M ip iy * P iq ip + 24 *
    C iq ip * C iy iq * M ip ip * M iq iq * P iq iy + 24 * C iq ip * C iy iq * M ip ip * M iq iy *
    P iq iq + 18 * C iq ip * C iy iq * M ip iy * M iq ip * P ip ip + 18 * C iq ip * C iy iq *
    M ip iy * M iq ip * P iq iq + 24 * C iq ip * C iy iq * M iq ip * M iq iq * P ip iy + 48 *
    C iq ip * C iy iq * M iq ip * M iq iy * P ip iq + 12 * C iq ip ^ 2 * M ip iy * M iy iq *
    P ip ip + 12 * C iq ip ^ 2 * M ip iy * M iy iq * P iq iq + 24 * C iq ip ^ 2 * M iq iy *
    M iy iq * P ip iq + 24 * C iq iq * C iq iy * M iq ip * M iq iq * P iy iq + 24 * C iq iq *
    C iq iy * M iq ip * M iy iq * P ip ip + 18 * C iq iq * C iq iy * M iq iq * M iy iq * P iq ip +
    24 * C iq iq * C iy iq * M iq ip * M iq iy * P iq iq + 24 * C iq iq ^ 2 * M iq iq * M iy ip *
    P iq iy + 18 * C iq iy * C iy ip * M ip ip * M ip iq * P iq ip + 48 * C iq iy * C iy ip *
    M ip ip * M iq iq * P iq iq + 48 * C iq iy * C iy ip * M iq ip * M iq iq * P ip iq + 12 *
    M ip ip * M ip iq * M iy ip * P iq ip * P iq iy + 12 * M ip ip * M ip iy * M iy iq *
    P iq ip ^ 2 + 24 * M ip ip * M iq ip * M iq iq * P iq iy * P iy iq + 48 * M ip ip * M iq ip *
    M iy ip * P ip iy * P iq iq + 24 * M ip ip * M iq iy * M iy iq * P iq ip * P iq iq + 12 *
    M ip ip ^ 2 * M iq iq * P iq iy * P iy ip + 18 * M ip ip ^ 2 * M iy ip * P ip iy * P iq ip + 6 *
    M ip iq * M ip iy * M iq ip * P iq ip * P iy ip + 6 * M ip iq * M iq ip * M iq iq * P iq iy *
    P iy ip + 18 * M ip iq * M iq ip * M iq iy * P iq iq * P iy ip + 24 * M ip iq * M iq ip *
    M iy ip * P iq iq * P iq iy + 18 * M ip iy * M iq ip * M iq iq * P iq ip * P iy iq + 6 *
    M ip iy * M iq ip * M iy iq * P iq ip * P iq iq + 12 * M ip iy * M iq iq * M iy ip * P ip ip *
    P iq ip + 24 * M ip iy * M iq iq * M iy ip * P iq ip * P iq iq + 48 * M iq ip * M iq iq *
    M iq iy * P iq iq * P iy iq + 48 * M iq ip * M iq iq * M iy ip * P ip iq * P iq iy + 24 *
    M iq ip * M iq iq * M iy iq * P ip ip * P iq iy + 18 * M iq iq * M iq iy * M iy ip * P ip iq *
    P iq ip + 36 * M iq iq * M iq iy * M iy ip * P iq iq ^ 2 + 12 * M iq iq ^ 2 * M iy iq *
    P iq ip * P iq iy - 48 * C ip ip * C iq ip * C iq iq * C iq iy * M iy iq - 48 * C ip ip *
    C iq ip * M iq iq * M iy iq * P iq iy - 48 * C ip ip * C iq iq * M iq iq * M iy ip * P iq iy -
    24 * C ip ip * C iq iy * M iq ip * M iq iq * P iy iq - 24 * C ip ip * C iq iy * M iq ip *
    M iy iq * P ip ip - 18 * C ip ip * C iq iy * M iq iq * M iy iq * P iq ip - 24 * C ip ip *
    C iy iq * M iq ip * M iq iy * P iq iq - 24 * C ip ip ^ 2 * M iq iy * M iy ip * P iq iq - 12 *
    C ip iq * C ip iy * M iq ip * M iy ip * P iq ip - 24 * C ip iq * C iq ip * C iq iq * C iq iy *
    M iy ip - 24 * C ip iq * C iq ip * C iq iy * C iy ip * M iq iq - 24 * C ip iq * C iq ip *
    C iq iy * C iy iq * M iq ip - 24 * C ip iq * C iq ip * M ip ip * M iy ip * P iq iy - 24 *
    C ip iq * C iq ip * M iq ip * M iy ip * P ip iy - 72 * C ip iq * C iq ip * M iq iq * M iy ip *
    P iq iy - 12 * C ip iq * C iq ip * M iq iy * M iy ip * P ip ip - 12 * C ip iq * C iq ip *
    M iq iy * M iy ip * P iq iq - 48 * C ip iq * C iq ip ^ 2 * C iq iy * M iy iq - 24 * C ip iq *
    C iq iq * C iq iy * C iy ip * M iq ip - 12 * C ip iq * C iq iq * M iq iy * M iy ip * P iq ip -
    12 * C ip iq * C iy ip * M ip ip * M iq iy * P iq ip - 24 * C ip iy * C iq ip * C iq iq *
    C iy iq * M iq ip - 24 * C ip iy * C iq ip * M ip ip * M iq ip * P iy iq - 12 * C ip iy *
    C iq ip * M ip ip * M iy ip * P iq iq - 12 * C ip iy * C iq ip * M ip ip ^ 2 * P iy ip - 48 *
    C ip iy * C iq ip * M iq ip * M iy ip * P ip iq - 24 * C ip iy * C iq ip * M iq ip * M iy iq *
    P ip ip - 36 * C ip iy * C iq ip * M iq iq * M iy iq * P iq ip - 24 * C ip iy * C iq ip ^ 2 *
    C iq iq * M iy iq - 24 * C ip iy * C iq ip ^ 2 * C iy iq * M iq iq - 24 * C ip iy * C iq iq *
    M iq ip * M iy ip * P iq iq - 24 * C ip iy * C iq iq * M iq iq * M iy ip * P iq ip - 24 *
    C ip iy * C iy ip * M ip ip * M iq ip * P iq iq - 12 * C ip iy * C iy ip * M ip ip ^ 2 *
    P iq ip - 24 * C iq ip * C iq iq * C iq iy * C iy ip * M ip iq - 24 * C iq ip * C iq iq *
    M ip iq * M iy ip * P iq iy - 12 * C iq ip * C iq iq * M ip iy * M iy ip * P iq iq - 12 *
    C iq ip * C iq iq * M ip iy * M iy iq * P iq ip - 48 * C iq ip * C iq iq * M iq iq * M iy ip *
    P ip iy - 24 * C iq ip * C iq iq * M iq iy * M iy ip * P ip iq - 24 * C iq ip * C iq iy *
    M ip ip * M iy ip * P ip iq - 12 * C iq ip * C iq iy * M ip ip ^ 2 * P iy iq - 6 * C iq ip *
    C iq iy * M ip iq * M iq iq * P iy ip - 42 * C iq ip * C iq iy * M ip iq * M iy iq * P iq ip -
    60 * C iq ip * C iq iy * M iq iq * M iy iq * P iq iq - 24 * C iq ip * C iq iy * M iq iq ^ 2 *
    P iy iq - 12 * C iq ip * C iy ip * M ip ip * M ip iy * P ip ip - 12 * C iq ip * C iy ip *
    M ip ip * M ip iy * P iq iq - 24 * C iq ip * C iy ip * M ip ip * M iq iy * P ip iq - 24 *
    C iq ip * C iy ip * M ip iq * M iq iq * P iq iy - 24 * C iq ip * C iy iq * M ip ip * M iq ip *
    P ip iy - 6 * C iq ip * C iy iq * M ip iy * M iq iq * P iq ip - 24 * C iq ip * C iy iq *
    M iq iq * M iq iy * P iq iq - 24 * C iq ip * C iy iq * M iq iq ^ 2 * P iq iy - 24 *
    C iq ip ^ 2 * M ip ip * M iy iq * P ip iy - 24 * C iq ip ^ 2 * M ip iq * M iy iq * P iq iy -
    12 * C iq ip ^ 2 * M ip iy * M iy ip * P ip iq - 24 * C iq ip ^ 2 * M iq iq * M iy iq *
    P ip iy - 24 * C iq iq * C iq iy * M ip ip * M iq ip * P iy iq - 24 * C iq iq * C iq iy *
    M ip ip * M iy iq * P iq ip - 3 * C iq iq * C iq iy * M ip iq * M iq ip * P iy ip - 3 *
    C iq iq * C iq iy * M ip iq * M iy ip * P iq ip - 24 * C iq iq * C iq iy * M iq ip * M iy iq *
    P iq iq - 24 * C iq iq * C iy ip * M ip ip * M iq iq * P iq iy - 24 * C iq iq * C iy ip *
    M ip ip * M iq iy * P iq iq - 3 * C iq iq * C iy iq * M ip iy * M iq ip * P iq ip - 24 *
    C iq iq * C iy iq * M iq ip * M iq iq * P iq iy - 24 * C iq iq ^ 2 * M iq iy * M iy ip *
    P iq iq - 48 * C iq iy * C iy ip * M ip ip * M iq ip * P ip iq - 12 * C iq iy * C iy ip *
    M ip ip ^ 2 * P ip ip - 6 * C iq iy * C iy ip * M ip iq * M iq ip * P ip ip - 12 * C iq iy *
    C iy ip * M ip iq * M iq iq * P iq ip - 3 * C iq iy * C iy iq * M ip iq * M iq ip * P iq ip -
    12 * M ip ip * M ip iy * M iq ip * P iq ip * P iy iq - 8 * M ip ip * M ip iy * M iy ip *
    P ip ip * P iq ip - 4 * M ip ip * M ip iy * M iy ip * P iq ip * P iq iq - 24 * M ip ip *
    M iq ip * M iq iy * P iq iq * P iy iq - 24 * M ip ip * M iq iq * M iy iq * P iq ip * P iq iy -
    12 * M ip ip * M iq iy * M iy ip * P ip iq * P iq ip - 6 * M ip ip ^ 2 * M ip iy * P iq ip *
    P iy ip - 12 * M ip ip ^ 2 * M iq iy * P iq iq * P iy ip - 3 * M ip iq * M iq ip * M iy ip *
    P ip iy * P iq ip - 42 * M ip iq * M iq iq * M iy ip * P iq ip * P iq iy - 4 * M ip iq *
    M iq iy * M iy ip * P ip ip * P iq ip - 14 * M ip iq * M iq iy * M iy ip * P iq ip * P iq iq -
    12 * M ip iy * M iq ip * M iy ip * P ip ip * P iq iq - 6 * M ip iy * M iq ip * M iy ip *
    P ip iq * P iq ip - 6 * M ip iy * M iq ip * M iy ip * P iq iq ^ 2 - 12 * M ip iy * M iq ip *
    M iy iq * P ip ip * P iq ip - 6 * M ip iy * M iq iq * M iy iq * P iq ip ^ 2 - 48 * M iq ip *
    M iq iq * M iy ip * P ip ip * P ip iy - 48 * M iq ip * M iq iq * M iy iq * P iq iq * P iq iy -
    48 * M iq ip * M iq iy * M iy ip * P ip iq * P iq iq - 24 * M iq ip * M iq iy * M iy iq *
    P ip ip * P iq iq - 12 * M iq iq * M iq iy * M iy iq * P iq ip * P iq iq - 18 * M iq iq ^ 2 *
    M iy ip * P ip iy * P iq ip - 36 * M iq iq ^ 2 * M iy ip * P iq iq * P iq iy) / 192 + ci ν ^ 3 *
    rs ν l (-3) * (72 * C ip ip * C ip iq * M iq ip * M iy ip * P iq iy + 9 * C ip ip * C ip iy *
    M iq ip * M iy iq * P iq ip + 72 * C ip ip * C iq ip * M ip iq * M iy ip * P iq iy + 72 *
    C ip ip * C iq ip * M iq ip * M iy iq * P ip iy + 72 * C ip ip * C iq iy * M ip ip * M iy ip *
    P iq iq + 9 * C ip ip * C iy ip * M ip iq * M iq ip * P iq iy + 72 * C ip ip * C iy iq *
    M ip ip * M iq ip * P iq iy + 54 * C ip iq * C ip iy * M iq ip * M iy ip * P iq ip + 72 *
    C ip iq * C iq ip * M ip ip * M iy ip * P iq iy + 144 * C ip iq * C iq ip * M iq ip * M iy ip *
    P ip iy + 144 * C ip iq * C iq iy * M iq ip * M iy ip * P iq iq + 54 * C ip iq * C iq iy *
    M iq ip * M iy iq * P iq ip + 18 * C ip iq * C iy ip * M ip ip * M iq ip * P iq iy + 54 *
    C ip iq * C iy ip * M iq ip * M iq iq * P iq iy + 144 * C ip iq * C iy iq * M iq ip ^ 2 *
    P iq iy + 18 * C ip iy * C iq ip * M ip ip * M iy iq * P iq ip + 36 * C ip iy * C iq ip *
    M ip iq * M iy ip * P iq ip + 54 * C ip iy * C iq ip * M iq ip * M iy iq * P ip ip + 54 *
    C ip iy * C iq ip * M iq ip * M iy iq * P iq iq + 18 * C ip iy * C iy ip * M ip iq * M iq ip *
    P iq ip + 54 * C ip iy * C iy iq * M iq ip * M iq iq * P iq ip + 72 * C iq ip * C iq iy *
    M ip ip * M iy iq * P iq iq + 72 * C iq ip * C iq iy * M ip iq * M iy ip * P iq iq + 144 *
    C iq ip * C iq iy * M iq ip * M iy iq * P ip iq + 54 * C iq ip * C iy ip * M ip ip * M ip iq *
    P iq iy + 54 * C iq ip * C iy ip * M ip iq * M iq ip * P ip iy + 72 * C iq ip * C iy iq *
    M ip ip * M iq iq * P iq iy + 126 * C iq ip * C iy iq * M ip iq * M iq ip * P iq iy + 144 *
    C iq ip * C iy iq * M iq ip * M iq iq * P ip iy + 72 * C iq ip ^ 2 * M ip ip * M iy iq *
    P ip iy + 72 * C iq ip ^ 2 * M ip iq * M iy ip * P ip iy + 72 * C iq iq * C iq iy * M iq ip *
    M iy iq * P iq iq + 72 * C iq iq * C iy iq * M iq ip * M iq iq * P iq iy + 54 * C iq iy *
    C iy ip * M ip iq * M iq ip * P iq iq + 144 * C iq iy * C iy iq * M iq ip * M iq iq * P iq iq +
    54 * M ip ip * M ip iq * M iy ip * P iq ip * P iq iy + 54 * M ip ip * M iq ip * M iy iq *
    P ip iy * P iq ip + 72 * M ip ip * M iq iq * M iy ip * P ip iy * P iq ip + 144 * M ip ip *
    M iq iq * M iy ip * P iq iq * P iq iy + 32 * M ip iq * M iq ip * M iq iq * P iq iy * P iy ip +
    18 * M ip iq * M iq ip ^ 2 * P iq iy * P iy iq + 10 * M ip iy * M iq ip * M iy iq * P ip ip *
    P iq ip + 32 * M ip iy * M iq ip * M iy iq * P iq ip * P iq iq + 144 * M iq ip * M iq iq *
    M iy ip * P ip iq * P iq iy + 54 * M iq ip * M iq iq ^ 2 * P iq iy * P iy iq + 18 * M iq ip *
    M iq iy * M iy iq * P ip iq * P iq ip + 54 * M iq ip * M iq iy * M iy iq * P iq iq ^ 2 + 144 *
    M iq ip ^ 2 * M iy iq * P ip iy * P iq iq - 72 * C ip ip * C iq iy * M iq ip * M iy iq *
    P iq iq - 72 * C ip ip * C iy iq * M iq ip * M iq iq * P iq iy - 72 * C ip iq * C iq ip *
    M iq ip * M iy iq * P iq iy - 72 * C ip iq * C iq ip * M iq iq * M iy ip * P iq iy - 72 *
    C ip iq * C iq iq * M iq ip * M iy ip * P iq iy - 36 * C ip iq * C iq iy * M ip ip * M iy ip *
    P iq ip - 36 * C ip iy * C iq ip * M ip ip * M iy ip * P ip ip - 36 * C ip iy * C iq ip *
    M ip ip * M iy ip * P iq iq - 18 * C ip iy * C iq ip * M iq iq * M iy iq * P iq ip - 9 *
    C ip iy * C iq iq * M iq ip * M iy iq * P iq ip - 18 * C ip iy * C iy ip * M ip ip ^ 2 *
    P iq ip - 36 * C ip iy * C iy iq * M ip ip * M iq ip * P iq ip - 72 * C iq ip * C iq iq *
    M ip iq * M iy ip * P iq iy - 72 * C iq ip * C iq iq * M iq ip * M iy iq * P ip iy - 72 *
    C iq ip * C iq iy * M ip ip * M iy ip * P ip iq - 72 * C iq ip * C iq iy * M iq iq * M iy iq *
    P iq iq - 36 * C iq ip * C iy ip * M ip ip ^ 2 * P ip iy - 18 * C iq ip * C iy ip * M ip iq *
    M iq iq * P iq iy - 72 * C iq ip * C iy iq * M ip ip * M iq ip * P ip iy - 36 * C iq ip *
    C iy iq * M ip ip ^ 2 * P iq iy - 72 * C iq ip * C iy iq * M iq iq ^ 2 * P iq iy - 72 *
    C iq ip ^ 2 * M iq iq * M iy iq * P ip iy - 72 * C iq iq * C iq iy * M ip ip * M iy ip *
    P iq iq - 9 * C iq iq * C iy ip * M ip iq * M iq ip * P iq iy - 72 * C iq iq * C iy iq *
    M ip ip * M iq ip * P iq iy - 36 * C iq iy * C iy ip * M ip ip ^ 2 * P iq iq - 72 * C iq iy *
    C iy iq * M ip ip * M iq ip * P iq iq - 14 * M ip ip * M ip iq * M iq ip * P iq iy * P iy ip -
    12 * M ip ip * M ip iy * M iy ip * P ip ip * P iq ip - 24 * M ip ip * M ip iy * M iy ip *
    P iq ip * P iq iq - 36 * M ip ip * M iq ip * M iq iq * P iq iy * P iy iq - 144 * M ip ip *
    M iq ip * M iy ip * P ip iq * P iq iy - 72 * M ip ip * M iq ip * M iy ip * P ip iy * P iq iq -
    18 * M ip ip * M iq iy * M iy ip * P ip iq * P iq ip - 36 * M ip ip * M iq iy * M iy ip *
    P iq iq ^ 2 - 18 * M ip ip ^ 2 * M iq ip * P iq iy * P iy iq - 36 * M ip ip ^ 2 * M iy ip *
    P ip ip * P iq iy - 36 * M ip ip ^ 2 * M iy ip * P ip iy * P iq ip - 12 * M ip ip ^ 3 *
    P iq iy * P iy ip - 18 * M ip iq * M iq ip * M iy ip * P ip ip * P iq iy - 9 * M ip iq *
    M iq ip * M iy iq * P iq ip * P iq iy - 36 * M ip iq * M iq iq * M iy ip * P iq ip *
    P iq iy) / 576 + ci ν ^ 3 * rs ν l (-5) * (M ip iq * M iq ip * M iy ip * P ip iy * P iq ip + 3 *
    M ip iq * M iq ip * M iy ip * P iq iq * P iq iy + 3 * M iq ip * M iq iq * M iy iq * P ip iy *
    P iq ip + 8 * M iq ip * M iq iq * M iy iq * P iq iq * P iq iy - 2 * M ip ip * M iq ip *
    M iy iq * P ip iy * P iq ip - 4 * M ip ip * M iq ip * M iy iq * P iq iq * P iq iy -
    M ip ip ^ 2 * M iy ip * P ip iy * P iq ip - 2 * M ip ip ^ 2 * M iy ip * P iq iq *
    P iq iy) / 32 + ci ν ^ 3 * rs ν l 1 * (24 * C ip ip * C ip iq * C iq ip * C iy ip * M iq iy +
    24 * C ip ip * C ip iq * M iq ip * M iq iy * P iy ip + 48 * C ip ip * C ip iy * C iq ip *
    C iy ip * M iq iq + 24 * C ip ip * C iq ip * C iq iy * C iy ip * M ip iq + 24 * C ip ip *
    C iq ip * M ip iq * M iq iy * P iy ip + 24 * C ip ip * C iq ip * M ip iy * M iq ip * P iy iq +
    6 * C ip ip * C iq ip * M ip iy * M iy iq * P iq ip + 24 * C ip ip * C iq ip ^ 2 * C iy iq *
    M ip iy + 24 * C ip ip * C iq iy * M ip ip * M iq iq * P iy ip + 24 * C ip ip * C iq iy *
    M iq ip * M iq iq * P iy iq + 3 * C ip ip * C iy ip * M ip iq * M iq iy * P iq ip + 24 *
    C ip ip * C iy ip * M ip iy * M iq ip * P iq iq + 24 * C ip ip * C iy ip * M ip iy * M iq iq *
    P iq ip + 24 * C ip ip * C iy iq * M ip ip * M iq iy * P iq ip + 24 * C ip ip * C iy iq *
    M iq ip * M iq iy * P iq iq + 24 * C ip ip ^ 2 * C iq ip * C iy iq * M iq iy + 24 *
    C ip ip ^ 2 * C iq iy * C iy ip * M iq iq + 3 * C ip ip ^ 2 * M iq iy * M iy iq * P iq ip + 24 *
    C ip iq * C iq ip * M ip ip * M iq iy * P iy ip + 48 * C ip iq * C iq ip * M ip iy * M iq ip *
    P iy ip + 12 * C ip iq * C iq ip * M iq iy * M iy ip * P iq iq + 6 * C ip iq * C iq iq *
    M iq iy * M iy ip * P iq ip + 12 * C ip iq * C iq iy * M iq iq * M iy ip * P iq ip + 18 *
    C ip iq * C iy ip * M ip ip * M iq iy * P iq ip + 12 * C ip iq * C iy ip * M iq ip * M iq iq *
    P iq iy + 48 * C ip iq * C iy ip * M iq ip * M iq iy * P iq iq + 18 * C ip iq * C iy ip *
    M iq iq * M iq iy * P iq ip + 12 * C ip iq * C iy iq * M iq ip * M iq iy * P iq ip + 24 *
    C ip iy * C iq ip * M ip ip * M iq iq * P iy ip + 24 * C ip iy * C iq ip * M ip ip ^ 2 *
    P iy ip + 24 * C ip iy * C iq ip * M iq ip * M iq iq * P iy iq + 48 * C ip iy * C iy ip *
    M ip ip * M iq ip * P iq iq + 18 * C ip iy * C iy ip * M ip ip ^ 2 * P iq ip + 48 * C iq ip *
    C iq iq * C iq iy * C iy iq * M iq iq + 24 * C iq ip * C iq iq * M iq iy * M iy ip * P ip iq +
    6 * C iq ip * C iq iq * M iq iy * M iy iq * P ip ip + 18 * C iq ip * C iq iq * M iq iy *
    M iy iq * P iq iq + 24 * C iq ip * C iq iq ^ 2 * C iy iq * M iq iy + 24 * C iq ip * C iq iy *
    M ip ip * M ip iq * P iy ip + 24 * C iq ip * C iq iy * M ip ip * M iq iq * P iy iq + 24 *
    C iq ip * C iq iy * M iq iq * M iy ip * P ip iq + 12 * C iq ip * C iq iy * M iq iq * M iy iq *
    P ip ip + 12 * C iq ip * C iq iy * M iq iq * M iy iq * P iq iq + 12 * C iq ip * C iy ip *
    M ip ip * M ip iy * P ip ip + 18 * C iq ip * C iy ip * M ip iq * M ip iy * P iq ip + 18 *
    C iq ip * C iy ip * M ip iq * M iq iy * P ip ip + 18 * C iq ip * C iy ip * M ip iq * M iq iy *
    P iq iq + 24 * C iq ip * C iy ip * M ip iy * M iq iq * P ip ip + 48 * C iq ip * C iy ip *
    M ip iy * M iq iq * P iq iq + 72 * C iq ip * C iy ip * M iq iq * M iq iy * P ip iq + 12 *
    C iq ip * C iy ip * M iq iq ^ 2 * P ip iy + 36 * C iq ip * C iy iq * M ip ip * M ip iy *
    P iq ip + 24 * C iq ip * C iy iq * M ip ip * M iq iy * P iq iq + 24 * C iq ip * C iy iq *
    M ip iy * M iq ip * P iq iq + 24 * C iq ip * C iy iq * M iq ip * M iq iq * P ip iy + 48 *
    C iq ip * C iy iq * M iq ip * M iq iy * P ip iq + 12 * C iq ip * C iy iq * M iq iq * M iq iy *
    P ip ip + 12 * C iq ip * C iy iq * M iq iq ^ 2 * P iq iy + 24 * C iq ip ^ 2 * M ip ip *
    M ip iy * P iy iq + 24 * C iq ip ^ 2 * M ip iq * M ip iy * P iy ip + 12 * C iq ip ^ 2 *
    M iq iy * M iy iq * P ip iq + 24 * C iq iq * C iq iy * M iq iq * M iy ip * P ip ip + 18 *
    C iq iq * C iq iy * M iq iq * M iy iq * P iq ip + 24 * C iq iq * C iy ip * M iq ip * M iq iq *
    P ip iy + 18 * C iq iq * C iy ip * M iq iq ^ 2 * P iq iy + 24 * C iq iq * C iy iq * M iq ip *
    M iq iy * P ip ip + 18 * C iq iq * C iy iq * M iq iq * M iq iy * P iq ip + 24 * C iq iq ^ 2 *
    C iq iy * C iy ip * M iq iq + 3 * C iq iq ^ 2 * M iq iy * M iy iq * P iq ip + 12 * C iq iy *
    C iy ip * M ip ip * M ip iq * P iq ip + 24 * C iq iy * C iy ip * M ip iq * M iq ip * P iq iq +
    48 * C iq iy * C iy ip * M iq ip * M iq iq * P ip iq + 24 * C iq iy * C iy iq * M iq ip *
    M iq iq * P ip ip + 12 * C iq iy * C iy iq * M iq iq ^ 2 * P iq ip + 18 * M ip ip * M ip iq *
    M iq iy * P iq ip * P iy ip + 18 * M ip ip * M ip iy * M iq ip * P iq ip * P iy iq + 24 *
    M ip ip * M ip iy * M iq iq * P iq ip * P iy ip + 12 * M ip ip * M ip iy * M iy ip * P ip ip *
    P iq ip + 6 * M ip ip * M ip iy * M iy iq * P iq ip ^ 2 + 48 * M ip ip * M iq iq * M iq iy *
    P iq iq * P iy ip + 12 * M ip ip * M iq iy * M iy ip * P ip ip ^ 2 + 4 * M ip iq * M iq iy *
    M iy ip * P iq ip * P iq iq + 24 * M ip iy * M iq ip * M iy ip * P ip ip * P iq iq + 12 *
    M ip iy * M iq ip * M iy iq * P iq ip * P iq iq + 48 * M ip iy * M iq ip ^ 2 * P iq iq *
    P iy iq + 48 * M iq ip * M iq iq * M iq iy * P ip iq * P iy ip + 24 * M iq ip * M iq iq *
    M iy ip * P ip ip * P ip iy + 12 * M iq ip * M iq iq * M iy iq * P ip iy * P iq ip + 48 *
    M iq ip * M iq iy * M iy ip * P ip ip * P ip iq + 12 * M iq ip * M iq iy * M iy iq * P ip ip *
    P iq iq + 6 * M iq ip * M iq iy * M iy iq * P ip ip ^ 2 + 6 * M iq ip * M iq iy * M iy iq *
    P ip iq * P iq ip + 12 * M iq iq * M iq iy * M iy ip * P ip iq * P iq ip + 4 * M iq iq *
    M iq iy * M iy iq * P ip ip * P iq ip + 12 * M iq iq ^ 2 * M iy ip * P ip ip * P iq iy + 6 *
    M iq iq ^ 2 * M iy iq * P iq ip * P iq iy - 6 * C ip ip * C ip iq * M iq iy * M iy ip *
    P iq ip - 48 * C ip ip * C iq ip * C iq iq * C iy iq * M iq iy - 48 * C ip ip * C iq ip *
    C iq iy * C iy iq * M iq iq - 24 * C ip ip * C iq ip * M iq iy * M iy ip * P ip iq - 6 *
    C ip ip * C iq ip * M iq iy * M iy iq * P ip ip - 18 * C ip ip * C iq ip * M iq iy * M iy iq *
    P iq iq - 48 * C ip ip * C iq iq * C iq iy * C iy ip * M iq iq - 6 * C ip ip * C iq iq *
    M iq iy * M iy iq * P iq ip - 24 * C ip ip * C iq iy * M iq iq * M iy ip * P ip ip - 18 *
    C ip ip * C iq iy * M iq iq * M iy iq * P iq ip - 24 * C ip ip * C iy ip * M iq ip * M iq iq *
    P ip iy - 18 * C ip ip * C iy ip * M iq iq ^ 2 * P iq iy - 24 * C ip ip * C iy iq * M iq ip *
    M iq iy * P ip ip - 18 * C ip ip * C iy iq * M iq iq * M iq iy * P iq ip - 24 * C ip iq *
    C ip iy * C iq ip * C iy ip * M iq ip - 24 * C ip iq * C iq ip * C iq iq * C iy ip * M iq iy -
    24 * C ip iq * C iq ip * C iq iy * C iy ip * M ip ip - 72 * C ip iq * C iq ip * C iq iy *
    C iy ip * M iq iq - 12 * C ip iq * C iq ip * M ip iy * M iy ip * P iq ip - 24 * C ip iq *
    C iq ip * M iq ip * M iq iy * P iy iq - 24 * C ip iq * C iq ip * M iq iq * M iq iy * P iy ip -
    36 * C ip iq * C iq ip * M iq iy * M iy ip * P ip ip - 12 * C ip iq * C iq ip * M iq iy *
    M iy iq * P iq ip - 48 * C ip iq * C iq ip ^ 2 * C iy iq * M iq iy - 24 * C ip iq * C iq iq *
    M iq ip * M iq iy * P iy ip - 12 * C ip iq * C iy ip * M ip iy * M iq ip * P iq ip - 48 *
    C ip iy * C iq ip * C iq iq * C iy ip * M iq iq - 24 * C ip iy * C iq ip * M ip ip * M iq ip *
    P iy iq - 24 * C ip iy * C iq ip * M ip ip * M iy ip * P ip ip - 12 * C ip iy * C iq ip *
    M ip ip * M iy iq * P iq ip - 24 * C ip iy * C iq ip * M iq iq * M iy ip * P ip ip - 12 *
    C ip iy * C iq ip * M iq iq * M iy iq * P iq ip - 24 * C ip iy * C iq ip ^ 2 * C iy iq *
    M ip ip - 24 * C ip iy * C iq ip ^ 2 * C iy iq * M iq iq - 3 * C ip iy * C iy ip * M ip iq *
    M iq ip * P iq ip - 48 * C ip iy * C iy ip * M iq ip * M iq iq * P ip ip - 18 * C ip iy *
    C iy ip * M iq iq ^ 2 * P iq ip - 24 * C iq ip * C iq iq * C iq iy * C iy ip * M ip iq - 24 *
    C iq ip * C iq iq * M ip iq * M iq iy * P iy ip - 24 * C iq ip * C iq iq * M ip iy * M iq ip *
    P iy iq - 6 * C iq ip * C iq iq * M ip iy * M iy iq * P iq ip - 24 * C iq ip * C iq iy *
    M ip iq * M iq iq * P iy ip - 24 * C iq ip * C iq iy * M ip iq * M iy ip * P ip ip - 12 *
    C iq ip * C iq iy * M ip iq * M iy iq * P iq ip - 24 * C iq ip * C iq iy * M iq iq ^ 2 *
    P iy iq - 12 * C iq ip * C iy ip * M ip ip * M ip iq * P iq iy - 12 * C iq ip * C iy ip *
    M ip ip * M ip iy * P iq iq - 24 * C iq ip * C iy ip * M ip ip * M iq iq * P ip iy - 24 *
    C iq ip * C iy ip * M ip ip * M iq iy * P ip iq - 24 * C iq ip * C iy ip * M ip ip ^ 2 *
    P ip iy - 24 * C iq ip * C iy ip * M ip iq * M iq ip * P ip iy - 24 * C iq ip * C iy ip *
    M ip iq * M iq iq * P iq iy - 48 * C iq ip * C iy ip * M ip iy * M iq ip * P ip iq - 42 *
    C iq ip * C iy iq * M ip iq * M iq iy * P iq ip - 24 * C iq ip * C iy iq * M ip iy * M iq ip *
    P ip ip - 36 * C iq ip * C iy iq * M ip iy * M iq iq * P iq ip - 60 * C iq ip * C iy iq *
    M iq iq * M iq iy * P iq iq - 24 * C iq ip ^ 2 * C iq iq * C iy iq * M ip iy - 24 *
    C iq ip ^ 2 * C iq iy * C iy iq * M ip iq - 24 * C iq ip ^ 2 * M ip iy * M iq iq * P iy iq -
    24 * C iq ip ^ 2 * M ip iy * M iy ip * P ip iq - 12 * C iq ip ^ 2 * M ip iy * M iy iq *
    P ip ip - 12 * C iq ip ^ 2 * M ip iy * M iy iq * P iq iq - 24 * C iq iq * C iq iy * M ip ip *
    M iq iq * P iy ip - 24 * C iq iq * C iq iy * M iq ip * M iq iq * P iy iq - 3 * C iq iq *
    C iy ip * M ip iq * M iq iy * P iq ip - 24 * C iq iq * C iy ip * M ip iy * M iq ip * P iq iq -
    24 * C iq iq * C iy ip * M ip iy * M iq iq * P iq ip - 24 * C iq iq * C iy iq * M ip ip *
    M iq iy * P iq ip - 24 * C iq iq * C iy iq * M iq ip * M iq iy * P iq iq - 42 * C iq iy *
    C iy ip * M ip iq * M iq iq * P iq ip - 36 * C iq iy * C iy ip * M iq iq ^ 2 * P iq iq - 24 *
    C iq iy * C iy iq * M ip ip * M iq iq * P iq ip - 48 * C iq iy * C iy iq * M iq ip * M iq iq *
    P iq iq - 24 * M ip ip * M ip iy * M iq ip * P iq iq * P iy ip - 24 * M ip ip * M iq ip *
    M iq iq * P ip iy * P iy ip - 48 * M ip ip * M iq ip * M iq iy * P ip iq * P iy ip - 12 *
    M ip ip * M iq iq ^ 2 * P iq iy * P iy ip - 18 * M ip ip * M iq iy * M iy ip * P ip iq *
    P iq ip - 12 * M ip ip * M iq iy * M iy iq * P iq ip * P iq iq - 12 * M ip ip ^ 2 * M ip iy *
    P iq ip * P iy ip - 12 * M ip ip ^ 2 * M iq iy * P ip ip * P iy ip - 6 * M ip iq * M iq ip *
    M iq iy * P ip ip * P iy ip - 3 * M ip iq * M iq ip * M iq iy * P iq ip * P iy iq - 12 *
    M ip iq * M iq iq * M iq iy * P iq ip * P iy ip - 10 * M ip iq * M iq iy * M iy ip * P ip ip *
    P iq ip - 6 * M ip iq * M iq iy * M iy iq * P iq ip ^ 2 - 24 * M ip iy * M iq iq * M iy ip *
    P ip ip * P iq ip - 12 * M ip iy * M iq iq * M iy iq * P iq ip ^ 2 - 18 * M iq ip *
    M iq iq ^ 2 * P iq iy * P iy iq - 48 * M iq ip * M iq iy * M iy ip * P ip iq * P iq iq - 18 *
    M iq ip * M iq iy * M iy iq * P iq iq ^ 2 - 48 * M iq ip ^ 2 * M iq iq * P ip iy * P iy iq -
    48 * M iq iq * M iq iy * M iy ip * P ip ip * P iq iq - 16 * M iq iq * M iq iy * M iy iq *
    P iq ip * P iq iq) / 192 + ci ν ^ 3 * rs ν l 3 * (24 * C ip ip * C iq ip * M ip iq * M iq iy *
    P iy ip + 48 * C ip ip * C iq ip * M ip iy * M iq iq * P iy ip + 24 * C ip ip ^ 2 * M iq iq *
    M iq iy * P iy ip + 12 * C ip iq * C iq iy * M iq ip * M iq iq * P iy ip + 12 * C ip iq *
    C iy ip * M iq iq * M iq iy * P iq ip + 24 * C ip iy * C iq ip * M iq ip * M iq iq * P iy iq +
    12 * C ip iy * C iq ip * M iq iq ^ 2 * P iy ip + 24 * C ip iy * C iq iq * M iq ip * M iq iq *
    P iy ip + 24 * C ip iy * C iy ip * M iq ip * M iq iq * P ip ip + 12 * C ip iy * C iy iq *
    M iq ip * M iq iq * P iq ip + 48 * C iq ip * C iq iq * M iq iq * M iq iy * P iy iq + 12 *
    C iq ip * C iq iy * M iq iq ^ 2 * P iy iq + 24 * C iq ip * C iy ip * M iq iq * M iq iy *
    P ip iq + 12 * C iq ip * C iy iq * M iq iq * M iq iy * P ip ip + 12 * C iq ip * C iy iq *
    M iq iq * M iq iy * P iq iq + 18 * C iq iq * C iq iy * M iq iq ^ 2 * P iy ip + 24 * C iq iq *
    C iy ip * M iq iq * M iq iy * P ip ip + 18 * C iq iq * C iy iq * M iq iq * M iq iy * P iq ip +
    24 * C iq iq ^ 2 * M iq iq * M iq iy * P iy ip + 12 * C iq iy * C iy ip * M iq iq ^ 2 *
    P ip ip + 6 * C iq iy * C iy iq * M iq iq ^ 2 * P iq ip + 12 * M ip ip * M ip iq * M iq iy *
    P iq ip * P iy ip + 48 * M ip ip * M ip iy * M iq ip * P iq iq * P iy ip + 12 * M ip ip *
    M iq ip * M iq iq * P ip iy * P iy ip + 18 * M ip ip ^ 2 * M ip iy * P iq ip * P iy ip + 8 *
    M ip iq * M iq ip * M iq iq * P iq iy * P iy ip + 24 * M ip iq * M iq ip * M iq iy * P iq iq *
    P iy ip + 24 * M iq ip * M iq iq * M iq iy * P ip ip * P iy iq + 48 * M iq ip * M iq iq *
    M iq iy * P ip iq * P iy ip + 6 * M iq ip * M iq iq ^ 2 * P ip iy * P iy ip + 12 * M iq iq *
    M iq iy * M iy ip * P ip ip ^ 2 + 6 * M iq iq * M iq iy * M iy ip * P ip iq * P iq ip + 8 *
    M iq iq * M iq iy * M iy iq * P ip ip * P iq ip + 4 * M iq iq * M iq iy * M iy iq * P iq ip *
    P iq iq + 12 * M iq iq ^ 2 * M iq iy * P iq ip * P iy iq + 4 * M iq iq ^ 3 * P iq iy * P iy ip -
    24 * C ip ip * C ip iy * M iq ip * M iq iq * P iy ip - 48 * C ip ip * C iq ip * M iq iq *
    M iq iy * P iy iq - 48 * C ip ip * C iq iq * M iq iq * M iq iy * P iy ip - 18 * C ip ip *
    C iq iy * M iq iq ^ 2 * P iy ip - 24 * C ip ip * C iy ip * M iq iq * M iq iy * P ip ip - 18 *
    C ip ip * C iy iq * M iq iq * M iq iy * P iq ip - 24 * C ip iq * C iq ip * M ip ip * M iq iy *
    P iy ip - 24 * C ip iq * C iq ip * M ip iy * M iq ip * P iy ip - 72 * C ip iq * C iq ip *
    M iq iq * M iq iy * P iy ip - 24 * C ip iy * C iq ip * M ip ip * M iq iq * P iy ip - 24 *
    C ip iy * C iq ip * M ip ip ^ 2 * P iy ip - 24 * C ip iy * C iq ip * M ip iq * M iq ip *
    P iy ip - 24 * C iq ip * C iq iq * M ip iq * M iq iy * P iy ip - 48 * C iq ip * C iq iq *
    M ip iy * M iq iq * P iy ip - 12 * C iq ip * C iq iy * M ip ip * M ip iq * P iy ip - 24 *
    C iq ip * C iq iy * M ip iq * M iq iq * P iy ip - 24 * C iq ip * C iy ip * M ip ip * M ip iy *
    P ip ip - 24 * C iq ip * C iy ip * M ip iq * M iq iy * P ip ip - 24 * C iq ip * C iy ip *
    M ip iy * M iq iq * P ip ip - 12 * C iq ip * C iy iq * M ip ip * M ip iy * P iq ip - 12 *
    C iq ip * C iy iq * M ip iq * M iq iy * P iq ip - 12 * C iq ip * C iy iq * M ip iy * M iq iq *
    P iq ip - 24 * C iq ip ^ 2 * M ip ip * M ip iy * P iy iq - 24 * C iq ip ^ 2 * M ip iq *
    M iq iy * P iy iq - 24 * C iq ip ^ 2 * M ip iy * M iq iq * P iy iq - 24 * M ip ip * M iq iq *
    M iq iy * P iq ip * P iy iq - 3 * M ip iq * M ip iy * M iq ip * P iq ip * P iy ip - 42 *
    M ip iq * M iq iq * M iq iy * P iq ip * P iy ip - 48 * M ip iy * M iq ip * M iq iq * P ip ip *
    P iy ip - 18 * M ip iy * M iq iq ^ 2 * P iq ip * P iy ip - 48 * M iq ip * M iq iq * M iq iy *
    P iq iq * P iy iq - 36 * M iq iq ^ 2 * M iq iy * P iq iq * P iy ip) / 192 + ci ν ^ 3 *
    rs ν l 5 * (4 * M ip iy * M iq ip * M iq iq * P ip ip * P iy ip + 2 * M ip iy * M iq ip *
    M iq iq * P iq ip * P iy iq + 2 * M iq iq ^ 2 * M iq iy * P ip ip * P iy ip + M iq iq ^ 2 *
    M iq iy * P iq ip * P iy iq) / 32 + ci ν ^ 4 * (288 * C ip ip * C ip iq * C iq ip * C iq iq *
    M iq ip + 720 * C ip ip * C ip iq * C iq ip ^ 2 * M iq iq + 18 * C ip ip * C iq ip * M ip iq *
    M iq ip * P ip ip + 54 * C ip ip * C iq ip * M ip iq * M iq ip * P iq iq + 630 * C ip ip *
    C iq ip * M ip iq * M iq iq * P iq ip + 108 * C ip ip * C iq ip * M iq iq ^ 2 * P iq iq + 288 *
    C ip ip * C iq ip ^ 2 * C iq iq * M ip iq + 288 * C ip ip * C iq iq * M ip ip * M iq iq *
    P iq ip + 18 * C ip ip * C iq iq * M ip iq * M iq ip * P iq ip + 576 * C ip ip * C iq iq *
    M iq ip * M iq iq * P iq iq + 432 * C ip ip ^ 2 * C iq ip * C iq iq * M iq iq + 144 *
    C ip ip ^ 2 * M ip ip * M iq ip * P iq iq + 144 * C ip ip ^ 2 * M iq ip * M iq iq * P ip ip +
    126 * C ip ip ^ 2 * M iq iq ^ 2 * P iq ip + 36 * C ip iq * C iq ip * M ip ip * M iq ip *
    P ip ip + 144 * C ip iq * C iq ip * M ip ip * M iq iq * P iq ip + 36 * C ip iq * C iq ip *
    M ip ip ^ 2 * P iq ip + 1044 * C ip iq * C iq ip * M iq ip * M iq iq * P iq iq + 144 * C ip iq *
    C iq ip ^ 3 * M ip iq + 198 * C ip iq * C iq iq * M ip ip * M iq ip * P iq ip + 54 * C ip iq *
    C iq iq * M iq ip * M iq iq * P iq ip + 144 * C ip iq ^ 2 * C iq ip ^ 2 * M iq ip + 198 *
    C iq ip * C iq iq * M ip ip * M ip iq * P iq ip + 72 * C iq ip * C iq iq * M ip ip ^ 2 *
    P iq iq + 576 * C iq ip * C iq iq * M iq ip * M iq iq * P ip iq + 108 * C iq ip * C iq iq *
    M iq iq ^ 2 * P ip ip + 144 * C iq ip * C iq iq ^ 3 * M iq iq + 72 * C iq ip ^ 2 * M ip ip ^ 2 *
    P ip iq + 108 * C iq ip ^ 2 * M ip iq * M iq iq * P ip ip + 252 * C iq ip ^ 2 * M ip iq *
    M iq iq * P iq iq + 180 * C iq ip ^ 2 * M ip iq ^ 2 * P iq ip + 504 * C iq ip ^ 2 *
    M iq iq ^ 2 * P ip iq + 144 * C iq iq ^ 2 * M ip ip * M iq ip * P iq iq + 144 * C iq iq ^ 2 *
    M iq ip * M iq iq * P ip ip + 126 * C iq iq ^ 2 * M iq iq ^ 2 * P iq ip + 8 * M ip ip *
    M ip iq * M iq ip * P ip ip * P iq ip + 4 * M ip ip * M ip iq * M iq ip * P iq ip * P iq iq +
    216 * M ip ip * M ip iq * M iq iq * P iq ip ^ 2 + 72 * M ip ip * M iq ip * M iq iq *
    P ip ip ^ 2 + 576 * M ip ip * M iq ip ^ 2 * P ip iq * P iq iq + 216 * M ip ip * M iq iq ^ 2 *
    P iq ip * P iq iq + 72 * M ip ip ^ 2 * M iq ip * P ip ip * P iq iq + 216 * M ip ip ^ 2 *
    M iq ip * P ip iq * P iq ip + 36 * M ip ip ^ 2 * M iq ip * P iq iq ^ 2 + 48 * M ip ip ^ 3 *
    P ip ip * P iq ip + 24 * M ip ip ^ 3 * P iq ip * P iq iq + 272 * M ip iq * M iq ip * M iq iq *
    P iq ip * P iq iq + 72 * M ip iq * M iq ip ^ 2 * P iq iq ^ 2 + 9 * M ip iq ^ 2 * M iq ip *
    P iq ip ^ 2 + 36 * M iq ip * M iq iq ^ 2 * P ip ip ^ 2 + 288 * M iq ip * M iq iq ^ 2 * P ip iq *
    P iq ip + 216 * M iq ip * M iq iq ^ 2 * P iq iq ^ 2 + 576 * M iq ip ^ 2 * M iq iq * P ip ip *
    P ip iq + 24 * M iq iq ^ 3 * P ip ip * P iq ip - 198 * C ip ip * C ip iq * M ip ip * M iq ip *
    P iq ip - 54 * C ip ip * C ip iq * M iq ip * M iq iq * P iq ip - 432 * C ip ip * C iq ip *
    C iq iq ^ 2 * M iq iq - 198 * C ip ip * C iq ip * M ip ip * M ip iq * P iq ip - 72 * C ip ip *
    C iq ip * M ip ip ^ 2 * P iq iq - 576 * C ip ip * C iq ip * M iq ip * M iq iq * P ip iq - 108 *
    C ip ip * C iq ip * M iq iq ^ 2 * P ip ip - 288 * C ip ip * C iq iq * M ip ip * M iq ip *
    P iq iq - 288 * C ip ip * C iq iq * M iq ip * M iq iq * P ip ip - 252 * C ip ip * C iq iq *
    M iq iq ^ 2 * P iq ip - 144 * C ip ip ^ 2 * C ip iq * C iq ip * M iq ip - 144 * C ip ip ^ 2 *
    C iq ip ^ 2 * M ip iq - 144 * C ip ip ^ 2 * M ip ip * M iq iq * P iq ip - 9 * C ip ip ^ 2 *
    M ip iq * M iq ip * P iq ip - 288 * C ip ip ^ 2 * M iq ip * M iq iq * P iq iq - 144 *
    C ip ip ^ 3 * C iq ip * M iq iq - 144 * C ip iq * C iq ip * C iq iq ^ 2 * M iq ip - 252 *
    C ip iq * C iq ip * M ip ip * M iq ip * P iq iq - 684 * C ip iq * C iq ip * M iq ip * M iq iq *
    P ip ip - 576 * C ip iq * C iq ip * M iq ip ^ 2 * P ip iq - 108 * C ip iq * C iq ip *
    M iq iq ^ 2 * P iq ip - 720 * C ip iq * C iq ip ^ 2 * C iq iq * M iq iq - 180 * C ip iq ^ 2 *
    M iq ip ^ 2 * P iq ip - 18 * C iq ip * C iq iq * M ip iq * M iq ip * P ip ip - 54 * C iq ip *
    C iq iq * M ip iq * M iq ip * P iq iq - 630 * C iq ip * C iq iq * M ip iq * M iq iq * P iq ip -
    108 * C iq ip * C iq iq * M iq iq ^ 2 * P iq iq - 144 * C iq ip ^ 2 * C iq iq ^ 2 * M ip iq -
    108 * C iq ip ^ 2 * M ip ip * M ip iq * P ip ip - 252 * C iq ip ^ 2 * M ip ip * M ip iq *
    P iq iq - 720 * C iq ip ^ 2 * M ip ip * M iq iq * P ip iq - 612 * C iq ip ^ 2 * M ip iq *
    M iq ip * P ip iq - 144 * C iq iq ^ 2 * M ip ip * M iq iq * P iq ip - 9 * C iq iq ^ 2 *
    M ip iq * M iq ip * P iq ip - 288 * C iq iq ^ 2 * M iq ip * M iq iq * P iq iq - 540 * M ip ip *
    M iq ip * M iq iq * P ip iq * P iq ip - 216 * M ip ip * M iq ip * M iq iq * P iq iq ^ 2 - 36 *
    M ip ip ^ 2 * M ip iq * P iq ip ^ 2 - 72 * M ip ip ^ 2 * M iq iq * P ip ip * P iq ip - 144 *
    M ip ip ^ 2 * M iq iq * P iq ip * P iq iq - 284 * M ip iq * M iq ip * M iq iq * P ip ip *
    P iq ip - 36 * M ip iq * M iq ip ^ 2 * P ip ip * P iq iq - 36 * M ip iq * M iq ip ^ 2 *
    P ip iq * P iq ip - 144 * M ip iq * M iq iq ^ 2 * P iq ip ^ 2 - 216 * M iq ip * M iq iq ^ 2 *
    P ip ip * P iq iq - 1152 * M iq ip ^ 2 * M iq iq * P ip iq * P iq iq - 96 * M iq iq ^ 3 *
    P iq ip * P iq iq) / 2304 + rs ν l (-1) * rs ν l 1 * rs ν l 3 ^ 2 * (C iq iy * C iy iy *
    M iy iy ^ 2 * P iy ip - C ip ip * C iq iy * M iy iy ^ 2 * P iy ip - M iq iy * M iy ip *
    M iy iy * P ip iy * P iy ip) + rs ν l (-1) * rs ν l 1 ^ 2 * rs ν l 3 * (C iq iy * C iy ip *
    M iy iy ^ 2 * P iy iy + C iq iy * C iy iy * M iy iy ^ 2 * P iy ip + M iq iy * M iy ip *
    M iy iy * P iy iy ^ 2 + M iq iy * M iy iy ^ 2 * P iy ip * P iy iy - C ip ip * C iq iy *
    M iy iy ^ 2 * P iy ip - C iq iy * C iy ip * M ip iy * M iy iy * P iy ip - M ip iy * M iq iy *
    M iy ip * P iy ip * P iy iy - M iq iy * M iy ip * M iy iy * P ip iy * P iy ip) + rs ν l (-1) *
    rs ν l 1 ^ 3 * (C ip ip * C iq iy * M iq ip * M iy iy * P iy iq + C ip ip * C iq iy * M iq iy *
    M iy ip * P iy iq + 2 * C ip ip * C iy ip * M iq iy * M iy ip * P ip iy + C ip ip * C iy iq *
    M iq ip * M iq iy * P iy iy + C ip ip ^ 2 * C iq iy * C iy ip * M iy iy + C ip ip ^ 2 *
    M iq iy * M iy ip * P iy iy + C iq iq * C iq iy * M iq ip * M iy iy * P iy iq + C iq iq *
    C iq iy * M iq iy * M iy ip * P iy iq + C iq iq * C iy iq * M iq ip * M iq iy * P iy iy +
    C iq iy * C iy ip * C iy iy ^ 2 * M iy iy + C iq iy * C iy ip * M iq ip * M iy iy * P ip iq +
    C iq iy * C iy ip * M iq iy * M iy ip * P ip iq + C iq iy * C iy iq * M iq ip * M iq iy *
    P iy iq + C iy ip * C iy iq * M iq ip * M iq iy * P ip iy + 2 * C iy ip * C iy iy * M iq iy *
    M iy iy * P iy iy + C iy iy ^ 2 * M iq iy * M iy ip * P iy iy + M iq ip * M iq iy * M iy ip *
    P ip iq * P iy iy + M iq ip * M iq iy * M iy ip * P ip iy * P iy iq - 2 * C ip ip * C iq iy *
    C iy ip * C iy iy * M iy iy - 2 * C ip ip * C iy ip * M iq iy * M iy iy * P iy iy - 2 *
    C ip ip * C iy iy * M iq iy * M iy ip * P iy iy - C ip iy * C iq iy * C iy ip ^ 2 * M iy iy -
    2 * C ip iy * C iy ip * M iq iy * M iy ip * P iy iy - 2 * C iq iy * C iy ip * M iq iy *
    M iy iy * P iy iq - 2 * C iq iy * C iy iy * M iq ip * M iy iy * P iy iq - 2 * C iq iy *
    C iy iy * M iq iy * M iy ip * P iy iq - C iy ip * C iy iq * M iq iy ^ 2 * P iy iy - 2 *
    C iy ip * C iy iy * M iq iy * M iy ip * P ip iy - C iy ip ^ 2 * M iq iy * M iy iy * P ip iy -
    2 * C iy iq * C iy iy * M iq ip * M iq iy * P iy iy - 2 * M iq ip * M iq iy * M iy iy *
    P iy iq * P iy iy - M iq iy ^ 2 * M iy ip * P iy iq * P iy iy) + rs ν l (-1) ^ 2 * rs ν l 1 *
    rs ν l 3 * (C iq iy * C iy iy * M iy iy ^ 2 * P iy ip - C ip ip * C iq iy * M iy iy ^ 2 *
    P iy ip - C ip iy * C iq iy * M iy ip * M iy iy * P iy ip - C iq iy * C iy ip * M ip iy *
    M iy ip * P iy iy - C iq iy * C iy ip * M ip iy * M iy iy * P iy ip - C iq iy * C iy iq *
    M iq iy * M iy iy * P iy ip - M ip iy * M iq iy * M iy ip * P iy ip * P iy iy) +
    rs ν l (-1) ^ 2 * rs ν l 1 ^ 2 * (C ip ip * C ip iy * C iq iy * C iy ip * M iy ip + C ip ip *
    C iq iy * C iy ip * C iy iq * M iq iy + C ip ip * C iq iy * M iq ip * M iy iy * P iy iq +
    C ip ip * C iq iy * M iq iy * M iy ip * P iy iq + C ip ip * C iy ip * M iq iy * M iy ip *
    P ip iy + C ip ip * C iy iq * M iq ip * M iq iy * P iy iy + C ip ip ^ 2 * C iq iy * C iy ip *
    M iy iy + C ip ip ^ 2 * M iq iy * M iy ip * P iy iy + C ip iy * C iq iy * M iq ip * M iy ip *
    P iy iq + C iq iq * C iq iy * M iq ip * M iy iy * P iy iq + C iq iq * C iy iq * M iq ip *
    M iq iy * P iy iy + C iq iy * C iy ip * C iy iy ^ 2 * M iy iy + C iq iy * C iy ip * M iq ip *
    M iy iy * P ip iq + C iq iy * C iy ip * M iy iy ^ 2 * P iy iy + 2 * C iq iy * C iy iq *
    M iq ip * M iq iy * P iy iq + C iq iy * C iy iy * M iy ip * M iy iy * P iy iy + C iy ip *
    C iy iq * M iq ip * M iq iy * P ip iy + C iy ip * C iy iy * M iq iy * M iy iy * P iy iy +
    C iy iy ^ 2 * M iq iy * M iy ip * P iy iy + M iq ip * M iq iy * M iy ip * P ip iq * P iy iy +
    M iq iy * M iy ip * M iy iy * P iy iy ^ 2 - 2 * C ip ip * C iq iy * C iy ip * C iy iy *
    M iy iy - C ip ip * C iq iy * M iy ip * M iy iy * P iy iy - C ip ip * C iy ip * M iq iy *
    M iy iy * P iy iy - 2 * C ip ip * C iy iy * M iq iy * M iy ip * P iy iy - C ip iy * C iq iy *
    C iy ip * C iy iy * M iy ip - C ip iy * C iq iy * C iy ip ^ 2 * M iy iy - C ip iy * C iy ip *
    M iq iy * M iy ip * P iy iy - C iq iy * C iy ip * C iy iq * C iy iy * M iq iy - C iq iy *
    C iy ip * M iq iy * M iy iy * P iy iq - C iq iy * C iy ip * M iy ip * M iy iy * P ip iy -
    C iq iy * C iy iq * M iq ip * M iy iy * P iy iy - C iq iy * C iy iq * M iq iy * M iy ip *
    P iy iy - 2 * C iq iy * C iy iy * M iq ip * M iy iy * P iy iq - C iq iy * C iy iy * M iq iy *
    M iy ip * P iy iq - C iq iy ^ 2 * M iy ip * M iy iy * P iy iq - C iy ip * C iy iq *
    M iq iy ^ 2 * P iy iy - C iy ip * C iy iy * M iq iy * M iy ip * P ip iy - 2 * C iy iq *
    C iy iy * M iq ip * M iq iy * P iy iy - M iq ip * M iq iy * M iy iy * P iy iq * P iy iy -
    M iq iy * M iy ip ^ 2 * P ip iy * P iy iy) + rs ν l (-1) ^ 2 * rs ν l 3 ^ 2 * (C ip ip *
    C iq iy * M ip iy * M iy ip * P iy ip - C iq iy * C iy iy * M ip iy * M iy ip * P iy ip) +
    rs ν l (-1) ^ 3 * rs ν l 1 * (2 * C ip ip * C ip iy * C iq iy * C iy ip * M iy ip + C ip ip *
    C iq iy * C iy ip * C iy iq * M iq iy + C ip ip * C iq iy * M iq ip * M iy iy * P iy iq +
    C ip ip * C iy iq * M iq ip * M iq iy * P iy iy + C ip ip ^ 2 * C iq iy * C iy ip * M iy iy +
    C ip ip ^ 2 * M iq iy * M iy ip * P iy iy + C ip iy * C iq iy * C iy ip * C iy iq * M iq ip +
    C ip iy * C iq iy * M iq ip * M iy ip * P iy iq + C iq iq * C iq iy * C iy ip * C iy iq *
    M iq iy + C iq iq * C iq iy * M iq ip * M iy iy * P iy iq + C iq iq * C iy iq * M iq ip *
    M iq iy * P iy iy + C iq iy * C iy ip * C iy iy ^ 2 * M iy iy + C iq iy * C iy ip * M iq ip *
    M iy iy * P ip iq + C iq iy * C iy ip * M iq iy * M iy ip * P ip iq + C iq iy * C iy iq *
    M iq ip * M iq iy * P iy iq + 2 * C iq iy * C iy iy * M iy ip * M iy iy * P iy iy +
    C iy iy ^ 2 * M iq iy * M iy ip * P iy iy + M iq ip * M iq iy * M iy ip * P ip iq * P iy iy -
    2 * C ip ip * C iq iy * C iy ip * C iy iy * M iy iy - 2 * C ip ip * C iq iy * M iy ip *
    M iy iy * P iy iy - 2 * C ip ip * C iy iy * M iq iy * M iy ip * P iy iy - 2 * C ip iy *
    C iq iy * C iy ip * C iy iy * M iy ip - C ip iy * C iq iy * M iy ip ^ 2 * P iy iy - 2 *
    C iq iy * C iy ip * C iy iq * C iy iy * M iq iy - 2 * C iq iy * C iy ip * M iy ip * M iy iy *
    P ip iy - 2 * C iq iy * C iy iq * M iq ip * M iy iy * P iy iy - 2 * C iq iy * C iy iq *
    M iq iy * M iy ip * P iy iy - 2 * C iq iy * C iy iy * M iq ip * M iy iy * P iy iq -
    C iq iy ^ 2 * C iy ip * C iy iq * M iy iy - C iq iy ^ 2 * M iy ip * M iy iy * P iy iq - 2 *
    C iy iq * C iy iy * M iq ip * M iq iy * P iy iy - M iq iy * M iy ip ^ 2 * P ip iy * P iy iy) +
    rs ν l (-1) ^ 3 * rs ν l 3 * (2 * C ip ip * C iq iy * M ip iy * M iy ip * P iy ip + C iq iy *
    C iy iq * M ip iy * M iq ip * P iy ip - 2 * C iq iy * C iy iy * M ip iy * M iy ip * P iy ip) +
    rs ν l (-1) ^ 4 * (3 * C ip ip * C iq iy * C iy iq * C iy iy * M iq ip + 3 * C ip ip * C iq iy *
    M iy ip ^ 2 * P ip iy + 2 * C ip ip * C iq iy ^ 2 * C iy iq * M iy ip + 3 * C ip ip ^ 2 *
    C iq iy * C iy iy * M iy ip + 3 * C iq iq * C iq iy * C iy iq * C iy iy * M iq ip + C iq iq *
    C iq iy ^ 2 * C iy iq * M iy ip + 3 * C iq iy * C iy iq * M iq ip * M iy ip * P ip iy + 3 *
    C iq iy * C iy iy * M iq ip * M iy ip * P ip iq + C iq iy * C iy iy ^ 3 * M iy ip + 2 *
    C iq iy ^ 2 * C iy iq ^ 2 * M iq ip + C iq iy ^ 2 * M iy ip ^ 2 * P ip iq - C ip ip * C iq iq *
    C iq iy * C iy iq * M iq ip - 3 * C ip ip * C iq iy * C iy iy ^ 2 * M iy ip - 2 * C ip ip *
    C iq iy * M iq ip * M iy ip * P ip iq - C ip ip ^ 2 * C iq iy * C iy iq * M iq ip -
    C ip ip ^ 3 * C iq iy * M iy ip - C iq iq * C iq iy * M iq ip * M iy ip * P ip iq -
    C iq iq ^ 2 * C iq iy * C iy iq * M iq ip - 3 * C iq iy * C iy iq * C iy iy ^ 2 * M iq ip -
    C iq iy * C iy iq * M iq ip ^ 2 * P ip iq - 3 * C iq iy * C iy iy * M iy ip ^ 2 * P ip iy - 3 *
    C iq iy ^ 2 * C iy iq * C iy iy * M iy ip) + rs ν l (-3) * rs ν l (-1) * rs ν l 1 * rs ν l 3 *
    M iy iy ^ 3 * P iq iy * P iy ip + rs ν l (-3) * rs ν l (-1) * rs ν l 1 ^ 2 * (C iy ip *
    C iy iy * M iy iy ^ 2 * P iq iy - C ip ip * C iy ip * M iy iy ^ 2 * P iq iy - M iq ip *
    M iq iy * M iy iq * P iy iy ^ 2 - M iq ip * M iy iy ^ 2 * P iq iy * P iy iq - M iq iy *
    M iy ip * M iy iy * P iq iy * P iy iq) + rs ν l (-3) * rs ν l (-1) ^ 2 * rs ν l 1 * (C iq iy *
    C iy ip * M iy iy ^ 2 * P iy iy + C iy ip * C iy iy * M iy iy ^ 2 * P iq iy + M iq iy *
    M iy ip * M iy iy * P iy iy ^ 2 + M iy ip * M iy iy ^ 2 * P iq iy * P iy iy - C ip ip *
    C iy ip * M iy iy ^ 2 * P iq iy - C ip iy * C iy ip * M iy ip * M iy iy * P iq iy - C iq iy *
    C iy ip * M iq iy * M iy iq * P iy iy - C iy ip * C iy iq * M iq iy * M iy iy * P iq iy -
    M iq ip * M iq iy * M iy iq * P iy iy ^ 2 - M iq ip * M iy iy ^ 2 * P iq iy * P iy iq) -
    rs ν l (-3) * rs ν l (-1) ^ 2 * rs ν l 3 * M ip iy * M iy ip * M iy iy * P iq iy * P iy ip +
    rs ν l (-3) * rs ν l (-1) ^ 3 * (C ip ip * C iq iy * M iq ip * M iy iq * P iy iy + C ip ip *
    C iy iq * M iq ip * M iy iy * P iq iy + C ip ip ^ 2 * M iy ip * M iy iy * P iq iy + C iq iq *
    C iq iy * M iq ip * M iy iq * P iy iy + C iq iq * C iy iq * M iq ip * M iy iy * P iq iy +
    C iq iy * C iy iq * M iq ip * M iy iq * P iq iy + 2 * C iq iy * C iy iy * M iy ip * M iy iy *
    P iy iy + C iy iy ^ 2 * M iy ip * M iy iy * P iq iy + M iq ip * M iy ip * M iy iy * P ip iq *
    P iq iy - 2 * C ip ip * C iq iy * M iy ip * M iy iy * P iy iy - 2 * C ip ip * C iy iy *
    M iy ip * M iy iy * P iq iy - 2 * C iq iy * C iy iq * M iq ip * M iy iy * P iy iy - 2 *
    C iq iy * C iy iq * M iy ip * M iy iy * P iq iy - 2 * C iq iy * C iy iy * M iq ip * M iy iq *
    P iy iy - C iq iy ^ 2 * M iy ip * M iy iq * P iy iy - 2 * C iy iq * C iy iy * M iq ip *
    M iy iy * P iq iy - M iy ip ^ 2 * M iy iy * P ip iy * P iq iy) + rs ν l (-3) * rs ν l 1 ^ 3 *
    M iq ip * M iq iy * M iy iq * P iq iy * P iy iq + rs ν l (-3) ^ 2 * rs ν l (-1) * rs ν l 1 *
    (C iy ip * C iy iy * M iy iy ^ 2 * P iq iy - C ip ip * C iy ip * M iy iy ^ 2 * P iq iy -
    C ip iy * C iy ip * M iy ip * M iy iy * P iq iy - C iq iy * C iy ip * M iq iy * M iy iq *
    P iy iy - C iq iy * C iy ip * M iy iq * M iy iy * P iq iy - C iy ip * C iy iq * M iq iy *
    M iy iy * P iq iy - M iq ip * M iq iy * M iy iq * P iy iy ^ 2 - M iq ip * M iy iy ^ 2 *
    P iq iy * P iy iq - M iq iy * M iy ip * M iy iq * P iq iy * P iy iy) - rs ν l (-3) ^ 2 *
    rs ν l (-1) * rs ν l 3 * M ip iy * M iy ip * M iy iy * P iq iy * P iy ip + rs ν l (-3) ^ 2 *
    rs ν l (-1) ^ 2 * (C ip ip * C iq iy * M iq ip * M iy iq * P iy iy + C ip ip * C iq iy *
    M iy ip * M iy iq * P iq iy + C ip ip * C iy iq * M iq ip * M iy iy * P iq iy + C ip ip ^ 2 *
    M iy ip * M iy iy * P iq iy + C iq iq * C iq iy * M iq ip * M iy iq * P iy iy + C iq iq *
    C iy iq * M iq ip * M iy iy * P iq iy + 2 * C iq iy * C iy iq * M iq ip * M iy iq * P iq iy +
    C iq iy * C iy iy * M iy ip * M iy iy * P iy iy + C iy iy ^ 2 * M iy ip * M iy iy * P iq iy +
    M iq ip * M iy ip * M iy iy * P ip iq * P iq iy + M iy ip * M iy iy ^ 2 * P iq iy * P iy iy -
    C ip ip * C iq iy * M iy ip * M iy iy * P iy iy - 2 * C ip ip * C iy iy * M iy ip * M iy iy *
    P iq iy - C iq iy * C iy iq * M iq ip * M iy iy * P iy iy - C iq iy * C iy iq * M iy ip *
    M iy iy * P iq iy - 2 * C iq iy * C iy iy * M iq ip * M iy iq * P iy iy - C iq iy * C iy iy *
    M iy ip * M iy iq * P iq iy - C iq iy ^ 2 * M iy ip * M iy iq * P iy iy - 2 * C iy iq *
    C iy iy * M iq ip * M iy iy * P iq iy - M iq ip * M iy iq * M iy iy * P iq iy * P iy iy -
    M iy ip ^ 2 * M iy iy * P ip iy * P iq iy) - rs ν l (-3) ^ 2 * rs ν l 1 * rs ν l 3 * M iq iy *
    M iy iq * M iy iy * P iq iy * P iy ip + rs ν l (-3) ^ 2 * rs ν l 1 ^ 2 * (C ip ip * C iy ip *
    M iq iy * M iy iq * P iq iy + 2 * M iq ip * M iq iy * M iy iq * P iq iy * P iy iq - C iy ip *
    C iy iy * M iq iy * M iy iq * P iq iy) + rs ν l (-3) ^ 3 * rs ν l (-1) * (C ip ip * C iq iy *
    M iq ip * M iy iq * P iy iy + C ip ip * C iq iy * M iy ip * M iy iq * P iq iy + C ip ip *
    C iy iq * M iq ip * M iy iy * P iq iy + C ip ip ^ 2 * M iy ip * M iy iy * P iq iy + C iq iq *
    C iq iy * M iq ip * M iy iq * P iy iy + C iq iq * C iq iy * M iy ip * M iy iq * P iq iy +
    C iq iq * C iy iq * M iq ip * M iy iy * P iq iy + C iq iy * C iy iq * M iq ip * M iy iq *
    P iq iy + C iy iy ^ 2 * M iy ip * M iy iy * P iq iy + M iq ip * M iy ip * M iy iq * P ip iy *
    P iq iy + M iq ip * M iy ip * M iy iy * P ip iq * P iq iy - 2 * C ip ip * C iy iy * M iy ip *
    M iy iy * P iq iy - 2 * C iq iy * C iy iy * M iq ip * M iy iq * P iy iy - 2 * C iq iy *
    C iy iy * M iy ip * M iy iq * P iq iy - 2 * C iy iq * C iy iy * M iq ip * M iy iy * P iq iy -
    2 * M iq ip * M iy iq * M iy iy * P iq iy * P iy iy - M iy ip * M iy iq * M iy iy *
    P iq iy ^ 2) + rs ν l (-3) ^ 3 * rs ν l 1 * (C ip ip * C iy ip * M iq iy * M iy iq * P iq iy +
    C ip iy * C iy ip * M iq ip * M iy iq * P iq iy + C iq iq * C iy ip * M iq iy * M iy iq *
    P iq iy + M iq ip * M iq iy * M iy iq * P iq iy * P iy iq - 2 * C iy ip * C iy iy * M iq iy *
    M iy iq * P iq iy) + rs ν l (-3) ^ 3 * rs ν l 3 * M ip iy * M iq ip * M iy iq * P iq iy *
    P iy ip + rs ν l (-3) ^ 4 * (3 * C ip ip * C iy iy * M iq ip * M iy iq * P iq iy + 3 * C iq iq *
    C iy iy * M iq ip * M iy iq * P iq iy + 2 * M iq ip * M iy iq ^ 2 * P iq iy ^ 2 - C ip ip *
    C iq iq * M iq ip * M iy iq * P iq iy - C ip ip ^ 2 * M iq ip * M iy iq * P iq iy -
    C iq iq ^ 2 * M iq ip * M iy iq * P iq iy - 3 * C iy iy ^ 2 * M iq ip * M iy iq * P iq iy -
    M iq ip ^ 2 * M iy iq * P ip iq * P iq iy) + rs ν l (-5) * rs ν l (-3) ^ 2 * rs ν l (-1) *
    M iy ip * M iy iy ^ 2 * P iq iy * P iy iy - rs ν l (-5) * rs ν l (-3) ^ 3 * 2 * M iq ip *
    M iy iq * M iy iy * P iq iy * P iy iy - rs ν l (-5) ^ 2 * rs ν l (-3) ^ 2 * M iq ip * M iy iq *
    M iy iy * P iq iy * P iy iy + rs ν l 1 * rs ν l 3 ^ 2 * rs ν l 5 * M iq iy * M iy iy ^ 2 *
    P iy ip * P iy iy + rs ν l 1 * rs ν l 3 ^ 3 * (C ip ip ^ 2 * M iq iy * M iy iy * P iy ip +
    C iy iy ^ 2 * M iq iy * M iy iy * P iy ip + M iq ip * M iq iy * M iy iy * P ip iq * P iy ip -
    2 * C ip ip * C iy iy * M iq iy * M iy iy * P iy ip - M ip iy * M iq iy * M iy iy *
    P iy ip ^ 2) + rs ν l 1 ^ 2 * rs ν l 3 ^ 2 * (C ip ip * C iy ip * M ip iy * M iq iy * P iy ip +
    C ip ip ^ 2 * M iq iy * M iy iy * P iy ip + C iy ip * C iy iy * M iq iy * M iy iy * P iy iy +
    C iy iy ^ 2 * M iq iy * M iy iy * P iy ip + M iq ip * M iq iy * M iy iy * P ip iq * P iy ip +
    M iq iy * M iy iy ^ 2 * P iy ip * P iy iy - C ip ip * C iy ip * M iq iy * M iy iy * P iy iy -
    2 * C ip ip * C iy iy * M iq iy * M iy iy * P iy ip - C ip iy * C iy ip * M iq iy * M iy iy *
    P iy ip - C iy ip * C iy iy * M ip iy * M iq iy * P iy ip - M ip iy * M iq iy * M iy iy *
    P iy ip ^ 2 - M iq ip * M iq iy * M iy iy * P iy iq * P iy iy) + rs ν l 1 ^ 3 * rs ν l 3 * (2 *
    C ip ip * C iy ip * M ip iy * M iq iy * P iy ip + C ip ip ^ 2 * M iq iy * M iy iy * P iy ip +
    2 * C iy ip * C iy iy * M iq iy * M iy iy * P iy iy + C iy iy ^ 2 * M iq iy * M iy iy *
    P iy ip + M ip iy * M iq ip * M iq iy * P iy ip * P iy iq + M iq ip * M iq iy * M iy iy *
    P ip iq * P iy ip - 2 * C ip ip * C iy ip * M iq iy * M iy iy * P iy iy - 2 * C ip ip *
    C iy iy * M iq iy * M iy iy * P iy ip - 2 * C ip iy * C iy ip * M iq iy * M iy iy * P iy ip -
    2 * C iy ip * C iy iy * M ip iy * M iq iy * P iy ip - C iy ip ^ 2 * M ip iy * M iq iy *
    P iy iy - 2 * M iq ip * M iq iy * M iy iy * P iy iq * P iy iy - M iq iy ^ 2 * M iy iy *
    P iy ip * P iy iq) + rs ν l 1 ^ 4 * (3 * C ip ip * C ip iy * C iy ip ^ 2 * M iq iy + 2 *
    C ip ip * C iy ip * M iq iy ^ 2 * P iy iq + 3 * C ip ip * C iy iy * M iq ip * M iq iy *
    P iy iq + 3 * C ip ip ^ 2 * C iy ip * C iy iy * M iq iy + 3 * C ip iy * C iy ip * M iq ip *
    M iq iy * P iy iq + C iq iq * C iy ip * M iq iy ^ 2 * P iy iq + 3 * C iq iq * C iy iy *
    M iq ip * M iq iy * P iy iq + 3 * C iy ip * C iy iy * M iq ip * M iq iy * P ip iq + C iy ip *
    C iy iy ^ 3 * M iq iy + C iy ip ^ 2 * M iq iy ^ 2 * P ip iq + 2 * M iq ip * M iq iy ^ 2 *
    P iy iq ^ 2 - C ip ip * C iq iq * M iq ip * M iq iy * P iy iq - 3 * C ip ip * C iy ip *
    C iy iy ^ 2 * M iq iy - 2 * C ip ip * C iy ip * M iq ip * M iq iy * P ip iq - C ip ip ^ 2 *
    M iq ip * M iq iy * P iy iq - C ip ip ^ 3 * C iy ip * M iq iy - 3 * C ip iy * C iy ip ^ 2 *
    C iy iy * M iq iy - C iq iq * C iy ip * M iq ip * M iq iy * P ip iq - C iq iq ^ 2 * M iq ip *
    M iq iy * P iy iq - 3 * C iy ip * C iy iy * M iq iy ^ 2 * P iy iq - 3 * C iy iy ^ 2 * M iq ip *
    M iq iy * P iy iq - M iq ip ^ 2 * M iq iy * P ip iq * P iy iq)

/-- **The fifth-order quantity in closed form**:
`harmK 4 = 2 Re(ā₁a₅ − b̄₁b₅) + 2 Re(ā₂a₄ − b̄₂b₄) + |a₃|² − |b₃|²` with `a₁ = C_pp`,
`b₁ = M_qp`, `ThreeStateThirdOrderGeneral.closedA2` … `ThreeStateFourthOrder.closedB4`,
`ThreeStateFifthShift.closedA5` and `closedB5`. -/
def closedFifthK (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℝ :=
  2 * (star (C ip ip) * closedA5 ν l C P M - star (M iq ip) * closedB5 ν l C P M).re +
    2 * (star (closedA2 ν l C P M) * closedA4 ν l C P M -
      star (closedB2 ν l C P M) * closedB4 ν l C P M).re +
    (‖closedA3 ν l C P M‖ ^ 2 - ‖closedB3 ν l C P M‖ ^ 2)

section ClosedForm

variable {D : HData (Fin 1)} {l : ℝ}

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order pump of a real three-state core in closed form.** For harmonic data `D`
with one real stable mode (`D.As = [l]`, `ν = D.ν ≠ 0`) whose modal matrices come from a real
system (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ`): the fifth-order pump
`b₅ = bS D 5` of the harmonic recursion is `closedB5 (D.ν, l, D.C, D.Ap, D.Am)`. -/
@[tmio T, powerlib_foundation] theorem b5_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    bS D 5 = closedB5 D.ν l D.C D.Ap D.Am := by
  rw [show bS D 5 = D.lin (cS D 4) (-1) (Sum.inl 1) from rfl, (cS_low D).2.2.2.2.2.2.2.2.2.2.2]
  simp only [HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c4_m1 hAs hν hC hP,
    c4_m3 hAs hν hC hP, c4_p1 hAs hν hC hP]
  simp [mulVec3]
  simp only [closedB5]
  ring

/-- **The fifth-order quantity of a real three-state core in closed form**:
`harmK D 4 = closedFifthK D.ν l D.C D.Ap D.Am` (hypotheses of `b5_closed_form`). -/
@[tmio T, powerlib_foundation] theorem fifthK_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    harmK D 4 = closedFifthK D.ν l D.C D.Ap D.Am := by
  obtain ⟨-, -, -, e1, e2, e3, e4, f1, f2, f3, f4, -⟩ := cS_low D
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := coeffs_closed_form hAs hν hC hP
  obtain ⟨g7, g8⟩ := coeffs4_closed_form hAs hν hC hP
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.reduceAdd]
  rw [e1, e2, e3, e4, f1, f2, f3, f4, a5_closed_form hAs hν hC hP, b5_closed_form hAs hν hC hP,
    g1, g2, g3, g4, g5, g6, g7, g8, closedFifthK, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

end ClosedForm

/-! ## The general three-state core -/

/-- **The fifth-order quantity of the general three-state core in closed form**:
`harmK 4` of `coreData ω [l] A (B + diag(slowFlowMatrix s d 0, 0))` is `closedFifthK` at
`(ω/2, l, modalC s d B, modalP A, modalP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_fifthK {ω : ℝ} (hω : 0 < ω) (s d l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    harmK (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 4 =
      closedFifthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) := by
  rw [coreData_modal]
  exact fifthK_closed_form rfl (show ω / 2 ≠ 0 by positivity) (modalC_star s d B)
    (modalP_star A)

/-! ## The verdict on the fourth-order boundary -/

/-- **The fourth-order boundary of the general three-state core in harmonic form**: on the
first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω [l] A B = 0`, `ThreeStateThirdOrderGeneral.closedThirdK = 0`
and `ThreeStateFourthOrder.closedFourthK = 0` at `(ω/2, l, modalC s d B, modalP A, modalP Ā)`:
`Re a₁ < 0` and `harmK D i = 0` for `i < 4`. -/
@[tmio T, powerlib_foundation] theorem three_state_fourth_boundary {s d ω l : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0)
    (hk4 : closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0) :
    (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ∀ i < 4, harmK (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
  obtain ⟨ha, hb'⟩ := coreData_boundary (ω := ω) (l := l) A B hs hb
  obtain ⟨h0, h1, h2, h3⟩ :=
    harmK_low (coreData ω !![l] A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))
  refine ⟨ha, fun i hi => ?_⟩
  interval_cases i
  · rw [h0, hb', sub_self]
  · rw [h1]; have := blockMixed_eq_secondM hω s d l A B; linarith
  · rw [h2, core_thirdK hω]; exact hk
  · rw [h3, core_fourthK hω]; exact hk4

/-- **The general three-state core on its fourth-order boundary, decided at fifth order in
closed form.** For `BlockAveraging.fullN s d ω [l] A B 0 ε` (the critical pair
`−εs ± j(ω/2 − εd)`, one real stable mode `l < 0`, an arbitrary complex modulation
`ε Re{A e^{jωt}}` and an arbitrary real constant part `εB`) on the first-order boundary
`(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B` (`g = u A₁₁ r̄`), where the
second-order quantity `BlockCoreClosedForm.blockMixed s d ω [l] A B`, the third-order quantity
`ThreeStateThirdOrderGeneral.closedThirdK` and the fourth-order quantity
`ThreeStateFourthOrder.closedFourthK` at `(ω/2, l, modalC s d B, modalP A, modalP Ā)` vanish:
the sign of `closedFifthK` at the same data decides — positive puts every Floquet multiplier
inside the unit circle, negative gives Floquet instability, for all small `ε > 0`
(`AllOrdersIdentification.core_all_orders_harmonic` at `k = 4`, `core_fifthK`). -/
@[tmio T, powerlib_foundation] theorem three_state_fifth_order {s d ω l : ℝ} (hω : 0 < ω)
    (hl : l < 0) (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω !![l] A B = 0)
    (hk : closedThirdK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0)
    (hk4 : closedFourthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) = 0) :
    (0 < closedFifthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (closedFifthK (ω / 2) l (modalC s d B) (modalP A) (modalP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω !![l] A B 0 ε) (2 * Real.pi / ω)) :=
              by
  obtain ⟨ha, hK⟩ := three_state_fourth_boundary hω A B hs hb hm hk hk4
  have h := AllOrdersIdentification.core_all_orders_harmonic hω !![l] A B
    (BlockAveraging.spectralRadius_expS_fin_one_lt_one hl (by positivity)) ha (k := 4)
    (by norm_num) hK
  rwa [core_fifthK hω] at h

end powerlib.ParametricResonance.ThreeStateFifthOrderGeneral
