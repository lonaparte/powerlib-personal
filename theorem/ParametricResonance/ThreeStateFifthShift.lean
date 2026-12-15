import theorem.ParametricResonance.ThreeStateFifthHarmonics
import theorem.ParametricResonance.BlockAllOrdersHarmonic

/-! # The general three-state core at fifth order: the shift `a₅` in closed form

The fifth-order coefficients of the harmonic recursion `BlockAllOrdersHarmonic.cS` are
`a₅ = aS D 5 = (lin c₄)(1)_p` and `b₅ = bS D 5 = (lin c₄)(−1)_q`. This file gives `a₅` for the
general three-state core of `theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean` (one
real stable mode `l`, real modal data) from the fourth-order harmonics
`ThreeStateFifthHarmonics.c4_m1`, `c4_p1`, `c4_p3`; `b₅`, the fifth-order quantity and the
verdict are in `theorem/ParametricResonance/ThreeStateFifthOrderGeneral.lean`.

* `closedA5` (2897 monomials): a polynomial in the modal entries (`C` the constant part, `P`,
  `M` the harmonics `e^{±jωt}`), the critical unit `(jν)⁻¹` (`ci ν`) and the resolvents
  `rs ν l m = (jmν − l)⁻¹` of the stable mode (`m = −3, −1, 1, 3, 5`); every monomial is a product
  of four of these inverse frequencies and four entries; grouped by the inverse frequencies.
* `a5_closed_form`: for harmonic data with `A_s = [l]`, `ν ≠ 0` and real modal matrices
  (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ`),
  `aS D 5 = closedA5 D.ν l D.C D.Ap D.Am`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Fin 1` with one real stable mode, `ν ≠ 0`.
* The closed form is the recursion evaluated symbolically (computer algebra outside the library);
  proved here by `ring` from the closed forms of `c₄`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fifth order of the general three-state core);
`BlockAllOrdersHarmonic.aS`, `BlockAllOrdersHarmonic.cS_low`,
`ThreeStateFifthHarmonics.c4_m1`, `ThreeStateFifthHarmonics.c4_p1`,
`ThreeStateFifthHarmonics.c4_p3`.

Results.
* `closedA5`, `a5_closed_form` — the fifth-order shift in closed form.

Corrections.
None: an extension (the fifth order of `ThreeStateFourthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateFifthShift

open Matrix Complex
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic (aS cS cS_low)
open ThreeStateThirdOrderGeneral (ip iq iy swapPQ rs)
open ThreeStateFifthHarmonics (c4_m1 c4_p1 c4_p3)
open ThreeStateThirdOrder (mulVec3)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order shift `a₅` in closed form** (notation of
`ThreeStateThirdOrderGeneral.closedA2`): products of four of the inverse frequencies `ci ν`,
`rs ν l m` (`m = −3, −1, 1, 3, 5`), grouped by these products. -/
def closedA5 (ν l : ℝ) (C P M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) : ℂ :=
  ci ν * rs ν l (-1) * rs ν l 1 * rs ν l 3 * (2 * C ip iq * M iq iy * M iy ip * P iy iy ^ 2 + 2 *
    C ip iq * M iy iy ^ 2 * P iq iy * P iy ip + 2 * C ip iy * M ip ip * M iy ip * P iy iy ^ 2 + 2 *
    C ip iy * M iq iy * M iy iq * P iy ip * P iy iy + 2 * C ip iy * M iy ip * M iy iy * P ip iy *
    P iy ip + 2 * C ip iy * M iy ip * M iy iy * P iq iy * P iy iq + 2 * C iq ip * M ip iy *
    M iy iq * P iy iy ^ 2 + 2 * C iq ip * M iy iy ^ 2 * P ip iy * P iy iq + C iq iy * M ip iq *
    M iy ip * P iy iy ^ 2 + 2 * C iq iy * M ip iy * M iy ip * P iy iq * P iy iy + 3 * C iq iy *
    M iy iq * M iy iy * P ip iy * P iy ip + 2 * C iy ip * M ip iy * M iy ip * P ip iy * P iy iy +
    2 * C iy ip * M ip iy * M iy iy * P iq iy * P iy iq + 2 * C iy ip * M iq iy * M iy iq *
    P ip iy * P iy iy + 2 * C iy ip * M iy iy ^ 2 * P ip ip * P ip iy + 3 * C iy iq * M ip iy *
    M iy ip * P iq iy * P iy iy + 2 * C iy iq * M iq iy * M iy iy * P ip iy * P iy ip + C iy iq *
    M iy iy ^ 2 * P ip iy * P iq ip - 2 * C ip iy * M ip iy * M iy ip * P iy ip * P iy iy - 2 *
    C ip iy * M iy iy ^ 2 * P ip ip * P iy ip - 2 * C iy ip * M ip ip * M ip iy * P iy iy ^ 2 - 2 *
    C iy ip * M ip iy * M iy iy * P ip iy * P iy ip) / 4 + ci ν * rs ν l (-1) * rs ν l 1 ^ 2 * (2 *
    C ip ip * C ip iy * C iy ip * M ip ip * P iy iy + 2 * C ip ip * C ip iy * C iy ip * M iy iy *
    P ip ip + 2 * C ip ip * C ip iy ^ 2 * M iy ip * P iy ip + 2 * C ip ip * C iy ip ^ 2 * M ip iy *
    P ip iy + 2 * C ip ip * M ip ip * M iy iy * P ip iy * P iy ip + 2 * C ip ip * M ip iy *
    M iy ip * P ip ip * P iy iy + 2 * C ip iq * C ip iy * C iq iy * M iy ip * P iy ip + 2 *
    C ip iq * C ip iy * C iy ip * M iq ip * P iy iy + 2 * C ip iq * C iq iy * C iy ip * M iy iy *
    P iy iy + 2 * C ip iq * C iq iy * C iy iy * M iy ip * P iy iy + 2 * C ip iq * C iy ip *
    C iy iy * M iy iy * P iq iy + 2 * C ip iq * M iq ip * M iy iy * P ip iy * P iy ip + 2 *
    C ip iy * C iq ip * C iy iq * M ip ip * P iy iy + 2 * C ip iy * C iq ip * C iy iq * M iy iy *
    P iy iy + 2 * C ip iy * C iq ip * C iy iy * M iy iq * P iy iy + 2 * C ip iy * C iq iy *
    C iy ip * M ip ip * P iy iq + 2 * C ip iy * C iq iy * C iy ip * M iy iq * P iy iy + 2 *
    C ip iy * C iq iy * C iy iq * M iy ip * P iy iy + 2 * C ip iy * C iy ip * C iy iq * M iy iy *
    P iq iy + 2 * C ip iy * C iy ip ^ 2 * M ip ip * P ip iy + 2 * C ip iy * C iy iq * C iy iy *
    M iy ip * P iq iy + 2 * C ip iy * M ip ip * M iy ip * P ip iy * P iy ip + C ip iy * M ip iq *
    M iq ip * P iy ip * P iy iy + C ip iy * M ip iy * M iy ip * P iq ip * P iy iq + 2 * C ip iy *
    M iq ip * M iq iq * P iy iq * P iy iy + 2 * C ip iy * M iq ip * M iy iy * P ip ip * P iy iq +
    2 * C ip iy * M iq iy * M iy ip * P iq iq * P iy iq + C ip iy * M iy ip * M iy iq * P iq iy *
    P iy iy + 2 * C ip iy * M iy ip * M iy iy * P ip ip * P iy iy + 2 * C ip iy * M iy ip ^ 2 *
    P ip iy * P iy iy + C ip iy * M iy iq * M iy iy * P iq ip * P iy iy + 2 * C ip iy ^ 2 *
    C iq ip * M iy ip * P iy iq + 2 * C ip iy ^ 2 * C iy ip * M iy ip * P ip ip + 2 * C ip iy ^ 2 *
    C iy iq * M iq ip * P iy ip + 2 * C iq ip * C iy iq * C iy iy * M iy iy * P ip iy + 2 *
    C iq ip * M ip ip * M iy iy * P ip iy * P iy iq + 2 * C iq iy * C iy ip * C iy iq * M iy iy *
    P ip iy + 2 * C iq iy * C iy ip * C iy iy * M iy iq * P ip iy + 2 * C iq iy * M ip iy *
    M iy ip * P ip ip * P iy iq + 2 * C iy ip * M ip ip * M iy iy * P ip iy * P iy iy + C iy ip *
    M ip iq * M iy iy * P iq iy * P iy iy + 2 * C iy ip * M ip iy * M iq ip * P ip iy * P iy iq +
    2 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy + 2 * C iy ip * M iy ip * M iy iy *
    P ip iy ^ 2 + C iy ip * M iy iq * M iy iy * P ip iy * P iq iy + 2 * C iy iq * M ip iy *
    M iq ip * P ip ip * P iy iy + 2 * C iy iy * M ip ip * M iy ip * P ip iy * P iy iy + C iy iy *
    M ip iq * M iy ip * P iq iy * P iy iy + 2 * C iy iy * M iy ip * M iy iy * P ip ip * P ip iy +
    C iy iy * M iy iq * M iy iy * P ip iy * P iq ip - 2 * C ip ip * C ip iq * C iq iy * M iy ip *
    P iy iy - 2 * C ip ip * C ip iq * C iy ip * M iy iy * P iq iy - 2 * C ip ip * C ip iy *
    C iq ip * M iy iq * P iy iy - 2 * C ip ip * C ip iy * C iy iq * M iy ip * P iq iy - 2 *
    C ip ip * C iq ip * C iy iq * M iy iy * P ip iy - 2 * C ip ip * C iq iy * C iy ip * M iy iq *
    P ip iy - 2 * C ip ip * M ip ip * M iy ip * P ip iy * P iy iy - C ip ip * M ip iq * M iy ip *
    P iq iy * P iy iy - 2 * C ip ip * M iy ip * M iy iy * P ip ip * P ip iy - C ip ip * M iy iq *
    M iy iy * P ip iy * P iq ip - 2 * C ip iq * C ip iy * C iq ip * M iy ip * P iy iy - 2 *
    C ip iq * C ip iy * C iy ip * M iy ip * P iq iy - 2 * C ip iq * C iq ip * C iy ip * M iy iy *
    P ip iy - 2 * C ip iq * C iq iy * C iy ip * M iy ip * P ip iy - 2 * C ip iq * C iq iy *
    C iy iq * M iq ip * P iy iy - 2 * C ip iq * C iq iy ^ 2 * M iy ip * P iy iq - 2 * C ip iq *
    M iq ip * M iy iy * P iq iy * P iy iq - 2 * C ip iy * C iq ip * C iq iy * M iy iq * P iy iq -
    2 * C ip iy * C iq ip * C iy ip * M iy iq * P ip iy - 2 * C ip iy * C iq ip * C iy iq *
    M iq iq * P iy iy - 2 * C ip iy * C iq ip * C iy iq * M iy ip * P ip iy - 2 * C ip iy *
    C iq iy * C iy iq * M iy ip * P iq iq - 2 * C ip iy * C iy ip * C iy iy * M ip ip * P iy iy -
    2 * C ip iy * C iy ip * C iy iy * M iy iy * P ip ip - 2 * C ip iy * C iy ip ^ 2 * M ip iy *
    P iy iy - 2 * C ip iy * C iy iq ^ 2 * M iq ip * P iq iy - 2 * C ip iy * M ip ip * M iy iy *
    P iy ip * P iy iy - C ip iy * M ip iq * M iy ip * P iq ip * P iy iy - 2 * C ip iy * M ip iy *
    M iy ip * P iy ip * P iy iy - 2 * C ip iy * M iq ip * M iy iq * P iq iq * P iy iy - 2 *
    C ip iy * M iq iq * M iy ip * P iq iy * P iy iq - C ip iy * M iy ip * M iy iq * P ip iy *
    P iq ip - 2 * C ip iy * M iy ip ^ 2 * P ip ip * P ip iy - 2 * C ip iy ^ 2 * C iy ip * M iy iy *
    P iy ip - 2 * C ip iy ^ 2 * C iy iy * M iy ip * P iy ip - 2 * C iq ip * M iq iq * M iy iy *
    P ip iy * P iy iq - 2 * C iq iy * M ip ip * M iy ip * P ip iy * P iy iq - C iq iy * M ip iq *
    M iy ip * P iq iy * P iy iq - 2 * C iq iy * M iq ip * M iy iq * P ip iy * P iy iq - 2 *
    C iy ip * M ip ip * M iy ip * P ip iy ^ 2 - C iy ip * M ip iq * M iy ip * P ip iy * P iq iy -
    C iy ip * M ip iq * M iy iy * P ip iy * P iq ip - 2 * C iy ip * M ip iy * M iy iy * P ip ip *
    P iy iy - 2 * C iy ip * M ip iy * M iy iy * P ip iy * P iy ip - 2 * C iy ip ^ 2 * C iy iy *
    M ip iy * P ip iy - 2 * C iy iq * M ip ip * M iq ip * P ip iy * P iy iy - C iy iq * M ip iq *
    M iq ip * P iq iy * P iy iy - 2 * C iy iq * M iq ip * M iy iy * P ip iy * P iq iq - 2 *
    C iy iy * M ip ip * M iy iy * P ip iy * P iy ip - 2 * C iy iy * M ip iy * M iy ip * P ip ip *
    P iy iy) / 4 + ci ν * rs ν l (-1) * rs ν l 3 ^ 2 * (2 * C ip iy * M ip iy * M iy ip * P ip ip *
    P iy ip + 2 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip + 2 * C iy iy * M ip iy *
    M iy ip * P iq iy * P iy iq + 2 * C iy iy * M iq iy * M iy iq * P ip iy * P iy ip - 2 *
    C ip ip * M ip iy * M iy ip * P iq iy * P iy iq - 2 * C ip ip * M iq iy * M iy iq * P ip iy *
    P iy ip - 2 * C ip iq * M ip iy * M iy ip * P iq iy * P iy ip - 2 * C ip iq * M iq iy *
    M iy ip * P ip iy * P iy ip - 2 * C ip iy * M ip ip * M iy ip * P ip iy * P iy ip - 2 *
    C iq ip * M ip iy * M iy ip * P ip iy * P iy iq - 2 * C iq ip * M ip iy * M iy iq * P ip iy *
    P iy ip - C iq iy * M ip iq * M iy ip * P ip iy * P iy ip - 2 * C iq iy * M ip iy * M iy ip *
    P iq iq * P iy iq - 2 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy - 2 * C iy iq *
    M ip iy * M iq ip * P iq iy * P iy iq - C iy iq * M ip iy * M iy ip * P ip iy * P iq ip) / 4 +
    ci ν * rs ν l (-1) ^ 2 * rs ν l 1 * (2 * C ip ip * C ip iy * C iy ip * M ip ip * P iy iy + 2 *
    C ip ip * C ip iy * C iy ip * M iy iy * P ip ip + 2 * C ip ip * C ip iy ^ 2 * M iy ip *
    P iy ip + 2 * C ip ip * C iy ip ^ 2 * M ip iy * P ip iy + 2 * C ip ip * M ip ip * M iy iy *
    P ip iy * P iy ip + 2 * C ip ip * M ip iy * M iy ip * P ip ip * P iy iy + 2 * C ip iq *
    C ip iy * C iy ip * M iq ip * P iy iy + 2 * C ip iq * C iq iy * C iy iy * M iy ip * P iy iy +
    2 * C ip iq * C iy ip * C iy iy * M iy iy * P iq iy + 2 * C ip iq * C iy ip ^ 2 * M iq iy *
    P ip iy + 2 * C ip iq * M iq ip * M iy iy * P ip iy * P iy ip + 2 * C ip iq * M iy ip *
    M iy iy * P iq iy * P iy iy + 2 * C ip iy * C iq ip * C iy iq * M ip ip * P iy iy + 2 *
    C ip iy * C iq ip * C iy iy * M iy iq * P iy iy + 2 * C ip iy * C iy ip * C iy iq * M iq iy *
    P ip ip + 2 * C ip iy * C iy ip ^ 2 * M ip ip * P ip iy + 2 * C ip iy * C iy iq * C iy iy *
    M iy ip * P iq iy + 2 * C ip iy * M ip ip * M iy ip * P ip iy * P iy ip + C ip iy * M ip iq *
    M iq ip * P iy ip * P iy iy + 2 * C ip iy * M iq ip * M iq iq * P iy iq * P iy iy + 2 *
    C ip iy * M iq ip * M iy iy * P ip ip * P iy iq + 2 * C ip iy * M iy ip * M iy iq * P iq iy *
    P iy iy + 2 * C ip iy ^ 2 * C iy ip * M iy ip * P ip ip + 2 * C ip iy ^ 2 * C iy iq * M iq ip *
    P iy ip + 2 * C iq ip * C iy ip * C iy iq * M ip iy * P ip iy + 2 * C iq ip * C iy iq *
    C iy iy * M iy iy * P ip iy + 2 * C iq ip * M ip ip * M iy iy * P ip iy * P iy iq + 2 *
    C iq ip * M iy iq * M iy iy * P ip iy * P iy iy + 2 * C iq iy * C iy ip * C iy iy * M iy iq *
    P ip iy + 2 * C iq iy * M iy ip * M iy iq * P ip iy * P iy iy + C iy ip * M ip iq * M iq iy *
    P ip iy * P iy ip + 2 * C iy ip * M ip iy * M iq ip * P ip iy * P iy iq + 2 * C iy ip *
    M ip iy * M iy ip * P ip ip * P ip iy + 2 * C iy ip * M iq iq * M iq iy * P ip iy * P iy iq +
    2 * C iy ip * M iy iq * M iy iy * P ip iy * P iq iy + 2 * C iy iq * M ip ip * M iq iy *
    P ip iy * P iy ip + 2 * C iy iq * M ip iy * M iq ip * P ip ip * P iy iy + 2 * C iy iq *
    M iy ip * M iy iy * P ip iy * P iq iy + 2 * C iy iy * M ip ip * M iy ip * P ip iy * P iy iy +
    C iy iy * M ip iq * M iy ip * P iq iy * P iy iy + 2 * C iy iy * M iy ip * M iy iy * P ip ip *
    P ip iy + C iy iy * M iy iq * M iy iy * P ip iy * P iq ip - 2 * C ip ip * C ip iq * C iq iy *
    M iy ip * P iy iy - 2 * C ip ip * C ip iq * C iy ip * M iy iy * P iq iy - 2 * C ip ip *
    C ip iy * C iq ip * M iy iq * P iy iy - 2 * C ip ip * C ip iy * C iy iq * M iy ip * P iq iy -
    2 * C ip ip * C iq ip * C iy iq * M iy iy * P ip iy - 2 * C ip ip * C iq iy * C iy ip *
    M iy iq * P ip iy - 2 * C ip ip * M ip ip * M iy ip * P ip iy * P iy iy - C ip ip * M ip iq *
    M iy ip * P iq iy * P iy iy - 2 * C ip ip * M iy ip * M iy iy * P ip ip * P ip iy - C ip ip *
    M iy iq * M iy iy * P ip iy * P iq ip - 2 * C ip iq * C ip iy * C iq ip * M iy ip * P iy iy -
    2 * C ip iq * C ip iy * C iy ip * M iy ip * P iq iy - 2 * C ip iq * C iq ip * C iy ip *
    M iy iy * P ip iy - 2 * C ip iq * C iq iy * C iy ip * M iy ip * P ip iy - 2 * C ip iq *
    C iq iy * C iy iq * M iq ip * P iy iy - 2 * C ip iq * C iy ip * C iy iq * M iq iy * P iq iy -
    2 * C ip iq * M iq ip * M iy iy * P iq iy * P iy iq - 2 * C ip iy * C iq ip * C iy ip *
    M iy iq * P ip iy - 2 * C ip iy * C iq ip * C iy iq * M iq iq * P iy iy - 2 * C ip iy *
    C iq ip * C iy iq * M iy ip * P ip iy - 2 * C ip iy * C iy ip * C iy iy * M ip ip * P iy iy -
    2 * C ip iy * C iy ip * C iy iy * M iy iy * P ip ip - 2 * C ip iy * C iy ip ^ 2 * M iy iy *
    P ip iy - 2 * C ip iy * C iy iq ^ 2 * M iq ip * P iq iy - C ip iy * M ip iq * M iy ip *
    P iq ip * P iy iy - C ip iy * M ip iy * M iy ip * P iy ip * P iy iy - 2 * C ip iy * M iq ip *
    M iy iq * P iq iq * P iy iy - 2 * C ip iy * M iq iy * M iy ip * P iy iq * P iy iy - C ip iy *
    M iy ip * M iy iq * P ip iy * P iq ip - 2 * C ip iy * M iy ip * M iy iy * P ip ip * P iy iy -
    2 * C ip iy * M iy ip * M iy iy * P ip iy * P iy ip - 2 * C ip iy * M iy ip ^ 2 * P ip ip *
    P ip iy - 2 * C ip iy ^ 2 * C iy ip * M iy ip * P iy iy - 2 * C ip iy ^ 2 * C iy iy * M iy ip *
    P iy ip - 2 * C iq ip * C iy iq ^ 2 * M iq iy * P ip iy - 2 * C iq ip * M iq iq * M iy iy *
    P ip iy * P iy iq - 2 * C iq iy * C iy ip * C iy iq * M iq iq * P ip iy - 2 * C iq iy *
    M iq ip * M iy iq * P ip iy * P iy iq - 2 * C iy ip * M ip ip * M iy ip * P ip iy ^ 2 - 2 *
    C iy ip * M ip ip * M iy iy * P ip iy * P iy iy - C iy ip * M ip iq * M iy ip * P ip iy *
    P iq iy - C iy ip * M ip iq * M iy iy * P ip iy * P iq ip - 2 * C iy ip * M ip iy * M iy ip *
    P ip iy * P iy iy - C iy ip * M ip iy * M iy iy * P ip iy * P iy ip - 2 * C iy ip * M iq iy *
    M iy iq * P ip iy * P iq iq - 2 * C iy ip * M iq iy * M iy iy * P ip iy * P iy iq - 2 *
    C iy ip ^ 2 * C iy iy * M ip iy * P ip iy - 2 * C iy iq * M ip ip * M iq ip * P ip iy *
    P iy iy - C iy iq * M ip iq * M iq ip * P iq iy * P iy iy - 2 * C iy iq * M iq ip * M iy iy *
    P ip iy * P iq iq - 2 * C iy iq * M iq iy * M iy ip * P ip ip * P ip iy - C iy iq * M iq iy *
    M iy iq * P ip iy * P iq ip - 2 * C iy iy * M ip ip * M iy iy * P ip iy * P iy ip - 2 *
    C iy iy * M ip iy * M iy ip * P ip ip * P iy iy) / 4 + ci ν * rs ν l (-1) ^ 2 * rs ν l 3 * (2 *
    C ip iy * M ip iy * M iy ip * P ip ip * P iy ip + 2 * C iy ip * M ip ip * M ip iy * P ip iy *
    P iy ip + 2 * C iy iy * M ip iy * M iy ip * P iq iy * P iy iq + 2 * C iy iy * M iq iy *
    M iy iq * P ip iy * P iy ip - 2 * C ip ip * M ip iy * M iy ip * P iq iy * P iy iq - 2 *
    C ip ip * M iq iy * M iy iq * P ip iy * P iy ip - 2 * C ip iq * M ip iy * M iy ip * P iq iy *
    P iy ip - 2 * C ip iq * M iq iy * M iy ip * P ip iy * P iy ip - 2 * C ip iy * M ip ip *
    M iy ip * P ip iy * P iy ip - 2 * C iq ip * M ip iy * M iy ip * P ip iy * P iy iq - 2 *
    C iq ip * M ip iy * M iy iq * P ip iy * P iy ip - C iq iy * M ip iq * M iy ip * P ip iy *
    P iy ip - 2 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy - 2 * C iy iq * M ip iy *
    M iq ip * P iq iy * P iy iq - C iy iq * M ip iy * M iy ip * P ip iy * P iq ip - 2 * C iy iq *
    M iq iq * M iq iy * P ip iy * P iy ip) / 4 + ci ν * rs ν l (-1) ^ 3 * (4 * C ip ip * C ip iq *
    C iq ip * M iy ip * P ip iy + 2 * C ip ip * C ip iq * C iy iq * M iq ip * P iq iy + 4 *
    C ip ip * C ip iy * C iy ip * M iy ip * P ip iy + 4 * C ip ip * C ip iy * C iy iy * M iy ip *
    P ip ip + 2 * C ip ip * C iq ip * C iy iq * M iq iq * P ip iy + 4 * C ip ip * C iy ip *
    C iy iy * M ip ip * P ip iy + 2 * C ip ip * M ip iq * M iy ip * P ip iy * P iq ip + 2 *
    C ip ip * M ip iy * M iy ip * P ip iy * P iy ip + 2 * C ip ip * M iq ip * M iy iq * P ip iy *
    P iq iq + 4 * C ip ip * M iq iy * M iy ip * P ip iy * P iy iq + 2 * C ip ip ^ 2 * C ip iq *
    M iy ip * P iq iy + 2 * C ip ip ^ 2 * C iq ip * M iy iq * P ip iy + 2 * C ip iq * C iq iq *
    C iy iq * M iq ip * P iq iy + 2 * C ip iq * C iq iy * C iy ip * M iy ip * P ip iy + 4 *
    C ip iq * C iy ip * C iy iy * M iq ip * P ip iy + 2 * C ip iq * C iy iy ^ 2 * M iy ip *
    P iq iy + 2 * C ip iq * M iq ip * M iy ip * P ip iq * P iq iy + 2 * C ip iq * M iq ip *
    M iy ip * P ip iy * P iq iq + 2 * C ip iy * C iq ip * C iy iq * M iy ip * P ip iy + 2 *
    C ip iy * C iq iy * C iy iq * M iy ip * P ip ip + 4 * C ip iy * C iy ip * C iy iq * M iq ip *
    P ip iy + 4 * C ip iy * C iy iq * C iy iy * M iq ip * P ip ip + 4 * C ip iy * M iy ip ^ 2 *
    P ip ip * P ip iy + 2 * C iq ip * C iq iq * C iy iq * M iq iq * P ip iy + 4 * C iq ip *
    C iy iq * C iy iy * M ip ip * P ip iy + 2 * C iq ip * C iy iy ^ 2 * M iy iq * P ip iy + 2 *
    C iq ip * M iq ip * M iy iq * P ip iq * P ip iy + 2 * C iq ip * M iq iq * M iy ip * P ip iq *
    P ip iy + 2 * C iq iq * M iq ip * M iy iq * P ip iy * P iq iq + 2 * C iq iy * C iy ip *
    C iy iq * M ip ip * P ip iy + C iq iy * M ip iq * M iy ip * P ip iy * P iy ip + 2 * C iq iy *
    M iq iq * M iy ip * P ip iy * P iy iq + 4 * C iy ip * M ip ip * M iy ip * P ip iy ^ 2 + 2 *
    C iy iq * M ip iy * M iq ip * P ip iy * P iy ip + C iy iq * M ip iy * M iy ip * P ip iy *
    P iq ip + 4 * C iy iq * M iq ip * M iq iy * P ip iy * P iy iq + 2 * C iy iq * M iq iy *
    M iy ip * P ip iy * P iq iq + 2 * C iy iy * M ip iq * M iq ip * P ip iy * P iy ip + 4 *
    C iy iy * M iq ip * M iq iq * P ip iy * P iy iq + 4 * C iy iy * M iy ip * M iy iq * P ip iy *
    P iq iy - 2 * C ip ip * C ip iq * C iy ip * M iq ip * P ip iy - 4 * C ip ip * C ip iq *
    C iy iy * M iy ip * P iq iy - 2 * C ip ip * C ip iy * C iy iq * M iq ip * P ip ip - 2 *
    C ip ip * C iq ip * C iy iq * M ip ip * P ip iy - 4 * C ip ip * C iq ip * C iy iy * M iy iq *
    P ip iy - C ip ip * M ip iq * M iq ip * P ip iy * P iy ip - 2 * C ip ip * M iq ip * M iq iq *
    P ip iy * P iy iq - 4 * C ip ip * M iy ip * M iy iq * P ip iy * P iq iy - 2 * C ip ip ^ 2 *
    C ip iy * M iy ip * P ip ip - 2 * C ip ip ^ 2 * C iy ip * M ip ip * P ip iy - 4 * C ip iq *
    C iq ip * C iy iy * M iy ip * P ip iy - 2 * C ip iq * C iq iq * C iy ip * M iq ip * P ip iy -
    2 * C ip iq * C iq iy * C iy iq * M iy ip * P iq iy - 4 * C ip iq * C iy iq * C iy iy *
    M iq ip * P iq iy - 2 * C ip iq * M iq ip * M iy ip * P ip ip * P ip iy - 4 * C ip iq *
    M iy ip ^ 2 * P ip iy * P iq iy - 2 * C ip iy * C iq iq * C iy iq * M iq ip * P ip ip - 4 *
    C ip iy * C iy ip * C iy iy * M iy ip * P ip iy - 2 * C ip iy * C iy iy ^ 2 * M iy ip *
    P ip ip - 2 * C ip iy * M iq ip * M iy ip * P ip ip * P ip iq - 2 * C iq ip * C iq iq *
    C iy iq * M ip ip * P ip iy - 2 * C iq ip * C iq iy * C iy iq * M iy iq * P ip iy - 4 *
    C iq ip * C iy iq * C iy iy * M iq iq * P ip iy - 2 * C iq ip * M ip ip * M iy ip * P ip iq *
    P ip iy - 4 * C iq ip * M iy ip * M iy iq * P ip iy ^ 2 - C iq iq * M ip iq * M iq ip *
    P ip iy * P iy ip - 2 * C iq iq * M iq ip * M iq iq * P ip iy * P iy iq - 2 * C iq iy *
    M iy ip * M iy iq * P ip iy * P iq iq - 2 * C iy ip * C iy iy ^ 2 * M ip ip * P ip iy - 2 *
    C iy ip * M ip ip * M iq ip * P ip iq * P ip iy - 4 * C iy iq * M iq ip * M iy iq * P ip iy *
    P iq iy - 2 * C iy iq * M iq iq * M iy ip * P ip iy * P iq iy - 2 * C iy iy * M ip iq *
    M iy ip * P ip iy * P iq ip - 2 * C iy iy * M ip iy * M iy ip * P ip iy * P iy ip - 4 *
    C iy iy * M iq ip * M iy iq * P ip iy * P iq iq - 4 * C iy iy * M iq iy * M iy ip * P ip iy *
    P iy iq) / 4 - ci ν * rs ν l (-3) * rs ν l (-1) * rs ν l 1 * (C ip iy * M ip ip * M iy ip *
    P iy iy ^ 2 + C ip iy * M iy ip * M iy iy * P ip iy * P iy ip + C iy ip * M ip iy * M iy ip *
    P ip iy * P iy iy + C iy ip * M iy iy ^ 2 * P ip ip * P ip iy) / 2 + ci ν * rs ν l (-3) *
    rs ν l (-1) ^ 2 * (2 * C ip ip * M ip ip * M iy ip * P ip iy * P iy iy + 2 * C ip ip * M iy ip *
    M iy iy * P ip ip * P ip iy + 2 * C ip iq * M iq ip * M iy ip * P ip iy * P iy iy + 2 *
    C ip iq * M iy ip * M iy iy * P iq iy * P iy iy + 2 * C ip iy * M iq ip * M iy iq * P ip ip *
    P iy iy + C ip iy * M iq ip * M iy iq * P ip iy * P iy ip + 2 * C iq ip * M ip ip * M iy iq *
    P ip iy * P iy iy + 2 * C iq ip * M iy iq * M iy iy * P ip iy * P iy iy + 2 * C iq iy *
    M iq ip * M iy iq * P ip iy * P iy iq + C iy ip * M ip iq * M iq ip * P ip iy * P iy iy + 2 *
    C iy ip * M iq ip * M iy iq * P ip iy ^ 2 + 2 * C iy iq * M ip ip * M iy ip * P ip iy *
    P iq iy + 2 * C iy iq * M iq ip * M iq iq * P ip iy * P iy iy + 2 * C iy iq * M iq ip *
    M iy iy * P ip ip * P ip iy - 2 * C ip iq * M iq ip * M iy iq * P iq iy * P iy iy - 2 *
    C ip iy * M iy ip * M iy iy * P ip ip * P iy iy - C ip iy * M iy ip * M iy iy * P ip iy *
    P iy ip - 2 * C ip iy * M iy ip ^ 2 * P ip iy * P iy iy - 2 * C iq ip * M iq iq * M iy iq *
    P ip iy * P iy iy - 2 * C iq iy * M iy ip * M iy iy * P ip iy * P iy iq - 2 * C iy ip *
    M ip ip * M iy iy * P ip iy * P iy iy - C iy ip * M ip iy * M iy ip * P ip iy * P iy iy - 2 *
    C iy ip * M iy ip * M iy iy * P ip iy ^ 2 - 2 * C iy iq * M iq iy * M iy ip * P ip iy *
    P iy iy - 2 * C iy iy * M ip ip * M iy ip * P ip iy * P iy iy - 2 * C iy iy * M iy ip *
    M iy iy * P ip ip * P ip iy) / 4 + ci ν * rs ν l (-3) * rs ν l 1 ^ 2 * (C ip iy * M ip ip *
    M iy ip * P iq iy * P iy iq + C ip iy * M iq ip * M iy iq * P ip iy * P iy ip) / 2 + ci ν *
    rs ν l (-3) ^ 2 * rs ν l (-1) * (2 * C ip ip * M ip ip * M iy ip * P ip iy * P iy iy + 2 *
    C ip ip * M iy ip * M iy iy * P ip ip * P ip iy + 2 * C ip iq * M iq ip * M iy ip * P ip iy *
    P iy iy + 2 * C ip iy * M iq ip * M iy iq * P ip ip * P iy iy + C ip iy * M iq ip * M iy iq *
    P ip iy * P iy ip + 2 * C iq ip * M ip ip * M iy iq * P ip iy * P iy iy + 2 * C iq iy *
    M iq ip * M iy iq * P ip iy * P iy iq + 2 * C iq iy * M iy ip * M iy iq * P ip ip * P ip iy +
    C iy ip * M ip iq * M iq ip * P ip iy * P iy iy + 2 * C iy ip * M iq ip * M iy iq *
    P ip iy ^ 2 + 2 * C iy iq * M iq ip * M iq iq * P ip iy * P iy iy + 2 * C iy iq * M iq ip *
    M iy iy * P ip ip * P ip iy - 2 * C ip iq * M iq ip * M iy iq * P iq iy * P iy iy - 2 *
    C iq ip * M iq iq * M iy iq * P ip iy * P iy iy - 2 * C iy iy * M ip ip * M iy ip * P ip iy *
    P iy iy - 2 * C iy iy * M iy ip * M iy iy * P ip ip * P ip iy) / 4 + ci ν * rs ν l (-3) ^ 2 *
    rs ν l 1 * (C ip iy * M iq ip * M iy iq * P ip iy * P iy ip + C iy ip * M iq iy * M iy iq *
    P ip ip * P ip iy) / 2 + ci ν * rs ν l (-3) ^ 3 * (2 * C iy iy * M iq ip * M iy iq * P ip ip *
    P ip iy - C ip ip * M iq ip * M iy iq * P ip ip * P ip iy - C iq iq * M iq ip * M iy iq *
    P ip ip * P ip iy) / 2 + ci ν * rs ν l 1 * rs ν l 3 * rs ν l 5 * (2 * C ip iy * M ip iy *
    M iy ip * P iy ip * P iy iy + C ip iy * M iq iy * M iy iq * P iy ip * P iy iy + 2 * C ip iy *
    M iy iy ^ 2 * P ip ip * P iy ip + C ip iy * M iy iy ^ 2 * P iq ip * P iy iq + 2 * C iy ip *
    M ip ip * M ip iy * P iy iy ^ 2 + C iy ip * M ip iq * M iq iy * P iy iy ^ 2 + 2 * C iy ip *
    M ip iy * M iy iy * P ip iy * P iy ip + C iy ip * M ip iy * M iy iy * P iq iy * P iy iq) / 4 +
    ci ν * rs ν l 1 * rs ν l 3 ^ 2 * (6 * C ip ip * M ip ip * M ip iy * P iy ip * P iy iy + 6 *
    C ip ip * M ip iy * M iy iy * P ip ip * P iy ip + 6 * C ip iq * C iq iy * C iy iy * M iy iy *
    P iy ip + 6 * C ip iq * C iy ip * C iy iy * M iq iy * P iy iy + 6 * C ip iq * M ip iy *
    M iq ip * P iy ip * P iy iy + 6 * C ip iq * M iq iy * M iy iy * P iy ip * P iy iy + 6 *
    C ip iy * C iq ip * C iy iy * M iy iy * P iy iq + 3 * C ip iy * C iq iy * C iy iq * M iy iy *
    P iy ip + 3 * C ip iy * C iq iy * C iy iy * M iy iq * P iy ip + 6 * C ip iy * C iy ip *
    C iy iy * M ip ip * P iy iy + 6 * C ip iy * C iy ip * C iy iy * M iy iy * P ip ip + 6 *
    C ip iy * C iy ip ^ 2 * M ip iy * P iy iy + 6 * C ip iy * C iy iq * C iy iy * M iq iy *
    P iy ip + 3 * C ip iy * C iy iq * C iy iy * M iy iy * P iq ip + 6 * C ip iy * M ip ip *
    M ip iy * P iy ip ^ 2 + 6 * C ip iy * M ip ip * M iy iy * P iy ip * P iy iy + 6 * C ip iy *
    M ip iy * M iy ip * P iy ip * P iy iy + 6 * C ip iy * M iq iy * M iy iy * P iy ip * P iy iq +
    3 * C ip iy * M iy ip * M iy iy * P ip iy * P iy ip + 2 * C ip iy * M iy iq * M iy iy *
    P iq iy * P iy ip + 6 * C ip iy ^ 2 * C iy ip * M iy iy * P iy ip + 6 * C ip iy ^ 2 * C iy iy *
    M iy ip * P iy ip + 6 * C iq ip * C iy iq * C iy iy * M ip iy * P iy iy + 6 * C iq ip *
    M ip ip * M ip iy * P iy iq * P iy iy + 6 * C iq ip * M ip iy * M iy iy * P iy iq * P iy iy +
    3 * C iq iy * C iy ip * C iy iq * M ip iy * P iy iy + 3 * C iq iy * C iy ip * C iy iy *
    M ip iq * P iy iy + 6 * C iq iy * C iy ip * C iy iy * M ip iy * P iy iq + 3 * C iq iy *
    M ip iq * M iy iy * P iy ip * P iy iy + 3 * C iq iy * M ip iy * M iy iq * P iy ip * P iy iy +
    6 * C iq iy * M ip iy * M iy iy * P iy ip * P iy iq + 3 * C iy ip * C iy iq * C iy iy *
    M ip iy * P iq iy + 6 * C iy ip * M ip iy * M iq iy * P iy iq * P iy iy + 3 * C iy ip *
    M ip iy * M iy ip * P ip iy * P iy iy + 2 * C iy ip * M ip iy * M iy iq * P iq iy * P iy iy +
    6 * C iy ip * M ip iy * M iy iy * P ip ip * P iy iy + 6 * C iy ip * M ip iy * M iy iy *
    P ip iy * P iy ip + 6 * C iy ip * M ip iy ^ 2 * P ip ip * P iy ip + 6 * C iy ip ^ 2 * C iy iy *
    M ip iy * P ip iy + 6 * C iy iq * M ip iy * M iq iy * P iy ip * P iy iy + 3 * C iy iq *
    M ip iy * M iy iy * P iq ip * P iy iy + 3 * C iy iq * M ip iy * M iy iy * P iq iy * P iy ip +
    6 * C iy iy * M ip ip * M iy iy * P ip iy * P iy ip + 3 * C iy iy * M ip iq * M iy iy *
    P iq iy * P iy ip + 6 * C iy iy * M ip iy * M iy ip * P ip ip * P iy iy + 3 * C iy iy *
    M ip iy * M iy iq * P iq ip * P iy iy - 6 * C ip ip * C ip iq * C iq iy * M iy iy * P iy ip -
    6 * C ip ip * C ip iq * C iy ip * M iq iy * P iy iy - 6 * C ip ip * C ip iy * C iq ip *
    M iy iy * P iy iq - 3 * C ip ip * C ip iy * C iq iy * M iy iq * P iy ip - 6 * C ip ip *
    C ip iy * C iy ip * M ip ip * P iy iy - 6 * C ip ip * C ip iy * C iy ip * M iy iy * P ip ip -
    6 * C ip ip * C ip iy * C iy iq * M iq iy * P iy ip - 3 * C ip ip * C ip iy * C iy iq *
    M iy iy * P iq ip - 6 * C ip ip * C ip iy ^ 2 * M iy ip * P iy ip - 6 * C ip ip * C iq ip *
    C iy iq * M ip iy * P iy iy - 3 * C ip ip * C iq iy * C iy ip * M ip iq * P iy iy - 6 *
    C ip ip * C iq iy * C iy ip * M ip iy * P iy iq - 3 * C ip ip * C iy ip * C iy iq * M ip iy *
    P iq iy - 6 * C ip ip * C iy ip ^ 2 * M ip iy * P ip iy - 6 * C ip ip * M ip ip * M iy iy *
    P ip iy * P iy ip - 3 * C ip ip * M ip iq * M iy iy * P iq iy * P iy ip - 6 * C ip ip *
    M ip iy * M iy ip * P ip ip * P iy iy - 3 * C ip ip * M ip iy * M iy iq * P iq ip * P iy iy -
    6 * C ip iq * C ip iy * C iq ip * M iy iy * P iy ip - 6 * C ip iq * C ip iy * C iy ip *
    M iq iy * P iy ip - 6 * C ip iq * C iq ip * C iy ip * M ip iy * P iy iy - 6 * C ip iq *
    C iq iy * C iy ip * M ip iy * P iy ip - 6 * C ip iq * M iq ip * M iq iy * P iy iq * P iy iy -
    6 * C ip iy * C iq ip * C iy ip * M ip iy * P iy iq - 6 * C ip iy * C iq ip * C iy iq *
    M ip iy * P iy ip - 3 * C ip iy * C iq iy * C iy ip * M ip iq * P iy ip - 3 * C ip iy *
    C iy ip * C iy iq * M ip iy * P iq ip - 6 * C ip iy * C iy ip ^ 2 * M ip iy * P ip ip - 6 *
    C ip iy * M ip ip * M iq ip * P iy iq * P iy iy - 3 * C ip iy * M ip iq * M iy iy * P iq ip *
    P iy ip - 6 * C ip iy * M ip iy * M iy ip * P ip ip * P iy ip - 3 * C ip iy * M ip iy *
    M iy iq * P iq ip * P iy ip - 6 * C ip iy * M iq ip * M iy iy * P iq iq * P iy iq - 6 *
    C ip iy ^ 2 * C iy ip * M ip ip * P iy ip - 6 * C iq ip * M ip iy * M iq iq * P iy iq *
    P iy iy - 3 * C iq iy * M ip iq * M iq ip * P iy iq * P iy iy - 6 * C iq iy * M ip iy *
    M iq ip * P iy iq ^ 2 - 6 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip - 3 * C iy ip *
    M ip iq * M ip iy * P iq ip * P iy iy - 3 * C iy ip * M ip iq * M ip iy * P iq iy * P iy ip -
    6 * C iy ip * M ip iy * M iq ip * P ip iy * P iy iq - 6 * C iy ip * M ip iy * M iq iy *
    P iq iq * P iy iq - 6 * C iy iq * M ip iy * M iq ip * P iq iq * P iy iy - 3 * C iy iq *
    M ip iy * M iq ip * P iq iy * P iy iq - 6 * C iy iy * M ip ip * M ip iy * P iy ip * P iy iy -
    6 * C iy iy * M ip iy * M iy iy * P ip ip * P iy ip) / 12 + ci ν * rs ν l 1 ^ 2 * rs ν l 3 *
    (2 * C ip ip * M ip ip * M ip iy * P iy ip * P iy iy + 2 * C ip ip * M ip iy * M iy iy *
    P ip ip * P iy ip + 2 * C ip iq * C iq iy * C iy ip * M iy iy * P iy iy + 2 * C ip iq *
    C iq iy * C iy iy * M iy iy * P iy ip + 2 * C ip iq * C iy ip * C iy iy * M iq iy * P iy iy +
    2 * C ip iq * M ip iy * M iq ip * P iy ip * P iy iy + 2 * C ip iy * C iq ip * C iy iq *
    M iy iy * P iy iy + 2 * C ip iy * C iq ip * C iy iy * M iy iy * P iy iq + C ip iy * C iq iy *
    C iy ip * M iy iq * P iy iy + 2 * C ip iy * C iq iy * C iy ip * M iy iy * P iy iq + 2 *
    C ip iy * C iq iy * C iy iq * M iy iy * P iy ip + C ip iy * C iq iy * C iy iy * M iy iq *
    P iy ip + 2 * C ip iy * C iy ip * C iy iq * M iq iy * P iy iy + C ip iy * C iy ip * C iy iq *
    M iy iy * P iq iy + 2 * C ip iy * C iy ip * C iy iy * M ip ip * P iy iy + 2 * C ip iy *
    C iy ip * C iy iy * M iy iy * P ip ip + 2 * C ip iy * C iy ip ^ 2 * M iy iy * P ip iy + 2 *
    C ip iy * C iy iq * C iy iy * M iq iy * P iy ip + C ip iy * C iy iq * C iy iy * M iy iy *
    P iq ip + 2 * C ip iy * M ip ip * M ip iy * P iy ip ^ 2 + 2 * C ip iy * M iy ip * M iy iy *
    P ip ip * P iy iy + 2 * C ip iy * M iy ip * M iy iy * P ip iy * P iy ip + C ip iy * M iy iq *
    M iy iy * P iq ip * P iy iy + C ip iy * M iy iq * M iy iy * P iq iy * P iy ip + 2 *
    C ip iy ^ 2 * C iy ip * M iy ip * P iy iy + 2 * C ip iy ^ 2 * C iy iy * M iy ip * P iy ip + 2 *
    C iq ip * C iy iq * C iy iy * M ip iy * P iy iy + 2 * C iq ip * M ip ip * M ip iy * P iy iq *
    P iy iy + 2 * C iq iy * C iy ip * C iy iq * M ip iy * P iy iy + C iq iy * C iy ip * C iy iy *
    M ip iq * P iy iy + 2 * C iq iy * C iy ip * C iy iy * M ip iy * P iy iq + C iy ip * C iy iq *
    C iy iy * M ip iy * P iq iy + 2 * C iy ip * M ip ip * M iy iy * P ip iy * P iy iy + C iy ip *
    M ip iq * M iy iy * P iq iy * P iy iy + 2 * C iy ip * M ip iy * M iy ip * P ip iy * P iy iy +
    C iy ip * M ip iy * M iy iq * P iq iy * P iy iy + 2 * C iy ip * M ip iy ^ 2 * P ip ip *
    P iy ip + 2 * C iy ip ^ 2 * C iy iy * M ip iy * P ip iy + 2 * C iy iy * M ip ip * M iy iy *
    P ip iy * P iy ip + C iy iy * M ip iq * M iy iy * P iq iy * P iy ip + 2 * C iy iy * M ip iy *
    M iy ip * P ip ip * P iy iy + C iy iy * M ip iy * M iy iq * P iq ip * P iy iy - 2 * C ip ip *
    C ip iq * C iq iy * M iy iy * P iy ip - 2 * C ip ip * C ip iq * C iy ip * M iq iy * P iy iy -
    2 * C ip ip * C ip iy * C iq ip * M iy iy * P iy iq - C ip ip * C ip iy * C iq iy * M iy iq *
    P iy ip - 2 * C ip ip * C ip iy * C iy ip * M ip ip * P iy iy - 2 * C ip ip * C ip iy *
    C iy ip * M iy iy * P ip ip - 2 * C ip ip * C ip iy * C iy iq * M iq iy * P iy ip - C ip ip *
    C ip iy * C iy iq * M iy iy * P iq ip - 2 * C ip ip * C ip iy ^ 2 * M iy ip * P iy ip - 2 *
    C ip ip * C iq ip * C iy iq * M ip iy * P iy iy - C ip ip * C iq iy * C iy ip * M ip iq *
    P iy iy - 2 * C ip ip * C iq iy * C iy ip * M ip iy * P iy iq - C ip ip * C iy ip * C iy iq *
    M ip iy * P iq iy - 2 * C ip ip * C iy ip ^ 2 * M ip iy * P ip iy - 2 * C ip ip * M ip ip *
    M iy iy * P ip iy * P iy ip - C ip ip * M ip iq * M iy iy * P iq iy * P iy ip - 2 * C ip ip *
    M ip iy * M iy ip * P ip ip * P iy iy - C ip ip * M ip iy * M iy iq * P iq ip * P iy iy - 2 *
    C ip iq * C ip iy * C iq ip * M iy iy * P iy ip - 2 * C ip iq * C ip iy * C iy ip * M iq iy *
    P iy ip - 2 * C ip iq * C iq ip * C iy ip * M ip iy * P iy iy - 2 * C ip iq * C iq iy *
    C iy ip * M ip iy * P iy ip - 2 * C ip iq * M iq ip * M iq iy * P iy iq * P iy iy - 2 *
    C ip iy * C iq ip * C iy ip * M ip iy * P iy iq - 2 * C ip iy * C iq ip * C iy iq * M ip iy *
    P iy ip - C ip iy * C iq iy * C iy ip * M ip iq * P iy ip - C ip iy * C iy ip * C iy iq *
    M ip iy * P iq ip - 2 * C ip iy * C iy ip ^ 2 * M ip iy * P ip ip - 2 * C ip iy * M ip ip *
    M iq ip * P iy iq * P iy iy - 2 * C ip iy * M ip ip * M iy iy * P iy ip * P iy iy - C ip iy *
    M ip iq * M iy iy * P iq ip * P iy ip - 2 * C ip iy * M ip iy * M iy ip * P ip ip * P iy ip -
    C ip iy * M ip iy * M iy iq * P iq ip * P iy ip - 2 * C ip iy * M ip iy * M iy iy *
    P iy ip ^ 2 - 2 * C ip iy * M iq ip * M iy iy * P iq iq * P iy iq - 2 * C ip iy * M iq iq *
    M iq iy * P iy ip * P iy iq - 2 * C ip iy ^ 2 * C iy ip * M ip ip * P iy ip - 2 * C iq ip *
    M ip iy * M iq iq * P iy iq * P iy iy - C iq iy * M ip iq * M iq ip * P iy iq * P iy iy - 2 *
    C iq iy * M ip iy * M iq ip * P iy iq ^ 2 - 2 * C iy ip * M ip ip * M ip iy * P ip iy *
    P iy ip - C iy ip * M ip iq * M ip iy * P iq ip * P iy iy - C iy ip * M ip iq * M ip iy *
    P iq iy * P iy ip - 2 * C iy ip * M ip iy * M iq ip * P ip iy * P iy iq - 2 * C iy ip *
    M ip iy * M iy iy * P ip ip * P iy iy - 2 * C iy ip * M ip iy ^ 2 * P iy ip * P iy iy - 2 *
    C iy iq * M ip iy * M iq ip * P iq iq * P iy iy - C iy iq * M ip iy * M iq ip * P iq iy *
    P iy iq - 2 * C iy iy * M ip ip * M ip iy * P iy ip * P iy iy - 2 * C iy iy * M ip iy *
    M iy iy * P ip ip * P iy ip) / 4 + ci ν * rs ν l 1 ^ 3 * (4 * C ip ip * C ip iq * C ip iy *
    C iq ip * C iy ip + 2 * C ip ip * C ip iq * C iq iy * M iq ip * P iy iq + 2 * C ip ip *
    C ip iy * C iq ip * M iq iq * P iy iq + 2 * C ip ip * C ip iy * C iy ip * M ip iq * P iq ip +
    4 * C ip ip * C ip iy * C iy ip * M ip iy * P iy ip + 2 * C ip ip * C ip iy * C iy iq *
    M iq ip * P iq iq + 4 * C ip ip * C ip iy * C iy iy * M ip ip * P iy ip + 4 * C ip ip *
    C iy ip * C iy iy * M ip iy * P ip ip + 2 * C ip ip * M ip ip * M iq ip * P ip iy * P iy iq +
    C ip ip * M ip iq * M iq ip * P iq iy * P iy iq + 2 * C ip ip ^ 2 * C ip iq * C iq iy *
    C iy ip + 2 * C ip ip ^ 2 * C ip iy * C iq ip * C iy iq + 2 * C ip ip ^ 2 * C ip iy * M iy ip *
    P ip ip + C ip ip ^ 2 * C ip iy * M iy iq * P iq ip + 2 * C ip ip ^ 2 * C iy ip * M ip ip *
    P ip iy + C ip ip ^ 2 * C iy ip * M ip iq * P iq iy + 2 * C ip iq * C ip iy * C iy ip *
    M iq ip * P iq iq + 2 * C ip iq * C ip iy * C iy ip * M iq iy * P iy ip + 4 * C ip iq *
    C ip iy * C iy iy * M iq ip * P iy ip + 2 * C ip iq * C iq iq * C iq iy * M iq ip * P iy iq +
    2 * C ip iq * C iq iy * C iy ip * C iy iy ^ 2 + 2 * C ip iq * C iq iy * C iy ip * M iq ip *
    P ip iq + 2 * C ip iy * C iq ip * C iq iq * M iq iq * P iy iq + 2 * C ip iy * C iq ip *
    C iy ip * M ip iy * P iy iq + 2 * C ip iy * C iq ip * C iy ip * M iq iq * P ip iq + 2 *
    C ip iy * C iq ip * C iy iq * C iy iy ^ 2 + 2 * C ip iy * C iq ip * C iy iq * M iq ip *
    P ip iq + 4 * C ip iy * C iq ip * C iy iy * M ip ip * P iy iq + 2 * C ip iy * C iq iq *
    C iy iq * M iq ip * P iq iq + 4 * C ip iy * C iq iy * C iy ip * C iy iq * C iy iy + 4 *
    C ip iy * C iy ip * C iy iy * M iy ip * P ip iy + 2 * C ip iy * C iy ip * C iy iy * M iy iq *
    P iq iy + 4 * C ip iy * C iy ip ^ 2 * M ip iy * P ip ip + 2 * C ip iy * C iy iy ^ 2 * M iy ip *
    P ip ip + C ip iy * C iy iy ^ 2 * M iy iq * P iq ip + 2 * C ip iy * M ip ip * M iq iy *
    P iy ip * P iy iq + 4 * C ip iy * M ip iy * M iq ip * P iy ip * P iy iq + 2 * C ip iy *
    M iq ip * M iy ip * P ip ip * P ip iq + C ip iy * M iq ip * M iy iq * P ip iq * P iq ip + 4 *
    C ip iy ^ 2 * C iy ip * M ip ip * P iy ip + 2 * C iq iq * M ip ip * M iq ip * P ip iy *
    P iy iq + C iq iq * M ip iq * M iq ip * P iq iy * P iy iq + 2 * C iy ip * C iy iy ^ 2 *
    M ip ip * P ip iy + C iy ip * C iy iy ^ 2 * M ip iq * P iq iy + 2 * C iy ip * M ip ip *
    M iq ip * P ip iq * P ip iy + C iy ip * M ip iq * M iq ip * P ip iq * P iq iy + 2 * C iy ip *
    M ip iy * M iq iy * P ip ip * P iy iq + 4 * C iy iy * M ip iy * M iq ip * P ip ip * P iy iq -
    2 * C ip ip * C ip iq * C ip iy * M iq ip * P iy ip - 4 * C ip ip * C ip iq * C iq iy *
    C iy ip * C iy iy - 4 * C ip ip * C ip iy * C iq ip * C iy iq * C iy iy - 2 * C ip ip *
    C ip iy * C iq ip * M ip ip * P iy iq - 4 * C ip ip * C ip iy * C iq iy * C iy ip * C iy iq -
    4 * C ip ip * C ip iy * C iy ip * M iy ip * P ip iy - 2 * C ip ip * C ip iy * C iy ip *
    M iy iq * P iq iy - 4 * C ip ip * C ip iy * C iy iy * M iy ip * P ip ip - 2 * C ip ip *
    C ip iy * C iy iy * M iy iq * P iq ip - 4 * C ip ip * C iy ip * C iy iy * M ip ip * P ip iy -
    2 * C ip ip * C iy ip * C iy iy * M ip iq * P iq iy - 2 * C ip ip * M ip iy * M iq ip *
    P ip ip * P iy iq - 2 * C ip ip ^ 2 * C ip iy * M ip ip * P iy ip - 2 * C ip ip ^ 2 * C iy ip *
    M ip iy * P ip ip - 4 * C ip iq * C ip iy * C iq ip * C iy ip * C iy iy - 2 * C ip iq *
    C ip iy * C iq iq * M iq ip * P iy ip - 4 * C ip iq * C ip iy * C iq iy * C iy ip ^ 2 - 2 *
    C ip iq * C ip iy * C iy ip * M iq ip * P ip ip - 2 * C ip iq * C iq iy * C iy ip * M iq iy *
    P iy iq - 4 * C ip iq * C iq iy * C iy iy * M iq ip * P iy iq - 2 * C ip iy * C iq ip *
    C iq iq * M ip ip * P iy iq - 2 * C ip iy * C iq ip * C iy ip * M ip ip * P ip iq - 2 *
    C ip iy * C iq ip * C iy iq * M iq iy * P iy iq - 4 * C ip iy * C iq ip * C iy iy * M iq iq *
    P iy iq - 2 * C ip iy * C iq iy * C iy ip * M iq iq * P iy iq - 4 * C ip iy * C iq iy *
    C iy iq * M iq ip * P iy iq - 2 * C ip iy * C iy ip * C iy iq * M iq iy * P iq iq - 2 *
    C ip iy * C iy ip * C iy iy * M ip iq * P iq ip - 4 * C ip iy * C iy ip * C iy iy * M ip iy *
    P iy ip - 4 * C ip iy * C iy ip ^ 2 * M ip ip * P ip iy - 2 * C ip iy * C iy ip ^ 2 * M ip iq *
    P iq iy - 4 * C ip iy * C iy iq * C iy iy * M iq ip * P iq iq - 2 * C ip iy * C iy iy ^ 2 *
    M ip ip * P iy ip - 2 * C ip iy * M ip ip * M iq ip * P ip iq * P iy ip - 4 * C ip iy *
    M iq ip * M iy ip * P ip iy * P iy iq - 2 * C ip iy * M iq ip * M iy iq * P iq iy * P iy iq -
    2 * C ip iy * M iq iy * M iy ip * P ip ip * P iy iq - C ip iy * M iq iy * M iy iq * P iq ip *
    P iy iq - 4 * C ip iy ^ 2 * C iq ip * C iy ip * C iy iq - 4 * C ip iy ^ 2 * C iy ip * M iy ip *
    P ip ip - 2 * C ip iy ^ 2 * C iy ip * M iy iq * P iq ip - 2 * C iq iq * M ip iy * M iq ip *
    P ip ip * P iy iq - 2 * C iy ip * C iy iy ^ 2 * M ip iy * P ip ip - 2 * C iy ip * M ip ip *
    M iq iy * P ip iy * P iy iq - C iy ip * M ip iq * M iq iy * P iq iy * P iy iq - 2 * C iy ip *
    M ip iy * M iq ip * P ip ip * P ip iq - 4 * C iy iy * M ip ip * M iq ip * P ip iy * P iy iq -
    2 * C iy iy * M ip iq * M iq ip * P iq iy * P iy iq) / 4 + ci ν * rs ν l 3 * rs ν l 5 ^ 2 * (2 *
    C iy iy * M ip ip * M ip iy * P iy ip * P iy iy + C iy iy * M ip iq * M iq iy * P iy ip *
    P iy iy + 2 * C iy iy * M ip iy * M iy iy * P ip ip * P iy ip + C iy iy * M ip iy * M iy iy *
    P iq ip * P iy iq - 2 * C ip ip * M ip ip * M ip iy * P iy ip * P iy iy - C ip ip * M ip iq *
    M iq iy * P iy ip * P iy iy - 2 * C ip ip * M ip iy * M iy iy * P ip ip * P iy ip - C ip ip *
    M ip iy * M iy iy * P iq ip * P iy iq) / 4 + ci ν * rs ν l 3 ^ 2 * rs ν l 5 * (6 * C ip iq *
    M iq iy * M iy iy * P iy ip * P iy iy + 6 * C ip iy * M ip ip * M iy iy * P iy ip * P iy iy +
    3 * C ip iy * M ip iy * M iy ip * P iy ip * P iy iy + 6 * C ip iy * M ip iy * M iy iy *
    P iy ip ^ 2 + 6 * C iq ip * M ip iy * M iy iy * P iy iq * P iy iy + 3 * C iq iy * M ip iq *
    M iy iy * P iy ip * P iy iy + 2 * C iq iy * M ip iy * M iy iq * P iy ip * P iy iy + 3 *
    C iq iy * M ip iy * M iy iy * P iy ip * P iy iq + 6 * C iy ip * M ip iy * M iy iy * P ip ip *
    P iy iy + 3 * C iy ip * M ip iy * M iy iy * P ip iy * P iy ip + 6 * C iy ip * M ip iy ^ 2 *
    P iy ip * P iy iy + 3 * C iy iq * M ip iy * M iq iy * P iy ip * P iy iy + 3 * C iy iq *
    M ip iy * M iy iy * P iq ip * P iy iy + 2 * C iy iq * M ip iy * M iy iy * P iq iy * P iy ip +
    6 * C iy iy * M ip ip * M ip iy * P iy ip * P iy iy + 3 * C iy iy * M ip iq * M iq iy *
    P iy ip * P iy iy + 6 * C iy iy * M ip iy * M iy iy * P ip ip * P iy ip + 3 * C iy iy *
    M ip iy * M iy iy * P iq ip * P iy iq - 6 * C ip ip * M ip ip * M ip iy * P iy ip * P iy iy -
    3 * C ip ip * M ip iq * M iq iy * P iy ip * P iy iy - 6 * C ip ip * M ip iy * M iy iy *
    P ip ip * P iy ip - 3 * C ip ip * M ip iy * M iy iy * P iq ip * P iy iq) / 12 + ci ν *
    rs ν l 3 ^ 3 * (12 * C ip ip * C ip iq * C iq ip * M ip iy * P iy ip + 6 * C ip ip * M ip iq *
    M ip iy * P iq ip * P iy ip + 6 * C ip ip * M ip iy * M iq ip * P iq iq * P iy iq + 6 *
    C ip ip ^ 2 * C ip iq * M iq iy * P iy ip + 6 * C ip ip ^ 2 * C ip iy * M ip ip * P iy ip + 6 *
    C ip ip ^ 2 * C iq ip * M ip iy * P iy iq + 3 * C ip ip ^ 2 * C iq iy * M ip iq * P iy ip + 6 *
    C ip ip ^ 2 * C iy ip * M ip iy * P ip ip + 3 * C ip ip ^ 2 * C iy iq * M ip iy * P iq ip + 6 *
    C ip iq * C iy iy ^ 2 * M iq iy * P iy ip + 6 * C ip iq * M ip iy * M iq ip * P iq iq *
    P iy ip + 6 * C ip iq * M iq ip * M iq iy * P ip iq * P iy ip + 12 * C ip iy * C iy ip *
    C iy iy * M ip iy * P iy ip + 6 * C ip iy * C iy iy ^ 2 * M ip ip * P iy ip + 6 * C ip iy *
    M ip ip * M iq ip * P ip iq * P iy ip + 6 * C iq ip * C iy iy ^ 2 * M ip iy * P iy iq + 6 *
    C iq ip * M ip iy * M iq ip * P ip iq * P iy iq + 6 * C iq ip * M ip iy * M iq iq * P ip iq *
    P iy ip + 6 * C iq iq * M ip iy * M iq ip * P iq iq * P iy iq + 6 * C iq iy * C iy iq *
    C iy iy * M ip iy * P iy ip + 3 * C iq iy * C iy iy ^ 2 * M ip iq * P iy ip + 3 * C iq iy *
    M ip iq * M iq ip * P ip iq * P iy ip + 6 * C iy ip * C iy iy ^ 2 * M ip iy * P ip ip + 6 *
    C iy ip * M ip iy * M iq ip * P ip ip * P ip iq + 3 * C iy iq * C iy iy ^ 2 * M ip iy *
    P iq ip + 3 * C iy iq * M ip iy * M iq ip * P ip iq * P iq ip + 12 * C iy iy * M ip iy *
    M iq iy * P iy ip * P iy iq + 6 * C iy iy * M ip iy * M iy ip * P ip iy * P iy ip + 4 *
    C iy iy * M ip iy * M iy iq * P iq iy * P iy ip - 12 * C ip ip * C ip iq * C iy iy * M iq iy *
    P iy ip - 12 * C ip ip * C ip iy * C iy ip * M ip iy * P iy ip - 12 * C ip ip * C ip iy *
    C iy iy * M ip ip * P iy ip - 12 * C ip ip * C iq ip * C iy iy * M ip iy * P iy iq - 6 *
    C ip ip * C iq iy * C iy iq * M ip iy * P iy ip - 6 * C ip ip * C iq iy * C iy iy * M ip iq *
    P iy ip - 12 * C ip ip * C iy ip * C iy iy * M ip iy * P ip ip - 6 * C ip ip * C iy iq *
    C iy iy * M ip iy * P iq ip - 12 * C ip ip * M ip iy * M iq iy * P iy ip * P iy iq - 6 *
    C ip ip * M ip iy * M iy ip * P ip iy * P iy ip - 4 * C ip ip * M ip iy * M iy iq * P iq iy *
    P iy ip - 12 * C ip iq * C iq ip * C iy iy * M ip iy * P iy ip - 6 * C ip iq * M ip iy *
    M iq ip * P ip ip * P iy ip - 12 * C ip iq * M ip iy * M iq iy * P iy ip ^ 2 - 12 * C ip iy *
    M ip ip * M ip iy * P iy ip ^ 2 - 6 * C iq ip * M ip ip * M ip iy * P ip iq * P iy ip - 12 *
    C iq ip * M ip iy ^ 2 * P iy ip * P iy iq - 6 * C iq iy * M ip iq * M ip iy * P iy ip ^ 2 - 12 *
    C iy ip * M ip iy ^ 2 * P ip ip * P iy ip - 6 * C iy iq * M ip iy ^ 2 * P iq ip * P iy ip - 6 *
    C iy iy * M ip iq * M ip iy * P iq ip * P iy ip - 12 * C iy iy * M ip iy * M iq ip * P iq iq *
    P iy iq) / 12 + ci ν ^ 2 * rs ν l (-1) * rs ν l 1 * (4 * C ip iq * C iq ip * C iq iy * M iy iq *
    P iy iy + 4 * C ip iq * C iq ip * C iy iq * M iy iy * P iq iy + 4 * C ip iq * C iq iq *
    C iq iy * M iy ip * P iy iy + 4 * C ip iq * C iq iq * C iy ip * M iy iy * P iq iy + 4 *
    C ip iq * C iq iy * C iy ip * M iy iq * P iq iy + 4 * C ip iq * C iq iy * C iy iq * M iy ip *
    P iq iy + 2 * C ip iq * M ip ip * M iy ip * P iq iy * P iy iy + 4 * C ip iq * M iq ip *
    M iy ip * P ip iy * P iy iy + 2 * C ip iq * M iq iq * M iy ip * P iq iy * P iy iy + 4 *
    C ip iq * M iy ip * M iy iy * P ip ip * P iq iy + 2 * C ip iq * M iy ip * M iy iy * P ip iy *
    P iq ip + 2 * C ip iq * M iy iq * M iy iy * P iq ip * P iq iy + 4 * C ip iy * C iq ip *
    C iq iq * M iy iq * P iy iy + 4 * C ip iy * C iq ip * C iy iq * M iy iq * P iq iy + 4 *
    C ip iy * C iq iq * C iy iq * M iy ip * P iq iy + 4 * C ip iy * C iy ip ^ 2 * M ip iy *
    P ip ip + 4 * C ip iy * M ip ip * M iq ip * P iy iq * P iy iy + 4 * C ip iy * M ip ip *
    M iy iy * P ip ip * P iy ip + 2 * C ip iy * M ip ip ^ 2 * P iy ip * P iy iy + 6 * C ip iy *
    M ip iy * M iy ip * P ip ip * P iy ip + 4 * C ip iy * M iq ip * M iy iq * P ip ip * P iy iy +
    2 * C ip iy * M iq iq * M iy iq * P iq ip * P iy iy + 4 * C ip iy * M iq iy * M iy ip *
    P ip iq * P iy ip + 2 * C ip iy * M iy ip * M iy iq * P iq iq * P iq iy + 4 * C ip iy *
    M iy ip ^ 2 * P ip iq * P iq iy + 4 * C ip iy ^ 2 * C iy ip * M ip ip * P iy ip + 4 * C iq ip *
    C iq iq * C iy iq * M iy iy * P ip iy + 4 * C iq ip * C iq iy * C iy iq * M iy iq * P ip iy +
    4 * C iq ip * M ip ip * M iy iq * P ip iy * P iy iy + 2 * C iq ip * M ip iq * M iy ip *
    P ip iy * P iy iy + 2 * C iq ip * M ip iq * M iy iq * P iq iy * P iy iy + 4 * C iq ip *
    M iy ip * M iy iy * P ip iq * P ip iy + 2 * C iq ip * M iy iq * M iy iy * P ip ip * P ip iy +
    2 * C iq ip * M iy iq * M iy iy * P ip iy * P iq iq + 4 * C iq iq * C iq iy * C iy ip *
    M iy iq * P ip iy + C iq iq * M ip iq * M iy ip * P iq iy * P iy iy + C iq iq * M iy iq *
    M iy iy * P ip iy * P iq ip + 4 * C iq iy * M ip ip * M iy ip * P ip iq * P iy iy + 2 *
    C iq iy * M ip iq * M iy ip * P iq iq * P iy iy + 4 * C iq iy * M iy ip * M iy iq * P ip ip *
    P ip iy + 2 * C iq iy * M iy iq ^ 2 * P ip iy * P iq ip + 4 * C iy ip * M ip ip * M ip iy *
    P ip ip * P iy iy + 6 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip + 4 * C iy ip *
    M ip ip * M iy iy * P ip iq * P iq iy + 2 * C iy ip * M ip iq * M iy iy * P iq iq * P iq iy +
    2 * C iy ip * M ip iy * M iy iy * P ip ip ^ 2 + 4 * C iy ip * M iq ip * M iy iq * P ip iy ^ 2 +
    2 * C iy ip * M iq iq * M iy iq * P ip iy * P iq iy + 4 * C iy ip * M iq iy * M iy iy *
    P ip ip * P ip iq + 4 * C iy iq * M ip ip * M iy ip * P ip iy * P iq iy + 2 * C iy iq *
    M ip iq * M iy ip * P iq iy ^ 2 + 4 * C iy iq * M iq ip * M iy iy * P ip ip * P ip iy + 2 *
    C iy iq * M iq iq * M iy iy * P ip iy * P iq ip - 4 * C ip ip * C ip iq * C iq iy * M iy ip *
    P iy iy - 4 * C ip ip * C ip iq * C iy ip * M iy iy * P iq iy - 4 * C ip ip * C ip iy *
    C iq ip * M iy iq * P iy iy - 4 * C ip ip * C ip iy * C iy iq * M iy ip * P iq iy - 4 *
    C ip ip * C iq ip * C iy iq * M iy iy * P ip iy - 4 * C ip ip * C iq iy * C iy ip * M iy iq *
    P ip iy - C ip ip * M ip iq * M iy ip * P iq iy * P iy iy - C ip ip * M iy iq * M iy iy *
    P ip iy * P iq ip - 4 * C ip iq * C ip iy * C iq ip * M iy ip * P iy iy - 8 * C ip iq *
    C ip iy * C iq iy * M iy ip * P iy ip - 4 * C ip iq * C ip iy * C iy ip * M iq ip * P iy iy -
    4 * C ip iq * C ip iy * C iy ip * M iy ip * P iq iy - 4 * C ip iq * C ip iy * C iy ip *
    M iy iy * P iq ip - 4 * C ip iq * C iq ip * C iy ip * M iy iy * P ip iy - 4 * C ip iq *
    C iq iy * C iy ip * M ip ip * P iy iy - 4 * C ip iq * C iq iy * C iy ip * M iy ip * P ip iy -
    4 * C ip iq * C iq iy * C iy ip * M iy iy * P ip ip - 4 * C ip iq * C iq iy * C iy ip *
    M iy iy * P iq iq - 4 * C ip iq * C iq iy * C iy iq * M iq ip * P iy iy - 4 * C ip iq *
    C iq iy ^ 2 * M iy ip * P iy iq - 4 * C ip iq * C iy ip * C iy iq * M iq iy * P iq iy - 4 *
    C ip iq * C iy ip ^ 2 * M ip iy * P iq iy - 4 * C ip iq * C iy ip ^ 2 * M iq iy * P ip iy - 4 *
    C ip iq * M ip ip * M iy iy * P iq iy * P iy ip - 4 * C ip iq * M ip iy * M iy ip * P iq ip *
    P iy iy - 4 * C ip iq * M iq ip * M iy iy * P ip iy * P iy ip - 4 * C ip iq * M iq ip *
    M iy iy * P iq iy * P iy iq - 4 * C ip iq * M iq iy * M iy ip * P ip ip * P iy iy - 4 *
    C ip iq * M iq iy * M iy ip * P iq iq * P iy iy - 4 * C ip iy * C iq ip * C iy ip * M ip iq *
    P iy iy - 4 * C ip iy * C iq ip * C iy ip * M iy iq * P ip iy - 4 * C ip iy * C iq ip *
    C iy iq * M iy ip * P ip iy - 4 * C ip iy * C iq ip * C iy iq * M iy iy * P ip ip - 4 *
    C ip iy * C iq iy * C iy ip * M iy iq * P ip ip - 4 * C ip iy * C iq iy * C iy iq * M iy ip *
    P iq iq - 4 * C ip iy * C iy ip * C iy iq * M ip ip * P iq iy - 4 * C ip iy * C iy ip *
    C iy iq * M iq iy * P ip ip - 4 * C ip iy * C iy ip ^ 2 * M ip ip * P ip iy - 4 * C ip iy *
    C iy iq ^ 2 * M iq ip * P iq iy - 8 * C ip iy * M ip ip * M iy ip * P ip ip * P iy iy - 8 *
    C ip iy * M ip ip * M iy ip * P ip iy * P iy ip - 4 * C ip iy * M ip ip * M iy iq * P iq ip *
    P iy iy - C ip iy * M ip iq * M iq ip * P iy ip * P iy iy - C ip iy * M ip iq * M iy ip *
    P iq ip * P iy iy - 6 * C ip iy * M ip iq * M iy ip * P iq iy * P iy ip - 4 * C ip iy *
    M iq ip * M iq iq * P iy iq * P iy iy - 4 * C ip iy * M iq ip * M iy iq * P iq iq * P iy iy -
    4 * C ip iy * M iq ip * M iy iy * P ip ip * P iy iq - C ip iy * M iy ip * M iy iq * P ip iy *
    P iq ip - 4 * C ip iy * M iy ip * M iy iy * P ip ip ^ 2 - 4 * C ip iy * M iy ip ^ 2 * P ip ip *
    P ip iy - 2 * C ip iy * M iy iq * M iy iy * P ip ip * P iq ip - 4 * C ip iy ^ 2 * C iq ip *
    M iy iq * P iy ip - 4 * C ip iy ^ 2 * C iy ip * M iy ip * P ip ip - 4 * C ip iy ^ 2 * C iy iq *
    M iq ip * P iy ip - 4 * C ip iy ^ 2 * C iy iq * M iy ip * P iq ip - 4 * C iq ip * C iy ip *
    C iy iq * M ip iy * P ip iy - 4 * C iq ip * M ip iq * M iy iy * P ip iy * P iy ip - 4 *
    C iq ip * M ip iy * M iy iq * P ip ip * P iy iy - 4 * C iq iy * C iy ip ^ 2 * M ip iq *
    P ip iy - 4 * C iq iy * M ip ip * M iy ip * P ip iy * P iy iq - 4 * C iq iy * M ip ip *
    M iy iq * P ip iy * P iy ip - 4 * C iq iy * M ip iq * M iy ip * P ip ip * P iy iy - C iq iy *
    M ip iq * M iy ip * P iq iy * P iy iq - 4 * C iq iy * M ip iy * M iy ip * P ip ip * P iy iq -
    4 * C iq iy * M iq ip * M iy iq * P ip iy * P iy iq - 2 * C iy ip * M ip ip * M ip iq *
    P iq iy * P iy iy - 4 * C iy ip * M ip ip * M iy ip * P ip iy ^ 2 - 8 * C iy ip * M ip ip *
    M iy iy * P ip ip * P ip iy - 4 * C iy ip * M ip ip ^ 2 * P ip iy * P iy iy - C iy ip *
    M ip iq * M iq iy * P ip iy * P iy ip - C iy ip * M ip iq * M iy ip * P ip iy * P iq iy - 4 *
    C iy ip * M ip iq * M iy iy * P ip ip * P iq iy - C iy ip * M ip iq * M iy iy * P ip iy *
    P iq ip - 8 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy - 6 * C iy ip * M ip iy *
    M iy iq * P ip iy * P iq ip - 4 * C iy ip * M iq iq * M iq iy * P ip iy * P iy iq - 4 *
    C iy ip * M iq iy * M iy iq * P ip iy * P iq iq - 4 * C iy iq * M ip ip * M iq ip * P ip iy *
    P iy iy - 4 * C iy iq * M ip ip * M iy iy * P ip iy * P iq ip - C iy iq * M ip iq * M iq ip *
    P iq iy * P iy iy - 4 * C iy iq * M ip iy * M iq ip * P ip ip * P iy iy - 4 * C iy iq *
    M ip iy * M iy ip * P ip ip * P iq iy - 4 * C iy iq * M iq ip * M iy iy * P ip iy *
    P iq iq) / 16 + ci ν ^ 2 * rs ν l (-1) * rs ν l 3 * (4 * C ip iq * M iq iy * M iy ip * P iq iy *
    P iy iq + 4 * C ip iq * M iq iy * M iy iq * P iq iy * P iy ip + 4 * C ip iy * M ip ip *
    M iy ip * P iq iy * P iy iq + 4 * C ip iy * M iq ip * M iy iq * P ip iy * P iy ip + 4 *
    C iq ip * M ip iy * M iy iq * P iq iy * P iy iq + 4 * C iq ip * M iq iy * M iy iq * P ip iy *
    P iy iq + 4 * C iq iq * M ip iy * M iy ip * P iq iy * P iy iq + 4 * C iq iq * M iq iy *
    M iy iq * P ip iy * P iy ip + 2 * C iq iy * M ip iq * M iy ip * P iq iy * P iy iq + 2 *
    C iq iy * M iq iq * M iy iq * P ip iy * P iy ip + 4 * C iy ip * M ip iy * M iy ip * P ip iq *
    P iq iy + 4 * C iy ip * M iq iy * M iy iq * P ip ip * P ip iy + 2 * C iy iq * M ip iy *
    M iy ip * P iq iq * P iq iy + 2 * C iy iq * M iq iy * M iy iq * P ip iy * P iq ip - 4 *
    C ip ip * M ip iy * M iy ip * P iq iy * P iy iq - 4 * C ip ip * M iq iy * M iy iq * P ip iy *
    P iy ip - 4 * C ip iq * M ip iy * M iy ip * P iq iy * P iy ip - 4 * C ip iq * M iq iy *
    M iy ip * P ip iy * P iy ip - 4 * C ip iy * M ip ip * M iy ip * P ip iy * P iy ip - 4 *
    C ip iy * M ip iy * M iy ip * P ip ip * P iy ip - 4 * C ip iy * M ip iy * M iy ip * P iq ip *
    P iy iq - 4 * C ip iy * M iq iy * M iy iq * P ip ip * P iy ip - 4 * C iq ip * M ip iy *
    M iy ip * P ip iy * P iy iq - 4 * C iq ip * M ip iy * M iy iq * P ip iy * P iy ip - C iq iy *
    M ip iq * M iy ip * P ip iy * P iy ip - 4 * C iq iy * M ip iy * M iy ip * P iq iq * P iy iq -
    4 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip - 4 * C iy ip * M ip ip * M ip iy *
    P iq iy * P iy iq - 4 * C iy ip * M ip iq * M iq iy * P ip iy * P iy ip - 4 * C iy ip *
    M ip iy * M iy ip * P ip ip * P ip iy - 4 * C iy iq * M ip iy * M iq ip * P iq iy * P iy iq -
    C iy iq * M ip iy * M iy ip * P ip iy * P iq ip) / 16 + ci ν ^ 2 * rs ν l (-1) ^ 2 * (4 *
    C ip ip * C ip iq * C ip iy * M iy ip * P iq ip + 8 * C ip ip * C ip iq * C iq ip * M iy ip *
    P ip iy + 4 * C ip ip * C ip iq * C iq iy * M iy ip * P ip ip + 4 * C ip ip * C ip iq *
    C iq iy * M iy ip * P iq iq + 4 * C ip ip * C ip iq * C iy ip * M ip ip * P iq iy + 4 *
    C ip ip * C ip iq * C iy iq * M iq ip * P iq iy + 4 * C ip ip * C ip iy * C iq ip * M iy iq *
    P ip ip + 4 * C ip ip * C iq ip * C iy ip * M ip iq * P ip iy + 4 * C ip ip * C iq ip *
    C iy iq * M iq iq * P ip iy + 8 * C ip ip * M ip ip * M iy ip * P ip ip * P ip iy + 4 *
    C ip ip * M ip ip * M iy iq * P ip iy * P iq ip + 4 * C ip ip * M ip iq * M iy ip * P ip ip *
    P iq iy + 2 * C ip ip * M ip iq * M iy ip * P ip iy * P iq ip + 4 * C ip ip * M iq ip *
    M iq iq * P ip iy * P iy iq + 4 * C ip ip * M iq ip * M iy iq * P ip iy * P iq iq + 4 *
    C ip ip ^ 2 * C ip iq * M iy ip * P iq iy + 4 * C ip ip ^ 2 * C iq ip * M iy iq * P ip iy + 4 *
    C ip iq * C ip iy * C iq ip * M iy ip * P ip ip + 4 * C ip iq * C ip iy * C iy iq * M iq ip *
    P iq ip + 4 * C ip iq * C iq ip * C iy ip * M iq iq * P ip iy + 4 * C ip iq * C iq ip *
    C iy iq * M ip ip * P iq iy + 8 * C ip iq * C iq ip * C iy iq * M iq ip * P ip iy + 4 *
    C ip iq * C iq ip * C iy iy * M iy iq * P iq iy + 4 * C ip iq * C iq iq * C iy ip * M iq ip *
    P ip iy + 4 * C ip iq * C iq iq * C iy iy * M iy ip * P iq iy + 4 * C ip iq * C iq iy *
    C iy iq * M iq ip * P ip ip + 4 * C ip iq * C iq iy * C iy iq * M iq ip * P iq iq + 2 *
    C ip iq * M ip ip * M iy ip * P ip iy * P iq ip + 2 * C ip iq * M ip iq * M iq ip * P iq iy *
    P iy ip + 4 * C ip iq * M iq ip * M iq iq * P iq iy * P iy iq + 4 * C ip iq * M iq ip *
    M iy ip * P ip iq * P iq iy + 4 * C ip iq * M iq ip * M iy ip * P ip iy * P iq iq + 4 *
    C ip iq * M iq ip * M iy iq * P ip iy * P iq ip + 2 * C ip iq * M iq iy * M iy ip * P ip iy *
    P iy ip + 4 * C ip iq * M iy ip * M iy iq * P iq iy ^ 2 + 4 * C ip iq ^ 2 * C iy ip * M iq ip *
    P iq iy + 4 * C ip iy * C iq ip * C iy iq * M iq iq * P ip ip + 4 * C ip iy * C iq iq *
    C iy iq * M iq ip * P ip ip + 4 * C ip iy * C iy ip * C iy iy * M ip ip * P ip ip + 4 *
    C ip iy * C iy ip ^ 2 * M ip ip * P ip iy + 2 * C ip iy * M ip ip * M iy ip * P ip iy *
    P iy ip + 2 * C ip iy * M ip iq * M iy ip * P ip ip * P iq ip + 2 * C ip iy * M ip iy *
    M iy ip * P ip ip * P iy ip + 4 * C ip iy * M iq ip * M iy ip * P ip ip * P ip iq + 4 *
    C ip iy * M iq ip * M iy ip * P ip iy * P iy iq + 4 * C ip iy * M iq ip * M iy iq * P ip ip *
    P iq iq + 4 * C ip iy * M iq iy * M iy ip * P ip ip * P iy iq + 4 * C ip iy ^ 2 * C iy ip *
    M iy ip * P ip ip + 4 * C iq ip * C iq iq * C iy iy * M iy iq * P ip iy + 4 * C iq ip *
    M ip ip * M iy iq * P ip iy * P iq iq + 2 * C iq ip * M ip iq * M iq iq * P ip iy * P iy ip +
    2 * C iq ip * M ip iq * M iy ip * P ip ip * P ip iy + 2 * C iq ip * M ip iy * M iy ip *
    P ip iy * P iy iq + 4 * C iq ip * M iq ip * M iy iq * P ip iq * P ip iy + 4 * C iq ip *
    M iq iq ^ 2 * P ip iy * P iy iq + 4 * C iq ip * M iy iq ^ 2 * P ip iy * P iq iy + 4 *
    C iq ip ^ 2 * C iy iq * M ip iq * P ip iy + C iq iq * M ip iq * M iq ip * P ip iy * P iy ip +
    4 * C iq iq * M iq iy * M iy ip * P ip iy * P iy iq + 4 * C iq iq * M iy ip * M iy iq *
    P ip iy * P iq iy + 2 * C iy ip * M ip ip * M ip iq * P ip iy * P iq ip + 2 * C iy ip *
    M ip ip * M ip iy * P ip iy * P iy ip + 4 * C iy ip * M ip ip * M iq ip * P ip iq * P ip iy +
    4 * C iy ip * M ip ip * M iq iy * P ip iy * P iy iq + 4 * C iy ip * M ip iq * M iq ip *
    P ip iy * P iq iq + 2 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy + 4 * C iy ip *
    M iq iy * M iy ip * P ip iq * P ip iy + 8 * C iy iq * M ip ip * M iq ip * P ip ip * P ip iy +
    4 * C iy iq * M ip ip * M iq iq * P ip iy * P iq ip + 4 * C iy iq * M ip iq * M iq ip *
    P ip ip * P iq iy + 2 * C iy iq * M ip iq * M iq ip * P ip iy * P iq ip + 8 * C iy iq *
    M iq ip * M iq iq * P ip iy * P iq iq + 4 * C iy iy * M ip ip * M iq ip * P ip iy * P iy iq +
    4 * C iy iy * M ip ip * M iy ip * P ip iq * P iq iy + 2 * C iy iy * M ip ip ^ 2 * P ip iy *
    P iy ip + 2 * C iy iy * M ip iq * M iy ip * P iq iq * P iq iy + 2 * C iy iy * M ip iy *
    M iy ip * P ip ip ^ 2 + 4 * C iy iy * M iq ip * M iy iq * P ip ip * P ip iy + 2 * C iy iy *
    M iq iq * M iy iq * P ip iy * P iq ip + 4 * C iy iy * M iq iy * M iy ip * P ip ip * P ip iq -
    4 * C ip ip * C ip iq * C iq ip * M iy iq * P iq iy - 4 * C ip ip * C ip iq * C iq iq *
    M iy ip * P iq iy - 4 * C ip ip * C ip iq * C iy iy * M iy ip * P iq iy - 4 * C ip ip *
    C ip iy * C iy ip * M ip ip * P ip ip - 4 * C ip ip * C iq ip * C iq iq * M iy iq * P ip iy -
    4 * C ip ip * C iq ip * C iy iy * M iy iq * P ip iy - 4 * C ip ip * M ip ip * M iq ip *
    P ip iy * P iy iq - 4 * C ip ip * M ip ip * M iy ip * P ip iq * P iq iy - 2 * C ip ip *
    M ip ip ^ 2 * P ip iy * P iy ip - 2 * C ip ip * M ip iq * M iy ip * P iq iq * P iq iy - 2 *
    C ip ip * M ip iy * M iy ip * P ip ip ^ 2 - 4 * C ip ip * M iq ip * M iy iq * P ip ip *
    P ip iy - 2 * C ip ip * M iq iq * M iy iq * P ip iy * P iq ip - 4 * C ip ip * M iq iy *
    M iy ip * P ip ip * P ip iq - 4 * C ip ip * M iq iy * M iy ip * P ip iy * P iy iq - 4 *
    C ip ip * M iy ip * M iy iq * P ip iy * P iq iy - 4 * C ip iq * C ip iy * C iy ip * M iq ip *
    P ip ip - 4 * C ip iq * C ip iy * C iy ip * M iy ip * P iq iy - 4 * C ip iq * C ip iy *
    C iy iy * M iy ip * P iq ip - 4 * C ip iq * C iq ip * C iq iq * M iy ip * P ip iy - 4 *
    C ip iq * C iq ip * C iy iq * M iq iq * P iq iy - 4 * C ip iq * C iq ip * C iy iy * M iy ip *
    P ip iy - 4 * C ip iq * C iq ip ^ 2 * M iy iq * P ip iy - 4 * C ip iq * C iq iy * C iy ip *
    M iy ip * P ip iy - 4 * C ip iq * C iq iy * C iy iq * M iy ip * P iq iy - 4 * C ip iq *
    C iq iy * C iy iy * M iy ip * P ip ip - 4 * C ip iq * C iq iy * C iy iy * M iy ip * P iq iq -
    4 * C ip iq * C iy ip * C iy iy * M ip ip * P iq iy - 4 * C ip iq * C iy ip * C iy iy *
    M iq ip * P ip iy - 4 * C ip iq * C iy iq * C iy iy * M iq ip * P iq iy - 2 * C ip iq *
    M ip ip * M iq ip * P ip iy * P iy ip - 2 * C ip iq * M ip iq * M iy ip * P iq ip * P iq iy -
    2 * C ip iq * M ip iy * M iy ip * P iq iy * P iy ip - 2 * C ip iq * M iq ip * M iq iq *
    P ip iy * P iy ip - 4 * C ip iq * M iq ip * M iy iq * P iq iq * P iq iy - 4 * C ip iq *
    M iq ip ^ 2 * P ip iy * P iy iq - 2 * C ip iq * M iq iq * M iy ip * P ip iy * P iq ip - 4 *
    C ip iq * M iq iy * M iy ip * P iq iy * P iy iq - 4 * C ip iq * M iy ip ^ 2 * P ip iy *
    P iq iy - 4 * C ip iq ^ 2 * C iq ip * M iy ip * P iq iy - 4 * C ip iy * C iq ip * C iy ip *
    M iy iq * P ip iy - 4 * C ip iy * C iq ip * C iy iq * M ip ip * P ip ip - 4 * C ip iy *
    C iq ip * C iy iy * M iy iq * P ip ip - 4 * C ip iy * C iq iy * C iy iq * M iy ip * P ip ip -
    4 * C ip iy * C iy ip * C iy iq * M iq ip * P ip iy - 4 * C ip iy * C iy iq * C iy iy *
    M iq ip * P ip ip - 2 * C ip iy * M ip iq * M iq ip * P ip ip * P iy ip - 4 * C ip iy *
    M iq ip * M iq iq * P ip ip * P iy iq - 4 * C ip iy * M iy ip * M iy iq * P ip ip * P iq iy -
    4 * C ip iy * M iy ip * M iy iq * P ip iy * P iq ip - 4 * C ip iy * M iy ip ^ 2 * P ip ip *
    P ip iy - 4 * C iq ip * C iq iq * C iy iq * M iq iq * P ip iy - 4 * C iq ip * C iy ip *
    C iy iy * M ip iq * P ip iy - 2 * C iq ip * M ip ip * M ip iq * P ip iy * P iy ip - 4 *
    C iq ip * M ip ip * M iq iq * P ip iy * P iy iq - 4 * C iq ip * M ip ip * M iy ip * P ip iq *
    P ip iy - 2 * C iq ip * M ip iq * M iq ip * P ip iy * P iy iq - 2 * C iq ip * M ip iq *
    M iy ip * P ip iy * P iq iq - 2 * C iq ip * M ip iq * M iy iq * P ip iy * P iq ip - 2 *
    C iq ip * M ip iy * M iy iq * P ip iy * P iy ip - 4 * C iq ip * M iq iq * M iy iq * P ip iy *
    P iq iq - 4 * C iq ip * M iq iy * M iy iq * P ip iy * P iy iq - 4 * C iq ip * M iy ip *
    M iy iq * P ip iy ^ 2 - C iq iq * M ip iq * M iy ip * P ip iy * P iq ip - C iq iy * M ip iq *
    M iy ip * P ip iy * P iy ip - 4 * C iq iy * M iq iq * M iy ip * P ip iy * P iy iq - 4 *
    C iq iy * M iy ip * M iy iq * P ip iy * P iq iq - 4 * C iy ip * M ip ip * M iy ip *
    P ip iy ^ 2 - 4 * C iy ip * M ip ip * M iy iq * P ip iy * P iq iy - 2 * C iy ip * M ip iq *
    M iq ip * P ip ip * P ip iy - 4 * C iy ip * M ip iq * M iy ip * P ip iy * P iq iy - 4 *
    C iy ip * M iq ip * M iq iq * P ip iq * P ip iy - 4 * C iy iq * M ip ip * M iq ip * P ip iq *
    P iq iy - 4 * C iy iq * M ip ip * M iq ip * P ip iy * P iq iq - 2 * C iy iq * M ip ip ^ 2 *
    P ip iy * P iq ip - 2 * C iy iq * M ip iq * M iq ip * P iq iq * P iq iy - 2 * C iy iq *
    M ip iy * M iq ip * P ip ip ^ 2 - C iy iq * M ip iy * M iq ip * P ip iy * P iy ip - 4 *
    C iy iq * M iq ip * M iq iq * P ip ip * P ip iy - 4 * C iy iq * M iq ip * M iq iy * P ip ip *
    P ip iq - 4 * C iy iq * M iq ip * M iq iy * P ip iy * P iy iq - 4 * C iy iq * M iq ip *
    M iy iq * P ip iy * P iq iy - 2 * C iy iq * M iq iq ^ 2 * P ip iy * P iq ip - 8 * C iy iy *
    M ip ip * M iy ip * P ip ip * P ip iy - 4 * C iy iy * M ip ip * M iy iq * P ip iy * P iq ip -
    C iy iy * M ip iq * M iq ip * P ip iy * P iy ip - 4 * C iy iy * M ip iq * M iy ip * P ip ip *
    P iq iy - C iy iy * M ip iq * M iy ip * P ip iy * P iq ip - 4 * C iy iy * M iq ip * M iq iq *
    P ip iy * P iy iq - 4 * C iy iy * M iq ip * M iy iq * P ip iy * P iq iq) / 16 + ci ν ^ 2 *
    rs ν l (-3) * rs ν l (-1) * (4 * C ip iy * M ip ip * M iy ip * P ip ip * P iy iy + 2 * C ip iy *
    M ip ip * M iy ip * P ip iy * P iy ip + 2 * C ip iy * M iy ip * M iy iy * P ip ip ^ 2 + 4 *
    C ip iy * M iy ip ^ 2 * P ip ip * P ip iy + 4 * C iq iy * M ip ip * M iy ip * P ip iy *
    P iy iq + 4 * C iq iy * M iy ip * M iy iy * P ip ip * P ip iq + 4 * C iy ip * M ip ip *
    M iy ip * P ip iy ^ 2 + 4 * C iy ip * M ip ip * M iy iy * P ip ip * P ip iy + 2 * C iy ip *
    M ip ip ^ 2 * P ip iy * P iy iy + 2 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy + 4 *
    C iy iq * M ip ip * M iq ip * P ip iy * P iy iy + 4 * C iy iq * M iq iy * M iy ip * P ip ip *
    P ip iy - 4 * C ip iq * M ip ip * M iy ip * P iq iy * P iy iy - 4 * C ip iq * M iq ip *
    M iy ip * P ip iy * P iy iy - 4 * C ip iq * M iq ip * M iy iq * P iq iy * P iy iy - 4 *
    C ip iq * M iy ip * M iy iy * P ip ip * P iq iy - 4 * C ip iq * M iy ip * M iy iy * P ip iy *
    P iq ip - 4 * C ip iq * M iy ip * M iy iy * P iq iq * P iq iy - 4 * C ip iy * M iq ip *
    M iy iq * P ip ip * P iy iy - C ip iy * M iq ip * M iy iq * P ip iy * P iy ip - 4 * C iq ip *
    M ip iq * M iy ip * P ip iy * P iy iy - 4 * C iq ip * M iy iq * M iy iy * P ip ip * P ip iy -
    4 * C iq iy * M iq ip * M iy iq * P ip iy * P iy iq - 4 * C iq iy * M iy ip * M iy iq *
    P ip ip * P ip iy - C iy ip * M ip iq * M iq ip * P ip iy * P iy iy - 4 * C iy ip * M iq ip *
    M iy iq * P ip iy ^ 2 - 4 * C iy iq * M iq ip * M iq iq * P ip iy * P iy iy - 4 * C iy iq *
    M iq ip * M iy iy * P ip ip * P ip iy) / 16 + ci ν ^ 2 * rs ν l (-3) * rs ν l 1 * (C ip iy *
    M ip ip * M iy ip * P ip iy * P iy ip + C iy ip * M ip iy * M iy ip * P ip ip * P ip iy -
    C ip iy * M iq ip * M iy iq * P ip iy * P iy ip - C iy ip * M iq iy * M iy iq * P ip ip *
    P ip iy) / 4 + ci ν ^ 2 * rs ν l (-3) ^ 2 * (2 * C ip iq * M iq ip * M iy iq * P ip ip *
    P iq iy + 2 * C ip iq * M iq ip * M iy iq * P ip iy * P iq ip + 2 * C ip iq * M iq ip *
    M iy iq * P iq iq * P iq iy + 2 * C iq ip * M iq iq * M iy iq * P ip ip * P ip iy + 2 *
    C iq iq * M iq ip * M iy iq * P ip ip * P ip iy + 2 * C iy iy * M ip ip * M iy ip * P ip ip *
    P ip iy - 2 * C ip ip * M ip ip * M iy ip * P ip ip * P ip iy - 2 * C ip iq * M iq ip *
    M iy ip * P ip ip * P ip iy - C ip iy * M iq ip * M iy iq * P ip ip ^ 2 - 2 * C iq ip *
    M ip ip * M iy iq * P ip ip * P ip iy - 2 * C iq iy * M iq ip * M iy iq * P ip ip * P ip iq -
    C iy ip * M ip iq * M iq ip * P ip ip * P ip iy - 2 * C iy iq * M iq ip * M iq iq * P ip ip *
    P ip iy - 2 * C iy iy * M iq ip * M iy iq * P ip ip * P ip iy) / 8 + ci ν ^ 2 * rs ν l 1 *
    rs ν l 3 * (18 * C ip iq * C ip iy * C iq iy * M iy ip * P iy ip + 12 * C ip iq * C ip iy *
    C iy ip * M iq ip * P iy iy + 6 * C ip iq * C ip iy * C iy ip * M iy iy * P iq ip + 12 *
    C ip iq * C iq ip * C iq iy * M iy iy * P iy iq + 12 * C ip iq * C iq ip * C iy iq * M iq iy *
    P iy iy + 12 * C ip iq * C iq iq * C iq iy * M iy iy * P iy ip + 12 * C ip iq * C iq iq *
    C iy ip * M iq iy * P iy iy + 6 * C ip iq * C iq iy * C iy ip * M ip ip * P iy iy + 6 *
    C ip iq * C iq iy * C iy ip * M iq iq * P iy iy + 12 * C ip iq * C iq iy * C iy ip * M iq iy *
    P iy iq + 12 * C ip iq * C iq iy * C iy ip * M iy iy * P ip ip + 12 * C ip iq * C iq iy *
    C iy iq * M iq iy * P iy ip + 6 * C ip iq * C iq iy * C iy iq * M iy iy * P iq ip + 6 *
    C ip iq * C iq iy ^ 2 * M iy iq * P iy ip + 6 * C ip iq * C iy ip * C iy iq * M iq iy *
    P iq iy + 6 * C ip iq * C iy ip ^ 2 * M ip iy * P iq iy + 12 * C ip iq * C iy ip ^ 2 * M iq iy *
    P ip iy + 6 * C ip iq * M ip ip * M iy iy * P iq iy * P iy ip + 6 * C ip iq * M ip iy *
    M iy ip * P iq ip * P iy iy + 12 * C ip iq * M iq ip * M iy iy * P ip iy * P iy ip + 6 *
    C ip iq * M iq iq * M iy iy * P iq iy * P iy ip + 12 * C ip iq * M iq iy * M iy ip * P ip ip *
    P iy iy + 6 * C ip iq * M iq iy * M iy iq * P iq ip * P iy iy + 12 * C ip iy * C iq ip *
    C iq iq * M iy iy * P iy iq + 6 * C ip iy * C iq ip * C iq iy * M iy iq * P iy iq + 6 *
    C ip iy * C iq ip * C iy ip * M ip iq * P iy iy + 12 * C ip iy * C iq ip * C iy ip * M iy iy *
    P ip iq + 12 * C ip iy * C iq ip * C iy iq * M ip ip * P iy iy + 12 * C ip iy * C iq ip *
    C iy iq * M iq iy * P iy iq + 6 * C ip iy * C iq ip * C iy iq * M iy iy * P ip ip + 6 *
    C ip iy * C iq ip * C iy iq * M iy iy * P iq iq + 3 * C ip iy * C iq iq * C iq iy * M iy iq *
    P iy ip + 12 * C ip iy * C iq iq * C iy iq * M iq iy * P iy ip + 3 * C ip iy * C iq iq *
    C iy iq * M iy iy * P iq ip + 12 * C ip iy * C iq iy * C iy ip * M ip ip * P iy iq + 6 *
    C ip iy * C iq iy * C iy ip * M iy iq * P ip ip + 6 * C ip iy * C iq iy * C iy iq * M iq iq *
    P iy ip + 3 * C ip iy * C iq iy * C iy iq * M iy iq * P iq ip + 6 * C ip iy * C iy ip *
    C iy iq * M ip ip * P iq iy + 12 * C ip iy * C iy ip * C iy iq * M iq iy * P ip ip + 12 *
    C ip iy * C iy ip ^ 2 * M ip ip * P ip iy + 6 * C ip iy * C iy iq ^ 2 * M iq iy * P iq ip + 12 *
    C ip iy * M ip ip * M iy ip * P ip ip * P iy iy + 18 * C ip iy * M ip ip * M iy ip * P ip iy *
    P iy ip + 6 * C ip iy * M ip ip * M iy iq * P iq ip * P iy iy + 10 * C ip iy * M ip iq *
    M iy ip * P iq iy * P iy ip + 3 * C ip iy * M iq ip * M iy iq * P ip iy * P iy ip + 12 *
    C ip iy * M iq ip * M iy iy * P ip ip * P iy iq + 2 * C ip iy * M iq iq * M iy iq * P iq iy *
    P iy ip + 6 * C ip iy * M iq iq * M iy iy * P iq ip * P iy iq + 12 * C ip iy * M iq iy *
    M iy ip * P ip iq * P iy ip + 6 * C ip iy * M iq iy * M iy iq * P iq iq * P iy ip + 6 *
    C ip iy * M iy ip * M iy iy * P ip ip ^ 2 + 3 * C ip iy * M iy ip * M iy iy * P ip iq *
    P iq ip + 4 * C ip iy * M iy iq * M iy iy * P ip ip * P iq ip + 2 * C ip iy * M iy iq *
    M iy iy * P iq ip * P iq iq + 12 * C ip iy ^ 2 * C iq ip * M iy ip * P iy iq + 6 * C ip iy ^ 2 *
    C iq ip * M iy iq * P iy ip + 12 * C ip iy ^ 2 * C iy ip * M iy ip * P ip ip + 12 *
    C ip iy ^ 2 * C iy iq * M iq ip * P iy ip + 6 * C ip iy ^ 2 * C iy iq * M iy ip * P iq ip + 12 *
    C iq ip * C iq iq * C iy iq * M ip iy * P iy iy + 6 * C iq ip * C iq iy * C iy iq * M ip iq *
    P iy iy + 12 * C iq ip * C iq iy * C iy iq * M ip iy * P iy iq + 18 * C iq ip * C iy ip *
    C iy iq * M ip iy * P ip iy + 6 * C iq ip * C iy iq ^ 2 * M ip iy * P iq iy + 12 * C iq ip *
    M ip ip * M iy iy * P ip iy * P iy iq + 6 * C iq ip * M ip iq * M iy iy * P ip iy * P iy ip +
    6 * C iq ip * M ip iq * M iy iy * P iq iy * P iy iq + 12 * C iq ip * M ip iy * M iy ip *
    P ip iq * P iy iy + 6 * C iq ip * M ip iy * M iy iq * P ip ip * P iy iy + 6 * C iq ip *
    M ip iy * M iy iq * P iq iq * P iy iy + 3 * C iq iq * C iq iy * C iy ip * M ip iq * P iy iy +
    12 * C iq iq * C iq iy * C iy ip * M ip iy * P iy iq + 3 * C iq iq * C iy ip * C iy iq *
    M ip iy * P iq iy + 3 * C iq iq * M ip iq * M iy iy * P iq iy * P iy ip + 3 * C iq iq *
    M ip iy * M iy iq * P iq ip * P iy iy + 3 * C iq iy * C iy ip * C iy iq * M ip iq * P iq iy +
    6 * C iq iy * C iy ip * C iy iq * M ip iy * P iq iq + 6 * C iq iy * C iy ip ^ 2 * M ip iq *
    P ip iy + 12 * C iq iy * C iy ip ^ 2 * M ip iy * P ip iq + 6 * C iq iy * M ip ip * M iy iq *
    P ip iy * P iy ip + 12 * C iq iy * M ip ip * M iy iy * P ip iq * P iy ip + 6 * C iq iy *
    M ip iq * M iy ip * P ip ip * P iy iy + 3 * C iq iy * M ip iq * M iy iq * P iq ip * P iy iy +
    3 * C iq iy * M ip iq * M iy iq * P iq iy * P iy ip + 6 * C iq iy * M ip iq * M iy iy *
    P iq iq * P iy ip + 12 * C iq iy * M ip iy * M iy ip * P ip ip * P iy iq + 6 * C iq iy *
    M ip iy * M iy iq * P iq ip * P iy iq + 6 * C iq iy ^ 2 * C iy ip * M ip iq * P iy iq + 4 *
    C iy ip * M ip ip * M ip iq * P iq iy * P iy iy + 12 * C iy ip * M ip ip * M iq iy * P ip iq *
    P iy iy + 12 * C iy ip * M ip ip * M iy iy * P ip ip * P ip iy + 6 * C iy ip * M ip ip ^ 2 *
    P ip iy * P iy iy + 3 * C iy ip * M ip iq * M iq ip * P ip iy * P iy iy + 2 * C iy ip *
    M ip iq * M iq iq * P iq iy * P iy iy + 6 * C iy ip * M ip iq * M iq iy * P iq iq * P iy iy +
    6 * C iy ip * M ip iq * M iy iy * P ip ip * P iq iy + 6 * C iy ip * M ip iy * M iq iq *
    P iq iy * P iy iq + 18 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy + 3 * C iy ip *
    M ip iy * M iy ip * P ip iq * P iq iy + 10 * C iy ip * M ip iy * M iy iq * P ip iy * P iq ip +
    2 * C iy ip * M ip iy * M iy iq * P iq iq * P iq iy + 12 * C iy iq * M ip ip * M iq iy *
    P ip iy * P iy ip + 6 * C iy iq * M ip ip * M iy iy * P ip iy * P iq ip + 6 * C iy iq *
    M ip iq * M iq iy * P iq iy * P iy ip + 3 * C iy iq * M ip iq * M iy iy * P iq ip * P iq iy +
    12 * C iy iq * M ip iy * M iq ip * P ip ip * P iy iy + 6 * C iy iq * M ip iy * M iq iq *
    P iq ip * P iy iy + 6 * C iy iq * M ip iy * M iy ip * P ip ip * P iq iy + 3 * C iy iq *
    M ip iy * M iy iq * P iq ip * P iq iy - 12 * C ip ip * C ip iq * C iq iy * M iy iy * P iy ip -
    12 * C ip ip * C ip iq * C iy ip * M iq iy * P iy iy - 12 * C ip ip * C ip iy * C iq ip *
    M iy iy * P iy iq - 3 * C ip ip * C ip iy * C iq iy * M iy iq * P iy ip - 12 * C ip ip *
    C ip iy * C iy iq * M iq iy * P iy ip - 3 * C ip ip * C ip iy * C iy iq * M iy iy * P iq ip -
    12 * C ip ip * C iq ip * C iy iq * M ip iy * P iy iy - 3 * C ip ip * C iq iy * C iy ip *
    M ip iq * P iy iy - 12 * C ip ip * C iq iy * C iy ip * M ip iy * P iy iq - 3 * C ip ip *
    C iy ip * C iy iq * M ip iy * P iq iy - 3 * C ip ip * M ip iq * M iy iy * P iq iy * P iy ip -
    3 * C ip ip * M ip iy * M iy iq * P iq ip * P iy iy - 12 * C ip iq * C ip iy * C iq ip *
    M iy iy * P iy ip - 12 * C ip iq * C ip iy * C iy ip * M iq iy * P iy ip - 12 * C ip iq *
    C iq ip * C iy ip * M ip iy * P iy iy - 12 * C ip iq * C iq iy * C iy ip * M ip iy * P iy ip -
    12 * C ip iq * M ip ip * M iq iy * P iy ip * P iy iy - 12 * C ip iq * M ip iy * M iq ip *
    P iy ip * P iy iy - 12 * C ip iq * M ip iy * M iy iy * P iq ip * P iy ip - 12 * C ip iq *
    M iq ip * M iq iy * P iy iq * P iy iy - 12 * C ip iq * M iq iy * M iy iy * P ip ip * P iy ip -
    12 * C ip iq * M iq iy * M iy iy * P iq iq * P iy ip - 12 * C ip iy * C iq ip * C iy ip *
    M ip iy * P iy iq - 12 * C ip iy * C iq ip * C iy iq * M ip iy * P iy ip - 3 * C ip iy *
    C iq iy * C iy ip * M ip iq * P iy ip - 3 * C ip iy * C iy ip * C iy iq * M ip iy * P iq ip -
    12 * C ip iy * C iy ip ^ 2 * M ip iy * P ip ip - 12 * C ip iy * M ip ip * M ip iy *
    P iy ip ^ 2 - 12 * C ip iy * M ip ip * M iq ip * P iy iq * P iy iy - 24 * C ip iy * M ip ip *
    M iy iy * P ip ip * P iy ip - 12 * C ip iy * M ip ip * M iy iy * P iq ip * P iy iq - 12 *
    C ip iy * M ip ip ^ 2 * P iy ip * P iy iy - 12 * C ip iy * M ip iq * M iq iy * P iy ip ^ 2 - 3 *
    C ip iy * M ip iq * M iy iy * P iq ip * P iy ip - 24 * C ip iy * M ip iy * M iy ip * P ip ip *
    P iy ip - 3 * C ip iy * M ip iy * M iy iq * P iq ip * P iy ip - 12 * C ip iy * M iq ip *
    M iy iy * P iq iq * P iy iq - 12 * C ip iy ^ 2 * C iy ip * M ip ip * P iy ip - 12 * C iq ip *
    M ip iq * M ip iy * P iy ip * P iy iy - 12 * C iq ip * M ip iy * M iy iy * P ip ip * P iy iq -
    6 * C iq iy * M ip ip * M ip iq * P iy ip * P iy iy - 12 * C iq iy * M ip ip * M ip iy *
    P iy ip * P iy iq - 3 * C iq iy * M ip iq * M iq ip * P iy iq * P iy iy - 12 * C iq iy *
    M ip iq * M iy iy * P ip ip * P iy ip - 12 * C iq iy * M ip iy * M iq ip * P iy iq ^ 2 - 6 *
    C iq iy * M ip iy * M iy iq * P ip ip * P iy ip - 24 * C iy ip * M ip ip * M ip iy * P ip ip *
    P iy iy - 24 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip - 3 * C iy ip * M ip iq *
    M ip iy * P iq ip * P iy iy - 3 * C iy ip * M ip iq * M ip iy * P iq iy * P iy ip - 12 *
    C iy ip * M ip iq * M iq iy * P ip ip * P iy iy - 12 * C iy ip * M ip iy * M iq iy * P iq iq *
    P iy iq - 12 * C iy ip * M ip iy * M iy iy * P ip ip ^ 2 - 12 * C iy ip * M ip iy ^ 2 *
    P ip ip * P iy ip - 12 * C iy ip * M ip iy ^ 2 * P iq ip * P iy iq - 12 * C iy iq * M ip ip *
    M ip iy * P iq ip * P iy iy - 6 * C iy iq * M ip ip * M ip iy * P iq iy * P iy ip - 12 *
    C iy iq * M ip iy * M iq ip * P iq iq * P iy iy - 3 * C iy iq * M ip iy * M iq ip * P iq iy *
    P iy iq - 12 * C iy iq * M ip iy * M iq iy * P ip ip * P iy ip - 6 * C iy iq * M ip iy *
    M iy iy * P ip ip * P iq ip) / 48 + ci ν ^ 2 * rs ν l 1 * rs ν l 5 * (4 * C ip iy * M ip iy *
    M iy ip * P ip ip * P iy ip + 2 * C ip iy * M ip iy * M iy ip * P iq ip * P iy iq + 2 *
    C ip iy * M iq iy * M iy iq * P ip ip * P iy ip + C ip iy * M iq iy * M iy iq * P iq ip *
    P iy iq + 4 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip + 2 * C iy ip * M ip ip *
    M ip iy * P iq iy * P iy iq + 2 * C iy ip * M ip iq * M iq iy * P ip iy * P iy ip + C iy ip *
    M ip iq * M iq iy * P iq iy * P iy iq) / 16 + ci ν ^ 2 * rs ν l 1 ^ 2 * (8 * C ip ip * C ip iq *
    C ip iy * C iq ip * C iy ip + 4 * C ip ip * C ip iq * C iq iy * M ip ip * P iy ip + 4 *
    C ip ip * C ip iq * C iq iy * M iq ip * P iy iq + 4 * C ip ip * C ip iq * C iy ip * M ip iy *
    P iq ip + 4 * C ip ip * C ip iq * C iy ip * M iq iy * P ip ip + 4 * C ip ip * C ip iq *
    C iy ip * M iq iy * P iq iq + 4 * C ip ip * C ip iy * C iq ip * M ip iq * P iy ip + 4 *
    C ip ip * C ip iy * C iq ip * M iq iq * P iy iq + 8 * C ip ip * C ip iy * C iy ip * M ip ip *
    P ip ip + 2 * C ip ip * C ip iy * C iy ip * M ip iq * P iq ip + 4 * C ip ip * C ip iy *
    C iy iq * M ip ip * P iq ip + 4 * C ip ip * C ip iy * C iy iq * M iq ip * P iq iq + 4 *
    C ip ip * C iq ip * C iy iq * M ip iy * P ip ip + 4 * C ip ip * C iq iy * C iy ip * M ip iq *
    P ip ip + 2 * C ip ip * M ip ip * M ip iq * P iq iy * P iy ip + 4 * C ip ip * M ip ip ^ 2 *
    P ip iy * P iy ip + C ip ip * M ip iq * M iq ip * P iq iy * P iy iq + 4 * C ip ip * M ip iy *
    M iy ip * P ip ip ^ 2 + 2 * C ip ip * M ip iy * M iy iq * P ip ip * P iq ip + 4 * C ip ip ^ 2 *
    C ip iq * C iq iy * C iy ip + 4 * C ip ip ^ 2 * C ip iy * C iq ip * C iy iq + C ip ip ^ 2 *
    C ip iy * M iy iq * P iq ip + C ip ip ^ 2 * C iy ip * M ip iq * P iq iy + 8 * C ip iq *
    C ip iy * C iq ip * M iq ip * P iy iq + 4 * C ip iq * C ip iy * C iq ip * M iq iq * P iy ip +
    4 * C ip iq * C ip iy * C iq iq * M iq ip * P iy ip + 2 * C ip iq * C ip iy * C iy ip *
    M ip ip * P iq ip + 4 * C ip iq * C ip iy * C iy ip * M iq ip * P iq iq + 2 * C ip iq *
    C ip iy * C iy ip * M iy ip * P iq iy + 4 * C ip iq * C ip iy * C iy iq * M iq ip * P iq ip +
    2 * C ip iq * C ip iy * C iy iy * M iy ip * P iq ip + 4 * C ip iq * C iq ip * C iq iy *
    C iy iq * C iy iy + 4 * C ip iq * C iq ip * C iq iy * M ip ip * P iy iq + 4 * C ip iq *
    C iq ip * C iy ip * M ip iy * P ip ip + 4 * C ip iq * C iq iq * C iq iy * C iy ip * C iy iy +
    4 * C ip iq * C iq iy * C iy ip * M iq ip * P ip iq + 4 * C ip iq * C iq iy * C iy ip *
    M iy ip * P ip iy + 2 * C ip iq * C iq iy * C iy ip * M iy iq * P iq iy + 4 * C ip iq *
    C iq iy * C iy iy * M iy ip * P ip ip + 2 * C ip iq * C iq iy * C iy iy * M iy iq * P iq ip +
    4 * C ip iq * C iq iy ^ 2 * C iy ip * C iy iq + 2 * C ip iq * C iy ip * C iy iy * M ip ip *
    P iq iy + 4 * C ip iq * C iy ip * C iy iy * M iq ip * P ip iy + 2 * C ip iq * C iy ip *
    C iy iy * M iq iq * P iq iy + 4 * C ip iq * M ip ip * M iq ip * P ip iy * P iy ip + 2 *
    C ip iq * M ip iq * M iq ip * P iq iy * P iy ip + 4 * C ip iq * M ip iy * M iq ip * P iq ip *
    P iy iq + 4 * C ip iq * M iq ip * M iq iy * P ip ip * P iy iq + 4 * C ip iq * M iq ip *
    M iq iy * P iq iq * P iy iq + 4 * C ip iq ^ 2 * C iq iy * M iq ip * P iy ip + 4 * C ip iy *
    C iq ip * C iq iq * C iy iq * C iy iy + 4 * C ip iy * C iq ip * C iq iy * C iy iq ^ 2 + 2 *
    C ip iy * C iq ip * C iy ip * M ip iq * P ip ip + 2 * C ip iy * C iq ip * C iy ip * M iy iq *
    P ip iy + 4 * C ip iy * C iq ip * C iy iq * M ip ip * P iq iq + 4 * C ip iy * C iq ip *
    C iy iq * M iq ip * P ip iq + 4 * C ip iy * C iq ip * C iy iq * M iy ip * P ip iy + 2 *
    C ip iy * C iq ip * C iy iq * M iy iq * P iq iy + 4 * C ip iy * C iq ip * C iy iy * M iy ip *
    P ip iq + 2 * C ip iy * C iq ip * C iy iy * M iy iq * P ip ip + 2 * C ip iy * C iq ip *
    C iy iy * M iy iq * P iq iq + 4 * C ip iy * C iq ip ^ 2 * M ip iq * P iy iq + 4 * C ip iy *
    C iq iq * C iq iy * C iy ip * C iy iq + C ip iy * C iq iq * C iy ip * M iy iq * P iq iy +
    C ip iy * C iq iq * C iy iy * M iy iq * P iq ip + 4 * C ip iy * C iq iy * C iy ip * M iy ip *
    P ip iq + 2 * C ip iy * C iq iy * C iy ip * M iy iq * P iq iq + 4 * C ip iy * C iq iy *
    C iy iq * M iy ip * P ip ip + 2 * C ip iy * C iq iy * C iy iq * M iy iq * P iq ip + 4 *
    C ip iy * C iy ip * C iy iq * M iq ip * P ip iy + 2 * C ip iy * C iy ip * C iy iq * M iq iq *
    P iq iy + 4 * C ip iy * C iy iq * C iy iy * M iq ip * P ip ip + 2 * C ip iy * C iy iq *
    C iy iy * M iq iq * P iq ip + 2 * C ip iy * M ip ip * M ip iq * P iq ip * P iy ip + 4 *
    C ip iy * M ip ip * M ip iy * P iy ip ^ 2 + 8 * C ip iy * M ip ip * M iq ip * P ip ip *
    P iy iq + 4 * C ip iy * M ip ip * M iq ip * P ip iq * P iy ip + 4 * C ip iy * M ip ip *
    M iq iq * P iq ip * P iy iq + 2 * C ip iy * M ip iq * M iq ip * P iq ip * P iy iq + 4 *
    C ip iy * M ip iq * M iq ip * P iq iq * P iy ip + 8 * C ip iy * M iq ip * M iq iq * P iq iq *
    P iy iq + 4 * C ip iy * M iq ip * M iy ip * P ip ip * P ip iq + C ip iy * M iq ip * M iy iq *
    P ip iq * P iq ip + 2 * C ip iy * M iy ip * M iy iq * P ip ip * P iq iy + 2 * C ip iy *
    M iy ip * M iy iq * P ip iy * P iq ip + 4 * C ip iy * M iy ip ^ 2 * P ip ip * P ip iy +
    C ip iy * M iy iq ^ 2 * P iq ip * P iq iy + 2 * C iq ip * C iy ip * C iy iy * M ip iq *
    P ip iy + 4 * C iq ip * C iy iq * C iy iy * M ip ip * P ip iy + 2 * C iq ip * C iy iq *
    C iy iy * M ip iq * P iq iy + 2 * C iq ip * M ip ip * M ip iq * P iq iy * P iy iq + 4 *
    C iq ip * M ip ip ^ 2 * P ip iy * P iy iq + 4 * C iq ip * M ip iy * M iq iq * P ip ip *
    P iy iq + C iq iq * C iy ip * C iy iy * M ip iq * P iq iy + 4 * C iq iq * M ip ip * M iq ip *
    P ip iy * P iy iq + 4 * C iq iq * M ip iy * M iq ip * P ip ip * P iy iq + 4 * C iq iy *
    C iy ip * C iy iq * M ip ip * P ip iy + 2 * C iq iy * C iy ip * C iy iq * M ip iq * P iq iy +
    4 * C iq iy * C iy ip * C iy iy * M ip ip * P ip iq + 2 * C iq iy * C iy ip * C iy iy *
    M ip iq * P iq iq + 4 * C iq iy * M ip iq * M iq ip * P ip ip * P iy iq + 4 * C iy ip *
    M ip ip * M iq ip * P ip iq * P ip iy + 4 * C iy ip * M ip ip * M iy ip * P ip iy ^ 2 + 2 *
    C iy ip * M ip ip * M iy iq * P ip iy * P iq iy + 2 * C iy ip * M ip iq * M ip iy * P ip ip *
    P iq ip + C iy ip * M ip iq * M iq ip * P ip iq * P iq iy + 2 * C iy ip * M ip iq * M iy ip *
    P ip iy * P iq iy + C iy ip * M ip iq * M iy iq * P iq iy ^ 2 + 4 * C iy ip * M ip iy *
    M iq ip * P ip ip * P ip iq + 4 * C iy ip * M ip iy ^ 2 * P ip ip * P iy ip + 4 * C iy iq *
    M ip iy * M iq ip * P ip ip * P iq iq + 4 * C iy iy * M ip ip * M ip iy * P ip ip * P iy ip +
    4 * C iy iy * M ip ip * M iy ip * P ip ip * P ip iy + 2 * C iy iy * M ip ip * M iy iq *
    P ip iy * P iq ip + 2 * C iy iy * M ip iq * M iy ip * P ip ip * P iq iy + C iy iy * M ip iq *
    M iy iq * P iq ip * P iq iy - 2 * C ip ip * C ip iq * C ip iy * M iy ip * P iq ip - 4 *
    C ip ip * C ip iq * C iq ip * C iq iy * C iy iq - 4 * C ip ip * C ip iq * C iq iq * C iq iy *
    C iy ip - 4 * C ip ip * C ip iq * C iq iy * C iy ip * C iy iy - 4 * C ip ip * C ip iq *
    C iq iy * M iy ip * P ip ip - 2 * C ip ip * C ip iq * C iq iy * M iy iq * P iq ip - 2 *
    C ip ip * C ip iq * C iy ip * M ip ip * P iq iy - 4 * C ip ip * C ip iq * C iy ip * M iq ip *
    P ip iy - 2 * C ip ip * C ip iq * C iy ip * M iq iq * P iq iy - 4 * C ip ip * C ip iy *
    C iq ip * C iq iq * C iy iq - 4 * C ip ip * C ip iy * C iq ip * C iy iq * C iy iy - 4 *
    C ip ip * C ip iy * C iq ip * M iy ip * P ip iq - 2 * C ip ip * C ip iy * C iq ip * M iy iq *
    P ip ip - 2 * C ip ip * C ip iy * C iq ip * M iy iq * P iq iq - C ip ip * C ip iy * C iq iq *
    M iy iq * P iq ip - 4 * C ip ip * C ip iy * C iq iy * C iy ip * C iy iq - C ip ip * C ip iy *
    C iy ip * M iy iq * P iq iy - 4 * C ip ip * C ip iy * C iy iq * M iq ip * P ip ip - 2 *
    C ip ip * C ip iy * C iy iq * M iq iq * P iq ip - C ip ip * C ip iy * C iy iy * M iy iq *
    P iq ip - 2 * C ip ip * C iq ip * C iy ip * M ip iq * P ip iy - 4 * C ip ip * C iq ip *
    C iy iq * M ip ip * P ip iy - 2 * C ip ip * C iq ip * C iy iq * M ip iq * P iq iy - C ip ip *
    C iq iq * C iy ip * M ip iq * P iq iy - 4 * C ip ip * C iq iy * C iy ip * M ip ip * P ip iq -
    2 * C ip ip * C iq iy * C iy ip * M ip iq * P iq iq - C ip ip * C iy ip * C iy iy * M ip iq *
    P iq iy - 4 * C ip ip * M ip ip * M ip iy * P ip ip * P iy ip - 4 * C ip ip * M ip ip *
    M iy ip * P ip ip * P ip iy - 2 * C ip ip * M ip ip * M iy iq * P ip iy * P iq ip - 2 *
    C ip ip * M ip iq * M iy ip * P ip ip * P iq iy - C ip ip * M ip iq * M iy iq * P iq ip *
    P iq iy - 4 * C ip iq * C ip iy * C iq ip * C iq iq * C iy ip - 4 * C ip iq * C ip iy *
    C iq ip * C iy ip * C iy iy - 4 * C ip iq * C ip iy * C iq ip * M iy ip * P ip ip - 2 *
    C ip iq * C ip iy * C iq ip * M iy iq * P iq ip - 4 * C ip iq * C ip iy * C iq ip ^ 2 *
    C iy iq - 4 * C ip iq * C ip iy * C iq iy * C iy ip ^ 2 - 2 * C ip iq * C ip iy * C iy ip *
    M iq iq * P iq ip - 4 * C ip iq * C ip iy * C iy ip * M iq iy * P iy ip - 4 * C ip iq *
    C ip iy * C iy iy * M iq ip * P iy ip - 4 * C ip iq * C iq ip * C iq iy * M iq iq * P iy iq -
    4 * C ip iq * C iq ip * C iy ip * M ip ip * P ip iy - 2 * C ip iq * C iq ip * C iy ip *
    M ip iq * P iq iy - 2 * C ip iq * C iq iy * C iy ip * M ip iq * P iq ip - 4 * C ip iq *
    C iq iy * C iy ip * M ip iy * P iy ip - 4 * C ip iq * C iq iy * C iy ip * M iq iy * P iy iq -
    4 * C ip iq * C iq iy * C iy iq * M iq ip * P iq iq - 4 * C ip iq * C iq iy * C iy iy *
    M ip ip * P iy ip - 4 * C ip iq * C iq iy * C iy iy * M iq ip * P iy iq - 4 * C ip iq *
    C iy ip * C iy iy * M ip iy * P iq ip - 4 * C ip iq * C iy ip * C iy iy * M iq iy * P ip ip -
    4 * C ip iq * C iy ip * C iy iy * M iq iy * P iq iq - 2 * C ip iq * M ip ip * M iq ip *
    P iq iy * P iy iq - 4 * C ip iq * M ip iy * M iq ip * P ip ip * P iy ip - 2 * C ip iq *
    M iq ip * M iq iq * P iq iy * P iy iq - 4 * C ip iq * M iq ip ^ 2 * P ip iy * P iy iq - 4 *
    C ip iq ^ 2 * C iq ip * C iq iy * C iy ip - 4 * C ip iy * C iq ip * C iq iq * M iq iq *
    P iy iq - 4 * C ip iy * C iq ip * C iy ip * M ip ip * P ip iq - 2 * C ip iy * C iq ip *
    C iy ip * M ip iq * P iq iq - 2 * C ip iy * C iq ip * C iy iq * M ip iq * P iq ip - 4 *
    C ip iy * C iq ip * C iy iq * M ip iy * P iy ip - 4 * C ip iy * C iq ip * C iy iq * M iq iq *
    P iq iq - 4 * C ip iy * C iq ip * C iy iy * M ip iq * P iy ip - C ip iy * C iq iq * C iy ip *
    M ip iq * P iq ip - 4 * C ip iy * C iq iy * C iy ip * M ip iq * P iy ip - 4 * C ip iy *
    C iq iy * C iy iq * M ip ip * P iy ip - 4 * C ip iy * C iq iy * C iy iq * M iq ip * P iy iq -
    4 * C ip iy * C iy ip * C iy iq * M ip iy * P iq ip - 4 * C ip iy * C iy ip * C iy iq *
    M iq iy * P iq iq - 8 * C ip iy * C iy ip * C iy iy * M ip ip * P ip ip - C ip iy * C iy ip *
    C iy iy * M ip iq * P iq ip - 4 * C ip iy * C iy ip ^ 2 * M ip ip * P ip iy - C ip iy *
    C iy ip ^ 2 * M ip iq * P iq iy - 4 * C ip iy * C iy ip ^ 2 * M ip iy * P ip ip - 4 * C ip iy *
    C iy iq * C iy iy * M ip ip * P iq ip - 4 * C ip iy * C iy iq * C iy iy * M iq ip * P iq iq -
    4 * C ip iy * M ip ip * M iq ip * P iq iq * P iy iq - 4 * C ip iy * M ip ip * M iy ip *
    P ip iy * P iy ip - 2 * C ip iy * M ip ip * M iy iq * P iq iy * P iy ip - 2 * C ip iy *
    M ip ip ^ 2 * P iq ip * P iy iq - 2 * C ip iy * M ip iq * M iq ip * P ip ip * P iy ip - 2 *
    C ip iy * M ip iq * M iy ip * P ip ip * P iq ip - C ip iy * M ip iq * M iy iq * P iq ip ^ 2 -
    4 * C ip iy * M ip iy * M iq ip * P iy ip * P iy iq - 4 * C ip iy * M ip iy * M iy ip *
    P ip ip * P iy ip - 2 * C ip iy * M ip iy * M iy iq * P iq ip * P iy ip - 4 * C ip iy *
    M iq ip * M iq iq * P ip ip * P iy iq - 4 * C ip iy * M iq ip * M iq iq * P ip iq * P iy ip -
    4 * C ip iy * M iq ip * M iy ip * P ip iq * P iq iq - 4 * C ip iy * M iq ip * M iy ip *
    P ip iy * P iy iq - 2 * C ip iy * M iq ip * M iy iq * P iq iq ^ 2 - C ip iy * M iq ip *
    M iy iq * P iq iy * P iy iq - 2 * C ip iy * M iq iq ^ 2 * P iq ip * P iy iq - 4 * C ip iy ^ 2 *
    C iq ip * C iy ip * C iy iq - 4 * C ip iy ^ 2 * C iy ip * M ip ip * P iy ip - 4 * C ip iy ^ 2 *
    C iy ip * M iy ip * P ip ip - C ip iy ^ 2 * C iy ip * M iy iq * P iq ip - 4 * C iq ip *
    C iy iq * C iy iy * M ip iy * P ip ip - 4 * C iq ip * M ip ip * M ip iy * P ip ip * P iy iq -
    4 * C iq ip * M ip ip * M iq iq * P ip iy * P iy iq - 2 * C iq ip * M ip iq * M iq ip *
    P ip iy * P iy iq - 2 * C iq ip * M ip iq * M iq iq * P iq iy * P iy iq - 4 * C iq iy *
    C iy ip * C iy iq * M ip iy * P ip ip - 4 * C iq iy * C iy ip * C iy iy * M ip iq * P ip ip -
    4 * C iq iy * M ip ip * M iq ip * P ip iq * P iy iq - 2 * C iq iy * M ip iq * M iq ip *
    P iq iq * P iy iq - 2 * C iy ip * M ip ip * M ip iq * P ip iy * P iq ip - 4 * C iy ip *
    M ip ip * M ip iy * P ip iy * P iy ip - 4 * C iy ip * M ip ip * M iq iy * P ip iy * P iy iq -
    2 * C iy ip * M ip iq * M ip iy * P iq iy * P iy ip - C iy ip * M ip iq * M iq iy * P iq iy *
    P iy iq - C iy ip * M ip iq ^ 2 * P iq ip * P iq iy - 4 * C iy ip * M ip iy * M iq iy *
    P ip ip * P iy iq - 4 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy - 2 * C iy ip *
    M ip iy * M iy iq * P ip ip * P iq iy - 4 * C iy iq * M ip ip * M iq ip * P ip iy * P iq iq -
    2 * C iy iq * M ip iq * M iq ip * P iq iq * P iq iy - 2 * C iy iy * M ip ip * M ip iq *
    P iq iy * P iy ip - 4 * C iy iy * M ip ip * M iq ip * P ip iy * P iy iq - 4 * C iy iy *
    M ip ip ^ 2 * P ip iy * P iy ip - C iy iy * M ip iq * M iq ip * P iq iy * P iy iq - 4 *
    C iy iy * M ip iy * M iq ip * P ip ip * P iy iq - 4 * C iy iy * M ip iy * M iy ip *
    P ip ip ^ 2 - 2 * C iy iy * M ip iy * M iy iq * P ip ip * P iq ip) / 16 + ci ν ^ 2 * rs ν l 3 *
    rs ν l 5 * (6 * C ip iq * M ip ip * M iq iy * P iy ip * P iy iy + 12 * C ip iq * M ip iy *
    M iq ip * P iy ip * P iy iy + 6 * C ip iq * M ip iy * M iy iy * P iq ip * P iy ip + 6 *
    C ip iq * M iq iq * M iq iy * P iy ip * P iy iy + 12 * C ip iq * M iq iy * M iy iy * P ip ip *
    P iy ip + 6 * C ip iq * M iq iy * M iy iy * P iq ip * P iy iq + 12 * C ip iy * M ip ip *
    M ip iy * P iy ip ^ 2 + 12 * C ip iy * M ip ip * M iy iy * P ip ip * P iy ip + 6 * C ip iy *
    M ip ip * M iy iy * P iq ip * P iy iq + 6 * C ip iy * M ip ip ^ 2 * P iy ip * P iy iy + 3 *
    C ip iy * M ip iq * M iq ip * P iy ip * P iy iy + 6 * C ip iy * M ip iq * M iq iy *
    P iy ip ^ 2 + 6 * C ip iy * M ip iy * M iy ip * P ip ip * P iy ip + 3 * C ip iy * M ip iy *
    M iy ip * P iq ip * P iy iq + 12 * C iq ip * M ip ip * M ip iy * P iy iq * P iy iy + 6 *
    C iq ip * M ip iq * M ip iy * P iy ip * P iy iy + 6 * C iq ip * M ip iq * M iq iy * P iy iq *
    P iy iy + 6 * C iq ip * M ip iy * M iy iy * P ip ip * P iy iq + 12 * C iq ip * M ip iy *
    M iy iy * P ip iq * P iy ip + 6 * C iq ip * M ip iy * M iy iy * P iq iq * P iy iq + 3 *
    C iq iq * M ip iq * M iq iy * P iy ip * P iy iy + 3 * C iq iq * M ip iy * M iy iy * P iq ip *
    P iy iq + 4 * C iq iy * M ip ip * M ip iq * P iy ip * P iy iy + 6 * C iq iy * M ip ip *
    M ip iy * P iy ip * P iy iq + 2 * C iq iy * M ip iq * M iq iq * P iy ip * P iy iy + 3 *
    C iq iy * M ip iq * M iq iy * P iy ip * P iy iq + 6 * C iq iy * M ip iq * M iy iy * P ip ip *
    P iy ip + 3 * C iq iy * M ip iq * M iy iy * P iq ip * P iy iq + 4 * C iq iy * M ip iy *
    M iy iq * P ip ip * P iy ip + 2 * C iq iy * M ip iy * M iy iq * P iq ip * P iy iq + 12 *
    C iy ip * M ip ip * M ip iy * P ip ip * P iy iy + 6 * C iy ip * M ip ip * M ip iy * P ip iy *
    P iy ip + 6 * C iy ip * M ip iq * M iq iy * P ip ip * P iy iy + 3 * C iy ip * M ip iq *
    M iq iy * P ip iy * P iy ip + 6 * C iy ip * M ip iy * M iy iy * P ip ip ^ 2 + 3 * C iy ip *
    M ip iy * M iy iy * P ip iq * P iq ip + 12 * C iy ip * M ip iy ^ 2 * P ip ip * P iy ip + 6 *
    C iy ip * M ip iy ^ 2 * P iq ip * P iy iq + 6 * C iy iq * M ip ip * M ip iy * P iq ip *
    P iy iy + 4 * C iy iq * M ip ip * M ip iy * P iq iy * P iy ip + 3 * C iy iq * M ip iq *
    M iq iy * P iq ip * P iy iy + 2 * C iy iq * M ip iq * M iq iy * P iq iy * P iy ip + 6 *
    C iy iq * M ip iy * M iq iy * P ip ip * P iy ip + 3 * C iy iq * M ip iy * M iq iy * P iq ip *
    P iy iq + 4 * C iy iq * M ip iy * M iy iy * P ip ip * P iq ip + 2 * C iy iq * M ip iy *
    M iy iy * P iq ip * P iq iq - 3 * C ip ip * M ip iq * M iq iy * P iy ip * P iy iy - 3 *
    C ip ip * M ip iy * M iy iy * P iq ip * P iy iq) / 48 + ci ν ^ 2 * rs ν l 3 ^ 2 * (72 *
    C ip ip * C ip iq * C iq ip * M ip iy * P iy ip + 72 * C ip ip * M ip ip * M ip iy * P ip ip *
    P iy ip + 36 * C ip ip * M ip ip * M ip iy * P iq ip * P iy iq + 18 * C ip ip * M ip iq *
    M ip iy * P iq ip * P iy ip + 36 * C ip ip * M ip iq * M iq iy * P ip ip * P iy ip + 36 *
    C ip ip * M ip iy * M iq ip * P iq iq * P iy iq + 36 * C ip ip ^ 2 * C ip iq * M iq iy *
    P iy ip + 36 * C ip ip ^ 2 * C iq ip * M ip iy * P iy iq + 9 * C ip ip ^ 2 * C iq iy * M ip iq *
    P iy ip + 9 * C ip ip ^ 2 * C iy iq * M ip iy * P iq ip + 36 * C ip iq * C ip iy * C iy ip *
    M iq iy * P iy ip + 36 * C ip iq * C ip iy * C iy iy * M iq ip * P iy ip + 36 * C ip iq *
    C iq ip * C iy iy * M iq iy * P iy iq + 36 * C ip iq * C iq iq * C iy iy * M iq iy * P iy ip +
    18 * C ip iq * C iq iy * C iy ip * M ip iy * P iy ip + 18 * C ip iq * C iq iy * C iy iq *
    M iq iy * P iy ip + 18 * C ip iq * C iq iy * C iy iy * M ip ip * P iy ip + 18 * C ip iq *
    C iq iy * C iy iy * M iq iq * P iy ip + 18 * C ip iq * C iy ip * C iy iy * M ip iy * P iq ip +
    36 * C ip iq * C iy ip * C iy iy * M iq iy * P ip ip + 18 * C ip iq * C iy iq * C iy iy *
    M iq iy * P iq ip + 18 * C ip iq * M ip ip * M ip iy * P iq ip * P iy ip + 36 * C ip iq *
    M ip iy * M iq ip * P iq ip * P iy iq + 36 * C ip iq * M ip iy * M iq ip * P iq iq * P iy ip +
    6 * C ip iq * M ip iy * M iy ip * P iq iy * P iy ip + 36 * C ip iq * M iq ip * M iq iy *
    P ip iq * P iy ip + 18 * C ip iq * M iq iy * M iy ip * P ip iy * P iy ip + 12 * C ip iq *
    M iq iy * M iy iq * P iq iy * P iy ip + 36 * C ip iq * M iq iy ^ 2 * P iy ip * P iy iq + 36 *
    C ip iy * C iq ip * C iy ip * M ip iy * P iy iq + 18 * C ip iy * C iq ip * C iy iq * M ip iy *
    P iy ip + 36 * C ip iy * C iq ip * C iy iy * M ip ip * P iy iq + 18 * C ip iy * C iq ip *
    C iy iy * M ip iq * P iy ip + 18 * C ip iy * C iq iy * C iy ip * M ip iq * P iy ip + 18 *
    C ip iy * C iq iy * C iy iq * M ip ip * P iy ip + 18 * C ip iy * C iy ip * C iy iq * M ip iy *
    P iq ip + 36 * C ip iy * C iy ip * C iy iy * M ip ip * P ip ip + 36 * C ip iy * C iy ip ^ 2 *
    M ip iy * P ip ip + 18 * C ip iy * C iy iq * C iy iy * M ip ip * P iq ip + 36 * C ip iy *
    M ip ip * M iq ip * P ip iq * P iy ip + 36 * C ip iy * M ip ip * M iq iy * P iy ip * P iy iq +
    18 * C ip iy * M ip ip * M iy ip * P ip iy * P iy ip + 12 * C ip iy * M ip ip * M iy iq *
    P iq iy * P iy ip + 36 * C ip iy * M ip iy * M iq ip * P iy ip * P iy iq + 18 * C ip iy *
    M ip iy * M iy ip * P ip ip * P iy ip + 12 * C ip iy * M ip iy * M iy iq * P iq ip * P iy ip +
    36 * C ip iy ^ 2 * C iy ip * M ip ip * P iy ip + 36 * C iq ip * C iq iq * C iy iy * M ip iy *
    P iy iq + 18 * C iq ip * C iq iy * C iy iq * M ip iy * P iy iq + 18 * C iq ip * C iq iy *
    C iy iy * M ip iq * P iy iq + 36 * C iq ip * C iy ip * C iy iy * M ip iy * P ip iq + 18 *
    C iq ip * C iy iq * C iy iy * M ip iy * P ip ip + 18 * C iq ip * C iy iq * C iy iy * M ip iy *
    P iq iq + 36 * C iq ip * M ip ip * M ip iy * P iq iq * P iy iq + 18 * C iq ip * M ip iq *
    M ip iy * P ip ip * P iy ip + 36 * C iq ip * M ip iy * M iq ip * P ip iq * P iy iq + 36 *
    C iq ip * M ip iy * M iq iy * P iy iq ^ 2 + 18 * C iq ip * M ip iy * M iy ip * P ip iy *
    P iy iq + 6 * C iq ip * M ip iy * M iy iq * P ip iy * P iy ip + 12 * C iq ip * M ip iy *
    M iy iq * P iq iy * P iy iq + 9 * C iq iq * C iq iy * C iy iq * M ip iy * P iy ip + 9 *
    C iq iq * C iq iy * C iy iy * M ip iq * P iy ip + 9 * C iq iq * C iy iq * C iy iy * M ip iy *
    P iq ip + 36 * C iq iq * M ip iy * M iq iy * P iy ip * P iy iq + 4 * C iq iq * M ip iy *
    M iy iq * P iq iy * P iy ip + 18 * C iq iy * C iy ip * C iy iq * M ip iy * P ip ip + 18 *
    C iq iy * C iy ip * C iy iy * M ip iq * P ip ip + 9 * C iq iy * C iy iq * C iy iy * M ip iq *
    P iq ip + 9 * C iq iy * C iy iq ^ 2 * M ip iy * P iq ip + 9 * C iq iy * M ip iq * M iq ip *
    P ip iq * P iy ip + 18 * C iq iy * M ip iq * M iq iy * P iy ip * P iy iq + 9 * C iq iy *
    M ip iq * M iy ip * P ip iy * P iy ip + 6 * C iq iy * M ip iq * M iy iq * P iq iy * P iy ip +
    18 * C iq iy * M ip iy * M iq iq * P iy ip * P iy iq + 9 * C iq iy * M ip iy * M iy ip *
    P ip iq * P iy ip + 6 * C iq iy * M ip iy * M iy iq * P iq iq * P iy ip + 9 * C iq iy ^ 2 *
    C iy iq * M ip iq * P iy ip + 18 * C iy ip * M ip ip * M ip iy * P ip iy * P iy ip + 12 *
    C iy ip * M ip iq * M ip iy * P iq iy * P iy ip + 36 * C iy ip * M ip iy * M iq ip * P ip ip *
    P ip iq + 36 * C iy ip * M ip iy * M iq iy * P ip ip * P iy iq + 36 * C iy ip * M ip iy *
    M iq iy * P ip iq * P iy ip + 18 * C iy ip * M ip iy * M iy ip * P ip ip * P ip iy + 12 *
    C iy ip * M ip iy * M iy iq * P ip ip * P iq iy + 9 * C iy iq * M ip iy * M iq ip * P ip iq *
    P iq ip + 9 * C iy iq * M ip iy * M iq ip * P ip iy * P iy ip + 6 * C iy iq * M ip iy *
    M iq iq * P iq iy * P iy ip + 18 * C iy iq * M ip iy * M iq iy * P iq ip * P iy iq + 18 *
    C iy iq * M ip iy * M iq iy * P iq iq * P iy ip + 9 * C iy iq * M ip iy * M iy ip * P ip iy *
    P iq ip + 6 * C iy iq * M ip iy * M iy iq * P iq ip * P iq iy + 12 * C iy iy * M ip ip *
    M ip iq * P iq iy * P iy ip + 36 * C iy iy * M ip ip * M iq iy * P ip iq * P iy ip + 18 *
    C iy iy * M ip ip ^ 2 * P ip iy * P iy ip + 9 * C iy iy * M ip iq * M iq ip * P ip iy *
    P iy ip + 6 * C iy iy * M ip iq * M iq iq * P iq iy * P iy ip + 18 * C iy iy * M ip iq *
    M iq iy * P iq iq * P iy ip + 36 * C iy iy * M ip iy * M iq ip * P ip ip * P iy iq + 18 *
    C iy iy * M ip iy * M iq iq * P iq ip * P iy iq + 18 * C iy iy * M ip iy * M iy ip *
    P ip ip ^ 2 + 9 * C iy iy * M ip iy * M iy ip * P ip iq * P iq ip + 12 * C iy iy * M ip iy *
    M iy iq * P ip ip * P iq ip + 6 * C iy iy * M ip iy * M iy iq * P iq ip * P iq iq - 36 *
    C ip ip * C ip iq * C ip iy * M iq ip * P iy ip - 36 * C ip ip * C ip iq * C iq ip * M iq iy *
    P iy iq - 36 * C ip ip * C ip iq * C iq iq * M iq iy * P iy ip - 18 * C ip ip * C ip iq *
    C iq iy * M ip ip * P iy ip - 18 * C ip ip * C ip iq * C iq iy * M iq iq * P iy ip - 18 *
    C ip ip * C ip iq * C iy ip * M ip iy * P iq ip - 36 * C ip ip * C ip iq * C iy ip * M iq iy *
    P ip ip - 18 * C ip ip * C ip iq * C iy iq * M iq iy * P iq ip - 36 * C ip ip * C ip iq *
    C iy iy * M iq iy * P iy ip - 36 * C ip ip * C ip iy * C iq ip * M ip ip * P iy iq - 18 *
    C ip ip * C ip iy * C iq ip * M ip iq * P iy ip - 36 * C ip ip * C ip iy * C iy ip * M ip ip *
    P ip ip - 18 * C ip ip * C ip iy * C iy iq * M ip ip * P iq ip - 36 * C ip ip * C iq ip *
    C iq iq * M ip iy * P iy iq - 18 * C ip ip * C iq ip * C iq iy * M ip iq * P iy iq - 36 *
    C ip ip * C iq ip * C iy ip * M ip iy * P ip iq - 18 * C ip ip * C iq ip * C iy iq * M ip iy *
    P ip ip - 18 * C ip ip * C iq ip * C iy iq * M ip iy * P iq iq - 36 * C ip ip * C iq ip *
    C iy iy * M ip iy * P iy iq - 9 * C ip ip * C iq iq * C iq iy * M ip iq * P iy ip - 9 *
    C ip ip * C iq iq * C iy iq * M ip iy * P iq ip - 18 * C ip ip * C iq iy * C iy ip * M ip iq *
    P ip ip - 9 * C ip ip * C iq iy * C iy iq * M ip iq * P iq ip - 9 * C ip ip * C iq iy *
    C iy iq * M ip iy * P iy ip - 9 * C ip ip * C iq iy * C iy iy * M ip iq * P iy ip - 9 *
    C ip ip * C iy iq * C iy iy * M ip iy * P iq ip - 12 * C ip ip * M ip ip * M ip iq * P iq iy *
    P iy ip - 36 * C ip ip * M ip ip * M iq iy * P ip iq * P iy ip - 18 * C ip ip * M ip ip ^ 2 *
    P ip iy * P iy ip - 9 * C ip ip * M ip iq * M iq ip * P ip iy * P iy ip - 6 * C ip ip *
    M ip iq * M iq iq * P iq iy * P iy ip - 18 * C ip ip * M ip iq * M iq iy * P iq iq * P iy ip -
    36 * C ip ip * M ip iy * M iq ip * P ip ip * P iy iq - 18 * C ip ip * M ip iy * M iq iq *
    P iq ip * P iy iq - 36 * C ip ip * M ip iy * M iq iy * P iy ip * P iy iq - 18 * C ip ip *
    M ip iy * M iy ip * P ip ip ^ 2 - 9 * C ip ip * M ip iy * M iy ip * P ip iq * P iq ip - 12 *
    C ip ip * M ip iy * M iy iq * P ip ip * P iq ip - 6 * C ip ip * M ip iy * M iy iq * P iq ip *
    P iq iq - 4 * C ip ip * M ip iy * M iy iq * P iq iy * P iy ip - 36 * C ip iq * C ip iy *
    C iq ip * M ip ip * P iy ip - 36 * C ip iq * C iq ip * C iq iq * M ip iy * P iy ip - 18 *
    C ip iq * C iq ip * C iq iy * M ip iq * P iy ip - 36 * C ip iq * C iq ip * C iy ip * M ip iy *
    P ip ip - 18 * C ip iq * C iq ip * C iy iq * M ip iy * P iq ip - 36 * C ip iq * C iq ip *
    C iy iy * M ip iy * P iy ip - 36 * C ip iq * C iq ip ^ 2 * M ip iy * P iy iq - 18 * C ip iq *
    M ip iq * M iq iy * P iq ip * P iy ip - 18 * C ip iq * M ip iy * M iq iq * P iq ip * P iy ip -
    36 * C ip iq * M ip iy * M iq iy * P iy ip ^ 2 - 36 * C ip iq * M iq ip * M iq iy * P iq iq *
    P iy iq - 36 * C ip iq ^ 2 * C iq ip * M iq iy * P iy ip - 18 * C ip iy * M ip ip * M ip iq *
    P iq ip * P iy ip - 36 * C ip iy * M ip ip * M ip iy * P iy ip ^ 2 - 36 * C ip iy * M ip ip *
    M iq ip * P iq iq * P iy iq - 36 * C iq ip * M ip ip * M ip iy * P ip iq * P iy ip - 18 *
    C iq ip * M ip iq * M ip iy * P iq ip * P iy iq - 18 * C iq ip * M ip iq * M ip iy * P iq iq *
    P iy ip - 36 * C iq ip * M ip iy * M iq iq * P iq iq * P iy iq - 36 * C iq ip * M ip iy ^ 2 *
    P iy ip * P iy iq - 9 * C iq iq * M ip iq * M ip iy * P iq ip * P iy ip - 9 * C iq iy *
    M ip iq * M ip iy * P iy ip ^ 2 - 18 * C iq iy * M ip iq * M iq ip * P iq iq * P iy iq - 9 *
    C iq iy * M ip iq ^ 2 * P iq ip * P iy ip - 18 * C iy ip * M ip iq * M ip iy * P ip ip *
    P iq ip - 36 * C iy ip * M ip iy * M iq ip * P ip iq * P iq iq - 36 * C iy ip * M ip iy ^ 2 *
    P ip ip * P iy ip - 9 * C iy iq * M ip iq * M ip iy * P iq ip ^ 2 - 18 * C iy iq * M ip iy *
    M iq ip * P iq iq ^ 2 - 9 * C iy iq * M ip iy ^ 2 * P iq ip * P iy ip - 72 * C iy iy * M ip ip *
    M ip iy * P ip ip * P iy ip - 36 * C iy iy * M ip ip * M ip iy * P iq ip * P iy iq - 9 *
    C iy iy * M ip iq * M ip iy * P iq ip * P iy ip - 36 * C iy iy * M ip iq * M iq iy * P ip ip *
    P iy ip - 36 * C iy iy * M ip iy * M iq ip * P iq iq * P iy iq) / 144 + ci ν ^ 2 *
    rs ν l 5 ^ 2 * (4 * C iy iy * M ip ip * M ip iy * P ip ip * P iy ip + 2 * C iy iy * M ip ip *
    M ip iy * P iq ip * P iy iq + 2 * C iy iy * M ip iq * M iq iy * P ip ip * P iy ip + C iy iy *
    M ip iq * M iq iy * P iq ip * P iy iq - 4 * C ip ip * M ip ip * M ip iy * P ip ip * P iy ip -
    2 * C ip ip * M ip ip * M ip iy * P iq ip * P iy iq - 2 * C ip ip * M ip iq * M iq iy *
    P ip ip * P iy ip - C ip ip * M ip iq * M iq iy * P iq ip * P iy iq) / 16 + ci ν ^ 3 *
    rs ν l (-1) * (8 * C ip ip * C ip iq * C ip iy * M iy ip * P iq ip + 16 * C ip ip * C ip iq *
    C iq ip * M iy ip * P ip iy + 8 * C ip ip * C ip iq * C iq iy * M iy ip * P ip ip + 8 *
    C ip ip * C ip iq * C iq iy * M iy ip * P iq iq + 8 * C ip ip * C ip iq * C iy ip * M ip ip *
    P iq iy + 8 * C ip ip * C ip iq * C iy ip * M iq ip * P ip iy + 8 * C ip ip * C ip iq *
    C iy iq * M iq ip * P iq iy + 8 * C ip ip * C ip iy * C iq ip * M iy iq * P ip ip + 8 *
    C ip ip * C ip iy * C iy iq * M iq ip * P ip ip + 8 * C ip ip * C iq ip * C iy ip * M ip iq *
    P ip iy + 8 * C ip ip * M ip ip * M iq ip * P ip iy * P iy iq + 8 * C ip ip * M ip ip *
    M iy iq * P ip iy * P iq ip + C ip ip * M ip iq * M iq ip * P ip iy * P iy ip + 8 * C ip ip *
    M ip iq * M iy ip * P ip ip * P iq iy + 2 * C ip ip * M ip iq * M iy ip * P ip iy * P iq ip +
    8 * C ip ip * M iq ip * M iy iq * P ip iy * P iq iq + 8 * C ip ip * M iq iy * M iy ip *
    P ip ip * P ip iq + 8 * C ip ip ^ 2 * C ip iq * M iy ip * P iq iy + 8 * C ip ip ^ 2 * C iq ip *
    M iy iq * P ip iy + 8 * C ip iq * C ip iy * C iq ip * M iy ip * P ip ip + 8 * C ip iq *
    C ip iy * C iq ip * M iy ip * P iq iq + 8 * C ip iq * C ip iy * C iy ip * M ip ip * P iq ip +
    16 * C ip iq * C ip iy * C iy ip * M iq ip * P ip ip + 16 * C ip iq * C iq ip * C iq iq *
    M iy iq * P iq iy + 8 * C ip iq * C iq ip * C iq iy * M iy ip * P ip iq + 8 * C ip iq *
    C iq ip * C iy ip * M ip ip * P ip iy + 8 * C ip iq * C iq ip * C iy iq * M ip ip * P iq iy +
    8 * C ip iq * C iq ip * C iy iq * M iq ip * P ip iy + 8 * C ip iq * C iq iq ^ 2 * M iy ip *
    P iq iy + 8 * C ip iq * C iq iy * C iy ip * M ip ip * P ip ip + 8 * C ip iq * C iq iy *
    C iy ip * M ip ip * P iq iq + 8 * C ip iq * C iq iy * C iy iq * M iq ip * P iq iq + 2 *
    C ip iq * M ip ip * M iq ip * P ip iy * P iy ip + 8 * C ip iq * M ip ip * M iq ip * P iq iy *
    P iy iq + 4 * C ip iq * M ip ip * M iy ip * P iq iq * P iq iy + 4 * C ip iq * M ip ip ^ 2 *
    P iq iy * P iy ip + 2 * C ip iq * M ip iq * M iq ip * P iq iy * P iy ip + 8 * C ip iq *
    M ip iy * M iy ip * P ip ip * P iq ip + 4 * C ip iq * M ip iy * M iy ip * P iq ip * P iq iq +
    6 * C ip iq * M iq ip * M iq iq * P ip iy * P iy ip + 16 * C ip iq * M iq ip * M iy ip *
    P ip iq * P iq iy + 8 * C ip iq * M iq ip * M iy ip * P ip iy * P iq iq + 8 * C ip iq *
    M iq ip * M iy iq * P ip ip * P iq iy + 4 * C ip iq * M iq ip * M iy iq * P ip iy * P iq ip +
    16 * C ip iq * M iq ip ^ 2 * P ip iy * P iy iq + 4 * C ip iq * M iq iq * M iy iq * P iq ip *
    P iq iy + 8 * C ip iq * M iq iy * M iy ip * P ip ip * P iq iq + 8 * C ip iq * M iq iy *
    M iy ip * P ip iq * P iq ip + 8 * C ip iq * M iq iy * M iy ip * P iq iq ^ 2 + 8 * C ip iy *
    C iq ip * C iy ip * M ip iq * P ip ip + 8 * C ip iy * C iq ip * C iy iq * M ip ip * P ip ip +
    12 * C ip iy * M ip ip * M iy ip * P ip ip ^ 2 + 8 * C ip iy * M ip ip * M iy iq * P ip ip *
    P iq ip + 6 * C ip iy * M ip iq * M iq ip * P ip ip * P iy ip + 6 * C ip iy * M ip iq *
    M iy ip * P ip ip * P iq ip + 16 * C ip iy * M iq ip * M iq iq * P ip ip * P iy iq + 8 *
    C iq ip * C iq iq ^ 2 * M iy iq * P ip iy + 6 * C iq ip * M ip ip * M ip iq * P ip iy *
    P iy ip + 8 * C iq ip * M ip ip * M iq iq * P ip iy * P iy iq + 8 * C iq ip * M ip ip *
    M iy iq * P ip iq * P iq iy + 8 * C iq ip * M ip ip * M iy iq * P ip iy * P iq iq + 14 *
    C iq ip * M ip iq * M iq ip * P ip iy * P iy iq + 4 * C iq ip * M ip iq * M iy ip * P ip iq *
    P iq iy + 4 * C iq ip * M ip iq * M iy iq * P iq iq * P iq iy + 4 * C iq ip * M ip iy *
    M iy iq * P ip ip ^ 2 + 16 * C iq ip * M iq ip * M iy iq * P ip iq * P ip iy + 4 * C iq ip *
    M iq iq * M iy iq * P ip ip * P ip iy + 8 * C iq ip * M iq iy * M iy iq * P ip ip * P ip iq +
    8 * C iq iq * M ip ip * M iy ip * P ip iq * P iq iy + 6 * C iq iq * M ip iq * M iy ip *
    P iq iq * P iq iy + 8 * C iq iq * M iq ip * M iq iq * P ip iy * P iy iq + 8 * C iq iq *
    M iq ip * M iy iq * P ip ip * P ip iy + 6 * C iq iq * M iq iq * M iy iq * P ip iy * P iq ip +
    6 * C iq iy * M ip iq * M iy ip * P ip ip ^ 2 + C iq iy * M ip iq * M iy ip * P ip iq *
    P iq ip + 16 * C iq iy * M iq iq * M iy ip * P ip ip * P ip iq + 8 * C iy ip * M ip ip *
    M ip iq * P ip ip * P iq iy + 6 * C iy ip * M ip ip * M ip iq * P ip iy * P iq ip + 12 *
    C iy ip * M ip ip ^ 2 * P ip ip * P ip iy + 16 * C iy ip * M iq ip * M iq iq * P ip iq *
    P ip iy + C iy iq * M ip iq * M iq ip * P ip iy * P iq ip + 6 * C iy iq * M ip iy * M iq ip *
    P ip ip ^ 2 + 16 * C iy iq * M iq ip * M iq iy * P ip ip * P ip iq - 16 * C ip ip * C ip iq *
    C iq ip * M iy iq * P iq iy - 16 * C ip ip * C ip iq * C iq iq * M iy ip * P iq iy - 16 *
    C ip ip * C iq ip * C iq iq * M iy iq * P ip iy - 8 * C ip ip * M ip ip * M iy ip * P ip iq *
    P iq iy - 6 * C ip ip * M ip iq * M iy ip * P iq iq * P iq iy - 8 * C ip ip * M iq ip *
    M iq iq * P ip iy * P iy iq - 8 * C ip ip * M iq ip * M iy iq * P ip ip * P ip iy - 6 *
    C ip ip * M iq iq * M iy iq * P ip iy * P iq ip - 8 * C ip iq * C ip iy * C iq ip * M iy iq *
    P iq ip - 8 * C ip iq * C ip iy * C iq iq * M iy ip * P iq ip - 16 * C ip iq * C iq ip *
    C iq iq * M iy ip * P ip iy - 8 * C ip iq * C iq ip * C iq iy * M iy iq * P ip ip - 8 *
    C ip iq * C iq ip * C iq iy * M iy iq * P iq iq - 8 * C ip iq * C iq ip * C iy ip * M ip iq *
    P iq iy - 8 * C ip iq * C iq ip * C iy ip * M iq iq * P ip iy - 8 * C ip iq * C iq ip *
    C iy iq * M iq iq * P iq iy - 16 * C ip iq * C iq ip ^ 2 * M iy iq * P ip iy - 8 * C ip iq *
    C iq iq * C iq iy * M iy ip * P ip ip - 8 * C ip iq * C iq iq * C iq iy * M iy ip * P iq iq -
    8 * C ip iq * C iq iq * C iy ip * M ip ip * P iq iy - 8 * C ip iq * C iq iq * C iy ip *
    M iq ip * P ip iy - 8 * C ip iq * C iq iq * C iy iq * M iq ip * P iq iy - 8 * C ip iq *
    C iq iy * C iy iq * M iq ip * P ip ip - 16 * C ip iq * M ip ip * M iy ip * P ip ip * P iq iy -
    6 * C ip iq * M ip ip * M iy ip * P ip iy * P iq ip - 8 * C ip iq * M ip ip * M iy iq *
    P iq ip * P iq iy - 14 * C ip iq * M ip iq * M iy ip * P iq ip * P iq iy - 24 * C ip iq *
    M iq ip * M iy ip * P ip ip * P ip iy - 16 * C ip iq * M iq ip * M iy iq * P iq iq * P iq iy -
    8 * C ip iq * M iq iq * M iy ip * P ip ip * P iq iy - 6 * C ip iq * M iq iq * M iy ip *
    P ip iy * P iq ip - 4 * C ip iq * M iq iq * M iy ip * P iq iq * P iq iy - 4 * C ip iq *
    M iq iy * M iy ip * P ip ip ^ 2 - 16 * C ip iq ^ 2 * C iq ip * M iy ip * P iq iy - 8 * C ip iy *
    C iq ip * C iq iq * M iy iq * P ip ip - 8 * C ip iy * C iq ip * C iy iq * M iq iq * P ip ip -
    8 * C ip iy * C iq iq * C iy iq * M iq ip * P ip ip - 8 * C ip iy * M ip ip * M iq ip *
    P ip ip * P iy iq - 8 * C ip iy * M ip ip * M iy ip * P ip iq * P iq ip - 4 * C ip iy *
    M ip ip ^ 2 * P ip ip * P iy ip - 4 * C ip iy * M ip iq * M iy ip * P iq ip * P iq iq - 16 *
    C ip iy * M iq ip * M iy ip * P ip ip * P ip iq - 8 * C ip iy * M iq ip * M iy iq *
    P ip ip ^ 2 - 4 * C ip iy * M iq iq * M iy iq * P ip ip * P iq ip - 8 * C iq ip * C iq iq *
    C iy ip * M ip iq * P ip iy - 16 * C iq ip * M ip ip * M iy ip * P ip iq * P ip iy - 16 *
    C iq ip * M ip ip * M iy iq * P ip ip * P ip iy - 4 * C iq ip * M ip ip ^ 2 * P ip iy *
    P iy iq - 2 * C iq ip * M ip iq * M iq iq * P ip iy * P iy ip - 6 * C iq ip * M ip iq *
    M iy ip * P ip ip * P ip iy - 6 * C iq ip * M ip iq * M iy ip * P ip iy * P iq iq - 8 *
    C iq ip * M ip iq * M iy iq * P ip ip * P iq iy - 14 * C iq ip * M ip iq * M iy iq * P ip iy *
    P iq ip - 4 * C iq ip * M ip iy * M iy ip * P ip ip * P ip iq - 4 * C iq ip * M iq iq *
    M iy iq * P ip iy * P iq iq - 8 * C iq ip * M iq iq ^ 2 * P ip iy * P iy iq - 8 * C iq iq *
    M ip ip * M iq ip * P ip iy * P iy iq - 8 * C iq iq * M ip ip * M iy iq * P ip iy * P iq ip -
    C iq iq * M ip iq * M iq ip * P ip iy * P iy ip - 8 * C iq iq * M ip iq * M iy ip * P ip ip *
    P iq iy - 2 * C iq iq * M ip iq * M iy ip * P ip iy * P iq ip - 8 * C iq iq * M iq ip *
    M iy iq * P ip iy * P iq iq - 8 * C iq iq * M iq iy * M iy ip * P ip ip * P ip iq - 16 *
    C iq iy * M ip ip * M iy ip * P ip iq * P iq iq - 6 * C iq iy * M ip iq * M iy ip *
    P iq iq ^ 2 - 4 * C iy ip * M ip ip * M ip iq * P iq iq * P iq iy - 4 * C iy ip * M ip ip *
    M ip iy * P ip ip ^ 2 - 16 * C iy ip * M ip ip * M iq ip * P ip iq * P ip iy - 8 * C iy ip *
    M ip ip * M iq iy * P ip ip * P ip iq - 8 * C iy ip * M ip ip ^ 2 * P ip iq * P iq iy - 2 *
    C iy ip * M ip iq * M iq ip * P ip ip * P ip iy - 4 * C iy ip * M ip iq * M iq iq * P ip iy *
    P iq ip - 16 * C iy iq * M ip ip * M iq ip * P ip iq * P iq iy - 6 * C iy iq * M ip iq *
    M iq ip * P iq iq * P iq iy) / 64 + ci ν ^ 3 * rs ν l (-3) * (4 * C ip ip * M iq ip * M iy iq *
    P ip ip * P ip iy + 4 * C ip iq * M ip ip * M iy ip * P ip ip * P iq iy + 4 * C ip iq *
    M ip ip * M iy ip * P ip iy * P iq ip + 4 * C ip iq * M ip ip * M iy ip * P iq iq * P iq iy +
    8 * C ip iq * M iq ip * M iy ip * P ip ip * P ip iy + 4 * C ip iq * M iq ip * M iy iq *
    P iq iq * P iq iy + 3 * C ip iy * M iq ip * M iy iq * P ip ip ^ 2 + 4 * C iq ip * M ip ip *
    M iy iq * P ip ip * P ip iy + 4 * C iq ip * M ip iq * M iy ip * P ip ip * P ip iy + 8 *
    C iq iy * M iq ip * M iy iq * P ip ip * P ip iq + 3 * C iy ip * M ip iq * M iq ip * P ip ip *
    P ip iy + 8 * C iy iq * M iq ip * M iq iq * P ip ip * P ip iy - 4 * C ip iq * M iq ip *
    M iy iq * P ip ip * P iq iy - 2 * C ip iy * M ip ip * M iy ip * P ip ip ^ 2 - 4 * C iq ip *
    M iq iq * M iy iq * P ip ip * P ip iy - 4 * C iq iq * M iq ip * M iy iq * P ip ip * P ip iy -
    4 * C iq iy * M ip ip * M iy ip * P ip ip * P ip iq - 2 * C iy ip * M ip ip ^ 2 * P ip ip *
    P ip iy - 4 * C iy iq * M ip ip * M iq ip * P ip ip * P ip iy) / 32 + ci ν ^ 3 * rs ν l 1 *
    (48 * C ip ip * C ip iq * C ip iy * C iq ip * C iy ip + 24 * C ip ip * C ip iq * C ip iy *
    M iq ip * P iy ip + 24 * C ip ip * C ip iq * C iq iy * M ip ip * P iy ip + 24 * C ip ip *
    C ip iq * C iq iy * M iq ip * P iy iq + 24 * C ip ip * C ip iq * C iy ip * M ip iy * P iq ip +
    24 * C ip ip * C ip iq * C iy ip * M iq iy * P ip ip + 24 * C ip ip * C ip iq * C iy ip *
    M iq iy * P iq iq + 24 * C ip ip * C ip iy * C iq ip * M ip iq * P iy ip + 6 * C ip ip *
    C ip iy * C iy ip * M ip iq * P iq ip + 24 * C ip ip * C ip iy * C iy iq * M ip ip * P iq ip +
    24 * C ip ip * C ip iy * C iy iq * M iq ip * P iq iq + 24 * C ip ip * C iq ip * C iy iq *
    M ip iy * P ip ip + 24 * C ip ip * C iq iy * C iy ip * M ip iq * P ip ip + 6 * C ip ip *
    M ip ip * M ip iq * P iq iy * P iy ip + 3 * C ip ip * M ip iq * M iq ip * P iq iy * P iy iq +
    24 * C ip ip * M ip iy * M iq ip * P ip ip * P iy iq + 6 * C ip ip * M ip iy * M iy iq *
    P ip ip * P iq ip + 24 * C ip ip ^ 2 * C ip iq * C iq iy * C iy ip + 24 * C ip ip ^ 2 *
    C ip iy * C iq ip * C iy iq + 3 * C ip ip ^ 2 * C ip iy * M iy iq * P iq ip + 3 * C ip ip ^ 2 *
    C iy ip * M ip iq * P iq iy + 24 * C ip iq * C ip iy * C iq ip * M ip ip * P iy ip + 24 *
    C ip iq * C ip iy * C iq ip * M iq ip * P iy iq + 12 * C ip iq * C ip iy * C iq ip * M iy ip *
    P iq iq + 6 * C ip iq * C ip iy * C iq iq * M iy ip * P iq ip + 24 * C ip iq * C ip iy *
    C iy ip * M iq ip * P iq iq + 12 * C ip iq * C ip iy * C iy iq * M iq ip * P iq ip + 48 *
    C ip iq * C iq ip * C iq iq * C iq iy * C iy iq + 24 * C ip iq * C iq ip * C iq iy * M ip ip *
    P iy iq + 24 * C ip iq * C iq ip * C iq iy * M iy ip * P ip iq + 12 * C ip iq * C iq ip *
    C iq iy * M iy iq * P ip ip + 12 * C ip iq * C iq ip * C iq iy * M iy iq * P iq iq + 24 *
    C ip iq * C iq ip * C iy ip * M ip iy * P ip ip + 24 * C ip iq * C iq ip * C iy ip * M ip iy *
    P iq iq + 12 * C ip iq * C iq ip * C iy ip * M iq iq * P ip iy + 24 * C ip iq * C iq ip *
    C iy ip * M iq iy * P ip iq + 12 * C ip iq * C iq ip * C iy iq * M ip ip * P iq iy + 24 *
    C ip iq * C iq ip * C iy iq * M iq ip * P ip iy + 12 * C ip iq * C iq ip * C iy iq * M iq iq *
    P iq iy + 24 * C ip iq * C iq iq * C iq iy * M iy ip * P ip ip + 18 * C ip iq * C iq iq *
    C iq iy * M iy iq * P iq ip + 6 * C ip iq * C iq iq * C iy ip * M ip ip * P iq iy + 24 *
    C ip iq * C iq iq * C iy ip * M iq ip * P ip iy + 18 * C ip iq * C iq iq * C iy ip * M iq iq *
    P iq iy + 24 * C ip iq * C iq iq ^ 2 * C iq iy * C iy ip + 12 * C ip iq * C iq iy * C iy ip *
    M ip ip * P iq iq + 48 * C ip iq * C iq iy * C iy ip * M iq ip * P ip iq + 24 * C ip iq *
    C iq iy * C iy iq * M iq ip * P ip ip + 12 * C ip iq * C iq iy * C iy iq * M iq iq * P iq ip +
    24 * C ip iq * M ip ip * M ip iy * P iq ip * P iy ip + 24 * C ip iq * M ip ip * M iq iy *
    P ip ip * P iy ip + 24 * C ip iq * M ip ip * M iq iy * P iq iq * P iy ip + 12 * C ip iq *
    M ip ip * M iy ip * P ip ip * P iq iy + 12 * C ip iq * M ip ip * M iy ip * P ip iy * P iq ip +
    6 * C ip iq * M ip ip * M iy iq * P iq ip * P iq iy + 6 * C ip iq * M ip iq * M iy ip *
    P iq ip * P iq iy + 48 * C ip iq * M ip iy * M iq ip * P ip ip * P iy ip + 24 * C ip iq *
    M iq ip * M iq iy * P iq iq * P iy iq + 24 * C ip iq * M iq ip * M iy ip * P ip ip * P ip iy +
    12 * C ip iq * M iq ip * M iy iq * P ip iy * P iq ip + 12 * C ip iq * M iq iq * M iy ip *
    P ip ip * P iq iy + 6 * C ip iq * M iq iq * M iy iq * P iq ip * P iq iy + 12 * C ip iq ^ 2 *
    C iq iy * M iy ip * P iq ip + 12 * C ip iq ^ 2 * C iy ip * M iq ip * P iq iy + 24 * C ip iy *
    C iq ip * C iq iq * M iy ip * P ip iq + 6 * C ip iy * C iq ip * C iq iq * M iy iq * P ip ip +
    18 * C ip iy * C iq ip * C iq iq * M iy iq * P iq iq + 24 * C ip iy * C iq ip * C iq iq ^ 2 *
    C iy iq + 24 * C ip iy * C iq ip * C iy iq * M ip ip * P iq iq + 48 * C ip iy * C iq ip *
    C iy iq * M iq ip * P ip iq + 12 * C ip iy * C iq ip * C iy iq * M iq iq * P ip ip + 12 *
    C ip iy * C iq ip ^ 2 * M iy iq * P ip iq + 24 * C ip iy * C iq iq * C iy iq * M iq ip *
    P ip ip + 18 * C ip iy * C iq iq * C iy iq * M iq iq * P iq ip + 3 * C ip iy * C iq iq ^ 2 *
    M iy iq * P iq ip + 18 * C ip iy * M ip ip * M ip iq * P iq ip * P iy ip + 36 * C ip iy *
    M ip ip ^ 2 * P ip ip * P iy ip + 3 * C ip iy * M ip iq * M iq ip * P iq ip * P iy iq + 4 *
    C ip iy * M ip iq * M iy ip * P iq ip * P iq iq + 48 * C ip iy * M iq ip * M iq iq * P ip iq *
    P iy ip + 48 * C ip iy * M iq ip * M iy ip * P ip ip * P ip iq + 12 * C ip iy * M iq ip *
    M iy iq * P ip ip * P iq iq + 6 * C ip iy * M iq ip * M iy iq * P ip ip ^ 2 + 6 * C ip iy *
    M iq ip * M iy iq * P ip iq * P iq ip + 12 * C ip iy * M iq iq * M iy ip * P ip iq * P iq ip +
    4 * C ip iy * M iq iq * M iy iq * P ip ip * P iq ip + 8 * C ip iy * M iq iq * M iy iq *
    P iq ip * P iq iq + 6 * C iq ip * C iq iq * C iy ip * M ip iq * P ip iy + 24 * C iq ip *
    C iq iq * C iy iq * M ip ip * P ip iy + 18 * C iq ip * C iq iq * C iy iq * M ip iq * P iq iy +
    12 * C iq ip * C iq iy * C iy ip * M ip iq * P ip iq + 24 * C iq ip * C iq iy * C iy iq *
    M ip ip * P ip iq + 12 * C iq ip * C iq iy * C iy iq * M ip iq * P iq iq + 6 * C iq ip *
    M ip ip * M ip iq * P iq iy * P iy iq + 24 * C iq ip * M ip ip * M ip iy * P ip ip * P iy iq +
    24 * C iq ip * M ip ip * M iy ip * P ip iq * P ip iy + 12 * C iq ip * M ip ip * M iy iq *
    P ip ip * P ip iy + 12 * C iq ip * M ip ip * M iy iq * P ip iy * P iq iq + 24 * C iq ip *
    M ip ip ^ 2 * P ip iy * P iy iq + 24 * C iq ip * M ip iq * M ip iy * P ip ip * P iy ip + 12 *
    C iq ip * M ip iq * M iy ip * P ip ip * P ip iy + 12 * C iq ip * M ip iq * M iy ip * P ip iq *
    P iq iy + 6 * C iq ip * M ip iq * M iy iq * P ip ip * P iq iy + 6 * C iq ip * M ip iq *
    M iy iq * P ip iy * P iq ip + 6 * C iq ip * M ip iq * M iy iq * P iq iq * P iq iy + 12 *
    C iq ip ^ 2 * C iy iq * M ip iq * P ip iy + 24 * C iq iq * C iq iy * C iy ip * M ip ip *
    P ip iq + 18 * C iq iq * C iq iy * C iy ip * M ip iq * P iq iq + 24 * C iq iq * M ip ip *
    M iq ip * P ip iy * P iy iq + 6 * C iq iq * M ip ip * M iy iq * P ip iy * P iq ip + 6 *
    C iq iq * M ip iq * M iy ip * P ip ip * P iq iy + 6 * C iq iq * M ip iq * M iy iq * P iq ip *
    P iq iy + 3 * C iq iq ^ 2 * C iy ip * M ip iq * P iq iy + 24 * C iq iy * M ip ip * M ip iq *
    P ip ip * P iy ip + 24 * C iq iy * M ip ip * M iy ip * P ip ip * P ip iq + 12 * C iq iy *
    M ip ip * M iy iq * P ip iq * P iq ip + 12 * C iq iy * M ip iq * M iy ip * P ip ip * P iq iq +
    6 * C iq iy * M ip iq * M iy iq * P iq ip * P iq iq + 4 * C iy ip * M ip ip * M ip iq *
    P iq iq * P iq iy + 36 * C iy ip * M ip ip * M ip iy * P ip ip ^ 2 + 48 * C iy ip * M ip ip *
    M iq ip * P ip iq * P ip iy + 12 * C iy ip * M ip ip * M iq iq * P ip iq * P iq iy + 6 *
    C iy ip * M ip ip ^ 2 * P ip iq * P iq iy + 18 * C iy ip * M ip iq * M ip iy * P ip ip *
    P iq ip + 6 * C iy ip * M ip iq * M iq ip * P ip iq * P iq iy + 12 * C iy ip * M ip iq *
    M iq ip * P ip iy * P iq iq + 4 * C iy ip * M ip iq * M iq iq * P ip iy * P iq ip + 8 *
    C iy ip * M ip iq * M iq iq * P iq iq * P iq iy + 18 * C iy ip * M ip iq * M iq iy *
    P ip ip ^ 2 + 3 * C iy ip * M ip iq * M iq iy * P ip iq * P iq ip + 48 * C iy ip * M iq iq *
    M iq iy * P ip ip * P ip iq + 24 * C iy iq * M ip ip * M ip iy * P ip ip * P iq ip + 24 *
    C iy iq * M ip ip * M iq ip * P ip ip * P ip iy + 12 * C iy iq * M ip ip * M iq iq * P ip iy *
    P iq ip + 12 * C iy iq * M ip iq * M iq ip * P ip ip * P iq iy + 6 * C iy iq * M ip iq *
    M iq iq * P iq ip * P iq iy - 6 * C ip ip * C ip iq * C ip iy * M iy ip * P iq ip - 48 *
    C ip ip * C ip iq * C iq ip * C iq iy * C iy iq - 48 * C ip ip * C ip iq * C iq iq * C iq iy *
    C iy ip - 24 * C ip ip * C ip iq * C iq iy * M iy ip * P ip ip - 18 * C ip ip * C ip iq *
    C iq iy * M iy iq * P iq ip - 6 * C ip ip * C ip iq * C iy ip * M ip ip * P iq iy - 24 *
    C ip ip * C ip iq * C iy ip * M iq ip * P ip iy - 18 * C ip ip * C ip iq * C iy ip * M iq iq *
    P iq iy - 48 * C ip ip * C ip iy * C iq ip * C iq iq * C iy iq - 24 * C ip ip * C ip iy *
    C iq ip * M iy ip * P ip iq - 6 * C ip ip * C ip iy * C iq ip * M iy iq * P ip ip - 18 *
    C ip ip * C ip iy * C iq ip * M iy iq * P iq iq - 6 * C ip ip * C ip iy * C iq iq * M iy iq *
    P iq ip - 24 * C ip ip * C ip iy * C iy iq * M iq ip * P ip ip - 18 * C ip ip * C ip iy *
    C iy iq * M iq iq * P iq ip - 6 * C ip ip * C iq ip * C iy ip * M ip iq * P ip iy - 24 *
    C ip ip * C iq ip * C iy iq * M ip ip * P ip iy - 18 * C ip ip * C iq ip * C iy iq * M ip iq *
    P iq iy - 6 * C ip ip * C iq iq * C iy ip * M ip iq * P iq iy - 24 * C ip ip * C iq iy *
    C iy ip * M ip ip * P ip iq - 18 * C ip ip * C iq iy * C iy ip * M ip iq * P iq iq - 24 *
    C ip ip * M ip ip * M iq ip * P ip iy * P iy iq - 6 * C ip ip * M ip ip * M iy iq * P ip iy *
    P iq ip - 6 * C ip ip * M ip iq * M iy ip * P ip ip * P iq iy - 6 * C ip ip * M ip iq *
    M iy iq * P iq ip * P iq iy - 48 * C ip iq * C ip iy * C iq ip * C iq iq * C iy ip - 24 *
    C ip iq * C ip iy * C iq ip * M iq iq * P iy ip - 36 * C ip iq * C ip iy * C iq ip * M iy ip *
    P ip ip - 12 * C ip iq * C ip iy * C iq ip * M iy iq * P iq ip - 48 * C ip iq * C ip iy *
    C iq ip ^ 2 * C iy iq - 24 * C ip iq * C ip iy * C iq iq * M iq ip * P iy ip - 18 * C ip iq *
    C ip iy * C iy ip * M ip ip * P iq ip - 72 * C ip iq * C ip iy * C iy ip * M iq ip * P ip ip -
    18 * C ip iq * C ip iy * C iy ip * M iq iq * P iq ip - 24 * C ip iq * C iq ip * C iq iy *
    M ip iq * P iy ip - 24 * C ip iq * C iq ip * C iq iy * M iq iq * P iy iq - 36 * C ip iq *
    C iq ip * C iy ip * M ip ip * P ip iy - 12 * C ip iq * C iq ip * C iy ip * M ip iq * P iq iy -
    24 * C ip iq * C iq ip * C iy iq * M ip iy * P iq ip - 24 * C ip iq * C iq ip * C iy iq *
    M iq iy * P ip ip - 24 * C ip iq * C iq ip * C iy iq * M iq iy * P iq iq - 24 * C ip iq *
    C iq iq * C iq iy * M ip ip * P iy ip - 24 * C ip iq * C iq iq * C iq iy * M iq ip * P iy iq -
    24 * C ip iq * C iq iq * C iy ip * M ip iy * P iq ip - 24 * C ip iq * C iq iq * C iy ip *
    M iq iy * P ip ip - 24 * C ip iq * C iq iq * C iy ip * M iq iy * P iq iq - 48 * C ip iq *
    C iq iy * C iy ip * M ip ip * P ip ip - 42 * C ip iq * C iq iy * C iy ip * M ip iq * P iq ip -
    24 * C ip iq * C iq iy * C iy ip * M iq iq * P ip ip - 12 * C ip iq * C iq iy * C iy ip *
    M iq iq * P iq iq - 24 * C ip iq * C iq iy * C iy iq * M ip ip * P iq ip - 48 * C ip iq *
    C iq iy * C iy iq * M iq ip * P iq iq - 24 * C ip iq * M ip ip * M iq ip * P ip iy * P iy ip -
    18 * C ip iq * M ip ip * M iq ip * P iq iy * P iy iq - 12 * C ip iq * M ip ip * M iq iq *
    P iq iy * P iy ip - 12 * C ip iq * M ip ip ^ 2 * P iq iy * P iy ip - 6 * C ip iq * M ip iq *
    M iq ip * P iq iy * P iy ip - 36 * C ip iq * M ip iy * M iy ip * P ip ip * P iq ip - 12 *
    C ip iq * M ip iy * M iy iq * P iq ip ^ 2 - 18 * C ip iq * M iq ip * M iq iq * P iq iy *
    P iy iq - 24 * C ip iq * M iq ip * M iq iy * P ip ip * P iy iq - 48 * C ip iq * M iq ip ^ 2 *
    P ip iy * P iy iq - 24 * C ip iq * M iq iy * M iy ip * P ip ip * P iq iq - 24 * C ip iq *
    M iq iy * M iy ip * P ip ip ^ 2 - 12 * C ip iq * M iq iy * M iy iq * P ip ip * P iq ip - 12 *
    C ip iq * M iq iy * M iy iq * P iq ip * P iq iq - 48 * C ip iq ^ 2 * C iq ip * C iq iy *
    C iy ip - 24 * C ip iy * C iq ip * C iq iq * M ip iq * P iy ip - 48 * C ip iy * C iq ip *
    C iy ip * M ip ip * P ip iq - 18 * C ip iy * C iq ip * C iy ip * M ip iq * P ip ip - 18 *
    C ip iy * C iq ip * C iy ip * M ip iq * P iq iq - 48 * C ip iy * C iq ip * C iy iq * M ip ip *
    P ip ip - 42 * C ip iy * C iq ip * C iy iq * M ip iq * P iq ip - 12 * C ip iy * C iq ip *
    C iy iq * M iq iq * P iq iq - 6 * C ip iy * C iq iq * C iy ip * M ip iq * P iq ip - 24 *
    C ip iy * C iq iq * C iy iq * M ip ip * P iq ip - 24 * C ip iy * C iq iq * C iy iq * M iq ip *
    P iq iq - 48 * C ip iy * M ip ip * M iq ip * P ip iq * P iy ip - 36 * C ip iy * M ip ip *
    M iy ip * P ip ip ^ 2 - 18 * C ip iy * M ip ip * M iy ip * P ip iq * P iq ip - 24 * C ip iy *
    M ip ip * M iy iq * P ip ip * P iq ip - 12 * C ip iy * M ip ip * M iy iq * P iq ip * P iq iq -
    6 * C ip iy * M ip iq * M iq ip * P ip ip * P iy ip - 12 * C ip iy * M ip iq * M iq iq *
    P iq ip * P iy ip - 10 * C ip iy * M ip iq * M iy ip * P ip ip * P iq ip - 6 * C ip iy *
    M ip iq * M iy iq * P iq ip ^ 2 - 48 * C ip iy * M iq ip * M iy ip * P ip iq * P iq iq - 18 *
    C ip iy * M iq ip * M iy iq * P iq iq ^ 2 - 24 * C iq ip * C iq iq * C iy iq * M ip iy *
    P ip ip - 24 * C iq ip * C iq iy * C iy iq * M ip iq * P ip ip - 36 * C iq ip * M ip ip *
    M ip iq * P ip iy * P iy ip - 24 * C iq ip * M ip ip * M iq iq * P ip iy * P iy iq - 18 *
    C iq ip * M ip iq * M iq ip * P ip iy * P iy iq - 6 * C iq ip * M ip iq * M iq iq * P iq iy *
    P iy iq - 12 * C iq ip * M ip iq ^ 2 * P iq iy * P iy ip - 24 * C iq ip * M ip iy * M iq iq *
    P ip ip * P iy iq - 24 * C iq ip * M ip iy * M iy ip * P ip ip * P ip iq - 12 * C iq ip *
    M ip iy * M iy iq * P ip ip * P iq iq - 12 * C iq ip * M ip iy * M iy iq * P ip ip ^ 2 - 24 *
    C iq iq * C iq iy * C iy ip * M ip iq * P ip ip - 6 * C iq iq * M ip ip * M ip iq * P iq iy *
    P iy ip - 3 * C iq iq * M ip iq * M iq ip * P iq iy * P iy iq - 24 * C iq iq * M ip iy *
    M iq ip * P ip ip * P iy iq - 6 * C iq iq * M ip iy * M iy iq * P ip ip * P iq ip - 12 *
    C iq iy * M ip ip * M ip iq * P iq iq * P iy ip - 48 * C iq iy * M ip ip * M iq ip * P ip iq *
    P iy iq - 24 * C iq iy * M ip ip ^ 2 * P ip iq * P iy ip - 18 * C iq iy * M ip iq * M iq ip *
    P iq iq * P iy iq - 24 * C iq iy * M ip iq * M iy ip * P ip ip ^ 2 - 12 * C iq iy * M ip iq *
    M iy iq * P ip ip * P iq ip - 24 * C iy ip * M ip ip * M ip iq * P ip ip * P iq iy - 10 *
    C iy ip * M ip ip * M ip iq * P ip iy * P iq ip - 24 * C iy ip * M ip ip * M ip iy * P ip iq *
    P iq ip - 48 * C iy ip * M ip ip * M iq iy * P ip iq * P iq iq - 36 * C iy ip * M ip ip ^ 2 *
    P ip ip * P ip iy - 12 * C iy ip * M ip iq * M ip iy * P iq ip * P iq iq - 18 * C iy ip *
    M ip iq * M iq ip * P ip ip * P ip iy - 12 * C iy ip * M ip iq * M iq iq * P ip ip * P iq iy -
    18 * C iy ip * M ip iq * M iq iy * P iq iq ^ 2 - 6 * C iy ip * M ip iq ^ 2 * P iq ip * P iq iy -
    48 * C iy ip * M ip iy * M iq ip * P ip ip * P ip iq - 12 * C iy iq * M ip ip * M ip iq *
    P iq ip * P iq iy - 48 * C iy iq * M ip ip * M iq ip * P ip iy * P iq iq - 24 * C iy iq *
    M ip ip ^ 2 * P ip iy * P iq ip - 18 * C iy iq * M ip iq * M iq ip * P iq iq * P iq iy - 24 *
    C iy iq * M ip iy * M iq ip * P ip ip ^ 2 - 12 * C iy iq * M ip iy * M iq iq * P ip ip *
    P iq ip) / 192 + ci ν ^ 3 * rs ν l 3 * (144 * C ip ip * C ip iq * C iq ip * M ip iy * P iy ip +
    72 * C ip ip * M ip ip * M ip iy * P iq ip * P iy iq + 18 * C ip ip * M ip iq * M ip iy *
    P iq ip * P iy ip + 72 * C ip ip * M ip iq * M iq iy * P ip ip * P iy ip + 72 * C ip ip *
    M ip iy * M iq ip * P iq iq * P iy iq + 72 * C ip ip ^ 2 * C ip iq * M iq iy * P iy ip + 72 *
    C ip ip ^ 2 * C iq ip * M ip iy * P iy iq + 9 * C ip ip ^ 2 * C iq iy * M ip iq * P iy ip + 9 *
    C ip ip ^ 2 * C iy iq * M ip iy * P iq ip + 72 * C ip iq * C ip iy * C iq ip * M iq ip *
    P iy iq + 36 * C ip iq * C ip iy * C iq ip * M iq iq * P iy ip + 72 * C ip iq * C ip iy *
    C iq iq * M iq ip * P iy ip + 36 * C ip iq * C ip iy * C iy ip * M ip ip * P iq ip + 72 *
    C ip iq * C ip iy * C iy ip * M iq ip * P ip ip + 36 * C ip iq * C ip iy * C iy iq * M iq ip *
    P iq ip + 144 * C ip iq * C iq ip * C iq iq * M iq iy * P iy iq + 36 * C ip iq * C iq ip *
    C iq iy * M ip ip * P iy iq + 36 * C ip iq * C iq ip * C iq iy * M iq iq * P iy iq + 36 *
    C ip iq * C iq ip * C iy ip * M ip iy * P iq iq + 72 * C ip iq * C iq ip * C iy ip * M iq iy *
    P ip iq + 36 * C ip iq * C iq ip * C iy iq * M iq iy * P ip ip + 36 * C ip iq * C iq ip *
    C iy iq * M iq iy * P iq iq + 18 * C ip iq * C iq iq * C iq iy * M ip ip * P iy ip + 54 *
    C ip iq * C iq iq * C iq iy * M iq iq * P iy ip + 18 * C ip iq * C iq iq * C iy ip * M ip iy *
    P iq ip + 72 * C ip iq * C iq iq * C iy ip * M iq iy * P ip ip + 54 * C ip iq * C iq iq *
    C iy iq * M iq iy * P iq ip + 72 * C ip iq * C iq iq ^ 2 * M iq iy * P iy ip + 36 * C ip iq *
    C iq iy * C iy ip * M ip ip * P ip ip + 18 * C ip iq * C iq iy * C iy ip * M ip iq * P iq ip +
    36 * C ip iq * C iq iy * C iy ip * M iq iq * P ip ip + 18 * C ip iq * C iq iy * C iy iq *
    M ip ip * P iq ip + 18 * C ip iq * C iq iy * C iy iq * M iq iq * P iq ip + 54 * C ip iq *
    M ip ip * M iq ip * P ip iy * P iy ip + 12 * C ip iq * M ip ip * M iq iq * P iq iy * P iy ip +
    36 * C ip iq * M ip ip * M iq iy * P iq iq * P iy ip + 12 * C ip iq * M ip ip ^ 2 * P iq iy *
    P iy ip + 30 * C ip iq * M ip iq * M iq ip * P iq iy * P iy ip + 36 * C ip iq * M ip iy *
    M iq ip * P iq ip * P iy iq + 72 * C ip iq * M ip iy * M iq ip * P iq iq * P iy ip + 30 *
    C ip iq * M ip iy * M iy ip * P ip ip * P iq ip + 6 * C ip iq * M ip iy * M iy ip * P iq ip *
    P iq iq + 12 * C ip iq * M ip iy * M iy iq * P iq ip ^ 2 + 18 * C ip iq * M iq ip * M iq iq *
    P ip iy * P iy ip + 72 * C ip iq * M iq ip * M iq iy * P ip ip * P iy iq + 144 * C ip iq *
    M iq ip * M iq iy * P ip iq * P iy ip + 36 * C ip iq * M iq iq * M iq iy * P iq ip * P iy iq +
    12 * C ip iq * M iq iq ^ 2 * P iq iy * P iy ip + 36 * C ip iq * M iq iy * M iy ip *
    P ip ip ^ 2 + 18 * C ip iq * M iq iy * M iy ip * P ip iq * P iq ip + 24 * C ip iq * M iq iy *
    M iy iq * P ip ip * P iq ip + 12 * C ip iq * M iq iy * M iy iq * P iq ip * P iq iq + 36 *
    C ip iq ^ 2 * C iq iy * M iq ip * P iy ip + 36 * C ip iq ^ 2 * C iy ip * M iq iy * P iq ip +
    72 * C ip iy * C iq ip * C iq iq * M ip ip * P iy iq + 18 * C ip iy * C iq ip * C iq iq *
    M ip iq * P iy ip + 72 * C ip iy * C iq ip * C iy ip * M ip ip * P ip iq + 36 * C ip iy *
    C iq ip * C iy ip * M ip iq * P ip ip + 36 * C ip iy * C iq ip * C iy iq * M ip ip * P ip ip +
    36 * C ip iy * C iq ip * C iy iq * M ip ip * P iq iq + 18 * C ip iy * C iq ip * C iy iq *
    M ip iq * P iq ip + 36 * C ip iy * C iq ip ^ 2 * M ip iq * P iy iq + 18 * C ip iy * C iq iq *
    C iy iq * M ip ip * P iq ip + 72 * C ip iy * M ip ip * M iq ip * P ip ip * P iy iq + 144 *
    C ip iy * M ip ip * M iq ip * P ip iq * P iy ip + 36 * C ip iy * M ip ip * M iq iq * P iq ip *
    P iy iq + 36 * C ip iy * M ip ip * M iy ip * P ip ip ^ 2 + 18 * C ip iy * M ip ip * M iy ip *
    P ip iq * P iq ip + 24 * C ip iy * M ip ip * M iy iq * P ip ip * P iq ip + 12 * C ip iy *
    M ip ip * M iy iq * P iq ip * P iq iq + 36 * C ip iy * M ip iq * M iq ip * P iq iq * P iy ip +
    12 * C ip iy * M ip iq * M iq iq * P iq ip * P iy ip + 54 * C iq ip * C iq iq * C iq iy *
    M ip iq * P iy iq + 72 * C iq ip * C iq iq * C iy ip * M ip iy * P ip iq + 18 * C iq ip *
    C iq iq * C iy iq * M ip iy * P ip ip + 54 * C iq ip * C iq iq * C iy iq * M ip iy * P iq iq +
    72 * C iq ip * C iq iq ^ 2 * M ip iy * P iy iq + 36 * C iq ip * C iq iy * C iy ip * M ip iq *
    P ip iq + 18 * C iq ip * C iq iy * C iy iq * M ip iq * P ip ip + 18 * C iq ip * C iq iy *
    C iy iq * M ip iq * P iq iq + 30 * C iq ip * M ip ip * M ip iq * P ip iy * P iy ip + 24 *
    C iq ip * M ip ip * M ip iq * P iq iy * P iy iq + 72 * C iq ip * M ip ip * M ip iy * P iq iq *
    P iy iq + 72 * C iq ip * M ip ip * M iq iy * P ip iq * P iy iq + 36 * C iq ip * M ip ip ^ 2 *
    P ip iy * P iy iq + 18 * C iq ip * M ip iq * M iq ip * P ip iy * P iy iq + 6 * C iq ip *
    M ip iq * M iq iq * P ip iy * P iy ip + 12 * C iq ip * M ip iq * M iq iq * P iq iy * P iy iq +
    36 * C iq ip * M ip iq * M iq iy * P ip iq * P iy ip + 36 * C iq ip * M ip iq * M iq iy *
    P iq iq * P iy iq + 12 * C iq ip * M ip iq ^ 2 * P iq iy * P iy ip + 144 * C iq ip * M ip iy *
    M iq ip * P ip iq * P iy iq + 36 * C iq ip * M ip iy * M iq iq * P ip ip * P iy iq + 54 *
    C iq ip * M ip iy * M iy ip * P ip ip * P ip iq + 18 * C iq ip * M ip iy * M iy ip * P ip iq *
    P iq iq + 12 * C iq ip * M ip iy * M iy iq * P ip ip * P iq iq + 12 * C iq ip * M ip iy *
    M iy iq * P ip ip ^ 2 + 30 * C iq ip * M ip iy * M iy iq * P ip iq * P iq ip + 12 * C iq ip *
    M ip iy * M iy iq * P iq iq ^ 2 + 36 * C iq ip ^ 2 * C iy iq * M ip iy * P ip iq + 18 *
    C iq iq * C iq iy * C iy ip * M ip iq * P ip ip + 18 * C iq iq * C iq iy * C iy iq * M ip iq *
    P iq ip + 8 * C iq iq * M ip ip * M ip iq * P iq iy * P iy ip + 72 * C iq iq * M ip ip *
    M iq iy * P ip iq * P iy ip + 9 * C iq iq * M ip iq * M iq ip * P ip iy * P iy ip + 10 *
    C iq iq * M ip iq * M iq iq * P iq iy * P iy ip + 54 * C iq iq * M ip iq * M iq iy * P iq iq *
    P iy ip + 72 * C iq iq * M ip iy * M iq ip * P ip ip * P iy iq + 54 * C iq iq * M ip iy *
    M iq iq * P iq ip * P iy iq + 9 * C iq iq * M ip iy * M iy ip * P ip iq * P iq ip + 8 *
    C iq iq * M ip iy * M iy iq * P ip ip * P iq ip + 10 * C iq iq * M ip iy * M iy iq * P iq ip *
    P iq iq + 9 * C iq iq ^ 2 * C iq iy * M ip iq * P iy ip + 9 * C iq iq ^ 2 * C iy iq * M ip iy *
    P iq ip + 12 * C iq iy * M ip ip * M ip iq * P iq iq * P iy ip + 36 * C iq iy * M ip ip *
    M iq iq * P ip iq * P iy ip + 18 * C iq iy * M ip ip ^ 2 * P ip iq * P iy ip + 36 * C iq iy *
    M ip iq * M iq ip * P ip ip * P iy iq + 18 * C iq iy * M ip iq * M iq ip * P ip iq * P iy ip +
    18 * C iq iy * M ip iq * M iq iq * P iq ip * P iy iq + 24 * C iq iy * M ip iq * M iq iq *
    P iq iq * P iy ip + 18 * C iq iy * M ip iq * M iy ip * P ip ip ^ 2 + 9 * C iq iy * M ip iq *
    M iy ip * P ip iq * P iq ip + 12 * C iq iy * M ip iq * M iy iq * P ip ip * P iq ip + 6 *
    C iq iy * M ip iq * M iy iq * P iq ip * P iq iq + 24 * C iy ip * M ip ip * M ip iq * P ip ip *
    P iq iy + 72 * C iy ip * M ip ip * M iq iy * P ip ip * P ip iq + 36 * C iy ip * M ip ip ^ 2 *
    P ip ip * P ip iy + 12 * C iy ip * M ip iq * M ip iy * P iq ip * P iq iq + 18 * C iy ip *
    M ip iq * M iq ip * P ip ip * P ip iy + 12 * C iy ip * M ip iq * M iq iq * P ip ip * P iq iy +
    36 * C iy ip * M ip iq * M iq iy * P ip ip * P iq iq + 144 * C iy ip * M ip iy * M iq ip *
    P ip ip * P ip iq + 36 * C iy ip * M ip iy * M iq iq * P ip iq * P iq ip + 12 * C iy iq *
    M ip ip * M ip iq * P iq ip * P iq iy + 36 * C iy iq * M ip ip * M iq iy * P ip iq * P iq ip +
    18 * C iy iq * M ip ip ^ 2 * P ip iy * P iq ip + 9 * C iy iq * M ip iq * M iq ip * P ip iy *
    P iq ip + 6 * C iy iq * M ip iq * M iq iq * P iq ip * P iq iy + 18 * C iy iq * M ip iq *
    M iq iy * P iq ip * P iq iq + 36 * C iy iq * M ip iy * M iq ip * P ip ip * P iq iq + 18 *
    C iy iq * M ip iy * M iq ip * P ip ip ^ 2 + 18 * C iy iq * M ip iy * M iq ip * P ip iq *
    P iq ip + 12 * C iy iq * M ip iy * M iq iq * P ip ip * P iq ip + 24 * C iy iq * M ip iy *
    M iq iq * P iq ip * P iq iq - 72 * C ip ip * C ip iq * C ip iy * M iq ip * P iy ip - 144 *
    C ip ip * C ip iq * C iq ip * M iq iy * P iy iq - 144 * C ip ip * C ip iq * C iq iq * M iq iy *
    P iy ip - 18 * C ip ip * C ip iq * C iq iy * M ip ip * P iy ip - 54 * C ip ip * C ip iq *
    C iq iy * M iq iq * P iy ip - 18 * C ip ip * C ip iq * C iy ip * M ip iy * P iq ip - 72 *
    C ip ip * C ip iq * C iy ip * M iq iy * P ip ip - 54 * C ip ip * C ip iq * C iy iq * M iq iy *
    P iq ip - 72 * C ip ip * C ip iy * C iq ip * M ip ip * P iy iq - 18 * C ip ip * C ip iy *
    C iq ip * M ip iq * P iy ip - 18 * C ip ip * C ip iy * C iy iq * M ip ip * P iq ip - 144 *
    C ip ip * C iq ip * C iq iq * M ip iy * P iy iq - 54 * C ip ip * C iq ip * C iq iy * M ip iq *
    P iy iq - 72 * C ip ip * C iq ip * C iy ip * M ip iy * P ip iq - 18 * C ip ip * C iq ip *
    C iy iq * M ip iy * P ip ip - 54 * C ip ip * C iq ip * C iy iq * M ip iy * P iq iq - 18 *
    C ip ip * C iq iq * C iq iy * M ip iq * P iy ip - 18 * C ip ip * C iq iq * C iy iq * M ip iy *
    P iq ip - 18 * C ip ip * C iq iy * C iy ip * M ip iq * P ip ip - 18 * C ip ip * C iq iy *
    C iy iq * M ip iq * P iq ip - 8 * C ip ip * M ip ip * M ip iq * P iq iy * P iy ip - 72 *
    C ip ip * M ip ip * M iq iy * P ip iq * P iy ip - 9 * C ip ip * M ip iq * M iq ip * P ip iy *
    P iy ip - 10 * C ip ip * M ip iq * M iq iq * P iq iy * P iy ip - 54 * C ip ip * M ip iq *
    M iq iy * P iq iq * P iy ip - 72 * C ip ip * M ip iy * M iq ip * P ip ip * P iy iq - 54 *
    C ip ip * M ip iy * M iq iq * P iq ip * P iy iq - 9 * C ip ip * M ip iy * M iy ip * P ip iq *
    P iq ip - 8 * C ip ip * M ip iy * M iy iq * P ip ip * P iq ip - 10 * C ip ip * M ip iy *
    M iy iq * P iq ip * P iq iq - 108 * C ip iq * C ip iy * C iq ip * M ip ip * P iy ip - 144 *
    C ip iq * C iq ip * C iq iq * M ip iy * P iy ip - 36 * C ip iq * C iq ip * C iq iy * M ip iq *
    P iy ip - 108 * C ip iq * C iq ip * C iy ip * M ip iy * P ip ip - 36 * C ip iq * C iq ip *
    C iy iq * M ip iy * P iq ip - 144 * C ip iq * C iq ip ^ 2 * M ip iy * P iy iq - 54 * C ip iq *
    M ip ip * M ip iy * P iq ip * P iy ip - 144 * C ip iq * M ip ip * M iq iy * P ip ip * P iy ip -
    72 * C ip iq * M ip ip * M iq iy * P iq ip * P iy iq - 126 * C ip iq * M ip iq * M iq iy *
    P iq ip * P iy ip - 216 * C ip iq * M ip iy * M iq ip * P ip ip * P iy ip - 54 * C ip iq *
    M ip iy * M iq iq * P iq ip * P iy ip - 144 * C ip iq * M iq ip * M iq iy * P iq iq * P iy iq -
    72 * C ip iq * M iq iq * M iq iy * P ip ip * P iy ip - 36 * C ip iq * M iq iq * M iq iy *
    P iq iq * P iy ip - 144 * C ip iq ^ 2 * C iq ip * M iq iy * P iy ip - 30 * C ip iy * M ip ip *
    M ip iq * P iq ip * P iy ip - 144 * C ip iy * M ip ip * M iq ip * P iq iq * P iy iq - 108 *
    C ip iy * M ip ip ^ 2 * P ip ip * P iy ip - 72 * C ip iy * M ip ip ^ 2 * P iq ip * P iy iq -
    54 * C ip iy * M ip iq * M iq ip * P ip ip * P iy ip - 144 * C iq ip * M ip ip * M ip iy *
    P ip ip * P iy iq - 144 * C iq ip * M ip ip * M ip iy * P ip iq * P iy ip - 54 * C iq ip *
    M ip iq * M ip iy * P ip ip * P iy ip - 126 * C iq ip * M ip iq * M ip iy * P iq ip * P iy iq -
    54 * C iq ip * M ip iq * M ip iy * P iq iq * P iy ip - 72 * C iq ip * M ip iq * M iq iy *
    P ip ip * P iy iq - 36 * C iq ip * M ip iy * M iq iq * P iq iq * P iy iq - 72 * C iq iq *
    M ip ip * M ip iy * P iq ip * P iy iq - 18 * C iq iq * M ip iq * M ip iy * P iq ip * P iy ip -
    72 * C iq iq * M ip iq * M iq iy * P ip ip * P iy ip - 72 * C iq iq * M ip iy * M iq ip *
    P iq iq * P iy iq - 72 * C iq iy * M ip ip * M ip iq * P ip ip * P iy ip - 36 * C iq iy *
    M ip ip * M ip iq * P iq ip * P iy iq - 54 * C iq iy * M ip iq * M iq ip * P iq iq * P iy iq -
    36 * C iq iy * M ip iq * M iq iq * P ip ip * P iy ip - 18 * C iq iy * M ip iq ^ 2 * P iq ip *
    P iy ip - 108 * C iy ip * M ip ip * M ip iy * P ip ip ^ 2 - 54 * C iy ip * M ip ip * M ip iy *
    P ip iq * P iq ip - 30 * C iy ip * M ip iq * M ip iy * P ip ip * P iq ip - 72 * C iy ip *
    M ip iq * M iq iy * P ip ip ^ 2 - 144 * C iy ip * M ip iy * M iq ip * P ip iq * P iq iq - 72 *
    C iy iq * M ip ip * M ip iy * P ip ip * P iq ip - 36 * C iy iq * M ip ip * M ip iy * P iq ip *
    P iq iq - 18 * C iy iq * M ip iq * M ip iy * P iq ip ^ 2 - 36 * C iy iq * M ip iq * M iq iy *
    P ip ip * P iq ip - 54 * C iy iq * M ip iy * M iq ip * P iq iq ^ 2) / 576 + ci ν ^ 3 *
    rs ν l 5 * (12 * C ip iq * M ip ip * M ip iy * P iq ip * P iy ip + 12 * C ip iq * M ip ip *
    M iq iy * P ip ip * P iy ip + 6 * C ip iq * M ip ip * M iq iy * P iq ip * P iy iq + 6 *
    C ip iq * M ip iq * M iq iy * P iq ip * P iy ip + 24 * C ip iq * M ip iy * M iq ip * P ip ip *
    P iy ip + 12 * C ip iq * M ip iy * M iq ip * P iq ip * P iy iq + 12 * C ip iq * M iq iq *
    M iq iy * P ip ip * P iy ip + 6 * C ip iq * M iq iq * M iq iy * P iq ip * P iy iq + 12 *
    C ip iy * M ip ip ^ 2 * P ip ip * P iy ip + 6 * C ip iy * M ip ip ^ 2 * P iq ip * P iy iq + 6 *
    C ip iy * M ip iq * M iq ip * P ip ip * P iy ip + 3 * C ip iy * M ip iq * M iq ip * P iq ip *
    P iy iq + 12 * C iq ip * M ip ip * M ip iy * P ip ip * P iy iq + 24 * C iq ip * M ip ip *
    M ip iy * P ip iq * P iy ip + 12 * C iq ip * M ip ip * M ip iy * P iq iq * P iy iq + 12 *
    C iq ip * M ip iq * M ip iy * P ip ip * P iy ip + 6 * C iq ip * M ip iq * M ip iy * P iq ip *
    P iy iq + 6 * C iq ip * M ip iq * M iq iy * P ip ip * P iy iq + 12 * C iq ip * M ip iq *
    M iq iy * P ip iq * P iy ip + 6 * C iq ip * M ip iq * M iq iy * P iq iq * P iy iq + 6 *
    C iq iq * M ip ip * M ip iy * P iq ip * P iy iq + 6 * C iq iq * M ip iq * M iq iy * P ip ip *
    P iy ip + 6 * C iq iq * M ip iq * M iq iy * P iq ip * P iy iq + 8 * C iq iy * M ip ip *
    M ip iq * P ip ip * P iy ip + 4 * C iq iy * M ip ip * M ip iq * P iq ip * P iy iq + 4 *
    C iq iy * M ip iq * M iq iq * P ip ip * P iy ip + 2 * C iq iy * M ip iq * M iq iq * P iq ip *
    P iy iq + 12 * C iy ip * M ip ip * M ip iy * P ip ip ^ 2 + 6 * C iy ip * M ip ip * M ip iy *
    P ip iq * P iq ip + 6 * C iy ip * M ip iq * M iq iy * P ip ip ^ 2 + 3 * C iy ip * M ip iq *
    M iq iy * P ip iq * P iq ip + 8 * C iy iq * M ip ip * M ip iy * P ip ip * P iq ip + 4 *
    C iy iq * M ip ip * M ip iy * P iq ip * P iq iq + 4 * C iy iq * M ip iq * M iq iy * P ip ip *
    P iq ip + 2 * C iy iq * M ip iq * M iq iy * P iq ip * P iq iq - 6 * C ip ip * M ip ip *
    M ip iy * P iq ip * P iy iq - 6 * C ip ip * M ip iq * M iq iy * P ip ip * P iy ip - 6 *
    C ip ip * M ip iq * M iq iy * P iq ip * P iy iq) / 192 + ci ν ^ 4 * (108 * C ip ip * C ip iq *
    C iq ip * M ip ip * P ip ip + 504 * C ip ip * C ip iq * C iq ip * M ip iq * P iq ip + 180 *
    C ip ip * C ip iq * C iq ip * M iq iq * P ip ip + 108 * C ip ip * C ip iq * C iq ip * M iq iq *
    P iq iq + 252 * C ip ip * C ip iq * C iq iq * M ip ip * P iq ip + 288 * C ip ip * C ip iq *
    C iq iq * M iq ip * P iq iq + 432 * C ip ip * C ip iq ^ 2 * C iq ip ^ 2 + 252 * C ip ip *
    C iq ip * C iq iq * M ip iq * P ip ip + 88 * C ip ip * M ip ip * M ip iq * P iq ip * P iq iq +
    126 * C ip ip * M ip ip ^ 2 * P ip iq * P iq ip + 126 * C ip ip * M ip iq * M iq ip *
    P iq iq ^ 2 + 88 * C ip ip * M ip iq * M iq iq * P ip ip * P iq ip + 27 * C ip ip *
    M ip iq ^ 2 * P iq ip ^ 2 + 432 * C ip ip ^ 2 * C ip iq * C iq ip * C iq iq + 126 *
    C ip ip ^ 2 * C ip iq * M iq iq * P iq ip + 144 * C ip ip ^ 2 * C iq ip * M ip ip * P ip iq +
    126 * C ip ip ^ 2 * C iq ip * M ip iq * P iq iq + 27 * C ip ip ^ 2 * C iq iq * M ip iq *
    P iq ip + 252 * C ip iq * C iq ip * C iq iq * M ip ip * P iq iq + 576 * C ip iq * C iq ip *
    C iq iq * M iq ip * P ip iq + 144 * C ip iq * C iq ip * C iq iq ^ 3 + 144 * C ip iq *
    C iq ip ^ 2 * M ip iq * P ip ip + 216 * C ip iq * C iq ip ^ 2 * M iq iq * P ip iq + 126 *
    C ip iq * C iq iq ^ 2 * M iq iq * P iq ip + 132 * C ip iq * M ip ip * M ip iq * P iq ip ^ 2 +
    216 * C ip iq * M ip ip * M iq ip * P ip ip * P iq iq + 24 * C ip iq * M ip ip * M iq iq *
    P ip ip * P iq ip + 120 * C ip iq * M ip ip * M iq iq * P iq ip * P iq iq + 60 * C ip iq *
    M ip ip ^ 2 * P ip ip * P iq ip + 336 * C ip iq * M ip iq * M iq ip * P iq ip * P iq iq + 216 *
    C ip iq * M iq ip * M iq iq * P ip ip * P iq iq + 360 * C ip iq * M iq ip * M iq iq * P ip iq *
    P iq ip + 108 * C ip iq * M iq ip * M iq iq * P iq iq ^ 2 + 504 * C ip iq ^ 2 * C iq ip *
    M iq ip * P iq iq + 108 * C ip iq ^ 2 * C iq iq * M iq ip * P iq ip + 144 * C iq ip *
    C iq iq ^ 2 * M ip ip * P ip iq + 126 * C iq ip * C iq iq ^ 2 * M ip iq * P iq iq + 24 *
    C iq ip * M ip ip * M ip iq * P ip ip ^ 2 + 132 * C iq ip * M ip ip * M ip iq * P iq iq ^ 2 +
    576 * C iq ip * M ip ip * M iq ip * P ip iq ^ 2 + 324 * C iq ip * M ip ip ^ 2 * P ip iq *
    P iq iq + 36 * C iq ip * M ip iq * M iq ip * P ip iq * P iq iq + 48 * C iq ip * M ip iq *
    M iq iq * P ip ip ^ 2 + 84 * C iq ip * M ip iq * M iq iq * P ip iq * P iq ip + 132 * C iq ip *
    M ip iq ^ 2 * P ip ip * P iq ip + 288 * C iq ip * M iq iq ^ 2 * P ip ip * P ip iq + 108 *
    C iq ip ^ 2 * C iq iq * M ip iq * P ip iq + 88 * C iq iq * M ip ip * M ip iq * P ip ip *
    P iq ip + 108 * C iq iq * M ip ip * M iq iq * P ip iq * P iq ip + 108 * C iq iq * M ip iq *
    M iq ip * P ip ip * P iq iq + 36 * C iq iq * M ip iq * M iq ip * P ip iq * P iq ip + 88 *
    C iq iq * M ip iq * M iq iq * P iq ip * P iq iq + 9 * C iq iq ^ 3 * M ip iq * P iq ip - 432 *
    C ip ip * C ip iq * C iq ip * C iq iq ^ 2 - 252 * C ip ip * C ip iq * C iq ip * M ip ip *
    P iq iq - 576 * C ip ip * C ip iq * C iq ip * M iq ip * P ip iq - 252 * C ip ip * C ip iq *
    C iq iq * M iq iq * P iq ip - 108 * C ip ip * C ip iq ^ 2 * M iq ip * P iq ip - 288 * C ip ip *
    C iq ip * C iq iq * M ip ip * P ip iq - 252 * C ip ip * C iq ip * C iq iq * M ip iq * P iq iq -
    108 * C ip ip * C iq ip ^ 2 * M ip iq * P ip iq - 27 * C ip ip * C iq iq ^ 2 * M ip iq *
    P iq ip - 88 * C ip ip * M ip ip * M ip iq * P ip ip * P iq ip - 108 * C ip ip * M ip ip *
    M iq iq * P ip iq * P iq ip - 108 * C ip ip * M ip iq * M iq ip * P ip ip * P iq iq - 36 *
    C ip ip * M ip iq * M iq ip * P ip iq * P iq ip - 88 * C ip ip * M ip iq * M iq iq * P iq ip *
    P iq iq - 126 * C ip ip ^ 2 * C ip iq * M ip ip * P iq ip - 144 * C ip ip ^ 2 * C ip iq *
    M iq ip * P iq iq - 126 * C ip ip ^ 2 * C iq ip * M ip iq * P ip ip - 144 * C ip ip ^ 3 *
    C ip iq * C iq ip - 9 * C ip ip ^ 3 * M ip iq * P iq ip - 108 * C ip iq * C iq ip * C iq iq *
    M ip ip * P ip ip - 504 * C ip iq * C iq ip * C iq iq * M ip iq * P iq ip - 180 * C ip iq *
    C iq ip * C iq iq * M iq iq * P ip ip - 108 * C ip iq * C iq ip * C iq iq * M iq iq * P iq iq -
    504 * C ip iq * C iq ip ^ 2 * M ip ip * P ip iq - 126 * C ip iq * C iq iq ^ 2 * M ip ip *
    P iq ip - 144 * C ip iq * C iq iq ^ 2 * M iq ip * P iq iq - 36 * C ip iq * M ip ip * M iq ip *
    P ip iq * P iq ip - 324 * C ip iq * M ip ip * M iq ip * P iq iq ^ 2 - 132 * C ip iq *
    M ip ip ^ 2 * P iq ip * P iq iq - 84 * C ip iq * M ip iq * M iq ip * P ip ip * P iq ip - 132 *
    C ip iq * M ip iq * M iq iq * P iq ip ^ 2 - 288 * C ip iq * M iq ip * M iq iq * P ip ip ^ 2 -
    576 * C ip iq * M iq ip ^ 2 * P ip iq * P iq iq - 48 * C ip iq * M iq iq ^ 2 * P ip ip *
    P iq ip - 24 * C ip iq * M iq iq ^ 2 * P iq ip * P iq iq - 216 * C ip iq ^ 2 * C iq ip *
    M iq ip * P ip ip - 144 * C ip iq ^ 2 * C iq ip * M iq iq * P iq ip - 432 * C ip iq ^ 2 *
    C iq ip ^ 2 * C iq iq - 126 * C iq ip * C iq iq ^ 2 * M ip iq * P ip ip - 120 * C iq ip *
    M ip ip * M ip iq * P ip ip * P iq iq - 336 * C iq ip * M ip ip * M ip iq * P ip iq * P iq ip -
    216 * C iq ip * M ip ip * M iq iq * P ip ip * P ip iq - 216 * C iq ip * M ip ip * M iq iq *
    P ip iq * P iq iq - 108 * C iq ip * M ip ip ^ 2 * P ip ip * P ip iq - 360 * C iq ip * M ip iq *
    M iq ip * P ip ip * P ip iq - 24 * C iq ip * M ip iq * M iq iq * P ip ip * P iq iq - 60 *
    C iq ip * M ip iq * M iq iq * P iq iq ^ 2 - 132 * C iq ip * M ip iq ^ 2 * P iq ip * P iq iq -
    88 * C iq iq * M ip ip * M ip iq * P iq ip * P iq iq - 126 * C iq iq * M ip ip ^ 2 * P ip iq *
    P iq ip - 126 * C iq iq * M ip iq * M iq ip * P iq iq ^ 2 - 88 * C iq iq * M ip iq * M iq iq *
    P ip ip * P iq ip - 27 * C iq iq * M ip iq ^ 2 * P iq ip ^ 2) / 2304 + rs ν l (-1) * rs ν l 1 *
    rs ν l 3 ^ 2 * (C iy iy * M ip iy * M iy ip * P iy iy ^ 2 + C iy iy * M iy iy ^ 2 * P ip iy *
    P iy ip - C ip ip * M ip iy * M iy ip * P iy iy ^ 2 - C ip ip * M iy iy ^ 2 * P ip iy *
    P iy ip - C ip iy * M ip iy * M iy ip * P iy ip * P iy iy - C ip iy * M iy ip * M iy iy *
    P ip iy * P iy ip - C iq iy * M ip iy * M iy ip * P iy iq * P iy iy - C iy ip * M ip iy *
    M iy ip * P ip iy * P iy iy - C iy ip * M ip iy * M iy iy * P ip iy * P iy ip - C iy iq *
    M ip iy * M iq ip * P iy iy ^ 2) + rs ν l (-1) * rs ν l 1 ^ 2 * rs ν l 3 * (C ip iy * M iy ip *
    M iy iy * P iy iy ^ 2 + C ip iy * M iy iy ^ 2 * P iy ip * P iy iy + C iy ip * M ip iy *
    M iy iy * P iy iy ^ 2 + C iy ip * M iy iy ^ 2 * P ip iy * P iy iy + C iy iy * M ip iy *
    M iy ip * P iy iy ^ 2 + C iy iy * M iy iy ^ 2 * P ip iy * P iy ip - C ip ip * M ip iy *
    M iy ip * P iy iy ^ 2 - C ip ip * M iy iy ^ 2 * P ip iy * P iy ip - C ip iy * M ip iy *
    M iy ip * P iy ip * P iy iy - C ip iy * M iy ip * M iy iy * P ip iy * P iy ip - C iq iy *
    M ip iy * M iy ip * P iy iq * P iy iy - C iy ip * M ip iy * M iy ip * P ip iy * P iy iy -
    C iy ip * M ip iy * M iy iy * P ip iy * P iy ip - C iy iq * M ip iy * M iq ip * P iy iy ^ 2) +
    rs ν l (-1) * rs ν l 1 ^ 3 * (C ip ip * C ip iy * C iq iy * M iy ip * P iy iq + 2 * C ip ip *
    C ip iy * C iy ip * M iy ip * P ip iy + C ip ip * C ip iy * C iy iq * M iq ip * P iy iy +
    C ip ip * M iq ip * M iy iy * P ip iy * P iy iq + C ip ip ^ 2 * C ip iy * M iy ip * P iy iy +
    C ip ip ^ 2 * C iy ip * M iy iy * P ip iy + C ip iy * C iq iq * C iq iy * M iy ip * P iy iq +
    C ip iy * C iq iq * C iy iq * M iq ip * P iy iy + C ip iy * C iq iy * C iy ip * M iy ip *
    P ip iq + C ip iy * C iq iy * C iy iq * M iq ip * P iy iq + C ip iy * C iy ip * C iy iq *
    M iq ip * P ip iy + 2 * C ip iy * C iy ip * C iy iy * M iy iy * P iy iy + C ip iy *
    C iy iy ^ 2 * M iy ip * P iy iy + C ip iy * M iq ip * M iy ip * P ip iq * P iy iy + C ip iy *
    M iq ip * M iy ip * P ip iy * P iy iq + C iq iq * M iq ip * M iy iy * P ip iy * P iy iq +
    C iy ip * C iy iy ^ 2 * M iy iy * P ip iy + C iy ip * M iq ip * M iy iy * P ip iq * P ip iy -
    2 * C ip ip * C ip iy * C iy ip * M iy iy * P iy iy - 2 * C ip ip * C ip iy * C iy iy *
    M iy ip * P iy iy - 2 * C ip ip * C iy ip * C iy iy * M iy iy * P ip iy - C ip iy * C iq iy *
    C iy ip * M iy iy * P iy iq - 2 * C ip iy * C iq iy * C iy iy * M iy ip * P iy iq - C ip iy *
    C iy ip * C iy iq * M iq iy * P iy iy - 2 * C ip iy * C iy ip * C iy iy * M iy ip * P ip iy -
    2 * C ip iy * C iy ip ^ 2 * M iy iy * P ip iy - 2 * C ip iy * C iy iq * C iy iy * M iq ip *
    P iy iy - 2 * C ip iy * M iq ip * M iy iy * P iy iq * P iy iy - C ip iy * M iq iy * M iy ip *
    P iy iq * P iy iy - 2 * C ip iy ^ 2 * C iy ip * M iy ip * P iy iy - C iy ip * M iq iy *
    M iy iy * P ip iy * P iy iq - 2 * C iy iy * M iq ip * M iy iy * P ip iy * P iy iq) +
    rs ν l (-1) * rs ν l 3 ^ 3 * (2 * C ip ip * M ip iy * M iy ip * P ip iy * P iy ip + C iq iy *
    M ip iy * M iy ip * P ip iq * P iy ip + C iy iq * M ip iy * M iq ip * P ip iy * P iy ip - 2 *
    C iy iy * M ip iy * M iy ip * P ip iy * P iy ip) + rs ν l (-1) ^ 2 * rs ν l 1 * rs ν l 3 *
    (C iy iy * M ip iy * M iy ip * P iy iy ^ 2 + C iy iy * M iy iy ^ 2 * P ip iy * P iy ip -
    C ip ip * M ip iy * M iy ip * P iy iy ^ 2 - C ip ip * M iy iy ^ 2 * P ip iy * P iy ip -
    C ip iy * M ip iy * M iy ip * P iy ip * P iy iy - C ip iy * M iy ip * M iy iy * P ip iy *
    P iy ip - C iy ip * M ip iy * M iy ip * P ip iy * P iy iy - C iy ip * M ip iy * M iy iy *
    P ip iy * P iy ip - C iy iq * M ip iy * M iq ip * P iy iy ^ 2 - C iy iq * M iq iy * M iy iy *
    P ip iy * P iy ip) + rs ν l (-1) ^ 2 * rs ν l 1 ^ 2 * (C ip ip * C ip iy * C iq iy * M iy ip *
    P iy iq + 2 * C ip ip * C ip iy * C iy ip * M iy ip * P ip iy + C ip ip * C ip iy * C iy iq *
    M iq ip * P iy iy + C ip ip * C iy ip * C iy iq * M iq iy * P ip iy + C ip ip * M iq ip *
    M iy iy * P ip iy * P iy iq + C ip ip ^ 2 * C ip iy * M iy ip * P iy iy + C ip ip ^ 2 *
    C iy ip * M iy iy * P ip iy + C ip iy * C iq iq * C iy iq * M iq ip * P iy iy + C ip iy *
    C iq iy * C iy iq * M iq ip * P iy iq + C ip iy * C iy ip * C iy iq * M iq ip * P ip iy +
    C ip iy * C iy ip * C iy iy * M iy iy * P iy iy + C ip iy * C iy iy ^ 2 * M iy ip * P iy iy +
    C ip iy * M iq ip * M iy ip * P ip iq * P iy iy + C ip iy * M iq ip * M iy ip * P ip iy *
    P iy iq + C ip iy * M iy ip * M iy iy * P iy iy ^ 2 + C iq iq * M iq ip * M iy iy * P ip iy *
    P iy iq + C iy ip * C iy iy ^ 2 * M iy iy * P ip iy + C iy ip * M iq ip * M iy iy * P ip iq *
    P ip iy + C iy ip * M iy iy ^ 2 * P ip iy * P iy iy + C iy iq * M iq ip * M iq iy * P ip iy *
    P iy iq + C iy iy * M iy ip * M iy iy * P ip iy * P iy iy - C ip ip * C ip iy * C iy ip *
    M iy iy * P iy iy - 2 * C ip ip * C ip iy * C iy iy * M iy ip * P iy iy - 2 * C ip ip *
    C iy ip * C iy iy * M iy iy * P ip iy - C ip ip * M iy ip * M iy iy * P ip iy * P iy iy -
    C ip iy * C iq iy * C iy iq * M iy ip * P iy iy - C ip iy * C iq iy * C iy iy * M iy ip *
    P iy iq - C ip iy * C iy ip * C iy iq * M iq iy * P iy iy - 2 * C ip iy * C iy ip * C iy iy *
    M iy ip * P ip iy - C ip iy * C iy ip ^ 2 * M iy iy * P ip iy - 2 * C ip iy * C iy iq *
    C iy iy * M iq ip * P iy iy - C ip iy * M iq ip * M iy iy * P iy iq * P iy iy - C ip iy *
    M iy ip ^ 2 * P ip iy * P iy iy - C ip iy ^ 2 * C iy ip * M iy ip * P iy iy - C iq iy *
    M iy ip * M iy iy * P ip iy * P iy iq - C iy ip * C iy iq * C iy iy * M iq iy * P ip iy -
    C iy ip * M iq iy * M iy iy * P ip iy * P iy iq - C iy ip * M iy ip * M iy iy * P ip iy ^ 2 -
    C iy iq * M iq ip * M iy iy * P ip iy * P iy iy - 2 * C iy iy * M iq ip * M iy iy * P ip iy *
    P iy iq) + rs ν l (-1) ^ 2 * rs ν l 3 ^ 2 * (2 * C ip ip * M ip iy * M iy ip * P ip iy *
    P iy ip + C iy iq * M ip iy * M iq ip * P ip iy * P iy ip - 2 * C iy iy * M ip iy * M iy ip *
    P ip iy * P iy ip) + rs ν l (-1) ^ 3 * rs ν l 1 * (2 * C ip ip * C ip iy * C iy ip * M iy ip *
    P ip iy + C ip ip * C ip iy * C iy iq * M iq ip * P iy iy + C ip ip * C iy ip * C iy iq *
    M iq iy * P ip iy + C ip ip * M iq ip * M iy iy * P ip iy * P iy iq + C ip ip ^ 2 * C ip iy *
    M iy ip * P iy iy + C ip ip ^ 2 * C iy ip * M iy iy * P ip iy + C ip iy * C iq iq * C iy iq *
    M iq ip * P iy iy + C ip iy * C iy ip * C iy iq * M iq ip * P ip iy + C ip iy * C iy iy ^ 2 *
    M iy ip * P iy iy + C ip iy * M iq ip * M iy ip * P ip iq * P iy iy + C ip iy * M iq ip *
    M iy ip * P ip iy * P iy iq + C iq iq * C iy ip * C iy iq * M iq iy * P ip iy + C iq iq *
    M iq ip * M iy iy * P ip iy * P iy iq + C iy ip * C iy iy ^ 2 * M iy iy * P ip iy + C iy ip *
    M iq ip * M iy iy * P ip iq * P ip iy + C iy ip * M iq iy * M iy ip * P ip iq * P ip iy +
    C iy iq * M iq ip * M iq iy * P ip iy * P iy iq + 2 * C iy iy * M iy ip * M iy iy * P ip iy *
    P iy iy - 2 * C ip ip * C ip iy * C iy iy * M iy ip * P iy iy - 2 * C ip ip * C iy ip *
    C iy iy * M iy iy * P ip iy - 2 * C ip ip * M iy ip * M iy iy * P ip iy * P iy iy - C ip iy *
    C iq iy * C iy iq * M iy ip * P iy iy - 2 * C ip iy * C iy ip * C iy iy * M iy ip * P ip iy -
    2 * C ip iy * C iy iq * C iy iy * M iq ip * P iy iy - 2 * C ip iy * M iy ip ^ 2 * P ip iy *
    P iy iy - C iq iy * C iy ip * C iy iq * M iy iy * P ip iy - C iq iy * M iy ip * M iy iy *
    P ip iy * P iy iq - 2 * C iy ip * C iy iq * C iy iy * M iq iy * P ip iy - 2 * C iy ip *
    M iy ip * M iy iy * P ip iy ^ 2 - 2 * C iy iq * M iq ip * M iy iy * P ip iy * P iy iy -
    C iy iq * M iq iy * M iy ip * P ip iy * P iy iy - 2 * C iy iy * M iq ip * M iy iy * P ip iy *
    P iy iq) + rs ν l (-1) ^ 3 * rs ν l 3 * (2 * C ip ip * M ip iy * M iy ip * P ip iy * P iy ip +
    C iy iq * M ip iy * M iq ip * P ip iy * P iy ip - 2 * C iy iy * M ip iy * M iy ip * P ip iy *
    P iy ip) + rs ν l (-1) ^ 4 * (2 * C ip ip * C iq iy * C iy iq * M iy ip * P ip iy + 3 *
    C ip ip * C iy iq * C iy iy * M iq ip * P ip iy + 3 * C ip ip * M iy ip ^ 2 * P ip iy ^ 2 + 3 *
    C ip ip ^ 2 * C iy iy * M iy ip * P ip iy + C iq iq * C iq iy * C iy iq * M iy ip * P ip iy +
    3 * C iq iq * C iy iq * C iy iy * M iq ip * P ip iy + 2 * C iq iy * C iy iq ^ 2 * M iq ip *
    P ip iy + C iq iy * M iy ip ^ 2 * P ip iq * P ip iy + 3 * C iy iq * M iq ip * M iy ip *
    P ip iy ^ 2 + 3 * C iy iy * M iq ip * M iy ip * P ip iq * P ip iy + C iy iy ^ 3 * M iy ip *
    P ip iy - C ip ip * C iq iq * C iy iq * M iq ip * P ip iy - 3 * C ip ip * C iy iy ^ 2 *
    M iy ip * P ip iy - 2 * C ip ip * M iq ip * M iy ip * P ip iq * P ip iy - C ip ip ^ 2 *
    C iy iq * M iq ip * P ip iy - C ip ip ^ 3 * M iy ip * P ip iy - C iq iq * M iq ip * M iy ip *
    P ip iq * P ip iy - C iq iq ^ 2 * C iy iq * M iq ip * P ip iy - 3 * C iq iy * C iy iq *
    C iy iy * M iy ip * P ip iy - 3 * C iy iq * C iy iy ^ 2 * M iq ip * P ip iy - C iy iq *
    M iq ip ^ 2 * P ip iq * P ip iy - 3 * C iy iy * M iy ip ^ 2 * P ip iy ^ 2) - rs ν l (-3) *
    rs ν l (-1) * rs ν l 1 ^ 2 * (C ip iy * M iq ip * M iy iq * P iy iy ^ 2 + C ip iy * M iy ip *
    M iy iy * P iq iy * P iy iq) + rs ν l (-3) * rs ν l (-1) ^ 2 * rs ν l 1 * (C ip iy * M iy ip *
    M iy iy * P iy iy ^ 2 + C iy ip * M iy iy ^ 2 * P ip iy * P iy iy - C ip iy * M iq ip *
    M iy iq * P iy iy ^ 2 - C iy ip * M iq iy * M iy iq * P ip iy * P iy iy) + rs ν l (-3) *
    rs ν l (-1) ^ 3 * (C ip ip * M iq ip * M iy iq * P ip iy * P iy iy + C iq iq * M iq ip *
    M iy iq * P ip iy * P iy iy + C iy iq * M iq ip * M iy iq * P ip iy * P iq iy + 2 * C iy iy *
    M iy ip * M iy iy * P ip iy * P iy iy - 2 * C ip ip * M iy ip * M iy iy * P ip iy * P iy iy -
    C iq iy * M iy ip * M iy iq * P ip iy * P iy iy - 2 * C iy iq * M iq ip * M iy iy * P ip iy *
    P iy iy - C iy iq * M iy ip * M iy iy * P ip iy * P iq iy - 2 * C iy iy * M iq ip * M iy iq *
    P ip iy * P iy iy) + rs ν l (-3) * rs ν l 1 ^ 3 * C ip iy * M iq ip * M iy iq * P iq iy *
    P iy iq - rs ν l (-3) ^ 2 * rs ν l (-1) * rs ν l 1 * (C ip iy * M iq ip * M iy iq *
    P iy iy ^ 2 + C iy ip * M iq iy * M iy iq * P ip iy * P iy iy) + rs ν l (-3) ^ 2 *
    rs ν l (-1) ^ 2 * (C ip ip * M iq ip * M iy iq * P ip iy * P iy iy + C iq iq * M iq ip *
    M iy iq * P ip iy * P iy iy + C iy iq * M iq ip * M iy iq * P ip iy * P iq iy + C iy iy *
    M iy ip * M iy iy * P ip iy * P iy iy - C ip ip * M iy ip * M iy iy * P ip iy * P iy iy -
    C iq iy * M iy ip * M iy iq * P ip iy * P iy iy - C iy iq * M iq ip * M iy iy * P ip iy *
    P iy iy - 2 * C iy iy * M iq ip * M iy iq * P ip iy * P iy iy) + rs ν l (-3) ^ 2 *
    rs ν l 1 ^ 2 * C ip iy * M iq ip * M iy iq * P iq iy * P iy iq + rs ν l (-3) ^ 3 * rs ν l (-1) *
    (C ip ip * M iq ip * M iy iq * P ip iy * P iy iy + C iq iq * M iq ip * M iy iq * P ip iy *
    P iy iy - 2 * C iy iy * M iq ip * M iy iq * P ip iy * P iy iy) + rs ν l 1 * rs ν l 3 ^ 2 *
    rs ν l 5 * (C ip iy * M iy iy ^ 2 * P iy ip * P iy iy + C iy ip * M ip iy * M iy iy *
    P iy iy ^ 2) + rs ν l 1 * rs ν l 3 ^ 3 * (2 * C ip ip * C ip iy * C iy ip * M ip iy * P iy ip +
    C ip ip * M ip iy * M iq ip * P iy iq * P iy iy + C ip ip ^ 2 * C ip iy * M iy iy * P iy ip +
    C ip ip ^ 2 * C iy ip * M ip iy * P iy iy + C ip iy * C iy iy ^ 2 * M iy iy * P iy ip +
    C ip iy * M ip iy * M iq ip * P iy ip * P iy iq + C ip iy * M iq ip * M iy iy * P ip iq *
    P iy ip + C iq iq * M ip iy * M iq ip * P iy iq * P iy iy + C iy ip * C iy iy ^ 2 * M ip iy *
    P iy iy + C iy ip * M ip iy * M iq ip * P ip iq * P iy iy + C iy ip * M ip iy * M iq iy *
    P ip iq * P iy ip + 2 * C iy iy * M ip iy * M iy iy * P iy ip * P iy iy - 2 * C ip ip *
    C ip iy * C iy iy * M iy iy * P iy ip - 2 * C ip ip * C iy ip * C iy iy * M ip iy * P iy iy -
    2 * C ip ip * M ip iy * M iy iy * P iy ip * P iy iy - 2 * C ip iy * C iy ip * C iy iy *
    M ip iy * P iy ip - 2 * C ip iy * M ip iy * M iy iy * P iy ip ^ 2 - 2 * C iy ip * M ip iy ^ 2 *
    P iy ip * P iy iy - 2 * C iy iy * M ip iy * M iq ip * P iy iq * P iy iy) + rs ν l 1 ^ 2 *
    rs ν l 3 ^ 2 * (2 * C ip ip * C ip iy * C iy ip * M ip iy * P iy ip + C ip ip * M ip iy *
    M iq ip * P iy iq * P iy iy + C ip ip ^ 2 * C ip iy * M iy iy * P iy ip + C ip ip ^ 2 *
    C iy ip * M ip iy * P iy iy + C ip iy * C iy ip * C iy iy * M iy iy * P iy iy + C ip iy *
    C iy iy ^ 2 * M iy iy * P iy ip + C ip iy * M ip iy * M iq ip * P iy ip * P iy iq + C ip iy *
    M iq ip * M iy iy * P ip iq * P iy ip + C ip iy * M iy iy ^ 2 * P iy ip * P iy iy + C iq iq *
    M ip iy * M iq ip * P iy iq * P iy iy + C iy ip * C iy iy ^ 2 * M ip iy * P iy iy + C iy ip *
    M ip iy * M iq ip * P ip iq * P iy iy + C iy ip * M ip iy * M iy iy * P iy iy ^ 2 + C iy iy *
    M ip iy * M iy iy * P iy ip * P iy iy - C ip ip * C ip iy * C iy ip * M iy iy * P iy iy - 2 *
    C ip ip * C ip iy * C iy iy * M iy iy * P iy ip - 2 * C ip ip * C iy ip * C iy iy * M ip iy *
    P iy iy - C ip ip * M ip iy * M iy iy * P iy ip * P iy iy - 2 * C ip iy * C iy ip * C iy iy *
    M ip iy * P iy ip - C ip iy * C iy ip ^ 2 * M ip iy * P iy iy - C ip iy * M ip iy * M iy iy *
    P iy ip ^ 2 - C ip iy * M iq ip * M iy iy * P iy iq * P iy iy - C ip iy ^ 2 * C iy ip *
    M iy iy * P iy ip - C iy ip * M ip iy * M iq iy * P iy iq * P iy iy - C iy ip * M ip iy ^ 2 *
    P iy ip * P iy iy - 2 * C iy iy * M ip iy * M iq ip * P iy iq * P iy iy) + rs ν l 1 ^ 3 *
    rs ν l 3 * (2 * C ip ip * C ip iy * C iy ip * M ip iy * P iy ip + C ip ip * M ip iy * M iq ip *
    P iy iq * P iy iy + C ip ip ^ 2 * C ip iy * M iy iy * P iy ip + C ip ip ^ 2 * C iy ip *
    M ip iy * P iy iy + 2 * C ip iy * C iy ip * C iy iy * M iy iy * P iy iy + C ip iy *
    C iy iy ^ 2 * M iy iy * P iy ip + C ip iy * M ip iy * M iq ip * P iy ip * P iy iq + C ip iy *
    M iq ip * M iy iy * P ip iq * P iy ip + C iq iq * M ip iy * M iq ip * P iy iq * P iy iy +
    C iy ip * C iy iy ^ 2 * M ip iy * P iy iy + C iy ip * M ip iy * M iq ip * P ip iq * P iy iy -
    2 * C ip ip * C ip iy * C iy ip * M iy iy * P iy iy - 2 * C ip ip * C ip iy * C iy iy *
    M iy iy * P iy ip - 2 * C ip ip * C iy ip * C iy iy * M ip iy * P iy iy - 2 * C ip iy *
    C iy ip * C iy iy * M ip iy * P iy ip - 2 * C ip iy * C iy ip ^ 2 * M ip iy * P iy iy - 2 *
    C ip iy * M iq ip * M iy iy * P iy iq * P iy iy - C ip iy * M iq iy * M iy iy * P iy ip *
    P iy iq - 2 * C ip iy ^ 2 * C iy ip * M iy iy * P iy ip - C iy ip * M ip iy * M iq iy *
    P iy iq * P iy iy - 2 * C iy iy * M ip iy * M iq ip * P iy iq * P iy iy) + rs ν l 1 ^ 4 * (2 *
    C ip ip * C ip iy * C iy ip * M iq iy * P iy iq + 3 * C ip ip * C ip iy * C iy iy * M iq ip *
    P iy iq + 3 * C ip ip * C ip iy ^ 2 * C iy ip ^ 2 + 3 * C ip ip ^ 2 * C ip iy * C iy ip *
    C iy iy + C ip iy * C iq iq * C iy ip * M iq iy * P iy iq + 3 * C ip iy * C iq iq * C iy iy *
    M iq ip * P iy iq + 3 * C ip iy * C iy ip * C iy iy * M iq ip * P ip iq + C ip iy * C iy ip *
    C iy iy ^ 3 + C ip iy * C iy ip ^ 2 * M iq iy * P ip iq + 2 * C ip iy * M iq ip * M iq iy *
    P iy iq ^ 2 + 3 * C ip iy ^ 2 * C iy ip * M iq ip * P iy iq - C ip ip * C ip iy * C iq iq *
    M iq ip * P iy iq - 3 * C ip ip * C ip iy * C iy ip * C iy iy ^ 2 - 2 * C ip ip * C ip iy *
    C iy ip * M iq ip * P ip iq - C ip ip ^ 2 * C ip iy * M iq ip * P iy iq - C ip ip ^ 3 *
    C ip iy * C iy ip - C ip iy * C iq iq * C iy ip * M iq ip * P ip iq - C ip iy * C iq iq ^ 2 *
    M iq ip * P iy iq - 3 * C ip iy * C iy ip * C iy iy * M iq iy * P iy iq - 3 * C ip iy *
    C iy iy ^ 2 * M iq ip * P iy iq - C ip iy * M iq ip ^ 2 * P ip iq * P iy iq - 3 * C ip iy ^ 2 *
    C iy ip ^ 2 * C iy iy) + rs ν l 3 ^ 2 * rs ν l 5 ^ 2 * (C iy iy * M ip iy * M iy iy * P iy ip *
    P iy iy - C ip ip * M ip iy * M iy iy * P iy ip * P iy iy) + rs ν l 3 ^ 3 * rs ν l 5 * (2 *
    C iy iy * M ip iy * M iy iy * P iy ip * P iy iy - 2 * C ip ip * M ip iy * M iy iy * P iy ip *
    P iy iy) + rs ν l 3 ^ 4 * (3 * C ip ip * M ip iy ^ 2 * P iy ip ^ 2 + 3 * C ip ip ^ 2 * C iy iy *
    M ip iy * P iy ip + 3 * C iy iy * M ip iy * M iq ip * P ip iq * P iy ip + C iy iy ^ 3 *
    M ip iy * P iy ip - 3 * C ip ip * C iy iy ^ 2 * M ip iy * P iy ip - 2 * C ip ip * M ip iy *
    M iq ip * P ip iq * P iy ip - C ip ip ^ 3 * M ip iy * P iy ip - C iq iq * M ip iy * M iq ip *
    P ip iq * P iy ip - 3 * C iy iy * M ip iy ^ 2 * P iy ip ^ 2)

variable {D : HData (Fin 1)} {l : ℝ}

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order shift of a real three-state core in closed form.** For harmonic data `D`
with one real stable mode (`D.As = [l]`, `ν = D.ν ≠ 0`) whose modal matrices come from a real
system (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapPQ`): the fifth-order shift
`a₅ = aS D 5` of the harmonic recursion is `closedA5 (D.ν, l, D.C, D.Ap, D.Am)`. -/
@[tmio T, powerlib_foundation] theorem a5_closed_form (hAs : D.As = !![l]) (hν : D.ν ≠ 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapPQ i) (swapPQ j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapPQ i) (swapPQ j)) :
    aS D 5 = closedA5 D.ν l D.C D.Ap D.Am := by
  rw [show aS D 5 = D.lin (cS D 4) 1 (Sum.inl 0) from rfl, (cS_low D).2.2.2.2.2.2.2.2.2.2.2]
  simp only [HData.lin, Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c4_p1 hAs hν hC hP,
    c4_m1 hAs hν hC hP, c4_p3 hAs hν hC hP]
  simp [mulVec3]
  simp only [closedA5]
  ring

end powerlib.ParametricResonance.ThreeStateFifthShift
