import theorem.ParametricResonance.ModalFifthOrder
import theorem.ParametricResonance.ModalSixthHarmonics

/-! # Block cores at sixth order: the coefficients in resolvent form for every stable block

`AllOrdersIdentification.core_all_orders_harmonic` decides a block core
`BlockAveraging.fullN s d ω A_s A B 0 ε` on its fifth-order boundary (`|a₁| = |b₁|`,
`Re a₁ < 0`, `harmK i = 0` for `i < 5`) by the sign of
`harmK 5 = 2 Re(ā₁a₆ − b̄₁b₆) + 2 Re(ā₂a₅ − b̄₂b₅) + 2 Re(ā₃a₄ − b̄₃b₄)`, through the coefficients
`a₆ = (lin c₅)(1)_p`, `b₆ = (lin c₅)(−1)_q` of the harmonic recursion
(`BlockAllOrdersHarmonic.aS D 6`, `bS D 6`). This file states them for every stable block with
the matrix resolvents `R(m) = (jmν − A_s)⁻¹` (`HData.res`), as `ModalFifthOrder` does at fifth
order, and decides the block core at sixth order.

* The fifth-order harmonics (`solveR`, `resC5m3`, `resC5m1`, `resC5p1`, `resC5p3`, `c5_m3`,
  `c5_m1`, `c5_p1`, `c5_p3`): `c₅(m) = solveR ν R m (lin c₄(m) − ∑_{1 ≤ j ≤ 5} (a_j c_{5−j}(m) +
  b_j conj c_{5−j}(−m)))`, `m = −3, −1, 1, 3`, written with the explicit resolvent-form harmonics
  `c₄(m)`, `|m| ≤ 5` (`ModalFifthHarmonicsNeg`, `ModalFifthHarmonicsPos`, `ModalSixthHarmonics`),
  the lower harmonics `resC1…`, `resC2…`, `resC3…` (the right-hand sides of
  `ModalThirdOrder.c1_m1`, …, `ModalFourthOrder.c3_p3`) and `a_j`, `b_j` in resolvent form
  (`ModalThirdOrder.resA2`, …, `ModalFifthOrder.resB5`). Every term is explicit in
  `(ν, R, C, A₊, A₋)`; the last solve and the products are not distributed.
* The coefficients (`resA6`, `resB6`, `coeffs6_resolvent_form`): `a₆ = (C c₅(1) + A₊ c₅(−1) +
  A₋ c₅(3))_p` and `b₆ = (C c₅(−1) + A₊ c₅(−3) + A₋ c₅(1))_q`.
* The sixth-order quantity (`resSixthK`, `sixthK_resolvent_form`, `core_sixth_resolvent_form`):
  `harmK D 5 = resSixthK D.ν D.res 1 D.C D.Ap D.Am`, and for the block core with the resolvents of
  `A_s` and the modal matrices `ModalThirdOrder.coreC s d B`, `coreP A`, `coreP Ā`. The argument
  `Γ` (`= 1` here) is the conjugation in stable coordinates (`cjS`, `cjS_one`); it becomes `W V̄`
  in an eigenbasis or Jordan basis `A_s = V (…) W` (`ModalSixthModes`).
* The verdict (`resolvent_sixth_order`): for every stable block with `ρ(e^{TA_s}) < 1`, on the
  first-order boundary with `BlockCoreClosedForm.blockMixed = 0`, `ModalThirdOrder.resThirdK = 0`,
  `ModalFourthOrder.resFourthK = 0` and `ModalFifthOrder.resFifthK = 0`, `resSixthK > 0` gives
  every Floquet multiplier inside the unit circle and `resSixthK < 0` Floquet instability, for all
  small `ε > 0`.
* The size of the effect (`resolvent_sixth_kappa`, `resolvent_sixth_multiplier`): on the same
  boundary `κⱼ = 0` for `j < 5`, `κ₅ = T resSixthK/(2(shiftRe B − s))`, and the critical
  multiplier is `−1 − (T resSixthK/(2(shiftRe B − s))) ε⁶ + O(ε⁷)` (`T = 2π/ω`).
* Physical coordinates (`physical_resolvent_sixth_order`): for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`
  with `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `A = Q A₁ P`, `B = Q A₀' P` (`s = d = 0`), the
  same sign decides and the critical multiplier is `−1 − (T resSixthK/(2 shiftRe B)) ε⁶ + O(ε⁷)`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with real harmonic data; any
  real `A_s` and any `ν` (Lean's matrix inverse, as in `ModalThirdOrder`); the verdicts for
  `ω > 0`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, and all sufficiently small `ε > 0`; physical systems with
  real modal coordinates `P Q = Q P = 1` on any finite state space `X`.
* `a₆`, `b₆` as expanded sums of path words, for real data (`conj R(m) = R(−m)`):
  `ModalSixthExpanded.resA6_expanded`, `resB6_expanded` (37423 and 34562 monomials in groups
  `ModalSixthExpandedA1` … `ModalSixthExpandedB8`, 28568 and 26197 once like terms of different
  groups are combined; the conjugated lower harmonics in `ModalSixthConjugates`). Not covered:
  `c₅` as expanded sums (about 10⁴ monomials for each `c₅(m)`), and orders beyond six. The modal
  and Jordan forms (diagonal or Jordan resolvents, `Γ = W V̄`) are in `ModalSixthModes`; the mode
  sums of every path word and of `solveR` are in `ModalWordSums`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the sixth order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ModalFifthOrder.lean`, Scope);
`BlockAllOrdersHarmonic.cS_succ`, `BlockAllOrdersHarmonic.cS_low`,
`AllOrdersIdentification.core_all_orders_harmonic`, `AllOrdersIdentification.frameKappa_harmonic`,
`AllOrdersIdentification.core_critical_multiplier_harmonic`,
`AllOrdersIdentification.physical_all_orders_harmonic`, `ModalFifthOrder.coeffs5_resolvent_form`,
`ModalFifthOrder.core_fifth_resolvent_form`, `ModalSixthHarmonics.c4_m5`,
`ModalSixthHarmonics.c4_p5` (`theorem/ParametricResonance/BlockAllOrdersHarmonic.lean`,
`theorem/ParametricResonance/AllOrdersIdentification.lean`,
`theorem/ParametricResonance/ModalFifthOrder.lean`,
`theorem/ParametricResonance/ModalSixthHarmonics.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `solveR` — the harmonic solve in terms of `ν` and the resolvents (definition).
* `cjS`, `cjS_one` — the conjugation in stable coordinates `Γ`; `Γ = 1` gives `cj`.
* `resC1m1`, `resC1p1`, `resC1p3`, `resC2m3`, `resC2m1`, `resC2p1`, `resC2p3`, `resC3m3`,
  `resC3m1`, `resC3p1`, `resC3p3` — the lower harmonics as functions of `(ν, R, C, A₊, A₋)`.
* `resC5m3`, `resC5m1`, `resC5p1`, `resC5p3`, `c5_m3`, `c5_m1`, `c5_p1`, `c5_p3` — the
  fifth-order harmonics in resolvent form.
* `resA6`, `resB6`, `coeffs6_resolvent_form` — the sixth-order coefficients in resolvent form.
* `resSixthK`, `sixthK_resolvent_form`, `core_sixth_resolvent_form` — the sixth-order quantity.
* `resolvent_sixth_order` — the verdict.
* `resolvent_sixth_kappa`, `resolvent_sixth_multiplier` — the critical exponent and multiplier.
* `physical_resolvent_sixth_order` — the verdict and the multiplier in physical coordinates.

Corrections.
None: an extension (the sixth order of `ModalFifthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthOrder

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm
open BlockFourthOrderClosedForm (c4)
open BlockAllOrdersHarmonic (aS bS cS rhsS cS_succ cS_zero cS_low)
open AllOrdersIdentification (harmK harmK_low harmK_eq)
open ModalThirdOrder
open ModalFourthOrder
open ModalFifthHarmonicsNeg (resC4m3 resC4m1 c4_m3 c4_m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3 c4_p1 c4_p3)
open ModalSixthHarmonics (resC4m5 resC4p5 c4_m5 c4_p5)
open ModalFifthOrder (resA5 resB5 resFifthK coeffs5_resolvent_form core_fifth_resolvent_form)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The fifth-order harmonics in resolvent form -/

/-- **The harmonic solve in terms of `ν` and the resolvents**: `HData.solve` with `(D.ν, D.res)`
replaced by `(ν, R)`: `p = v_p/(j(m − 1)ν)`, `q = v_q/(j(m + 1)ν)`, `y = R(m) v_y`. -/
def solveR (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (ν : ℂ)),
    v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (ν : ℂ))] (R m *ᵥ fun y => v (Sum.inr y))

/-- **The conjugation of a harmonic coefficient in stable coordinates `Γ`**: the critical part of
`ModalThirdOrder`'s `cj` (`p ↦ conj q`, `q ↦ conj p`) and the stable part `Γ conj y`. With
`Γ = 1` it is `cj` (`cjS_one`); after the change of stable coordinates `y = V y'` (`W V = 1`) the
conjugation `cj` reads `cjS (W V̄)` (`ModalSixthModes.res_stab6`). -/
def cjS (Γ : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim (fun a => star (v (Sum.inl a.rev))) (Γ *ᵥ fun y => star (v (Sum.inr y)))

/-- `cjS 1` is the conjugation `cj` of the harmonic recursion. -/
@[tmio T, powerlib_foundation] theorem cjS_one (v : Fin 2 ⊕ Y → ℂ) : cjS 1 v = cj v := by
  funext i; rcases i with a | y
  · rfl
  · simp only [cjS, Sum.elim_inr, Matrix.one_mulVec]; rfl

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The first-order harmonic `c₁(-1)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c1_m1`). -/
def resC1m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-(M ip ip * ci ν / 2), 0] (R (-1) *ᵥ colS M 0)

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The first-order harmonic `c₁(1)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c1_p1`). -/
def resC1p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0, C iq ip * ci ν / 2] (R 1 *ᵥ (colS C 0))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The first-order harmonic `c₁(3)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c1_p3`). -/
def resC1p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![P ip ip * ci ν / 2, P iq ip * ci ν / 4] (R 3 *ᵥ (colS P 0))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The second-order harmonic `c₂(-3)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c2_m3`). -/
def resC2m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-(path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4) + M ip ip ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16,
      -(path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2) - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 +
      M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4] (R (-3) *ᵥ (-(M ip ip * ci ν / 2) • (colS M 0) +
      M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)) - (M iq ip) • (R (-3) *ᵥ (colS M 1))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The second-order harmonic `c₂(-1)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c2_m1`). -/
def resC2m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-(path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2) - path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4,
      0] (R (-1) *ᵥ (-(M ip ip * ci ν / 2) • (colS C 0) +
      C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)) + (C iq ip * ci ν / 2) • (colS M 1) +
      M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)) - (C ip ip) • (R (-1) *ᵥ (colS M 0)) - (M iq ip) •
      (R (-1) *ᵥ (colS C 1))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The second-order harmonic `c₂(1)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c2_p1`). -/
def resC2p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0, path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - C ip ip * C iq ip *
      ci ν ^ (2 : ℕ) / 4 - M ip ip * P iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * P iq iq *
      ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq * ci ν ^ (2 : ℕ) / 4 + M iq ip * P ip ip *
      ci ν ^ (2 : ℕ) / 4 + M iq iq * P iq ip * ci ν ^ (2 : ℕ) / 8] (R 1 *ᵥ ((C iq ip *
      ci ν / 2) • (colS C 1) + C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)) - (M ip ip * ci ν / 2) •
      (colS P 0) + P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)) + (P ip ip * ci ν / 2) • (colS M 0) +
      (P iq ip * ci ν / 4) • (colS M 1) + M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)) - (C ip ip) •
      (R 1 *ᵥ (colS C 0)) - (M iq ip) • (R 1 *ᵥ (colS P 1))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The second-order harmonic `c₂(3)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalThirdOrder.c2_p3`). -/
def resC2p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + path1 R 3 (rowS C 0) (colS P 0) *
      ci ν / 2 + C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8,
      path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 + path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
      C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 +
      C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
      ci ν ^ (2 : ℕ) / 16] (R 3 *ᵥ ((P ip ip * ci ν / 2) • (colS C 0) + (P iq ip * ci ν / 4) •
      (colS C 1) + C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)) + (C iq ip * ci ν / 2) • (colS P 1) +
      P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)) - (C ip ip) • (R 3 *ᵥ (colS P 0))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The third-order harmonic `c₃(-3)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalFourthOrder.c3_m3`). -/
def resC3m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν / 4 -
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν / 4 -
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν / 4 + C ip ip *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + C ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 64 + C ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq *
      M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq *
      M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 64,
      -path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν / 2 - C ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + C ip iq * M iq ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 4 - C iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 16 - C iq ip *
      M iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      C iq iq * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 - M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
      M iq iq * ci ν ^ (3 : ℕ) / 8 + 7 * C iq ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 -
      C iq iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 8] (R (-3) *ᵥ ((-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 -
      C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4) • (colS M 0) + (M ip ip ^ (2 : ℕ) *
      ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip *
      ci ν ^ (2 : ℕ) / 16) • (colS C 0) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
      M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4) •
      (colS C 1) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
      (R (-3) *ᵥ (colS M 0)) + (-path1 R (-1) (rowS C 1) (colS M 0) -
      path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
      ci ν / 2) • (R (-3) *ᵥ (colS M 1)) + (M ip iq * M iq ip * ci ν / 4) •
      (R (-3) *ᵥ (colS C 0)) + (M iq ip * M iq iq * ci ν / 2) • (R (-3) *ᵥ (colS C 1)) +
      (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (-M ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
      (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))) + (-C ip ip) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C ip ip) •
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) +
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The third-order harmonic `c₃(-1)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalFourthOrder.c3_m1`). -/
def resC3m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν / 2 -
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 -
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 -
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν / 2 + C ip ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + C ip ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip * M ip ip ^ (2 : ℕ) *
      ci ν ^ (3 : ℕ) / 16 - P ip ip * path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      P ip ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 + M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip *
      M iq iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      C iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 4 + P ip iq *
      M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 + P iq ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 16,
      0] (R (-1) *ᵥ ((path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 +
      path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq *
      ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
      ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip *
      ci ν ^ (2 : ℕ) / 4) • (colS M 1) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
      (colS P 0) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip * M iq ip *
      ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4) • (colS P 1) +
      (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq *
      ci ν ^ (2 : ℕ) / 4) • (colS C 0) + (-path1 R 1 (rowS C 0) (colS C 0) -
      path1 R 3 (rowS M 0) (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip *
      ci ν / 2 - P iq ip * M ip iq * ci ν / 4) • (R (-1) *ᵥ (colS M 0)) + (-C ip ip * C iq ip *
      ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (colS M 1)) + (M ip iq * M iq ip *
      ci ν / 4) • (R (-1) *ᵥ (colS P 0)) + (M iq ip * M iq iq * ci ν / 2) •
      (R (-1) *ᵥ (colS P 1)) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
      (R (-1) *ᵥ (colS C 0)) + (-path1 R (-1) (rowS C 1) (colS M 0) -
      path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
      ci ν / 2) • (R (-1) *ᵥ (colS C 1)) + (P ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C iq ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (-M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (C iq ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) •
      (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
      (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))) + (-M iq ip) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C ip ip) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-M iq ip) •
      (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C ip ip) •
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The third-order harmonic `c₃(1)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalFourthOrder.c3_p1`). -/
def resC3p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0, path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν / 2 +
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν / 2 +
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν / 2 + C ip ip ^ (2 : ℕ) *
      C iq ip * ci ν ^ (3 : ℕ) / 8 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν / 2 - C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip iq *
      C iq ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 -
      C iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
      path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 + M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip * C iq iq *
      ci ν ^ (3 : ℕ) / 4 - C ip ip * P ip ip * M iq ip * ci ν ^ (3 : ℕ) / 8 + C ip ip * P iq ip *
      M ip ip * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 +
      C ip ip * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq ip * M iq ip *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 + C iq ip *
      P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 - 3 * C iq ip * P iq ip * M ip iq *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      P iq iq * M iq iq * ci ν ^ (3 : ℕ) / 16 + C iq iq * P ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq ip * M ip ip * ci ν ^ (3 : ℕ) / 8 + 3 * C iq iq *
      P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8] (R 1 *ᵥ ((path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
      path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 +
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (colS M 0) + (path1 R 3 (rowS C 1) (colS P 0) *
      ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip *
      ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (colS M 1) +
      (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq *
      ci ν ^ (2 : ℕ) / 4) • (colS P 0) + (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 +
      path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq *
      ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
      ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip *
      ci ν ^ (2 : ℕ) / 4) • (colS C 1) + (-C ip ip * P ip ip * ci ν / 2) • (R 1 *ᵥ (colS M 0)) +
      (-C ip ip * P iq ip * ci ν / 4) • (R 1 *ᵥ (colS M 1)) + (C ip ip * M ip ip * ci ν / 2 +
      C ip iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (colS P 0)) +
      (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) + C iq ip *
      M ip ip * ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (R 1 *ᵥ (colS P 1)) +
      (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
      path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
      ci ν / 4) • (R 1 *ᵥ (colS C 0)) + (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip *
      ci ν / 2) • (R 1 *ᵥ (colS C 1)) + (C iq ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (P ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) + (P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) + (C iq ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (P ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq ip * ci ν / 4) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C iq ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
      (R 1 *ᵥ (R 1 *ᵥ (colS P 1))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) •
      (R 1 *ᵥ (R 1 *ᵥ (colS C 0))) + (-C ip ip) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip) •
      (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip) •
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) +
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))))

set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- The third-order harmonic `c₃(3)` in resolvent form, as a function of `(ν, R, C, P, M)` (the
right-hand side of `ModalFourthOrder.c3_p3`). -/
def resC3p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 - C ip ip *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - C ip ip * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 + C ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip ip ^ (2 : ℕ) * M ip ip *
      ci ν ^ (3 : ℕ) / 16 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      P ip ip * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
      path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 - M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq *
      C iq ip * P ip ip * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * P iq iq *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 32 + C iq ip *
      C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 -
      P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 48 - 3 * P ip iq * P iq ip * M ip ip *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - P ip iq *
      P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 4 + P iq ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 48,
      path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν / 4 +
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν / 4 +
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν / 4 +
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν / 4 +
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν / 4 +
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν / 4 + C ip ip ^ (2 : ℕ) *
      P iq ip * ci ν ^ (3 : ℕ) / 64 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 16 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      C ip ip * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - C ip ip *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 + C iq ip ^ (2 : ℕ) * P ip iq *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
      C iq ip * path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq ^ (2 : ℕ) * P iq ip *
      ci ν ^ (3 : ℕ) / 64 + C iq iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 +
      C iq iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P ip ip ^ (2 : ℕ) *
      M iq ip * ci ν ^ (3 : ℕ) / 32 + P ip ip * path1 R 3 (rowS C 1) (colS C 0) *
      ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
      P ip ip * path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip ^ (2 : ℕ) *
      M ip iq * ci ν ^ (3 : ℕ) / 64 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      ci ν ^ (2 : ℕ) / 16 + P iq ip * path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 -
      P iq ip * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - 3 * P iq iq ^ (2 : ℕ) * M iq ip *
      ci ν ^ (3 : ℕ) / 32 + P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
      P iq iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 + M iq iq * path1 R 3 (rowS P 1) (colS P 0) *
      ci ν ^ (2 : ℕ) / 24 - C ip ip * C iq ip * P ip ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip *
      C iq ip * P iq iq * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq iq * P iq ip *
      ci ν ^ (3 : ℕ) / 32 + C iq ip * C iq iq * P ip ip * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip *
      C iq iq * P iq iq * ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 16 + P ip iq *
      P iq ip * M iq ip * ci ν ^ (3 : ℕ) / 32 - P iq ip * P iq iq * M ip ip *
      ci ν ^ (3 : ℕ) / 16 + P iq ip * P iq iq * M iq iq *
      ci ν ^ (3 : ℕ) / 24] (R 3 *ᵥ ((P ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) •
      (colS M 0) + (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 + P ip ip * P iq ip *
      ci ν ^ (2 : ℕ) / 12 + P iq ip * P iq iq * ci ν ^ (2 : ℕ) / 24) • (colS M 1) +
      (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 +
      C iq ip * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      M ip ip * ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip *
      ci ν ^ (2 : ℕ) / 4) • (colS P 1) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
      path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 +
      C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4) • (colS C 0) + (path1 R 3 (rowS C 1) (colS P 0) *
      ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip *
      ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq *
      ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (colS C 1) +
      (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
      path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
      ci ν / 4) • (R 3 *ᵥ (colS P 0)) + (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip *
      ci ν / 2) • (R 3 *ᵥ (colS P 1)) + (-C ip ip * P ip ip * ci ν / 2) • (R 3 *ᵥ (colS C 0)) +
      (-C ip ip * P iq ip * ci ν / 4) • (R 3 *ᵥ (colS C 1)) + (P ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))) + (P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))) + (P ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq ip * ci ν / 4) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C iq ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (C iq ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (P ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) + (P iq ip * ci ν / 4) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) •
      (R 3 *ᵥ (R 3 *ᵥ (colS P 0))) + (-M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-M iq ip) •
      (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip) •
      (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) +
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))))

/-- **The fifth-order harmonic `c₅(-3)` in resolvent form**: `solveR ν R (-3)` of the right-hand
side `lin c₄(-3) − ∑_{1 ≤ j ≤ 5} (a_j c_{5−j}(-3) + b_j conj c_{5−j}(3))` of the harmonic recursion,
with the harmonics `c₄` of `ModalFifthHarmonicsNeg`, `ModalFifthHarmonicsPos`,
`ModalSixthHarmonics`, the lower harmonics `resC1…`, `resC2…`, `resC3…` and the coefficients `a_j`,
`b_j` in resolvent form; the conjugations of `c₁ … c₄` are `cjS Γ` (`Γ = 1`: `cj`). -/
def resC5m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  solveR ν R (-3) (C *ᵥ resC4m3 ν R C P M + P *ᵥ resC4m5 ν R C P M + M *ᵥ resC4m1 ν R C P M -
      (C ip ip • resC4m3 ν R C P M + M iq ip • cjS Γ (resC4p3 ν R C P M) + (resA2 ν R C P M •
      resC3m3 ν R C P M + resB2 ν R C P M • cjS Γ (resC3p3 ν R C P M)) + (resA3 ν R C P M •
      resC2m3 ν R C P M + resB3 ν R C P M • cjS Γ (resC2p3 ν R C P M)) + (resA4 ν R C P M • 0 +
      resB4 ν R C P M • cjS Γ (resC1p3 ν R C P M)) + (resA5 ν R C P M • c0 (-3) + resB5 ν R C P M •
      cj (c0 3))))

/-- **The fifth-order harmonic `c₅(-1)` in resolvent form**: `solveR ν R (-1)` of the right-hand
side `lin c₄(-1) − ∑_{1 ≤ j ≤ 5} (a_j c_{5−j}(-1) + b_j conj c_{5−j}(1))` of the harmonic recursion,
with the harmonics `c₄` of `ModalFifthHarmonicsNeg`, `ModalFifthHarmonicsPos`,
`ModalSixthHarmonics`, the lower harmonics `resC1…`, `resC2…`, `resC3…` and the coefficients `a_j`,
`b_j` in resolvent form; the conjugations of `c₁ … c₄` are `cjS Γ` (`Γ = 1`: `cj`). -/
def resC5m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  solveR ν R (-1) (C *ᵥ resC4m1 ν R C P M + P *ᵥ resC4m3 ν R C P M + M *ᵥ resC4p1 ν R C P M -
      (C ip ip • resC4m1 ν R C P M + M iq ip • cjS Γ (resC4p1 ν R C P M) + (resA2 ν R C P M •
      resC3m1 ν R C P M + resB2 ν R C P M • cjS Γ (resC3p1 ν R C P M)) + (resA3 ν R C P M •
      resC2m1 ν R C P M + resB3 ν R C P M • cjS Γ (resC2p1 ν R C P M)) + (resA4 ν R C P M •
      resC1m1 ν R C P M + resB4 ν R C P M • cjS Γ (resC1p1 ν R C P M)) + (resA5 ν R C P M •
      c0 (-1) + resB5 ν R C P M • cj (c0 1))))

/-- **The fifth-order harmonic `c₅(1)` in resolvent form**: `solveR ν R 1` of the right-hand side
`lin c₄(1) − ∑_{1 ≤ j ≤ 5} (a_j c_{5−j}(1) + b_j conj c_{5−j}(-1))` of the harmonic recursion, with
the harmonics `c₄` of `ModalFifthHarmonicsNeg`, `ModalFifthHarmonicsPos`, `ModalSixthHarmonics`, the
lower harmonics `resC1…`, `resC2…`, `resC3…` and the coefficients `a_j`, `b_j` in resolvent form;
the conjugations of `c₁ … c₄` are `cjS Γ` (`Γ = 1`: `cj`). -/
def resC5p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  solveR ν R 1 (C *ᵥ resC4p1 ν R C P M + P *ᵥ resC4m1 ν R C P M + M *ᵥ resC4p3 ν R C P M -
      (C ip ip • resC4p1 ν R C P M + M iq ip • cjS Γ (resC4m1 ν R C P M) + (resA2 ν R C P M •
      resC3p1 ν R C P M + resB2 ν R C P M • cjS Γ (resC3m1 ν R C P M)) + (resA3 ν R C P M •
      resC2p1 ν R C P M + resB3 ν R C P M • cjS Γ (resC2m1 ν R C P M)) + (resA4 ν R C P M •
      resC1p1 ν R C P M + resB4 ν R C P M • cjS Γ (resC1m1 ν R C P M)) + (resA5 ν R C P M • c0 1 +
      resB5 ν R C P M • cj (c0 (-1)))))

/-- **The fifth-order harmonic `c₅(3)` in resolvent form**: `solveR ν R 3` of the right-hand side
`lin c₄(3) − ∑_{1 ≤ j ≤ 5} (a_j c_{5−j}(3) + b_j conj c_{5−j}(-3))` of the harmonic recursion, with
the harmonics `c₄` of `ModalFifthHarmonicsNeg`, `ModalFifthHarmonicsPos`, `ModalSixthHarmonics`, the
lower harmonics `resC1…`, `resC2…`, `resC3…` and the coefficients `a_j`, `b_j` in resolvent form;
the conjugations of `c₁ … c₄` are `cjS Γ` (`Γ = 1`: `cj`). -/
def resC5p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  solveR ν R 3 (C *ᵥ resC4p3 ν R C P M + P *ᵥ resC4p1 ν R C P M + M *ᵥ resC4p5 ν R C P M -
      (C ip ip • resC4p3 ν R C P M + M iq ip • cjS Γ (resC4m3 ν R C P M) + (resA2 ν R C P M •
      resC3p3 ν R C P M + resB2 ν R C P M • cjS Γ (resC3m3 ν R C P M)) + (resA3 ν R C P M •
      resC2p3 ν R C P M + resB3 ν R C P M • cjS Γ (resC2m3 ν R C P M)) + (resA4 ν R C P M •
      resC1p3 ν R C P M + resB4 ν R C P M • cj (0)) + (resA5 ν R C P M • c0 3 + resB5 ν R C P M •
      cj (c0 (-3)))))

variable (D : HData Y)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order harmonic `c₅(-3)` in resolvent form, for every stable block** (real harmonic
data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c5_m3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cS D 5 (-3) = resC5m3 D.ν D.res 1 D.C D.Ap D.Am := by
  obtain ⟨e1, e2, e3, f1, f2, f3, f4, g1, g2, g3, g4, e4⟩ := cS_low D
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨h4, h4'⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨h5, h5'⟩ := coeffs5_resolvent_form D hC hP
  have z0 : aS D 0 = 0 := rfl
  have z0' : bS D 0 = 0 := rfl
  rw [show (5 : ℕ) = 4 + 1 from rfl, cS_succ, rhsS]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, z0, z0', zero_smul, add_zero,
    zero_add, Nat.reduceAdd, Nat.reduceSub, HData.lin, Int.reduceSub, Int.reduceAdd,
    Int.reduceNeg, neg_neg]
  rw [cS_zero, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h1', h2, h2', h3, h3', h4, h4',
    h5, h5', c4_m5 D hC hP, c4_m3 D hC hP, c4_m1 D hC hP, c4_p3 D hC hP, c3_m3 D hC hP,
        c3_p3 D hC hP, c2_m3 D hP, c2_p3 D, HData.c1_eq_zero D (m := (-3)) ⟨by decide, by decide,
        by decide⟩, c1_p3 D]
  rw [resC5m3]
  simp only [cjS_one]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order harmonic `c₅(-1)` in resolvent form, for every stable block** (real harmonic
data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c5_m1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cS D 5 (-1) = resC5m1 D.ν D.res 1 D.C D.Ap D.Am := by
  obtain ⟨e1, e2, e3, f1, f2, f3, f4, g1, g2, g3, g4, e4⟩ := cS_low D
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨h4, h4'⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨h5, h5'⟩ := coeffs5_resolvent_form D hC hP
  have z0 : aS D 0 = 0 := rfl
  have z0' : bS D 0 = 0 := rfl
  rw [show (5 : ℕ) = 4 + 1 from rfl, cS_succ, rhsS]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, z0, z0', zero_smul, add_zero,
    zero_add, Nat.reduceAdd, Nat.reduceSub, HData.lin, Int.reduceSub, Int.reduceAdd,
    Int.reduceNeg, neg_neg]
  rw [cS_zero, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h1', h2, h2', h3, h3', h4, h4',
    h5, h5', c4_m3 D hC hP, c4_m1 D hC hP, c4_p1 D hC hP, c3_m1 D hC hP, c3_p1 D hC hP,
        c2_m1 D hC, c2_p1 D hP, c1_m1 D, c1_p1 D]
  rw [resC5m1]
  simp only [cjS_one]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order harmonic `c₅(1)` in resolvent form, for every stable block** (real harmonic
data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c5_p1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cS D 5 1 = resC5p1 D.ν D.res 1 D.C D.Ap D.Am := by
  obtain ⟨e1, e2, e3, f1, f2, f3, f4, g1, g2, g3, g4, e4⟩ := cS_low D
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨h4, h4'⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨h5, h5'⟩ := coeffs5_resolvent_form D hC hP
  have z0 : aS D 0 = 0 := rfl
  have z0' : bS D 0 = 0 := rfl
  rw [show (5 : ℕ) = 4 + 1 from rfl, cS_succ, rhsS]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, z0, z0', zero_smul, add_zero,
    zero_add, Nat.reduceAdd, Nat.reduceSub, HData.lin, Int.reduceSub, Int.reduceAdd,
    Int.reduceNeg, neg_neg]
  rw [cS_zero, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h1', h2, h2', h3, h3', h4, h4',
    h5, h5', c4_m1 D hC hP, c4_p1 D hC hP, c4_p3 D hC hP, c3_m1 D hC hP, c3_p1 D hC hP,
        c2_m1 D hC, c2_p1 D hP, c1_m1 D, c1_p1 D]
  rw [resC5p1]
  simp only [cjS_one]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order harmonic `c₅(3)` in resolvent form, for every stable block** (real harmonic
data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c5_p3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cS D 5 3 = resC5p3 D.ν D.res 1 D.C D.Ap D.Am := by
  obtain ⟨e1, e2, e3, f1, f2, f3, f4, g1, g2, g3, g4, e4⟩ := cS_low D
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨h4, h4'⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨h5, h5'⟩ := coeffs5_resolvent_form D hC hP
  have z0 : aS D 0 = 0 := rfl
  have z0' : bS D 0 = 0 := rfl
  rw [show (5 : ℕ) = 4 + 1 from rfl, cS_succ, rhsS]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, z0, z0', zero_smul, add_zero,
    zero_add, Nat.reduceAdd, Nat.reduceSub, HData.lin, Int.reduceSub, Int.reduceAdd,
    Int.reduceNeg, neg_neg]
  rw [cS_zero, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h1', h2, h2', h3, h3', h4, h4',
    h5, h5', c4_m3 D hC hP, c4_p1 D hC hP, c4_p3 D hC hP, c4_p5 D hC hP, c3_m3 D hC hP,
        c3_p3 D hC hP, c2_m3 D hP, c2_p3 D, HData.c1_eq_zero D (m := (-3)) ⟨by decide, by decide,
        by decide⟩, c1_p3 D]
  rw [resC5p3]
  simp only [cjS_one]
  rfl

/-! ## The sixth-order coefficients and quantity in resolvent form -/

/-- **The sixth-order shift `a₆` in resolvent form**: the pair projection
`(C c₅(1) + A₊ c₅(−1) + A₋ c₅(3))_p` of `lin c₅` at `1`, with the fifth-order harmonics
`resC5p1`, `resC5m1`, `resC5p3`; `Γ` is the conjugation in stable coordinates (`cjS`). -/
def resA6 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (C *ᵥ resC5p1 ν R Γ C P M + P *ᵥ resC5m1 ν R Γ C P M + M *ᵥ resC5p3 ν R Γ C P M) ip

/-- **The sixth-order pump `b₆` in resolvent form**: the pair projection
`(C c₅(−1) + A₊ c₅(−3) + A₋ c₅(1))_q` of `lin c₅` at `−1`, with the fifth-order harmonics
`resC5m1`, `resC5m3`, `resC5p1`; `Γ` is the conjugation in stable coordinates (`cjS`). -/
def resB6 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (C *ᵥ resC5m1 ν R Γ C P M + P *ᵥ resC5m3 ν R Γ C P M + M *ᵥ resC5p1 ν R Γ C P M) iq

/-- **The sixth-order harmonic coefficients in resolvent form, for every stable block.** For
harmonic data `D` on `Fin 2 ⊕ Y` (any finite `Y`, any real `A_s`) whose modal matrices come from
a real system (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`): `a₆ = aS D 6`
and `b₆ = bS D 6` are `resA6`, `resB6` of `(ν, R, C, P, M) = (D.ν, D.res, D.C, D.Ap, D.Am)`, with
the matrix resolvents `R(m) = (jmν − A_s)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem coeffs6_resolvent_form
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 6 = resA6 D.ν D.res 1 D.C D.Ap D.Am ∧ bS D 6 = resB6 D.ν D.res 1 D.C D.Ap D.Am := by
  refine ⟨?_, ?_⟩
  · rw [show aS D 6 = D.lin (cS D 5) 1 (Sum.inl 0) from rfl, HData.lin]
    simp only [Int.reduceSub, Int.reduceAdd]
    rw [c5_p1 D hC hP, c5_m1 D hC hP, c5_p3 D hC hP, resA6]
  · rw [show bS D 6 = D.lin (cS D 5) (-1) (Sum.inl 1) from rfl, HData.lin]
    simp only [Int.reduceSub, Int.reduceAdd]
    rw [c5_m1 D hC hP, c5_m3 D hC hP, c5_p1 D hC hP, resB6]

/-- **The sixth-order quantity in resolvent form**:
`2 Re(ā₁a₆ − b̄₁b₆) + 2 Re(ā₂a₅ − b̄₂b₅) + 2 Re(ā₃a₄ − b̄₃b₄)` with `a₁ = C_pp`, `b₁ = M_qp`,
`a₂ … b₃` of `ModalThirdOrder`, `a₄`, `b₄` of `ModalFourthOrder`, `a₅`, `b₅` of `ModalFifthOrder`
and `a₆`, `b₆` of `resA6`, `resB6`; `Γ` is the conjugation in stable coordinates (`cjS`;
`Γ = 1` in the resolvent form). -/
def resSixthK (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℝ :=
  2 * (star (C ip ip) * resA6 ν R Γ C P M - star (M iq ip) * resB6 ν R Γ C P M).re +
    2 * (star (resA2 ν R C P M) * resA5 ν R C P M - star (resB2 ν R C P M) * resB5 ν R C P M).re +
    2 * (star (resA3 ν R C P M) * resA4 ν R C P M - star (resB3 ν R C P M) * resB4 ν R C P M).re

/-- **The sixth-order quantity of the harmonic recursion in resolvent form**:
`AllOrdersIdentification.harmK D 5 = resSixthK D.ν D.res 1 D.C D.Ap D.Am` (hypotheses of
`coeffs6_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem sixthK_resolvent_form
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 5 = resSixthK D.ν D.res 1 D.C D.Ap D.Am := by
  obtain ⟨-, -, -, e1, e2, e3, e4, f1, f2, f3, f4, -⟩ := cS_low D
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨g7, g8⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨g9, g10⟩ := coeffs5_resolvent_form D hC hP
  obtain ⟨g11, g12⟩ := coeffs6_resolvent_form D hC hP
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.reduceAdd]
  rw [e1, e2, e3, e4, f1, f2, f3, f4, g9, g10, g11, g12, g1, g2, g3, g4, g5, g6, g7, g8,
    resSixthK]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **The sixth-order quantity of a block core in resolvent form, for every stable block.** For
`BlockAveraging.fullN s d ω A_s A B 0 ε` (any real `A_s`, any complex `A`, any real `B`) the
quantity `harmK 5` of `AllOrdersIdentification.core_all_orders_harmonic` is `resSixthK` of the
resolvents of `A_s` and the modal matrices `ModalThirdOrder.coreC s d B`, `coreP A`,
`coreP Ā`. -/
@[tmio T, powerlib_foundation] theorem core_sixth_resolvent_form (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 5 =
      resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC s d B) (coreP A) (coreP (A.map star)) := by
  rw [coreData_eq]
  exact sixthK_resolvent_form _ (coreC_star s d B) (coreP_star A)

/-! ## The verdict on the fifth-order boundary -/

/-- The fifth-order boundary of a block core in harmonic form, from its resolvent form:
`Re a₁ < 0` and `harmK D i = 0` for `i < 5`. -/
@[tmio T, powerlib_foundation] private theorem fifth_boundary {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk5 : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ∀ i < 5, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
  obtain ⟨ha, hb'⟩ := first_order_hyps hω As A B hρ hs hb
  obtain ⟨h0, h1, h2, h3⟩ :=
    harmK_low (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))
  refine ⟨ha, fun i hi => ?_⟩
  interval_cases i
  · rw [h0, hb', sub_self]
  · rw [h1]
    have := ThirdOrderIdentification.blockMixed_eq_secondM (s := s) (d := d) hω As A B hρ
    linarith
  · rw [h2, (core_resolvent_form s d ω As A B).2]; exact hk
  · rw [h3, core_fourth_resolvent_form s d ω As A B]; exact hk4
  · rw [core_fifth_resolvent_form s d ω As A B]; exact hk5

/-- **A block core on its fifth-order boundary, decided in resolvent form for every stable
block.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), an
arbitrary complex modulation `ε Re{A e^{jωt}}` and real constant part `εB`, on the first-order
boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0`,
`ModalThirdOrder.resThirdK (ω/2) R (coreC s d B) (coreP A) (coreP Ā) = 0`,
`ModalFourthOrder.resFourthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā) = 0` and
`ModalFifthOrder.resFifthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā) = 0` (`R` the resolvents
of `A_s`): the sign of `resSixthK (ω/2) R 1 (coreC s d B) (coreP A) (coreP Ā)` decides — positive
puts every Floquet multiplier inside the unit circle, negative gives Floquet instability, for all
small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem resolvent_sixth_order {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk5 : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (0 < resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC s d B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC s d B) (coreP A)
          (coreP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  obtain ⟨ha, hK⟩ := fifth_boundary hω As A B hρ hs hb hm hk hk4 hk5
  have h := AllOrdersIdentification.core_all_orders_harmonic hω As A B hρ ha (k := 5)
    (by norm_num) hK
  rwa [core_sixth_resolvent_form s d ω As A B] at h

/-- **The critical exponent of a block core on its fifth-order boundary, in resolvent form.**
Under the hypotheses of `resolvent_sixth_order`, the Taylor coefficients `κⱼ` of the critical
exponent of the frame family `BlockAveraging.Fzc s d ω T A_s A B` (`T = 2π/ω`) vanish for
`j < 5` and `κ₅ = T resSixthK (ω/2) R 1 (coreC s d B) (coreP A) (coreP Ā)/(2(shiftRe B − s))`. -/
@[tmio T, powerlib_foundation] theorem resolvent_sixth_kappa {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk5 : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (∀ j < 5, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
    BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 5 =
      2 * Real.pi / ω * resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC s d B) (coreP A)
        (coreP (A.map star)) / (2 * (shiftRe B - s)) := by
  obtain ⟨ha, hK⟩ := fifth_boundary hω As A B hρ hs hb hm hk hk4 hk5
  have h := AllOrdersIdentification.frameKappa_harmonic hω As A B hρ ha.ne (k := 5)
    (by norm_num) hK
  rw [core_sixth_resolvent_form s d ω As A B,
    (ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ).1, neg_sub] at h
  exact h

/-- **The critical Floquet multiplier of a block core on its fifth-order boundary, in resolvent
form.** Under the hypotheses of `resolvent_sixth_order` there is `K ≥ 0` such that for all small
`ε > 0` the monodromy of `BlockAveraging.fullN s d ω A_s A B 0 ε` has a real eigenvalue
`μ_c = −1 − (T resSixthK (ω/2) R 1 (coreC s d B) (coreP A) (coreP Ā)/(2(shiftRe B − s))) ε⁶` up to
`K ε⁷` (`T = 2π/ω`, `R` the resolvents of `A_s`). -/
@[tmio T, powerlib_foundation] theorem resolvent_sixth_multiplier {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk5 : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
        Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
          0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC s d B)
          (coreP A) (coreP (A.map star)) / (2 * (shiftRe B - s)) * ε ^ 6)| ≤ K * ε ^ 7 := by
  obtain ⟨ha, hK⟩ := fifth_boundary hω As A B hρ hs hb hm hk hk4 hk5
  have h := AllOrdersIdentification.core_critical_multiplier_harmonic hω As A B hρ ha (k := 5)
    (by norm_num) hK
  rw [core_sixth_resolvent_form s d ω As A B,
    (ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ).1, neg_sub] at h
  exact h

/-! ## Physical coordinates -/

section Physical

open Transform (complexSymm)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The sixth-order verdict and critical multiplier in physical coordinates, in resolvent form
for every stable block.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`,
`ρ(e^{TA_s}) < 1`, `T = 2π/ω`), `A = Q A₁ P`, `B = Q A₀' P` (the modal modulation and constant
part), on the first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`
(`g = u A₁₁ r̄`), with `BlockCoreClosedForm.blockMixed 0 0 ω A_s A B = 0` and
`ModalThirdOrder.resThirdK = ModalFourthOrder.resFourthK = ModalFifthOrder.resFifthK = 0` at
`(ω/2, R, coreC 0 0 B, coreP A, coreP Ā)` (`R` the resolvents of `A_s`). Then, for all small
`ε > 0`, for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: `resSixthK > 0` at the same data puts every Floquet
multiplier inside the unit circle, `resSixthK < 0` gives Floquet instability, and there is a real
multiplier `μ_c = −1 − (T resSixthK/(2 shiftRe B)) ε⁶ + O(ε⁷)`. -/
@[tmio T, powerlib_foundation] theorem physical_resolvent_sixth_order {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk5 : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0) :
    (0 < resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC 0 0 B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC 0 0 B) (coreP A)
        (coreP (A.map star)) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resSixthK (ω / 2) (resolvents (ω / 2) As) 1 (coreC 0 0 B)
          (coreP A) (coreP (A.map star)) / (2 * shiftRe B) * ε ^ 6)| ≤ K * ε ^ 7 := by
  have h0 : B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = B := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> simp [slowFlowMatrix]
  obtain ⟨ha, hK⟩ := fifth_boundary (s := 0) (d := 0) hω As A B hρ (by linarith)
    (by rw [zero_sub, zero_sub, neg_sq, neg_sq]; exact hb) hm hk hk4 hk5
  have h5 := core_sixth_resolvent_form 0 0 ω As A B
  have h1 := (ThirdOrderIdentification.first_order_data (s := 0) (d := 0) hω As A B hρ).1
  rw [h0] at ha hK h5 h1
  rw [zero_sub, neg_neg] at h1
  subst hA hB
  have h := AllOrdersIdentification.physical_all_orders_harmonic hω hPQ hQP As hA0 A0' A1 hρ ha
    (k := 5) (by norm_num) hK
  rw [h5, h1] at h
  exact h

end Physical

end powerlib.ParametricResonance.ModalSixthOrder
