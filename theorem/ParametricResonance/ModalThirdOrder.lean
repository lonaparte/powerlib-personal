import theorem.ParametricResonance.ThirdOrderIdentification
import theorem.ParametricResonance.SmoothOrbitStability

/-! # Block cores at third order: the coefficients in closed form for every stable block

`BlockThirdOrderClosedForm.core_third_order_sd` decides a block core
`BlockAveraging.fullN s d ω A_s A B 0 ε` on its degenerate first-order boundary (`|a₁| = |b₁|`,
`Re a₁ < 0`, `secondM = 0`) by the sign of `thirdK = |a₂|² − |b₂|² + 2 Re(ā₁a₃ − b̄₁b₃)`, through
the coefficients `a_k`, `b_k` of the harmonic recursion `BlockThirdOrderClosedForm.HData`;
`ThreeStateThirdOrderGeneral` evaluates them for one real stable mode. This file evaluates them
for every stable block, where the scalar resolvents `(jmν − l)⁻¹` become the matrices
`R(m) = (jmν − A_s)⁻¹` (`HData.res`).

* Resolvent form (`coeffs_resolvent_form`, any finite `Y`, any real `A_s`). For real harmonic
  data (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapS` exchanging `p`, `q`;
  `P = A₊`, `M = A₋`) `a₁ = C_pp`, `b₁ = M_qp`, and `a₂`, `b₂`, `a₃`, `b₃` (`resA2`, `resB2`,
  `resA3`, `resB3`) are polynomials in the critical entries, `(jν)⁻¹` and the paths through the
  stable block between the couplings `rowS X a = X_{a,·}`, `colS X a = X_{·,a}`: `path1`
  (`u R(m) w`), `pathSq` (`u R(m)² w`) and `path2` (`u R(m) K R(n) w`, `K` one of the
  stable–stable blocks `C₂₂`, `P₂₂`, `M₂₂`), at `m, n = ±1, ±3`. For example
  `a₂ = (C_pq C_qp/2 + M_pq P_qp/4)/(jν) + C_p· R(1) C_·p + P_p· R(−1) M_·p + M_p· R(3) P_·p`
  and `b₂ = C_qp (M_qq − M_pp)/(2jν) + C_q· R(−1) M_·p + M_q· R(1) C_·p`. Hence `secondM`,
  `thirdK` (`resSecondM`, `resThirdK`, `secondM_resolvent_form`, `thirdK_resolvent_form`). The
  harmonics `c₁(m)`, `c₂(m)` are `resC1m1`, …, `resC2p3` of `(ν, R, C, A₊, A₋)` (`c1_m1`, …,
  `c2_p3`).
* Jordan and diagonalizable blocks (`coeffs_jordan`, `secondM_thirdK_jordan`, `coeffs_modal`,
  `secondM_thirdK_modal`). The forms are invariant under a change of stable coordinates
  (`stab W V X = diag(1, W) X diag(1, V)`, `res_stab`; vectors `stabV W v = diag(1, W) v`,
  `stabV_mulVec`). If `A_s = V (diag(λ) + N) W` (`W V = 1`)
  with `N` nilpotent (`N^q = 0`) and commuting with `diag(λ)` (e.g. the Jordan form) and no `λᵢ`
  purely imaginary, then `(jmν − A_s)⁻¹ = V (∑_{k<q} N^k diag((jmν − λᵢ)^{−(k+1)})) W`
  (`jordanRes`, `inv_jordan`, `res_jordan`): the Neumann series of `(D − N)⁻¹` terminates, and
  `u R(m) w = ∑_{k<q} ∑ᵢⱼ uᵢ (N^k)ᵢⱼ wⱼ/(jmν − λⱼ)^{k+1}` (`path1_jordanRes`). For
  `A_s = V diag(λ₁ … λ_m) W` (`W V = 1`, complex `λᵢ`, `Re λᵢ ≠ 0`) the resolvents are
  `V diag((jmν − λᵢ)⁻¹) W` (`res_modal`), so in the eigenbasis (rows `X_{a,·} V`, columns
  `W X_{·,a}`, blocks `W X₂₂ V`: `rowS_stab`, `colS_stab`, `toBlocks₂₂_stab`) every path is a
  finite sum over the modes (`modalRes`, `path1_modalRes`, `pathSq_modalRes`, `path2_modalRes`):
  `∑ᵢ uᵢwᵢ/(jmν − λᵢ)`, `∑ᵢ uᵢwᵢ/(jmν − λᵢ)²`, `∑ᵢₖ uᵢKᵢₖwₖ/((jmν − λᵢ)(jnν − λₖ))`.
* Cores (`coreC`, `coreP`, `coreData_eq`, `coreC_star`, `coreP_star`): the modal entries of
  `fullN s d ω A_s A B 0 ε` for every `Y`, `C_pp = ((B₀₀ + B₁₁)/2 − s) + j((B₁₀ − B₀₁)/2 − d)`,
  `C_py = (B_{0y} + jB_{1y})/2`, `C_yp = B_{y0} − jB_{y1}`, `C_yy' = B_{yy'}`,
  `P_py = (A_{0y} + jA_{1y})/4`, `P_yp = (A_{y0} − jA_{y1})/2`, `P_yy' = A_{yy'}/2`, `M = coreP Ā`;
  so `secondM`, `thirdK` of the core are rational in `ω`, `s`, `d`, the entries of `A`, `B` and
  the resolvents (`resolvents`, `core_resolvent_form`), resp. the eigenvalues `λᵢ` and the modal
  entries in the eigenbasis (`core_modal`).
* Verdicts. On the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
  `s > shiftRe B`, with `BlockCoreClosedForm.blockMixed = 0`: the sign of `resThirdK` decides,
  positive Schur stable and negative Floquet unstable for all small `ε > 0`
  (`resolvent_third_order` for every block with `ρ(e^{TA_s}) < 1`; `modal_third_order` for
  `A_s = V diag(λ) W`, `Re λᵢ < 0`, which gives `ρ(e^{TA_s}) < 1`: `spectralRadius_expS_modal`,
  the case `N = 0` of `spectralRadius_expS_jordan` for `A_s = V (diag(λ) + N) W`, whose
  eigenvalues are the `λᵢ` (`eig_jordan`); in physical coordinates
  `physical_modal_third_order`). One order lower
  `blockMixed = 2 resSecondM` (`resolvent_blockMixed`, `modal_blockMixed`), and the first-order
  boundary test is the sign of the modal sum `resSecondM` (`modal_block_boundary`).

Scope.
* Generic mathematics: harmonic data and block cores on `Fin 2 ⊕ Y` (`Y` finite). The resolvent
  identities hold for every real `A_s` and every `ν` (with Lean's matrix inverse; for
  `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, the matrices `jmν − A_s`, `m` odd, are invertible); the modal
  identities for `A_s` diagonalizable over `ℂ` without purely imaginary eigenvalues; the verdicts
  for `ω > 0` and all sufficiently small `ε > 0`.
* `Y = Fin 1` is `ThreeStateThirdOrderGeneral.coeffs_closed_form` (`R(m) = rs ν l m`); two stable
  modes (two real modes, one complex pair in real form) are evaluated in
  `theorem/ParametricResonance/FourStateThirdOrder.lean`.
* Defective stable blocks in Jordan form beyond one resolvent (squares, products and
  three-resolvent words with poles up to the chain lengths, the verdicts at third and fourth
  order): `theorem/ParametricResonance/JordanStableBlock.lean`
  (`JordanStableBlock.jordan_third_order`, `JordanStableBlock.jordan_fourth_order`).
  The fourth order in resolvent form (`a₄`, `b₄`, `fourthK`, the verdict on the fourth-order
  boundary) is `theorem/ParametricResonance/ModalFourthOrder.lean`
  (`ModalFourthOrder.coeffs4_resolvent_form`, `ModalFourthOrder.resolvent_fourth_order`).
  The fifth and sixth orders in resolvent form: `theorem/ParametricResonance/ModalFifthOrder.lean`
  (`ModalFifthOrder.resolvent_fifth_order`), `theorem/ParametricResonance/ModalSixthOrder.lean`
  (`ModalSixthOrder.resolvent_sixth_order`), with their modal and Jordan forms
  (`ModalFifthModes`, `JordanFifthOrder`, `ModalSixthModes`) and the solve at diagonal and Jordan
  resolvents (`ModalWordSums`). Not covered: the coefficients beyond sixth order in resolvent form
  (every order is decided in Picard form by `BlockAllOrders.core_all_orders`).
* Generic mathematics; no model family.

Source: the wave-11 question of this library (the third order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`, Scope);
`BlockThirdOrderClosedForm.HData`, `BlockThirdOrderClosedForm.core_third_order_sd`,
`BlockThirdOrderClosedForm.physical_third_order`, `ThirdOrderIdentification.blockMixed_eq_secondM`,
`ThirdOrderIdentification.first_order_data`, `BlockCoreClosedForm.block_boundary`
(`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`,
`theorem/ParametricResonance/ThirdOrderIdentification.lean`,
`theorem/ParametricResonance/BlockCoreClosedForm.lean`);
`LTI.spectralRadius_exp_lt_one_of_isHurwitz` (`theorem/LTI/Sampling.lean`); normal forms of
linear periodic systems by harmonic balance and the spectral resolution of the resolvent
(Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*; Kato,
*Perturbation Theory for Linear Operators*, Ch. I §5, and §5.3 for the resolvent of a Jordan
block).

Results.
* `ip`, `iq`, `swapS`, `rowS`, `colS`, `path1`, `pathSq`, `path2` — couplings and paths.
* `resC1m1`, `resC1p1`, `resC1p3`, `resC2m3`, `resC2m1`, `resC2p1`, `resC2p3` — the first- and
  second-order harmonics as functions of `(ν, R, C, A₊, A₋)` (definitions).
* `c1_m1`, `c1_p1`, `c1_p3`, `c2_m3`, `c2_m1`, `c2_p1`, `c2_p3`, `c2_p5` — the first- and
  second-order harmonics `c₁(m)`, `c₂(m)` in resolvent form (used for the second-order
  coefficient `W₂` of the critical rows in
  `theorem/ParametricResonance/EffectiveMatrixSecondCoefficient.lean` and for `c₃(m)` in
  `theorem/ParametricResonance/ModalFourthOrder.lean`).
* `elim_ext`, `elim_add`, `elim_sub`, `elim_smul`, `zero_elim`, `mulVec_elim`,
  `mulVec_inl_split`, `cj_elim`, `solve_elim`, `c0_one`, `star_Am`, `star_colS_eq`,
  `star_rowS_eq`, `toBlocks₂₂_map_star`, `star_mulVec_map`, `res_map_star`, `star_res_mulVec`,
  `star_path1`, `r0`, `r1`, `swap_ip`, `swap_iq`, `cj_resC1m1`, `cj_resC1p1`, `cj_resC1p3`,
  `cj_c1_m1`, `cj_c1_p1`, `cj_c1_p3`, `res_conj_modal` — vectors on `Fin 2 ⊕ Y` by parts, their
  conjugates for real harmonic data (`cj_resC1…` for any family `R(m)` with
  `conj R(m) = R(−m)`), the resolvents in the eigenbasis (used by `ModalFourthOrder` and the
  higher orders).
* `resA2`, `resB2`, `resA3`, `resB3`, `resSecondM`, `resThirdK`, `coeffs_resolvent_form`,
  `secondM_resolvent_form`, `thirdK_resolvent_form` — the recursion in resolvent form.
* `stab`, `stab_crit`, `rowS_stab`, `colS_stab`, `toBlocks₂₂_stab`, `mulVec_stab`, `dot_stab`,
  `stabV`, `stabV_eq`, `stabV_add`, `stabV_sub`, `stabV_smul`, `stabV_mulVec`, `res_stab` — the
  change of stable coordinates.
* `jordanRes`, `commute_diagonal_comp`, `inv_jordan`, `res_jordan`, `res_conj_jordan`,
  `coeffs_jordan`, `path1_jordanRes`, `jordanRes_zero_one`, `secondM_thirdK_jordan` — stable
  blocks in Jordan form.
* `modalRes`, `res_modal`, `path1_modalRes`, `pathSq_modalRes`, `path2_modalRes`,
  `coeffs_modal`, `secondM_thirdK_modal` — diagonalizable stable blocks (the case `N = 0`,
  `q = 1`).
* `coreC`, `coreP`, `coreData_eq`, `coreC_star`, `coreP_star`, `resolvents`,
  `core_resolvent_form`, `core_modal`, `eig_jordan`, `spectralRadius_expS_jordan`,
  `spectralRadius_expS_modal` — block cores, contraction of the stable block.
* `resolvent_third_order`, `modal_third_order`, `physical_modal_third_order`,
  `resolvent_blockMixed`, `modal_blockMixed`, `modal_block_boundary`, `first_order_hyps` — the
  verdicts.

Corrections.
* The closed forms need no assumption on the stable block: only its resolvents at
  `m = ±1, ±3` (and their squares and products through `C₂₂`, `P₂₂`, `M₂₂`) enter, never
  `e^{TA_s}`; `ρ(e^{TA_s}) < 1` is used only by the verdicts.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalThirdOrder

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm
open Transform (complexSymm)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Couplings and paths through the stable block -/

/-- The modal index `p`: the amplitude of the critical eigenvector `r = (1, −j)`. -/
abbrev ip : Fin 2 ⊕ Y := Sum.inl 0

/-- The modal index `q`: the amplitude of the conjugate eigenvector `r̄`. -/
abbrev iq : Fin 2 ⊕ Y := Sum.inl 1

/-- Complex conjugation of the modal indices, `p ↔ q`, stable indices fixed (the index map of
`BlockThirdOrderClosedForm.cj`). -/
abbrev swapS : Fin 2 ⊕ Y → Fin 2 ⊕ Y := Sum.map Fin.rev id

/-- The coupling of the critical index `a` (`0 = p`, `1 = q`) to the stable block, the row
`X_{a,y}` of a modal matrix. -/
def rowS (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (a : Fin 2) : Y → ℂ :=
  fun y => X (Sum.inl a) (Sum.inr y)

/-- The coupling of the stable block to the critical index `a`, the column `X_{y,a}`. -/
def colS (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (a : Fin 2) : Y → ℂ :=
  fun y => X (Sum.inr y) (Sum.inl a)

/-- A path from the critical pair through one stable resolvent and back: `u R(m) w`. -/
def path1 (R : ℤ → Matrix Y Y ℂ) (m : ℤ) (u w : Y → ℂ) : ℂ := u ⬝ᵥ (R m *ᵥ w)

/-- A path through the square of one resolvent: `u R(m)² w`. -/
def pathSq (R : ℤ → Matrix Y Y ℂ) (m : ℤ) (u w : Y → ℂ) : ℂ := u ⬝ᵥ (R m *ᵥ (R m *ᵥ w))

/-- A path through two resolvents and a stable–stable block `K`: `u R(m) K R(n) w`. -/
def path2 (R : ℤ → Matrix Y Y ℂ) (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) : ℂ :=
  u ⬝ᵥ (R m *ᵥ (K *ᵥ (R n *ᵥ w)))

/-! ## The coefficients in resolvent form -/

section ResolventForm

/-- **The second-order shift `a₂` in resolvent form**: the pair–pair terms through `(jν)⁻¹` and
the paths through the stable resolvents `R(m)` at the harmonics `m = 1, −1, 3` of `ν`. -/
def resA2 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (C ip iq * C iq ip / 2 + M ip iq * P iq ip / 4) / (I * ν) + path1 R 1 (rowS C 0) (colS C 0) +
    path1 R (-1) (rowS P 0) (colS M 0) + path1 R 3 (rowS M 0) (colS P 0)

/-- **The second-order pump `b₂` in resolvent form** (`P` does not enter). -/
def resB2 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C _P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  C iq ip * (M iq iq - M ip ip) / (2 * I * ν) + path1 R (-1) (rowS C 1) (colS M 0) +
    path1 R 1 (rowS M 1) (colS C 0)

/-- **The third-order shift `a₃` in resolvent form**: the paths through two resolvents and a
stable–stable block (`C₂₂`, `P₂₂`, `M₂₂`), through the square of one resolvent (weighted by
`a₁ = C_pp`, `b₁ = M_qp`), through one resolvent weighted by a pair–pair entry and `(jν)⁻¹`, and
the pair–pair terms through `(jν)⁻²`. -/
def resA3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) +
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) +
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) +
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) +
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) +
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) +
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) -
    C ip ip * (pathSq R 1 (rowS C 0) (colS C 0) + pathSq R (-1) (rowS P 0) (colS M 0) +
      pathSq R 3 (rowS M 0) (colS P 0)) -
    M iq ip * (pathSq R 1 (rowS C 0) (colS P 1) + pathSq R (-1) (rowS P 0) (colS C 1)) +
    (C ip iq * (path1 R 1 (rowS C 1) (colS C 0) + path1 R (-1) (rowS P 1) (colS M 0) +
        path1 R 3 (rowS M 1) (colS P 0)) +
      C iq ip * (path1 R 1 (rowS C 0) (colS C 1) + path1 R (-1) (rowS P 0) (colS M 1) +
        path1 R 3 (rowS M 0) (colS P 1)) +
      P ip ip * (path1 R 1 (rowS C 0) (colS M 0) - path1 R (-1) (rowS C 0) (colS M 0) +
        path1 R 3 (rowS M 0) (colS C 0) - path1 R 1 (rowS M 0) (colS C 0)) +
      M ip ip * (path1 R 3 (rowS C 0) (colS P 0) - path1 R 1 (rowS C 0) (colS P 0) +
        path1 R 1 (rowS P 0) (colS C 0) - path1 R (-1) (rowS P 0) (colS C 0))) / (2 * I * ν) +
    (P iq ip * (path1 R 1 (rowS C 0) (colS M 1) + path1 R 3 (rowS M 0) (colS C 1)) +
      M ip iq * (path1 R 3 (rowS C 1) (colS P 0) + path1 R 1 (rowS P 1) (colS C 0))) /
      (4 * I * ν) +
    (4 * C ip iq * C iq ip * (C iq iq - C ip ip) + M ip iq * P iq ip * (C iq iq - C ip ip) +
      2 * C ip iq * P iq ip * (M iq iq - M ip ip) + 2 * C iq ip * M ip iq * (P iq iq - P ip ip) +
      4 * C iq ip * M ip ip * P ip iq - 4 * C ip iq * M iq ip * P iq iq) / (16 * (I * ν) ^ 2)

/-- **The third-order pump `b₃` in resolvent form** (the paths of `resA3` ending in the
`q`-row). -/
def resB3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) +
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) +
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) +
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) +
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) +
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) -
    C ip ip * (pathSq R (-1) (rowS C 1) (colS M 0) + pathSq R 1 (rowS M 1) (colS C 0)) -
    M iq ip * (pathSq R (-1) (rowS C 1) (colS C 1) + pathSq R (-3) (rowS P 1) (colS M 1) +
      pathSq R 1 (rowS M 1) (colS P 1)) +
    (M iq iq * (path1 R 1 (rowS C 1) (colS C 0) + path1 R (-1) (rowS P 1) (colS M 0) +
        path1 R 3 (rowS M 1) (colS P 0)) +
      C iq ip * (path1 R (-1) (rowS C 1) (colS M 1) + path1 R 1 (rowS M 1) (colS C 1) -
        path1 R (-1) (rowS C 0) (colS M 0) - path1 R 1 (rowS M 0) (colS C 0)) -
      M ip ip * (path1 R (-1) (rowS C 1) (colS C 0) + path1 R (-3) (rowS P 1) (colS M 0) +
        path1 R 1 (rowS M 1) (colS P 0)) +
      P ip ip * path1 R 1 (rowS M 1) (colS M 0) - P iq iq * path1 R (-1) (rowS M 1) (colS M 0)) /
      (2 * I * ν) +
    P iq ip * (path1 R 1 (rowS M 1) (colS M 1) - path1 R (-1) (rowS M 0) (colS M 0)) /
      (4 * I * ν) +
    (4 * C iq ip * M iq iq * (C iq iq - C ip ip) -
      4 * C iq ip * (C ip iq * M iq ip + C iq ip * M ip iq) +
      2 * P iq ip * (M iq iq - M ip ip) ^ 2 - M ip iq * M iq ip * P iq ip +
      4 * M iq ip * (M ip ip * P iq iq + M iq iq * P ip ip - 2 * M iq iq * P iq iq)) /
      (16 * (I * ν) ^ 2)

/-- **The second-order quantity in resolvent form**: `Re(ā₁a₂ − b̄₁b₂)` with `a₁ = C_pp`,
`b₁ = M_qp`. -/
def resSecondM (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℝ :=
  (star (C ip ip) * resA2 ν R C P M - star (M iq ip) * resB2 ν R C P M).re

/-- **The third-order quantity in resolvent form**: `|a₂|² − |b₂|² + 2 Re(ā₁a₃ − b̄₁b₃)`. -/
def resThirdK (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℝ :=
  ‖resA2 ν R C P M‖ ^ 2 - ‖resB2 ν R C P M‖ ^ 2 +
    2 * (star (C ip ip) * resA3 ν R C P M - star (M iq ip) * resB3 ν R C P M).re


/-! ### The first- and second-order harmonics as functions of `(ν, R, C, P, M)` -/

/-- The first-order harmonic `c₁(−1)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c1_m1`). -/
def resC1m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (_C _P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-(M ip ip * ci ν / 2), 0] (R (-1) *ᵥ colS M 0)

/-- The first-order harmonic `c₁(1)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c1_p1`). -/
def resC1p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C _P _M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0, C iq ip * ci ν / 2] (R 1 *ᵥ (colS C 0))

/-- The first-order harmonic `c₁(3)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c1_p3`). -/
def resC1p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (_C P _M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![P ip ip * ci ν / 2, P iq ip * ci ν / 4] (R 3 *ᵥ (colS P 0))

/-- The second-order harmonic `c₂(−3)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c2_m3`). -/
def resC2m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (_C _P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-(path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4) + M ip ip ^ 2 *
      ci ν ^ 2 / 8 - M ip iq * M iq ip * ci ν ^ 2 / 16,
      -(path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2) - M iq ip * M iq iq * ci ν ^ 2 / 4 +
      M ip ip * M iq ip * ci ν ^ 2 / 4] (R (-3) *ᵥ (-(M ip ip * ci ν / 2) • (colS M 0) +
      M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)) - (M iq ip) • (R (-3) *ᵥ (colS M 1))))

/-- The second-order harmonic `c₂(−1)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c2_m1`). -/
def resC2m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C _P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-(path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2) - path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - C ip iq * M iq ip * ci ν ^ 2 / 4 - C iq ip * M ip iq * ci ν ^ 2 / 4,
      0] (R (-1) *ᵥ (-(M ip ip * ci ν / 2) • (colS C 0) +
      C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)) + (C iq ip * ci ν / 2) • (colS M 1) +
      M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)) - (C ip ip) • (R (-1) *ᵥ (colS M 0)) - (M iq ip) •
      (R (-1) *ᵥ (colS C 1))))

/-- The second-order harmonic `c₂(1)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c2_p1`). -/
def resC2p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0, path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - C ip ip * C iq ip *
      ci ν ^ 2 / 4 - M ip ip * P iq ip * ci ν ^ 2 / 4 - M iq ip * P iq iq *
      ci ν ^ 2 / 4 + C iq ip * C iq iq * ci ν ^ 2 / 4 + M iq ip * P ip ip *
      ci ν ^ 2 / 4 + M iq iq * P iq ip * ci ν ^ 2 / 8] (R 1 *ᵥ ((C iq ip *
      ci ν / 2) • (colS C 1) + C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)) - (M ip ip * ci ν / 2) •
      (colS P 0) + P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)) + (P ip ip * ci ν / 2) • (colS M 0) +
      (P iq ip * ci ν / 4) • (colS M 1) + M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)) - (C ip ip) •
      (R 1 *ᵥ (colS C 0)) - (M iq ip) • (R 1 *ᵥ (colS P 1))))

/-- The second-order harmonic `c₂(3)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c2_p3`). -/
def resC2p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P _M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + path1 R 3 (rowS C 0) (colS P 0) *
      ci ν / 2 + C iq ip * P ip iq * ci ν ^ 2 / 4 + C ip iq * P iq ip * ci ν ^ 2 / 8,
      path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 + path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
      C ip ip * P iq ip * ci ν ^ 2 / 16 + C iq ip * P ip ip * ci ν ^ 2 / 8 +
      C iq ip * P iq iq * ci ν ^ 2 / 8 + C iq iq * P iq ip *
      ci ν ^ 2 / 16] (R 3 *ᵥ ((P ip ip * ci ν / 2) • (colS C 0) + (P iq ip * ci ν / 4) •
      (colS C 1) + C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)) + (C iq ip * ci ν / 2) • (colS P 1) +
      P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)) - (C ip ip) • (R 3 *ᵥ (colS P 0))))

end ResolventForm

/-! ## The harmonic recursion in resolvent form -/

section Recursion

omit [Fintype Y] [DecidableEq Y] in
/-- Congruence of vectors on `Fin 2 ⊕ Y` given by their critical and stable parts. -/
@[tmio T, powerlib_foundation] theorem elim_ext {x y x' y' : ℂ} {w w' : Y → ℂ}
    (h1 : x = x') (h2 : y = y') (h3 : w = w') :
    (Sum.elim ![x, y] w : Fin 2 ⊕ Y → ℂ) = Sum.elim ![x', y'] w' := by
  rw [h1, h2, h3]

omit [Fintype Y] [DecidableEq Y] in
/-- Vectors on `Fin 2 ⊕ Y` add part by part. -/
@[tmio T, powerlib_foundation] theorem elim_add (x y x' y' : ℂ) (w w' : Y → ℂ) :
    (Sum.elim ![x, y] w : Fin 2 ⊕ Y → ℂ) + Sum.elim ![x', y'] w' =
      Sum.elim ![x + x', y + y'] (w + w') := by
  funext i; rcases i with k | k
  · fin_cases k <;> rfl
  · rfl

omit [Fintype Y] [DecidableEq Y] in
/-- Vectors on `Fin 2 ⊕ Y` subtract part by part. -/
@[tmio T, powerlib_foundation] theorem elim_sub (x y x' y' : ℂ) (w w' : Y → ℂ) :
    (Sum.elim ![x, y] w : Fin 2 ⊕ Y → ℂ) - Sum.elim ![x', y'] w' =
      Sum.elim ![x - x', y - y'] (w - w') := by
  funext i; rcases i with k | k
  · fin_cases k <;> rfl
  · rfl

omit [Fintype Y] [DecidableEq Y] in
/-- Scalars act on vectors on `Fin 2 ⊕ Y` part by part. -/
@[tmio T, powerlib_foundation] theorem elim_smul (c x y : ℂ) (w : Y → ℂ) :
    c • (Sum.elim ![x, y] w : Fin 2 ⊕ Y → ℂ) = Sum.elim ![c * x, c * y] (c • w) := by
  funext i; rcases i with k | k
  · fin_cases k <;> rfl
  · rfl

omit [Fintype Y] [DecidableEq Y] in
/-- The zero vector on `Fin 2 ⊕ Y` by parts. -/
@[tmio T, powerlib_foundation] theorem zero_elim :
    (0 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
  funext i; rcases i with k | k
  · fin_cases k <;> rfl
  · rfl

omit [DecidableEq Y] in
/-- A modal matrix acting on a vector on `Fin 2 ⊕ Y` by parts: the critical rows through
`rowS`, the stable rows through `colS` and the stable–stable block. -/
@[tmio T, powerlib_foundation] theorem mulVec_elim
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (x y : ℂ) (w : Y → ℂ) :
    X *ᵥ Sum.elim ![x, y] w = Sum.elim ![X ip ip * x + X ip iq * y + rowS X 0 ⬝ᵥ w,
      X iq ip * x + X iq iq * y + rowS X 1 ⬝ᵥ w]
      (x • colS X 0 + y • colS X 1 + X.toBlocks₂₂ *ᵥ w) := by
  funext i; rcases i with k | k
  · fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, rowS]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, colS,
      Matrix.toBlocks₂₂]
    ring

omit [DecidableEq Y] in
/-- A modal matrix acting on any vector, read at a critical row: the critical columns and the
stable row `rowS`. -/
@[tmio T, powerlib_foundation] theorem mulVec_inl_split (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (s : Fin 2 ⊕ Y → ℂ) (a : Fin 2) :
    (X *ᵥ s) (Sum.inl a) = X (Sum.inl a) ip * s ip + X (Sum.inl a) iq * s iq +
      rowS X a ⬝ᵥ fun y => s (Sum.inr y) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, rowS]

omit [Fintype Y] [DecidableEq Y] in
/-- Complex conjugation in modal coordinates by parts: `(p, q, y) ↦ (q̄, p̄, ȳ)`. -/
@[tmio T, powerlib_foundation] theorem cj_elim (x y : ℂ) (w : Y → ℂ) :
    cj (Sum.elim ![x, y] w : Fin 2 ⊕ Y → ℂ) = Sum.elim ![star y, star x] (star w) := by
  funext i; rcases i with k | k
  · fin_cases k <;> rfl
  · rfl

variable (D : HData Y)

/-- The harmonic solve by parts: `p/(j(m − 1)ν)`, `q/(j(m + 1)ν)`, `R(m) y`. -/
@[tmio T, powerlib_foundation] theorem solve_elim (m : ℤ) (x y : ℂ) (w : Y → ℂ) :
    D.solve m (Sum.elim ![x, y] w) = Sum.elim ![x / (I * ((m : ℂ) - 1) * (D.ν : ℂ)),
      y / (I * ((m : ℂ) + 1) * (D.ν : ℂ))] (D.res m *ᵥ w) := rfl

omit [Fintype Y] in
/-- The leading harmonic `c₀(1) = (1, 0, 0)` by parts. -/
@[tmio T, powerlib_foundation] theorem c0_one :
    (c0 1 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![1, 0] 0 := by
  funext i; rcases i with k | k
  · fin_cases k <;> simp [c0]
  · simp [c0]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_ne {m : ℤ} (h : m ≠ 1) :
    (c0 m : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
  rw [← zero_elim]; simp [c0, h]

@[tmio T, powerlib_foundation] private theorem a1_eq : D.a1 = D.C ip ip := by
  simp [HData.a1, HData.lin, c0]

@[tmio T, powerlib_foundation] private theorem b1_eq : D.b1 = D.Am iq ip := by
  simp [HData.b1, HData.lin, c0]

/-- The first-order harmonic `c₁(−1)` in resolvent form: `p = −(A₋)_pp/(2jν)`, `q = 0`,
`y = R(−1) (A₋)_{·p}`. -/
@[tmio T, powerlib_foundation] theorem c1_m1 :
    D.c1 (-1) = resC1m1 D.ν D.res D.C D.Ap D.Am := by
  rw [resC1m1]
  rw [HData.c1, HData.rhs1, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg, c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide), mulVec_elim,
    elim_add, elim_sub, elim_smul, cj_elim, solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · simp
  · congr 1; simp

omit [Fintype Y] [DecidableEq Y] in
/-- The conjugation symmetry of real harmonic data from `A₊` to `A₋`:
`conj (A₋)_ij = (A₊)_{σi σj}` when `conj (A₊)_ij = (A₋)_{σi σj}` (`σ = swapS`), for any pair of
modal matrices. -/
@[tmio T, powerlib_foundation] theorem star_Am {P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) (i j : Fin 2 ⊕ Y) :
    star (M i j) = P (swapS i) (swapS j) := by
  have hs : ∀ k : Fin 2 ⊕ Y, swapS (swapS k) = k := by
    intro k; rcases k with k | k
    · fin_cases k <;> rfl
    · rfl
  have h := hP (swapS i) (swapS j)
  rw [hs, hs] at h
  rw [← h, star_star]

omit [Fintype Y] [DecidableEq Y] in
/-- The conjugate of a coupling column of a real modal matrix pair: `conj X_{·,a} = X'_{·,ā}`. -/
@[tmio T,
    powerlib_foundation] theorem star_colS_eq {X X' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (h : ∀ i j, star (X i j) = X' (swapS i) (swapS j)) (a : Fin 2) :
    star (colS X a) = colS X' (Fin.rev a) := by
  funext y; exact h _ _

omit [Fintype Y] [DecidableEq Y] in
/-- Conjugation of a critical row of the stable couplings, for real harmonic data:
`conj X_{a,·} = X'_{ā,·}`. -/
@[tmio T, powerlib_foundation] theorem star_rowS_eq
    {X X' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (h : ∀ i j, star (X i j) = X' (swapS i) (swapS j)) (a : Fin 2) :
    star (rowS X a) = rowS X' (Fin.rev a) := by
  funext y; exact h _ _

omit [Fintype Y] [DecidableEq Y] in
/-- Conjugation of the stable–stable block, for real harmonic data: `conj X₂₂ = X'₂₂`. -/
@[tmio T, powerlib_foundation] theorem toBlocks₂₂_map_star
    {X X' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (h : ∀ i j, star (X i j) = X' (swapS i) (swapS j)) :
    X.toBlocks₂₂.map star = X'.toBlocks₂₂ := by
  ext i j; exact h _ _

omit [DecidableEq Y] in
/-- Conjugation of a matrix–vector product, entrywise. -/
@[tmio T, powerlib_foundation] theorem star_mulVec_map (M : Matrix Y Y ℂ) (w : Y → ℂ) :
    star (M *ᵥ w) = M.map star *ᵥ star w := by
  funext i; simp [Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm]

@[tmio T, powerlib_foundation] private theorem inv_map_star (S : Matrix Y Y ℂ) :
    S⁻¹.map star = (S.map star)⁻¹ := by
  have h : ∀ T : Matrix Y Y ℂ, T.map star = Tᴴᵀ := fun T => by ext i j; simp
  rw [h, h, Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

/-- The stable resolvents of a real block are conjugate: `conj R(m) = R(−m)` entrywise. -/
@[tmio T, powerlib_foundation] theorem res_map_star (m : ℤ) :
    (D.res m).map star = D.res (-m) := by
  rw [HData.res, inv_map_star, HData.res]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply]
  · simp [Matrix.one_apply, h]

/-- Conjugation of a stable resolvent: `conj (R(m) w) = R(−m) w̄`. -/
@[tmio T, powerlib_foundation] theorem star_res_mulVec (m : ℤ) (w : Y → ℂ) :
    star (D.res m *ᵥ w) = D.res (-m) *ᵥ star w := by
  rw [star_mulVec_map, res_map_star]

omit [DecidableEq Y] in
/-- Conjugation of a path through one stable resolvent, for real harmonic data and any family
of resolvents with `conj R(m) = R(−m)` (`res_map_star`):
`conj (X_{a,·} R(m) Z_{·,b}) = X'_{ā,·} R(−m) Z'_{·,b̄}`. -/
@[tmio T, powerlib_foundation] theorem star_path1 {R : ℤ → Matrix Y Y ℂ}
    (hR : ∀ m, (R m).map star = R (-m)) {X X' Z Z' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (hX : ∀ i j, star (X i j) = X' (swapS i) (swapS j))
    (hZ : ∀ i j, star (Z i j) = Z' (swapS i) (swapS j)) (m : ℤ) (a b : Fin 2) :
    star (path1 R m (rowS X a) (colS Z b)) =
      path1 R (-m) (rowS X' (Fin.rev a)) (colS Z' (Fin.rev b)) := by
  rw [path1, path1, ← star_rowS_eq hX, ← star_colS_eq hZ, ← hR, ← star_mulVec_map]
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply]

/-- The conjugate of the critical index `0` (`p`) is `1` (`q`). -/
@[tmio T, powerlib_foundation] theorem r0 : Fin.rev (0 : Fin 2) = 1 := rfl

/-- The conjugate of the critical index `1` (`q`) is `0` (`p`). -/
@[tmio T, powerlib_foundation] theorem r1 : Fin.rev (1 : Fin 2) = 0 := rfl

omit [Fintype Y] [DecidableEq Y] in
/-- `swapS` exchanges the modal indices: `σ p = q`. -/
@[tmio T, powerlib_foundation] theorem swap_ip : (swapS ip : Fin 2 ⊕ Y) = iq := rfl

omit [Fintype Y] [DecidableEq Y] in
/-- `swapS` exchanges the modal indices: `σ q = p`. -/
@[tmio T, powerlib_foundation] theorem swap_iq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl

/-- The first-order harmonic `c₁(1)` in resolvent form: `p = 0`, `q = C_qp/(2jν)`,
`y = R(1) C_{·p}`. -/
@[tmio T, powerlib_foundation] theorem c1_p1 :
    D.c1 1 = resC1p1 D.ν D.res D.C D.Ap D.Am := by
  rw [resC1p1]
  rw [HData.c1, HData.rhs1, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg, c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide), c0_ne (show (3 : ℤ) ≠ 1 by decide),
    c0_ne (show (5 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide), mulVec_elim,
    elim_add, elim_sub, elim_smul, cj_elim, solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
  · simp [ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · congr 1; simp

/-- The first-order harmonic `c₁(3)` in resolvent form: `p = (A₊)_pp/(2jν)`,
`q = (A₊)_qp/(4jν)`, `y = R(3) (A₊)_{·p}`. -/
@[tmio T, powerlib_foundation] theorem c1_p3 :
    D.c1 3 = resC1p3 D.ν D.res D.C D.Ap D.Am := by
  rw [resC1p3]
  rw [HData.c1, HData.rhs1, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg, c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide), c0_ne (show (3 : ℤ) ≠ 1 by decide),
    c0_ne (show (5 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide), mulVec_elim,
    elim_add, elim_sub, elim_smul, cj_elim, solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · simp [ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · congr 1; simp

omit [DecidableEq Y] in
/-- **The conjugate of `c₁(-1)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC1m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC1m1 ν R C P M) = Sum.elim ![0, P iq iq * ci ν / 2] (R 1 *ᵥ (colS P 1)) := by
  rw [resC1m1, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_zero, star_neg, star_div₀, star_mul', star_ci, star_ofNat, hP, star_Am hP,
      swap_ip, swap_iq]
  · simp only [star_zero, star_neg, star_div₀, star_mul', star_ci, star_ofNat, hP, star_Am hP,
      swap_ip, swap_iq]
    ring
  · rw [star_mulVec_map, hR]; congr 1
    exact star_colS_eq (star_Am hP) _

/-- The conjugate of `c₁(−1)` in resolvent form (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem cj_c1_m1
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c1 (-1)) = Sum.elim ![0, D.Ap iq iq * ci D.ν / 2] (D.res 1 *ᵥ (colS D.Ap 1)) := by
  rw [c1_m1]; exact cj_resC1m1 _ _ _ _ _ (res_map_star D) hP

omit [DecidableEq Y] in
/-- **The conjugate of `c₁(1)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC1p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j)) :
    cj (resC1p1 ν R C P M) = Sum.elim ![-(C ip iq * ci ν / 2), 0] (R (-1) *ᵥ (colS C 1)) := by
  rw [resC1p1, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_zero, star_neg, star_div₀, star_mul', star_ci, star_ofNat, hC, swap_ip,
      swap_iq]
    ring
  · simp only [star_zero, star_neg, star_div₀, star_mul', star_ci, star_ofNat, hC, swap_ip,
      swap_iq]
  · rw [star_mulVec_map, hR]; congr 1; exact star_colS_eq hC _

/-- The conjugate of `c₁(1)` in resolvent form (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem cj_c1_p1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j)) :
    cj (D.c1 1) = Sum.elim ![-(D.C ip iq * ci D.ν / 2), 0] (D.res (-1) *ᵥ (colS D.C 1)) := by
  rw [c1_p1]; exact cj_resC1p1 _ _ _ _ _ (res_map_star D) hC

omit [DecidableEq Y] in
/-- **The conjugate of `c₁(3)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC1p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC1p3 ν R C P M) = Sum.elim ![-(M ip iq * ci ν / 4),
        -(M iq iq * ci ν / 2)] (R (-3) *ᵥ (colS M 1)) := by
  rw [resC1p3, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_zero, star_neg, star_div₀, star_mul', star_ci, star_ofNat, hP, star_Am hP,
      swap_ip, swap_iq]
    ring
  · simp only [star_zero, star_neg, star_div₀, star_mul', star_ci, star_ofNat, hP, star_Am hP,
      swap_ip, swap_iq]
    ring
  · rw [star_mulVec_map, hR]; congr 1
    exact star_colS_eq hP _

/-- The conjugate of `c₁(3)` in resolvent form (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem cj_c1_p3
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c1 3) = Sum.elim ![-(D.Am ip iq * ci D.ν / 4),
        -(D.Am iq iq * ci D.ν / 2)] (D.res (-3) *ᵥ (colS D.Am 1)) := by
  rw [c1_p3]; exact cj_resC1p3 _ _ _ _ _ (res_map_star D) hP

/-- The second-order harmonic `c₂(−3)` in resolvent form (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c2_m3
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c2 (-3) = resC2m3 D.ν D.res D.C D.Ap D.Am := by
  rw [resC2m3]
  have z5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, HData.rhs2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c1_p3 D hP, z5, z3, z5']
  simp only [c1_m1, resC1m1, c1_p1, resC1p1, c1_p3, resC1p3, z5, z3, z5', c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide),
    c0_ne (show (3 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide),
    c0_ne (show (5 : ℤ) ≠ 1 by decide), mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim,
    solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · congr 1
    simp only [Matrix.mulVec_zero, zero_smul, smul_zero, star_zero, star_one, add_zero, zero_add,
      sub_zero, zero_sub, mul_zero, mul_one]

/-- The second-order harmonic `c₂(−1)` in resolvent form (real harmonic data); its `q`
component vanishes. -/
@[tmio T, powerlib_foundation] theorem c2_m1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j)) :
    D.c2 (-1) = resC2m1 D.ν D.res D.C D.Ap D.Am := by
  rw [resC2m1]
  have z5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, HData.rhs2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c1_p1 D hC, z5, z3, z5']
  simp only [c1_m1, resC1m1, c1_p1, resC1p1, c1_p3, resC1p3, z5, z3, z5', c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide),
    c0_ne (show (3 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide),
    c0_ne (show (5 : ℤ) ≠ 1 by decide), mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim,
    solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
  · congr 1
    simp only [Matrix.mulVec_zero, zero_smul, smul_zero, star_zero, star_one, add_zero, zero_add,
      sub_zero, zero_sub, mul_zero, mul_one]
    module

/-- The second-order harmonic `c₂(1)` in resolvent form (real harmonic data); its `p`
component vanishes. -/
@[tmio T, powerlib_foundation] theorem c2_p1
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c2 1 = resC2p1 D.ν D.res D.C D.Ap D.Am := by
  rw [resC2p1]
  have z5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, HData.rhs2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c1_m1 D hP, z5, z3, z5']
  simp only [c1_m1, resC1m1, c1_p1, resC1p1, c1_p3, resC1p3, z5, z3, z5', c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide),
    c0_ne (show (3 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide),
    c0_ne (show (5 : ℤ) ≠ 1 by decide), mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim,
    solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · congr 1
    simp only [Matrix.mulVec_zero, zero_smul, smul_zero, star_zero, star_one, add_zero, zero_add,
      sub_zero, zero_sub, mul_zero, mul_one]
    module

/-- The second-order harmonic `c₂(3)` in resolvent form. -/
@[tmio T, powerlib_foundation] theorem c2_p3 :
    D.c2 3 = resC2p3 D.ν D.res D.C D.Ap D.Am := by
  rw [resC2p3]
  have z5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, HData.rhs2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [z5, z3, z5']
  simp only [c1_m1, resC1m1, c1_p1, resC1p1, c1_p3, resC1p3, z5, z3, z5', c0_one,
    c0_ne (show (-1 : ℤ) ≠ 1 by decide),
    c0_ne (show (3 : ℤ) ≠ 1 by decide), c0_ne (show (-3 : ℤ) ≠ 1 by decide),
    c0_ne (show (5 : ℤ) ≠ 1 by decide), mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim,
    solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · congr 1
    simp only [Matrix.mulVec_zero, zero_smul, smul_zero, star_zero, star_one, add_zero, zero_add,
      sub_zero, zero_sub, mul_zero, mul_one]
    module

/-- The second-order harmonic `c₂(5)` in resolvent form: `c₂(5) = solve 5 (A₊ c₁(3))`. -/
@[tmio T, powerlib_foundation] theorem c2_p5 :
    D.c2 5 = Sum.elim ![(D.Ap ip ip ^ 2 * ci D.ν / 2 + D.Ap ip iq * D.Ap iq ip * ci D.ν / 4 +
        path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0)) * ci D.ν / 4,
        (D.Ap iq ip * D.Ap ip ip * ci D.ν / 2 + D.Ap iq iq * D.Ap iq ip * ci D.ν / 4 +
        path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0)) * ci D.ν / 6] (D.res 5 *ᵥ
        ((D.Ap ip ip * ci D.ν / 2) • (colS D.Ap 0) + (D.Ap iq ip * ci D.ν / 4) • (colS D.Ap 1) +
        D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ (colS D.Ap 0)))) := by
  have z5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z5' : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z7 : D.c1 7 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.c2, HData.rhs2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [c1_p3, resC1p3, z5, z5', z7, c0_ne (show (5 : ℤ) ≠ 1 by decide),
    c0_ne (show (-5 : ℤ) ≠ 1 by decide), mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim,
    solve_elim, a1_eq, b1_eq]
  refine elim_ext ?_ ?_ ?_
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · simp [path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  · congr 1
    simp only [Matrix.mulVec_zero, zero_smul, smul_zero, star_zero, star_one, add_zero, zero_add,
      sub_zero, zero_sub, mul_zero, mul_one]

@[tmio T, powerlib_foundation] private theorem a2_eq : D.a2 = resA2 D.ν D.res D.C D.Ap D.Am := by
  rw [HData.a2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c1_m1, resC1m1, c1_p1, resC1p1, c1_p3,
    resC1p3, mulVec_elim,
    elim_add, Pi.add_apply]
  simp [resA2, path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring

@[tmio T, powerlib_foundation] private theorem b2_eq : D.b2 = resB2 D.ν D.res D.C D.Ap D.Am := by
  have z3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  rw [HData.b2, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c1_m1, resC1m1, c1_p1, resC1p1, z3,
    mulVec_elim,
    elim_add, Pi.add_apply]
  simp [resB2, path1, ci, div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring

set_option maxHeartbeats 1000000 in
@[tmio T, powerlib_foundation] private theorem a3_eq
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.a3 = resA3 D.ν D.res D.C D.Ap D.Am := by
  rw [HData.a3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c2_p1 D hP, resC2p1, c2_m1 D hC, resC2m1,
    c2_p3 D, resC2p3,
    mulVec_elim, elim_add, Pi.add_apply]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add, dotProduct_sub, dotProduct_smul,
    dotProduct_neg, smul_eq_mul, neg_smul]
  simp only [resA3, path1, pathSq, path2, ci]
  ring

set_option maxHeartbeats 1000000 in
@[tmio T, powerlib_foundation] private theorem b3_eq
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.b3 = resB3 D.ν D.res D.C D.Ap D.Am := by
  rw [HData.b3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, c2_m1 D hC, resC2m1, c2_m3 D hP, resC2m3,
    c2_p1 D hP, resC2p1,
    mulVec_elim, elim_add, Pi.add_apply]
  simp only [Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_neg, smul_eq_mul, neg_smul]
  simp only [resB3, path1, pathSq, path2, ci]
  ring

end Recursion

/-! ## The recursion in resolvent form -/

section ResolventTheorems

/-- **The harmonic coefficients of a real block core in resolvent form, for every stable
block.** For harmonic data `D` on `Fin 2 ⊕ Y` (any finite `Y`, any real `A_s`) whose modal
matrices come from a real system (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`,
`σ = swapS`): `a₁ = C_pp`, `b₁ = (A₋)_qp`, and `a₂`, `b₂`, `a₃`, `b₃` are `resA2` … `resB3` of
`(ν, R, C, P, M) = (D.ν, D.res, D.C, D.Ap, D.Am)`, with the matrix resolvents
`R(m) = (jmν − A_s)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem coeffs_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.a1 = D.C ip ip ∧ D.b1 = D.Am iq ip ∧ D.a2 = resA2 D.ν D.res D.C D.Ap D.Am ∧
      D.b2 = resB2 D.ν D.res D.C D.Ap D.Am ∧ D.a3 = resA3 D.ν D.res D.C D.Ap D.Am ∧
      D.b3 = resB3 D.ν D.res D.C D.Ap D.Am :=
  ⟨a1_eq D, b1_eq D, a2_eq D, b2_eq D, a3_eq D hC hP, b3_eq D hC hP⟩

/-- **The second-order quantity in resolvent form**: `secondM D = resSecondM D.ν D.res D.C D.Ap
D.Am` (hypotheses of `coeffs_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem secondM_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    secondM D = resSecondM D.ν D.res D.C D.Ap D.Am := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := coeffs_resolvent_form D hC hP
  rw [secondM, resSecondM, h1, h2, h3, h4]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **The third-order quantity in resolvent form**: `thirdK D = resThirdK D.ν D.res D.C D.Ap
D.Am` (hypotheses of `coeffs_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem thirdK_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    thirdK D = resThirdK D.ν D.res D.C D.Ap D.Am := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coeffs_resolvent_form D hC hP
  rw [thirdK, resThirdK, h1, h2, h3, h4, h5, h6]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

end ResolventTheorems

/-! ## Diagonalizable stable blocks: sums over the modes -/

section Modal

/-- **The change of stable coordinates** `X ↦ diag(1, W) X diag(1, V)` (`W V = 1`): with
`A_s = V diag(λ) W` the modal matrices in the eigenbasis of the stable block. -/
def stab (W V : Matrix Y Y ℂ) (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  fromBlocks 1 0 0 W * X * fromBlocks 1 0 0 V

/-- The stable resolvents in the eigenbasis: `diag((jmν − λᵢ)⁻¹)`. -/
def modalRes (ν : ℝ) (lam : Y → ℂ) (m : ℤ) : Matrix Y Y ℂ :=
  diagonal fun i => (I * (m : ℂ) * (ν : ℂ) - lam i)⁻¹

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem stab_eq (W V : Matrix Y Y ℂ)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stab W V X = fromBlocks X.toBlocks₁₁ (X.toBlocks₁₂ * V) (W * X.toBlocks₂₁)
      (W * X.toBlocks₂₂ * V) := by
  conv_lhs => rw [stab, ← fromBlocks_toBlocks X]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

omit [DecidableEq Y] in
/-- The change of stable coordinates keeps the critical entries. -/
@[tmio T, powerlib_foundation] theorem stab_crit (W V : Matrix Y Y ℂ)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (a b : Fin 2) :
    stab W V X (Sum.inl a) (Sum.inl b) = X (Sum.inl a) (Sum.inl b) := by
  rw [stab_eq]; rfl

omit [DecidableEq Y] in
/-- The couplings into the stable block in its eigenbasis: `X_{a,·} V`. -/
@[tmio T, powerlib_foundation] theorem rowS_stab (W V : Matrix Y Y ℂ)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (a : Fin 2) :
    rowS (stab W V X) a = rowS X a ᵥ* V := by
  rw [stab_eq]; funext y; rfl

omit [DecidableEq Y] in
/-- The couplings out of the stable block in its eigenbasis: `W X_{·,a}`. -/
@[tmio T, powerlib_foundation] theorem colS_stab (W V : Matrix Y Y ℂ)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (a : Fin 2) :
    colS (stab W V X) a = W *ᵥ colS X a := by
  rw [stab_eq]; funext y; rfl

omit [DecidableEq Y] in
/-- The stable–stable block in the eigenbasis: `W X₂₂ V`. -/
@[tmio T, powerlib_foundation] theorem toBlocks₂₂_stab (W V : Matrix Y Y ℂ)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    (stab W V X).toBlocks₂₂ = W * X.toBlocks₂₂ * V := by
  rw [stab_eq]; rfl

/-- A stable–stable matrix in the eigenbasis acting on a vector in the eigenbasis (`V W = 1`):
`(W X V)(W x) = W (X x)`. -/
@[tmio T, powerlib_foundation] theorem mulVec_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (X : Matrix Y Y ℂ) (x : Y → ℂ) : (W * X * V) *ᵥ (W *ᵥ x) = W *ᵥ (X *ᵥ x) := by
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVW, Matrix.mul_one]

/-- A coupling row in the eigenbasis against a vector in the eigenbasis (`V W = 1`):
`(u V) ⬝ (W x) = u ⬝ x`. -/
@[tmio T, powerlib_foundation] theorem dot_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (u x : Y → ℂ) : (u ᵥ* V) ⬝ᵥ (W *ᵥ x) = u ⬝ᵥ x := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]

/-- **A harmonic coefficient in the stable coordinates `y' = W y`**: the critical part of `v` and
the stable part `W v_y`. -/
def stabV (W : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim (fun a => v (Sum.inl a)) (W *ᵥ fun y => v (Sum.inr y))

omit [DecidableEq Y] in
/-- `stabV W v = diag(1, W) v`. -/
@[tmio T, powerlib_foundation] theorem stabV_eq (W : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    stabV W v = fromBlocks 1 0 0 W *ᵥ v := by
  rw [← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec]
  simp [stabV]
  rfl

omit [DecidableEq Y] in
/-- `stabV W` is additive. -/
@[tmio T, powerlib_foundation] theorem stabV_add (W : Matrix Y Y ℂ) (u v : Fin 2 ⊕ Y → ℂ) :
    stabV W (u + v) = stabV W u + stabV W v := by
  rw [stabV_eq, stabV_eq, stabV_eq, Matrix.mulVec_add]

omit [DecidableEq Y] in
/-- `stabV W` commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem stabV_sub (W : Matrix Y Y ℂ) (u v : Fin 2 ⊕ Y → ℂ) :
    stabV W (u - v) = stabV W u - stabV W v := by
  rw [stabV_eq, stabV_eq, stabV_eq, Matrix.mulVec_sub]

omit [DecidableEq Y] in
/-- `stabV W` commutes with scalars. -/
@[tmio T, powerlib_foundation] theorem stabV_smul (W : Matrix Y Y ℂ) (c : ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : stabV W (c • v) = c • stabV W v := by
  rw [stabV_eq, stabV_eq, Matrix.mulVec_smul]

/-- **A modal matrix acting in the new coordinates** (`V W = 1`):
`stabV W (X v) = stab W V X (stabV W v)`. -/
@[tmio T, powerlib_foundation] theorem stabV_mulVec {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    stabV W (X *ᵥ v) = stab W V X *ᵥ stabV W v := by
  have h : fromBlocks 1 0 0 V * fromBlocks 1 0 0 W = (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) := by
    rw [Matrix.fromBlocks_multiply, hVW]; simp
  rw [stabV_eq, stabV_eq, stab, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, h, Matrix.mul_one]

/-- **The coefficients are invariant under a change of stable coordinates**: for `V W = 1`, the
resolvent forms of `(R, C, P, M)` and of `(W R V, stab W V C, stab W V P, stab W V M)` agree. -/
@[tmio T, powerlib_foundation] theorem res_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1) (ν : ℝ)
    (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA2 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resA2 ν R C P M ∧
      resB2 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resB2 ν R C P M ∧
      resA3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resA3 ν R C P M ∧
      resB3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resB3 ν R C P M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [resA2, resB2, resA3, resB3, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
      path1, pathSq, path2, mulVec_stab hVW, dot_stab hVW]

/-- The Jordan resolvents `∑_{k<q} N^k diag((jmν − λᵢ)⁻¹)^{k+1}`. -/
def jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ) (q : ℕ) (m : ℤ) : Matrix Y Y ℂ :=
  ∑ k ∈ Finset.range q, N ^ k * modalRes ν lam m ^ (k + 1)

/-- A matrix commuting with `diag(λ)` commutes with `diag(f ∘ λ)` for every `f`. -/
@[tmio T, powerlib_foundation] theorem commute_diagonal_comp {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam) (f : ℂ → ℂ) :
    N * diagonal (fun i => f (lam i)) = diagonal (fun i => f (lam i)) * N := by
  ext i j
  have h := congrFun (congrFun hc i) j
  simp only [diagonal_mul, mul_diagonal] at h ⊢
  by_cases hN : N i j = 0
  · simp [hN]
  · have : lam i = lam j := by
      have h' : N i j * (lam i - lam j) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hN)
    rw [this, mul_comm]

/-- **The inverse of `D − N`.** If `Dinv D = 1`, `N^q = 0` and `N` commutes with `Dinv`, then
`(∑_{k<q} N^k Dinv^{k+1}) (D − N) = 1`. -/
@[tmio T, powerlib_foundation] theorem inv_jordan {D Dinv N : Matrix Y Y ℂ} (hD : Dinv * D = 1)
    (hc : N * Dinv = Dinv * N) {q : ℕ} (hN : N ^ q = 0) :
    (∑ k ∈ Finset.range q, N ^ k * Dinv ^ (k + 1)) * (D - N) = 1 := by
  have hcp : ∀ k, Dinv ^ k * N = N * Dinv ^ k := fun k => ((Commute.pow_left hc.symm k)).eq
  have hterm : ∀ k, N ^ k * Dinv ^ (k + 1) * (D - N) =
      N ^ k * Dinv ^ k - N ^ (k + 1) * Dinv ^ (k + 1) := by
    intro k
    have h1 : N ^ k * Dinv ^ (k + 1) * D = N ^ k * Dinv ^ k := by
      rw [pow_succ, Matrix.mul_assoc (N ^ k), Matrix.mul_assoc (Dinv ^ k), hD, Matrix.mul_one]
    have h2 : N ^ k * Dinv ^ (k + 1) * N = N ^ (k + 1) * Dinv ^ (k + 1) := by
      rw [Matrix.mul_assoc, hcp (k + 1), ← Matrix.mul_assoc, ← pow_succ]
    rw [Matrix.mul_sub, h1, h2]
  rw [Finset.sum_mul]
  simp only [hterm]
  rw [Finset.sum_range_sub' (fun k => N ^ k * Dinv ^ k) q]
  simp [hN]

/-- **The resolvent of a stable block in Jordan form.** If `A_s = V (diag(λ) + N) W` (`W V = 1`),
`N^q = 0`, `diag(λ) N = N diag(λ)` and no `λᵢ` is purely imaginary, then
`(jmν − A_s)⁻¹ = V jordanRes W` for every `m`. -/
@[tmio T, powerlib_foundation] theorem res_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (m : ℤ) : D.res m = V * jordanRes D.ν lam N q m * W := by
  have hVW : V * W = 1 := mul_eq_one_comm.mp hWV
  set z : ℂ := I * (m : ℂ) * (D.ν : ℂ) with hz
  have hne : ∀ i, z - lam i ≠ 0 := by
    intro i h
    have := congrArg Complex.re h
    simp [hz] at this
    exact hlam i (by linarith)
  set Dz : Matrix Y Y ℂ := diagonal fun i => z - lam i with hDz
  have hS : z • (1 : Matrix Y Y ℂ) - D.As.map (algebraMap ℝ ℂ) = V * (Dz - N) * W := by
    rw [hAs, show Dz - N = z • (1 : Matrix Y Y ℂ) - (diagonal lam + N) by
      rw [hDz]
      ext i j; by_cases h : i = j
      · subst h; simp; ring
      · simp [h]]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVW]
  have hmod : modalRes D.ν lam m = diagonal fun i => (fun x => (z - x)⁻¹) (lam i) := rfl
  have hinv : modalRes D.ν lam m * Dz = 1 := by
    rw [modalRes, hDz, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hne i)
  have hcomm : N * modalRes D.ν lam m = modalRes D.ν lam m * N := by
    rw [hmod]; exact commute_diagonal_comp hc (fun x => (z - x)⁻¹)
  have hJ := inv_jordan hinv hcomm hN
  rw [HData.res, hS]
  refine Matrix.inv_eq_left_inv ?_
  calc V * jordanRes D.ν lam N q m * W * (V * (Dz - N) * W)
      = V * (jordanRes D.ν lam N q m * (W * V) * (Dz - N)) * W := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hWV, Matrix.mul_one, jordanRes, hJ, Matrix.mul_one, hVW]

/-- **The Jordan resolvents in the Jordan basis**: under the hypotheses of `res_jordan`,
`W (jmν − A_s)⁻¹ V = jordanRes ν λ N q m` for every `m`. -/
@[tmio T, powerlib_foundation] theorem res_conj_jordan (D : HData Y)
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0) :
    (fun m => W * D.res m * V) = jordanRes D.ν lam N q := by
  funext m
  rw [res_jordan D hWV hAs hlam hc hN m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWV,
    Matrix.one_mul, Matrix.mul_assoc, hWV, Matrix.mul_one]

/-- **The harmonic coefficients for a stable block in Jordan form.** For real harmonic data `D`
(hypotheses of `coeffs_resolvent_form`) with `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ ≠ 0`): `a₂, b₂, a₃, b₃` are
`resA2 … resB3` with the Jordan resolvents `jordanRes ν λ N q` and the modal matrices
`stab W V C`, … (sums over the modes with poles of order up to the chain lengths,
`path1_jordanRes`). -/
@[tmio T, powerlib_foundation] theorem coeffs_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.a2 = resA2 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.b2 = resB2 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.a3 = resA3 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.b3 = resB3 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨-, -, h2, h3, h4, h5⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e2 e3 e4 e5
  exact ⟨h2.trans e2.symm, h3.trans e3.symm, h4.trans e4.symm, h5.trans e5.symm⟩

/-- **One resolvent of a Jordan block as a modal sum**:
`u R(m) w = ∑_{k<q} ∑ᵢ ∑ⱼ uᵢ (N^k)ᵢⱼ wⱼ/(jmν − λⱼ)^{k+1}`. -/
@[tmio T, powerlib_foundation] theorem path1_jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m : ℤ) (u w : Y → ℂ) :
    path1 (jordanRes ν lam N q) m u w = ∑ k ∈ Finset.range q, ∑ i, ∑ j,
      u i * (N ^ k) i j * w j / (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (k + 1) := by
  simp only [path1, jordanRes, modalRes, diagonal_pow, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv]
  ring

/-- Without nilpotent part the Jordan resolvents are the diagonal ones:
`jordanRes ν λ 0 1 = modalRes ν λ`. -/
@[tmio T, powerlib_foundation] theorem jordanRes_zero_one (ν : ℝ) (lam : Y → ℂ) :
    jordanRes ν lam 0 1 = modalRes ν lam := by
  funext m
  simp [jordanRes]

/-- **The resolvents of a diagonalizable stable block**: if `A_s = V diag(λ) W` (`W V = 1`) and
no `λᵢ` is purely imaginary, then `(jmν − A_s)⁻¹ = V diag((jmν − λᵢ)⁻¹) W` for every `m`
(`res_jordan` with `N = 0`, `q = 1`). -/
@[tmio T, powerlib_foundation] theorem res_modal (D : HData Y) {V W : Matrix Y Y ℂ} {lam : Y → ℂ}
    (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (m : ℤ) : D.res m = V * modalRes D.ν lam m * W := by
  rw [← jordanRes_zero_one]
  exact res_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) m

/-- One mode at a time: the path through one resolvent in the eigenbasis is
`∑ᵢ uᵢ wᵢ/(jmν − λᵢ)`. -/
@[tmio T, powerlib_foundation] theorem path1_modalRes (ν : ℝ) (lam : Y → ℂ) (m : ℤ)
    (u w : Y → ℂ) :
    path1 (modalRes ν lam) m u w = ∑ i, u i * w i / (I * (m : ℂ) * (ν : ℂ) - lam i) := by
  simp only [path1, modalRes, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv]; ring

/-- The path through the square of one resolvent: `∑ᵢ uᵢ wᵢ/(jmν − λᵢ)²`. -/
@[tmio T, powerlib_foundation] theorem pathSq_modalRes (ν : ℝ) (lam : Y → ℂ) (m : ℤ)
    (u w : Y → ℂ) :
    pathSq (modalRes ν lam) m u w = ∑ i, u i * w i / (I * (m : ℂ) * (ν : ℂ) - lam i) ^ 2 := by
  simp only [pathSq, modalRes, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← inv_pow]; ring

/-- The path through two resolvents and the stable–stable block `K` of the eigenbasis:
`∑ᵢ ∑ₖ uᵢ Kᵢₖ wₖ/((jmν − λᵢ)(jnν − λₖ))`. -/
@[tmio T, powerlib_foundation] theorem path2_modalRes (ν : ℝ) (lam : Y → ℂ) (m n : ℤ)
    (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    path2 (modalRes ν lam) m n u K w = ∑ i, ∑ k, u i * K i k * w k /
      ((I * (m : ℂ) * (ν : ℂ) - lam i) * (I * (n : ℂ) * (ν : ℂ) - lam k)) := by
  have hd : ∀ (f v : Y → ℂ), diagonal f *ᵥ v = fun k => f k * v k := fun f v => by
    funext k; exact mulVec_diagonal f v k
  simp only [path2, modalRes, hd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv, mul_inv]; ring

/-- The resolvents of a diagonalizable stable block in its eigenbasis:
`W R(m) V = diag((jmν − λᵢ)⁻¹)`. -/
@[tmio T, powerlib_foundation] theorem res_conj_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) : (fun m => W * D.res m * V) = modalRes D.ν lam := by
  rw [← jordanRes_zero_one]
  exact res_conj_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0)

/-- **The harmonic coefficients for a diagonalizable stable block, as sums over its modes.** For
real harmonic data `D` (hypotheses of `coeffs_resolvent_form`) with `A_s = V diag(λ) W`
(`W V = 1`, complex `λᵢ`, `Re λᵢ ≠ 0`): `a₂`, `b₂`, `a₃`, `b₃` are `resA2` … `resB3` with the
diagonal resolvents `modalRes ν λ` and the modal matrices in the eigenbasis `stab W V C`, … —
finite sums over the modes of rational functions of `λᵢ`, `ν` and the modal entries
(`path1_modalRes`, `pathSq_modalRes`, `path2_modalRes`); `coeffs_jordan` with `N = 0`,
`q = 1`. -/
@[tmio T, powerlib_foundation] theorem coeffs_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.a2 = resA2 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.b2 = resB2 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.a3 = resA3 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.b3 = resB3 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) := by
  rw [← jordanRes_zero_one]
  exact coeffs_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hC hP

/-- **The second- and third-order quantities for a stable block in Jordan form** (hypotheses of
`coeffs_jordan`): `secondM D` and `thirdK D` are `resSecondM`, `resThirdK` of the Jordan
resolvents and the modal matrices in the Jordan basis. -/
@[tmio T, powerlib_foundation] theorem secondM_thirdK_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    secondM D = resSecondM D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) ∧
      thirdK D = resThirdK D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e2 e3 e4 e5
  refine ⟨?_, ?_⟩
  · rw [secondM_resolvent_form D hC hP, resSecondM, resSecondM, e2, e3, stab_crit, stab_crit]
  · rw [thirdK_resolvent_form D hC hP, resThirdK, resThirdK, e2, e3, e4, e5, stab_crit,
      stab_crit]

/-- **The second- and third-order quantities for a diagonalizable stable block** (hypotheses of
`coeffs_modal`): `secondM D` and `thirdK D` are `resSecondM`, `resThirdK` of the diagonal
resolvents and the modal matrices in the eigenbasis. -/
@[tmio T, powerlib_foundation] theorem secondM_thirdK_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    secondM D = resSecondM D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) ∧
      thirdK D = resThirdK D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  rw [← jordanRes_zero_one]
  exact secondM_thirdK_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hC hP


end Modal

/-! ## Block cores in modal coordinates -/

section Core

/-- **The constant part of a block core in modal coordinates**, entry by entry: `U B' V` for
`B' = B + diag(slowFlowMatrix s d 0, 0)` (damping `s` and detuning `d` of the pair added to an
arbitrary real `B`), `U = modU`, `V = modV`. With `u = (1, j)/2`, `r = (1, −j)`:
`C_pp = u B₁₁ r − (s + jd)`, `C_pq = u B₁₁ r̄`, `C_py = (B_{0y} + jB_{1y})/2`,
`C_yp = B_{y0} − jB_{y1}`, `C_yy' = B_{yy'}`; the `q`-row and column are the conjugates. -/
def coreC (s d : ℝ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  fromBlocks
    !![⟨(B ip ip + B iq iq) / 2 - s, (B iq ip - B ip iq) / 2 - d⟩,
        ⟨(B ip ip - B iq iq) / 2, (B ip iq + B iq ip) / 2⟩;
      ⟨(B ip ip - B iq iq) / 2, -((B ip iq + B iq ip) / 2)⟩,
        ⟨(B ip ip + B iq iq) / 2 - s, d - (B iq ip - B ip iq) / 2⟩]
    (Matrix.of fun a y => ![⟨B ip (Sum.inr y) / 2, B iq (Sum.inr y) / 2⟩,
      ⟨B ip (Sum.inr y) / 2, -(B iq (Sum.inr y) / 2)⟩] a)
    (Matrix.of fun y a => ![⟨B (Sum.inr y) ip, -B (Sum.inr y) iq⟩,
      ⟨B (Sum.inr y) ip, B (Sum.inr y) iq⟩] a)
    (B.toBlocks₂₂.map (algebraMap ℝ ℂ))

/-- **A modulation of a block core in modal coordinates**: `U (A/2) V` entry by entry
(`P = coreP A` is the harmonic `e^{jωt}`, `coreP Ā` the harmonic `e^{−jωt}` of
`Re{A e^{jωt}}`): `P_py = (A_{0y} + jA_{1y})/4`, `P_yp = (A_{y0} − jA_{y1})/2`,
`P_yy' = A_{yy'}/2`. -/
def coreP (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  fromBlocks
    !![(A ip ip + A iq iq + I * (A iq ip - A ip iq)) / 4,
        (A ip ip - A iq iq + I * (A ip iq + A iq ip)) / 4;
      (A ip ip - A iq iq - I * (A ip iq + A iq ip)) / 4,
        (A ip ip + A iq iq - I * (A iq ip - A ip iq)) / 4]
    (Matrix.of fun a y => ![(A ip (Sum.inr y) + I * A iq (Sum.inr y)) / 4,
      (A ip (Sum.inr y) - I * A iq (Sum.inr y)) / 4] a)
    (Matrix.of fun y a => ![(A (Sum.inr y) ip - I * A (Sum.inr y) iq) / 2,
      (A (Sum.inr y) ip + I * A (Sum.inr y) iq) / 2] a)
    ((1 / 2 : ℂ) • A.toBlocks₂₂)

@[tmio T, powerlib_foundation] private theorem modal_C (s d : ℝ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    modU * (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0).map (algebraMap ℝ ℂ) * modV =
      coreC s d B := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp [modU, modV, coreC, slowFlowMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Complex.ext_iff] <;> (try refine ⟨?_, ?_⟩) <;> ring
  · fin_cases i <;>
      simp [modU, modV, coreC, slowFlowMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Complex.ext_iff, Matrix.one_apply] <;> refine ⟨?_, ?_⟩ <;> ring
  · fin_cases j <;>
      simp [modU, modV, coreC, slowFlowMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Complex.ext_iff, Matrix.one_apply]
  · simp [modU, modV, coreC, slowFlowMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.toBlocks₂₂]

@[tmio T, powerlib_foundation] private theorem modal_P (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    modU * ((1 / 2 : ℂ) • A) * modV = coreP A := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp [modU, modV, coreP, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf
  · fin_cases i <;>
      simp [modU, modV, coreP, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.one_apply] <;> ring_nf
  · fin_cases j <;>
      simp [modU, modV, coreP, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.one_apply] <;> ring_nf
  · simp [modU, modV, coreP, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.toBlocks₂₂]

/-- **The harmonic data of a block core.** For `BlockAveraging.fullN s d ω A_s A B 0 ε`
(`BlockThirdOrderClosedForm.fullB_sd`), the data
`coreData ω A_s A (B + diag(slowFlowMatrix s d 0, 0))` are `ν = ω/2`, the stable block `A_s`,
`C = coreC s d B`, `A₊ = coreP A`, `A₋ = coreP Ā`. -/
@[tmio T, powerlib_foundation] theorem coreData_eq (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) =
      ⟨ω / 2, As, coreC s d B, coreP A, coreP (A.map star)⟩ := by
  simp only [coreData, modal_C, modal_P]

omit [Fintype Y] [DecidableEq Y] in
/-- The modal constant part is real: `conj C_ij = C_{σi σj}`. -/
@[tmio T, powerlib_foundation] theorem coreC_star (s d : ℝ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (i j : Fin 2 ⊕ Y) :
    star (coreC s d B i j) = coreC s d B (swapS i) (swapS j) := by
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [coreC, r0, r1, Complex.ext_iff]
  · fin_cases i <;> simp [coreC, r0, r1, Complex.ext_iff]
  · fin_cases j <;> simp [coreC, r0, r1, Complex.ext_iff]
  · simp [coreC, Matrix.toBlocks₂₂]

omit [Fintype Y] [DecidableEq Y] in
/-- The two harmonics of a real modulation are conjugate: `conj P_ij = M_{σi σj}` for
`P = coreP A`, `M = coreP Ā`. -/
@[tmio T, powerlib_foundation] theorem coreP_star (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (i j : Fin 2 ⊕ Y) : star (coreP A i j) = coreP (A.map star) (swapS i) (swapS j) := by
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [coreP, r0, r1, star_div₀, star_mul', star_ofNat] <;> ring
  · fin_cases i <;> simp [coreP, r0, r1, star_div₀, star_mul', star_ofNat] <;> ring
  · fin_cases j <;> simp [coreP, r0, r1, star_div₀, star_mul', star_ofNat] <;> ring
  · simp [coreP, star_div₀, star_mul', star_ofNat, Matrix.toBlocks₂₂]

end Core

/-! ## The second- and third-order quantities of a block core -/

section CoreQuantities

/-- The resolvents `(jmν − A_s)⁻¹` of a real stable block (`HData.res`). -/
def resolvents (ν : ℝ) (As : Matrix Y Y ℝ) (m : ℤ) : Matrix Y Y ℂ :=
  ((I * (m : ℂ) * (ν : ℂ)) • (1 : Matrix Y Y ℂ) - As.map (algebraMap ℝ ℂ))⁻¹

/-- **The second- and third-order quantities of a block core in resolvent form, for every stable
block.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` (any real `A_s`, any complex `A`, any real
`B` on all four blocks) the quantities of `BlockThirdOrderClosedForm.core_third_order_sd`,
`secondM` and `thirdK` of `coreData ω A_s A (B + diag(slowFlowMatrix s d 0, 0))`, are `resSecondM`
and `resThirdK` of `ν = ω/2`, the matrix resolvents `(jmν − A_s)⁻¹` and the modal matrices
`coreC s d B`, `coreP A`, `coreP Ā`. -/
@[tmio T, powerlib_foundation] theorem core_resolvent_form (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resSecondM (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A) (coreP (A.map star)) ∧
      thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A) (coreP (A.map star)) := by
  rw [coreData_eq]
  exact ⟨secondM_resolvent_form _ (coreC_star s d B) (coreP_star A),
    thirdK_resolvent_form _ (coreC_star s d B) (coreP_star A)⟩

/-- **The second- and third-order quantities of a block core with a diagonalizable stable
block, as sums over its modes.** With `A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ ≠ 0`):
`secondM` and `thirdK` of the core are `resSecondM`, `resThirdK` of the diagonal resolvents
`modalRes (ω/2) λ` and the modal matrices in the eigenbasis `stab W V (coreC s d B)`,
`stab W V (coreP A)`, `stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_modal (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resSecondM (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
          (stab W V (coreP (A.map star))) ∧
      thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
          (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  exact secondM_thirdK_modal _ hWV hAs hlam (coreC_star s d B) (coreP_star A)

/-- **The eigenvalues of a stable block in Jordan form**: if `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`), every complex eigenvalue of `A_s` is some
`λᵢ` (on an eigenvector `x = W v` of `diag(λ) + N`, `(diag(λ) − μ)^q x = (−N)^q x = 0`). -/
@[tmio T, powerlib_foundation] theorem eig_jordan {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0) {μ : ℂ} {v : Y → ℂ}
    (hv : v ≠ 0) (h : As.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) : ∃ i, μ = lam i := by
  have hVW : V * W = 1 := mul_eq_one_comm.mp hWV
  set x := W *ᵥ v with hx
  have hx0 : x ≠ 0 := by
    intro h0; apply hv
    have : V *ᵥ x = v := by simp [hx, Matrix.mulVec_mulVec, hVW]
    rw [← this, h0, Matrix.mulVec_zero]
  have hDN : (diagonal lam + N) *ᵥ x = μ • x := by
    have : W *ᵥ (As.map (algebraMap ℝ ℂ) *ᵥ v) = (diagonal lam + N) *ᵥ x := by
      rw [hAs, hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hWV, Matrix.one_mul]
    rw [← this, h, Matrix.mulVec_smul]
  set Dm : Matrix Y Y ℂ := diagonal lam - μ • 1 with hDm
  have hDx : Dm *ᵥ x = -N *ᵥ x := by
    rw [hDm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hDN,
      Matrix.add_mulVec, Matrix.neg_mulVec]
    abel
  have hcm : Dm * -N = -N * Dm := by
    rw [hDm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, hc,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hpow : ∀ k : ℕ, (Dm ^ k) *ᵥ x = ((-N) ^ k) *ᵥ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : Dm ^ k * -N = -N * Dm ^ k := ((Commute.pow_left hcm k)).eq
      rw [pow_succ, ← Matrix.mulVec_mulVec, hDx, Matrix.mulVec_mulVec, hk,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have h0 : (Dm ^ q) *ᵥ x = 0 := by
    rw [hpow q, neg_pow, hN, Matrix.mul_zero, Matrix.zero_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  refine ⟨i, ?_⟩
  have hD : Dm = diagonal fun j => lam j - μ := by
    rw [hDm]; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have h1 := congrFun h0 i
  rw [hD, diagonal_pow, mulVec_diagonal, Pi.zero_apply] at h1
  have h2 : (lam i - μ) ^ q = 0 := (mul_eq_zero.1 h1).resolve_right hi
  exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)).symm

/-- **A stable block in Jordan form with `Re λᵢ < 0` contracts over every period**:
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`) gives
`ρ(e^{TA_s}) < 1` for `T > 0` (`eig_jordan`: `A_s` is Hurwitz;
`LTI.spectralRadius_exp_lt_one_of_isHurwitz` after reindexing `Y` by `Fin (card Y)`). -/
@[tmio T, powerlib_foundation] theorem spectralRadius_expS_jordan {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re < 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    {T : ℝ} (hT : 0 < T) :
    spectralRadius ℂ ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ)) < 1 := by
  set e := Fintype.equivFin Y
  have hH : LinearSystems.IsHurwitz (reindex e e As) := by
    intro μ v hv heq
    have hv' : v ∘ e ≠ 0 := by
      intro h0; apply hv; funext i
      have := congrFun h0 (e.symm i)
      simpa using this
    have heq' : As.map (algebraMap ℝ ℂ) *ᵥ (v ∘ e) = μ • (v ∘ e) := by
      have h1 := Matrix.submatrix_mulVec_equiv (As.map (algebraMap ℝ ℂ)) v e.symm e.symm
      have h2 : (As.map (algebraMap ℝ ℂ)).submatrix e.symm e.symm = (reindex e e As).map
          (algebraMap ℝ ℂ) := by
        ext i j; simp [reindex_apply]
      rw [h2, heq] at h1
      funext i
      have := congrFun h1 (e i)
      simpa using this.symm
    obtain ⟨i, hi⟩ := eig_jordan hWV hAs hc hN hv' heq'
    rw [hi, neg_zero]; exact hlam i
  have h : spectralRadius ℂ ((BlockAveraging.expS (reindex e e As) T).map (algebraMap ℝ ℂ)) < 1 :=
    LTI.spectralRadius_exp_lt_one_of_isHurwitz hH hT
  have hx : BlockAveraging.expS (reindex e e As) T =
      reindexAlgEquiv ℝ ℝ e (BlockAveraging.expS As T) := by
    have hcont : Continuous (reindexAlgEquiv ℝ ℝ e).toRingHom :=
      continuous_id.matrix_reindex e e
    rw [BlockAveraging.expS, BlockAveraging.expS]
    have := NormedSpace.map_exp (reindexAlgEquiv ℝ ℝ e).toRingHom hcont (T • As)
    rw [show T • reindex e e As = (reindexAlgEquiv ℝ ℝ e).toRingHom (T • As) by
      ext i j; simp [reindex_apply]]
    exact this.symm
  have hm : (BlockAveraging.expS (reindex e e As) T).map (algebraMap ℝ ℂ) =
      reindexAlgEquiv ℂ ℂ e ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ)) := by
    rw [hx]; ext i j; simp [reindex_apply]
  rw [hm] at h
  have hs := AlgEquiv.spectrum_eq (reindexAlgEquiv ℂ ℂ e)
    ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ))
  unfold spectralRadius at h ⊢
  rwa [quasispectrum_eq_spectrum_union_zero, hs, ← quasispectrum_eq_spectrum_union_zero] at h


/-- **A diagonalizable stable block with `Re λᵢ < 0` contracts over every period**:
`A_s = V diag(λ) W` (`W V = 1`) gives `ρ(e^{TA_s}) < 1` for `T > 0`
(`spectralRadius_expS_jordan` with `N = 0`, `q = 1`). -/
@[tmio T, powerlib_foundation] theorem spectralRadius_expS_modal {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0) {T : ℝ}
    (hT : 0 < T) :
    spectralRadius ℂ ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ)) < 1 :=
  spectralRadius_expS_jordan hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hT

end CoreQuantities

/-! ## The verdicts -/

section Verdict

open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

/-- On the first-order boundary of a block core (`BlockCoreClosedForm.block_boundary`),
`Re a₁ < 0` and `|a₁| = |b₁|` for its harmonic data. -/
@[tmio T, powerlib_foundation] theorem first_order_hyps {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2) :
    (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
        ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ := by
  obtain ⟨ha, hδ⟩ := ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ
  refine ⟨by rw [ha]; linarith, ?_⟩
  have h0 : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ ^ 2 =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖ ^ 2 := by
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h0

/-- **Every block core on its degenerate first-order boundary, decided at third order in
resolvent form.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` — the critical pair
`−εs ± j(ω/2 − εd)`, any finite stable block with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), an arbitrary
complex modulation `ε Re{A e^{jωt}}` and real constant part `εB` on all four blocks — on the
first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`
(`g = u A₁₁ r̄`) where `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0`: the sign of
`resThirdK (ω/2) (resolvents (ω/2) A_s) (coreC s d B) (coreP A) (coreP Ā)` decides, positive
putting every Floquet multiplier inside the unit circle and negative giving Floquet
instability, for all small `ε > 0` (`BlockThirdOrderClosedForm.core_third_order_sd`,
`ThirdOrderIdentification.blockMixed_eq_secondM`, `core_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem resolvent_third_order {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0) :
    (0 < resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A) (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A) (coreP (A.map star)) <
          0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  obtain ⟨ha, hb'⟩ := first_order_hyps hω As A B hρ hs hb
  have hm' := ThirdOrderIdentification.blockMixed_eq_secondM (s := s) (d := d) hω As A B hρ
  have h := core_third_order_sd hω As A B hρ ha hb' (by linarith)
  rwa [(core_resolvent_form s d ω As A B).2] at h

/-- **A block core with a diagonalizable stable block on its degenerate first-order boundary,
decided at third order by sums over the modes.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with
`A_s = V diag(λ) W` (`W V = 1`, complex `λᵢ`, `Re λᵢ < 0`), an arbitrary complex modulation
`ε Re{A e^{jωt}}` and real constant part `εB`, on the first-order boundary
`(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0`: the sign of
`resThirdK (ω/2) (modalRes (ω/2) λ) (stab W V (coreC s d B)) (stab W V (coreP A))
(stab W V (coreP Ā))` — a finite sum over the modes (`path1_modalRes`, `pathSq_modalRes`,
`path2_modalRes`) — decides: positive puts every Floquet multiplier inside the unit circle,
negative gives Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem modal_third_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0) :
    (0 < resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
        (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
          (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨ha, hb'⟩ := first_order_hyps hω As A B hρ hs hb
  have hm' := ThirdOrderIdentification.blockMixed_eq_secondM (s := s) (d := d) hω As A B hρ
  have h := core_third_order_sd hω As A B hρ ha hb' (by linarith)
  rwa [(core_modal s d ω hWV hAs (fun i => (hlam i).ne) A B).2] at h

/-- **The third-order verdict in physical coordinates for a diagonalizable stable block.** Let
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`), `A_s = V diag(λ) W` (`W V = 1`,
`Re λᵢ < 0`), `A = Q A₁ P`, `B = Q A₀' P` (the modal modulation and constant part), on the
first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0` (`g = u A₁₁ r̄`) with
`blockMixed 0 0 ω A_s A B = 0`. Then the modal-sum quantity
`resThirdK (ω/2) (modalRes (ω/2) λ) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
(stab W V (coreP Ā)) > 0` puts every Floquet multiplier of `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside
the unit circle and `< 0` gives Floquet instability, for all small `ε > 0`
(`BlockThirdOrderClosedForm.physical_third_order`). -/
@[tmio T, powerlib_foundation] theorem physical_modal_third_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω : ℝ} (hω : 0 < ω) {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ}
    (hWV : W * V = 1) (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re < 0) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0) :
    (0 < resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
        (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
          (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  have h0 : B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = B := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> simp [slowFlowMatrix]
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨ha, hb'⟩ := first_order_hyps (s := 0) (d := 0) hω As A B hρ (by linarith)
    (by rw [zero_sub, zero_sub, neg_sq, neg_sq]; exact hb)
  have hm' := ThirdOrderIdentification.blockMixed_eq_secondM (s := 0) (d := 0) hω As A B hρ
  have hK := (core_modal 0 0 ω hWV hAs (fun i => (hlam i).ne) A B).2
  rw [h0] at ha hb' hm' hK
  subst hA hB
  have h := physical_third_order hω hPQ hQP As hA0 A0' A1 hρ ha hb' (by linarith)
  rwa [hK] at h

/-- **The second-order quantity of `BlockCoreClosedForm` in resolvent form, for every stable
block**: `blockMixed s d ω A_s A B = 2 resSecondM (ω/2) (resolvents (ω/2) A_s) (coreC s d B)
(coreP A) (coreP Ā)` when `ρ(e^{TA_s}) < 1` (`ThirdOrderIdentification.blockMixed_eq_secondM`,
`core_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem resolvent_blockMixed {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    BlockCoreClosedForm.blockMixed s d ω As A B =
      2 * resSecondM (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
        (coreP (A.map star)) := by
  rw [ThirdOrderIdentification.blockMixed_eq_secondM hω As A B hρ,
    (core_resolvent_form s d ω As A B).1]

/-- **The second-order quantity of `BlockCoreClosedForm` for a diagonalizable stable block, as
a sum over its modes**: `blockMixed s d ω A_s A B = 2 resSecondM (ω/2) (modalRes (ω/2) λ)
(stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP Ā))` for `A_s = V diag(λ) W`,
`W V = 1`, `Re λᵢ < 0`. -/
@[tmio T, powerlib_foundation] theorem modal_blockMixed {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    BlockCoreClosedForm.blockMixed s d ω As A B =
      2 * resSecondM (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) := by
  rw [ThirdOrderIdentification.blockMixed_eq_secondM hω As A B
    (spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)),
    (core_modal s d ω hWV hAs (fun i => (hlam i).ne) A B).1]

/-- **The first-order boundary test by sums over the modes.** For a block core with a
diagonalizable stable block (`A_s = V diag(λ) W`, `W V = 1`, `Re λᵢ < 0`) on the first-order
boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`: the sign of
`resSecondM (ω/2) (modalRes (ω/2) λ) (stab W V (coreC s d B)) (stab W V (coreP A))
(stab W V (coreP Ā)) = Re(ā₁a₂ − b̄₁b₂)` decides, positive putting every Floquet multiplier
inside the unit circle and negative giving Floquet instability, for all small `ε > 0`
(`BlockCoreClosedForm.block_boundary`, `modal_blockMixed`). -/
@[tmio T, powerlib_foundation] theorem modal_block_boundary {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2) :
    (0 < resSecondM (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
        (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resSecondM (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
          (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have h := BlockCoreClosedForm.block_boundary hω As A B hs hb hρ
  rw [modal_blockMixed hω hWV hAs hlam A B] at h
  exact ⟨fun hp => h.1 (by linarith), fun hn => h.2 (by linarith)⟩

end Verdict

end powerlib.ParametricResonance.ModalThirdOrder
