import theorem.ParametricResonance.ModalFifthThirdHarmonics

/-! # Block cores toward sixth order: the outer harmonics `c₃(7)`, `c₄(±5)` in resolvent form

The sixth-order coefficients `a₆ = (lin c₅)(1)_p`, `b₆ = (lin c₅)(−1)_q` of the harmonic recursion
(`BlockAllOrdersHarmonic.aS D 6`, `bS D 6`) need the fifth-order harmonics `c₅(m)`,
`m = −3, −1, 1, 3`, and these need the fourth-order harmonics `c₄(m)` for `|m| ≤ 5`.
`ModalFifthHarmonicsNeg` and `ModalFifthHarmonicsPos` give `c₄(m)` for `|m| ≤ 3`. This file gives
the two outer ones, `c₄(−5)` and `c₄(5)`, for every finite stable block, with the matrix
resolvents `R(m) = (jmν − A_s)⁻¹` (`HData.res`), for real harmonic data
(`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). On the way it gives the
third-order inputs they need beyond `ModalFifthThirdHarmonics`.

* `c3_p7`: the outermost third-order harmonic `c₃(7)` (`c₃(−7) = 0`,
  `BlockThirdOrderClosedForm.HData.c3_eq_zero`).
* `cj_c3_m5`, `cj_c3_p5`: the conjugates `conj c₃(∓5) = Sum.elim ![p, q] (R(±5) v)`.
* `resC4m5`, `resC4p5`: `Sum.elim ![p, q] (R(m) v)`, with `p`, `q` polynomials in the critical
  entries `X_ab` (`X = C, A₊, A₋`, `a, b ∈ {p, q}`), the critical unit `(jν)⁻¹` and path words
  `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`, `ModalFourthOrder.pathW`) through at
  most three resolvents, and `v` a combination of the vectors `L₁ ⋯ L_k colS X a` through at most
  three resolvents, so that `y` crosses at most four resolvents.
* `c4_m5`, `c4_p5`: `c₄(∓5)` is that vector; proof by the recursion `c₄(m) = solve m (rhs₄ m)`,
  the third-order harmonics and `ring`, `module`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite), any real `A_s` and any `ν`
  (Lean's matrix inverse, as in `ModalThirdOrder`), real harmonic data.
* Used by `theorem/ParametricResonance/ModalSixthOrder.lean` (`c₅(m)`, `m = ±1, ±3`, `a₆`, `b₆`
  and the sixth-order verdict in resolvent form).
* Not covered: `c₅(m)` as expanded sums of path words (about 10⁴ monomials each at
  `m = ±1, ±3`).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the sixth order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ModalFifthOrder.lean`, Scope); symbolic
evaluation of the harmonic recursion with non-commuting path words (proved here by `ring` and
`module`); `ModalFourthOrder.c3_m3`, `ModalFifthThirdHarmonics.c3_m5`,
`ModalFifthThirdHarmonics.c3_p5`, `ModalThirdOrder.c2_p5`
(`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalFifthThirdHarmonics.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `resC4m5`, `resC4p5` — the outer fourth-order harmonics in resolvent form (definitions).
* `c3_p7`, `cj_c3_m5`, `cj_c3_p5` — the third-order inputs.
* `c4_m5`, `c4_p5` — the harmonic recursion gives them.

Corrections.
None: an extension (the outer harmonics of `ModalFifthHarmonicsNeg`, `ModalFifthHarmonicsPos`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthHarmonics

open Matrix Complex
open BlockThirdOrderClosedForm
open BlockFourthOrderClosedForm (c4 rhs4)
open ModalThirdOrder
open ModalFourthOrder
open ModalFifthThirdHarmonics

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The outer fourth-order harmonics in resolvent form -/

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
set_option linter.unusedVariables false in
/-- **The fourth-order harmonic `c₄(-5)` in resolvent form**: `p`, `q` polynomials in the
critical entries, `(jν)⁻¹` and path words through at most three resolvents; `y = R(-5) v`,
`v` through at most three resolvents. It does not involve `A₊` (the argument `P`). -/
def resC4m5 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-pathW (rowS C 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 6 - pathW (rowS M 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 6 - pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 6 - pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 6 + C ip ip * pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) *
      ci ν / 6 + C ip ip * pathW (rowS M 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 6 + C ip iq * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) /
        24 -
      C iq ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 12 - M ip
        ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip ^ (2 : ℕ) *
      path1 R (-5) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 - M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + M ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 24 + M ip ip *
      path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 + M ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 24 + M ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 24 + M ip ip *
      path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 + M ip ip *
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 - M iq ip *
      path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 36 - M iq ip *
      path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 36 - M iq ip *
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 36 + M iq ip *
      pathW (rowS C 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 6 + M iq ip *
      pathW (rowS C 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 6 + M iq ip *
      pathW (rowS M 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 6 + M iq ip *
      pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 6 + M iq ip *
      pathW (rowS M 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 6 + M iq ip *
      pathW (rowS M 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 6 +
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12
        +
      path1 R (-5) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 24
        +
      path1 R (-5) (rowS C 0) (colS M 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 12
        -
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 36
        +
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS M 0) (colS M 1) * ci ν / 6 +
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12 +
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 24
        +
      path1 R (-3) (rowS M 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 12
        -
      path1 R (-3) (rowS M 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 36 +
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS M 0) (colS M 1) * ci ν / 6 - C ip ip *
      M ip ip * pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 24 - C ip ip * M ip ip *
      pathSq R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12 + C ip ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 24 - C ip ip * M ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 12 + C ip ip * M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 216 - C ip ip * M iq ip * pathW (rowS M
        0)
      [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 6 - C ip iq * M ip ip ^ (2 : ℕ) * M iq ip *
      ci ν ^ (4 : ℕ) / 288 - C ip iq * M ip ip * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 48 -
      C ip iq * M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - C ip iq * M ip
        iq *
      M iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 18 - 11 * C ip iq * M iq ip * M iq iq ^ (2 : ℕ) * ci ν ^
        (4 : ℕ) / 576 -
      C ip iq * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 96 + C ip iq * M iq
        ip *
      path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 18 + 5 * C ip iq * M iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 288 - C ip iq * M iq ip *
      pathSq R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12 - C ip iq * M iq ip *
      pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 24 - C ip iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - 5 * C iq ip * M ip ip ^ (2 : ℕ)
        * M ip iq *
      ci ν ^ (4 : ℕ) / 576 + C iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 :
        ℕ) / 48 +
      C iq ip * M ip ip * path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 72 - C iq ip * M ip
        ip *
      pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - 23 * C iq ip * M ip iq ^ (2 : ℕ)
        * M iq ip *
      ci ν ^ (4 : ℕ) / 576 + C iq ip * M ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 36 - C iq ip
        * M ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * M ip iq *
      path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 24 + C iq ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 24 - C iq ip * M iq iq *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 72 + C iq ip * M iq iq *
      pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - C iq iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 24 - C iq iq * M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 216 + C iq iq * M iq ip *
      pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 36 - C iq iq * M iq ip * pathW (rowS M
        0)
      [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 6 + 5 * M ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 288 - M ip ip * M ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 24 + 5 * M ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 288 - M ip ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 24 + 5 * M ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 288 - M ip ip * M iq ip *
      path1 R (-5) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 24 + 5 * M ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 288 - M ip ip * M iq ip *
      path1 R (-3) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 24 - M ip ip * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 - M ip ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 24 - M ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 24 + 5 * M ip iq * M iq ip *
      path1 R (-5) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 288 + M ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 18 - M ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 24 + 5 * M ip iq * M iq ip *
      path1 R (-3) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 288 + M ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 18 - M ip iq * M iq ip *
      pathSq R (-5) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 24 - M ip iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - M ip iq * M iq ip *
      pathSq R (-3) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 24 - M ip iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 12 + M ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 18 + M ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 18 + M iq ip * M iq iq *
      path1 R (-5) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 18 + M iq ip * M iq iq *
      path1 R (-3) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 18 - M iq ip * M iq iq *
      pathSq R (-5) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 - M iq ip * M iq iq *
      pathSq R (-3) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 12 - 91 * C ip ip * M ip ip * M ip iq *
      M iq ip * ci ν ^ (4 : ℕ) / 3456 + C ip ip * M ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 54
        - 5 *
      C ip iq * M ip ip * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 576 - 11 * C iq ip * M ip ip * M ip
        iq *
      M iq iq * ci ν ^ (4 : ℕ) / 576 + 91 * C iq iq * M ip ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ)
        / 3456 -
      C iq iq * M ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 54,
        -pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
        ci ν / 4 - pathW (rowS M 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
        R (-1)] (colS M 0) * ci ν / 4 - pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1),
        C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 - pathW (rowS M 1) [R (-3), M.toBlocks₂₂,
        R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 - C ip ip *
        path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip *
        pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 4 + C ip ip *
        pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 + C iq ip *
        M ip ip ^ (3 : ℕ) * ci ν ^ (4 : ℕ) / 192 + 3 * C iq ip * M iq iq ^ (3 : ℕ) * ci ν ^ (4 : ℕ)
        / 64 + C iq ip *
        path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 24 - C iq ip *
        path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq *
        path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip ip ^ (2 :
        ℕ) *
        path1 R (-5) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip ^ (2 : ℕ) *
        path1 R (-3) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + M ip ip *
        path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
        path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
        path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip ^ (2 :
        ℕ) *
        path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + M iq ip ^ (2 : ℕ) *
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - M iq ip ^ (2 : ℕ) *
        pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip ^ (2 : ℕ) *
        pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
        pathW (rowS C 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
        pathW (rowS M 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
        pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 4 + M iq ip *
        pathW (rowS M 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
        pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 + 3 *
        M iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq iq
        ^ (2 : ℕ) *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + M iq iq *
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        8 -
        path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) /
        16 +
        path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS M 1) (colS M 1) * ci ν / 4 +
        path1 R (-5) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) /
        16 +
        path1 R (-5) (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        8 +
        path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) /
        16 -
        path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS M 1) (colS M 1) * ci ν / 4 +
        path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) /
        8 -
        C ip ip * M ip ip ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 128 + C ip ip * M ip ip *
        path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M ip ip *
        pathSq R (-3) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + 7 * C ip ip * M iq ip * M iq iq
        ^ (2 : ℕ) *
        ci ν ^ (4 : ℕ) / 128 + C ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 64 -
        C ip ip * M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip * M
        iq ip *
        pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip * M iq ip *
        pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - C ip ip * M iq ip * pathW (rowS
        M 1)
        [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 4 + 3 * C ip ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M iq iq *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * M ip ip * M iq ip ^ (2
        : ℕ) *
        ci ν ^ (4 : ℕ) / 64 - 7 * C ip iq * M iq ip ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 64 - C
        ip iq * M iq ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq ip *
        path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq ip *
        pathSq R (-3) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - 3 * C iq ip * M ip ip * M iq iq
        ^ (2 : ℕ) *
        ci ν ^ (4 : ℕ) / 64 + C iq ip * M ip ip ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 64 - C iq ip
        * M ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 96 - C iq ip * M ip ip *
        path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * M ip ip *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip ip *
        pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * M ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * M ip iq *
        path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq ip *
        path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + 5 * C iq ip * M iq ip *
        path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 288 - C iq ip * M iq ip *
        pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 - C iq ip * M iq iq *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M iq iq *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M iq iq *
        pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq * M ip ip ^ (2 : ℕ) * M
        iq ip *
        ci ν ^ (4 : ℕ) / 128 - C iq iq * M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 32 -
        7 * C iq iq * M iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 128 - C iq iq * M iq ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 64 + C iq iq * M iq ip *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - C iq iq * M iq ip * pathW (rowS
        M 1)
        [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 4 - 3 * C iq iq * M iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
        path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
        path1 R (-5) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
        path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
        path1 R (-3) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq iq *
        path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + M ip iq * M iq ip *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq ip *
        path1 R (-5) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq ip *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq ip *
        path1 R (-3) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
        pathSq R (-5) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq * M iq ip *
        pathSq R (-3) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip * M iq iq *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + 3 * M iq ip * M iq iq *
        path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq ip * M iq iq *
        path1 R (-5) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - M iq ip * M iq iq *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + 3 * M iq ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq ip * M iq iq *
        path1 R (-3) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - M iq ip * M iq iq *
        pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M iq ip * M iq iq *
        pathSq R (-5) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M iq ip * M iq iq *
        pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - M iq ip * M iq iq *
        pathSq R (-3) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - 3 * C ip ip * M ip ip * M iq ip *
        M iq iq * ci ν ^ (4 : ℕ) / 64 - C iq ip * M ip ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 36
        - 19 *
        C iq ip * M ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 288 + 3 * C iq iq * M ip ip * M iq
        ip *
        M iq iq * ci ν ^ (4 : ℕ) / 64] (R (-5) *ᵥ ((-M ip ip ^ (3 : ℕ) * ci ν ^ (3 : ℕ) / 48 -
        path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) * ci ν / 6 + M ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 24 + M ip ip *
        path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 12 - M iq ip *
        path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 36 + M iq ip *
        pathSq R (-3) (rowS M 0) (colS M 1) * ci ν / 6 - 7 * M ip ip * M ip iq * M iq ip *
        ci ν ^ (3 : ℕ) / 288 + M ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 18) • (colS C 0) +
        (-path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) * ci ν / 4 - M ip ip ^ (2 : ℕ) * M
        iq ip *
        ci ν ^ (3 : ℕ) / 32 + M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M
        ip iq *
        M iq ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ)
        / 32 + M iq ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        pathSq R (-3) (rowS M 1) (colS M 1) * ci ν / 4 + M iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip * M iq ip * M iq iq *
        ci ν ^ (3 : ℕ) / 16) • (colS C 1) + (-path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) *
        ci ν / 4 - path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν / 4 -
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
        ci ν ^ (3 : ℕ) / 64 + C ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M
        iq ip *
        M iq iq * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C
        iq ip *
        M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) /
        64) •
        (colS M 0) + (-path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν / 2 -
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν / 2 - C ip ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + C ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (3 :
        ℕ) / 4 -
        C iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (3
        : ℕ) / 8 + C iq ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C iq ip *
        path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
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
        ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip
        * M iq iq *
        ci ν ^ (3 : ℕ) / 8 + 7 * C iq ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip
        ip *
        M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 8) • (colS M
        1) +
        (M iq ip * path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 - M ip ip * M ip iq * M iq ip *
        ci ν ^ (2 : ℕ) / 24 - M ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 12) • (R (-5) *ᵥ (colS
        C 0)) +
        (-M ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 16 - M iq ip * M iq iq ^ (2 : ℕ) * ci ν ^
        (2 : ℕ) / 8 + M iq ip *
        path1 R (-3) (rowS M 1) (colS M 1) * ci ν / 4) • (R (-5) *ᵥ (colS C 1)) + (-C ip ip *
        M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * ci
        ν / 4 +
        M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 4 + M ip iq *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν / 4 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
        ci ν / 4 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - C ip iq * M ip ip *
        M iq ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq ip
        * M ip ip *
        M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq ip * M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq
        * M ip iq *
        M iq ip * ci ν ^ (2 : ℕ) / 16) • (R (-5) *ᵥ (colS M 0)) + (C ip ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 - C ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (2 :
        ℕ) / 4 +
        C iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 + M iq ip * path1 R (-3) (rowS C 1) (colS
        M 1) *
        ci ν / 2 + M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + M iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 2 + M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
        ci ν / 2 - C ip ip * M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip * M iq iq *
        ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip ip * M iq iq * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 8) • (R (-5) *ᵥ (colS M 1)) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
        (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0))) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4)
        • (C.toBlocks₂₂ *ᵥ
        (R (-5) *ᵥ (colS M 1))) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS M 0)
        (colS M 0) *
        ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C
        0))) +
        (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 -
        M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) +
        (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4)
        •
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (-C ip ip * M ip iq * M iq ip * ci ν / 4 -
        C iq iq * M ip iq * M iq ip * ci ν / 4) • (R (-5) *ᵥ (R (-5) *ᵥ (colS M 0))) + (-C ip ip *
        M iq ip * M iq iq * ci ν / 2 - C iq iq * M iq ip * M iq iq * ci ν / 2) • (R (-5) *ᵥ (R (-5)
        *ᵥ (colS M 1))) + (M ip iq * M iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (R (-5) *ᵥ
        (colS M 0)))) + (M iq ip * M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (R (-5) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS C 0)))) + (M iq ip * M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS C 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 0)))) +
        (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip *
        ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R (-5) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ
        (colS M 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R (-5) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS C 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS C 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R (-5) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-M ip ip * ci ν / 2) •
        (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) + (-M ip ip *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) +
        (-M ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 0))))) + (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (R (-5) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C ip ip * M iq ip + C iq iq *
        M iq ip) • (R (-5) *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (-M iq ip) •
        (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) +
        (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 1)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) •
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) +
        (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))))) + (-M iq ip) • (R (-5) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (R (-5) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (C.toBlocks₂₂ *ᵥ
        (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) +
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))))))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(5)` in resolvent form**: `p`, `q` polynomials in the
critical entries, `(jν)⁻¹` and path words through at most three resolvents; `y = R(5) v`,
`v` through at most three resolvents. -/
def resC4p5 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![pathW (rowS C 0) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
      pathW (rowS C 0) [R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
      pathW (rowS C 0) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
      pathW (rowS M 0) [R 7, P.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
      pathW (rowS P 0) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
      pathW (rowS P 0) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
      pathW (rowS P 0) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
      pathW (rowS P 0) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
      pathW (rowS P 0) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
      pathW (rowS P 0) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 +
      C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R 3, R 3, R 3] (colS P 0) * ci ν / 4 - C ip ip *
      pathW (rowS C 0) [R 5, P.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 4 - C ip ip *
      pathW (rowS C 0) [R 5, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 - C ip ip *
      pathW (rowS P 0) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 4 - C ip ip *
      pathW (rowS P 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 4 - C ip ip *
      pathW (rowS P 0) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 - C ip ip *
      pathW (rowS P 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 + C ip iq ^ (2 : ℕ) *
      P iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 192 + C ip iq * path2 R 5 3 (rowS C 1) P.toBlocks₂₂
        (colS P 0) *
      ci ν ^ (2 : ℕ) / 24 + C ip iq * path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 :
        ℕ) / 24 +
      C ip iq * path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 24 + C iq ip ^ (2
        : ℕ) *
      P ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 + C iq ip * path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS
        P 1) *
      ci ν ^ (2 : ℕ) / 8 + C iq ip * path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 :
        ℕ) / 8 +
      C iq ip * path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip ^ (3
        : ℕ) *
      M ip ip * ci ν ^ (4 : ℕ) / 48 - 3 * P ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS C 0) * ci
        ν ^ (3 : ℕ) / 32 +
      P ip ip ^ (2 : ℕ) * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip ^ (2 : ℕ)
        *
      path1 R 5 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - 3 * P ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip ^ (2 : ℕ) *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip ^ (2 : ℕ) *
      path1 R 7 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - 3 * P ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 5 5 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 7 5 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 3 5 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip iq *
      path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path2 R 5 5 (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path2 R 7 5 (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path2 R 3 5 (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
      path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M ip ip *
      path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 5 3 (rowS P 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + M ip iq *
      path2 R 5 3 (rowS P 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 32 - M iq ip *
      path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip * pathW (rowS
        P 0)
      [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 4 - M iq ip * pathW (rowS P 0) [R 3, R 3,
      P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 - path1 R 1 (rowS C 0) (colS C 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν / 4 + path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 5 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 5 (rowS C 0) (colS C 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 5 (rowS C 0) (colS C 1) *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 + path1 R 5 (rowS C 0) (colS P 0) *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 5 (rowS C 0) (colS P 1) *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 5 (rowS C 0) (colS P 1) *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 1 (rowS C 1) (colS C 0) *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS C 1) (colS P 0) *
      path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - path1 R 3 (rowS M 0) (colS P 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν / 4 + path1 R 7 (rowS M 0) (colS P 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 7 (rowS M 0) (colS P 1) *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 + path1 R 3 (rowS M 1) (colS P 0) *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + path1 R 1 (rowS P 0) (colS C 0) *
      path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS P 0) (colS C 1) *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 3 (rowS P 0) (colS M 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 3 (rowS P 0) (colS M 1) *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - path1 R 3 (rowS P 0) (colS P 0) *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + path1 R 3 (rowS P 0) (colS P 1) *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν / 4 - C ip ip * C ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 144 - C ip ip * C ip iq *
      pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - C ip ip * C iq ip *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip ip * C iq ip *
      pathSq R 3 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P ip ip *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P ip ip *
      pathSq R 5 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P ip ip *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P ip ip *
      pathSq R 3 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip ip ^ (2 : ℕ) * P ip iq * P iq ip
        *
      ci ν ^ (4 : ℕ) / 256 - C ip ip * P ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) /
        64 -
      C ip ip * P ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 - C ip ip * P ip iq
        *
      pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P ip iq *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P iq ip *
      path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip * P iq ip *
      path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip * P iq ip *
      pathSq R 5 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P iq ip *
      pathSq R 3 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - 5 * C ip iq * C iq ip * P ip ip ^ (2
        : ℕ) *
      ci ν ^ (4 : ℕ) / 192 + C ip iq * C iq ip * P iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 192 - C ip iq
        * C iq ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * C iq ip *
      path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 - C ip iq * C iq ip *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq * C iq iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 144 + C ip iq * P ip ip *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P ip ip *
      path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * P ip ip *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P ip ip *
      path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * P iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * P iq ip *
      path1 R 5 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
      path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 96 + C ip iq * P iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * P iq ip *
      path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
      path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 96 + C ip iq * P iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 96 + C ip iq * P iq iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 96 + C iq ip * C iq iq *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
      path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
      path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq *
      path1 R 5 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq *
      path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq *
      path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq *
      path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq iq ^ (2 : ℕ) * P ip iq * P iq ip
        *
      ci ν ^ (4 : ℕ) / 256 + C iq iq * P ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) /
        64 +
      C iq iq * P ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + C iq iq * P iq ip
        *
      path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 64 + C iq iq * P iq ip *
      path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + 3 * P ip ip ^ (2 : ℕ) * P ip iq * M
        iq ip *
      ci ν ^ (4 : ℕ) / 32 + P ip ip * P ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) /
        16 +
      P ip ip * P ip iq * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P ip iq
        *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * P ip iq *
      path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P ip iq *
      path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - 7 * P ip ip ^ (2 : ℕ) * P iq ip
        * M ip iq *
      ci ν ^ (4 : ℕ) / 768 + P ip ip * P iq ip * path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) /
        32 +
      P ip ip * P iq ip * path1 R 5 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq ip
        *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip *
      path1 R 7 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip *
      path1 R 3 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 48 - P ip ip * M ip ip *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + P ip ip * M ip ip *
      path1 R 5 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip * M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip * M ip iq *
      path1 R 5 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 64 - 3 * P ip ip * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P ip ip * M iq ip *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - 3 * P ip iq * P iq ip ^ (2 : ℕ) * M
        ip iq *
      ci ν ^ (4 : ℕ) / 512 + P ip iq ^ (2 : ℕ) * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 64 - P ip iq
        * P iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R 5 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
      path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 64 - P ip iq * P iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R 7 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
      path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
      path1 R 3 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 64 - P ip iq * P iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - P ip iq * P iq iq ^ (2 : ℕ) * M iq ip
        *
      ci ν ^ (4 : ℕ) / 32 + P ip iq * P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) /
        32 +
      P ip iq * P iq iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq iq
        *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M ip ip *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 144 + P ip iq * M iq ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - P ip iq * M iq ip *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - P ip iq * M iq ip *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P ip iq * M iq ip * pathW (rowS P 0)
        [R 3,
      R 3, R 3] (colS P 0) * ci ν / 4 + P ip iq * M iq iq * path1 R 3 (rowS P 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 96 + P iq ip * P iq iq ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 768 + P iq ip
        * P iq iq *
      path1 R 5 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * P iq iq *
      path1 R 7 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * P iq iq *
      path1 R 3 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 96 - P iq ip * M ip ip *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip ip *
      path1 R 5 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 96 - P iq ip * M ip iq *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 128 + P iq ip * M ip iq *
      path1 R 5 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 128 - P iq ip * M ip iq *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip * M iq iq *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 192 - 3 * P iq iq * M iq ip *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - P iq iq * M iq ip *
      pathSq R 3 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - 13 * C ip ip * C ip iq * P ip ip * P
        iq ip *
      ci ν ^ (4 : ℕ) / 1152 - 5 * C ip ip * C ip iq * P iq ip * P iq iq * ci ν ^ (4 : ℕ) / 1152 - 5
        * C ip ip *
      C iq ip * P ip ip * P ip iq * ci ν ^ (4 : ℕ) / 128 - 3 * C ip ip * C iq ip * P ip iq * P iq
        iq *
      ci ν ^ (4 : ℕ) / 128 - C ip ip * C iq iq * P ip iq * P iq ip * ci ν ^ (4 : ℕ) / 128 + C ip iq
        * C iq ip *
      P ip ip * P iq iq * ci ν ^ (4 : ℕ) / 48 + C ip iq * C iq ip * P ip iq * P iq ip * ci ν ^ (4 :
        ℕ) / 192 +
      13 * C ip iq * C iq iq * P ip ip * P iq ip * ci ν ^ (4 : ℕ) / 1152 + 5 * C ip iq * C iq iq *
      P iq ip * P iq iq * ci ν ^ (4 : ℕ) / 1152 + 5 * C iq ip * C iq iq * P ip ip * P ip iq *
      ci ν ^ (4 : ℕ) / 128 + 3 * C iq ip * C iq iq * P ip iq * P iq iq * ci ν ^ (4 : ℕ) / 128 - 5
        * P ip ip *
      P ip iq * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 288 + P ip ip * P ip iq * P iq ip * M iq iq *
      ci ν ^ (4 : ℕ) / 48 - P ip ip * P ip iq * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 16 + P ip ip
        * P iq ip *
      P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 128 - P ip iq * P iq ip * P iq iq * M ip ip * ci ν ^ (4
        : ℕ) / 72 +
      P ip iq * P iq ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 96,
        pathW (rowS C 1) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 +
        pathW (rowS C 1) [R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 +
        pathW (rowS C 1) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 6 +
        pathW (rowS M 1) [R 7, P.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 +
        pathW (rowS P 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 +
        pathW (rowS P 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 6 +
        pathW (rowS P 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 +
        pathW (rowS P 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 6 +
        pathW (rowS P 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 +
        pathW (rowS P 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 6 +
        C ip ip ^ (2 : ℕ) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 216 + C ip ip ^ (2 :
        ℕ) *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 - C ip ip *
        path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 36 - C ip ip *
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 36 - C ip ip *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 36 + C ip ip ^ (2 : ℕ) *
        pathW (rowS P 1) [R 3, R 3, R 3] (colS P 0) * ci ν / 6 - C ip ip * pathW (rowS C 1) [R 5,
        P.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 6 - C ip ip * pathW (rowS C 1) [R 5, R 5,
        P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 6 - C ip ip * pathW (rowS P 1) [R 3, C.toBlocks₂₂,
        R 3, R 3] (colS P 0) * ci ν / 6 - C ip ip * pathW (rowS P 1) [R 3, P.toBlocks₂₂, R 1,
        R 1] (colS C 0) * ci ν / 6 - C ip ip * pathW (rowS P 1) [R 3, R 3, C.toBlocks₂₂,
        R 3] (colS P 0) * ci ν / 6 - C ip ip * pathW (rowS P 1) [R 3, R 3, P.toBlocks₂₂,
        R 1] (colS C 0) * ci ν / 6 + C iq ip ^ (2 : ℕ) * path1 R 3 (rowS P 0) (colS P 1) * ci ν ^
        (3 : ℕ) / 48 +
        C iq ip * path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + C iq ip *
        path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 12 + C iq ip *
        path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + C iq ip *
        path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 24 + C iq ip *
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 12 + C iq ip *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 12 + C iq iq ^ (2 : ℕ) *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 216 + C iq iq *
        path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 36 + C iq iq *
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 36 + C iq iq *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 36 + P ip ip ^ (3 : ℕ)
        * M iq ip *
        ci ν ^ (4 : ℕ) / 288 + P ip ip ^ (2 : ℕ) * path1 R 5 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ)
        / 48 +
        P ip ip ^ (2 : ℕ) * path1 R 7 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip ^ (2 :
        ℕ) *
        path1 R 3 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip *
        path2 R 5 5 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P ip ip *
        path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 + P ip ip *
        path2 R 7 5 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P ip ip *
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 + P ip ip *
        path2 R 3 5 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P ip ip *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip ^ (2 : ℕ) *
        path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip ^ (2 : ℕ) *
        path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip ^ (2 : ℕ) *
        path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip *
        path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path2 R 5 5 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 24 + P iq ip *
        path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 24 + P iq ip *
        path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path2 R 7 5 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 24 + P iq ip *
        path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 24 + P iq ip *
        path2 R 3 5 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 24 + P iq ip *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 24 - 11 * P iq iq ^ (3 :
        ℕ) *
        M iq ip * ci ν ^ (4 : ℕ) / 576 + P iq iq ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS C 0) * ci ν
        ^ (3 : ℕ) / 48 +
        P iq iq ^ (2 : ℕ) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P iq iq ^ (2 :
        ℕ) *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + P iq iq *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 24 - M ip ip *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + M iq ip *
        path2 R 5 3 (rowS P 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 36 - M iq ip *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 36 - M iq ip * pathW
        (rowS P 1)
        [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 6 - M iq ip * pathW (rowS P 1) [R 3, R 3,
        P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 6 + M iq iq *
        path2 R 5 3 (rowS P 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 48 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 -
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R 3 (rowS P 1) (colS P 0) * ci ν / 6 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 3 (rowS C 1) (colS P 0) * path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 24 +
        path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 24 +
        path1 R 5 (rowS C 1) (colS C 0) * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 24 +
        path1 R 5 (rowS C 1) (colS C 1) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 +
        path1 R 5 (rowS C 1) (colS P 0) * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 5 (rowS C 1) (colS P 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 24 -
        path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 -
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS P 1) (colS P 0) * ci ν / 6 +
        path1 R 3 (rowS M 1) (colS P 0) * path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 7 (rowS M 1) (colS P 0) * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 24 +
        path1 R 7 (rowS M 1) (colS P 1) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 +
        path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 3 (rowS P 0) (colS P 0) * path1 R 3 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 24 -
        path1 R (-1) (rowS P 0) (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 -
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 3 (rowS P 1) (colS P 0) * ci ν / 6 +
        path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 24 +
        path1 R 3 (rowS P 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 +
        path1 R 3 (rowS P 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 12
        - 5 *
        C ip ip * C ip iq * P iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 576 - C ip ip * C iq ip * P ip ip
        ^ (2 : ℕ) *
        ci ν ^ (4 : ℕ) / 288 - 11 * C ip ip * C iq ip * P iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 576
        - C ip ip * C iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 144 - C ip ip * C iq ip *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 18 - C ip ip * C iq ip *
        pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - C ip ip * C iq ip *
        pathSq R 3 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 12 - C ip ip * C iq iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 108 - C ip ip * C iq iq *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 + C ip ip ^ (2 : ℕ) * P ip ip * P iq
        ip *
        ci ν ^ (4 : ℕ) / 432 - C ip ip * P ip ip * path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ)
        / 72 -
        C ip ip * P ip ip * path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 72 - C ip ip * P ip
        ip *
        pathSq R 5 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 - C ip ip * P ip ip *
        pathSq R 3 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 12 + 19 * C ip ip ^ (2 : ℕ) * P iq ip
        * P iq iq *
        ci ν ^ (4 : ℕ) / 3456 - C ip ip * P iq ip * path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 :
        ℕ) / 72 - 5 *
        C ip ip * P iq ip * path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 288 - C ip ip * P iq
        ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 72 - 5 * C ip ip * P iq ip *
        path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 288 - C ip ip * P iq ip *
        pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 12 - C ip ip * P iq ip *
        pathSq R 5 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 24 - C ip ip * P iq ip *
        pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 12 - C ip ip * P iq ip *
        pathSq R 3 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 24 - 5 * C ip ip * P iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 288 - 5 * C ip ip * P iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 288 - C ip ip * P iq iq *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - C ip ip * P iq iq *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 24 - C ip iq * C iq ip *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 144 - C ip iq * C iq ip *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 + 5 * C ip iq * C iq iq * P iq ip ^
        (2 : ℕ) *
        ci ν ^ (4 : ℕ) / 576 + C ip iq * P iq ip * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ)
        / 48 +
        C ip iq * P iq ip * path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * P iq
        ip *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * P iq ip *
        path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * C iq iq * P ip ip ^ (2 :
        ℕ) *
        ci ν ^ (4 : ℕ) / 288 + 11 * C iq ip * C iq iq * P iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 576
        + C iq ip * C iq iq *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 144 + C iq ip * C iq iq *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 18 + C iq ip ^ (2 : ℕ) * P ip ip * P ip
        iq *
        ci ν ^ (4 : ℕ) / 64 + C iq ip * P ip ip * path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ)
        / 48 +
        C iq ip * P ip ip * path1 R 5 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P ip
        ip *
        path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P ip ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P ip ip *
        path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P ip ip *
        path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 48 + C iq ip ^ (2 : ℕ) * P ip iq * P iq
        iq *
        ci ν ^ (4 : ℕ) / 64 + C iq ip * P ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ)
        / 96 +
        C iq ip * P ip iq * path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + C iq ip * P ip
        iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 96 + C iq ip * P ip iq *
        path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 24 + C iq ip * P iq ip *
        path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 24 + C iq ip * P iq ip *
        path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 96 + C iq ip * P iq ip *
        path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 24 + C iq ip * P iq ip *
        path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 96 + C iq ip * P iq iq *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P iq iq *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P iq iq *
        path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P iq iq *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P iq iq *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P iq iq *
        path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 48 + C iq iq ^ (2 : ℕ) * P ip ip * P iq
        ip *
        ci ν ^ (4 : ℕ) / 432 + C iq iq * P ip ip * path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ)
        / 72 +
        C iq iq * P ip ip * path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 72 + 19 * C iq iq ^
        (2 : ℕ) *
        P iq ip * P iq iq * ci ν ^ (4 : ℕ) / 3456 + C iq iq * P iq ip * path1 R 3 (rowS C 0) (colS
        P 0) *
        ci ν ^ (3 : ℕ) / 72 + 5 * C iq iq * P iq ip * path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 :
        ℕ) / 288 +
        C iq iq * P iq ip * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 72 + 5 * C iq iq *
        P iq ip * path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 288 + 5 * C iq iq * P iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 288 + 5 * C iq iq * P iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 288 + P ip ip ^ (2 : ℕ) * P iq ip * M ip
        ip *
        ci ν ^ (4 : ℕ) / 96 - P ip ip * P iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 144 + P ip
        ip ^ (2 : ℕ) * P iq ip *
        M iq iq * ci ν ^ (4 : ℕ) / 384 - P ip ip * P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
        ci ν ^ (3 : ℕ) / 18 + P ip ip * P iq ip * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ)
        / 24 +
        P ip ip * P iq ip * path1 R 5 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 72 - P ip ip * P iq
        ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 18 + P ip ip * P iq ip *
        path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + P ip ip * P iq ip *
        path1 R 7 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 72 + P ip ip * P iq ip *
        path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 24 - P ip ip * P iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 18 + P ip ip * P iq ip *
        path1 R 3 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 72 + P ip ip * P iq iq ^ (2 : ℕ) * M iq
        ip *
        ci ν ^ (4 : ℕ) / 96 + P ip ip ^ (2 : ℕ) * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 192 + P ip
        ip * P iq iq *
        path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq iq *
        path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq iq *
        path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip * M iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 144 + P ip ip * M iq ip *
        path1 R 5 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 72 + P ip ip * M iq ip *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 24 + P ip ip * M iq iq *
        path1 R 5 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 96 - P ip iq * P iq ip ^ (2 : ℕ) * M ip
        ip *
        ci ν ^ (4 : ℕ) / 64 + 3 * P ip iq * P iq ip ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 256 + P
        ip iq * P iq ip *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 24 + P ip iq * P iq ip *
        path1 R 5 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 96 + P ip iq * P iq ip *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + P ip iq * P iq ip *
        path1 R 7 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 96 + P ip iq * P iq ip *
        path1 R 3 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 96 + P ip iq * P iq ip *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 24 + P ip iq * M iq ip *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 108 + P ip iq * M iq ip *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 + P ip iq * M iq ip * pathW (rowS P
        1)
        [R 3, R 3, R 3] (colS P 0) * ci ν / 6 - P iq ip * P iq iq ^ (2 : ℕ) * M ip ip * ci ν ^ (4 :
        ℕ) / 96 -
        P iq ip ^ (2 : ℕ) * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 1152 + P iq ip * P iq iq ^ (2 : ℕ)
        * M iq iq *
        ci ν ^ (4 : ℕ) / 128 - 5 * P iq ip * P iq iq * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3
        : ℕ) / 288 +
        P iq ip * P iq iq * path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * P iq
        iq *
        path1 R 5 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 144 - 5 * P iq ip * P iq iq *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 288 + P iq ip * P iq iq *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * P iq iq *
        path1 R 7 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 144 - 5 * P iq ip * P iq iq *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 288 + P iq ip * P iq iq *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * P iq iq *
        path1 R 3 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 144 - P iq ip * M ip ip *
        path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + P iq ip * M ip ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip ip *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 24 + P iq ip * M ip iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 144 - P iq ip * M ip iq *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - P iq ip * M iq ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 18 + P iq ip * M iq ip *
        path1 R 5 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 144 - P iq ip * M iq ip *
        pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 12 + P iq ip * M iq iq *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 192 + P iq ip * M iq iq *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M iq iq *
        path1 R 5 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 192 - P iq iq * M ip ip *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P iq iq * M iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 96 - 5 * P iq iq * M iq ip *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 288 - P iq iq * M iq ip *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 18 - P iq iq * M iq ip *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 24 - P iq iq * M iq ip *
        pathSq R 3 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 12 + P iq iq * M iq iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 96 - 5 * C ip ip * C iq ip * P ip ip *
        P iq iq * ci ν ^ (4 : ℕ) / 576 - 37 * C ip ip * C iq ip * P ip iq * P iq ip * ci ν ^ (4 :
        ℕ) / 1152 -
        C ip ip * C iq iq * P ip ip * P iq ip * ci ν ^ (4 : ℕ) / 216 - 19 * C ip ip * C iq iq * P
        iq ip *
        P iq iq * ci ν ^ (4 : ℕ) / 1728 - 5 * C ip iq * C iq ip * P ip ip * P iq ip * ci ν ^ (4 :
        ℕ) / 576 + 5 *
        C ip iq * C iq ip * P iq ip * P iq iq * ci ν ^ (4 : ℕ) / 576 + 5 * C iq ip * C iq iq * P ip
        ip *
        P iq iq * ci ν ^ (4 : ℕ) / 576 + 37 * C iq ip * C iq iq * P ip iq * P iq ip * ci ν ^ (4 :
        ℕ) / 1152 +
        95 * P ip ip * P ip iq * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 1728 + P ip ip * P iq ip * P
        iq iq *
        M iq iq * ci ν ^ (4 : ℕ) / 192 - 17 * P ip iq * P iq ip * P iq iq * M iq ip * ci ν ^ (4 :
        ℕ) / 432] (R 5
        *ᵥ ((path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν / 4 +
        path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) * ci ν / 4 +
        path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) * ci ν / 4 - C ip ip *
        pathSq R 3 (rowS P 0) (colS P 0) * ci ν / 4 + C ip iq * path1 R 3 (rowS P 1) (colS P 0) *
        ci ν ^ (2 : ℕ) / 24 + C iq ip * path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P ip
        ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R 5 (rowS C 0) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip
        ip *
        path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip iq * path1 R 3 (rowS C 1) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 16 + P ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P
        iq ip *
        path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P ip iq * P iq ip *
        ci ν ^ (3 : ℕ) / 64 + 5 * C ip iq * P ip ip * P iq ip * ci ν ^ (3 : ℕ) / 96 + C ip iq * P
        iq ip *
        P iq iq * ci ν ^ (3 : ℕ) / 96 + 3 * C iq ip * P ip ip * P ip iq * ci ν ^ (3 : ℕ) / 32 + C
        iq ip *
        P ip iq * P iq iq * ci ν ^ (3 : ℕ) / 32 + C iq iq * P ip iq * P iq ip * ci ν ^ (3 : ℕ) /
        64) •
        (colS C 0) + (path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν / 6 +
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν / 6 +
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν / 6 - C ip ip *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 - C ip ip *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν / 6 + C ip iq * P iq ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ)
        / 48 +
        C iq ip * P ip ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 48 + C iq ip * P iq iq ^ (2 : ℕ) * ci ν ^ (3
        : ℕ) / 48 + C iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 24 + C iq ip *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 12 + C iq iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 + P ip ip *
        path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P ip ip *
        path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 24 + P iq ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 12 + P iq ip *
        path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 + P iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 24 - C ip ip * P ip ip * P iq ip *
        ci ν ^ (3 : ℕ) / 72 - 5 * C ip ip * P iq ip * P iq iq * ci ν ^ (3 : ℕ) / 288 + C iq ip * P
        ip ip *
        P iq iq * ci ν ^ (3 : ℕ) / 48 + 5 * C iq ip * P ip iq * P iq ip * ci ν ^ (3 : ℕ) / 96 + C
        iq iq *
        P ip ip * P iq ip * ci ν ^ (3 : ℕ) / 72 + 5 * C iq iq * P iq ip * P iq iq * ci ν ^ (3 : ℕ)
        / 288) •
        (colS C 1) + (P ip ip ^ (3 : ℕ) * ci ν ^ (3 : ℕ) / 48 + path2 R 5 3 (rowS P 0) P.toBlocks₂₂
        (colS P 0) *
        ci ν / 6 + P ip ip * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 24 + P ip ip *
        path1 R 5 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 12 + P ip iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 36 + P iq ip *
        path1 R 5 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 24 + 7 * P ip ip * P ip iq * P iq ip *
        ci ν ^ (3 : ℕ) / 288 + P ip iq * P iq ip * P iq iq * ci ν ^ (3 : ℕ) / 144) • (colS M 0) +
        (path2 R 5 3 (rowS P 1) P.toBlocks₂₂ (colS P 0) * ci ν / 8 + P ip ip ^ (2 : ℕ) * P iq ip *
        ci ν ^ (3 : ℕ) / 64 + P ip ip * path1 R 5 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P
        ip iq *
        P iq ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 128 + P iq ip * P iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) /
        192 + P iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 32 + P iq ip *
        path1 R 5 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 32 + P iq iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 48 + P ip ip * P iq ip * P iq iq *
        ci ν ^ (3 : ℕ) / 96) • (colS M 1) + (path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν
        / 2 +
        path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν / 2 +
        path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν / 2 +
        path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
        path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 +
        path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 - C ip ip *
        pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - C ip ip * pathSq R 1 (rowS P 0) (colS C 0) *
        ci ν / 2 + C ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip * path1 R 3 (rowS C 0) (colS
        P 1) *
        ci ν ^ (2 : ℕ) / 4 + C iq ip * path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip
        ip ^ (2 : ℕ) *
        M ip ip * ci ν ^ (3 : ℕ) / 16 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ)
        / 4 +
        P ip ip * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip * path1 R 5 (rowS M 0) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 + P ip ip * path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip
        ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * path1 R 3 (rowS M 1) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 + P ip iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P
        iq ip *
        path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip * path1 R 5 (rowS M 0) (colS
        P 1) *
        ci ν ^ (2 : ℕ) / 8 + P iq ip * path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip
        ip *
        path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip * path1 R 3 (rowS P 0) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 8 + M ip iq * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 - M iq
        ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq * P iq ip * ci ν ^ (3 : ℕ)
        / 32 -
        C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip * P ip ip * ci ν ^ (3
        : ℕ) / 16 +
        C ip iq * C iq ip * P iq iq * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq iq * P iq ip * ci ν ^ (3
        : ℕ) / 32 +
        C iq ip * C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * M iq ip * ci ν ^ (3
        : ℕ) / 4 -
        P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 48 - 3 * P ip iq * P iq ip * M ip ip *
        ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - P ip iq * P iq iq
        * M iq ip *
        ci ν ^ (3 : ℕ) / 4 + P iq ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 48) • (colS P 0) +
        (path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν / 4 +
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν / 4 +
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν / 4 +
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν / 4 +
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν / 4 +
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν / 4 + C ip ip ^ (2 : ℕ) * P iq ip *
        ci ν ^ (3 : ℕ) / 64 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C
        ip ip *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - C ip ip * pathSq R 1 (rowS P 1) (colS C 0) *
        ci ν / 4 + C iq ip ^ (2 : ℕ) * P ip iq * ci ν ^ (3 : ℕ) / 16 + C iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip * path1 R 3 (rowS C 1) (colS
        P 1) *
        ci ν ^ (2 : ℕ) / 8 + C iq ip * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq
        ip *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq ^ (2 : ℕ) * P iq ip * ci ν ^
        (3 : ℕ) / 64 +
        C iq iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P ip ip ^ (2 : ℕ) * M iq ip * ci ν
        ^ (3 : ℕ) / 32 +
        P ip ip * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip * path1 R 1 (rowS P 1) (colS
        M 0) *
        ci ν ^ (2 : ℕ) / 8 - P iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (3 : ℕ) / 64 - P iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - 3 * P iq iq ^ (2 : ℕ) * M iq ip *
        ci ν ^ (3 : ℕ) / 32 + P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P iq
        iq *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip * path1 R 3 (rowS P 0) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 16 - M iq ip * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M
        iq ip *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 + M iq iq * path1 R 3 (rowS P 1) (colS P 0) *
        ci ν ^ (2 : ℕ) / 24 - C ip ip * C iq ip * P ip ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * C
        iq ip *
        P iq iq * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 32 + C iq ip
        * C iq iq *
        P ip ip * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * C iq iq * P iq iq * ci ν ^ (3 : ℕ) / 32 + P
        ip ip *
        P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 16
        + P ip iq *
        P iq ip * M iq ip * ci ν ^ (3 : ℕ) / 32 - P iq ip * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 16
        + P iq ip *
        P iq iq * M iq iq * ci ν ^ (3 : ℕ) / 24) • (colS P 1) + (-C ip ip * P ip ip ^ (2 : ℕ) * ci
        ν ^ (2 : ℕ) / 8 -
        C ip ip * path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 - C ip ip * P ip iq * P iq ip *
        ci ν ^ (2 : ℕ) / 16) • (R 5 *ᵥ (colS C 0)) + (-C ip ip * path1 R 3 (rowS P 1) (colS P 0) *
        ci ν / 6 - C ip ip * P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 - C ip ip * P iq ip * P iq iq *
        ci ν ^ (2 : ℕ) / 24) • (R 5 *ᵥ (colS C 1)) + (-C ip ip * path1 R 3 (rowS C 0) (colS P 0) *
        ci ν / 2 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 - P ip ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν / 2 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
        ci ν / 2 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * ci ν / 2 - M iq ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq * P iq ip * ci ν ^ (2 : ℕ) /
        8 -
        C ip ip * C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip * P ip ip * ci ν ^ (2
        : ℕ) / 4 +
        P ip ip * P ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip * P iq ip * M ip iq * ci ν ^ (2
        : ℕ) / 8 -
        P ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4) • (R 5 *ᵥ (colS P 0)) + (C ip ip ^ (2 :
        ℕ) * P iq ip *
        ci ν ^ (2 : ℕ) / 16 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 - C ip ip *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - P iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (2 : ℕ) /
        16 -
        P iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν / 4 - P iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν / 4 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
        ci ν / 4 - P iq iq ^ (2 : ℕ) * M iq ip * ci ν ^ (2 : ℕ) / 8 - M iq ip *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - C ip ip * C iq ip * P ip ip * ci ν ^ (2 : ℕ) /
        8 -
        C ip ip * C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq iq * P iq ip * ci ν ^ (2
        : ℕ) / 16 -
        C ip iq * C iq ip * P iq ip * ci ν ^ (2 : ℕ) / 8 + P ip iq * P iq ip * M iq ip * ci ν ^ (2
        : ℕ) / 16) •
        (R 5 *ᵥ (colS P 1)) + (P ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS P 0) (colS
        P 0) *
        ci ν / 4 + P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS C 0)))
        +
        (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 + P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 + P
        iq ip *
        P iq iq * ci ν ^ (2 : ℕ) / 24) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS C 1))) +
        (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 + path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 +
        C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4)
        • (C.toBlocks₂₂ *ᵥ (R 5
        *ᵥ (colS P 0))) + (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 +
        path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq
        ip *
        P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
        ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))) + (P ip ip ^ (2 : ℕ) * ci ν ^
        (2 : ℕ) / 8 +
        path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) •
        (M.toBlocks₂₂ *ᵥ (R 7 *ᵥ (colS P 0))) + (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 +
        P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 + P iq ip * P iq iq * ci ν ^ (2 : ℕ) / 24)
        • (M.toBlocks₂₂ *ᵥ
        (R 7 *ᵥ (colS P 1))) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq
        ip *
        P ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) +
        (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
        C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip
        * P iq iq *
        ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 1))) +
        (P ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip
        iq *
        P iq ip * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS M 0))) +
        (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 + P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 + P
        iq ip *
        P iq iq * ci ν ^ (2 : ℕ) / 24) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS M 1))) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (C ip ip ^ (2 : ℕ) * P ip ip * ci ν / 2 + P ip ip *
        P ip iq * M iq ip * ci ν / 2) • (R 5 *ᵥ (R 5 *ᵥ (colS P 0))) + (C ip ip ^ (2 : ℕ) * P iq ip
        *
        ci ν / 4 + P ip iq * P iq ip * M iq ip * ci ν / 4) • (R 5 *ᵥ (R 5 *ᵥ (colS P 1))) +
        (-C ip ip * P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (colS P 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (colS P 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS C 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1)))) +
        (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))))) +
        (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))))) +
        (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))))) +
        (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))))) +
        (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) +
        (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 7 *ᵥ (P.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))))) +
        (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 7 *ᵥ (P.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))))) +
        (P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))))) +
        (P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))))) +
        (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) +
        (P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))))) +
        (P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))))) +
        (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) +
        (P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) +
        (P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) +
        (-M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) +
        (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS P 0))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (R 3
        *ᵥ (colS P 0))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 5 *ᵥ (R 5 *ᵥ (P.toBlocks₂₂
        *ᵥ
        (R 3 *ᵥ (colS P 0))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3
        *ᵥ (colS P 0)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS P 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))))) + (-C ip ip) • (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))))) + (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3
        *ᵥ (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ (R 7 *ᵥ (P.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂
        *ᵥ (R 3 *ᵥ (colS P 0))))))) + (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3
        *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ
        (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂
        *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (P.toBlocks₂₂ *ᵥ (R 3
        *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))))))

/-! ## The third-order inputs -/

variable (D : HData Y)

set_option maxHeartbeats 16000000 in
/-- **The third-order harmonic `c₃(7)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_p7
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 7 = Sum.elim ![D.Ap ip ip ^ 3 * ci D.ν ^ 3 / 48 +
        path2 D.res 5 3 (rowS D.Ap 0) D.Ap.toBlocks₂₂ (colS D.Ap 0) * ci D.ν / 6 + D.Ap ip ip *
        path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν ^ 2 / 24 + D.Ap ip ip *
        path1 D.res 5 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν ^ 2 / 12 + D.Ap ip iq *
        path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν ^ 2 / 36 + D.Ap iq ip *
        path1 D.res 5 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν ^ 2 / 24 + 7 * D.Ap ip ip * D.Ap ip iq *
        D.Ap iq ip * ci D.ν ^ 3 / 288 + D.Ap ip iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 144,
        path2 D.res 5 3 (rowS D.Ap 1) D.Ap.toBlocks₂₂ (colS D.Ap 0) * ci D.ν / 8 + D.Ap ip ip ^ 2 *
        D.Ap iq ip * ci D.ν ^ 3 / 64 + D.Ap ip ip * path1 D.res 5 (rowS D.Ap 1) (colS D.Ap 0) *
        ci D.ν ^ 2 / 16 + D.Ap ip iq * D.Ap iq ip ^ 2 * ci D.ν ^ 3 / 128 + D.Ap iq ip *
        D.Ap iq iq ^ 2 * ci D.ν ^ 3 / 192 + D.Ap iq ip * path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0) *
        ci D.ν ^ 2 / 32 + D.Ap iq ip * path1 D.res 5 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν ^ 2 / 32 +
        D.Ap iq iq * path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν ^ 2 / 48 + D.Ap ip ip *
        D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 96] (D.res 7 *ᵥ ((D.Ap ip ip ^ 2 * ci D.ν ^ 2 / 8 +
        path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν / 4 + D.Ap ip iq * D.Ap iq ip *
        ci D.ν ^ 2 / 16) • (colS D.Ap 0) + (path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν / 6 +
        D.Ap ip ip * D.Ap iq ip * ci D.ν ^ 2 / 12 + D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 2 / 24) •
        (colS D.Ap 1) + (D.Ap ip ip * ci D.ν / 2) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 5 *ᵥ
        (colS D.Ap 0))) + (D.Ap iq ip * ci D.ν / 4) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 5 *ᵥ
        (colS D.Ap 1))) + (D.Ap.toBlocks₂₂ *ᵥ (D.res 5 *ᵥ (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0))))))) := by
  have z2p7 : D.c2 7 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z2p9 : D.c2 9 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z2m7 : D.c2 (-7) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z1p7 : D.c1 7 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z1m7 : D.c1 (-7) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0p7 : (c0 7 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0m7 : (c0 (-7) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [z2p7, z2p9, z2m7, z1p7, z1m7, z0p7, z0m7]
  simp only [c2_p5 D, z2p7, z2p9, z2m7, z1p7, z1m7, z0p7, z0m7, c0_one, mulVec_elim, elim_add,
    elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci]
    module

set_option maxHeartbeats 16000000 in
/-- The conjugate of the third-order harmonic `c₃(-5)` in resolvent form
(real harmonic data). -/
@[tmio T, powerlib_foundation] theorem cj_c3_m5
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c3 (-5)) = Sum.elim ![path2 D.res 3 1 (rowS D.Ap 0) D.Ap.toBlocks₂₂ (colS D.Ap 1) *
        ci D.ν / 4 - 3 * D.Ap ip ip ^ 2 * D.Ap ip iq * ci D.ν ^ 3 / 32 + D.Ap ip ip *
        path1 D.res 1 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν ^ 2 / 8 - D.Ap ip iq ^ 2 * D.Ap iq ip *
        ci D.ν ^ 3 / 32 + D.Ap ip iq * D.Ap iq iq ^ 2 * ci D.ν ^ 3 / 32 - D.Ap ip iq *
        path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν ^ 2 / 16 + D.Ap ip iq *
        path1 D.res 1 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν ^ 2 / 16 - D.Ap ip iq *
        pathSq D.res 3 (rowS D.Ap 0) (colS D.Ap 0) * ci D.ν / 4 + D.Ap iq iq *
        path1 D.res 3 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν ^ 2 / 8 + D.Ap ip ip * D.Ap ip iq *
        D.Ap iq iq * ci D.ν ^ 3 / 16,
        D.Ap iq iq ^ 3 * ci D.ν ^ 3 / 48 +
        path2 D.res 3 1 (rowS D.Ap 1) D.Ap.toBlocks₂₂ (colS D.Ap 1) * ci D.ν / 6 - D.Ap ip iq *
        path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν ^ 2 / 36 - D.Ap ip iq *
        pathSq D.res 3 (rowS D.Ap 1) (colS D.Ap 0) * ci D.ν / 6 + D.Ap iq ip *
        path1 D.res 1 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν ^ 2 / 12 + D.Ap iq iq *
        path1 D.res 1 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν ^ 2 / 24 + D.Ap iq iq *
        path1 D.res 3 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν ^ 2 / 12 - D.Ap ip ip * D.Ap ip iq *
        D.Ap iq ip * ci D.ν ^ 3 / 18 + 7 * D.Ap ip iq * D.Ap iq ip * D.Ap iq iq * ci D.ν ^ 3 / 288]
        (D.res 5 *ᵥ ((path1 D.res 1 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν / 2 - D.Ap ip ip *
        D.Ap ip iq * ci D.ν ^ 2 / 4 + D.Ap ip iq * D.Ap iq iq * ci D.ν ^ 2 / 4) • (colS D.Ap 0) +
        (D.Ap iq iq ^ 2 * ci D.ν ^ 2 / 8 + path1 D.res 1 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν / 4 -
        D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16) • (colS D.Ap 1) + (-D.Ap ip ip * D.Ap ip iq *
        ci D.ν / 2) • (D.res 5 *ᵥ (colS D.Ap 0)) + (-D.Ap ip iq * D.Ap iq ip * ci D.ν / 4) •
        (D.res 5 *ᵥ (colS D.Ap 1)) + (D.Ap iq iq * ci D.ν / 2) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 1))) + (-D.Ap ip iq) • (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0)))) + (-D.Ap ip iq) • (D.res 5 *ᵥ (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ
        (colS D.Ap 0)))) + (D.Ap.toBlocks₂₂ *ᵥ (D.res 3 *ᵥ (D.Ap.toBlocks₂₂ *ᵥ (D.res 1 *ᵥ
        (colS D.Ap 1))))))) := by
  have hM : ∀ i j, star (D.Am i j) = D.Ap (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (D.Ap (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [c3_m5 D hC hP, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil,
      star_dot, star_mulVec_map, res_map_star, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil,
      star_dot, star_mulVec_map, res_map_star, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · rw [star_res_mulVec]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, res_map_star,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq, path2, pathW,
      List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM]
    module

set_option maxHeartbeats 16000000 in
/-- The conjugate of the third-order harmonic `c₃(5)` in resolvent form
(real harmonic data). -/
@[tmio T, powerlib_foundation] theorem cj_c3_p5
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c3 5) = Sum.elim ![-path2 D.res (-5) (-3) (rowS D.C 0) D.Am.toBlocks₂₂ (colS D.Am 1) *
        ci D.ν / 6 - path2 D.res (-3) (-3) (rowS D.Am 0) D.C.toBlocks₂₂ (colS D.Am 1) * ci D.ν / 6 -
        path2 D.res (-3) (-1) (rowS D.Am 0) D.Am.toBlocks₂₂ (colS D.C 1) * ci D.ν / 6 + D.C ip ip *
        path1 D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν ^ 2 / 36 - D.C ip iq *
        D.Am ip ip ^ 2 * ci D.ν ^ 3 / 48 - D.C ip iq * D.Am iq iq ^ 2 * ci D.ν ^ 3 / 48 +
        D.C ip iq * path1 D.res (-3) (rowS D.Am 0) (colS D.Am 0) * ci D.ν ^ 2 / 12 + D.C ip iq *
        path1 D.res (-3) (rowS D.Am 1) (colS D.Am 1) * ci D.ν ^ 2 / 24 - D.C iq ip *
        D.Am ip iq ^ 2 * ci D.ν ^ 3 / 48 - D.C iq iq *
        path1 D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν ^ 2 / 36 + D.C iq iq *
        pathSq D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν / 6 + D.Am ip ip *
        path1 D.res (-3) (rowS D.C 0) (colS D.Am 1) * ci D.ν ^ 2 / 24 + D.Am ip ip *
        path1 D.res (-1) (rowS D.Am 0) (colS D.C 1) * ci D.ν ^ 2 / 24 + D.Am ip iq *
        path1 D.res (-5) (rowS D.C 0) (colS D.Am 0) * ci D.ν ^ 2 / 24 + D.Am ip iq *
        path1 D.res (-3) (rowS D.C 1) (colS D.Am 1) * ci D.ν ^ 2 / 12 + D.Am ip iq *
        path1 D.res (-3) (rowS D.Am 0) (colS D.C 0) * ci D.ν ^ 2 / 24 + D.Am ip iq *
        path1 D.res (-1) (rowS D.Am 1) (colS D.C 1) * ci D.ν ^ 2 / 12 + D.Am iq iq *
        path1 D.res (-5) (rowS D.C 0) (colS D.Am 1) * ci D.ν ^ 2 / 12 + D.Am iq iq *
        path1 D.res (-3) (rowS D.Am 0) (colS D.C 1) * ci D.ν ^ 2 / 12 - 5 * D.C ip ip * D.Am ip ip *
        D.Am ip iq * ci D.ν ^ 3 / 288 - D.C ip ip * D.Am ip iq * D.Am iq iq * ci D.ν ^ 3 / 72 -
        D.C ip iq * D.Am ip ip * D.Am iq iq * ci D.ν ^ 3 / 48 - 5 * D.C ip iq * D.Am ip iq *
        D.Am iq ip * ci D.ν ^ 3 / 96 + 5 * D.C iq iq * D.Am ip ip * D.Am ip iq * ci D.ν ^ 3 / 288 +
        D.C iq iq * D.Am ip iq * D.Am iq iq * ci D.ν ^ 3 / 72,
        -path2 D.res (-5) (-3) (rowS D.C 1) D.Am.toBlocks₂₂ (colS D.Am 1) * ci D.ν / 4 -
        path2 D.res (-3) (-3) (rowS D.Am 1) D.C.toBlocks₂₂ (colS D.Am 1) * ci D.ν / 4 -
        path2 D.res (-3) (-1) (rowS D.Am 1) D.Am.toBlocks₂₂ (colS D.C 1) * ci D.ν / 4 + D.C ip iq *
        path1 D.res (-3) (rowS D.Am 1) (colS D.Am 0) * ci D.ν ^ 2 / 8 + D.C iq ip *
        path1 D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν ^ 2 / 24 + D.C iq iq *
        pathSq D.res (-3) (rowS D.Am 1) (colS D.Am 1) * ci D.ν / 4 + D.Am ip iq *
        path1 D.res (-5) (rowS D.C 1) (colS D.Am 0) * ci D.ν ^ 2 / 16 + D.Am ip iq *
        path1 D.res (-3) (rowS D.Am 1) (colS D.C 0) * ci D.ν ^ 2 / 16 + D.Am iq ip *
        path1 D.res (-3) (rowS D.C 0) (colS D.Am 1) * ci D.ν ^ 2 / 16 + D.Am iq ip *
        path1 D.res (-1) (rowS D.Am 0) (colS D.C 1) * ci D.ν ^ 2 / 16 + D.Am iq iq *
        path1 D.res (-3) (rowS D.C 1) (colS D.Am 1) * ci D.ν ^ 2 / 8 + D.Am iq iq *
        path1 D.res (-5) (rowS D.C 1) (colS D.Am 1) * ci D.ν ^ 2 / 8 + D.Am iq iq *
        path1 D.res (-1) (rowS D.Am 1) (colS D.C 1) * ci D.ν ^ 2 / 8 + D.Am iq iq *
        path1 D.res (-3) (rowS D.Am 1) (colS D.C 1) * ci D.ν ^ 2 / 8 - D.C ip ip * D.Am ip iq *
        D.Am iq ip * ci D.ν ^ 3 / 64 - D.C ip iq * D.Am ip ip * D.Am iq ip * ci D.ν ^ 3 / 32 - 3 *
        D.C ip iq * D.Am iq ip * D.Am iq iq * ci D.ν ^ 3 / 32 - D.C iq ip * D.Am ip ip *
        D.Am ip iq * ci D.ν ^ 3 / 96 - 5 * D.C iq ip * D.Am ip iq * D.Am iq iq * ci D.ν ^ 3 / 96 +
        D.C iq iq * D.Am ip iq * D.Am iq ip * ci D.ν ^ 3 / 64] (D.res (-5) *ᵥ
        ((-path1 D.res (-3) (rowS D.C 0) (colS D.Am 1) * ci D.ν / 4 -
        path1 D.res (-1) (rowS D.Am 0) (colS D.C 1) * ci D.ν / 4 + D.C ip ip * D.Am ip iq *
        ci D.ν ^ 2 / 16 + D.C ip iq * D.Am ip ip * ci D.ν ^ 2 / 8 + D.C ip iq * D.Am iq iq *
        ci D.ν ^ 2 / 8 - D.C iq iq * D.Am ip iq * ci D.ν ^ 2 / 16) • (colS D.Am 0) +
        (-path1 D.res (-3) (rowS D.C 1) (colS D.Am 1) * ci D.ν / 2 -
        path1 D.res (-1) (rowS D.Am 1) (colS D.C 1) * ci D.ν / 2 + D.C ip iq * D.Am iq ip *
        ci D.ν ^ 2 / 4 + D.C iq ip * D.Am ip iq * ci D.ν ^ 2 / 8) • (colS D.Am 1) +
        (-path1 D.res (-3) (rowS D.Am 0) (colS D.Am 1) * ci D.ν / 6 + D.Am ip ip * D.Am ip iq *
        ci D.ν ^ 2 / 24 + D.Am ip iq * D.Am iq iq * ci D.ν ^ 2 / 12) • (colS D.C 0) +
        (D.Am iq iq ^ 2 * ci D.ν ^ 2 / 8 - path1 D.res (-3) (rowS D.Am 1) (colS D.Am 1) *
        ci D.ν / 4 + D.Am ip iq * D.Am iq ip * ci D.ν ^ 2 / 16) • (colS D.C 1) + (D.C iq iq *
        D.Am ip iq * ci D.ν / 4) • (D.res (-5) *ᵥ (colS D.Am 0)) + (D.C iq iq * D.Am iq iq *
        ci D.ν / 2) • (D.res (-5) *ᵥ (colS D.Am 1)) + (-D.C ip iq * ci D.ν / 2) • (D.Am.toBlocks₂₂
        *ᵥ (D.res (-3) *ᵥ (colS D.Am 0))) + (-D.Am ip iq * ci D.ν / 4) • (D.Am.toBlocks₂₂ *ᵥ
        (D.res (-3) *ᵥ (colS D.C 0))) + (-D.Am iq iq * ci D.ν / 2) • (D.Am.toBlocks₂₂ *ᵥ (D.res (-3)
        *ᵥ (colS D.C 1))) + (-D.Am ip iq * ci D.ν / 4) • (D.C.toBlocks₂₂ *ᵥ (D.res (-5) *ᵥ
        (colS D.Am 0))) + (-D.Am iq iq * ci D.ν / 2) • (D.C.toBlocks₂₂ *ᵥ (D.res (-5) *ᵥ
        (colS D.Am 1))) + (-D.C iq iq) • (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (D.res (-3) *ᵥ
        (colS D.Am 1)))) + (-D.C iq iq) • (D.res (-5) *ᵥ (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ
        (colS D.Am 1)))) + (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (D.Am.toBlocks₂₂ *ᵥ (D.res (-1) *ᵥ
        (colS D.C 1))))) + (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (D.C.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ
        (colS D.Am 1))))) + (D.C.toBlocks₂₂ *ᵥ (D.res (-5) *ᵥ (D.Am.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ
        (colS D.Am 1))))))) := by
  have hM : ∀ i j, star (D.Am i j) = D.Ap (swapS i) (swapS j) := by
    intro i j
    rw [← star_star (D.Ap (swapS i) (swapS j)), hP]
    rcases i with i | i <;> rcases j with j | j <;> simp
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have sp : (swapS ip : Fin 2 ⊕ Y) = iq := rfl
  have sq : (swapS iq : Fin 2 ⊕ Y) = ip := rfl
  rw [c3_p5 D hC hP, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil,
      star_dot, star_mulVec_map, res_map_star, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, sp, sq, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil,
      star_dot, star_mulVec_map, res_map_star, toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP,
      toBlocks₂₂_map_star hM, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, r0, r1, Int.reduceNeg, neg_neg] <;> ring
  · rw [star_res_mulVec]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, res_map_star,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, sp, sq, r0, r1, Int.reduceNeg, neg_neg, path1, pathSq, path2, pathW,
      List.foldr_cons, List.foldr_nil, star_dot, star_rowS_eq hC, star_rowS_eq hP, star_rowS_eq hM]
    module

/-! ## The harmonic recursion gives the outer fourth-order harmonics -/

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-5)` in resolvent form, for every stable block** (real
harmonic data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c4_m5
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    c4 D (-5) = resC4m5 D.ν D.res D.C D.Ap D.Am := by
  have z3m7 : D.c3 (-7) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c3_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  have z2m5 : D.c2 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z1m5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z1p5 : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0m5 : (c0 (-5) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0p5 : (c0 5 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  rw [resC4m5, c4, rhs4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c3_p5 D hC hP, cj_c2_p5 D hP, z3m7, z2m5, z1m5, z1p5, z0m5, z0p5]
  simp only [c3_m5 D hC hP, c3_m3 D hC hP, z3m7, z2m5, z1m5, z1p5, z0m5, z0p5,
    c0_one, mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', h3,
    h3', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, resA3, resB3, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, ci]
    module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(5)` in resolvent form, for every stable block** (real
harmonic data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c4_p5
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    c4 D 5 = resC4p5 D.ν D.res D.C D.Ap D.Am := by
  have z2m5 : D.c2 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z1p5 : D.c1 5 = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z1m5 : D.c1 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0p5 : (c0 5 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0m5 : (c0 (-5) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  rw [resC4p5, c4, rhs4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c3_m5 D hC hP, z2m5, z1p5, z1m5, z0p5, z0m5]
  simp only [c3_p3 D hC hP, c3_p5 D hC hP, c3_p7 D hC hP, c2_p5 D, z2m5, z1p5, z1m5, z0p5, z0m5,
    c0_one, mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', h3,
    h3', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, resA3, resB3, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, ci]
    module

end powerlib.ParametricResonance.ModalSixthHarmonics
