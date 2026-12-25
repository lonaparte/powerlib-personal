import theorem.Dynamics.QPolyIdentity
import theorem.ParametricResonance.ModalFifthThirdHarmonics

/-! # Block cores toward fifth order: the fourth-order harmonics `c₄(−3)`, `c₄(−1)`, resolvent form

The fifth-order coefficients `a₅ = (lin c₄)(1)_p`, `b₅ = (lin c₄)(−1)_q` of the harmonic recursion
(`BlockAllOrdersHarmonic.aS D 5`, `bS D 5`) are pair projections of the fourth-order harmonics
`c₄(m) = BlockFourthOrderClosedForm.c4 D m`, `m = −3, −1, 1, 3`. This file evaluates `c₄(−3)`,
`c₄(−1)` for every finite stable block, with the matrix resolvents `R(m) = (jmν − A_s)⁻¹`
(`HData.res`), for real harmonic data (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`,
`σ = swapS`); `theorem/ParametricResonance/ModalFifthHarmonicsPos.lean` evaluates the other two.

* `resC4m3`, `resC4m1`: `Sum.elim ![p, q] (R(m) v)`, with `p`, `q` polynomials in the critical
  entries `X_ab` (`X = C, A₊, A₋`, `a, b ∈ {p, q}`), the critical unit `(jν)⁻¹` and path words
  `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`, `ModalFourthOrder.pathW`) through at
  most three resolvents, and `v` a combination of the vectors `L₁ ⋯ L_k colS X a` through at most
  three resolvents (`Lᵢ` a resolvent or a stable–stable block `C₂₂`, `P₂₂`, `M₂₂`), so that `y`
  crosses at most four resolvents. Each monomial carries four inverse frequencies (`(jν)⁻¹` or a
  resolvent).
* `c4_m3`, `c4_m1`: `c₄(m)` is that vector; proof by the recursion `c₄(m) = solve m (rhs₄ m)`, the
  third-order harmonics of `ModalFourthOrder` and `ModalFifthThirdHarmonics`, and `ring`,
  `module`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite), any real `A_s` and any `ν`
  (Lean's matrix inverse, as in `ModalThirdOrder`), real harmonic data.
* Used by `theorem/ParametricResonance/ModalFifthOrder.lean` (`a₅`, `b₅`, the fifth-order
  verdict), `ModalFifthExpandedA`, `ModalFifthExpandedB`, `ModalFifthModes`, `ModalSixthModes`
  and `ModalSixthOrder`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fifth order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ModalFourthOrder.lean`, Scope); symbolic
evaluation of the harmonic recursion with non-commuting path words (checked numerically outside
the library against a direct recursion, `|Y| = 3`, random real harmonic data; proved here by
`ring` and `module`); `ModalFourthOrder.c3_m3`, `ModalFifthThirdHarmonics.cj_resC3m3`
(`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalFifthThirdHarmonics.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `resC4m3`, `resC4m1` — the fourth-order harmonics in resolvent form (definitions).
* `c4_m3`, `c4_m1` — the harmonic recursion gives them.

Corrections.
None: an extension (the fourth-order harmonics of `ModalFourthOrder`'s third-order ones).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthHarmonicsNeg

open Matrix Complex
open BlockThirdOrderClosedForm
open BlockFourthOrderClosedForm (c4 rhs4)
open ModalThirdOrder
open ModalFourthOrder
open ModalFifthThirdHarmonics

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The fourth-order harmonics in resolvent form -/

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-3)` in resolvent form**: `p`, `q` polynomials in the
critical entries, `(jν)⁻¹` and path words through at most three resolvents; `y = R(-3) v`,
`v` through at most three resolvents. -/
def resC4m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 4 - pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 4 - pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 4 - pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν /
        4 +
      C ip ip * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 4 +
      C ip ip * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 +
      C ip ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 4 +
      C ip ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 4 + C ip ip *
      pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 + C ip ip *
      pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 - 5 * C ip iq ^ (2
        : ℕ) *
      M iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 + C ip iq * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂
        (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 + C ip iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^
        (2 : ℕ) / 8 +
      C ip iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip ^
        (2 : ℕ) *
      M ip iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - C iq ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂
        (colS M 1) *
      ci ν ^ (2 : ℕ) / 8 - C iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν ^
        (2 : ℕ) / 8 -
      C iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      M ip ip ^ (3 : ℕ) * ci ν ^ (4 : ℕ) / 48 - P ip ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂
        (colS M 0) *
      ci ν ^ (2 : ℕ) / 8 + P ip ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) *
      ci ν ^ (2 : ℕ) / 24 + P ip iq * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) *
      ci ν ^ (2 : ℕ) / 16 - P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2
        : ℕ) / 16 +
      3 * M ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip ^ (2
        : ℕ) *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + 3 * M ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip ^ (2 : ℕ) *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + M ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M ip iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
      pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
      pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 4 + M iq ip *
      pathW (rowS C 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
      pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 + M iq ip *
      pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 4 + M iq ip *
      pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 4 + M iq ip *
      pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
      pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 + M iq ip *
      pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 + M iq ip *
      pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
      pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 4 + M iq ip *
      pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 4 -
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 +
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 +
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16
        +
      path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-3) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 16
        -
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16
        +
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 +
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 +
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 +
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 -
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 +
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16
        -
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16
        +
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16
        -
      path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 +
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 +
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 +
      C ip ip * C ip iq * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip ip * C ip
        iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip ip * C iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C ip ip * C iq ip *
      pathSq R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M ip ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M ip ip *
      pathSq R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M ip ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M ip ip *
      pathSq R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip ^ (2 : ℕ) * M ip iq * M iq
        ip *
      ci ν ^ (4 : ℕ) / 256 + C ip ip * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 64 +
      C ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + C ip ip * M ip iq
        *
      pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 64 + C ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip * M iq ip * pathW (rowS C
        0)
      [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R (-1),
      R (-1), R (-1)] (colS C 1) * ci ν / 4 + C ip iq * C iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (4 :
        ℕ) / 64 + 3 *
      C ip iq * C iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - C ip iq * C iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip *
      path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + 3 * C ip iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + 3 * C ip iq * M ip ip *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + 3 * C ip iq * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + 3 * C ip iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C ip iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + 3 * C ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C iq ip * C iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * M ip ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip iq *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip iq *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M iq iq *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip * M iq iq *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C iq iq ^ (2 : ℕ) * M ip iq * M iq
        ip *
      ci ν ^ (4 : ℕ) / 256 - C iq iq * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 64 -
      C iq iq * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 - C iq iq * M iq ip
        *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - C iq iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + C iq iq * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + C iq iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - C iq iq * M iq ip * pathW (rowS C
        0)
      [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 4 - C iq iq * M iq ip * pathW (rowS M 0) [R (-1),
      R (-1), R (-1)] (colS C 1) * ci ν / 4 + P ip ip * M ip ip * path1 R 1 (rowS M 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ)
        / 24 -
      P ip ip * M ip ip * path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - P ip ip * M ip
        iq *
      path1 R 1 (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - P ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + 5 * P ip ip * M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 288 - P ip ip * M iq ip *
      pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 24 + 3 * P ip iq * M ip ip ^ (2 : ℕ)
        * M iq ip *
      ci ν ^ (4 : ℕ) / 32 - P ip iq * M ip ip * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ)
        / 16 -
      P ip iq * M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip
        iq *
      M iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - P ip iq * M iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (4 :
        ℕ) / 32 - P ip iq *
      M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - P ip iq * M iq ip *
      pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - P ip iq * M iq ip * pathW (rowS M
        0)
      [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 4 - P ip iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip ip ^ (2 : ℕ) * M ip
        iq *
      ci ν ^ (4 : ℕ) / 64 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) /
        32 +
      P iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip *
      M ip iq ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 256 - P iq ip * M ip iq * M iq iq ^ (2 : ℕ)
        * ci ν ^ (4 : ℕ) / 128 -
      P iq ip * M ip iq * path1 R 1 (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 + P iq ip * M ip iq
        *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - P iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + M ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + M ip ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * M ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + 3 * M ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + 3 * M ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - M ip ip * M iq ip *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip iq * M iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + M ip iq * M iq ip *
      path1 R (-3) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 64 + M ip iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 64 + M ip iq * M iq ip *
      path1 R (-5) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - M ip iq * M iq ip *
      pathSq R (-3) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq * M iq ip *
      pathSq R (-5) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 + M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 - M ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + 3 * M iq ip * M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - M iq ip * M iq iq *
      pathSq R (-3) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - M iq ip * M iq iq *
      pathSq R (-1) (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - M iq ip * M iq iq *
      pathSq R (-5) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - 11 * C ip ip * C ip iq * M ip ip *
      M iq ip * ci ν ^ (4 : ℕ) / 128 + 3 * C ip ip * C ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) /
        128 - 5 *
      C ip ip * C iq ip * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 128 + 3 * C ip ip * C iq ip * M ip
        iq *
      M iq iq * ci ν ^ (4 : ℕ) / 128 + C ip ip * C iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 128
        - 3 *
      C ip iq * C iq ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 64 + 11 * C ip iq * C iq iq * M ip
        ip *
      M iq ip * ci ν ^ (4 : ℕ) / 128 - 3 * C ip iq * C iq iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) /
        128 + 5 *
      C iq ip * C iq iq * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 128 - 3 * C iq ip * C iq iq * M ip
        iq *
      M iq iq * ci ν ^ (4 : ℕ) / 128 + P ip ip * M ip ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 288
        - 5 *
      P ip ip * M ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 144 - P ip iq * M ip ip * M iq ip *
      M iq iq * ci ν ^ (4 : ℕ) / 16 + P iq ip * M ip ip * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 32
        + P iq iq *
      M ip iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 32,
        -pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
        ci ν / 2 - pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
        R (-1)] (colS M 0) * ci ν / 2 - pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1),
        M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
        C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - pathW (rowS M 1) [R (-1), C.toBlocks₂₂,
        R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
        R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
        M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
        P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - pathW (rowS M 1) [R (-1), P.toBlocks₂₂,
        R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - pathW (rowS P 1) [R (-5),
        M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - C ip ip ^ (2 : ℕ) *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip ^ (2 : ℕ) *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip ^ (2 : ℕ) *
        pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 + C ip ip * pathW (rowS C 1)
        [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + C ip ip * pathW (rowS C 1)
        [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + C ip ip * pathW (rowS M 1)
        [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + C ip ip * pathW (rowS M 1)
        [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 + C ip ip * pathW (rowS M 1) [R (-1),
        R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + C ip ip * pathW (rowS M 1) [R (-1),
        R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 + C iq ip ^ (2 : ℕ) *
        path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip *
        path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 - C iq ip *
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C iq ip *
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq ^ (2 : ℕ) *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq *
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip * M ip ip
        ^ (3 : ℕ) *
        ci ν ^ (4 : ℕ) / 96 - P iq ip * M iq iq ^ (3 : ℕ) * ci ν ^ (4 : ℕ) / 32 + P iq ip *
        path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 12 - P iq ip *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip ^ (2 :
        ℕ) *
        path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip ^ (2 : ℕ) *
        path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip ^ (2 : ℕ) *
        path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip *
        path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
        path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
        path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip ^ (2 :
        ℕ) *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 + M iq ip ^ (2 : ℕ) *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + M iq ip ^ (2 : ℕ) *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 4 - M iq ip ^ (2 : ℕ) *
        pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip ^ (2 : ℕ) *
        pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip ^ (2 : ℕ) *
        pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
        pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
        pathW (rowS C 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
        pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
        pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
        pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 + M iq ip *
        pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
        pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
        pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 + M iq ip *
        pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
        pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
        pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 -
        M iq iq ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - M iq iq ^ (2 :
        ℕ) *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - M iq iq ^ (2 : ℕ) *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - M iq iq *
        path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
        path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
        path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
        path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
        path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq iq *
        path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        4 +
        path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 -
        path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) /
        4 +
        path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 +
        path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 +
        path1 R (-3) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) /
        8 +
        path1 R (-3) (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        4 +
        path1 R (-3) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) /
        8 +
        path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        8 -
        path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 +
        path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 -
        path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
        path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) /
        4 +
        path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        4 +
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 -
        C ip ip * C iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32 + C ip ip * C iq ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip ip * C iq ip *
        pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip ip * C iq ip *
        pathSq R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq iq *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) * M ip ip * M
        iq ip *
        ci ν ^ (4 : ℕ) / 16 + C ip ip * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 8 +
        C ip ip * M ip ip * path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M
        ip ip *
        pathSq R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M ip ip *
        pathSq R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip ^ (2 : ℕ) * M iq ip * M
        iq iq *
        ci ν ^ (4 : ℕ) / 16 + C ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 8 -
        C ip ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M
        iq ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip *
        pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip *
        pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M iq ip *
        pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip *
        pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M iq ip * pathW (rowS
        C 1)
        [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 2 - C ip ip * M iq ip * pathW (rowS M 1)
        [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 - C ip ip * M iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq iq *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M iq iq *
        pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq iq *
        pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - 3 * C ip iq * C iq ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * M iq ip *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + C ip iq * M iq ip *
        path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + C ip iq * M iq ip *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 + C ip iq * M iq ip *
        path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
        pathSq R (-3) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * M iq ip *
        pathSq R (-1) (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq * M ip ip ^ (2
        : ℕ) *
        ci ν ^ (4 : ℕ) / 32 - C iq ip * C iq iq * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 16 - 5 *
        C iq ip ^ (2 : ℕ) * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 64 - C iq ip * M ip ip *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip ip *
        path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
        path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip ip *
        path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
        pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip ip *
        pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + 7 * C iq ip ^ (2 : ℕ) * M ip iq
        * M iq iq *
        ci ν ^ (4 : ℕ) / 64 + 3 * C iq ip * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^
        (3 : ℕ) / 32 +
        C iq ip * M ip iq * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + 3 * C iq ip *
        M ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip iq *
        path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq ip *
        path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + 3 * C iq ip * M iq ip *
        path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M iq ip *
        path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + 3 * C iq ip * M iq ip *
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M iq ip *
        pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * M iq ip *
        pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip * M iq iq *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
        path1 R (-1) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
        path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq iq *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
        path1 R 1 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq iq *
        pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M iq iq *
        pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) * M ip ip * M
        iq ip *
        ci ν ^ (4 : ℕ) / 16 - C iq iq * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 8 -
        C iq iq * M ip ip * path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq ^ (2
        : ℕ) *
        M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 16 - C iq iq * M iq ip * path1 R (-1) (rowS C 0) (colS
        M 0) *
        ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 :
        ℕ) / 8 -
        C iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq
        ip *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip * pathW (rowS C
        1)
        [R (-3), R (-3), R (-3)] (colS M 1) * ci ν / 2 - C iq iq * M iq ip * pathW (rowS M 1)
        [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 + C iq iq * M iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq iq *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M ip ip ^ (2 : ℕ) * M iq
        ip *
        ci ν ^ (4 : ℕ) / 32 - P ip ip * M ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 64 - P ip ip
        * M iq ip *
        M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 16 + P ip ip * M iq ip * path1 R 1 (rowS M 0) (colS M
        0) *
        ci ν ^ (3 : ℕ) / 8 - P ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 16 -
        P ip ip * M iq ip * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M
        iq iq *
        path1 R 1 (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M ip ip * M iq ip ^ (2 :
        ℕ) *
        ci ν ^ (4 : ℕ) / 4 - P ip iq * M iq ip ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 4 - P ip iq
        * M iq ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip * pathW (rowS
        M 1)
        [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 - P iq ip * M ip ip ^ (2 : ℕ) * M iq iq *
        ci ν ^ (4 : ℕ) / 32 + P iq ip * M ip ip * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 16 - P iq ip
        * M ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip ip *
        path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 24 + P iq ip * M ip ip *
        path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - 5 * P iq ip * M ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq *
        pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P iq ip * M iq ip *
        path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq ip *
        path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 18 - P iq ip * M iq ip *
        pathSq R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 12 + P iq ip * M iq iq *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M iq iq *
        path1 R 1 (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M ip ip ^ (2 : ℕ) * M
        iq ip *
        ci ν ^ (4 : ℕ) / 64 - P iq iq * M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 16 +
        P iq iq * M ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32 + 3 * P iq iq * M iq ip * M iq
        iq ^ (2 : ℕ) *
        ci ν ^ (4 : ℕ) / 64 - P iq iq * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 32 + 3 *
        P iq iq * M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M
        iq ip *
        pathSq R (-1) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq * M iq ip *
        pathSq R (-3) (rowS M 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq * M iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - M ip ip * M iq ip *
        path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
        path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
        path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - M ip ip * M iq ip *
        path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - M ip ip * M iq ip *
        path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
        path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq iq *
        path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq iq *
        path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq iq *
        path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + M ip iq * M iq ip *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + 3 * M ip iq * M iq ip *
        path1 R (-3) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq ip *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + 3 * M ip iq * M iq ip *
        path1 R (-1) (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq ip *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + 3 * M ip iq * M iq ip *
        path1 R (-5) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
        pathSq R (-3) (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq * M iq ip *
        pathSq R (-1) (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip iq * M iq ip *
        pathSq R (-5) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 - M iq ip * M iq iq *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - M iq ip * M iq iq *
        path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + M iq ip * M iq iq *
        path1 R (-3) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - M iq ip * M iq iq *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - M iq ip * M iq iq *
        path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + M iq ip * M iq iq *
        path1 R (-1) (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - M iq ip * M iq iq *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - M iq ip * M iq iq *
        path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + M iq ip * M iq iq *
        path1 R (-5) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 + M iq ip * M iq iq *
        pathSq R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq *
        pathSq R (-3) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip * M iq iq *
        pathSq R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq *
        pathSq R (-1) (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip * M iq iq *
        pathSq R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq *
        pathSq R (-5) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C iq ip * M ip ip * M
        iq iq *
        ci ν ^ (4 : ℕ) / 16 + 3 * C ip ip * C iq ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 128 - C
        ip ip *
        C iq iq * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 8 + C ip ip * C iq iq * M iq ip * M iq iq *
        ci ν ^ (4 : ℕ) / 8 - 3 * C ip iq * C iq ip * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 64 + 7
        * C ip iq *
        C iq ip * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 - C iq ip * C iq iq * M ip ip * M iq iq *
        ci ν ^ (4 : ℕ) / 16 - 3 * C iq ip * C iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 128 + P
        iq ip *
        M ip ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 576 - P iq ip * M ip iq * M iq ip * M iq iq *
        ci ν ^ (4 : ℕ) / 576 - P iq iq * M ip ip * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 32] (R (-3)
        *ᵥ
        ((-path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν / 4 -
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
        ci ν ^ (3 : ℕ) / 64 + C ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M
        iq ip *
        M iq iq * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C
        iq ip *
        M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) /
        64) •
        (colS C 0) + (-path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν / 2 -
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
        M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 8) • (colS C
        1) +
        (-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
        path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν / 2 -
        path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 -
        path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 -
        path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 -
        path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν / 2 + C ip ip *
        pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + C ip ip *
        pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
        ci ν ^ (2 : ℕ) / 4 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq
        ip *
        path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip * M ip ip ^ (2 : ℕ) * ci ν ^
        (3 : ℕ) / 16 -
        P ip ip * path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
        path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip * path1 R 1 (rowS C 0) (colS
        C 0) *
        ci ν ^ (2 : ℕ) / 4 + M ip ip * path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M
        ip ip *
        path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip * path1 R 3 (rowS M 0) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M
        ip ip *
        path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq * path1 R 3 (rowS M 1) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 - M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M
        iq ip *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + M iq ip *
        pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 + M iq ip *
        pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * M iq ip *
        ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip
        * M iq iq *
        ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip * C iq iq
        * M ip iq *
        ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip
        * M iq ip *
        ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 + P iq ip * M ip ip
        * M ip iq *
        ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 16) • (colS M 0) + (-M
        ip ip ^ (3 : ℕ) *
        ci ν ^ (3 : ℕ) / 48 - path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) * ci ν / 6 + M
        ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 24 + M ip ip *
        path1 R (-3) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 12 - M iq ip *
        path1 R (-3) (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 36 + M iq ip *
        pathSq R (-3) (rowS M 0) (colS M 1) * ci ν / 6 - 7 * M ip ip * M ip iq * M iq ip *
        ci ν ^ (3 : ℕ) / 288 + M ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 18) • (colS P 0) +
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
        ci ν ^ (3 : ℕ) / 16) • (colS P 1) + (-C ip ip * M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + C
        ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + M ip iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 4 + M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
        ci ν / 4 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + M iq ip *
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - C ip iq * M ip ip * M iq ip * ci ν ^ (2 :
        ℕ) / 8 -
        C ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq ip * M ip ip * M ip iq * ci ν ^ (2
        : ℕ) / 8 +
        C iq ip * M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * M ip iq * M iq ip * ci ν ^ (2
        : ℕ) / 16) •
        (R (-3) *ᵥ (colS C 0)) + (C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 -
        C ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (2
        : ℕ) / 4 + M iq ip *
        path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + M iq ip *
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + M iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 2 + M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
        ci ν / 2 - C ip ip * M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip * M iq iq *
        ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip ip * M iq iq * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 8) • (R (-3) *ᵥ (colS C 1)) + (C ip ip * path1 R (-1) (rowS C 0) (colS M
        0) *
        ci ν / 2 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 + C ip iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
        ci ν / 2 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν / 2 + M ip ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
        ci ν / 2 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + M iq ip *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
        ci ν / 2 + C ip ip * C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * M iq iq *
        ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip * M ip iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 8 + P ip iq * M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip
        * M iq iq *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M ip ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + P iq iq * M ip iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 4) • (R (-3) *ᵥ (colS M 0)) +
        (-path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) -
        path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) -
        path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) -
        path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) -
        path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) -
        path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) + C ip ip *
        pathSq R (-1) (rowS C 1) (colS M 0) + C ip ip * pathSq R 1 (rowS M 1) (colS C 0) + M iq ip *
        pathSq R (-1) (rowS C 1) (colS C 1) + M iq ip * pathSq R 1 (rowS M 1) (colS P 1) + M iq ip *
        pathSq R (-3) (rowS P 1) (colS M 1) + C iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - C iq ip *
        path1 R (-1) (rowS C 1) (colS M 1) * ci ν / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) * ci ν / 2 - P ip ip *
        path1 R 1 (rowS M 1) (colS M 0) * ci ν / 2 - P iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) /
        8 -
        P iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + P iq ip * path1 R (-1) (rowS M 0) (colS
        M 0) *
        ci ν / 4 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) * ci ν / 4 + P iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip *
        path1 R (-1) (rowS C 1) (colS C 0) * ci ν / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
        ci ν / 2 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * ci ν / 2 - M iq iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) *
        ci ν / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 + C ip ip * C iq ip *
        M iq iq * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip
        * C iq iq *
        M iq iq * ci ν ^ (2 : ℕ) / 4 - P ip ip * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 + P iq ip
        * M ip ip *
        M iq iq * ci ν ^ (2 : ℕ) / 4 + P iq ip * M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16 - P iq iq
        * M ip ip *
        M iq ip * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 2) • (R (-3)
        *ᵥ
        (colS M 1)) + (M iq ip * path1 R (-3) (rowS M 0) (colS M 1) * ci ν / 6 - M ip ip * M ip iq *
        M iq ip * ci ν ^ (2 : ℕ) / 24 - M ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 12) • (R
        (-3) *ᵥ
        (colS P 0)) + (-M ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 16 - M iq ip * M iq iq ^ (2
        : ℕ) *
        ci ν ^ (2 : ℕ) / 8 + M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * ci ν / 4) • (R (-3) *ᵥ
        (colS P 1)) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS M 0) (colS M 0)
        * ci ν / 4 -
        M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0))) +
        (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 -
        M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1))) +
        (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4)
        •
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq
        ip *
        M ip iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4)
        • (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS P 1))) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS M 0)
        (colS M 0) *
        ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M
        0))) +
        (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 -
        M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1))) + (-C ip
        ip *
        M ip iq * M iq ip * ci ν / 4 - C iq iq * M ip iq * M iq ip * ci ν / 4) • (R (-3) *ᵥ (R (-3)
        *ᵥ (colS C 0))) + (-C ip ip * M iq ip * M iq iq * ci ν / 2 - C iq iq * M iq ip * M iq iq *
        ci ν / 2) • (R (-3) *ᵥ (R (-3) *ᵥ (colS C 1))) + (-C ip ip ^ (2 : ℕ) * M ip ip * ci ν / 2 -
        C ip ip * C ip iq * M iq ip * ci ν / 2 - C ip iq * C iq iq * M iq ip * ci ν / 2 - P ip iq *
        M ip ip * M iq ip * ci ν / 2) • (R (-3) *ᵥ (R (-3) *ᵥ (colS M 0))) + (C ip ip *
        path1 R (-1) (rowS C 1) (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) + C iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) + C iq iq * path1 R 1 (rowS M 1) (colS C 0) + M iq ip *
        path1 R 1 (rowS C 0) (colS C 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) + M iq ip *
        path1 R 3 (rowS M 0) (colS P 0) + M iq ip * path1 R 1 (rowS M 1) (colS P 1) + M iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) -
        C ip ip * C iq ip * M ip ip * ci ν / 2 + C ip ip * C iq ip * M iq iq * ci ν / 2 - C iq ip *
        C iq iq * M ip ip * ci ν / 2 + C iq ip * C iq iq * M iq iq * ci ν / 2) • (R (-3) *ᵥ (R (-3)
        *ᵥ (colS M 1))) + (M ip iq * M iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS C 0)))) + (M iq ip * M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS C 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 0)))) +
        (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip *
        ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 0)))) +
        (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip *
        ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS P 0)))) + (M iq ip * M iq iq * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS P 1)))) + (M ip iq * M iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (R (-5) *ᵥ
        (colS M 0)))) + (M iq ip * M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (R (-5) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS C 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS C 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R (-3) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) + (C ip ip * M ip ip *
        ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) +
        C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) -
        path1 R 3 (rowS M 0) (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip *
        ci ν / 2 - P iq ip * M ip iq * ci ν / 4) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))) + (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R (-3) *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R (-3) *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (colS M 1)))) + (-C ip ip ^ (2 : ℕ) * M iq ip - C iq iq ^ (2 :
        ℕ) *
        M iq ip - P ip iq * M iq ip ^ (2 : ℕ) - C ip ip * C iq iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ
        (R (-3) *ᵥ (colS M 1)))) + (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂
        *ᵥ (R (-3) *ᵥ (colS M 0))))) + (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-3)
        *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))))) + (-M ip ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (C iq ip *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) +
        (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) +
        (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) +
        (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) +
        (-M ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))))) + (-M ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (-M ip ip * ci ν / 2) •
        (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) + (C ip ip *
        M iq ip + C iq iq * M iq ip) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C ip ip * M iq ip + C iq iq *
        M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C ip ip *
        M iq ip + C iq iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R (-3) *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-M iq ip) •
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) +
        (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) •
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) +
        (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS C 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂
        *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (R (-5) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (R (-3) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) •
        (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) +
        (-M iq ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (R (-3) *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) +
        (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0))))))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) +
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-5) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))))))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-1)` in resolvent form**: `p`, `q` polynomials in the
critical entries, `(jν)⁻¹` and path words through at most three resolvents; `y = R(-1) v`,
`v` through at most three resolvents. -/
def resC4m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
      ci ν / 2 - pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
      ci ν / 2 - C ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν /
        2 -
      C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) * ci ν / 2 + C ip ip *
      pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + C ip ip *
      pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 + C ip ip *
      pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + C ip ip *
      pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 + C ip ip *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 + C ip ip *
      pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 + C ip ip *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + C ip ip *
      pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 + C ip ip *
      pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 + C ip ip *
      pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 + C ip ip *
      pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 + C ip ip *
      pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - C ip iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 - P ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
      pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
      pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 + M iq ip *
      pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
      pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
      pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 + M iq ip *
      pathW (rowS C 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 + M iq ip *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
      pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 + M iq ip *
      pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
      pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
      pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 + M iq ip *
      pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 + M iq ip *
      pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 -
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 +
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 -
      path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
      path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 -
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 +
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
      path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 +
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 +
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 -
      path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 +
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 +
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 +
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 +
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 +
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 -
      C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * ci ν ^ (4 : ℕ) / 16 + C ip ip * C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * C ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip ^ (2 : ℕ) * C iq ip * M ip iq
        *
      ci ν ^ (4 : ℕ) / 16 + C ip ip * C iq ip * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ)
        / 8 +
      C ip ip * C iq ip * path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip *
      pathSq R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C iq ip *
      pathSq R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip ip *
      pathSq R 1 (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip ip * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C ip ip * P iq ip *
      pathSq R 1 (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip ip * M ip ip *
      pathSq R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M ip ip *
      pathSq R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M ip ip *
      pathSq R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip ip *
      pathSq R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip ip *
      pathSq R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M ip ip *
      pathSq R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip iq *
      pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip iq *
      pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip * pathW (rowS C 0)
      [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 - C ip ip * M iq ip * pathW (rowS M 0) [R 1,
      R 1, R 1] (colS P 1) * ci ν / 2 - C ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
      R (-3)] (colS M 1) * ci ν / 2 + C ip iq * C iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (4 : ℕ) / 16 +
      C ip iq ^ (2 : ℕ) * C iq ip * M iq ip * ci ν ^ (4 : ℕ) / 16 - C ip iq * C iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip iq * C iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq iq ^ (2 : ℕ) * M iq ip
        *
      ci ν ^ (4 : ℕ) / 16 - C ip iq * C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ)
        / 8 -
      C ip iq * C iq iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * P ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip iq * M iq ip ^ (2 :
        ℕ) *
      ci ν ^ (4 : ℕ) / 4 - C ip iq * P iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32 - C ip iq
        * P iq ip *
      path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M ip ip *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip ip *
      path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M ip ip *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M ip ip *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M ip ip *
      path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - C ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * C iq iq ^ (2 : ℕ) * M ip
        iq *
      ci ν ^ (4 : ℕ) / 16 - C iq ip * C iq iq * path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ)
        / 8 -
      C iq ip * C iq iq * path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip ip *
      path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq * M ip ip ^ (2 :
        ℕ) *
      ci ν ^ (4 : ℕ) / 32 + C iq ip * P ip iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 8 - C iq ip
        * P ip iq *
      path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq ip * M ip iq ^ (2 :
        ℕ) *
      ci ν ^ (4 : ℕ) / 16 - C iq ip * P iq iq * path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) /
        16 -
      C iq ip * M ip ip * path1 R 1 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
      path1 R (-1) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip iq *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M iq iq *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M iq iq *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq iq * M iq ip * pathW (rowS C
        0)
      [R (-1), R (-1), R (-1)] (colS C 1) * ci ν / 2 - C iq iq * M iq ip * pathW (rowS M 0) [R 1,
      R 1, R 1] (colS P 1) * ci ν / 2 - C iq iq * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
      R (-3)] (colS M 1) * ci ν / 2 - P ip ip * M ip ip * path1 R 1 (rowS C 0) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip ip * M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ)
        / 16 -
      P ip ip * M ip ip * path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip
        ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip ip *
      path1 R 3 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + 3 * P ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + 3 * P ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M ip iq *
      path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + 3 * P ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + 3 * P ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P ip ip * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P ip ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P ip iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M ip ip *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip * pathW (rowS C
        0)
      [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
      R 1, R 1] (colS C 0) * ci ν / 2 + P ip iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4
        - P iq ip *
      M ip ip * path1 R 1 (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P iq ip * M ip ip *
      path1 R 3 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
      path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip iq *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
      path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P iq ip * M ip iq *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq ip *
      pathSq R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M ip ip * M iq ip *
      pathSq R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + 3 * M ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + 3 * M ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - M ip iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq * M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq * M iq ip *
      pathSq R (-3) (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq * M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M ip iq * M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + M iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + M iq ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - M iq ip * M iq iq *
      pathSq R (-1) (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq *
      pathSq R (-3) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C ip iq * C iq ip * M iq
        iq *
      ci ν ^ (4 : ℕ) / 8 + C ip ip * C ip iq * C iq iq * M iq ip * ci ν ^ (4 : ℕ) / 8 + C ip ip * C
        iq ip *
      C iq iq * M ip iq * ci ν ^ (4 : ℕ) / 8 + C ip ip * P ip ip * M ip iq * M iq ip * ci ν ^ (4 :
        ℕ) / 128 -
      3 * C ip ip * P iq ip * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 64 + 3 * C ip ip * P iq ip * M
        ip iq *
      M iq iq * ci ν ^ (4 : ℕ) / 64 - C ip iq * C iq ip * C iq iq * M iq iq * ci ν ^ (4 : ℕ) / 8
        + C ip iq *
      P ip ip * M ip ip * M iq ip * ci ν ^ (4 : ℕ) / 64 - 9 * C ip iq * P ip ip * M iq ip * M iq iq
        *
      ci ν ^ (4 : ℕ) / 64 + C ip iq * P iq ip * M ip ip * M iq iq * ci ν ^ (4 : ℕ) / 32 + 3 * C ip
        iq *
      P iq ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 64 - C ip iq * P iq iq * M ip ip * M iq ip *
      ci ν ^ (4 : ℕ) / 16 + C ip iq * P iq iq * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 8 - 3 * C iq
        ip * P ip ip *
      M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 64 + C iq ip * P ip ip * M ip iq * M iq iq * ci ν ^ (4 :
        ℕ) / 64 -
      3 * C iq ip * P ip iq * M ip ip * M iq iq * ci ν ^ (4 : ℕ) / 16 - 17 * C iq ip * P ip iq * M
        ip iq *
      M iq ip * ci ν ^ (4 : ℕ) / 64 - C iq ip * P iq iq * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 32
        - C iq ip *
      P iq iq * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 32 - C iq iq * P ip ip * M ip iq * M iq ip *
      ci ν ^ (4 : ℕ) / 128 + 3 * C iq iq * P iq ip * M ip ip * M ip iq * ci ν ^ (4 : ℕ) / 64 - 3
        * C iq iq *
      P iq ip * M ip iq * M iq iq * ci ν ^ (4 : ℕ) / 64,
        0] (R (-1) *ᵥ ((-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
        path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν / 2 -
        path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 -
        path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 -
        path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 -
        path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν / 2 + C ip ip *
        pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + C ip ip *
        pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
        ci ν ^ (2 : ℕ) / 4 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq
        ip *
        path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip * M ip ip ^ (2 : ℕ) * ci ν ^
        (3 : ℕ) / 16 -
        P ip ip * path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
        path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip * path1 R 1 (rowS C 0) (colS
        C 0) *
        ci ν ^ (2 : ℕ) / 4 + M ip ip * path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M
        ip ip *
        path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip * path1 R 3 (rowS M 0) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M
        ip ip *
        path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip iq * path1 R 3 (rowS M 1) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 - M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M
        iq ip *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + M iq ip *
        pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 + M iq ip *
        pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * M iq ip *
        ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip
        * M iq iq *
        ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip * C iq iq
        * M ip iq *
        ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip
        * M iq ip *
        ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 + P iq ip * M ip ip
        * M ip iq *
        ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 16) • (colS C 0) +
        (path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν / 2 +
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν / 2 +
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν / 2 +
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν / 2 +
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν / 2 + C ip ip ^ (2 : ℕ) * C iq ip *
        ci ν ^ (3 : ℕ) / 8 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip
        ip *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
        ci ν / 2 - C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip iq *
        C iq ip ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq ^ (2 : ℕ) * ci ν ^ (3 : ℕ) / 8
        - C iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip * path1 R 1 (rowS C 1) (colS
        C 1) *
        ci ν ^ (2 : ℕ) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C iq
        ip *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq * path1 R 3 (rowS M 1) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 + C iq iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P
        ip ip *
        path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip * path1 R 3 (rowS M 1) (colS
        C 0) *
        ci ν ^ (2 : ℕ) / 4 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P
        iq ip *
        path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS
        C 0) *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P iq
        iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip * path1 R 1 (rowS C 1) (colS
        P 0) *
        ci ν ^ (2 : ℕ) / 4 - M ip ip * path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M
        iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS
        P 1) *
        ci ν ^ (2 : ℕ) / 4 + M iq ip * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq
        ip *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - M iq ip *
        pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 + M iq iq * path1 R 3 (rowS C 1) (colS P 0) *
        ci ν ^ (2 : ℕ) / 8 + M iq iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip
        ip *
        C iq ip * C iq iq * ci ν ^ (3 : ℕ) / 4 - C ip ip * P ip ip * M iq ip * ci ν ^ (3 : ℕ) / 8
        + C ip ip *
        P iq ip * M ip ip * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * P iq ip * M iq iq * ci ν ^ (3 : ℕ) /
        32 +
        C ip ip * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq ip * M iq ip * ci ν ^ (3
        : ℕ) / 16 +
        C iq ip * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq * M iq ip * ci ν ^ (3
        : ℕ) / 4 -
        3 * C iq ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq * M ip ip *
        ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq iq * M iq iq * ci ν ^ (3 : ℕ) / 16 + C iq iq * P ip ip
        * M iq ip *
        ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq ip * M ip ip * ci ν ^ (3 : ℕ) / 8 + 3 * C iq iq * P iq
        ip *
        M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8) • (colS M
        1) +
        (-path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν / 4 -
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
        ci ν ^ (3 : ℕ) / 64 + C ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq * M
        iq ip *
        M iq iq * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip ip * M ip iq * ci ν ^ (3 : ℕ) / 32 - C
        iq ip *
        M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip iq * M iq ip * ci ν ^ (3 : ℕ) /
        64) •
        (colS P 0) + (-path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν / 2 -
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
        M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 8) • (colS P
        1) +
        (C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + C ip ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
        ci ν / 2 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν / 2 + M ip ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν / 2 + M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
        ci ν / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * ci ν / 2 + M iq ip *
        path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
        ci ν / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C iq ip *
        M ip iq * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 + C ip iq
        * C iq iq *
        M iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip * M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 8 + P ip iq
        * M ip ip *
        M iq ip * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 + P iq ip
        * M ip ip *
        M ip iq * ci ν ^ (2 : ℕ) / 8 + P iq iq * M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4) • (R (-1)
        *ᵥ
        (colS C 0)) + (-path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) -
        path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) -
        path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) -
        path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) -
        path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) -
        path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) + C ip ip *
        pathSq R (-1) (rowS C 1) (colS M 0) + C ip ip * pathSq R 1 (rowS M 1) (colS C 0) + M iq ip *
        pathSq R (-1) (rowS C 1) (colS C 1) + M iq ip * pathSq R 1 (rowS M 1) (colS P 1) + M iq ip *
        pathSq R (-3) (rowS P 1) (colS M 1) + C iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - C iq ip *
        path1 R (-1) (rowS C 1) (colS M 1) * ci ν / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) * ci ν / 2 - P ip ip *
        path1 R 1 (rowS M 1) (colS M 0) * ci ν / 2 - P iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) /
        8 -
        P iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + P iq ip * path1 R (-1) (rowS M 0) (colS
        M 0) *
        ci ν / 4 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) * ci ν / 4 + P iq iq *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip *
        path1 R (-1) (rowS C 1) (colS C 0) * ci ν / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
        ci ν / 2 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * ci ν / 2 - M iq iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) *
        ci ν / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 + C ip ip * C iq ip *
        M iq iq * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip
        * C iq iq *
        M iq iq * ci ν ^ (2 : ℕ) / 4 - P ip ip * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4 + P iq ip
        * M ip ip *
        M iq iq * ci ν ^ (2 : ℕ) / 4 + P iq ip * M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16 - P iq iq
        * M ip ip *
        M iq ip * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 2) • (R (-1)
        *ᵥ
        (colS C 1)) + (-path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) -
        path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) -
        path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) -
        path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) -
        path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) -
        path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) -
        path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) + C ip ip *
        pathSq R 1 (rowS C 0) (colS C 0) + C ip ip * pathSq R 3 (rowS M 0) (colS P 0) + C ip ip *
        pathSq R (-1) (rowS P 0) (colS M 0) + M iq ip * pathSq R 1 (rowS C 0) (colS P 1) + M iq ip *
        pathSq R (-1) (rowS P 0) (colS C 1) - C ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 -
        C ip iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - C ip iq *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
        ci ν / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) * ci ν / 2 - C iq ip *
        path1 R (-1) (rowS P 0) (colS M 1) * ci ν / 2 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
        ci ν / 2 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + P ip ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
        ci ν / 2 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) * ci ν / 4 - P iq ip *
        path1 R 3 (rowS M 0) (colS C 1) * ci ν / 4 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
        ci ν / 2 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 - M ip ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
        ci ν / 2 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 - M ip iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 + C ip ip * C ip iq * C iq ip * ci ν ^ (2 : ℕ) /
        4 +
        C ip ip * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16 - C ip iq * C iq ip * C iq iq * ci ν ^ (2
        : ℕ) / 4 +
        C ip iq * P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * P iq ip * M iq iq * ci ν ^ (2
        : ℕ) / 8 +
        C ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip ip * M ip iq * ci ν ^ (2
        : ℕ) / 8 -
        C iq ip * P ip iq * M ip ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * P iq iq * M ip iq * ci ν ^ (2
        : ℕ) / 8 -
        C iq iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16) • (R (-1) *ᵥ (colS M 0)) + (C ip ip ^ (2
        : ℕ) *
        C iq ip * ci ν ^ (2 : ℕ) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 - C ip
        ip *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
        ci ν / 2 - C ip iq * C iq ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
        ci ν / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) * ci ν / 2 - P iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
        ci ν / 2 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 - M iq ip *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip ip * C iq ip * C iq iq * ci ν ^ (2 :
        ℕ) / 4 -
        C ip ip * P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 + C ip ip * P iq ip * M ip ip * ci ν ^ (2
        : ℕ) / 4 -
        C ip ip * P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 + C ip ip * P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4 +
        C ip iq * P iq ip * M iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * P ip iq * M iq ip * ci ν ^ (2
        : ℕ) / 4 -
        C iq ip * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq * M ip ip * ci ν ^ (2
        : ℕ) / 4 -
        C iq ip * P iq iq * M iq iq * ci ν ^ (2 : ℕ) / 4) • (R (-1) *ᵥ (colS M 1)) + (-C ip ip *
        M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * ci
        ν / 4 +
        M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 4 + M ip iq *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν / 4 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
        ci ν / 4 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 - C ip iq * M ip ip *
        M iq ip * ci ν ^ (2 : ℕ) / 8 - C ip iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - C iq ip
        * M ip ip *
        M ip iq * ci ν ^ (2 : ℕ) / 8 + C iq ip * M ip iq * M iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq
        * M ip iq *
        M iq ip * ci ν ^ (2 : ℕ) / 16) • (R (-1) *ᵥ (colS P 0)) + (C ip ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 - C ip iq * M iq ip ^ (2 : ℕ) * ci ν ^ (2 :
        ℕ) / 4 +
        C iq ip * M iq iq ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 4 + M iq ip * path1 R (-3) (rowS C 1) (colS
        M 1) *
        ci ν / 2 + M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + M iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν / 2 + M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
        ci ν / 2 - C ip ip * M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip * M iq iq *
        ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip ip * M iq iq * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 8) • (R (-1) *ᵥ (colS P 1)) + (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν
        / 2 -
        path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq
        ip *
        M ip iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4)
        • (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS P 1))) + (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 +
        path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 -
        C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip
        * M iq ip *
        ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2
        : ℕ) / 8 -
        P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) +
        (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 + path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 +
        C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4)
        • (M.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS M 0))) + (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 +
        path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq
        ip *
        P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
        ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) +
        (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4)
        •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
        (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0))) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4)
        • (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS C 1))) + (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq
        ip *
        M ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (-C ip ip ^ (2 :
        ℕ) *
        M ip ip * ci ν / 2 - C ip ip * C ip iq * M iq ip * ci ν / 2 - C ip iq * C iq iq * M iq ip *
        ci ν / 2 - P ip iq * M ip ip * M iq ip * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS C 0))) +
        (C ip ip * path1 R (-1) (rowS C 1) (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) +
        C iq iq * path1 R (-1) (rowS C 1) (colS M 0) + C iq iq * path1 R 1 (rowS M 1) (colS C 0) +
        M iq ip * path1 R 1 (rowS C 0) (colS C 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) +
        M iq ip * path1 R 3 (rowS M 0) (colS P 0) + M iq ip * path1 R 1 (rowS M 1) (colS P 1) +
        M iq ip * path1 R (-1) (rowS P 0) (colS M 0) + M iq ip *
        path1 R (-3) (rowS P 1) (colS M 1) - C ip ip * C iq ip * M ip ip * ci ν / 2 + C ip ip *
        C iq ip * M iq iq * ci ν / 2 - C iq ip * C iq iq * M ip ip * ci ν / 2 + C iq ip * C iq iq *
        M iq iq * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))) + (2 * C ip ip *
        path1 R 1 (rowS C 0) (colS C 0) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) + 2 *
        C ip ip * path1 R (-1) (rowS P 0) (colS M 0) + P ip iq *
        path1 R (-1) (rowS C 1) (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) + M iq ip *
        path1 R 1 (rowS C 0) (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) + C ip ip *
        C ip iq * C iq ip * ci ν + C ip ip * P iq ip * M ip iq * ci ν / 2 - C ip iq * P ip ip *
        M iq ip * ci ν / 2 + C ip iq * P iq iq * M iq ip * ci ν / 2 - C iq ip * P ip iq * M ip ip *
        ci ν / 2 + C iq ip * P ip iq * M iq iq * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))) +
        (C ip ip ^ (2 : ℕ) * C iq ip * ci ν / 2 + C ip ip * P iq iq * M iq ip * ci ν / 2 + C iq ip *
        P ip iq * M iq ip * ci ν / 2 + C iq iq * P iq iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (R (-1)
        *ᵥ (colS M 1))) + (-C ip ip * M ip iq * M iq ip * ci ν / 4 - C iq iq * M ip iq * M iq ip *
        ci ν / 4) • (R (-1) *ᵥ (R (-1) *ᵥ (colS P 0))) + (-C ip ip * M iq ip * M iq iq * ci ν / 2 -
        C iq iq * M iq ip * M iq iq * ci ν / 2) • (R (-1) *ᵥ (R (-1) *ᵥ (colS P 1))) + (C ip ip *
        M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) +
        C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (R (-1) *ᵥ (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) -
        path1 R 3 (rowS M 0) (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip *
        ci ν / 2 - P iq ip * M ip iq * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS M 0)))) + (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip * ci ν / 2) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS P 0)))) + (M iq ip * M iq iq * ci ν / 2) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) -
        path1 R 3 (rowS M 0) (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip *
        ci ν / 2 - P iq ip * M ip iq * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) +
        (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (colS C 1)))) + (-C ip ip * P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS M 0)))) + (-C ip ip * P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ
        (colS M 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (M ip iq * M iq ip *
        ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS C 0)))) + (M iq ip * M iq iq *
        ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS C 1)))) + (C ip ip * M ip ip *
        ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) +
        C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (R (-3) *ᵥ (colS M 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0)))) +
        (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip *
        ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 1)))) + (-C ip ip * P ip ip * ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 0)))) + (-C ip ip * P iq ip * ci ν / 4) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 1)))) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (M ip iq * M iq ip *
        ci ν / 4) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 0)))) + (M iq ip * M iq iq *
        ci ν / 2) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS C 1)))) + (C ip ip * M ip ip *
        ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) +
        C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 1)))) + (-C ip ip ^ (2 : ℕ) * M iq ip - C iq iq ^ (2 : ℕ) * M iq ip - P
        ip iq *
        M iq ip ^ (2 : ℕ) - C ip ip * C iq iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 1)))) + (-C ip ip ^ (3 : ℕ) - 2 * C ip ip * P ip iq * M iq ip - C iq iq * P ip iq *
        M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M ip ip * ci ν / 2) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (C iq ip *
        ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) +
        (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) +
        (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) +
        (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) +
        (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))))) + (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C iq ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (P ip ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) + (P iq ip * ci ν / 4) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) + (-M ip ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (P ip ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))))) + (P iq ip * ci ν / 4) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))))) + (C iq ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (-M ip ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (C iq ip * ci ν / 2) •
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (C ip ip ^ (2 : ℕ) +
        P ip iq * M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C ip ip *
        M iq ip + C iq iq * M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) +
        (-M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 0))))) + (-M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS C 0))))) + (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂
        *ᵥ (R (-1) *ᵥ (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P
        ip iq *
        M iq ip) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C ip ip ^ (2
        : ℕ) +
        P ip iq * M iq ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C ip ip *
        M iq ip + C iq iq * M iq ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) +
        (C ip ip * M iq ip + C iq iq * M iq ip) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 1))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R
        (-1) *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq
        ip) •
        (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) + (C ip ip * M iq ip +
        C iq iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) +
        (C ip ip * M iq ip + C iq iq * M iq ip) • (R (-1) *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (colS M 1))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) •
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) +
        (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS P 1)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (colS P 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (R 3 *ᵥ (colS P 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂
        *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS P 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (colS P 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-M iq ip) •
        (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) +
        (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0)))))) + (-M iq ip) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (R (-1)
        *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) •
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) +
        (-C ip ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) +
        (-M iq ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) +
        (-C ip ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) +
        (-M iq ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (colS M 0)))))) + (-M iq ip) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 1)))))) + (-M iq ip) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) +
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (M.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) +
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0))))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))))))

/-! ## The harmonic recursion gives them -/

variable (D : HData Y)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-3)` in resolvent form, for every stable block** (real
harmonic data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c4_m3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    c4 D (-3) = resC4m3 D.ν D.res D.C D.Ap D.Am := by
  have z1m3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0m3 : (c0 (-3) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0p3 : (c0 3 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  rw [resC4m3, c4, rhs4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [(congrArg cj (c3_p3 D hC hP)).trans
      (cj_resC3p3 _ _ _ _ _ (res_map_star D) hC hP),
      cj_c2_p3 D hC hP, cj_c1_p3 D hP, z1m3, z0m3, z0p3]
  simp only [c3_m5 D hC hP, c3_m3 D hC hP, resC3m3, c3_m1 D hC hP, resC3m1, c2_m3 D hP, resC2m3,
    z1m3, z0m3, z0p3, c0_one,
    mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', h3, h3',
    star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> qpoly_rfl
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> qpoly_rfl
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, resA3, resB3, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, ci]
    module

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-1)` in resolvent form, for every stable block** (real
harmonic data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c4_m1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    c4 D (-1) = resC4m1 D.ν D.res D.C D.Ap D.Am := by
  have z0m1 : (c0 (-1) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  rw [resC4m1, c4, rhs4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [(congrArg cj (c3_p1 D hC hP)).trans
      (cj_resC3p1 _ _ _ _ _ (res_map_star D) hC hP), cj_c2_p1 D hC hP, cj_c1_p1 D hC, z0m1]
  simp only [c3_m3 D hC hP, resC3m3, c3_m1 D hC hP, resC3m1, c3_p1 D hC hP, resC3p1, c2_m1 D hC,
    resC2m1, c1_m1, resC1m1, z0m1, c0_one,
    mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', h3, h3',
    star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> qpoly_rfl
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub]
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, resA3, resB3, path1, pathSq, path2, pathW, List.foldr_cons,
      List.foldr_nil, ci]
    module

end powerlib.ParametricResonance.ModalFifthHarmonicsNeg
