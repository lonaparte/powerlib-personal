import theorem.Dynamics.QPolyIdentity
import theorem.ParametricResonance.ModalFifthThirdHarmonics

/-! # Block cores toward fifth order: the fourth-order harmonics `c₄(1)`, `c₄(3)` in resolvent form

The fifth-order coefficients `a₅ = (lin c₄)(1)_p`, `b₅ = (lin c₄)(−1)_q` of the harmonic recursion
(`BlockAllOrdersHarmonic.aS D 5`, `bS D 5`) are pair projections of the fourth-order harmonics
`c₄(m) = BlockFourthOrderClosedForm.c4 D m`, `m = −3, −1, 1, 3`. This file evaluates `c₄(1)`,
`c₄(3)` for every finite stable block, with the matrix resolvents `R(m) = (jmν − A_s)⁻¹`
(`HData.res`), for real harmonic data (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`,
`σ = swapS`); `theorem/ParametricResonance/ModalFifthHarmonicsNeg.lean` evaluates the other two.

* `resC4p1`, `resC4p3`: `Sum.elim ![p, q] (R(m) v)`, with `p`, `q` polynomials in the critical
  entries `X_ab` (`X = C, A₊, A₋`, `a, b ∈ {p, q}`), the critical unit `(jν)⁻¹` and path words
  `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`, `ModalFourthOrder.pathW`) through at
  most three resolvents, and `v` a combination of the vectors `L₁ ⋯ L_k colS X a` through at most
  three resolvents (`Lᵢ` a resolvent or a stable–stable block `C₂₂`, `P₂₂`, `M₂₂`), so that `y`
  crosses at most four resolvents. Each monomial carries four inverse frequencies (`(jν)⁻¹` or a
  resolvent).
* `c4_p1`, `c4_p3`: `c₄(m)` is that vector; proof by the recursion `c₄(m) = solve m (rhs₄ m)`, the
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
* `resC4p1`, `resC4p3` — the fourth-order harmonics in resolvent form (definitions).
* `c4_p1`, `c4_p3` — the harmonic recursion gives them.

Corrections.
None: an extension (the fourth-order harmonics of `ModalFourthOrder`'s third-order ones).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthHarmonicsPos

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
/-- **The fourth-order harmonic `c₄(1)` in resolvent form**: `p`, `q` polynomials in the
critical entries, `(jν)⁻¹` and path words through at most three resolvents; `y = R(1) v`,
`v` through at most three resolvents. -/
def resC4p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0,
        pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
        pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
        pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 +
        pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
        pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
        pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 +
        pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
        pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
        pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
        pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
        pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
        pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
        pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 +
        pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) *
        ci ν / 2 + pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) *
        ci ν / 2 + pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) *
        ci ν / 2 + pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) *
        ci ν / 2 + pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) *
        ci ν / 2 + pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
        R (-1)] (colS M 0) * ci ν / 2 - C ip ip ^ (3 : ℕ) * C iq ip * ci ν ^ (4 : ℕ) / 16 + C ip ip
        ^ (2 : ℕ) *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip ^ (2 : ℕ) *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip ^ (2 : ℕ) *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip ^ (2 : ℕ) *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) *
        pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) * ci ν / 2 - C ip ip *
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) *
        pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) * ci ν / 2 - C ip ip *
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) *
        pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) * ci ν / 2 - C ip ip * pathW (rowS C 1)
        [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS C 1) [R 1,
        M.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS C 1) [R 1,
        P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) * ci ν / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1,
        C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1,
        M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1,
        P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 - C ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂,
        R 3, R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1,
        R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂,
        R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂,
        R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1),
        R (-1)] (colS M 0) * ci ν / 2 - C ip ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
        R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂,
        R (-1)] (colS M 0) * ci ν / 2 - C ip ip * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂,
        R 1] (colS C 0) * ci ν / 2 + C iq ip * C iq iq ^ (3 : ℕ) * ci ν ^ (4 : ℕ) / 16 - C iq ip ^
        (2 : ℕ) *
        path1 R 1 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip ^ (2 : ℕ) *
        path1 R 3 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip ^ (2 : ℕ) *
        path1 R (-1) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip *
        path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip *
        path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq ^ (2 : ℕ) *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq ^ (2 : ℕ) *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C iq iq *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip ^ (2 : ℕ) *
        path1 R 3 (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip ^ (2 : ℕ) *
        path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip *
        path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
        path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip *
        path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
        path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P iq ip *
        path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
        path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 - P iq ip *
        path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq ^ (2 : ℕ) *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq *
        path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
        path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
        path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
        path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
        path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P iq iq *
        path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip ^ (2 :
        ℕ) *
        path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
        path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip ^ (2 :
        ℕ) *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - M iq ip ^ (2 : ℕ) *
        pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M iq ip *
        path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
        pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - M iq ip *
        pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 - M iq ip *
        pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - M iq ip *
        pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 - M iq ip *
        pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - M iq ip *
        pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - M iq ip *
        pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 2 - M iq ip *
        pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - M iq ip *
        pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) * ci ν / 2 - M iq ip *
        pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 2 - M iq ip *
        pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - M iq ip *
        pathW (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) * ci ν / 2 +
        M iq iq ^ (2 : ℕ) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + M iq iq *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq iq *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 -
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R 3 (rowS M 1) (colS P 0) * ci ν / 2 -
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) /
        4 +
        path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 -
        path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 -
        path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 -
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS M 1) (colS P 0) * ci ν / 2 -
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 -
        path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) /
        8 -
        path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 -
        path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 +
        path1 R 3 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 3 (rowS M 1) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 +
        path1 R 3 (rowS M 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 -
        path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 +
        path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 -
        path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) /
        4 -
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 -
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 3 (rowS M 1) (colS P 0) * ci ν / 2 -
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) /
        4 + 3 *
        C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 16 - 3 * C ip ip * C iq ip * C iq
        iq ^ (2 : ℕ) *
        ci ν ^ (4 : ℕ) / 16 + 3 * C ip ip ^ (2 : ℕ) * C iq ip * C iq iq * ci ν ^ (4 : ℕ) / 16 + C
        ip ip * C iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq ip *
        path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 + C ip ip * C iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq ip *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + C ip ip * C iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq ip *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 + C ip ip * C iq ip *
        pathSq R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq ip *
        pathSq R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C iq ip *
        pathSq R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq ip *
        pathSq R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * C iq ip *
        pathSq R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq ip *
        pathSq R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq iq *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq iq *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - C ip ip * C iq iq *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq iq *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq iq *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * M
        iq ip *
        ci ν ^ (4 : ℕ) / 16 - C ip ip * P ip ip * path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ)
        / 8 -
        C ip ip * P ip ip * path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip
        ip *
        pathSq R 1 (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip *
        pathSq R 3 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip ^ (2 : ℕ) * P iq ip * M ip
        ip *
        ci ν ^ (4 : ℕ) / 16 + 7 * C ip ip ^ (2 : ℕ) * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 128 + C
        ip ip * P iq ip *
        path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * P iq ip *
        path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C ip ip * P iq ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * P iq ip *
        path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C ip ip * P iq ip *
        pathSq R (-1) (rowS C 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P iq ip *
        pathSq R 1 (rowS C 1) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip ip * P iq ip *
        pathSq R 1 (rowS M 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P iq ip *
        pathSq R 3 (rowS M 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip ^ (2 : ℕ) * P iq iq * M iq
        ip *
        ci ν ^ (4 : ℕ) / 16 + C ip ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 8 +
        C ip ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * P iq
        iq *
        pathSq R (-1) (rowS C 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * P iq iq *
        pathSq R 1 (rowS M 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip ip *
        path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip ip *
        path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M ip ip *
        pathSq R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M ip ip *
        pathSq R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M iq ip *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M iq ip *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip *
        pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip *
        pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M iq ip *
        pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip *
        pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * M iq ip * pathW (rowS
        C 1)
        [R 1, R 1, R 1] (colS P 1) * ci ν / 2 + C ip ip * M iq ip * pathW (rowS P 1) [R (-1),
        R (-1), R (-1)] (colS C 1) * ci ν / 2 - 3 * C ip ip * M iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * M iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * M iq iq *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M iq iq *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * C
        iq iq *
        ci ν ^ (4 : ℕ) / 16 - C ip iq * C iq ip * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ)
        / 4 -
        C ip iq * C iq ip * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq
        ip *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - C ip iq * C iq ip *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * P iq ip *
        path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq ip *
        path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq ip *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq ip *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M iq ip *
        pathSq R 1 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * M iq ip *
        pathSq R (-1) (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C iq ip * C iq iq *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 + C iq ip * C iq iq *
        path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - C iq ip * C iq iq *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 + C iq ip * C iq iq *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - C iq ip * C iq iq *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + C iq ip * C iq iq *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 + C iq ip ^ (2 : ℕ) * P ip ip * M
        ip iq *
        ci ν ^ (4 : ℕ) / 32 - C iq ip * P ip ip * path1 R 1 (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ)
        / 8 +
        C iq ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P
        ip ip *
        path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip ip *
        path1 R 3 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip ip *
        path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip ^ (2 : ℕ) * P ip iq * M ip
        ip *
        ci ν ^ (4 : ℕ) / 8 + 3 * C iq ip ^ (2 : ℕ) * P ip iq * M iq iq * ci ν ^ (4 : ℕ) / 32 + C iq
        ip * P ip iq *
        path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq *
        path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq ip *
        path1 R 1 (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P iq ip *
        path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq ip *
        path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq ip *
        path1 R 3 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip ^ (2 : ℕ) * P iq iq * M ip
        iq *
        ci ν ^ (4 : ℕ) / 32 + C iq ip * P iq iq * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 8 +
        C iq ip * P iq iq * path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P iq
        iq *
        path1 R (-1) (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq iq *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P iq iq *
        path1 R 1 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq iq *
        path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
        path1 R 1 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
        path1 R (-1) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
        pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M ip ip *
        pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq *
        path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M ip iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip iq *
        path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq ip *
        path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq ip *
        path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq ip *
        path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq ip *
        path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq ip *
        pathSq R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M iq ip *
        pathSq R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip * M iq iq *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M iq iq *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M iq iq *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M iq iq *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M iq iq *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
        pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * M iq iq *
        pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq ^ (2 : ℕ) * P ip ip * M
        iq ip *
        ci ν ^ (4 : ℕ) / 16 + C iq iq * P ip ip * path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ)
        / 8 +
        C iq iq * P ip ip * path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq ^ (2 :
        ℕ) * P iq ip *
        M ip ip * ci ν ^ (4 : ℕ) / 16 + 7 * C iq iq ^ (2 : ℕ) * P iq ip * M iq iq * ci ν ^ (4 : ℕ)
        / 128 - C iq iq *
        P iq ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + 3 * C iq iq * P iq ip *
        path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + 3 * C iq iq * P iq ip *
        path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq iq ^ (2 : ℕ) * P iq iq * M iq
        ip *
        ci ν ^ (4 : ℕ) / 16 - C iq iq * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 :
        ℕ) / 8 -
        C iq iq * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M ip
        ip *
        path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M ip ip *
        path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C iq iq * M iq ip *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * pathW (rowS C
        1)
        [R 1, R 1, R 1] (colS P 1) * ci ν / 2 + C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
        R (-1), R (-1)] (colS C 1) * ci ν / 2 + 3 * C iq iq * M iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq iq * M iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P ip iq * M iq ip ^ (2 :
        ℕ) *
        ci ν ^ (4 : ℕ) / 4 - P ip ip * P iq ip * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32 + P ip ip
        * P iq ip *
        M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 96 - P ip ip * P iq ip * path1 R 1 (rowS M 0) (colS M
        0) *
        ci ν ^ (3 : ℕ) / 8 + P ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 :
        ℕ) / 16 +
        P ip ip * P iq ip * path1 R 3 (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 24 - P ip ip * P iq
        iq *
        path1 R 1 (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip ^ (2 : ℕ) * M ip ip * M iq
        ip *
        ci ν ^ (4 : ℕ) / 32 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 - P ip ip
        * M iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 + P ip ip * M iq ip *
        path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
        path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 + P ip ip * M iq ip *
        path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
        path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + P ip ip * M iq ip *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq iq *
        path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M iq iq *
        path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M iq iq *
        path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip iq * P iq ip *
        path1 R 3 (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
        path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P ip iq * P iq iq * M iq ip ^ (2
        : ℕ) *
        ci ν ^ (4 : ℕ) / 4 + P ip iq * M iq ip * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) /
        4 +
        P ip iq * M iq ip * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq
        ip *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip * pathW (rowS
        C 1)
        [R 1, R 1, R 1] (colS C 0) * ci ν / 2 + P ip iq * M iq ip * pathW (rowS M 1) [R 3, R 3,
        R 3] (colS P 0) * ci ν / 2 + P ip iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1),
        R (-1)] (colS M 0) * ci ν / 2 - P iq ip * P iq iq * M ip ip ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 32
        - P iq ip *
        P iq iq * M iq iq ^ (2 : ℕ) * ci ν ^ (4 : ℕ) / 96 + P iq ip * P iq iq *
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * P iq iq *
        path1 R 1 (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * P iq iq *
        path1 R 3 (rowS M 1) (colS M 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip ^ (2 : ℕ) * M ip ip * M ip
        iq *
        ci ν ^ (4 : ℕ) / 16 + P iq ip * M ip ip * path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ (3 :
        ℕ) / 8 -
        P iq ip * M ip ip * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * M ip
        ip *
        path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - P iq ip * M ip ip *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * M ip ip *
        path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P iq ip * M ip ip *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - 7 * P iq ip ^ (2 : ℕ) * M ip iq
        * M iq iq *
        ci ν ^ (4 : ℕ) / 128 - 3 * P iq ip * M ip iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3
        : ℕ) / 16 -
        3 * P iq ip * M ip iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - 3 * P iq ip
        *
        M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M ip iq *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M ip iq *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P iq ip * M iq ip *
        path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq ip *
        path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq ip *
        path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq ip *
        pathSq R (-1) (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq ip *
        pathSq R 1 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq ip *
        pathSq R (-3) (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - 3 * P iq ip * M iq iq *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
        path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq iq *
        path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq ip * M iq iq *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq iq *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq ip * M iq iq *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P iq iq ^ (2 : ℕ) * M ip ip * M
        iq ip *
        ci ν ^ (4 : ℕ) / 16 + P iq iq * M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * ci ν ^ (3 :
        ℕ) / 8 +
        P iq iq * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M ip
        ip *
        path1 R (-3) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + 3 * P iq iq ^ (2 : ℕ) * M iq ip
        * M iq iq *
        ci ν ^ (4 : ℕ) / 64 + P iq iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ)
        / 8 -
        P iq iq * M iq ip * path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 + P iq iq * M iq
        ip *
        path1 R (-1) (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + P iq iq * M iq ip *
        path1 R 1 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M iq ip *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + P iq iq * M iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M iq ip *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 4 + P iq iq * M iq ip *
        path1 R (-3) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 - P iq iq * M iq ip *
        pathSq R 1 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip *
        pathSq R (-1) (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip *
        pathSq R 1 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq * M iq ip *
        pathSq R 3 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq * M iq ip *
        pathSq R (-1) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip *
        pathSq R (-3) (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq * M iq iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M iq iq *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M iq iq *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - M ip ip * M iq ip *
        path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + M ip ip * M iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + M ip ip * M iq ip *
        path1 R (-1) (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - M ip ip * M iq iq *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + M ip iq * M iq ip *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + M ip iq * M iq ip *
        path1 R (-1) (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + M ip iq * M iq ip *
        pathSq R (-1) (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip * M iq iq *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * M iq ip * M iq iq *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - M iq ip * M iq iq *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + M iq ip * M iq iq *
        pathSq R (-1) (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - 3 * C ip ip * C ip iq * P iq ip *
        M iq ip * ci ν ^ (4 : ℕ) / 64 - 3 * C ip ip * C iq ip * P ip ip * M iq iq * ci ν ^ (4 : ℕ)
        / 64 -
        C ip ip * C iq ip * P ip iq * M iq ip * ci ν ^ (4 : ℕ) / 4 + 13 * C ip ip * C iq ip * P iq
        ip *
        M ip iq * ci ν ^ (4 : ℕ) / 64 - C ip ip * C iq ip * P iq iq * M ip ip * ci ν ^ (4 : ℕ) / 16
        + 3 *
        C ip ip * C iq ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 64 - C ip ip * C iq iq * P ip ip *
        M iq ip * ci ν ^ (4 : ℕ) / 8 + C ip ip * C iq iq * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 8
        - 7 *
        C ip ip * C iq iq * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 64 + C ip ip * C iq iq * P iq iq *
        M iq ip * ci ν ^ (4 : ℕ) / 8 - 5 * C ip iq * C iq ip * P ip ip * M iq ip * ci ν ^ (4 : ℕ) /
        32 +
        C ip iq * C iq ip * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 32 - C ip iq * C iq ip * P iq ip *
        M iq iq * ci ν ^ (4 : ℕ) / 16 + 7 * C ip iq * C iq ip * P iq iq * M iq ip * ci ν ^ (4 : ℕ)
        / 32 + 3 *
        C ip iq * C iq iq * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 64 + 3 * C iq ip * C iq iq * P ip
        ip *
        M iq iq * ci ν ^ (4 : ℕ) / 64 + C iq ip * C iq iq * P ip iq * M iq ip * ci ν ^ (4 : ℕ) / 4
        - 13 *
        C iq ip * C iq iq * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 64 + C iq ip * C iq iq * P iq iq *
        M ip ip * ci ν ^ (4 : ℕ) / 16 - 3 * C iq ip * C iq iq * P iq iq * M iq iq * ci ν ^ (4 : ℕ)
        / 64 - 17 *
        P ip ip * P iq ip * M ip iq * M iq ip * ci ν ^ (4 : ℕ) / 192 - P ip ip * P iq iq * M iq ip *
        M iq iq * ci ν ^ (4 : ℕ) / 32 - 11 * P ip iq * P iq ip * M ip ip * M iq ip * ci ν ^ (4 : ℕ)
        / 64 + 5 *
        P ip iq * P iq ip * M iq ip * M iq iq * ci ν ^ (4 : ℕ) / 32 + P iq ip * P iq iq * M ip ip *
        M iq iq * ci ν ^ (4 : ℕ) / 32 + 17 * P iq ip * P iq iq * M ip iq * M iq ip * ci ν ^ (4 : ℕ)
        / 192] (R 1
        *ᵥ ((path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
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
        M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8) • (colS C
        1) +
        (path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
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
        ci ν ^ (3 : ℕ) / 4 + P iq ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 48) • (colS M 0) +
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
        P iq iq * M iq iq * ci ν ^ (3 : ℕ) / 24) • (colS M 1) +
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
        ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 16) • (colS P 0) +
        (-path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) -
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
        C iq iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16) • (R 1 *ᵥ (colS C 0)) + (C ip ip ^ (2 :
        ℕ) *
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
        C iq ip * P iq iq * M iq iq * ci ν ^ (2 : ℕ) / 4) • (R 1 *ᵥ (colS C 1)) + (-C ip ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) *
        ci ν / 2 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν / 2 - P ip ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν / 2 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
        ci ν / 2 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq *
        P iq ip * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4 - C ip iq
        * C iq ip *
        P ip ip * ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - P ip ip
        * P iq ip *
        M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4) • (R 1 *ᵥ
        (colS M 0)) +
        (C ip ip ^ (2 : ℕ) * P iq ip * ci ν ^ (2 : ℕ) / 16 - C ip ip * path1 R 3 (rowS C 1) (colS P
        0) *
        ci ν / 4 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - P iq ip ^ (2 : ℕ) * M ip
        iq *
        ci ν ^ (2 : ℕ) / 16 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν / 4 - P iq ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν / 4 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
        ci ν / 4 - P iq iq ^ (2 : ℕ) * M iq ip * ci ν ^ (2 : ℕ) / 8 - M iq ip *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - C ip ip * C iq ip * P ip ip * ci ν ^ (2 : ℕ) /
        8 -
        C ip ip * C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq iq * P iq ip * ci ν ^ (2
        : ℕ) / 16 -
        C ip iq * C iq ip * P iq ip * ci ν ^ (2 : ℕ) / 8 + P ip iq * P iq ip * M iq ip * ci ν ^ (2
        : ℕ) / 16) •
        (R 1 *ᵥ (colS M 1)) + (C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + C ip ip *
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
        M ip iq * ci ν ^ (2 : ℕ) / 8 + P iq iq * M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4) • (R 1 *ᵥ
        (colS P 0)) +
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
        M iq ip * ci ν ^ (2 : ℕ) / 4 + P iq iq * M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 2) • (R 1 *ᵥ
        (colS P 1)) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq
        ip *
        P ip iq * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) +
        (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
        C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip
        * P iq iq *
        ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 1))) +
        (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4)
        •
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq
        ip *
        P ip iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) +
        (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
        C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip
        * P iq iq *
        ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 1))) +
        (P ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip
        iq *
        P iq ip * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS M 0))) +
        (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 + P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 + P
        iq ip *
        P iq iq * ci ν ^ (2 : ℕ) / 24) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS M 1))) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq
        ip *
        M ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (M ip ip ^ (2 : ℕ) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ (2 : ℕ) / 16) •
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS P 0))) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
        M ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - M iq ip * M iq iq * ci ν ^ (2 : ℕ) / 4)
        • (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS P 1))) + (2 * C ip ip * path1 R 1 (rowS C 0) (colS C 0) + 2 * C ip ip *
        path1 R 3 (rowS M 0) (colS P 0) + 2 * C ip ip * path1 R (-1) (rowS P 0) (colS M 0) +
        P ip iq * path1 R (-1) (rowS C 1) (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) +
        M iq ip * path1 R 1 (rowS C 0) (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) +
        C ip ip * C ip iq * C iq ip * ci ν + C ip ip * P iq ip * M ip iq * ci ν / 2 - C ip iq *
        P ip ip * M iq ip * ci ν / 2 + C ip iq * P iq iq * M iq ip * ci ν / 2 - C iq ip * P ip iq *
        M ip ip * ci ν / 2 + C iq ip * P ip iq * M iq iq * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ
        (colS C 0))) + (C ip ip ^ (2 : ℕ) * C iq ip * ci ν / 2 + C ip ip * P iq iq * M iq ip * ci ν
        / 2 +
        C iq ip * P ip iq * M iq ip * ci ν / 2 + C iq iq * P iq iq * M iq ip * ci ν / 2) • (R 1 *ᵥ
        (R 1 *ᵥ (colS C 1))) + (C ip ip ^ (2 : ℕ) * P ip ip * ci ν / 2 + P ip ip * P ip iq * M iq
        ip *
        ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ (colS M 0))) + (C ip ip ^ (2 : ℕ) * P iq ip * ci ν / 4 + P ip
        iq *
        P iq ip * M iq ip * ci ν / 4) • (R 1 *ᵥ (R 1 *ᵥ (colS M 1))) + (-C ip ip ^ (2 : ℕ) * M ip
        ip *
        ci ν / 2 - C ip ip * C ip iq * M iq ip * ci ν / 2 - C ip iq * C iq iq * M iq ip * ci ν / 2 -
        P ip iq * M ip ip * M iq ip * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ (colS P 0))) + (C ip ip *
        path1 R (-1) (rowS C 1) (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) + C iq iq *
        path1 R (-1) (rowS C 1) (colS M 0) + C iq iq * path1 R 1 (rowS M 1) (colS C 0) + M iq ip *
        path1 R 1 (rowS C 0) (colS C 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) + M iq ip *
        path1 R 3 (rowS M 0) (colS P 0) + M iq ip * path1 R 1 (rowS M 1) (colS P 1) + M iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) -
        C ip ip * C iq ip * M ip ip * ci ν / 2 + C ip ip * C iq ip * M iq iq * ci ν / 2 - C iq ip *
        C iq iq * M ip ip * ci ν / 2 + C iq ip * C iq iq * M iq iq * ci ν / 2) • (R 1 *ᵥ (R 1 *ᵥ
        (colS P 1))) + (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 1)))) +
        (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip * P ip ip *
        ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS C 0)))) + (-C ip ip * P iq ip *
        ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 1)))) +
        (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (R (-1) *ᵥ (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS P 0)))) + (M iq ip * M iq iq * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS P 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1)))) +
        (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip * P ip ip *
        ci ν / 2) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0)))) + (-C ip ip * P iq ip *
        ci ν / 4) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1)))) +
        (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS C 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 1)))) + (M ip iq * M iq ip * ci ν / 4) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 0)))) + (M iq ip * M iq iq * ci ν / 2) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS P 1)))) + (-C ip ip ^ (3 : ℕ) - 2 * C ip ip * P ip iq * M iq ip - C iq iq * P ip iq *
        M iq ip) • (R 1 *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip ^ (2 : ℕ) * M iq ip - C iq iq
        ^ (2 : ℕ) *
        M iq ip - P ip iq * M iq ip ^ (2 : ℕ) - C ip ip * C iq iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ (R 1
        *ᵥ
        (colS P 1)))) + (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 1))))) + (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 0))))) + (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 1))))) + (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))))) + (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 0))))) + (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 1))))) + (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 1))))) + (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (colS C 0))))) + (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (colS M 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1
        *ᵥ
        (R 1 *ᵥ (colS C 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) + (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))))) + (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))))) + (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) + (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))))) + (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))))) + (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) + (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) + (-M ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip)
        • (M.toBlocks₂₂
        *ᵥ (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0))))) + (-M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))))) + (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))))) + (C iq ip * ci ν / 2) • (P.toBlocks₂₂
        *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) + (P ip ip * ci ν / 2) • (P.toBlocks₂₂
        *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) + (P iq ip * ci ν / 4) • (P.toBlocks₂₂
        *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) + (-M ip ip * ci ν / 2) •
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) + (-M ip ip *
        ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))))) +
        (C ip ip * M iq ip + C iq iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R
        (-1) *ᵥ
        (R (-1) *ᵥ (colS M 0))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ (C.toBlocks₂₂
        *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip)
        • (R 1
        *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0))))) + (C ip ip * M iq ip + C iq iq *
        M iq ip) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 :
        ℕ) +
        P ip iq * M iq ip) • (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))))) +
        (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS P 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ
        (M.toBlocks₂₂
        *ᵥ (R 3 *ᵥ (colS P 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (R 1 *ᵥ (R 1 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 1
        *ᵥ
        (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-M iq ip) • (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (C.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C ip ip) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) •
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))))) +
        (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) +
        (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) +
        (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ
        (colS M 1)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) + (-C ip ip) • (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-C ip ip) • (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-M iq ip) • (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (R 1 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) • (R 1 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) + (-C ip ip) • (R 1 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) • (R 1 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) • (R 1 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))))) + (-C ip ip) • (R 1
        *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))) + (-C ip ip) •
        (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) + (-M iq ip) •
        (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) + (-M iq ip) •
        (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))))) +
        (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3
        *ᵥ (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3
        *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (M.toBlocks₂₂
        *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) +
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0))))))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS C 0))))))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (colS P 0))))))) + (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂
        *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) +
        (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0)))))))))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(3)` in resolvent form**: `p`, `q` polynomials in the
critical entries, `(jν)⁻¹` and path words through at most three resolvents; `y = R(3) v`,
`v` through at most three resolvents. -/
def resC4p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
      pathW (rowS C 0) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
      pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 +
      pathW (rowS M 0) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 2 +
      pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 2 +
      C ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R 3, R 3, R 3] (colS P 0) * ci ν / 2 + C ip ip ^ (2 :
        ℕ) *
      pathW (rowS P 0) [R 1, R 1, R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS C 0) [R 3,
      C.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS C 0) [R 3, P.toBlocks₂₂,
      R 1, R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS C 0) [R 3, R 3, C.toBlocks₂₂,
      R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS C 0) [R 3, R 3, P.toBlocks₂₂,
      R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3,
      R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS M 0) [R 5, R 5, P.toBlocks₂₂,
      R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3,
      R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) * ci ν / 2 - C ip ip * pathW (rowS P 0) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS C 0) * ci ν / 2 - C ip ip * pathW (rowS P 0) [R 1, R 1, M.toBlocks₂₂,
      R 3] (colS P 0) * ci ν / 2 - C ip ip * pathW (rowS P 0) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS M 0) * ci ν / 2 + C ip iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) *
      ci ν ^ (2 : ℕ) / 8 + C ip iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 :
        ℕ) / 8 +
      C ip iq * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 4 - P ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip ^ (2 : ℕ) *
      path1 R 5 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 3 5 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 5 5 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip ip *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 - P ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 4 + P ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + P iq ip *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path2 R 3 5 (rowS C 0) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path2 R 5 5 (rowS M 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + P iq ip *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 4 - M ip ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 4 + M ip ip *
      path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + M ip ip *
      path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M ip iq *
      path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
      path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 12 + M ip iq *
      path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 12 - M iq ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 4 - M iq ip * pathW
        (rowS C 0)
      [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 2 - M iq ip * pathW (rowS C 0) [R 3, R 3,
      P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 2 - M iq ip * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS P 1) * ci ν / 2 - M iq ip * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) * ci ν / 2 - M iq ip * pathW (rowS P 0) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS P 1) * ci ν / 2 - M iq ip * pathW (rowS P 0) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS C 1) * ci ν / 2 - path1 R 1 (rowS C 0) (colS C 0) *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS C 0) (colS C 0) *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν / 2 + path1 R 3 (rowS C 0) (colS C 0) *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS C 0) *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS C 1) *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS C 0) (colS C 1) *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS C 0) (colS M 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS C 0) (colS M 1) *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 - path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - path1 R 3 (rowS C 0) (colS P 0) *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS P 1) *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS P 1) *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 0) (colS P 1) *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 1 (rowS C 1) (colS C 0) *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + path1 R 3 (rowS C 1) (colS P 0) *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS C 1) (colS P 0) *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS C 1) (colS M 0) *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - path1 R (-1) (rowS C 1) (colS M 0) *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - path1 R 3 (rowS M 0) (colS P 0) *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν / 2 + path1 R 5 (rowS M 0) (colS C 0) *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + path1 R 5 (rowS M 0) (colS C 1) *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 + path1 R 5 (rowS M 0) (colS P 0) *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 5 (rowS M 0) (colS P 1) *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - path1 R 1 (rowS M 1) (colS C 0) *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS M 1) (colS C 0) *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + path1 R 1 (rowS P 0) (colS C 0) *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - path1 R 1 (rowS P 0) (colS C 0) *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 1 (rowS P 0) (colS C 1) *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + path1 R 1 (rowS P 0) (colS M 1) *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip ip ^ (2 : ℕ) * C ip iq * P iq ip *
      ci ν ^ (4 : ℕ) / 128 - C ip ip * C ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) /
        32 -
      C ip ip * C ip iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C ip iq
        *
      pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * C ip iq *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip ip ^ (2 : ℕ) * C iq ip * P ip iq
        *
      ci ν ^ (4 : ℕ) / 16 - C ip ip * C iq ip * path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) /
        8 - C ip ip *
      C iq ip * path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C ip ip * C iq ip *
      pathSq R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C ip ip * C iq ip *
      pathSq R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip ip *
      pathSq R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip *
      pathSq R 3 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip ip *
      pathSq R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip *
      pathSq R 5 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip ip *
      pathSq R 1 (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 + C ip ip * P ip ip *
      pathSq R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C ip ip * P ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip iq *
      pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P ip iq *
      pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * P iq ip *
      path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P iq ip *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P iq ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P iq ip *
      pathSq R 3 (rowS C 0) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P iq ip *
      pathSq R 5 (rowS M 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P iq ip *
      pathSq R 1 (rowS P 0) (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C ip ip * M ip ip *
      pathSq R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip ip * M ip ip *
      pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 72 - C ip ip * M ip iq *
      pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 12 - C ip ip * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C ip ip * M iq ip * pathW (rowS P 0)
        [R 1,
      R 1, R 1] (colS P 1) * ci ν / 2 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * P ip iq * ci ν ^ (4 : ℕ)
        / 32 -
      C ip iq ^ (2 : ℕ) * C iq ip * P iq ip * ci ν ^ (4 : ℕ) / 32 - C ip iq * C iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip *
      path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * C iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C ip iq * C iq ip *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 + C ip iq * C iq iq ^ (2 : ℕ) * P iq ip
        *
      ci ν ^ (4 : ℕ) / 128 + C ip iq * C iq iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) /
        32 +
      C ip iq * C iq iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq *
      P ip ip ^ (2 : ℕ) * M iq ip * ci ν ^ (4 : ℕ) / 64 - C ip iq * P ip ip * path1 R 1 (rowS C 1)
        (colS C 0) *
      ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) /
        16 - C ip iq *
      P ip ip * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C ip iq * P ip ip *
      path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P ip ip *
      path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * P ip ip *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - 5 * C ip iq * P iq ip ^ (2 : ℕ) * M
        ip iq *
      ci ν ^ (4 : ℕ) / 384 - 3 * C ip iq * P iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 :
        ℕ) / 32 +
      C ip iq * P iq ip * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq ip
        *
      path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq * P iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq ip *
      path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - 3 * C ip iq * P iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
      path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - 5 * C ip iq * P iq iq ^ (2 : ℕ) * M
        iq ip *
      ci ν ^ (4 : ℕ) / 64 + C ip iq * P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) /
        16 +
      C ip iq * P iq iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * P iq iq
        *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C ip iq * M ip ip *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C ip iq * M ip ip *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C ip iq * M iq ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip iq * M iq ip *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C ip iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - C ip iq * M iq ip *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C ip iq * M iq iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * C iq iq ^ (2 : ℕ) * P ip iq
        *
      ci ν ^ (4 : ℕ) / 16 + C iq ip * C iq iq * path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) /
        8 + C iq ip *
      C iq iq * path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip ip ^ (2 : ℕ)
        * M ip iq *
      ci ν ^ (4 : ℕ) / 24 - C iq ip * P ip ip * path1 R 1 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) /
        8 + C iq ip *
      P ip ip * path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P ip ip *
      path1 R 3 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip ip *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P ip ip *
      path1 R (-1) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq ^ (2 : ℕ) * M iq
        ip *
      ci ν ^ (4 : ℕ) / 4 - C iq ip * P ip iq * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4
        + C iq ip *
      P ip iq * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 + C iq ip * P ip iq *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P ip iq *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 - C iq ip * P ip iq *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 4 + C iq ip * P ip iq *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * P iq iq ^ (2 : ℕ) * M ip
        iq *
      ci ν ^ (4 : ℕ) / 96 + C iq ip * P iq iq * path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) /
        16 +
      C iq ip * P iq iq * path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq
        *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
      path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip iq *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + C iq ip * M ip iq *
      path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 24 - C iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 - C iq ip * M iq iq *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * P ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + C iq iq * P iq ip *
      path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq iq * P iq ip *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq iq * P iq ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq iq * M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 72 + C iq iq * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + C iq iq * M iq ip * pathW (rowS P 0)
        [R 1,
      R 1, R 1] (colS P 1) * ci ν / 2 + P ip ip * P ip iq * path1 R 1 (rowS C 1) (colS M 0) *
      ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ)
        / 8 +
      P ip ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq *
      path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip * P iq ip *
      path1 R 1 (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * P iq ip *
      path1 R 3 (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 24 - P ip ip * P iq ip *
      path1 R 3 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * P iq ip *
      path1 R 5 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 24 + P ip ip * M ip ip *
      path1 R 1 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip ip *
      path1 R 5 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P ip ip * M ip ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip ip *
      path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip ip *
      path1 R (-1) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip iq *
      path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 24 - P ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M ip iq *
      path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 24 + P ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P ip ip * M iq ip *
      pathSq R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip *
      pathSq R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq * P iq ip *
      path1 R 3 (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - P ip iq * P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - P ip iq * P iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * P iq ip *
      path1 R 5 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip *
      path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P ip iq * P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M ip ip *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M ip ip *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M ip ip *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 8 + P ip iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 4 - P ip iq * M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 4 - P ip iq * M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + P ip iq * M iq ip * pathW (rowS C
        0)
      [R 3, R 3, R 3] (colS P 0) * ci ν / 2 + P ip iq * M iq ip * pathW (rowS P 0) [R 1, R 1,
      R 1] (colS C 0) * ci ν / 2 + P ip iq * M iq iq * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ (3 : ℕ) / 16 + P ip iq * M iq iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) /
        16 +
      P iq ip * P iq iq * path1 R 3 (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 48 + P iq ip * P iq iq
        *
      path1 R 5 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * M ip ip *
      path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 8 + P iq ip * M ip ip *
      path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip iq *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq *
      path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip iq *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M ip iq *
      path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 48 - P iq ip * M ip iq *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip * M ip iq *
      pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P iq iq * M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 - P iq iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 4 - P iq iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 4 - P iq iq * M iq ip *
      pathSq R 3 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 4 - P iq iq * M iq ip *
      pathSq R 1 (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 4 + 3 * C ip ip * C ip iq * C iq ip * P
        ip ip *
      ci ν ^ (4 : ℕ) / 64 - 3 * C ip ip * C ip iq * C iq ip * P iq iq * ci ν ^ (4 : ℕ) / 64 - C ip
        ip *
      C ip iq * C iq iq * P iq ip * ci ν ^ (4 : ℕ) / 64 - C ip ip * C iq ip * C iq iq * P ip iq *
      ci ν ^ (4 : ℕ) / 8 + 5 * C ip ip * P ip ip * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 576 + 7 * C
        ip ip *
      P ip iq * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 128 - 3 * C ip ip * P ip iq * P iq ip * M iq
        iq *
      ci ν ^ (4 : ℕ) / 64 - 5 * C ip ip * P iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 576 - 3
        * C ip iq *
      C iq ip * C iq iq * P ip ip * ci ν ^ (4 : ℕ) / 64 + 3 * C ip iq * C iq ip * C iq iq * P iq iq
        *
      ci ν ^ (4 : ℕ) / 64 + 11 * C ip iq * P ip ip * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 192 - C
        ip iq *
      P ip ip * P iq ip * M iq iq * ci ν ^ (4 : ℕ) / 48 + 5 * C ip iq * P ip ip * P iq iq * M iq ip
        *
      ci ν ^ (4 : ℕ) / 32 + 5 * C ip iq * P ip iq * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 32 - 5 * C
        ip iq *
      P iq ip * P iq iq * M ip ip * ci ν ^ (4 : ℕ) / 192 + C ip iq * P iq ip * P iq iq * M iq iq *
      ci ν ^ (4 : ℕ) / 48 - 5 * C iq ip * P ip ip * P ip iq * M ip ip * ci ν ^ (4 : ℕ) / 64 + 3 * C
        iq ip *
      P ip ip * P ip iq * M iq iq * ci ν ^ (4 : ℕ) / 32 - C iq ip * P ip ip * P iq iq * M ip iq *
      ci ν ^ (4 : ℕ) / 48 - 19 * C iq ip * P ip iq * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 192 + 9
        * C iq ip *
      P ip iq * P iq iq * M ip ip * ci ν ^ (4 : ℕ) / 64 - 3 * C iq ip * P ip iq * P iq iq * M iq iq
        *
      ci ν ^ (4 : ℕ) / 32 - 5 * C iq iq * P ip ip * P iq ip * M ip iq * ci ν ^ (4 : ℕ) / 576 - 7
        * C iq iq *
      P ip iq * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 128 + 3 * C iq iq * P ip iq * P iq ip * M iq
        iq *
      ci ν ^ (4 : ℕ) / 64 + 5 * C iq iq * P iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 576,
        pathW (rowS C 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS C 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
        pathW (rowS C 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
        pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 +
        pathW (rowS M 1) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) * ci ν / 4 +
        pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 -
        C ip ip ^ (3 : ℕ) * P iq ip * ci ν ^ (4 : ℕ) / 256 + C ip ip ^ (2 : ℕ) * path1 R 3 (rowS C
        1) (colS P 0) *
        ci ν ^ (3 : ℕ) / 64 + C ip ip ^ (2 : ℕ) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ)
        / 64 +
        C ip ip ^ (2 : ℕ) * pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip ^ (2 :
        ℕ) *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip ^ (2 : ℕ) *
        pathW (rowS C 1) [R 3, R 3, R 3] (colS P 0) * ci ν / 4 - C ip ip *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip ^ (2 : ℕ)
        *
        pathW (rowS P 1) [R 1, R 1, R 1] (colS C 0) * ci ν / 4 - C ip ip * pathW (rowS C 1) [R 3,
        C.toBlocks₂₂, R 3, R 3] (colS P 0) * ci ν / 4 - C ip ip * pathW (rowS C 1) [R 3,
        P.toBlocks₂₂, R 1, R 1] (colS C 0) * ci ν / 4 - C ip ip * pathW (rowS C 1) [R 3, R 3,
        C.toBlocks₂₂, R 3] (colS P 0) * ci ν / 4 - C ip ip * pathW (rowS C 1) [R 3, R 3,
        P.toBlocks₂₂, R 1] (colS C 0) * ci ν / 4 - C ip ip * pathW (rowS M 1) [R 5, P.toBlocks₂₂,
        R 3, R 3] (colS P 0) * ci ν / 4 - C ip ip * pathW (rowS M 1) [R 5, R 5, P.toBlocks₂₂,
        R 3] (colS P 0) * ci ν / 4 - C ip ip * pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1,
        R 1] (colS C 0) * ci ν / 4 - C ip ip * pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3,
        R 3] (colS P 0) * ci ν / 4 - C ip ip * pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1),
        R (-1)] (colS M 0) * ci ν / 4 - C ip ip * pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂,
        R 1] (colS C 0) * ci ν / 4 - C ip ip * pathW (rowS P 1) [R 1, R 1, M.toBlocks₂₂,
        R 3] (colS P 0) * ci ν / 4 - C ip ip * pathW (rowS P 1) [R 1, R 1, P.toBlocks₂₂,
        R (-1)] (colS M 0) * ci ν / 4 + C iq ip ^ (2 : ℕ) * path1 R 3 (rowS C 0) (colS P 1) *
        ci ν ^ (3 : ℕ) / 16 + C iq ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ)
        / 16 + C iq ip *
        path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq ^ (3 : ℕ)
        * P iq ip *
        ci ν ^ (4 : ℕ) / 256 + C iq iq ^ (2 : ℕ) * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ)
        / 64 +
        C iq iq ^ (2 : ℕ) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + C iq iq *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + C iq iq *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P ip ip ^ (2 : ℕ)
        *
        path1 R 3 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip ^ (2 : ℕ) *
        path1 R 5 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path2 R 3 5 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path2 R 5 5 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P ip ip *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 - P iq ip ^ (2 : ℕ) *
        path1 R 1 (rowS C 0) (colS M 1) * ci ν ^ (3 : ℕ) / 64 - P iq ip ^ (2 : ℕ) *
        path1 R 3 (rowS M 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 - P iq ip *
        path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 3 5 (rowS C 1) M.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 5 5 (rowS M 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS M 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip *
        path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - 3 * P iq iq ^ (2 :
        ℕ) *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq iq ^ (2 : ℕ) *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P iq iq *
        path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν ^ (2 : ℕ) / 8 + P iq iq *
        path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 8 - M ip ip *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 8 + M iq ip *
        path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 16 + M iq ip *
        path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) * ci ν ^ (2 : ℕ) / 16 - M iq ip *
        pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 4 - M iq ip *
        pathW (rowS C 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 - M iq ip *
        pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) * ci ν / 4 - M iq ip *
        pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) * ci ν / 4 - M iq ip *
        pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) * ci ν / 4 - M iq ip *
        pathW (rowS P 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) * ci ν / 4 + M iq iq *
        path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + M iq iq *
        path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) * ci ν ^ (2 : ℕ) / 24 + M iq iq *
        path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) * ci ν ^ (2 : ℕ) / 24 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 -
        path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
        path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS C 1) (colS C 0) * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS C 1) (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 3 (rowS C 1) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 3 (rowS C 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 3 (rowS C 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 -
        path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 3 (rowS C 1) (colS P 0) * path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
        path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 3 (rowS C 1) (colS P 1) * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 3 (rowS C 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
        path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 -
        path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 -
        path1 R 3 (rowS M 0) (colS P 0) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
        path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
        path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 -
        path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 +
        path1 R 3 (rowS M 1) (colS P 0) * path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 5 (rowS M 1) (colS C 0) * path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 5 (rowS M 1) (colS C 1) * path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 +
        path1 R 5 (rowS M 1) (colS P 0) * path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 +
        path1 R 5 (rowS M 1) (colS P 1) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 -
        path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 -
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 -
        path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 +
        path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 +
        path1 R 1 (rowS P 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 +
        C ip ip ^ (2 : ℕ) * C iq ip * P ip ip * ci ν ^ (4 : ℕ) / 128 - 3 * C ip ip * C iq ip ^ (2 :
        ℕ) * P ip iq *
        ci ν ^ (4 : ℕ) / 64 + 7 * C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * ci ν ^ (4 : ℕ) / 128 - C
        ip ip * C iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * C iq ip *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip * C iq ip *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq ip *
        pathSq R 3 (rowS C 0) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip *
        pathSq R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip *
        pathSq R 1 (rowS P 0) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip *
        pathSq R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - 3 * C ip ip * C iq iq ^ (2 : ℕ) * P
        iq ip *
        ci ν ^ (4 : ℕ) / 256 + 3 * C ip ip ^ (2 : ℕ) * C iq iq * P iq ip * ci ν ^ (4 : ℕ) / 256 - C
        ip ip * C iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq iq *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * C iq iq *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M iq
        ip *
        ci ν ^ (4 : ℕ) / 128 - C ip ip * P ip ip * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ)
        / 32 -
        C ip ip * P ip ip * path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P ip
        ip *
        path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P ip ip *
        pathSq R 3 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P ip ip *
        pathSq R 5 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P ip ip *
        pathSq R 1 (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + 3 * C ip ip * P iq ip ^ (2 : ℕ) * M
        ip iq *
        ci ν ^ (4 : ℕ) / 256 + C ip ip * P iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ)
        / 32 -
        C ip ip * P iq ip * path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C ip ip * P iq
        ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P iq ip *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C ip ip * P iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P iq ip *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C ip ip * P iq ip *
        pathSq R 1 (rowS C 0) (colS C 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P iq ip *
        pathSq R 3 (rowS C 1) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip * P iq ip *
        pathSq R 3 (rowS M 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P iq ip *
        pathSq R 5 (rowS M 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip * P iq ip *
        pathSq R (-1) (rowS P 0) (colS M 0) * ci ν ^ (2 : ℕ) / 16 - C ip ip * P iq ip *
        pathSq R 1 (rowS P 1) (colS M 1) * ci ν ^ (2 : ℕ) / 16 + 7 * C ip ip * P iq iq ^ (2 : ℕ)
        * M iq ip *
        ci ν ^ (4 : ℕ) / 128 - 3 * C ip ip * P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3
        : ℕ) / 32 -
        3 * C ip ip * P iq iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip
        *
        P iq iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip ip * P iq iq *
        pathSq R 1 (rowS C 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P iq iq *
        pathSq R 3 (rowS M 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * P iq iq *
        pathSq R (-1) (rowS P 1) (colS M 0) * ci ν ^ (2 : ℕ) / 8 + C ip ip * M ip ip *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip ip * M ip ip *
        pathSq R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip ip * M iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 64 + C ip ip * M iq ip *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 64 - C ip ip * M iq ip *
        pathSq R 3 (rowS P 0) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + C ip ip * M iq ip *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + C ip ip * M iq ip * pathW (rowS P
        1)
        [R 1, R 1, R 1] (colS P 1) * ci ν / 4 - 5 * C ip ip * M iq iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 288 - C ip ip * M iq iq *
        pathSq R 3 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 24 - C ip iq * C iq ip ^ (2 : ℕ) * P ip
        ip *
        ci ν ^ (4 : ℕ) / 32 - C ip iq * C iq ip ^ (2 : ℕ) * P iq iq * ci ν ^ (4 : ℕ) / 32 - C ip iq
        * C iq ip *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 - C ip iq * C iq ip *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 8 + C ip iq * P iq ip ^ (2 : ℕ) * M ip
        ip *
        ci ν ^ (4 : ℕ) / 128 - C ip iq * P iq ip ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 384 - C ip
        iq * P iq ip *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
        path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq ip *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
        path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * P iq ip *
        path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * P iq ip *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C ip iq * M iq ip *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C ip iq * M iq ip *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 96 + C ip iq * M iq ip *
        pathSq R 1 (rowS P 1) (colS P 0) * ci ν ^ (2 : ℕ) / 8 + C iq ip * C iq iq ^ (2 : ℕ) * P ip
        ip *
        ci ν ^ (4 : ℕ) / 128 + 3 * C iq ip ^ (2 : ℕ) * C iq iq * P ip iq * ci ν ^ (4 : ℕ) / 64 + 7
        * C iq ip *
        C iq iq ^ (2 : ℕ) * P iq iq * ci ν ^ (4 : ℕ) / 128 + C iq ip * C iq iq *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * C iq iq *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * C iq iq *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * C iq iq *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip ip ^ (2 : ℕ) * M ip
        ip *
        ci ν ^ (4 : ℕ) / 64 + C iq ip * P ip ip ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 192 - 3 * C
        iq ip * P ip ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip ip *
        path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
        path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P ip ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip ip *
        path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip ip *
        path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - 3 * C iq ip * P ip ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip ip *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P ip iq *
        path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
        path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
        path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
        path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
        path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip iq *
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 - C iq ip * P iq ip *
        path1 R 1 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq ip *
        path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * P iq ip *
        path1 R 3 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq ip *
        path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq ip *
        path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * P iq ip *
        path1 R (-1) (rowS P 0) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * P iq iq ^ (2 : ℕ)
        * M ip ip *
        ci ν ^ (4 : ℕ) / 64 - 5 * C iq ip * P iq iq ^ (2 : ℕ) * M iq iq * ci ν ^ (4 : ℕ) / 192 - 3
        * C iq ip *
        P iq iq * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq *
        path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq *
        path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P iq iq *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq *
        path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - 3 * C iq ip * P iq iq *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * P iq iq *
        path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 16 - C iq ip * M ip ip *
        path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip ip *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M ip ip *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - C iq ip * M ip iq *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 + C iq ip * M ip iq *
        path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 - 3 * C iq ip * M iq ip *
        path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M iq ip *
        path1 R 3 (rowS P 0) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C iq ip * M iq ip *
        pathSq R 1 (rowS P 0) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq ip * M iq iq *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 96 - C iq ip * M iq iq *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + C iq ip * M iq iq *
        path1 R 3 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 48 - C iq ip * M iq iq *
        pathSq R 1 (rowS P 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 + C iq iq * P ip ip ^ (2 : ℕ) * M iq
        ip *
        ci ν ^ (4 : ℕ) / 128 + C iq iq * P ip ip * path1 R 3 (rowS C 1) (colS C 0) * ci ν ^ (3 : ℕ)
        / 32 +
        C iq iq * P ip ip * path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * P ip
        ip *
        path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - 3 * C iq iq * P iq ip ^ (2 : ℕ) * M
        ip iq *
        ci ν ^ (4 : ℕ) / 256 - C iq iq * P iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ (3 : ℕ)
        / 32 +
        C iq iq * P iq ip * path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq
        ip *
        path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * P iq ip *
        path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * P iq ip *
        path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ (3 : ℕ) / 32 - 7 * C iq iq * P iq iq ^ (2 : ℕ) * M
        iq ip *
        ci ν ^ (4 : ℕ) / 128 + 3 * C iq iq * P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ (3
        : ℕ) / 32 +
        3 * C iq iq * P iq iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + 3 * C iq iq
        *
        P iq iq * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ (3 : ℕ) / 32 - C iq iq * M ip ip *
        path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + C iq iq * M iq ip *
        path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ (3 : ℕ) / 64 - C iq iq * M iq ip *
        path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ (3 : ℕ) / 64 + C iq iq * M iq ip * pathW (rowS P
        1) [R 1,
        R 1, R 1] (colS P 1) * ci ν / 4 + 5 * C iq iq * M iq iq * path1 R 3 (rowS P 1) (colS P 0) *
        ci ν ^ (3 : ℕ) / 288 - P ip ip * P iq ip * path1 R 1 (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ)
        / 32 +
        P ip ip * P iq ip * path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P
        iq ip *
        path1 R 3 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq ip *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - P ip ip * P iq ip *
        path1 R 3 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip *
        path1 R 5 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq iq *
        path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * P iq iq *
        path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * M iq ip *
        path1 R 5 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * M iq ip *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M iq ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * M iq ip *
        path1 R 3 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip ip * M iq ip *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 + P ip ip * M iq iq *
        path1 R 5 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P ip ip * M iq iq *
        path1 R 3 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + P ip iq * P iq ip *
        path1 R 3 (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
        path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
        path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * P iq ip *
        path1 R 5 (rowS M 1) (colS C 0) * ci ν ^ (3 : ℕ) / 64 + P ip iq * M iq ip *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P ip iq * M iq ip *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq * M iq ip *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P ip iq * M iq ip * pathW (rowS C
        1)
        [R 3, R 3, R 3] (colS P 0) * ci ν / 4 + P ip iq * M iq ip * pathW (rowS P 1) [R 1, R 1,
        R 1] (colS C 0) * ci ν / 4 - P iq ip * P iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
        ci ν ^ (3 : ℕ) / 16 + P iq ip * P iq iq * path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ)
        / 32 +
        P iq ip * P iq iq * path1 R 3 (rowS C 1) (colS M 1) * ci ν ^ (3 : ℕ) / 96 - P iq ip * P iq
        iq *
        path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P iq ip * P iq iq *
        path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * P iq iq *
        path1 R 5 (rowS M 1) (colS C 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * M ip ip *
        path1 R 1 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip ip *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M ip ip *
        path1 R (-1) (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip ip *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 32 - P iq ip * M ip iq *
        pathSq R 3 (rowS C 1) (colS P 0) * ci ν ^ (2 : ℕ) / 16 - P iq ip * M ip iq *
        pathSq R 1 (rowS P 1) (colS C 0) * ci ν ^ (2 : ℕ) / 16 + P iq ip * M iq ip *
        path1 R 1 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 64 + P iq ip * M iq ip *
        path1 R 5 (rowS C 0) (colS P 1) * ci ν ^ (3 : ℕ) / 64 + P iq ip * M iq ip *
        path1 R 3 (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + P iq ip * M iq ip *
        path1 R (-1) (rowS P 0) (colS C 1) * ci ν ^ (3 : ℕ) / 64 + P iq ip * M iq ip *
        pathSq R 1 (rowS C 0) (colS P 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip * M iq ip *
        pathSq R (-1) (rowS P 0) (colS C 1) * ci ν ^ (2 : ℕ) / 16 + P iq ip * M iq iq *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M iq iq *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
        path1 R 5 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 96 + P iq ip * M iq iq *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 48 + P iq ip * M iq iq *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 + P iq ip * M iq iq *
        path1 R 3 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 96 - P iq iq * M ip ip *
        path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - P iq iq * M ip ip *
        path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 16 + P iq iq * M iq ip *
        path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ (3 : ℕ) / 16 - 3 * P iq iq * M iq ip *
        path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq iq * M iq ip *
        path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ (3 : ℕ) / 32 + P iq iq * M iq ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ (3 : ℕ) / 16 - 3 * P iq iq * M iq ip *
        path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - 3 * P iq iq * M iq ip *
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ (3 : ℕ) / 32 - P iq iq * M iq ip *
        pathSq R 1 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip *
        pathSq R 3 (rowS C 1) (colS P 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip *
        pathSq R 1 (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip *
        pathSq R (-1) (rowS P 1) (colS C 1) * ci ν ^ (2 : ℕ) / 8 + P iq iq * M iq iq *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ (3 : ℕ) / 24 + P iq iq * M iq iq *
        path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ (3 : ℕ) / 24 + C ip ip * C ip iq * C iq ip * P iq
        ip *
        ci ν ^ (4 : ℕ) / 64 - C ip ip * C iq ip * C iq iq * P ip ip * ci ν ^ (4 : ℕ) / 64 - 7 * C
        ip ip *
        C iq ip * C iq iq * P iq iq * ci ν ^ (4 : ℕ) / 64 - 5 * C ip ip * P ip ip * P iq ip * M iq
        iq *
        ci ν ^ (4 : ℕ) / 576 - 3 * C ip ip * P ip ip * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 64 - C
        ip ip *
        P ip iq * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 64 + 3 * C ip ip * P iq ip * P iq iq * M ip
        ip *
        ci ν ^ (4 : ℕ) / 64 - 11 * C ip ip * P iq ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 288 - C
        ip iq *
        C iq ip * C iq iq * P iq ip * ci ν ^ (4 : ℕ) / 64 + C ip iq * P ip ip * P iq ip * M iq ip *
        ci ν ^ (4 : ℕ) / 192 + 11 * C ip iq * P iq ip * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 192
        + 7 * C iq ip *
        P ip ip * P ip iq * M iq ip * ci ν ^ (4 : ℕ) / 64 - C iq ip * P ip ip * P iq ip * M ip iq *
        ci ν ^ (4 : ℕ) / 192 + C iq ip * P ip ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 48 - 3 * C
        iq ip *
        P ip iq * P iq ip * M ip ip * ci ν ^ (4 : ℕ) / 64 + 7 * C iq ip * P ip iq * P iq ip * M iq
        iq *
        ci ν ^ (4 : ℕ) / 192 + C iq ip * P ip iq * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 64 - 11 * C
        iq ip *
        P iq ip * P iq iq * M ip iq * ci ν ^ (4 : ℕ) / 192 + 5 * C iq iq * P ip ip * P iq ip * M iq
        iq *
        ci ν ^ (4 : ℕ) / 576 + 3 * C iq iq * P ip ip * P iq iq * M iq ip * ci ν ^ (4 : ℕ) / 64 + C
        iq iq *
        P ip iq * P iq ip * M iq ip * ci ν ^ (4 : ℕ) / 64 - 3 * C iq iq * P iq ip * P iq iq * M ip
        ip *
        ci ν ^ (4 : ℕ) / 64 + 11 * C iq iq * P iq ip * P iq iq * M iq iq * ci ν ^ (4 : ℕ) / 288] (R
        3 *ᵥ
        ((path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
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
        ci ν ^ (3 : ℕ) / 4 + P iq ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 48) • (colS C 0) +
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
        P iq iq * M iq iq * ci ν ^ (3 : ℕ) / 24) • (colS C 1) +
        (path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) * ci ν / 4 +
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
        (colS M 0) + (path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) * ci ν / 6 +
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
        (colS M 1) + (path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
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
        M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8) • (colS P
        1) +
        (-C ip ip * path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 - C ip ip *
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
        ci ν / 2 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) * ci ν / 2 - P ip ip *
        path1 R (-1) (rowS P 0) (colS M 0) * ci ν / 2 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) *
        ci ν / 2 - C ip ip * C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip * P ip iq *
        ci ν ^ (2 : ℕ) / 4 - C ip iq * C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 4 + P ip ip * P ip iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 4 - P ip ip * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 8 - P ip iq * P iq iq
        * M iq ip *
        ci ν ^ (2 : ℕ) / 4) • (R 3 *ᵥ (colS C 0)) + (C ip ip ^ (2 : ℕ) * P iq ip * ci ν ^ (2 : ℕ) /
        16 - C ip ip *
        path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) *
        ci ν / 4 - P iq ip ^ (2 : ℕ) * M ip iq * ci ν ^ (2 : ℕ) / 16 - P iq ip *
        path1 R 1 (rowS C 0) (colS C 0) * ci ν / 4 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
        ci ν / 4 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) * ci ν / 4 - P iq iq ^ (2 : ℕ) * M
        iq ip *
        ci ν ^ (2 : ℕ) / 8 - M iq ip * path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 - C ip ip * C iq
        ip *
        P ip ip * ci ν ^ (2 : ℕ) / 8 - C ip ip * C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 - C ip ip
        * C iq iq *
        P iq ip * ci ν ^ (2 : ℕ) / 16 - C ip iq * C iq ip * P iq ip * ci ν ^ (2 : ℕ) / 8 + P ip iq
        * P iq ip *
        M iq ip * ci ν ^ (2 : ℕ) / 16) • (R 3 *ᵥ (colS C 1)) + (-C ip ip * P ip ip ^ (2 : ℕ) * ci ν
        ^ (2 : ℕ) / 8 -
        C ip ip * path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 - C ip ip * P ip iq * P iq ip *
        ci ν ^ (2 : ℕ) / 16) • (R 3 *ᵥ (colS M 0)) + (-C ip ip * path1 R 3 (rowS P 1) (colS P 0) *
        ci ν / 6 - C ip ip * P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 - C ip ip * P iq ip * P iq iq *
        ci ν ^ (2 : ℕ) / 24) • (R 3 *ᵥ (colS M 1)) + (-path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C
        0) -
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
        C iq iq * P iq ip * M ip iq * ci ν ^ (2 : ℕ) / 16) • (R 3 *ᵥ (colS P 0)) + (C ip ip ^ (2 :
        ℕ) *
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
        C iq ip * P iq iq * M iq iq * ci ν ^ (2 : ℕ) / 4) • (R 3 *ᵥ (colS P 1)) +
        (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 + path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 +
        C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P ip iq * ci ν ^ (2 : ℕ) / 4)
        • (C.toBlocks₂₂ *ᵥ (R 3
        *ᵥ (colS C 0))) + (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 +
        path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq
        ip *
        P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip * P iq iq * ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip *
        ci ν ^ (2 : ℕ) / 16) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) + (P ip ip ^ (2 : ℕ) * ci ν ^
        (2 : ℕ) / 8 +
        path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip iq * P iq ip * ci ν ^ (2 : ℕ) / 16) •
        (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS M 0))) + (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 +
        P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 + P iq ip * P iq iq * ci ν ^ (2 : ℕ) / 24)
        • (C.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (colS M 1))) + (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 +
        path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 -
        C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C iq ip * C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip
        * M iq ip *
        ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip * ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2
        : ℕ) / 8 -
        P iq iq * M iq ip * ci ν ^ (2 : ℕ) / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (P ip ip
        ^ (2 : ℕ) *
        ci ν ^ (2 : ℕ) / 8 + path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip iq * P iq ip *
        ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS C 0))) + (path1 R 3 (rowS P 1) (colS
        P 0) *
        ci ν / 6 + P ip ip * P iq ip * ci ν ^ (2 : ℕ) / 12 + P iq ip * P iq iq * ci ν ^ (2 : ℕ) /
        24) •
        (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS C 1))) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq
        ip *
        P ip iq * ci ν ^ (2 : ℕ) / 4) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))) +
        (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
        C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip
        * P iq iq *
        ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ
        (colS P 1))) +
        (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ (2 : ℕ) / 4 + C
        iq ip *
        C iq iq * ci ν ^ (2 : ℕ) / 4 + P ip ip * M iq ip * ci ν ^ (2 : ℕ) / 4 - P iq ip * M ip ip *
        ci ν ^ (2 : ℕ) / 4 + P iq ip * M iq iq * ci ν ^ (2 : ℕ) / 8 - P iq iq * M iq ip * ci ν ^ (2
        : ℕ) / 4) •
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
        path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ (2 : ℕ) / 8 + C iq
        ip *
        P ip iq * ci ν ^ (2 : ℕ) / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) +
        (path1 R 3 (rowS C 1) (colS P 0) * ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 -
        C ip ip * P iq ip * ci ν ^ (2 : ℕ) / 16 + C iq ip * P ip ip * ci ν ^ (2 : ℕ) / 8 + C iq ip
        * P iq iq *
        ci ν ^ (2 : ℕ) / 8 + C iq iq * P iq ip * ci ν ^ (2 : ℕ) / 16) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 1))) +
        (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
        ci ν / 2 - C ip iq * M iq ip * ci ν ^ (2 : ℕ) / 4 - C iq ip * M ip iq * ci ν ^ (2 : ℕ) / 4)
        •
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C ip ip ^ (2 : ℕ) * P ip ip * ci ν / 2 + P ip ip *
        P ip iq * M iq ip * ci ν / 2) • (R 3 *ᵥ (R 3 *ᵥ (colS C 0))) + (C ip ip ^ (2 : ℕ) * P iq ip
        *
        ci ν / 4 + P ip iq * P iq ip * M iq ip * ci ν / 4) • (R 3 *ᵥ (R 3 *ᵥ (colS C 1))) + (2 *
        C ip ip * path1 R 1 (rowS C 0) (colS C 0) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) +
        2 * C ip ip * path1 R (-1) (rowS P 0) (colS M 0) + P ip iq *
        path1 R (-1) (rowS C 1) (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) + M iq ip *
        path1 R 1 (rowS C 0) (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) + C ip ip *
        C ip iq * C iq ip * ci ν + C ip ip * P iq ip * M ip iq * ci ν / 2 - C ip iq * P ip ip *
        M iq ip * ci ν / 2 + C ip iq * P iq iq * M iq ip * ci ν / 2 - C iq ip * P ip iq * M ip ip *
        ci ν / 2 + C iq ip * P ip iq * M iq iq * ci ν / 2) • (R 3 *ᵥ (R 3 *ᵥ (colS P 0))) +
        (C ip ip ^ (2 : ℕ) * C iq ip * ci ν / 2 + C ip ip * P iq iq * M iq ip * ci ν / 2 + C iq ip *
        P ip iq * M iq ip * ci ν / 2 + C iq iq * P iq iq * M iq ip * ci ν / 2) • (R 3 *ᵥ (R 3 *ᵥ
        (colS P 1))) + (-C ip ip * P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS C 0)))) + (-C ip ip * P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS C 1)))) + (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (colS P 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (colS P 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS M 1)))) +
        (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip * P ip ip *
        ci ν / 2) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0)))) + (-C ip ip * P iq ip *
        ci ν / 4) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1)))) +
        (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
        path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
        ci ν / 4) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip * C iq ip *
        ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1)))) +
        (-C ip ip * P ip ip * ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0)))) +
        (-C ip ip * P iq ip * ci ν / 4) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1)))) +
        (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (colS P 0)))) + (-path1 R (-1) (rowS C 1) (colS M 0) -
        path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
        ci ν / 2) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip ^ (3 : ℕ) - 2 * C ip
        ip *
        P ip iq * M iq ip - C iq iq * P ip iq * M iq ip) • (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) +
        (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))))) +
        (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))))) +
        (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))))) +
        (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))))) +
        (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))))) +
        (C iq ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))))) +
        (P ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))))) +
        (P iq ip * ci ν / 4) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))))) +
        (-M ip ip * ci ν / 2) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))))) +
        (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (R 3 *ᵥ
        (colS P 0))))) + (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ
        (colS P 0))))) + (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ (R 5 *ᵥ
        (colS P 1))))) + (P ip ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 0))))) + (P iq ip * ci ν / 4) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 1))))) + (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 1))))) + (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 1))))) + (P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 0))))) + (P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS M 1))))) + (-M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 0))))) + (P ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 0))))) + (P iq ip * ci ν / 4) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS C 1))))) + (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 1))))) + (-M ip ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (colS C 0))))) + (C iq ip * ci ν / 2) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1)
        *ᵥ (colS M 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1
        *ᵥ
        (R 1 *ᵥ (colS C 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 3 *ᵥ
        (C.toBlocks₂₂
        *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0))))) + (C ip ip ^ (2 : ℕ) + P ip iq * M iq ip) • (R 3 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0))))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
        (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1))))) + (C ip ip ^ (2 : ℕ) + P ip iq *
        M iq ip) • (R 3 *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) + (C ip ip ^ (2 : ℕ) +
        P ip iq * M iq ip) • (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) + (C ip ip *
        M iq ip + C iq iq * M iq ip) • (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) +
        (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) +
        (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) +
        (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) +
        (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) +
        (-C ip ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))) +
        (-M iq ip) • (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))))) +
        (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) +
        (-C ip ip) • (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))) +
        (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))))) +
        (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))))) +
        (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))))) +
        (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1)
        *ᵥ (colS M 0)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-M iq ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))))) + (-C ip ip) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))))) + (-C ip ip) • (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-C ip ip) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS C 0)))))) + (-M iq ip) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1)))))) + (-C ip ip) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0)))))) + (-M iq ip) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS C 1)))))) + (-C ip ip) • (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (colS M 0)))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS C 0))))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ
        (R 3 *ᵥ (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂
        *ᵥ (R 1 *ᵥ (colS C 0))))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) + (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (C.toBlocks₂₂ *ᵥ
        (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂
        *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ
        (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ
        (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))))) + (P.toBlocks₂₂
        *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))))) +
        (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ
        (colS P 0))))))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1
        *ᵥ (colS C 0))))))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS M 0))))))) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ
        (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))))))

/-! ## The harmonic recursion gives them -/

variable (D : HData Y)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(1)` in resolvent form, for every stable block** (real
harmonic data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c4_p1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    c4 D 1 = resC4p1 D.ν D.res D.C D.Ap D.Am := by
  have z0m1 : (c0 (-1) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  rw [resC4p1, c4, rhs4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [(congrArg cj (c3_m1 D hC hP)).trans
      (cj_resC3m1 _ _ _ _ _ (res_map_star D) hC hP), cj_c2_m1 D hC hP, cj_c1_m1 D hP, z0m1]
  simp only [c3_m1 D hC hP, resC3m1, c3_p1 D hC hP, resC3p1, c3_p3 D hC hP, resC3p3, c2_p1 D hP,
    resC2p1, c1_p1, resC1p1, z0m1, c0_one,
    mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', h3, h3',
    star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, resA3, resB3,
      path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub]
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
/-- **The fourth-order harmonic `c₄(3)` in resolvent form, for every stable block** (real
harmonic data: `conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`). -/
@[tmio T, powerlib_foundation] theorem c4_p3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    c4 D 3 = resC4p3 D.ν D.res D.C D.Ap D.Am := by
  have z1m3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0p3 : (c0 3 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0m3 : (c0 (-3) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := coeffs_resolvent_form D hC hP
  rw [resC4p3, c4, rhs4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [(congrArg cj (c3_m3 D hC hP)).trans
      (cj_resC3m3 _ _ _ _ _ (res_map_star D) hC hP), cj_c2_m3 D hP, z1m3, z0p3, z0m3]
  simp only [c3_p1 D hC hP, resC3p1, c3_p3 D hC hP, resC3p3, c3_p5 D hC hP, c2_p3 D, resC2p3,
    c1_p3, resC1p3, z1m3, z0p3, z0m3,
    c0_one, mulVec_elim, elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', h3,
    h3', star_zero, star_one]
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

end powerlib.ParametricResonance.ModalFifthHarmonicsPos
