import theorem.Dynamics.QPolyIdentity
import theorem.ParametricResonance.ModalFifthOrder

/-! # Block cores at fifth order: the pump `b₅` as an expanded sum of path words

`ModalFifthOrder.resB5` states the fifth-order pump `b₅` of a block core in resolvent form as
the pair projection `(C c₄(−1) + A₊ c₄(−3) + A₋ c₄(1))_q` of the fourth-order harmonics
`ModalFifthHarmonicsNeg.resC4m3`, `resC4m1`, `ModalFifthHarmonicsPos.resC4p1`, `resC4p3`. This
file distributes it: `b₅` is one polynomial (2784 monomials) in the critical entries `X_ab`
(`X = C, A₊, A₋`, `a, b ∈ {p, q}`), the critical unit `(jν)⁻¹` and the path words
`u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`, `ModalFourthOrder.pathW`) through at
most four resolvents `R(m) = (jmν − A_s)⁻¹`, `m = −5, …, 5` odd; each monomial carries four
inverse frequencies.

* `resB5x`: the expanded sum, in three parts (from `C`, `A₊`, `A₋`), each grouped by the powers
  of `(jν)⁻¹`.
* `resB5_expanded`: `resB5 ν R C P M = resB5x ν R C P M` for all `ν`, `R`, `C`, `P`, `M` (proof:
  distribution of `mulVec` and `dotProduct` and `ring`, part by part).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal
  matrices `C`, `P`, `M` (an identity of polynomials in non-commuting path words).
* With like terms combined across the three parts: `ModalFifthMergedB.resB5_merged`.
* The other coefficient `a₅`: `ModalFifthExpandedA` (`resA5x`, `resA5_expanded`).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (`b₅` as one expanded sum of path words, left open
in `theorem/ParametricResonance/ModalFifthOrder.lean`, Scope); symbolic evaluation of the harmonic
recursion with non-commuting path words (checked numerically outside the library against a direct
recursion, `|Y| = 3`, random real harmonic data; proved here by `ring`);
`ModalFifthOrder.resB5`, `ModalThirdOrder.mulVec_elim`
(`theorem/ParametricResonance/ModalFifthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`).

Results.
* `resB5x` — the expanded sum of path words (definition).
* `resB5_expanded` — the resolvent form is the expanded sum.

Corrections.
None: an expansion of `ModalFifthOrder.resB5` (a definition and its identity).

Family and connection conclusions.
None: an identity of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthExpandedB

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (pathW)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalFifthOrder (resB5)

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order pump `b₅` as an expanded sum of path words**: `(C c₄(-1) + A₊ c₄(-3) + A₋
c₄(1))_q` distributed into monomials in the critical entries, `(jν)⁻¹` and path words through at
most four resolvents (922 + 886 + 1107 monomials, from `C`, `A₊`, `A₋` in turn), each part grouped
by the powers of `(jν)⁻¹`. -/
def resB5x (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * M ip iq / 16 + C ip iq *
      C iq ip ^ (3 : ℕ) * M ip iq / 16 + C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * M iq ip / 16 -
      C iq ip ^ (2 : ℕ) * C iq iq ^ (2 : ℕ) * M ip iq / 16 + C iq ip ^ (2 : ℕ) * P ip iq *
      M ip ip ^ (2 : ℕ) / 32 + C iq ip ^ (2 : ℕ) * P ip iq * M iq iq ^ (2 : ℕ) / 8 +
      C iq ip ^ (2 : ℕ) * P iq ip * M ip iq ^ (2 : ℕ) / 16 - C ip ip ^ (2 : ℕ) * C ip iq * C iq ip *
      M iq ip / 16 + C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * M iq iq / 8 + C ip ip *
      C iq ip ^ (2 : ℕ) * C iq iq * M ip iq / 8 - C ip iq * C iq ip * C iq iq ^ (2 : ℕ) *
      M iq ip / 16 - C ip iq * C iq ip ^ (2 : ℕ) * C iq iq * M iq iq / 8 - C ip iq * C iq ip *
      P ip iq * M iq ip ^ (2 : ℕ) / 4 - C ip iq * C iq ip * P iq ip * M iq iq ^ (2 : ℕ) / 32 - 3 *
      C iq ip ^ (2 : ℕ) * P ip ip * M ip ip * M ip iq / 64 + C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
      M iq iq / 64 - 3 * C iq ip ^ (2 : ℕ) * P ip iq * M ip ip * M iq iq / 16 - 17 *
      C iq ip ^ (2 : ℕ) * P ip iq * M ip iq * M iq ip / 64 - C iq ip ^ (2 : ℕ) * P iq iq * M ip ip *
      M ip iq / 32 - C iq ip ^ (2 : ℕ) * P iq iq * M ip iq * M iq iq / 32 + C ip ip * C ip iq *
      C iq ip * C iq iq * M iq ip / 8 + C ip ip * C iq ip * P ip ip * M ip iq * M iq ip / 128 - 3 *
      C ip ip * C iq ip * P iq ip * M ip ip * M ip iq / 64 + 3 * C ip ip * C iq ip * P iq ip *
      M ip iq * M iq iq / 64 + C ip iq * C iq ip * P ip ip * M ip ip * M iq ip / 64 - 9 * C ip iq *
      C iq ip * P ip ip * M iq ip * M iq iq / 64 + C ip iq * C iq ip * P iq ip * M ip ip *
      M iq iq / 32 + 3 * C ip iq * C iq ip * P iq ip * M ip iq * M iq ip / 64 - C ip iq * C iq ip *
      P iq iq * M ip ip * M iq ip / 16 + C ip iq * C iq ip * P iq iq * M iq ip * M iq iq / 8 -
      C iq ip * C iq iq * P ip ip * M ip iq * M iq ip / 128 + 3 * C iq ip * C iq iq * P iq ip *
      M ip ip * M ip iq / 64 - 3 * C iq ip * C iq iq * P iq ip * M ip iq * M iq iq / 64) +
    ci ν ^ (3 : ℕ) * (C ip ip * C iq ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 1) / 8 +
      C ip ip ^ (2 : ℕ) * C iq ip * path1 R (-1) (rowS C 1) (colS M 1) / 8 + C ip ip *
      C iq ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 - C ip iq * C iq ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip iq * M iq ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS P 1) / 4 - C iq ip ^ (2 : ℕ) * C iq iq *
      path1 R (-1) (rowS C 0) (colS M 1) / 8 + C iq ip * C iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - C iq ip ^ (2 : ℕ) * C iq iq *
      path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq ip ^ (2 : ℕ) * P ip ip *
      path1 R 1 (rowS M 0) (colS M 1) / 16 + C iq ip ^ (2 : ℕ) * P ip ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 16 - C iq ip ^ (2 : ℕ) * P ip iq *
      path1 R 1 (rowS M 0) (colS M 0) / 8 - C iq ip ^ (2 : ℕ) * P ip iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 + C iq ip ^ (2 : ℕ) * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 1) / 8 - C iq ip ^ (2 : ℕ) * P iq iq *
      path1 R 1 (rowS M 0) (colS M 1) / 16 - C iq ip ^ (2 : ℕ) * M ip ip *
      path1 R 1 (rowS C 0) (colS C 1) / 8 + C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS C 0) (colS P 0) / 8 - C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS C 0) (colS P 0) / 8 + C iq ip ^ (2 : ℕ) * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS P 0) / 16 - C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS P 1) / 16 + C iq ip ^ (2 : ℕ) * M ip ip *
      path1 R 1 (rowS M 0) (colS P 1) / 8 - C iq ip ^ (2 : ℕ) * M ip ip *
      path1 R 3 (rowS M 0) (colS P 1) / 8 - C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS P 0) (colS C 0) / 8 + C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS P 0) (colS C 0) / 8 - C iq ip ^ (2 : ℕ) * M ip ip *
      path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS C 0) / 16 + C iq ip ^ (2 : ℕ) * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq *
      path1 R (-1) (rowS C 0) (colS C 0) / 8 - C iq ip ^ (2 : ℕ) * M ip iq *
      path1 R 1 (rowS C 1) (colS C 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq *
      path1 R 1 (rowS M 0) (colS P 0) / 8 - C iq ip ^ (2 : ℕ) * M ip iq *
      path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq *
      path1 R (-3) (rowS P 0) (colS M 0) / 8 - C iq ip ^ (2 : ℕ) * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 8 - C iq ip ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS P 1) / 8 - C iq ip ^ (2 : ℕ) * M iq iq *
      path1 R 1 (rowS M 0) (colS P 1) / 8 - C iq ip ^ (2 : ℕ) * M iq iq *
      path1 R (-3) (rowS P 0) (colS M 1) / 8 - P ip ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 1) (colS C 0) / 16 + C ip ip * C ip iq * C iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * C ip iq * C iq ip *
      path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * C ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 + C ip ip * C iq ip * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * C iq ip * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * C iq ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip ip * C iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 + C ip ip * C iq ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip * C iq ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * C iq ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) / 8 + C ip ip * C iq ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) / 8 + C ip ip * C iq ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip ip * P ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 + C ip ip * P iq ip * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - 3 * C ip ip * P iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 32 + C ip ip * P iq iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 + C ip ip * M ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) / 8 + C ip ip * M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) / 64 - C ip ip * M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) / 8 - C ip iq * C iq ip * C iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip iq * C iq ip * C iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * C iq ip * P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) / 8 - C ip iq * C iq ip * P ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * C iq ip * P iq ip *
      path1 R 1 (rowS M 0) (colS M 0) / 16 + C ip iq * C iq ip * P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 - C ip iq * C iq ip * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 16 + C ip iq * C iq ip * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip iq * C iq ip * M ip ip *
      path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip iq * C iq ip * M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 + C ip iq * C iq ip * M ip ip *
      path1 R 1 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * M ip ip *
      path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * M ip ip *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip iq * C iq ip * M ip ip *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq ip * M iq ip *
      path1 R 1 (rowS C 0) (colS C 0) / 8 + C ip iq * C iq ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 0) / 4 - C ip iq * C iq ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) / 8 + C ip iq * C iq ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 0) / 4 - C ip iq * C iq ip * M iq ip *
      path1 R 3 (rowS M 0) (colS P 0) / 8 - C ip iq * C iq ip * M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * C iq ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) / 8 + C ip iq * C iq ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 0) / 4 - C ip iq * C iq ip * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) / 8 - C ip iq * C iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 8 - C ip iq * C iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 - C ip iq * C iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 + C ip iq * P iq ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 16 + C ip iq * M ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) / 32 + 3 * C ip iq * M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 0) / 32 - C iq ip * C iq iq * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 - C iq ip * C iq iq * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) / 32 - C iq ip * C iq iq * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) / 8 - C iq ip * C iq iq * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 - C iq ip * C iq iq * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 8 - C iq ip * C iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 - C iq ip * C iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * C iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) / 8 - C iq ip * C iq iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) / 8 - C iq ip * P ip ip * M ip ip *
      path1 R 1 (rowS C 0) (colS M 0) / 8 + C iq ip * P ip ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq ip * P ip ip * M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) / 16 + C iq ip * P ip ip * M ip ip *
      path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * P ip ip * M ip ip *
      path1 R 3 (rowS M 0) (colS C 0) / 8 - C iq ip * P ip ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) / 16 - C iq ip * P ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS M 0) / 8 + 3 * C iq ip * P ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 32 + 3 * C iq ip * P ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) / 32 - C iq ip * P ip ip * M ip iq *
      path1 R 3 (rowS M 1) (colS C 0) / 8 - C iq ip * P ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) / 8 + 3 * C iq ip * P ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) / 32 - C iq ip * P ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS C 1) / 8 + 3 * C iq ip * P ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) / 32 + C iq ip * P ip ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 16 - C iq ip * P ip iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 - C iq ip * P ip iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) / 8 - C iq ip * P ip iq * M ip ip *
      path1 R 1 (rowS M 1) (colS C 0) / 8 - C iq ip * P ip iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) / 8 - C iq ip * P ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 4 + C iq ip * P ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 + C iq ip * P ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) / 4 - C iq ip * P ip iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) / 4 + C iq ip * P ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) / 4 + C iq ip * P ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 4 + C iq ip * P ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 4 - C iq ip * P iq ip * M ip ip *
      path1 R 1 (rowS C 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 1) / 8 + C iq ip * P iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq ip * P iq ip * M ip ip *
      path1 R 3 (rowS M 0) (colS C 1) / 16 + C iq ip * P iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq ip * P iq ip * M ip iq *
      path1 R 1 (rowS C 1) (colS M 1) / 16 - 3 * C iq ip * P iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 16 + C iq ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * P iq ip * M ip iq *
      path1 R 3 (rowS M 1) (colS C 1) / 16 - C iq ip * P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 1) / 16 - C iq ip * P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq ip * P iq iq * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - C iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 16 + C iq ip * M ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS P 0) / 8 - C iq ip * M ip ip * M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) / 16 + 3 * C iq ip * M ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS P 0) / 32 - C iq ip * M ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) / 16 + C iq ip * M ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS C 0) / 8 - C iq ip * M ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) / 8 - C iq ip * M ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS P 1) / 8 - C iq ip * M ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) / 8 - C iq ip * M ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS C 1) / 8 + C iq ip * M ip ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) / 8 - C iq ip * M ip iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) / 8 + 3 * C iq ip * M ip iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS P 0) / 32 + 7 * C iq ip * M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) / 32 - C iq ip * M ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) / 8 + 3 * C iq ip * M ip iq * M iq ip *
      path1 R (-3) (rowS P 0) (colS C 0) / 32 - C iq ip * M ip iq * M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) / 16 - C iq ip * M ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 0) / 32 - C iq ip * M ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) / 16 + C iq ip * M iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS P 1) / 4 + C iq ip * M iq ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS C 1) / 4 + C iq iq * P ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - C iq iq * P iq ip * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 + 3 * C iq iq * P iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 32 - C iq iq * P iq iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - C iq iq * M ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) / 8 - C iq iq * M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) / 64 + C iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) / 8 - P ip ip * M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) / 32 - P ip iq * M ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) / 4 + P ip iq * M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 4 + P iq ip * M ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 16 - P iq ip * M ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 16) +
    ci ν ^ (2 : ℕ) * (-C iq ip ^ (2 : ℕ) *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 4 - C iq ip ^ (2 : ℕ) *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 4 - C iq ip ^ (2 : ℕ) *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 - C iq ip ^ (2 : ℕ) *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 - C iq ip ^ (2 : ℕ) *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip ^ (2 : ℕ) *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 + M ip ip ^ (2 : ℕ) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 + M ip ip ^ (2 : ℕ) *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip ip * C iq ip ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 0) (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * C iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 + C ip ip * C iq ip ^ (2 : ℕ) *
      pathSq R 1 (rowS M 0) (colS C 1) / 4 - C ip ip * C iq ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 - C ip ip * C iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 - C ip ip * P iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 16 - C ip ip * M ip ip ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 1) (colS P 0) / 8 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 - C ip ip * path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * path1 R (-1) (rowS C 1) (colS P 1) *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 + C ip iq * C iq ip ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip iq * C iq ip ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 + C ip iq * C iq ip ^ (2 : ℕ) *
      pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip iq * C iq ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip iq * C iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip iq * C iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 - C ip iq * C iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 - C ip iq * C iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 - C ip iq * C iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + C ip iq * P iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 - C ip iq * M iq ip ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 1) (colS P 1) / 4 - C ip iq * M iq ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 - C ip iq * M iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - C ip iq * M iq ip *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS C 0) / 4 + C ip iq *
      path1 R (-1) (rowS C 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + C iq ip *
      C iq iq * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 + C iq ip * C iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 - C iq ip * P ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 + C iq ip * P ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P ip ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip * P ip ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip * P ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 + C iq ip * P ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 + C iq ip * P ip iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 + C iq ip * P ip iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq ip * P ip iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 - C iq ip * P iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip ^ (2 : ℕ) * M ip ip *
      pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C iq ip ^ (2 : ℕ) * M ip ip *
      pathSq R 1 (rowS M 0) (colS P 1) / 4 - C iq ip ^ (2 : ℕ) * M ip ip *
      pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip * M ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M ip ip *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M ip ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + C iq ip * M ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 + C iq ip * M ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 + C iq ip * M ip ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + C iq ip * M ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 + C iq ip * M ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M ip ip *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M ip ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip * M ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip * M ip ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 + C iq ip * M ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip ^ (2 : ℕ) * M ip iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 - C iq ip * M ip iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M ip iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 - C iq ip * M ip iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M ip iq *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 - C iq ip * M ip iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip * M ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M iq ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 4 - C iq ip * M iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 4 - C iq ip * M iq ip *
      path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip * M iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 4 - C iq ip * M iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 4 - C iq ip * M iq ip *
      path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 4 - C iq ip * M iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip ^ (2 : ℕ) * M iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 1) (colS P 1) / 4 + C iq ip ^ (2 : ℕ) * M iq iq *
      pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip ^ (2 : ℕ) * M iq iq *
      pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      path1 R (-1) (rowS C 0) (colS M 0) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      path1 R 1 (rowS M 0) (colS C 0) / 4 - C iq ip * path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 1 (rowS M 0) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS C 0) *
      path1 R (-1) (rowS C 0) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS C 0) *
      path1 R 1 (rowS M 0) (colS C 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      path1 R (-1) (rowS C 1) (colS M 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      path1 R 1 (rowS M 1) (colS C 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R 1 (rowS M 0) (colS P 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R 3 (rowS M 0) (colS P 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R (-3) (rowS P 0) (colS M 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
      path1 R 1 (rowS C 1) (colS C 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
      path1 R (-1) (rowS C 1) (colS C 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS P 0) *
      path1 R (-1) (rowS M 0) (colS M 0) / 8 + C iq ip * path1 R (-1) (rowS C 0) (colS P 1) *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 - C iq ip * path1 R 1 (rowS C 1) (colS C 0) *
      path1 R 1 (rowS M 0) (colS C 1) / 4 + C iq ip * path1 R 1 (rowS C 1) (colS C 1) *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 - C iq ip * path1 R 3 (rowS C 1) (colS P 0) *
      path1 R 1 (rowS M 0) (colS M 1) / 8 - C iq ip * path1 R (-1) (rowS C 1) (colS C 0) *
      path1 R 1 (rowS M 0) (colS C 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
      path1 R 1 (rowS M 0) (colS P 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
      path1 R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R 3 (rowS M 0) (colS P 0) / 4 + C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R (-1) (rowS P 1) (colS M 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS P 0) *
      path1 R (-1) (rowS M 0) (colS M 1) / 8 + C iq ip * path1 R (-1) (rowS C 1) (colS P 1) *
      path1 R (-1) (rowS M 0) (colS M 0) / 8 - C iq ip * path1 R (-1) (rowS C 1) (colS P 1) *
      path1 R (-1) (rowS M 1) (colS M 1) / 4 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
      path1 R 1 (rowS M 0) (colS P 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
      path1 R 3 (rowS M 0) (colS P 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
      path1 R (-3) (rowS P 0) (colS M 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS C 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS C 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS M 0) *
      path1 R 1 (rowS P 0) (colS C 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS M 1) *
      path1 R 1 (rowS P 1) (colS C 0) / 8 - C iq ip * path1 R 1 (rowS M 0) (colS P 1) *
      path1 R 1 (rowS M 1) (colS C 0) / 4 + C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
      path1 R (-3) (rowS P 0) (colS C 0) / 8 - C iq ip * path1 R 1 (rowS M 1) (colS C 0) *
      path1 R (-3) (rowS P 0) (colS M 1) / 4 + C iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
      path1 R (-3) (rowS P 0) (colS C 1) / 4 + C iq iq * P iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 16 + C iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS C 1) (colS M 1) / 4 + C iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 + C iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + C iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 4 + P ip ip *
      M iq ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 + P ip ip * M iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 + P ip ip *
      path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS C 1) (colS M 1) / 4 - P ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS M 0) / 4 + P ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 8 + P ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 3 (rowS M 1) (colS C 0) / 4 + P ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) / 4 - P iq ip *
      M ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 1) (colS C 1) / 8 - P iq ip * M ip ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 - P iq ip * M ip ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 - P iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 1) (colS C 1) / 8 + P iq ip * M iq iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 + P iq ip * M iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS C 1) (colS M 1) / 4 + P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS C 1) (colS M 1) / 8 - P iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS M 1) / 8 - P iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 0) (colS C 0) / 4 + P iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 3 (rowS M 1) (colS C 1) / 8 - P iq iq * M iq ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 - P iq iq * M iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS C 1) (colS M 1) / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 4 + M ip ip * M iq ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS P 1) / 4 + M ip ip * M iq ip *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 1) (colS C 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 1) (colS C 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS C 1) (colS P 0) / 8 + M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-1) (rowS C 1) (colS P 0) / 8 - M ip ip *
      path1 R 1 (rowS C 1) (colS P 0) * path1 R (-1) (rowS C 1) (colS M 1) / 4 + M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) / 4 - M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 4 - M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 4 - M ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + M ip ip *
      path1 R (-1) (rowS C 1) (colS P 0) * path1 R (-1) (rowS M 0) (colS C 0) / 8 + M ip ip *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R (-3) (rowS C 1) (colS M 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R (-1) (rowS M 1) (colS C 0) / 4 - M ip iq *
      M iq ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS P 0) / 16 - M ip iq * M iq ip *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 - M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS C 1) (colS C 0) / 4 - M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) / 4 - M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 0) / 4 - M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS C 1) (colS P 0) / 16 - M ip iq *
      path1 R (-1) (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS C 0) / 16 - M iq ip *
      M iq iq * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS P 1) / 4 - M iq ip * M iq iq *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 4 + M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * path1 R (-1) (rowS C 1) (colS M 1) / 4 - M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS C 0) / 4 + M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS C 1) (colS P 1) / 4 - M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS P 0) / 16 - M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS C 1) (colS M 1) / 4 - M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS P 1) / 4 - M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) / 4 + M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 (rowS P 0) (colS C 0) / 4 - M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) * path1 R (-1) (rowS M 0) (colS C 1) / 16 - M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R (-3) (rowS C 1) (colS M 1) / 4 + M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R 1 (rowS M 0) (colS C 0) / 4 - M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R (-1) (rowS M 1) (colS C 1) / 4 + M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS C 1) (colS M 1) / 8 - M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS C 1) (colS P 1) / 4 + M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 8 - M iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) / 4 + C ip ip * C ip iq *
      C iq ip * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + C ip ip * C ip iq * C iq ip *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip * C iq ip * C iq iq *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 + C ip ip * C iq ip * P ip ip *
      pathSq R 1 (rowS M 0) (colS M 0) / 4 - C ip ip * C iq ip * P ip ip *
      pathSq R (-1) (rowS M 0) (colS M 0) / 8 - C ip ip * C iq ip * P ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip * C iq ip * P iq ip *
      pathSq R 1 (rowS M 0) (colS M 1) / 8 + C ip ip * C iq ip * M ip ip *
      pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * C iq ip * M ip ip *
      pathSq R (-1) (rowS C 0) (colS C 0) / 4 - C ip ip * C iq ip * M ip ip *
      pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip ip * C iq ip * M ip ip *
      pathSq R 3 (rowS M 0) (colS P 0) / 4 + C ip ip * C iq ip * M ip ip *
      pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip * C iq ip * M ip ip *
      pathSq R (-3) (rowS P 0) (colS M 0) / 4 + C ip ip * C iq ip * M ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip ip * C iq ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS C 0) / 4 + C ip ip * C iq ip * M ip iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 4 + C ip ip * C iq ip * M ip iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip ip * C iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 - C ip ip * P ip ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 + C ip ip * P iq ip * M ip ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 + C ip ip * P iq ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * P iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS M 1) / 8 + C ip ip * P iq iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 - C ip ip * M ip ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS P 1) / 4 + C ip ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS P 1) / 4 - C ip iq * C iq ip * C iq iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * C iq ip * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 0) / 4 + C ip iq * C iq ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) / 2 - C ip iq * C iq ip * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip iq * C iq ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - C ip iq * C iq ip * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 0) / 4 + C ip iq * C iq ip * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 + C ip iq * C iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 0) / 4 + C ip iq * C iq iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 0) / 4 + C ip iq * P iq ip * M ip ip *
      pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip iq * P iq ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 - C ip iq * P iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip iq * P iq iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * M ip ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS P 0) / 8 - C ip iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS P 0) / 8 + C iq ip * C iq iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C iq ip * C iq iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip * C iq iq * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip * C iq iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 + C iq ip * P ip ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C iq ip * P ip ip * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) / 8 - C iq ip * P ip ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) / 8 - C iq ip * P ip iq * M ip ip *
      pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C iq ip * P ip iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C iq ip * P ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 - C iq ip * P ip iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) / 4 + C iq ip * P ip iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) / 4 - C iq ip * P ip iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C iq ip * P iq ip * M ip iq *
      pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C iq ip * P iq ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 1) / 8 + C iq ip * P iq ip * M ip iq *
      pathSq R 1 (rowS M 0) (colS C 0) / 8 + C iq ip * P iq iq * M ip ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 - C iq ip * P iq iq * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C iq ip * P iq iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS M 1) / 4 + C iq ip * P iq iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS C 1) / 4 - C iq ip * P iq iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS M 1) / 4 - C iq ip * M ip ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS P 0) / 8 + C iq ip * M ip ip * M iq ip *
      pathSq R 1 (rowS C 0) (colS P 1) / 4 + C iq ip * M ip ip * M iq ip *
      pathSq R (-1) (rowS P 0) (colS C 1) / 4 - C iq ip * M ip ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS P 1) / 4 - C iq ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS P 0) / 8 + C iq ip * M ip iq * M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS P 1) / 8 - C iq ip * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 0) (colS C 0) / 8 + C iq ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) / 4 + C iq ip * M ip iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS P 0) / 8 - C iq ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 0) (colS P 1) / 4 - C iq ip * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 0) (colS C 1) / 4 - C iq iq * P iq ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 16 + C iq iq * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS P 0) / 16 - P ip ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 0) / 8 - P ip ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 + P ip iq * M ip ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 0) / 4 - P ip iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 0) / 4 + P iq ip * M ip ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS C 0) / 8 + P iq ip * M ip ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 + P iq ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) / 16 - P iq iq * M ip ip * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 + P iq iq * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 0) / 4 + P iq iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 2) +
    ci ν * (-C iq ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) / 2 - C iq ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) / 2 - C iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C iq ip * pathW (rowS C 0) [R (-1), P.toBlocks₂₂,
      R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C iq ip * pathW (rowS C 1) [R (-1),
      C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS C 1)
      [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C iq ip * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + C iq ip * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS C 1)
      [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C iq ip *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip *
      pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
      C iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) / 2 - C iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS C 0) / 2 + P ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3] (colS C 0) / 2 + P iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS M 1) / 4 + P iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1] (colS M 1) / 4 + P iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3] (colS C 1) / 4 - M ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂,
      R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS C 1) [R (-1),
      P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS C 1)
      [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 +
      path1 R 3 (rowS C 0) (colS P 0) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS C 0) (colS M 0) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 -
      path1 R (-1) (rowS C 0) (colS M 0) *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 4 - path1 R (-1) (rowS C 1) (colS C 0) *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS C 1) (colS C 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-1) (rowS C 1) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-1) (rowS C 1) (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 -
      path1 R (-1) (rowS C 1) (colS C 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS C 1) (colS C 0) *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 +
      path1 R (-1) (rowS C 1) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-1) (rowS C 1) (colS P 0) *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 -
      path1 R (-1) (rowS C 1) (colS P 0) *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 -
      path1 R (-1) (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 -
      path1 R (-1) (rowS C 1) (colS P 1) *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS C 1) (colS P 1) *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS C 1) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 -
      path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 -
      path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 -
      path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS M 0) (colS M 0) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 -
      path1 R (-1) (rowS M 0) (colS M 0) *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 1) (colS P 0) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS P 1) / 2 -
      path1 R (-1) (rowS M 1) (colS M 0) *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 + path1 R 1 (rowS P 1) (colS C 0) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 2 +
      path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 2 -
      C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
      C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
      C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 + C ip ip *
      C iq ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
      C iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip *
      C iq ip * pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip *
      C iq ip * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip *
      C iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip *
      C iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip *
      C iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip *
      C iq ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip *
      C iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * C iq ip *
      pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C ip ip * C iq ip *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C iq ip *
      pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * C iq ip *
      pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip * C iq ip *
      pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * C iq ip *
      pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C iq ip *
      pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * P ip ip *
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip * P ip ip *
      pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 - C ip ip * P iq ip *
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip *
      pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) *
      M ip ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip *
      pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip *
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip *
      pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
      pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip * M ip ip *
      pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip * M ip ip *
      pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 - C ip ip *
      path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + C ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 + C ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 2 - C ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 2 + C ip ip *
      path1 R (-1) (rowS C 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 + C ip ip *
      path1 R (-1) (rowS C 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 + C ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + C ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS P 0) / 4 - C ip ip *
      path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + C ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS P 1) / 2 - C ip ip *
      path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 - C ip iq *
      C iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
      C iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq *
      C iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip iq *
      C iq ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 - C ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 - C ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C iq ip *
      M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * M iq ip *
      pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M iq ip *
      pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip * M iq ip *
      pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip * M iq ip *
      pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip * M iq ip *
      pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M iq ip *
      pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C iq ip * M iq ip *
      pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 - C iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + C iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C iq ip *
      path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + C iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + C iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 2 + C iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + C iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + C iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 - C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C iq ip *
      path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + C iq ip *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 2 + C iq ip *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + C iq ip *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + C iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 - C iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + C iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C iq ip *
      path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 - P ip ip *
      path1 R 1 (rowS C 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + P ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + P ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 - P ip ip *
      path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 - P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 - P iq ip *
      M ip iq * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip *
      M ip iq * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip *
      M ip iq * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip *
      M ip iq * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
      path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 - P iq ip *
      path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 + P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 - P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 - P iq iq *
      M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq *
      M iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - P iq iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - P iq iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 - P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + M ip ip *
      path1 R 1 (rowS C 0) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 - M ip ip *
      path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + M ip ip *
      path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 - M ip ip *
      path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + M ip ip *
      path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 2 + M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + M ip ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + M ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 + M ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 + M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS P 0) / 4 + M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS P 0) / 4 - M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 + M iq ip *
      M iq iq * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip *
      M iq iq * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq ip *
      M iq iq * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 + M iq ip *
      M iq iq * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS P 0) / 4 - M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 - M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 2 - M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 4 + M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 + M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 + M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS C 1) (colS P 1) / 2 + M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 + M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) (rowS C 1) (colS P 0) / 4 + M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) (rowS C 1) (colS P 1) / 2 + M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS C 0) / 2 - M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) (rowS C 1) (colS M 1) / 2 - M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS P 1) / 2 + M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS P 1) / 2 - M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 - M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 2 + C ip ip *
      C ip iq * C iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * C ip iq *
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip * C iq ip *
      M ip ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip *
      M iq ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip *
      M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - C ip ip * C iq ip * M iq ip *
      pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * P iq ip * M ip iq *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P iq iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * M ip iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS P 0) / 4 - C ip ip * M iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip iq * C iq iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip iq * P ip ip * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip iq * P iq iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C iq ip * C iq iq * M ip ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * C iq iq * M iq ip *
      pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * C iq iq * M iq ip *
      pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - C iq ip * C iq iq * M iq ip *
      pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C iq ip * C iq iq * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * P ip iq * M ip ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C iq ip * P ip iq * M iq ip *
      pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq ip * P ip iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C iq ip * P ip iq * M iq ip *
      pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 + C iq ip * P ip iq * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq iq * P iq iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C iq iq * M ip iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS P 0) / 4 - C iq iq * M iq ip * M iq iq *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS P 1) / 2 - P ip iq * M ip ip * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 0) / 2) +
    (pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS C 1) [R (-1), C.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS C 1) [R (-1),
      C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) +
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
      R 1] (colS C 0) + pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
      R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS C 1) [R (-1), M.toBlocks₂₂,
      R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
      pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3),
      M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (3 : ℕ) * pathW (rowS C 1)
      [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS C 1) [R (-1),
      C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS C 1)
      [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
      pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
      pathW (rowS C 1) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
      C ip ip ^ (2 : ℕ) * pathW (rowS C 1) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
      C ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1, R 1] (colS C 0) - C ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1),
      C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂,
      R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂,
      R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂,
      R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂,
      R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1),
      P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1)
      [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
      pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
      C ip ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) -
      C ip ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) -
      C ip ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
      R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
      M.toBlocks₂₂, R (-1)] (colS M 0) + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) ^ (2 : ℕ) -
      M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1, R 1] (colS P 1) - M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂,
      R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1),
      C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂,
      R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1)
      [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
      pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
      M iq ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 1) - M iq ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
      M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS C 1) [R (-1),
      R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS C 1)
      [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS C 1)
      [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) -
      M iq ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS C 1) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1) [R (-1), C.toBlocks₂₂,
      R (-1), R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1)
      [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) *
      pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1)
      [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - path1 R (-1) (rowS C 1) (colS M 0) *
      pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂,
      R 1] (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R (-1), R (-1),
      P.toBlocks₂₂, R (-3)] (colS M 1) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1) [R (-1),
      C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) *
      pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
      path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂,
      R 1] (colS C 0) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1), C.toBlocks₂₂,
      R (-1), R (-1)] (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1)
      [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - path1 R 1 (rowS M 1) (colS C 0) *
      pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
      path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂,
      R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1), R (-1),
      P.toBlocks₂₂, R (-3)] (colS M 1) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1)
      [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R (-1) (rowS P 0) (colS M 0) *
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1) [R (-1), R (-1),
      M.toBlocks₂₂, R 1] (colS C 0) - pathSq R (-1) (rowS C 1) (colS C 1) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) - pathSq R (-1) (rowS C 1) (colS C 1) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) - pathSq R (-1) (rowS C 1) (colS C 1) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) - pathSq R (-1) (rowS C 1) (colS C 1) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) - pathSq R (-1) (rowS C 1) (colS C 1) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) - pathSq R (-1) (rowS C 1) (colS C 1) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) - pathSq R (-1) (rowS C 1) (colS M 0) *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) - C ip ip ^ (2 : ℕ) * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
      pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip *
      M iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip *
      M iq ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) +
      C ip ip * M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1,
      R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
      R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1),
      C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + 2 * C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) +
      2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1) [R (-1), R (-1),
      R (-1)] (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1),
      R (-1), R (-1)] (colS C 1) + 2 * C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
      pathSq R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) + C ip ip *
      pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS C 1) (colS M 0) + C ip ip *
      pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R 1 (rowS M 1) (colS C 0) + C ip ip *
      pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) + C ip ip *
      pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) -
      C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
      C iq iq * M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1),
      R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1,
      R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
      R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1),
      R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS C 1)
      [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS C 1)
      [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + C iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) +
      C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1), R (-1),
      R (-1)] (colS C 1) - P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 1) [R (-1), R (-1), R (-1),
      R (-1)] (colS C 1) + P ip iq * M iq ip * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1),
      R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1,
      R 1, R 1] (colS C 0) + P ip iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS C 0) + P ip iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS C 1) [R (-1),
      R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) + P ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) +
      M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1) [R (-1), R (-1),
      R (-1)] (colS C 1) + M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS C 1) [R (-1),
      R (-1), R (-1)] (colS M 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS C 1)
      [R (-1), R (-1), R (-1)] (colS C 1) + M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) + M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) +
      M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS C 1) [R (-1), R (-1),
      R (-1)] (colS M 0) + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1) [R (-1),
      R (-1), R (-1)] (colS C 1) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS C 1)
      [R (-1), R (-1), R (-1)] (colS C 1) + M iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
      pathSq R (-1) (rowS C 1) (colS M 0) + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
      pathSq R 1 (rowS M 1) (colS P 1) + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
      pathSq R (-3) (rowS P 1) (colS M 1) + M iq ip * pathSq R (-1) (rowS C 1) (colS M 0) *
      pathSq R (-1) (rowS P 0) (colS C 1) - C ip ip * C iq iq * M iq ip * pathW (rowS C 1) [R (-1),
      R (-1), R (-1), R (-1)] (colS C 1) - 2 * C ip ip * P ip iq * M iq ip * pathW (rowS C 1)
      [R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C iq iq * P ip iq * M iq ip * pathW (rowS C 1)
      [R (-1), R (-1), R (-1), R (-1)] (colS M 0))) +
  (ci ν ^ (4 : ℕ) * (-5 * C ip iq ^ (2 : ℕ) * P iq ip * M iq ip ^ (2 : ℕ) / 64 +
      C iq ip ^ (2 : ℕ) * P iq ip * M ip iq ^ (2 : ℕ) / 64 + P ip ip * P iq ip *
      M ip ip ^ (3 : ℕ) / 48 + P iq ip * P iq iq * M ip ip ^ (3 : ℕ) / 96 - P iq ip * P iq iq *
      M iq iq ^ (3 : ℕ) / 32 - P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M ip iq / 64 +
      P iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) * M iq ip / 256 - P iq ip ^ (2 : ℕ) * M ip iq *
      M iq iq ^ (2 : ℕ) / 128 + P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M iq ip / 64 +
      P iq iq ^ (2 : ℕ) * M ip iq * M iq ip ^ (2 : ℕ) / 32 + 3 * P iq iq ^ (2 : ℕ) * M iq ip *
      M iq iq ^ (2 : ℕ) / 64 - C ip ip * C iq ip * P iq iq * M ip ip ^ (2 : ℕ) / 32 -
      C ip ip ^ (2 : ℕ) * P iq ip * M ip iq * M iq ip / 256 + C ip ip ^ (2 : ℕ) * P iq iq *
      M ip ip * M iq ip / 16 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * M iq iq / 16 + C ip iq *
      C iq ip * P iq ip * M ip ip ^ (2 : ℕ) / 64 + 3 * C ip iq * C iq ip * P iq ip *
      M iq iq ^ (2 : ℕ) / 64 + C iq ip * C iq iq * P iq iq * M ip ip ^ (2 : ℕ) / 32 - 5 *
      C iq ip ^ (2 : ℕ) * P iq iq * M ip ip * M ip iq / 64 + 7 * C iq ip ^ (2 : ℕ) * P iq iq *
      M ip iq * M iq iq / 64 - C iq iq ^ (2 : ℕ) * P iq ip * M ip iq * M iq ip / 256 +
      C iq iq ^ (2 : ℕ) * P iq iq * M ip ip * M iq ip / 16 - C iq iq ^ (2 : ℕ) * P iq iq * M iq ip *
      M iq iq / 16 + P ip ip * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 32 - P ip ip * P iq iq *
      M ip iq * M iq ip ^ (2 : ℕ) / 64 - P ip ip * P iq iq * M iq ip * M iq iq ^ (2 : ℕ) / 16 + 3 *
      P ip iq * P iq ip * M ip ip ^ (2 : ℕ) * M iq ip / 32 - P ip iq * P iq ip * M ip iq *
      M iq ip ^ (2 : ℕ) / 64 - P ip iq * P iq ip * M iq ip * M iq iq ^ (2 : ℕ) / 32 + P ip iq *
      P iq iq * M ip ip * M iq ip ^ (2 : ℕ) / 4 - P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
      M iq iq / 4 - P iq ip * P iq iq * M ip ip ^ (2 : ℕ) * M iq iq / 32 + P iq ip * P iq iq *
      M ip ip * M iq iq ^ (2 : ℕ) / 16 + P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * M iq iq / 32 -
      P iq iq ^ (2 : ℕ) * M ip ip * M iq ip * M iq iq / 32 - 11 * C ip ip * C ip iq * P iq ip *
      M ip ip * M iq ip / 128 + 3 * C ip ip * C ip iq * P iq ip * M iq ip * M iq iq / 128 - 5 *
      C ip ip * C iq ip * P iq ip * M ip ip * M ip iq / 128 + 3 * C ip ip * C iq ip * P iq ip *
      M ip iq * M iq iq / 128 + C ip ip * C iq ip * P iq iq * M ip ip * M iq iq / 16 + 3 * C ip ip *
      C iq ip * P iq iq * M ip iq * M iq ip / 128 + C ip ip * C iq iq * P iq ip * M ip iq *
      M iq ip / 128 - C ip ip * C iq iq * P iq iq * M ip ip * M iq ip / 8 + C ip ip * C iq iq *
      P iq iq * M iq ip * M iq iq / 8 - 3 * C ip iq * C iq ip * P iq ip * M ip iq * M iq ip / 64 -
      3 * C ip iq * C iq ip * P iq iq * M ip ip * M iq ip / 64 + 7 * C ip iq * C iq ip * P iq iq *
      M iq ip * M iq iq / 64 + 11 * C ip iq * C iq iq * P iq ip * M ip ip * M iq ip / 128 - 3 *
      C ip iq * C iq iq * P iq ip * M iq ip * M iq iq / 128 + 5 * C iq ip * C iq iq * P iq ip *
      M ip ip * M ip iq / 128 - 3 * C iq ip * C iq iq * P iq ip * M ip iq * M iq iq / 128 -
      C iq ip * C iq iq * P iq iq * M ip ip * M iq iq / 16 - 3 * C iq ip * C iq iq * P iq iq *
      M ip iq * M iq ip / 128 + P ip ip * P iq ip * M ip ip * M ip iq * M iq ip / 288 - 5 *
      P ip ip * P iq ip * M ip iq * M iq ip * M iq iq / 144 - P ip iq * P iq ip * M ip ip *
      M iq ip * M iq iq / 16 + P iq ip * P iq iq * M ip ip * M ip iq * M iq ip / 576 + 17 *
      P iq ip * P iq iq * M ip iq * M iq ip * M iq iq / 576) +
    ci ν ^ (3 : ℕ) * (-M ip ip ^ (3 : ℕ) * path1 R (-3) (rowS P 1) (colS P 0) / 48 -
      C ip ip ^ (2 : ℕ) * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) / 8 + C ip iq *
      M iq ip ^ (2 : ℕ) * path1 R (-3) (rowS P 1) (colS C 1) / 4 + C iq ip ^ (2 : ℕ) * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) / 16 - C iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS C 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 - C iq iq ^ (2 : ℕ) * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 - P ip ip * M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS M 0) / 16 + 3 * P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS C 0) (colS C 0) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS C 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS C 0) (colS C 0) / 32 + P iq ip ^ (2 : ℕ) * M ip ip *
      path1 R 1 (rowS M 0) (colS M 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 0) (colS P 0) / 16 + 3 * P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R 3 (rowS M 0) (colS P 0) / 32 + P iq ip ^ (2 : ℕ) * M ip ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS M 0) (colS P 0) / 32 + 3 * P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS P 0) (colS M 0) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS M 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
      path1 R (-5) (rowS P 0) (colS M 0) / 32 - P iq ip ^ (2 : ℕ) * M ip iq *
      path1 R 1 (rowS M 1) (colS M 1) / 64 - P iq ip ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS M 0) (colS M 1) / 32 - P iq iq * M ip ip ^ (2 : ℕ) *
      path1 R (-3) (rowS C 1) (colS C 0) / 16 - P iq iq * M ip ip ^ (2 : ℕ) *
      path1 R (-1) (rowS M 1) (colS P 0) / 16 - P iq iq ^ (2 : ℕ) * M ip ip *
      path1 R (-3) (rowS M 1) (colS M 0) / 16 - P iq iq * M ip ip ^ (2 : ℕ) *
      path1 R (-5) (rowS P 1) (colS M 0) / 16 + P iq iq * M iq ip ^ (2 : ℕ) *
      path1 R (-1) (rowS C 0) (colS C 1) / 4 + P iq iq * M iq ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 0) (colS P 1) / 4 - P iq iq ^ (2 : ℕ) * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 32 + 3 * P iq iq ^ (2 : ℕ) * M iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) / 32 + P iq iq * M iq ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 0) (colS M 1) / 4 - P iq iq * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS C 1) (colS C 0) / 8 - P iq iq * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 1) (colS P 0) / 8 + P iq iq ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 16 - P iq iq * M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 - M ip ip ^ (2 : ℕ) * M iq ip *
      path1 R (-3) (rowS P 1) (colS P 1) / 32 + M ip iq * M iq ip ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS P 1) / 32 + 3 * M iq ip * M iq iq ^ (2 : ℕ) *
      path1 R (-3) (rowS P 1) (colS P 1) / 32 + C ip ip * C ip iq * P iq ip *
      path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip * C ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C iq ip * P iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 16 + C ip ip * C iq ip * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip * C iq ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C iq iq * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip * P iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 64 + C ip ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) / 64 + C ip ip * P iq ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) / 64 + C ip ip * P iq ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) / 64 + C ip ip * P iq iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) / 8 + C ip ip * P iq iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) / 8 + C ip ip * P iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * P iq iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) / 8 + C ip ip * P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P iq iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) / 8 - C ip ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * M ip ip * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 + C ip ip * M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 0) / 64 - C ip ip * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 - C ip iq * C iq ip * P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 + C ip iq * C iq ip * P iq ip *
      path1 R (-1) (rowS M 1) (colS M 1) / 16 - 3 * C ip iq * C iq ip * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * C iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq iq * P iq ip *
      path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * C iq iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 + 3 * C ip iq * P iq ip * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 0) / 32 - C ip iq * P iq ip * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) / 16 + 3 * C ip iq * P iq ip * M ip ip *
      path1 R 1 (rowS M 1) (colS C 0) / 32 - C ip iq * P iq ip * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip iq * P iq ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 16 + 3 * C ip iq * P iq ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 0) / 32 + 3 * C ip iq * P iq ip * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) / 32 - C ip iq * P iq ip * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) / 16 + 3 * C ip iq * P iq ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 0) / 32 + 3 * C ip iq * P iq ip * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) / 32 + 3 * C ip iq * P iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 32 + 3 * C ip iq * P iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 32 + C ip iq * P iq iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) / 4 + C ip iq * P iq iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 0) / 4 + C ip iq * P iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS C 0) / 4 + C ip iq * P iq iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 0) / 4 + C ip iq * M ip ip * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 0) / 32 + 3 * C ip iq * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 0) / 32 - C iq ip * C iq iq * P iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 16 - C iq ip * C iq iq * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 - C iq ip * C iq iq * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 + C iq ip * P iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip ip *
      path1 R (-3) (rowS C 0) (colS M 1) / 32 + C iq ip * P iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq ip * P iq ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 1) / 32 + C iq ip * P iq ip * M ip iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 32 + C iq ip * P iq ip * M ip iq *
      path1 R (-3) (rowS C 0) (colS M 0) / 16 - C iq ip * P iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 32 + C iq ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 0) (colS C 0) / 32 + C iq ip * P iq ip * M ip iq *
      path1 R (-1) (rowS M 0) (colS C 0) / 16 - C iq ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 1) / 32 - C iq ip * P iq ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS M 1) / 32 - C iq ip * P iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS C 1) / 32 - C iq ip * P iq iq * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq ip * P iq iq * M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) / 16 + C iq ip * P iq iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 1) / 8 - C iq ip * P iq iq * M ip ip *
      path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * P iq iq * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) / 16 + C iq ip * P iq iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 1) / 8 + 3 * C iq ip * P iq iq * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 32 + C iq ip * P iq iq * M ip iq *
      path1 R (-3) (rowS C 1) (colS M 0) / 8 + 3 * C iq ip * P iq iq * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) / 32 + C iq ip * P iq iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS C 0) / 8 + C iq ip * P iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) / 8 + 3 * C iq ip * P iq iq * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) / 32 + C iq ip * P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 1) / 8 + 3 * C iq ip * P iq iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) / 32 + C iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 - C iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - C iq ip * P iq iq * M iq iq *
      path1 R (-3) (rowS C 1) (colS M 1) / 8 + C iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) / 8 - C iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 8 - C iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS C 1) / 8 + 3 * C iq ip * M ip ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS C 0) / 32 + C iq ip * M ip ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 + 7 * C iq ip * M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 1) / 32 - C iq ip * M ip iq * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 0) / 32 - C iq iq * P iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 64 - C iq iq * P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) / 64 - C iq iq * P iq ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) / 64 - C iq iq * P iq ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) / 64 - C iq iq * P iq iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) / 8 - C iq iq * P iq iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) / 8 - C iq iq * P iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 + C iq iq * P iq iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) / 8 - C iq iq * P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) / 8 + C iq iq * P iq iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) / 8 + C iq iq * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 + C iq iq * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 8 - C iq iq * M ip ip * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 - C iq iq * M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 0) / 64 + C iq iq * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 + P ip ip * P iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS M 0) / 16 - P ip ip * P iq ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 24 - P ip ip * P iq ip * M ip ip *
      path1 R (-3) (rowS M 0) (colS M 0) / 48 - P ip ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS M 0) / 32 - P ip ip * P iq ip * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 48 - P ip ip * P iq ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 16 + 5 * P ip ip * P iq ip * M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) / 288 + P ip ip * P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS M 0) / 8 - P ip ip * P iq iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 - P ip ip * P iq iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS M 1) / 8 - P ip ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS M 0) / 8 - P ip ip * M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) / 32 - P ip iq * P iq ip * M ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) / 16 - P ip iq * P iq ip * M ip ip *
      path1 R (-3) (rowS M 1) (colS M 0) / 32 - P ip iq * P iq ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 32 + P ip iq * P iq ip * M iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) / 32 - P ip iq * P iq ip * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 32 - P ip iq * P iq iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 - P ip iq * M ip ip * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) / 4 + P ip iq * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 4 - P iq ip * P iq iq * M ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 48 - P iq ip * P iq iq * M ip ip *
      path1 R (-3) (rowS M 0) (colS M 0) / 24 + P iq ip * P iq iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS M 1) / 8 - 7 * P iq ip * P iq iq * M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 96 + P iq ip * P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS M 1) / 16 + P iq ip * P iq iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 32 + P iq ip * P iq iq * M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) / 18 + P iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS M 1) / 16 - P iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 1) / 16 + P iq ip * M ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) / 16 + P iq ip * M ip ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 32 + P iq ip * M ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) / 32 + P iq ip * M ip ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq ip * M ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 16 + 3 * P iq ip * M ip ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 32 + 3 * P iq ip * M ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) / 32 - P iq ip * M ip ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS C 1) / 16 + 3 * P iq ip * M ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) / 32 - P iq ip * M ip ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS P 1) / 16 + 3 * P iq ip * M ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) / 32 - P iq ip * M ip ip * M iq ip *
      path1 R (-5) (rowS P 0) (colS M 1) / 16 - P iq ip * M ip iq * M iq ip *
      path1 R 1 (rowS C 0) (colS C 0) / 64 + P iq ip * M ip iq * M iq ip *
      path1 R (-3) (rowS C 0) (colS C 0) / 32 - P iq ip * M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) / 64 - P iq ip * M ip iq * M iq ip *
      path1 R 3 (rowS M 0) (colS P 0) / 64 + P iq ip * M ip iq * M iq ip *
      path1 R (-1) (rowS M 0) (colS P 0) / 32 - P iq ip * M ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) / 64 - P iq ip * M ip iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) / 64 + P iq ip * M ip iq * M iq ip *
      path1 R (-5) (rowS P 0) (colS M 0) / 32 - P iq ip * M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) / 64 - P iq ip * M ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 32 - P iq ip * M ip iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 32 - P iq ip * M ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 32 - P iq ip * M ip iq * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 16 + 3 * P iq ip * M iq ip * M iq iq *
      path1 R (-3) (rowS C 0) (colS C 1) / 32 + 3 * P iq ip * M iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS P 1) / 32 + 3 * P iq ip * M iq ip * M iq iq *
      path1 R (-5) (rowS P 0) (colS M 1) / 32 + P iq iq * M ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS C 0) / 4 - P iq iq * M ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 0) / 8 - P iq iq * M ip ip * M iq ip *
      path1 R (-3) (rowS C 1) (colS C 1) / 8 - P iq iq * M ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 0) / 8 + P iq iq * M ip ip * M iq ip *
      path1 R 3 (rowS M 0) (colS P 0) / 4 - P iq iq * M ip ip * M iq ip *
      path1 R (-1) (rowS M 1) (colS P 1) / 8 + P iq iq * M ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 - P iq iq * M ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 0) / 8 - P iq iq * M ip ip * M iq ip *
      path1 R (-5) (rowS P 1) (colS M 1) / 8 + P iq iq * M ip ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 + P iq iq * M ip ip * M iq iq *
      path1 R 1 (rowS M 1) (colS P 0) / 8 + P iq iq * M ip ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 + P iq iq * M ip iq * M iq ip *
      path1 R 1 (rowS C 1) (colS C 0) / 8 + 3 * P iq iq * M ip iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS C 0) / 32 + P iq iq * M ip iq * M iq ip *
      path1 R 3 (rowS M 1) (colS P 0) / 8 + 3 * P iq iq * M ip iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS P 0) / 32 + P iq iq * M ip iq * M iq ip *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 + 3 * P iq iq * M ip iq * M iq ip *
      path1 R (-5) (rowS P 1) (colS M 0) / 32 - P iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) / 8 - P iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) / 8 + P iq iq * M iq ip * M iq iq *
      path1 R (-3) (rowS C 1) (colS C 1) / 4 - P iq iq * M iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) / 8 - P iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS P 1) / 8 + P iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS M 1) (colS P 1) / 4 - P iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 8 - P iq iq * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) / 8 + P iq iq * M iq ip * M iq iq *
      path1 R (-5) (rowS P 1) (colS M 1) / 4 - 7 * M ip ip * M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS P 0) / 288 - M ip ip * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS P 1) / 16 + M ip iq * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS P 0) / 18) +
    ci ν ^ (2 : ℕ) * (-P iq ip ^ (2 : ℕ) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 16 +
      P iq iq ^ (2 : ℕ) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 +
      M ip ip ^ (2 : ℕ) * path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 +
      M ip ip ^ (2 : ℕ) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 +
      M ip ip ^ (2 : ℕ) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip *
      C iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
      P iq iq * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip * P iq iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 - C ip ip * P iq iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip ip * P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip ip * M ip ip ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
      path1 R (-3) (rowS P 1) (colS C 1) / 4 + C ip iq * P iq ip *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq ip *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq ip *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip iq * M iq ip ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip iq * M iq ip *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip iq * M iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + C ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 0) / 8 + C iq ip *
      C iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - C iq ip * P iq ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P iq iq *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 - C iq ip * P iq iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 4 + C iq ip * P iq iq *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P iq iq *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 - C iq ip * P iq iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 - C iq ip * P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip ^ (2 : ℕ) * M ip iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C iq ip * M ip iq *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip * M ip iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
      path1 R (-3) (rowS P 1) (colS M 0) / 4 - C iq ip * path1 R 1 (rowS M 0) (colS C 1) *
      path1 R (-3) (rowS P 1) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
      path1 R (-3) (rowS P 1) (colS C 1) / 8 - C iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
      path1 R (-3) (rowS P 1) (colS C 0) / 8 - C iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
      path1 R (-3) (rowS P 1) (colS C 1) / 4 + C iq iq * P iq iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 + C iq iq * P iq iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq iq * P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 + C iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 - P ip ip *
      P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq ip *
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 24 - P ip ip * P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip * M iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - P ip ip *
      path1 R 1 (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + P ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + P ip iq *
      P iq ip * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 + P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + P iq ip *
      P iq iq * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 12 - P iq ip * P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 8 - P iq ip * M ip ip ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 1) (colS M 1) / 8 + P iq ip * M ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 + P iq ip * M ip ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 + P iq ip * M ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + P iq ip * M ip ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + P iq ip * M ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + P iq ip * M ip ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + P iq ip * M ip ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - P iq ip * M ip ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 + P iq ip ^ (2 : ℕ) * M ip iq *
      pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip * M ip iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 16 - P iq ip * M ip iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 16 - P iq ip * M ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 16 - P iq ip * M ip iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 16 - P iq ip * M ip iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 16 - P iq ip * M ip iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 16 - P iq ip * M iq ip *
      path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 16 - P iq ip * M iq ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M iq ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M iq ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 16 - P iq ip * M iq ip *
      path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 16 - P iq ip * M iq ip *
      path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - P iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 1) (colS M 1) / 8 + P iq ip * M iq iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 + P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 0) (colS M 0) / 8 + P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 0) / 8 + P iq ip *
      path1 R (-3) (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 + P iq ip *
      path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + P iq ip *
      path1 R (-3) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 - P iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS M 0) / 16 - P iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 16 - P iq ip *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) / 8 - P iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 1) / 16 + P iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - P iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 16 + P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) / 16 - P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 16 + P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 0) / 16 - P iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 - P iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip *
      path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + P iq ip *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) / 8 + P iq iq *
      M ip ip * path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 + P iq iq * M ip ip *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 + P iq iq * M ip ip *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + P iq iq * M ip ip *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 + P iq iq * M ip ip *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 + P iq iq * M ip ip *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq ip ^ (2 : ℕ) *
      pathSq R (-1) (rowS C 0) (colS C 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) *
      pathSq R 1 (rowS M 0) (colS P 1) / 4 + P iq iq ^ (2 : ℕ) * M iq ip *
      pathSq R (-1) (rowS M 1) (colS M 1) / 4 - P iq iq ^ (2 : ℕ) * M iq ip *
      pathSq R (-3) (rowS M 1) (colS M 1) / 8 - P iq iq * M iq ip ^ (2 : ℕ) *
      pathSq R (-3) (rowS P 0) (colS M 1) / 4 + P iq iq * M iq ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 + P iq iq * M iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 - P iq iq * M iq ip *
      path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 - P iq iq * M iq ip *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 + P iq iq * M iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 + P iq iq * M iq ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + P iq iq * M iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq ip *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 - P iq iq * M iq ip *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 - P iq iq * M iq ip *
      path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 + P iq iq * M iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - P iq iq * M iq ip *
      path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - P iq iq * M iq iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - P iq iq * M iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 - P iq iq * M iq iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 - P iq iq * M iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) / 4 + P iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 0) / 4 + P iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) / 4 - P iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 1) / 4 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 1) / 4 + P iq iq *
      path1 R (-3) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 8 + P iq iq *
      path1 R (-3) (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) / 4 + P iq iq *
      path1 R (-3) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 4 - P iq iq *
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 4 + P iq iq *
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 4 - P iq iq *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 4 + P iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) / 8 + P iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 8 - P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 1) / 4 - P iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) / 4 + P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 4 - P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) / 4 - P iq iq *
      path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + M ip ip *
      M iq ip * path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 4 + M ip ip * M iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 + M ip ip * M iq ip *
      path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 0) / 8 + M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 0) / 8 + M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 + M ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS C 0) / 8 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS C 0) / 8 + M ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 + M ip ip *
      path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 12 + M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 + M ip ip *
      path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 8 - M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - M ip iq *
      M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS P 1) (colS P 1) / 16 - M ip iq * M iq ip *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 16 - M ip iq * M iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 - M ip iq * M iq ip *
      path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 - M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 0) / 16 - M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS C 0) / 16 - M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + M ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 12 - M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - M iq ip *
      M iq iq ^ (2 : ℕ) * pathSq R (-3) (rowS P 1) (colS P 1) / 8 - M iq ip * M iq iq *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 4 - M iq ip * M iq iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip * M iq iq *
      path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 - M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS C 0) / 16 - M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS C 1) / 4 + M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 - M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS C 0) / 16 + M iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 16 - M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 36 - M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS C 1) / 4 - M iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 16 - M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 - M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS C 1) / 4 + M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 8 - C ip ip *
      C ip iq * P iq ip * pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * C iq ip * P iq ip *
      pathSq R (-1) (rowS M 0) (colS M 1) / 8 - C ip ip * C iq ip * P iq iq *
      pathSq R (-1) (rowS M 0) (colS M 0) / 8 + C ip ip * C iq ip * P iq iq *
      pathSq R (-1) (rowS M 1) (colS M 1) / 4 + C ip ip * C iq ip * M ip iq *
      pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip * C iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C ip ip * C iq iq * P iq iq *
      pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip * P iq ip * M ip ip *
      pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * P iq ip * M ip ip *
      pathSq R (-3) (rowS C 0) (colS M 0) / 8 - C ip ip * P iq ip * M ip ip *
      pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
      pathSq R (-1) (rowS M 0) (colS C 0) / 8 + C ip ip * P iq ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * P iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P iq iq * M ip ip *
      pathSq R (-3) (rowS C 1) (colS M 0) / 4 - C ip ip * P iq iq * M ip ip *
      pathSq R (-1) (rowS M 1) (colS C 0) / 4 - C ip ip * P iq iq * M iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C ip ip * P iq iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) / 4 - C ip ip * P iq iq * M iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip ip * P iq iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C ip ip * P iq iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C ip ip * P iq iq * M iq iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip * M ip ip * M iq ip *
      pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip ip * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip iq * C iq ip * P iq ip *
      pathSq R (-1) (rowS M 0) (colS M 0) / 8 + C ip iq * C iq ip * P iq iq *
      pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip iq * C iq ip * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 + C ip iq * C iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip iq * C iq iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip iq * P iq ip * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 0) / 8 - C ip iq * P iq ip * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C ip iq * P iq ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 0) / 8 - C ip iq * P iq ip * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip iq * P iq iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 0) / 4 - C ip iq * P iq iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 0) / 4 - C ip iq * M ip ip * M iq ip *
      pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C ip iq * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C iq ip * C iq iq * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C iq ip * P iq ip * M ip ip *
      pathSq R (-3) (rowS C 0) (colS M 1) / 8 - C iq ip * P iq ip * M ip ip *
      pathSq R (-1) (rowS M 0) (colS C 1) / 8 + C iq ip * P iq ip * M iq iq *
      pathSq R (-3) (rowS C 0) (colS M 1) / 8 + C iq ip * P iq ip * M iq iq *
      pathSq R (-1) (rowS M 0) (colS C 1) / 8 - C iq ip * P iq iq * M ip ip *
      pathSq R (-3) (rowS C 1) (colS M 1) / 4 - C iq ip * P iq iq * M ip ip *
      pathSq R (-1) (rowS M 1) (colS C 1) / 4 - C iq ip * P iq iq * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) / 8 - C iq ip * P iq iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) / 8 + C iq ip * P iq iq * M iq iq *
      pathSq R (-3) (rowS C 1) (colS M 1) / 4 + C iq ip * P iq iq * M iq iq *
      pathSq R (-1) (rowS M 1) (colS C 1) / 4 - C iq ip * M ip ip * M ip iq *
      pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C iq ip * M ip ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C iq ip * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS C 1) / 8 + C iq ip * M ip iq * M iq iq *
      pathSq R (-3) (rowS P 1) (colS C 0) / 8 + C iq iq * P iq ip * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C iq iq * P iq ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) / 16 + C iq iq * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS C 0) / 16 - P ip ip * P iq ip * M iq ip *
      pathSq R (-3) (rowS M 0) (colS M 1) / 24 - P ip ip * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 0) / 8 - P ip ip * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 + P ip iq * P iq ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P ip iq * P iq ip * M iq ip *
      pathSq R (-3) (rowS M 1) (colS M 1) / 16 + P ip iq * P iq iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS M 0) / 4 + P ip iq * M ip ip * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 0) / 4 - P ip iq * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 0) / 4 + P iq ip * P iq iq * M ip iq *
      pathSq R (-1) (rowS M 1) (colS M 0) / 8 + P iq ip * P iq iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS M 1) / 8 - P iq ip * P iq iq * M iq ip *
      pathSq R (-3) (rowS M 0) (colS M 1) / 12 + P iq ip * M ip ip * M ip iq *
      pathSq R (-3) (rowS P 1) (colS M 0) / 8 - P iq ip * M ip ip * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) / 8 - P iq ip * M ip ip * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) / 8 - P iq ip * M ip ip * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) / 8 + P iq ip * M ip ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 - P iq ip * M ip iq * M iq ip *
      pathSq R (-3) (rowS C 0) (colS C 0) / 16 + P iq ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) / 16 - P iq ip * M ip iq * M iq ip *
      pathSq R (-1) (rowS M 0) (colS P 0) / 16 + P iq ip * M ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) / 16 - P iq ip * M ip iq * M iq ip *
      pathSq R (-5) (rowS P 0) (colS M 0) / 16 + P iq ip * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) / 8 - P iq ip * M iq ip * M iq iq *
      pathSq R (-3) (rowS C 0) (colS C 1) / 8 - P iq ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS M 0) (colS P 1) / 8 - P iq ip * M iq ip * M iq iq *
      pathSq R (-5) (rowS P 0) (colS M 1) / 8 - P iq iq * M ip ip * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 - P iq iq * M ip iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS C 0) / 8 - P iq iq * M ip iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS P 0) / 8 + P iq iq * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 0) / 4 - P iq iq * M ip iq * M iq ip *
      pathSq R (-5) (rowS P 1) (colS M 0) / 8 + P iq iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 - P iq iq * M iq ip * M iq iq *
      pathSq R (-3) (rowS C 1) (colS C 1) / 4 + P iq iq * M iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS M 1) (colS P 1) / 4 + 3 * P iq iq * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 - P iq iq * M iq ip * M iq iq *
      pathSq R (-5) (rowS P 1) (colS M 1) / 4 - M ip ip * M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS P 0) / 24 - M ip iq * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS P 0) / 12) +
    ci ν * (C iq ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 - P iq ip * pathW (rowS C 0) [R (-3), C.toBlocks₂₂,
      R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS C 0) [R (-3),
      M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS C 0)
      [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0)
      [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip *
      pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
      pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
      pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip *
      pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip *
      pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
      P iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) / 4 + P iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS M 1) / 4 - P iq iq * pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3),
      M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS C 1) [R (-3), M.toBlocks₂₂,
      R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS C 1) [R (-3),
      M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1),
      C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1)
      [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1)
      [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1)
      [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - P iq iq * pathW (rowS M 1)
      [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1)
      [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq *
      pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
      M ip ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3),
      M.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
      R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3),
      M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3),
      M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 1)
      [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
      path1 R (-1) (rowS C 0) (colS M 0) *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-1) (rowS C 0) (colS M 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-1) (rowS M 0) (colS M 0) *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 -
      path1 R (-1) (rowS M 0) (colS M 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 -
      path1 R (-1) (rowS M 0) (colS M 0) *
      path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 1) (colS P 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 -
      path1 R (-1) (rowS M 1) (colS M 0) *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 2 -
      path1 R (-1) (rowS M 1) (colS M 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 -
      path1 R (-1) (rowS M 1) (colS M 0) *
      path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 +
      path1 R (-1) (rowS P 1) (colS M 0) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 -
      path1 R (-3) (rowS P 1) (colS C 0) *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 -
      path1 R (-3) (rowS P 1) (colS C 0) *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 -
      path1 R (-3) (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 -
      path1 R (-3) (rowS P 1) (colS C 1) *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-3) (rowS P 1) (colS C 1) *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-3) (rowS P 1) (colS C 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-3) (rowS P 1) (colS M 0) *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 -
      path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 -
      path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-3) (rowS P 1) (colS M 0) *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 -
      path1 R (-3) (rowS P 1) (colS P 0) *
      path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 6 -
      path1 R (-3) (rowS P 1) (colS P 1) *
      path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 - C ip ip * C iq ip *
      pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip * C iq ip *
      pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) *
      P iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
      pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
      pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
      pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
      pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip * P iq ip *
      pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
      pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) *
      P iq iq * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
      pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
      pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
      pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
      pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * P iq iq *
      pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
      pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) *
      M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
      pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
      pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip *
      pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
      pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 + C ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 + C ip ip *
      path1 R (-3) (rowS P 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 + C ip ip *
      path1 R (-3) (rowS P 1) (colS C 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 + C ip ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 + C ip ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip iq *
      C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
      C iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C iq ip *
      M ip ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip *
      M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip *
      M ip ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C iq ip *
      M ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - C iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + C iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - P iq ip *
      M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip *
      M ip iq * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip *
      M iq ip * pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip *
      M iq ip * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip *
      M iq ip * pathW (rowS C 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip *
      M iq ip * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip *
      M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip *
      M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip *
      M iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip *
      M iq ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip *
      M iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip *
      M iq ip * pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip *
      M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip *
      M iq ip * pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 + P iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 4 + P iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 + P iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 + P iq ip *
      path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 + P iq ip *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 4 + P iq ip *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 - P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 + P iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 + P iq iq *
      M iq ip * pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq *
      M iq ip * pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P iq iq *
      M iq ip * pathW (rowS C 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq *
      M iq ip * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq *
      M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P iq iq *
      M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P iq iq *
      M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq *
      M iq ip * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq *
      M iq ip * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P iq iq *
      M iq ip * pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - P iq iq *
      M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 + P iq iq *
      M iq ip * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq *
      M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 + P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 + P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 + P iq iq *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 + P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 + P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 + P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + P iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 + M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + M ip ip *
      path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + M ip ip *
      path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + M ip ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + M ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 + M ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS C 0) / 4 + M ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 4 + M ip iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 0) / 4 + M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 + M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 + M iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 2 + M iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 2 + M iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 2 + M iq ip *
      M iq iq * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 1) / 2 + M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 + M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 + M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 + M iq ip *
      path1 R (-3) (rowS M 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS P 0) / 6 + M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 + M iq ip *
      path1 R (-3) (rowS M 1) (colS M 1) * pathSq R (-3) (rowS P 1) (colS P 1) / 4 + M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + M iq ip *
      path1 R (-3) (rowS P 1) (colS C 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 4 + M iq ip *
      path1 R (-3) (rowS P 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 + M iq ip *
      path1 R (-3) (rowS P 1) (colS C 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 + M iq ip *
      path1 R (-3) (rowS P 1) (colS C 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 + M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 2 + M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 + M iq ip *
      path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 6 + M iq ip *
      path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 + M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 - M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - C ip ip *
      C ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 - C ip ip *
      C iq ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip *
      C iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip *
      P iq ip * M iq ip * pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip *
      P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip *
      P iq iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip *
      P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip *
      M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 4 - C ip ip *
      M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 2 - C ip iq *
      C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 - C iq ip *
      C iq iq * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C iq ip *
      C iq iq * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq *
      P iq ip * M iq ip * pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C iq iq *
      P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C iq iq *
      P iq iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq *
      P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq *
      M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 4 - C iq iq *
      M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 2 - P ip iq *
      P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 - P ip iq *
      P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip iq *
      M ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2) +
    (pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3),
      M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
      R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3),
      M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 1)
      [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
      pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
      R 3] (colS P 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3),
      P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) +
      C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
      R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
      R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3),
      M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3),
      M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂,
      R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3),
      M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1)
      [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS P 1)
      [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
      pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
      C ip ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1] (colS C 0) + M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 1) ^ (2 : ℕ) - M iq ip * pathW (rowS P 1) [R (-3),
      C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1)
      [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
      pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) -
      M iq ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
      R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
      R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3),
      M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS P 1)
      [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
      pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
      M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
      R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3),
      C.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
      R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), R (-3),
      M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3),
      R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS P 1)
      [R (-3), R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
      pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) -
      path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
      M.toBlocks₂₂, R (-1)] (colS M 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1)
      [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - path1 R (-1) (rowS C 1) (colS M 0) *
      pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3),
      M.toBlocks₂₂, R (-1)] (colS C 1) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3),
      M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1)
      [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) *
      pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
      path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
      C.toBlocks₂₂, R (-3)] (colS M 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
      R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - path1 R (-1) (rowS P 0) (colS M 0) *
      pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) - pathSq R (-3) (rowS P 1) (colS M 1) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) - pathSq R (-3) (rowS P 1) (colS M 1) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) - pathSq R (-3) (rowS P 1) (colS M 1) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) - pathSq R (-3) (rowS P 1) (colS M 1) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) - pathSq R (-3) (rowS P 1) (colS M 1) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) - pathSq R (-3) (rowS P 1) (colS M 1) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) - C ip ip ^ (2 : ℕ) * M iq ip *
      pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip *
      pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
      M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) +
      C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3),
      R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
      R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
      C.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
      R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
      pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
      path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) +
      C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) +
      C ip ip * pathSq R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 1) -
      C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) +
      C iq iq * M iq ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3),
      R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
      C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3),
      R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 1)
      [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) + C iq iq * M iq ip *
      pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) +
      C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
      R (-3)] (colS M 1) - P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3),
      R (-3)] (colS M 1) + P ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
      M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS P 1) [R (-3),
      R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) +
      M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3), R (-3),
      R (-3)] (colS M 1) + M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 1) [R (-3),
      R (-3), R (-3)] (colS M 1) + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1)
      [R (-3), R (-3), R (-3)] (colS M 1) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
      pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) + M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 1) - C ip ip * C iq iq *
      M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1))) +
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (3 : ℕ) * C iq ip * M iq iq / 16 + 7 * C ip ip ^ (2 : ℕ) *
      P iq ip * M iq iq ^ (2 : ℕ) / 128 + C iq ip * C iq iq ^ (3 : ℕ) * M iq iq / 16 + 3 *
      C iq ip ^ (2 : ℕ) * P ip iq * M iq iq ^ (2 : ℕ) / 32 + 7 * C iq iq ^ (2 : ℕ) * P iq ip *
      M iq iq ^ (2 : ℕ) / 128 + P ip ip * P iq ip * M iq iq ^ (3 : ℕ) / 96 + P ip ip ^ (2 : ℕ) *
      M iq ip * M iq iq ^ (2 : ℕ) / 64 - P iq ip * P iq iq * M iq iq ^ (3 : ℕ) / 96 - 7 *
      P iq ip ^ (2 : ℕ) * M ip iq * M iq iq ^ (2 : ℕ) / 128 + 3 * P iq iq ^ (2 : ℕ) * M iq ip *
      M iq iq ^ (2 : ℕ) / 64 + 3 * C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * M iq iq / 16 - 3 *
      C ip ip * C iq ip * C iq iq ^ (2 : ℕ) * M iq iq / 16 + 3 * C ip ip ^ (2 : ℕ) * C iq ip *
      C iq iq * M iq iq / 16 - 3 * C ip ip * C iq ip * P ip ip * M iq iq ^ (2 : ℕ) / 64 + 3 *
      C ip ip * C iq ip * P iq iq * M iq iq ^ (2 : ℕ) / 64 - 7 * C ip ip * C iq iq * P iq ip *
      M iq iq ^ (2 : ℕ) / 64 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip * M iq iq / 16 -
      C ip ip ^ (2 : ℕ) * P iq ip * M ip ip * M iq iq / 16 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
      M iq iq / 16 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * C iq iq * M iq iq / 16 - C ip iq * C iq ip *
      P iq ip * M iq iq ^ (2 : ℕ) / 16 + 3 * C iq ip * C iq iq * P ip ip * M iq iq ^ (2 : ℕ) / 64 -
      3 * C iq ip * C iq iq * P iq iq * M iq iq ^ (2 : ℕ) / 64 + C iq ip ^ (2 : ℕ) * P ip ip *
      M ip iq * M iq iq / 32 - C iq ip ^ (2 : ℕ) * P ip iq * M ip ip * M iq iq / 8 +
      C iq ip ^ (2 : ℕ) * P iq iq * M ip iq * M iq iq / 32 + C iq iq ^ (2 : ℕ) * P ip ip * M iq ip *
      M iq iq / 16 - C iq iq ^ (2 : ℕ) * P iq ip * M ip ip * M iq iq / 16 - C iq iq ^ (2 : ℕ) *
      P iq iq * M iq ip * M iq iq / 16 + P ip ip * P ip iq * M iq ip ^ (2 : ℕ) * M iq iq / 4 -
      P ip ip * P iq ip * M ip ip ^ (2 : ℕ) * M iq iq / 32 - P ip ip * P iq iq * M iq ip *
      M iq iq ^ (2 : ℕ) / 32 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip * M iq iq / 32 + 5 * P ip iq *
      P iq ip * M iq ip * M iq iq ^ (2 : ℕ) / 32 - P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
      M iq iq / 4 - P iq ip * P iq iq * M ip ip ^ (2 : ℕ) * M iq iq / 32 + P iq ip * P iq iq *
      M ip ip * M iq iq ^ (2 : ℕ) / 32 + P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * M iq iq / 16 -
      P iq iq ^ (2 : ℕ) * M ip ip * M iq ip * M iq iq / 16 - 3 * C ip ip * C ip iq * P iq ip *
      M iq ip * M iq iq / 64 - C ip ip * C iq ip * P ip iq * M iq ip * M iq iq / 4 + 13 * C ip ip *
      C iq ip * P iq ip * M ip iq * M iq iq / 64 - C ip ip * C iq ip * P iq iq * M ip ip *
      M iq iq / 16 - C ip ip * C iq iq * P ip ip * M iq ip * M iq iq / 8 + C ip ip * C iq iq *
      P iq ip * M ip ip * M iq iq / 8 + C ip ip * C iq iq * P iq iq * M iq ip * M iq iq / 8 - 5 *
      C ip iq * C iq ip * P ip ip * M iq ip * M iq iq / 32 + C ip iq * C iq ip * P iq ip * M ip ip *
      M iq iq / 32 + 7 * C ip iq * C iq ip * P iq iq * M iq ip * M iq iq / 32 + 3 * C ip iq *
      C iq iq * P iq ip * M iq ip * M iq iq / 64 + C iq ip * C iq iq * P ip iq * M iq ip *
      M iq iq / 4 - 13 * C iq ip * C iq iq * P iq ip * M ip iq * M iq iq / 64 + C iq ip * C iq iq *
      P iq iq * M ip ip * M iq iq / 16 - 17 * P ip ip * P iq ip * M ip iq * M iq ip *
      M iq iq / 192 - 11 * P ip iq * P iq ip * M ip ip * M iq ip * M iq iq / 64 + 17 * P iq ip *
      P iq iq * M ip iq * M iq ip * M iq iq / 192) +
    ci ν ^ (3 : ℕ) * (M iq iq ^ (3 : ℕ) * path1 R 3 (rowS P 1) (colS P 0) / 48 + C ip ip ^ (2 : ℕ) *
      C iq ip * path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 64 + C ip ip ^ (2 : ℕ) * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 8 - 3 * C ip ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip ip ^ (2 : ℕ) * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 8 - 3 * C ip ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS C 0) / 32 + C ip ip ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C iq ip * C iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C iq ip ^ (2 : ℕ) * P ip iq *
      path1 R 1 (rowS M 1) (colS M 1) / 16 - C iq ip ^ (2 : ℕ) * M iq iq *
      path1 R 1 (rowS C 0) (colS C 1) / 8 + C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 0) (colS P 0) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS C 1) (colS P 1) / 8 + C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 1) (colS P 1) / 16 - C iq ip ^ (2 : ℕ) * M iq iq *
      path1 R 3 (rowS M 0) (colS P 1) / 8 + C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 0) (colS C 0) / 16 - C iq ip ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS C 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS C 1) / 8 + C iq iq ^ (2 : ℕ) * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 64 + C iq iq ^ (2 : ℕ) * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 8 + 3 * C iq iq * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 1) (colS P 0) / 32 + C iq iq ^ (2 : ℕ) * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 8 + 3 * C iq iq * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS C 0) / 32 + C iq iq ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * M ip ip *
      path1 R 1 (rowS M 1) (colS M 0) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
      path1 R 1 (rowS M 1) (colS P 0) / 16 + P ip ip ^ (2 : ℕ) * M iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 32 + P ip ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 1) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) * M iq iq *
      path1 R 3 (rowS M 1) (colS M 0) / 16 + P ip ip * M iq iq ^ (2 : ℕ) *
      path1 R 5 (rowS M 1) (colS P 0) / 16 + P ip ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS M 0) / 16 - P iq ip ^ (2 : ℕ) * M ip iq *
      path1 R 1 (rowS M 1) (colS M 1) / 64 - 3 * P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS C 0) (colS C 0) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS C 1) (colS C 1) / 16 + P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS C 1) (colS C 1) / 32 - P iq ip ^ (2 : ℕ) * M iq iq *
      path1 R 1 (rowS M 0) (colS M 1) / 16 - 3 * P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 0) (colS P 0) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 1) (colS P 1) / 16 + P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 5 (rowS M 1) (colS P 1) / 32 - 3 * P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 0) (colS M 0) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS M 1) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS M 1) / 16 - 3 * P iq iq ^ (2 : ℕ) * M iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 32 - P iq iq * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS C 1) (colS C 0) / 16 - P iq iq * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq iq ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 - P iq iq * M iq iq ^ (2 : ℕ) *
      path1 R (-1) (rowS P 1) (colS M 0) / 16 - M ip ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS P 0) / 16 + M ip ip ^ (2 : ℕ) * M iq iq *
      path1 R (-1) (rowS P 1) (colS P 0) / 16 - M iq ip ^ (2 : ℕ) * M iq iq *
      path1 R 1 (rowS P 0) (colS P 1) / 4 + M iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 3 (rowS P 0) (colS P 0) / 32 - 3 * M iq ip * M iq iq ^ (2 : ℕ) *
      path1 R 1 (rowS P 1) (colS P 1) / 32 - C ip ip * C ip iq * P iq ip *
      path1 R 1 (rowS M 1) (colS M 0) / 32 + C ip ip * C ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 0) / 8 - C ip ip * C iq ip * C iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 4 - C ip ip * C iq ip * P ip ip *
      path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip ip * C iq ip * P ip iq *
      path1 R 1 (rowS M 1) (colS M 0) / 8 - 3 * C ip ip * C iq ip * P iq iq *
      path1 R 1 (rowS M 1) (colS M 1) / 32 + C ip ip * C iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) / 8 + C ip ip * C iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * C iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) / 4 - C ip ip * C iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) / 4 + C ip ip * C iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip * C iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 4 - C ip ip * C iq iq * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip ip * C iq iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * C iq iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * C iq iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * P ip ip * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 - C ip ip * P ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 0) / 8 - C ip ip * P ip ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 0) / 8 + C ip ip * P iq ip * M ip ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip ip * P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 - 3 * C ip ip * P iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) / 32 + C ip ip * P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) / 8 - 3 * C ip ip * P iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 32 - 3 * C ip ip * P iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 1) / 32 + C ip ip * P iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * M ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 0) / 8 + C ip ip * M ip ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 0) / 8 - C ip ip * M iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS P 0) / 8 + C ip ip * M iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) / 8 - C ip ip * M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS C 0) / 8 + C ip ip * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) / 8 - C ip iq * C iq ip * P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) / 16 + C ip iq * C iq ip * P iq iq *
      path1 R 1 (rowS M 1) (colS M 0) / 16 - C ip iq * C iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 - C ip iq * C iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip iq * C iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq * C iq iq * P iq ip *
      path1 R 1 (rowS M 1) (colS M 0) / 32 - C ip iq * C iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 0) / 8 + C ip iq * P iq ip * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 16 + C ip iq * P iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 0) / 16 + C ip iq * P iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip iq * M iq ip * M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) / 16 + C ip iq * M iq ip * M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) / 16 + C iq ip * C iq iq * P ip ip *
      path1 R 1 (rowS M 1) (colS M 1) / 32 + C iq ip * C iq iq * P ip iq *
      path1 R 1 (rowS M 1) (colS M 0) / 8 + 3 * C iq ip * C iq iq * P iq iq *
      path1 R 1 (rowS M 1) (colS M 1) / 32 - C iq ip * C iq iq * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) / 8 - C iq ip * C iq iq * M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) / 4 + C iq ip * C iq iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) / 4 - C iq ip * C iq iq * M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) / 4 + C iq ip * C iq iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * C iq iq * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip * C iq iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 4 - C iq ip * P ip ip * M iq iq *
      path1 R 1 (rowS C 0) (colS M 0) / 8 + C iq ip * P ip ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 + C iq ip * P ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) / 16 + C iq ip * P ip ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) / 8 - C iq ip * P ip ip * M iq iq *
      path1 R 3 (rowS M 0) (colS C 0) / 8 + C iq ip * P ip ip * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 16 + C iq ip * P ip ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip * P ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 4 + C iq ip * P ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS M 0) / 8 + C iq ip * P ip iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 + C iq ip * P ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 8 + C iq ip * P ip iq * M iq iq *
      path1 R 3 (rowS M 1) (colS C 0) / 8 - 3 * C iq ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 1) / 16 - C iq ip * P iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS M 1) / 16 - C iq ip * P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 1) / 8 - C iq ip * P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq ip * P iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS C 1) / 16 + C iq ip * P iq iq * M ip ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 + C iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) / 16 - C iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 + C iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) / 8 - 3 * C iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 16 + C iq ip * P iq iq * M iq iq *
      path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip * M ip ip * M iq iq *
      path1 R 1 (rowS C 0) (colS P 0) / 8 - C iq ip * M ip ip * M iq iq *
      path1 R 3 (rowS C 0) (colS P 0) / 8 + C iq ip * M ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) / 8 - C iq ip * M ip ip * M iq iq *
      path1 R 1 (rowS P 0) (colS C 0) / 8 + C iq ip * M ip ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS C 0) / 8 + C iq ip * M ip ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) / 8 - C iq ip * M ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS P 0) / 8 - C iq ip * M ip iq * M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) / 16 - C iq ip * M ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) / 16 - C iq ip * M ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 0) / 8 + C iq ip * M iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS P 1) / 8 + C iq ip * M iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS P 1) / 8 + C iq ip * M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS C 1) / 8 + C iq ip * M iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS C 1) / 8 + C iq iq * P ip ip * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + C iq iq * P ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 0) / 8 + C iq iq * P ip ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 0) / 8 - C iq iq * P iq ip * M ip ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 - C iq iq * P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 + 3 * C iq iq * P iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) / 32 - C iq iq * P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) / 8 + 3 * C iq iq * P iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 32 + 3 * C iq iq * P iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 1) / 32 - C iq iq * P iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 8 - C iq iq * P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 8 - C iq iq * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 8 - C iq iq * M ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 0) / 8 - C iq iq * M ip ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 0) / 8 + C iq iq * M iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS P 0) / 8 - C iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) / 8 + C iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS C 0) / 8 - C iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) / 8 + P ip ip * P ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS M 0) / 4 - P ip ip * P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS M 0) / 48 - P ip ip * P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS M 0) / 8 + P ip ip * P iq ip * M iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 + P ip ip * P iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS M 1) / 48 + P ip ip * P iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS M 1) / 24 + P ip ip * P iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 16 - P ip ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS M 0) / 8 - P ip ip * M ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 0) / 32 - P ip ip * M iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) / 4 + P ip ip * M iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS C 0) / 8 + P ip ip * M iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) / 8 - P ip ip * M iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) / 4 + P ip ip * M iq ip * M iq iq *
      path1 R 5 (rowS M 0) (colS P 0) / 8 + P ip ip * M iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS M 0) / 8 - P ip ip * M iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + P ip ip * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 8 - 3 * P ip iq * P iq ip * M ip ip *
      path1 R 1 (rowS M 1) (colS M 0) / 32 + P ip iq * P iq ip * M iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 32 + P ip iq * P iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS M 0) / 16 + P ip iq * P iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS M 0) / 32 + P ip iq * P iq ip * M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 - P ip iq * P iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS M 0) / 4 - P ip iq * M ip ip * M iq ip *
      path1 R 1 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 + P ip iq * M iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - P iq ip * P iq iq * M ip ip *
      path1 R 1 (rowS M 1) (colS M 1) / 16 + P iq ip * P iq iq * M ip iq *
      path1 R 1 (rowS M 1) (colS M 0) / 48 + P iq ip * P iq iq * M iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip * P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS M 1) / 48 + P iq ip * P iq iq * M iq iq *
      path1 R 3 (rowS M 1) (colS M 1) / 48 + P iq ip * M ip ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) / 16 + P iq ip * M ip ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS C 0) / 8 - P iq ip * M ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) / 8 + P iq ip * M ip ip * M iq iq *
      path1 R 1 (rowS M 0) (colS P 0) / 8 - P iq ip * M ip ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) / 8 + P iq ip * M ip ip * M iq iq *
      path1 R (-3) (rowS P 0) (colS M 0) / 8 - P iq ip * M ip ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 8 - 3 * P iq ip * M ip iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 16 - P iq ip * M ip iq * M iq iq *
      path1 R 1 (rowS M 1) (colS P 0) / 16 - 3 * P iq ip * M ip iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 16 - 3 * P iq ip * M ip iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 16 + P iq ip * M iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS C 1) / 16 + P iq ip * M iq ip * M iq iq *
      path1 R 5 (rowS M 0) (colS P 1) / 16 + P iq ip * M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS M 1) / 16 + P iq iq * M ip ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 8 + P iq iq * M ip ip * M iq iq *
      path1 R 1 (rowS M 1) (colS P 0) / 8 + P iq iq * M ip ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 8 + P iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) / 8 - P iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) / 4 + P iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS C 1) / 8 + P iq iq * M iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) / 8 + P iq iq * M iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS P 1) / 8 - P iq iq * M iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) / 4 + P iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 8 - P iq iq * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 4 + P iq iq * M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS M 1) / 8 - M ip ip * M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS P 0) / 8 + M ip ip * M iq ip * M iq iq *
      path1 R 3 (rowS P 0) (colS P 0) / 16 + M ip ip * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS P 1) / 8 + M ip iq * M iq ip * M iq iq *
      path1 R 3 (rowS P 1) (colS P 0) / 24 + M ip iq * M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS P 0) / 32) +
    ci ν ^ (2 : ℕ) * (P ip ip ^ (2 : ℕ) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 +
      M ip ip ^ (2 : ℕ) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 +
      M iq iq ^ (2 : ℕ) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 + M iq iq ^ (2 : ℕ) *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + M iq iq ^ (2 : ℕ) *
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 + M iq iq ^ (2 : ℕ) *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 + M iq iq ^ (2 : ℕ) *
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 + M iq iq ^ (2 : ℕ) *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * C iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 - C ip ip * C iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 - C ip ip * C iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 - C ip ip * C iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * P iq ip *
      pathSq R 1 (rowS M 1) (colS M 1) / 16 - C ip ip * P iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 16 - C ip ip * P iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * M iq iq ^ (2 : ℕ) *
      pathSq R 3 (rowS C 1) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * M iq iq ^ (2 : ℕ) *
      pathSq R 1 (rowS P 1) (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 - C ip ip * M iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - C ip ip * M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 - C ip ip * M iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - C ip ip * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 - C ip ip * M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip ip * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip ip *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 - C ip ip *
      path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS M 1) / 16 - C ip ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 - C ip iq *
      C iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 1) (colS C 1) / 4 + C ip iq * P iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip iq * M iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - C ip iq * M iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 + C ip iq *
      path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS M 0) / 8 - C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 + C ip iq *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 (rowS P 1) (colS C 0) / 8 + C iq ip * C iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 + C iq ip * C iq iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip * C iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 + C iq ip * P ip ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip * P ip ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq ip * P ip iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip * P iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip * P iq iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - C iq ip * M ip iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M ip iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq ip * M iq iq *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 - C iq ip * M iq iq *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M iq iq *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + C iq ip * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 4 + C iq ip * M iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip * M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip * M iq iq *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 - C iq ip * M iq iq *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 + C iq ip * M iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 4 + C iq ip * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 4 - C iq ip * M iq iq *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip * M iq iq *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip * M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 + C iq ip * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 - C iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + C iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 1) (colS M 1) / 8 + C iq ip *
      path1 R 3 (rowS C 0) (colS P 1) * path1 R 1 (rowS M 1) (colS M 0) / 4 - C iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 1) (colS P 0) / 4 + C iq ip *
      path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS M 1) (colS C 1) / 4 + C iq ip *
      path1 R 3 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS M 1) / 8 - C iq ip *
      path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS P 0) / 4 - C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 4 - C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 1) / 4 + C iq ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 (rowS P 0) (colS C 1) / 4 + C iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 0) (colS C 0) / 8 + C iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 1) / 8 + C iq iq * P iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 16 + C iq iq * P iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 16 + C iq iq * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 + C iq iq * M iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 + C iq iq * M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 + C iq iq * M iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 + C iq iq * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 + C iq iq * M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq iq * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + C iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + C iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS M 1) / 16 + C iq iq *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 + C iq iq *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + C iq iq *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 + P ip ip * P iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 12 + P ip ip * M iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 + P ip ip * M iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 + P ip ip * M iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 + P ip ip * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 + P ip ip * M iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip * M iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + P ip ip * M iq iq *
      path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 + P ip ip * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 + P ip ip * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS M 0) / 4 + P ip ip *
      path1 R 3 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS M 0) / 4 + P ip ip *
      path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + P ip ip *
      path1 R 3 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS M 1) / 8 - P ip ip *
      path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 - P ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS M 0) / 4 + P ip ip *
      path1 R 5 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS M 0) / 4 + P ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R 1 (rowS M 1) (colS P 0) / 8 + P ip ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 4 + P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 (rowS P 0) (colS M 0) / 4 - P ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + P ip ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 5 (rowS M 1) (colS P 0) / 8 + P ip ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS M 0) / 8 + P ip iq * P iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 + P ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS M 0) / 4 + P ip iq *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 4 + P ip iq *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + P ip iq *
      path1 R 1 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 4 + P iq ip * P iq iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 24 - P iq ip * M ip ip ^ (2 : ℕ) *
      pathSq R 1 (rowS M 1) (colS P 1) / 8 - P iq ip * M ip ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 - P iq ip * M ip ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 - P iq ip * M ip ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 - P iq ip ^ (2 : ℕ) * M ip iq *
      pathSq R 1 (rowS M 1) (colS M 1) / 16 - P iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R 1 (rowS M 1) (colS P 1) / 8 - P iq ip * M iq iq *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 - P iq ip * M iq iq *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + P iq ip * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 + P iq ip * M iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip * M iq iq *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 - P iq ip * M iq iq *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 - P iq ip * M iq iq *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 + P iq ip * M iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 + P iq ip * M iq iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 + P iq ip * M iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 + P iq ip * M iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 + P iq ip * M iq iq *
      path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 + P iq ip * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 - P iq ip * M iq iq *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P iq ip * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS M 1) / 16 + P iq ip *
      path1 R 3 (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS M 0) / 8 - P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 1) / 8 + P iq ip *
      path1 R 3 (rowS C 1) (colS C 1) * path1 R 1 (rowS M 1) (colS M 1) / 16 - P iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS M 1) (colS P 0) / 8 - P iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS M 1) / 16 + P iq ip *
      path1 R 5 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS M 0) / 8 + P iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 8 + P iq ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 (rowS P 0) (colS M 1) / 8 + P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 16 - P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 0) / 16 + P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS M 1) / 16 - P iq iq ^ (2 : ℕ) *
      M iq ip * pathSq R 1 (rowS M 1) (colS M 1) / 8 - P iq iq * M iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 - P iq iq * M iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 - P iq iq * M iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 - P iq iq * M iq iq *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq iq *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - P iq iq * M iq iq *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 - P iq iq * M iq iq *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 - P iq iq * M iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 - P iq iq * M iq iq *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + P iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS M 1) / 8 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + P iq iq *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + P iq iq *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 + M ip ip * M iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS P 1) / 4 - M ip ip * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 - M ip ip * M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 - M ip ip * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 - M ip ip * M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 - M ip ip * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 - M ip ip * M iq iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 - M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 - M ip ip *
      path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 - M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 - M ip ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 0) / 4 - M ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 (rowS P 0) (colS P 0) / 4 + M ip ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 8 - M ip ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS P 0) / 8 - M ip ip *
      path1 R 1 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + M ip ip *
      path1 R 1 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 0) / 4 - M ip iq * M iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 - M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 1) (colS P 0) / 4 + M ip iq *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 12 - M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 4 - M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 0) / 4 - M iq ip ^ (2 : ℕ) *
      M iq iq * pathSq R 1 (rowS P 0) (colS P 1) / 4 - M iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R 1 (rowS P 1) (colS P 1) / 8 + M iq ip * M iq iq ^ (2 : ℕ) *
      pathSq R (-1) (rowS P 1) (colS P 1) / 4 + M iq ip * M iq iq *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 4 + M iq ip * M iq iq *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 4 - M iq ip * M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 4 - M iq ip * M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 4 + M iq ip * M iq iq *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 4 - M iq ip * M iq iq *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS P 1) / 4 - M iq ip * M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 4 + M iq ip * M iq iq *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 4 + M iq ip * M iq iq *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 + M iq ip * M iq iq *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - M iq ip * M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 4 - M iq ip * M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip * M iq iq *
      path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 + M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 1) (colS C 1) / 4 - M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS P 0) / 4 - M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 1) / 4 - M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS P 0) / 4 + M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 1 (rowS P 0) (colS C 0) / 4 - M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip *
      path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) / 4 + M iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 16 - M iq ip *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) / 16 - M iq ip *
      path1 R 1 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 1) / 4 - M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS C 0) / 4 - M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) / 4 - M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + M iq iq *
      path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS C 1) (colS M 0) / 4 + M iq iq *
      path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 1) (colS C 0) / 4 - M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 4 - M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 0) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 1) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) / 4 + M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 8 + M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 8 - M iq iq *
      path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 0) / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS C 1) (colS M 0) / 4 - M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) / 4 + M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS C 1) / 8 + M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS C 1) / 8 - M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 1) / 4 - M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 1) (colS C 0) / 4 - M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 4 - M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 0) / 4 - M iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 0) / 8 - M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS C 1) / 4 + M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) / 8 + M iq iq *
      path1 R 1 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 24 + M iq iq *
      path1 R 3 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 0) (colS C 0) / 4 + M iq iq *
      path1 R 3 (rowS M 1) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) / 8 + M iq iq *
      path1 R 3 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 8 + M iq iq *
      path1 R 3 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 12 + M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 4 - M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 0) / 4 + M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 1) / 4 + M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 - M iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 1) / 4 - M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 1) / 4 + C ip ip *
      C ip iq * C iq ip * pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip * C ip iq * P iq ip *
      pathSq R 1 (rowS M 1) (colS M 0) / 8 - C ip ip * C iq ip * C iq iq *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 - C ip ip * C iq ip * P ip ip *
      pathSq R 1 (rowS M 1) (colS M 1) / 8 - C ip ip * C iq ip * P ip iq *
      pathSq R 1 (rowS M 1) (colS M 0) / 4 - C ip ip * C iq ip * P iq iq *
      pathSq R 1 (rowS M 1) (colS M 1) / 8 + C ip ip * C iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS P 0) / 4 + C ip ip * C iq ip * M iq iq *
      pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * C iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C iq ip * M iq iq *
      pathSq R 3 (rowS M 0) (colS P 0) / 4 + C ip ip * C iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - C ip ip * C iq ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 1) / 4 + C ip ip * C iq ip * M iq iq *
      pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip * C iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 1) / 4 - C ip ip * C iq iq * P iq ip *
      pathSq R 1 (rowS M 1) (colS M 1) / 16 - C ip ip * C iq iq * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * C iq iq * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * C iq iq * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * P ip ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 - C ip ip * P ip ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS M 0) / 4 - C ip ip * P ip ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS C 0) / 4 + C ip ip * P iq ip * M ip ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 + C ip ip * P iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * P iq ip * M iq iq *
      pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * P iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS M 1) / 8 + C ip ip * P iq ip * M iq iq *
      pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * P iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS C 1) / 8 - C ip ip * P iq ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS C 1) / 8 + C ip ip * P iq iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 + C ip ip * P iq iq * M iq iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C ip ip * P iq iq * M iq iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 + C ip ip * M ip ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip ip * M ip ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C ip ip * M iq ip * M iq iq *
      pathSq R 3 (rowS C 0) (colS P 0) / 4 + C ip ip * M iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) / 4 - C ip ip * M iq ip * M iq iq *
      pathSq R 1 (rowS P 0) (colS C 0) / 4 + C ip ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C ip iq * C iq ip * C iq iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip iq * C iq ip * P ip ip *
      pathSq R 1 (rowS M 1) (colS M 0) / 4 - C ip iq * C iq ip * P iq ip *
      pathSq R 1 (rowS M 1) (colS M 1) / 8 + C ip iq * C iq ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - C ip iq * C iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip iq * C iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 0) / 4 - C ip iq * C iq ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip iq * C iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq * C iq iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 0) / 4 + C ip iq * P iq ip * M ip ip *
      pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * P iq ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 - C ip iq * P iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * P iq iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 + C ip iq * M iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C iq ip * C iq iq * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 + C iq ip * P ip ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 8 - C iq ip * P ip iq * M ip ip *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 + C iq ip * P ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 - C iq ip * P iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 1) / 8 + C iq ip * P iq iq * M ip ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 - C iq ip * P iq iq * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 8 - C iq ip * P iq iq * M iq iq *
      pathSq R 1 (rowS M 1) (colS C 1) / 4 + C iq ip * M ip ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) / 4 + C iq ip * M ip ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS C 1) / 4 + C iq ip * M iq ip * M iq iq *
      pathSq R 1 (rowS C 0) (colS P 1) / 4 + C iq ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS P 0) (colS C 1) / 4 - C iq iq * P iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 16 + P ip ip * P ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS M 0) / 4 - P ip ip * P iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS M 0) / 8 - P ip ip * M ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 0) / 8 - P ip ip * M iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 + P ip iq * P iq ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS M 1) / 16 - P ip iq * P iq iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS M 0) / 4 + P ip iq * M ip ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 4 - P ip iq * M iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P iq ip * M ip ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS P 0) / 8 + P iq ip * M ip ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 + P iq ip * M ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) / 16 - P iq ip * M ip iq * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 8 - P iq ip * M ip iq * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * M ip iq * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 0) (colS C 1) / 4 + P iq ip * M iq ip * M iq iq *
      pathSq R 1 (rowS M 0) (colS P 1) / 4 + P iq ip * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq iq * M ip ip * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 + P iq iq * M ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 0) / 4 - P iq iq * M iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 1) / 4 + P iq iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 4 + 3 * P iq iq * M iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq iq * M iq ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 1) / 4 - P iq iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 1) / 4 + P iq iq * M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 4 + M ip iq * M iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS P 0) / 8) +
    ci ν * (C iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 +
      C iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 +
      C iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
      C iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 +
      C iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 +
      C iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
      C iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 +
      P ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 +
      P ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 +
      P ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 2 +
      P ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 +
      P ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 2 +
      P ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 +
      P iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 +
      P iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 +
      P iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 +
      P iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 4 +
      P iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 4 +
      P iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 -
      M ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 -
      M ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
      M ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 -
      M ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
      M ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 -
      M ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
      M iq iq * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
      M iq iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 +
      M iq iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 +
      M iq iq * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 +
      M iq iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 +
      M iq iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
      M iq iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
      M iq iq * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) / 2 + M iq iq * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS C 0) / 2 + M iq iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) / 2 + M iq iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) / 2 + M iq iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + M iq iq * pathW (rowS P 1) [R (-1), P.toBlocks₂₂,
      R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 + path1 R 3 (rowS C 1) (colS P 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 + path1 R 1 (rowS M 1) (colS M 1) *
      path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS M 1) (colS M 1) *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS M 1) (colS M 1) *
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS M 1) (colS M 1) *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS M 1) (colS M 1) *
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS M 1) (colS M 1) *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 - path1 R 1 (rowS M 1) (colS P 0) *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 - path1 R 1 (rowS M 1) (colS P 0) *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 - path1 R 1 (rowS M 1) (colS P 0) *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 - path1 R 1 (rowS M 1) (colS P 0) *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 - path1 R 1 (rowS M 1) (colS P 0) *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 - path1 R 1 (rowS M 1) (colS P 0) *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + path1 R 3 (rowS M 1) (colS P 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS P 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 + path1 R 1 (rowS P 0) (colS C 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 + path1 R 3 (rowS P 0) (colS P 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS P 1) (colS C 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 + path1 R 1 (rowS P 1) (colS C 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 + path1 R 3 (rowS P 1) (colS P 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 6 + path1 R (-1) (rowS P 1) (colS M 0) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * C iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW (rowS M 1) [R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 1) [R 1,
      R 1, R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3,
      R 3] (colS C 0) / 2 - C ip ip * P ip ip * pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS M 1) [R 1, R 1, M.toBlocks₂₂,
      R 3] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3,
      R 3] (colS C 1) / 4 - C ip ip * P iq ip * pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS M 1) [R 1, R 1, M.toBlocks₂₂,
      R 3] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * M iq iq * pathW (rowS C 1) [R 1, R 1,
      R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * M iq iq * pathW (rowS M 1) [R 3, R 3,
      R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * M iq iq * pathW (rowS P 1) [R (-1), R (-1),
      R (-1)] (colS M 0) / 2 - C ip ip * M iq iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1,
      R 1] (colS C 0) / 2 - C ip ip * M iq iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3,
      R 3] (colS P 0) / 2 - C ip ip * M iq iq * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) / 2 - C ip ip * M iq iq * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS C 0) / 2 - C ip ip * M iq iq * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂,
      R 3] (colS P 0) / 2 - C ip ip * M iq iq * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS M 0) / 2 - C ip ip * M iq iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3,
      R 3] (colS P 0) / 2 - C ip ip * M iq iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1,
      R 1] (colS C 0) / 2 - C ip ip * M iq iq * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂,
      R 3] (colS P 0) / 2 - C ip ip * M iq iq * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂,
      R 1] (colS C 0) / 2 - C ip ip * M iq iq * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) / 2 - C ip ip * M iq iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
      R 1] (colS C 0) / 2 - C ip ip * M iq iq * pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) / 2 - C ip ip * M iq iq * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂,
      R 1] (colS C 0) / 2 - C ip ip * path1 R 3 (rowS C 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 - C ip ip * path1 R 1 (rowS M 1) (colS C 1) *
      pathSq R 1 (rowS C 1) (colS C 0) / 2 - C ip ip * path1 R 1 (rowS M 1) (colS C 1) *
      pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip * path1 R 1 (rowS M 1) (colS C 1) *
      pathSq R (-1) (rowS P 1) (colS M 0) / 2 - C ip ip * path1 R 1 (rowS M 1) (colS M 0) *
      pathSq R 3 (rowS C 0) (colS P 0) / 2 - C ip ip * path1 R 1 (rowS M 1) (colS M 0) *
      pathSq R 1 (rowS P 0) (colS C 0) / 2 - C ip ip * path1 R 1 (rowS M 1) (colS M 1) *
      pathSq R 3 (rowS C 1) (colS P 0) / 4 - C ip ip * path1 R 1 (rowS M 1) (colS M 1) *
      pathSq R 1 (rowS P 1) (colS C 0) / 4 + C ip ip * path1 R 1 (rowS M 1) (colS P 0) *
      pathSq R (-1) (rowS C 0) (colS M 0) / 2 + C ip ip * path1 R 1 (rowS M 1) (colS P 0) *
      pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C ip iq * C iq ip * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq * C iq ip * pathW (rowS M 1) [R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip iq * C iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq * C iq ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip iq * C iq ip * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip iq * C iq ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip iq * M iq ip * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq * M iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + C iq ip * M ip ip * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * M ip ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M ip ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip * M ip ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 - P iq ip * M ip iq * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW (rowS M 1) [R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - P iq ip * M ip iq * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip * M ip iq * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * M ip iq * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) *
      pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 - P iq iq * M iq ip * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - P iq iq * M iq ip * pathW (rowS M 1) [R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - P iq iq * M iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 1) / 2 - P iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 1) / 2 - P iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 1) / 2 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 + P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 + M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 + M ip iq * M iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 - M iq ip * M iq iq * pathW (rowS C 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS C 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip * M iq iq * pathW (rowS C 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS C 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip * M iq iq * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip * M iq iq * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS M 1) [R 3,
      P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS M 1) [R 3, R 3,
      P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS P 1) [R (-1),
      C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip * M iq iq * pathW (rowS P 1) [R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS P 1) [R (-1),
      P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - M iq ip * M iq iq * pathW (rowS P 1) [R (-1),
      R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * M iq iq * pathW (rowS P 1) [R (-1),
      R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * M iq iq * pathW (rowS P 1) [R (-1),
      R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 - M iq ip * path1 R 1 (rowS M 1) (colS C 1) *
      pathSq R 1 (rowS C 1) (colS P 1) / 2 - M iq ip * path1 R 1 (rowS M 1) (colS C 1) *
      pathSq R (-1) (rowS P 1) (colS C 1) / 2 - M iq ip * path1 R 1 (rowS M 1) (colS M 0) *
      pathSq R 1 (rowS P 0) (colS P 1) / 2 - M iq ip * path1 R 1 (rowS M 1) (colS M 1) *
      pathSq R 1 (rowS P 1) (colS P 1) / 4 + M iq ip * path1 R 1 (rowS M 1) (colS P 0) *
      pathSq R (-1) (rowS C 0) (colS C 1) / 2 + M iq ip * path1 R 1 (rowS M 1) (colS P 0) *
      pathSq R 1 (rowS M 0) (colS P 1) / 2 + M iq ip * path1 R 1 (rowS M 1) (colS P 0) *
      pathSq R (-3) (rowS P 0) (colS M 1) / 2 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 - M iq ip * path1 R 1 (rowS P 1) (colS P 1) *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - M iq iq * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 1 (rowS C 1) (colS C 0) / 2 - M iq iq * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R 3 (rowS M 1) (colS P 0) / 2 - M iq iq * path1 R 1 (rowS C 0) (colS C 0) *
      pathSq R (-1) (rowS P 1) (colS M 0) / 2 - M iq iq * path1 R 1 (rowS C 1) (colS C 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
      pathSq R 1 (rowS C 1) (colS P 1) / 2 - M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
      pathSq R (-1) (rowS P 1) (colS C 1) / 2 - M iq iq * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 1 (rowS C 1) (colS C 0) / 2 - M iq iq * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R 3 (rowS M 1) (colS P 0) / 2 - M iq iq * path1 R 3 (rowS M 0) (colS P 0) *
      pathSq R (-1) (rowS P 1) (colS M 0) / 2 - M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
      pathSq R 1 (rowS C 1) (colS P 1) / 2 - M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
      pathSq R (-1) (rowS P 1) (colS C 1) / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 1 (rowS C 1) (colS C 0) / 2 - M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R 3 (rowS M 1) (colS P 0) / 2 - M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
      pathSq R (-1) (rowS P 1) (colS M 0) / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 + C ip ip * C ip iq * C iq ip * pathW (rowS M 1) [R 1,
      R 1, R 1] (colS C 0) - C ip ip * C ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 0) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 1) / 2 + C ip ip * P iq ip * M ip iq * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 0) / 2 + C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 1) / 2 + C ip ip * M iq ip * M iq iq * pathW (rowS C 1) [R 1, R 1,
      R 1] (colS P 1) / 2 + C ip ip * M iq ip * M iq iq * pathW (rowS P 1) [R (-1), R (-1),
      R (-1)] (colS C 1) / 2 - C ip iq * C iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 0) / 2 - C ip iq * P ip ip * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 0) / 2 + C ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 0) / 2 - C iq ip * C iq iq * M ip ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 1) / 2 + C iq ip * C iq iq * M iq iq * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 1) / 2 - C iq ip * P ip iq * M ip ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 0) / 2 + C iq ip * P ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 1) / 2 + C iq ip * P ip iq * M iq iq * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 0) / 2 + C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS C 1) / 2 + C iq iq * M iq ip * M iq iq * pathW (rowS C 1) [R 1, R 1,
      R 1] (colS P 1) / 2 + C iq iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-1), R (-1),
      R (-1)] (colS C 1) / 2 + P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS M 0) / 2 + P ip iq * P iq ip * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS M 1) / 4 - P ip iq * M ip ip * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1] (colS P 0) / 2 + P ip iq * M iq ip * M iq iq * pathW (rowS C 1) [R 1, R 1,
      R 1] (colS C 0) / 2 + P ip iq * M iq ip * M iq iq * pathW (rowS M 1) [R 3, R 3,
      R 3] (colS P 0) / 2 + P ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-1), R (-1),
      R (-1)] (colS M 0) / 2) +
    (pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
      pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
      pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3,
      C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3,
      P.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
      R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
      pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1] (colS C 0) + pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (3 : ℕ) *
      pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1,
      M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1,
      R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1, R 1,
      R 1, C.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1, R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1, R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3,
      C.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3,
      P.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, R 3,
      C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, R 3,
      P.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1,
      R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) ^ (2 : ℕ) - M iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂,
      R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3,
      P.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, R 3,
      P.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1),
      C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS M 1)
      [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS M 1)
      [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) -
      path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
      path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) -
      path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1)
      [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) *
      pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂,
      R (-1)] (colS C 1) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, C.toBlocks₂₂,
      R 1, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, M.toBlocks₂₂,
      R 3, R 3] (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), R (-1)] (colS M 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1)
      [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1)
      [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - path1 R (-1) (rowS P 0) (colS M 0) *
      pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3,
      R 3] (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), R (-1)] (colS M 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 1, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 1,
      R 1, M.toBlocks₂₂, R 3] (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1)
      [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) - pathSq R 1 (rowS M 1) (colS C 0) *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) - pathSq R 1 (rowS M 1) (colS P 1) *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) - pathSq R 1 (rowS M 1) (colS P 1) *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) - pathSq R 1 (rowS M 1) (colS P 1) *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) - pathSq R 1 (rowS M 1) (colS P 1) *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) - pathSq R 1 (rowS M 1) (colS P 1) *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) - pathSq R 1 (rowS M 1) (colS P 1) *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) - C ip ip ^ (2 : ℕ) * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS M 1) [R 1,
      C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS M 1) [R 1,
      P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS M 1) [R 1,
      R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS M 1) [R 1, R 1,
      P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS M 1) [R 1, R 1,
      R 1, C.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS M 1) [R 1, R 1, R 1,
      P.toBlocks₂₂, R (-1)] (colS C 1) + 2 * C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
      pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
      pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
      pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
      pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + 2 * C ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + C ip ip *
      pathSq R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 1) (colS C 0) + C ip ip *
      pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 1) (colS P 1) + C ip ip *
      pathSq R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 1) (colS C 0) + C ip ip *
      pathSq R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 1) (colS P 1) + C ip ip *
      pathSq R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 0) - C iq iq ^ (2 : ℕ) *
      M iq ip * pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip *
      pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip *
      pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) + C iq iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) + C iq iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + C iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) - P ip iq *
      M iq ip ^ (2 : ℕ) * pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS P 1) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) + P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + P ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + P ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + M iq ip *
      path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + M iq ip *
      path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + M iq ip *
      path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + M iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + M iq ip *
      path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + M iq ip *
      path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) + M iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + M iq ip *
      path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + M iq ip *
      pathSq R 1 (rowS C 0) (colS P 1) * pathSq R 1 (rowS M 1) (colS C 0) + M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) + M iq ip *
      pathSq R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 1) + M iq ip *
      pathSq R 1 (rowS M 1) (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 1) - C ip ip * C iq iq *
      M iq ip * pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS P 1) - 2 * C ip ip * P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS C 0) - C iq iq * P ip iq * M iq ip *
      pathW (rowS M 1) [R 1, R 1, R 1, R 1] (colS C 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`b₅` in resolvent form is the expanded sum of path words**: `ModalFifthOrder.resB5` (the pair
projection of the fourth-order harmonics) equals `resB5x`, for all `ν`, `R`, `C`, `P`, `M`. -/
@[tmio T, powerlib_foundation] theorem resB5_expanded (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : resB5 ν R C P M = resB5x ν R C P M := by
  rw [resB5, Pi.add_apply, Pi.add_apply, resB5x]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [resC4m1, mulVec_elim]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil]
    qpoly_rfl
  · rw [resC4m3, mulVec_elim]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil]
    qpoly_rfl
  · rw [resC4p1, mulVec_elim]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil]
    qpoly_rfl

end powerlib.ParametricResonance.ModalFifthExpandedB
